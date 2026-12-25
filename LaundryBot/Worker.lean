import Std.Sync.Mutex
import LaundryBot.Claude
import LaundryBot.Queue
import LaundryBot.Split

/-!
Телеграм-бот: собирает фото в пачки, по одной отдаёт их Claude и присылает отчёт.

Что и когда делать, решает `Queue.step`. Здесь его решения только выполняются.
-/

namespace LaundryBot

open Lean (Json)
open Queue (Action Album Event)

structure Telegram where
  api : String
  token : String

namespace Telegram

def call (bot : Telegram) (method : String) (fields : List (String × String)) : IO Json := do
  let answer ← curl s!"{bot.api}/bot{bot.token}/{method}" fields
  let .ok answer := Json.parse answer | throw <| IO.userError s!"{method}: Telegram ответил не JSON"
  if (answer.getObjValAs? Bool "ok").toOption ≠ some true then
    throw <| IO.userError s!"{method}: {(answer.getObjValAs? String "description").toOption}"
  IO.ofExcept (answer.getObjVal? "result")

def download (bot : Telegram) (file : String) (target : System.FilePath) : IO Unit := do
  let info ← bot.call "getFile" [("file_id", file)]
  let path ← IO.ofExcept (info.getObjValAs? String "file_path")
  discard <| curl s!"{bot.api}/file/bot{bot.token}/{path}" []
    [("output", target.toString), ("fail", ""), ("max-filesize", toString maxFile)]

def say (bot : Telegram) (chat : Int) (text : String) : IO Unit := do
  for part in Split.messages text do
    if part.trimAscii.isEmpty then continue  -- пустые сообщения Telegram не принимает
    try
      discard <| bot.call "sendMessage" [("chat_id", toString chat), ("text", part),
        ("link_preview_options", "{\"is_disabled\": true}")]
    catch error => log "ERROR" s!"Сообщение не отправлено: {error}"

end Telegram

structure Worker where
  bot : Telegram
  state : Std.Mutex (Queue.State Photo)
  lastActivity : IO.Ref Nat
  pluginsUpdated : IO.Ref Bool
  /-- Прерывает идущую сессию. -/
  running : IO.Ref (IO Unit)

namespace Worker

/-- Альбом приходит отдельными сообщениями, ждём, пока он закончится. -/
def albumPause : UInt32 := 3000

def new (bot : Telegram) : IO Worker :=
  return { bot, state := ← Std.Mutex.new {}, lastActivity := ← IO.mkRef (← IO.monoMsNow)
           pluginsUpdated := ← IO.mkRef false, running := ← IO.mkRef (pure ()) }

def background (action : IO Unit) : IO Unit :=
  discard <| IO.asTask (prio := .dedicated) do
    try action catch error => log "ERROR" (toString error)

def touch (w : Worker) : IO Unit := do w.lastActivity.set (← IO.monoMsNow)

def busy (w : Worker) : IO Bool := return !Queue.idle (← w.state.atomically get)

def idleFor (w : Worker) : IO Nat := do
  if ← w.busy then return 0
  return (← IO.monoMsNow) - (← w.lastActivity.get)

def process (w : Worker) (album : Album Photo) : IO Unit := IO.FS.withTempDir fun dir => do
  let say := w.bot.say album.chat
  let photos := album.items.toArray.qsort (·.message < ·.message)
  let pages := dir / "pages"
  IO.FS.createDir pages
  for photo in photos, number in [1:photos.size + 1] do
    let source := dir / "source"
    let digits := if number < 10 then s!"0{number}" else toString number
    try
      w.bot.download photo.file source
      savePage source (pages / s!"page-{digits}.jpg")
      IO.FS.removeFile source
    catch error =>
      log "ERROR" s!"Фото {number} не открылось: {error}"
      say s!"Фото {number} не открылось, ничего не внесено. Пришлите все фото ещё раз."
      return
  unless ← w.pluginsUpdated.get do
    Claude.updatePlugins
    w.pluginsUpdated.set true
  let note := "; ".intercalate (photos.toList.filterMap (·.caption))
  match ← Claude.run pages photos.size note w.running with
  | .ok report => say report
  | .error reason =>
    log "ERROR" s!"Сессия не удалась: {reason}"
    say s!"Не получилось: {reason}\n\nЧасть записей могла попасть в таблицу. \
      Фото можно прислать ещё раз: повторы не внесутся."

mutual
partial def dispatch (w : Worker) (event : Event Photo) : IO Unit := do
  let actions ← w.state.atomically <| modifyGet fun s =>
    let (s, actions) := Queue.step s event
    (actions, s)
  actions.forM w.perform

partial def perform (w : Worker) : Action Photo → IO Unit
  | .startTimer chat timer => background do
    IO.sleep albumPause
    w.dispatch (.quiet chat timer)
  | .accepted chat count waiting =>
    w.bot.say chat <| s!"Принято фото: {count}. " ++
      if waiting then "Сначала закончу предыдущие." else "Напишу, когда внесу в таблицу."
  | .run album => background do
    try
      w.process album
    catch error =>
      log "ERROR" s!"Пачка не обработана: {error}"
      w.bot.say album.chat "Не получилось: внутренняя ошибка бота. Пришлите фото ещё раз."
    w.touch
    w.dispatch .finished
end

def receive (w : Worker) : Update → IO Unit
  | .photo id chat photo => w.dispatch (.photo id chat photo)
  | .tooBig chat => background do
    w.touch
    w.bot.say chat "Файл больше 20 МБ, Telegram не отдаёт такие ботам. Пришлите поменьше."
  | .other chat => background do
    w.touch
    w.bot.say chat "Пришлите фото страницы тетради, внесу записи в «Журнал прачечной». \
      Лучше файлом: так почерк читается точнее. Можно несколько страниц сразу."
  | .ignored => pure ()

/-- Машину останавливают, а работа не закончена. -/
def giveUp (w : Worker) : IO Unit := do
  let albums := Queue.unfinished (← w.state.atomically get)
  for chat in (albums.map (·.chat)).eraseDups do
    w.bot.say chat "Сервер перезапускается, работа прервана. Пришлите фото ещё раз: \
      то, что уже внесено, не повторится."
  (← w.running.get)

end Worker

end LaundryBot
