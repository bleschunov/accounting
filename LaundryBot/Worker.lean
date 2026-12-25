import Std.Sync.Mutex
import LaundryBot.Answer
import LaundryBot.Claude
import LaundryBot.Webhook

/-!
Телеграм-бот: собирает фото в пачки, по одной отдаёт их Claude и присылает отчёт.

Что и когда делать, решает `Queue.step`. Здесь его решения только выполняются.
-/

namespace LaundryBot

open Lean (Json)
open Queue (Action Album Event Outcome)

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
    unless Split.visible part.toList do continue  -- пустые сообщения Telegram не принимает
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
  /-- Сколько событий сейчас выполняется, вместе с отправкой сообщений. -/
  performing : IO.Ref Nat
  interrupted : IO.Ref Bool

namespace Worker

/-- Альбом приходит отдельными сообщениями, ждём, пока он закончится. -/
def albumPause : UInt32 := 3000

def new (bot : Telegram) : IO Worker :=
  return { bot, state := ← Std.Mutex.new {}, lastActivity := ← IO.mkRef (← IO.monoMsNow)
           pluginsUpdated := ← IO.mkRef false, running := ← IO.mkRef (pure ())
           performing := ← IO.mkRef 0, interrupted := ← IO.mkRef false }

def background (action : IO Unit) : IO Unit :=
  discard <| IO.asTask (prio := .dedicated) do
    try action catch error => log "ERROR" (toString error)

def touch (w : Worker) : IO Unit := do w.lastActivity.set (← IO.monoMsNow)

/-- Есть работа или ещё не отправленные сообщения. -/
def busy (w : Worker) : IO Bool :=
  return !Queue.idle (← w.state.atomically get) || (← w.performing.get) > 0

def idleFor (w : Worker) : IO Nat := do
  if ← w.busy then return 0
  return (← IO.monoMsNow) - (← w.lastActivity.get)

def process (w : Worker) (album : Album Photo) : IO Outcome := IO.FS.withTempDir fun dir => do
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
      return .unreadable number
  unless ← w.pluginsUpdated.get do
    Claude.updatePlugins
    w.pluginsUpdated.set true
  let note := "; ".intercalate (photos.toList.filterMap (·.caption))
  match ← Claude.run pages photos.size note w.running with
  | .ok report => return .report report
  | .error reason =>
    log "ERROR" s!"Сессия не удалась: {reason}"
    return .failed reason

mutual
partial def dispatch (w : Worker) (event : Event Photo) : IO Unit := do
  w.performing.modify (· + 1)  -- до смены состояния, иначе бот мог бы уснуть, не отправив ответ
  try
    let actions ← w.state.atomically <| modifyGet fun s =>
      let (s, actions) := Queue.step s event
      (actions, s)
    actions.forM w.perform
  finally
    w.touch
    w.performing.modify (· - 1)

partial def perform (w : Worker) : Action Photo → IO Unit
  | .startTimer chat timer => background do
    IO.sleep albumPause
    w.dispatch (.quiet chat timer)
  | .accepted chat count waiting =>
    w.bot.say chat <| s!"Принято фото: {count}. " ++
      if waiting then "Сначала закончу предыдущие." else "Напишу, когда внесу в таблицу."
  | .answer chat outcome => do
    unless ← w.interrupted.get do w.bot.say chat (Answer.text outcome)
  | .run album => background do
    let outcome ← try w.process album catch error =>
      log "ERROR" s!"Пачка не обработана: {error}"
      pure .crashed
    w.dispatch (.finished outcome)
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

/-- **Чужой запрос ничего не делает.** Вместе с `Webhook.no_secret_no_order`: без секрета бот не шевельнётся. -/
theorem ignored_does_nothing (w : Worker) : w.receive .ignored = pure () := rfl

/-- Машину останавливают, а работа не закончена. -/
def giveUp (w : Worker) : IO Unit := do
  w.interrupted.set true  -- об этой работе уже скажем здесь
  for chat in Queue.interrupted (← w.state.atomically get) do
    w.bot.say chat "Сервер перезапускается, работа прервана. Пришлите фото ещё раз: \
      то, что уже внесено, не повторится."
  (← w.running.get)

end Worker

end LaundryBot
