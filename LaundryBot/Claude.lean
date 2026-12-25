import LaundryBot.Session
import LaundryBot.Shell

/-! Запускает одну headless-сессию Claude Code (`claude -p`) по страницам тетради. -/

namespace LaundryBot.Claude

open Lean (Json)
open System (FilePath)

def plugins : List String := ["laundry-notebook@bleschunov-plugins", "mcp-google-sheets@bleschunov-plugins"]
def timeoutMinutes : Nat := 40

def loginFile : IO FilePath := return FilePath.mk (← env "HOME") / ".config/google-mcp/login.json"

/-- Папка, в которой запускается Claude: там настроены плагины, хук и наш MCP-сервер. -/
def workdir : IO FilePath := do IO.FS.realPath ((← IO.getEnv "LAUNDRY_WORKDIR").getD "workdir")

def stdio : IO.Process.StdioConfig := { stdin := .null, stdout := .piped, stderr := .inherit }

abbrev Child := IO.Process.Child stdio

def start (args : List String) (extra : List (String × String) := []) : IO Child := do
  -- setsid: вместе с Claude остановятся и запущенные им MCP-серверы
  IO.Process.spawn { stdio with
    cmd := "claude", args := args.toArray, cwd := some (← workdir), setsid := true
    env := (Session.environment extra).toArray }

/-- Просит процесс остановиться, через 10 секунд останавливает силой. -/
def stop (child : Child) : IO Unit := do
  for i in [0:101] do
    if (← child.tryWait).isSome then return
    if i = 0 then child.kill (force := false)
    IO.sleep 100
  child.kill
  discard child.wait

/-- Выполняет `action`, но через `ms` миллисекунд останавливает процесс. Говорит, не вышло ли время. -/
def within (child : Child) (ms : Nat) (action : IO Unit) : IO Bool := do
  let done ← IO.mkRef false
  let deadline := (← IO.monoMsNow) + ms
  let watch ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      if (← IO.monoMsNow) ≥ deadline then
        stop child
        return true
      IO.sleep 100
    return false
  try action finally done.set true
  IO.ofExcept (← IO.wait watch)

/-- Подтягивает свежий скилл с GitHub. Не вышло — работаем с тем, что в образе. -/
def updatePlugins : IO Unit := do
  let commands := ["marketplace", "update", "bleschunov-plugins"]
    :: plugins.map (["update", ·, "--scope", "project"])
  for command in commands do
    try
      let child ← start ("plugin" :: command)
      let output ← IO.mkRef ""
      let late ← within child 60000 do
        output.set (← child.stdout.readToEnd)
        discard child.wait
      if late || (← child.wait) ≠ 0 then
        log "WARNING" s!"claude plugin {" ".intercalate command}: {(← output.get).trimAscii}"
    catch error => log "WARNING" s!"claude plugin {" ".intercalate command}: {error}"

/-- MCP-сервер Google отвечает «подключён» и без входа, поэтому вход проверяем сами. -/
def checkGoogle : IO (Except String Unit) := do
  let .ok login := Json.parse (← IO.FS.readFile (← loginFile)) | return .error "Файл входа в Google испорчен"
  let .ok fields := login.getObj? | return .error "Файл входа в Google испорчен"
  let fields := fields.toList.filterMap fun (key, value) => value.getStr?.toOption.map (key, ·)
  let url := (← IO.getEnv "GOOGLE_TOKEN_URL").getD "https://oauth2.googleapis.com/token"
  try
    let status ← curl url (fields.filter (·.1 ≠ "grant_type") ++ [("grant_type", "refresh_token")])
      [("max-time", "20"), ("output", "/dev/null"), ("write-out", "%{http_code}")]
    if status = "200" then return .ok ()
    log "ERROR" s!"Google отказал: {status}"
    return .error "Google не принял вход, нужно войти заново и запустить scripts/setup.sh"
  catch error =>
    log "ERROR" s!"Google: {error}"
    return .error "Google не отвечает"

/-- Читает поток событий Claude Code до конца. -/
partial def read (child : Child) (ending : IO.Ref (Option (Bool × String × String))) : IO (Except String Unit) := do
  let line ← child.stdout.getLine
  if line.isEmpty then return .ok ()
  match Json.parse line with
  | .error _ => log "INFO" s!"claude: {line.trimAscii}"
  | .ok event =>
    match Session.Event.parse event with
    | .servers status =>
      log "INFO" s!"Google Таблицы: {status}"
      unless Session.connected status do return .error "Google Таблицы не подключились"
    | .result failed text subtype => ending.set (some (failed, text, subtype))
    | .other => pure ()
  read child ending

/-- Отчёт Claude или текст ошибки: его показываем в чате. `running` узнаёт, как прервать сессию. -/
def run (pages : FilePath) (count : Nat) (note : String) (running : IO.Ref (IO Unit)) :
    IO (Except String String) := do
  if let .error reason ← checkGoogle then return .error reason
  let prompt := Session.prompt count (← env "SPREADSHEET_ID") note
  let model := (← IO.getEnv "CLAUDE_MODEL").getD "opus"
  let child ← start (Session.args model prompt) [("PAGES_DIR", pages.toString)]
  running.set (stop child)
  try
    let ending ← IO.mkRef none
    let problem ← IO.mkRef (Except.ok ())
    let late ← within child (timeoutMinutes * 60000) do
      problem.set (← read child ending)
      if (← problem.get) matches .ok _ then discard child.wait
    if late then return .error s!"Claude не закончил за {timeoutMinutes} минут"
    if let .error reason ← problem.get then return .error reason
    let ending ← ending.get
    if ending.isNone then log "ERROR" s!"claude: код {← child.wait}"
    return Session.report ending
  finally
    running.set (pure ())
    stop child

end LaundryBot.Claude
