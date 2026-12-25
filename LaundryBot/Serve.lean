import Std.Async.Signal
import Std.Http
import LaundryBot.Worker

/-! Веб-сервер бота. Его будит прокси Fly, а без дела он выходит сам, и машина засыпает. -/

namespace LaundryBot.Serve

open Lean (Json)
open Std Async Http Server

def path : String := "/webhook"
def finishSeconds : Nat := 280  -- kill_timeout в fly.toml — 300 секунд

/-- Плагин mcp-google-sheets читает вход из файла: секреты из окружения Claude Code плагинам не передаёт. -/
def writeGoogleLogin : IO Unit := do
  let some login := Base64.decode (← env "GOOGLE_LOGIN") >>= String.fromUTF8?
    | throw <| IO.userError "GOOGLE_LOGIN: не base64"
  let login ← IO.ofExcept (Json.parse login)
  let file ← Claude.loginFile
  if let some folder := file.parent then IO.FS.createDirAll folder
  IO.FS.writeFile file ""
  IO.setAccessRights file { user := { read := true, write := true } }
  IO.FS.writeFile file login.compress

def handle (w : Worker) (secret : String) (request : Request Body.Stream) :
    ContextAsync (Response Body.Any) := do
  unless toString request.line.uri = path do return ← Response.notFound |>.text ""
  let given := request.line.headers.get? (.mk "x-telegram-bot-api-secret-token")
  -- Telegram присылает этот секрет в заголовке, поддельные запросы без него отсекаются
  unless given.map (·.value) = some secret do return ← Response.unauthorized |>.text ""
  let body : String ← request.body.readAll (maximumSize := some 1048576)
  match Json.parse body with
  | .ok update => w.receive (Update.parse update)
  | .error _ => log "WARNING" "Telegram прислал не JSON"
  Response.ok |>.text ""

def publicHost : IO (Option String) := do
  if let some host ← IO.getEnv "PUBLIC_HOST" then return some host
  return (← IO.getEnv "FLY_APP_NAME").map (· ++ ".fly.dev")

/-- Доделывает начатое. Если машину останавливают, времени на это немного. -/
def finish (w : Worker) (stopping : IO Bool) : IO Unit := do
  IO.sleep 1000  -- последнее сообщение могло прийти перед самым выходом
  let mut left := finishSeconds
  while ← w.busy do
    if ← stopping then left := left - 1
    if left = 0 then return ← w.giveUp
    IO.sleep 1000

def main : IO Unit := do
  let token ← env "TELEGRAM_TOKEN"
  let api := (← IO.getEnv "TELEGRAM_API").getD "https://api.telegram.org"  -- в тестах заглушка
  let number (name : String) (default : Nat) : IO Nat :=
    return ((← IO.getEnv name).bind String.toNat?).getD default
  let idleSeconds ← number "IDLE_SECONDS" 180
  let port ← number "PORT" 8080
  writeGoogleLogin
  let w ← Worker.new { api, token }
  let secret ← sha256 s!"webhook:{token}"

  let signals ← [Signal.sigterm, .sigint].mapM (Signal.Waiter.mk · true)
  let caught ← signals.mapM (·.wait)
  let stopping : IO Bool := caught.anyM fun task => IO.hasFinished task

  let address := Net.SocketAddress.v4 ⟨.ofParts 0 0 0 0, port.toUInt16⟩
  -- Date не нужен, а без базы часовых поясов сервер с ним не отвечает (lean4#15442)
  let server ← (Server.serve address (Handler.ofFn (handle w secret)) { generateDate := false }).block
  if let some host ← publicHost then
    discard <| w.bot.call "setWebhook" [("url", s!"https://{host}{path}"), ("secret_token", secret),
      ("allowed_updates", "[\"message\"]")]
  log "INFO" "Бот запущен"

  while !(← stopping) && (← w.idleFor) < idleSeconds * 1000 do IO.sleep 250
  log "INFO" (if ← stopping then "Останавливают" else "Работы нет, засыпаю")

  -- новых сообщений не берём: Telegram пришлёт их следующему запуску
  let closed ← IO.asTask (prio := .dedicated) server.shutdownAndWait.block
  for _ in [0:50] do
    if ← IO.hasFinished closed then break
    IO.sleep 100
  finish w stopping
  signals.forM (·.stop)

end LaundryBot.Serve
