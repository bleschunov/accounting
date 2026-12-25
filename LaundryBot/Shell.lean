import LaundryBot.Update

/-! Всё, что бот поручает другим программам: сеть (curl), картинки (vips), хеш (sha256sum). -/

namespace LaundryBot

open System (FilePath)

def log (level text : String) : IO Unit := IO.eprintln s!"{level} laundry_bot: {text}"

def env (name : String) : IO String := do
  let some value ← IO.getEnv name | throw <| IO.userError s!"Не задана переменная {name}"
  return value

def sh (cmd : String) (args : Array String) (input : String := "") : IO String := do
  let out ← IO.Process.output { cmd, args } (some input)
  if out.exitCode ≠ 0 then throw <| IO.userError s!"{cmd}: код {out.exitCode} {out.stderr.trimAscii}"
  return out.stdout

/-- Запрос через curl. Настройки идут через stdin: в списке процессов токены не видны. -/
def curl (url : String) (fields : List (String × String) := []) (more : List (String × String) := []) :
    IO String := do
  let quote (text : String) := "\"" ++ String.join (text.toList.map fun
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
    | c => c.toString) ++ "\""
  let options := [("url", url)] ++ fields.map (fun (name, value) => ("data-urlencode", s!"{name}={value}")) ++ more
  let config := "silent\nshow-error\ngloboff\nmax-time = 60\n"
    ++ String.join (options.map fun (name, value) => s!"{name} = {quote value}\n")
  sh "curl" #["-q", "-K", "-"] config

def sha256 (text : String) : IO String :=
  return (← sh "sha256sum" #[] text).takeWhile (· ≠ ' ') |>.toString

namespace Base64

private def alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

def encode (data : ByteArray) : String := Id.run do
  let mut out := ""
  for i in [0:data.size:3] do
    let byte (k : Nat) : Nat := if h : i + k < data.size then data[i + k].toNat else 0
    let n := byte 0 * 65536 + byte 1 * 256 + byte 2
    let char (k : Nat) := if i + k ≤ data.size then alphabet[n / 64 ^ (3 - k) % 64]! else '='
    out := out.push (char 0) |>.push (char 1) |>.push (char 2) |>.push (char 3)
  return out

def decode (text : String) : Option ByteArray := do
  let mut out := ByteArray.empty
  let mut bits := 0
  let mut count := 0
  for c in text.toList do
    if c.isWhitespace || c == '=' then continue
    bits := bits * 64 + (← alphabet.idxOf? c)
    count := count + 6
    if count ≥ 8 then
      count := count - 8
      out := out.push (bits / 2 ^ count).toUInt8
      bits := bits % 2 ^ count
  return out

end Base64

/-- Приводит присланную картинку к JPEG в правильной ориентации. Айфон присылает файлы в HEIC. -/
def savePage (source target : FilePath) : IO Unit := do
  let start ← IO.FS.withFile source .read (·.read 16)
  unless isPicture start do throw <| IO.userError "это не картинка"
  discard <| sh "vips" #["autorot", s!"{source}[fail_on=truncated]",
    s!"{target}[Q=92,background=255,keep=none]"]

end LaundryBot
