import Lean.Data.Json

/-! Что пришло от Telegram и какая это картинка. -/

namespace LaundryBot

open Lean (Json)

structure Photo where
  message : Int
  file : String
  caption : Option String

inductive Update where
  | photo (id chat : Int) (photo : Photo)
  | tooBig (chat : Int)
  | other (chat : Int)
  | ignored

/-- Больше Telegram ботам не отдаёт. -/
def maxFile : Int := 20 * 1024 * 1024

private def int (json : Json) (key : String) : Option Int :=
  (json.getObjValAs? Int key).toOption

private def str (json : Json) (key : String) : Option String :=
  (json.getObjValAs? String key).toOption

def Update.parse (json : Json) : Update := Id.run do
  let some id := int json "update_id" | return .ignored
  let .ok message := json.getObjVal? "message" | return .ignored
  let some number := int message "message_id" | return .ignored
  let .ok chat := message.getObjVal? "chat" | return .ignored
  let some chatId := int chat "id" | return .ignored
  let caption := str message "caption"
  if let .ok file := message.getObjVal? "document" then
    if ((str file "mime_type").getD "").startsWith "image/" then
      if (int file "file_size").getD 0 > maxFile then return .tooBig chatId
      if let some file := str file "file_id" then
        return .photo id chatId { message := number, file, caption }
  -- Telegram присылает несколько размеров, последний самый большой
  if let .ok (.arr sizes) := message.getObjVal? "photo" then
    if let some file := sizes.back? >>= (str · "file_id") then
      return .photo id chatId { message := number, file, caption }
  return if str chat "type" = some "private" then .other chatId else .ignored

/--
Картинка ли это, по первым байтам. Файлы других видов до vips не доходят: он умеет открывать и SVG,
и PDF, а в тетради им взяться неоткуда.
-/
def isPicture (data : ByteArray) : Bool :=
  let at_ (start : Nat) (bytes : List UInt8) := (data.extract start (start + bytes.length)).toList == bytes
  at_ 0 [0xFF, 0xD8, 0xFF] || at_ 0 [0x89, 0x50, 0x4E, 0x47] || at_ 4 "ftyp".toUTF8.toList ||
    (at_ 0 "RIFF".toUTF8.toList && at_ 8 "WEBP".toUTF8.toList) ||
    at_ 0 [0x49, 0x49, 0x2A, 0] || at_ 0 [0x4D, 0x4D, 0, 0x2A]

end LaundryBot
