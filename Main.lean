import LaundryBot.Guard
import LaundryBot.Serve
import LaundryBot.Tools

def main : List String → IO UInt32
  | [] => do
    try LaundryBot.Serve.main catch error =>
      LaundryBot.log "ERROR" (toString error)
      IO.Process.exit 1
    IO.Process.exit 0  -- не ждём фоновых задач
  | ["guard"] => return (← LaundryBot.Guard.main).toUInt32
  | ["tools"] => do LaundryBot.Tools.main; return 0
  | _ => do IO.eprintln "laundry-bot [guard | tools]"; return 64
