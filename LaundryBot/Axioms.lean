import Lean.Elab.Command
import Lean.Util.CollectAxioms
import LaundryBot.Calc
import LaundryBot.Crop
import LaundryBot.Guard
import LaundryBot.Queue
import LaundryBot.Session
import LaundryBot.Split
import LaundryBot.Table
import LaundryBot.Webhook
import LaundryBot.Worker

/-!
Сборка падает, если какое-то доказательство опирается на что-то кроме трёх стандартных аксиом Lean,
например на `sorry`.
-/

open Lean Elab Command

run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in (← getEnv).constants.toList do
    if (`LaundryBot).isPrefixOf name && info matches .thmInfo _ then
      count := count + 1
      let extra := (← liftCoreM <| collectAxioms name).toList.filter (· ∉ standard)
      unless extra.isEmpty do throwError "{name} опирается на {extra}"
  if count < 40 then throwError "Проверено только {count} теорем"
