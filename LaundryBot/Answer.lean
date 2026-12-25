import LaundryBot.Queue
import LaundryBot.Split

/-! Что увидит чат, когда работа с пачкой закончилась. -/

namespace LaundryBot.Answer

open Queue (Outcome)

def text : Outcome → String
  | .report report =>
    if Split.visible report.toList then report
    else "Работа закончена, но отчёт пустой. Проверьте таблицу."
  | .unreadable number => s!"Фото {number} не открылось, ничего не внесено. Пришлите все фото ещё раз."
  | .failed reason => s!"Не получилось: {reason}\n\nЧасть записей могла попасть в таблицу. \
      Фото можно прислать ещё раз: повторы не внесутся."
  | .crashed => "Не получилось: внутренняя ошибка бота. Пришлите фото ещё раз."

/-- **Тишины не бывает:** у любого итога есть видимое сообщение. -/
theorem never_silent (outcome : Outcome) :
    ∃ part ∈ Split.split Split.messageLimit (by decide) (text outcome).toList,
      Split.visible part = true := by
  apply Split.split_stays_visible
  cases outcome with
  | report report =>
    simp only [text]
    split
    · assumption
    · decide
  | unreadable number =>
    simp only [text, Split.visible, String.toList_append, List.any_append, Bool.or_eq_true]
    exact .inl (.inl (by decide))
  | failed reason =>
    simp only [text, Split.visible, String.toList_append, List.any_append, Bool.or_eq_true]
    exact .inl (.inl (by decide))
  | crashed => decide

end LaundryBot.Answer
