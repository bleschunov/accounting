/-!
Очередь бота: чистая функция «состояние + событие → новое состояние + действия».

Бот (`LaundryBot/Worker.lean`) не принимает своих решений: он передаёт сюда события и выполняет
полученные действия. Поэтому доказанное внизу относится к коду, который работает на сервере.
-/

namespace LaundryBot.Queue

/-- Чем закончилась работа с пачкой. -/
inductive Outcome where
  | report (text : String)
  | unreadable (number : Nat)
  | failed (reason : String)
  | crashed

/-- Фото одного чата, присланные подряд. `timer` — номер последнего таймера тишины. -/
structure Album (α : Type) where
  chat : Int
  timer : Nat
  items : List α

structure State (α : Type) where
  /-- Ещё собираются: ждём, не пришлют ли что-то ещё. -/
  albums : List (Album α) := []
  /-- Собраны и ждут очереди. -/
  queue : List (Album α) := []
  /-- С этой пачкой сейчас работает Claude. -/
  current : Option (Album α) := none
  /-- `update_id` принятых сообщений: Telegram может прислать одно сообщение дважды. -/
  seen : List Int := []
  timers : Nat := 0

inductive Event (α : Type) where
  | photo (update chat : Int) (item : α)
  | quiet (chat : Int) (timer : Nat)
  | finished (outcome : Outcome)

inductive Action (α : Type) where
  | startTimer (chat : Int) (timer : Nat)
  | accepted (chat : Int) (count : Nat) (waiting : Bool)
  | run (album : Album α)
  /-- Итог работы, который увидит чат. -/
  | answer (chat : Int) (outcome : Outcome)

variable {α : Type}

/-- Добавляет фото в пачку чата и перезапускает её таймер. -/
def put (chat : Int) (timer : Nat) (item : α) : List (Album α) → List (Album α)
  | [] => [⟨chat, timer, [item]⟩]
  | a :: rest =>
    if a.chat = chat then { a with timer, items := a.items ++ [item] } :: rest
    else a :: put chat timer item rest

/-- Вынимает пачку, если это её последний таймер. Старые таймеры ничего не закрывают. -/
def take (chat : Int) (timer : Nat) : List (Album α) → Option (Album α × List (Album α))
  | [] => none
  | a :: rest =>
    if a.chat = chat ∧ a.timer = timer then some (a, rest)
    else (take chat timer rest).map fun (found, others) => (found, a :: others)

def step (s : State α) : Event α → State α × List (Action α)
  | .photo update chat item =>
    if update ∈ s.seen then (s, [])
    else ({ s with albums := put chat s.timers item s.albums
                   seen := update :: s.seen
                   timers := s.timers + 1 }, [.startTimer chat s.timers])
  | .quiet chat timer =>
    match take chat timer s.albums with
    | none => (s, [])
    | some (a, albums) =>
      match s.current with
      | none => ({ s with albums, current := some a }, [.accepted chat a.items.length false, .run a])
      | some _ => ({ s with albums, queue := s.queue ++ [a] }, [.accepted chat a.items.length true])
  | .finished outcome =>
    match s.current, s.queue with
    | none, _ => (s, [])
    | some done, [] => ({ s with current := none }, [.answer done.chat outcome])
    | some done, a :: queue =>
      ({ s with queue, current := some a }, [.answer done.chat outcome, .run a])

/-- Работы нет, можно засыпать. -/
def idle (s : State α) : Bool :=
  s.albums.isEmpty && s.queue.isEmpty && s.current.isNone

/-- Пачки, работа с которыми не закончена. -/
def unfinished (s : State α) : List (Album α) :=
  s.current.toList ++ s.queue ++ s.albums

/-- Кому сказать, что работа прервана: каждому чату один раз. -/
def interrupted (s : State α) : List Int := ((unfinished s).map (·.chat)).eraseDups

/-! ## Доказательства

Всё ниже верно для любой последовательности событий `es`, начиная с пустого состояния.
-/

/-- Состояние и все действия после цепочки событий. -/
def exec (s : State α) : List (Event α) → State α × List (Action α)
  | [] => (s, [])
  | e :: es =>
    let now := step s e
    let later := exec now.1 es
    (later.1, now.2 ++ later.2)

def items (as : List (Album α)) : List α := as.flatMap (·.items)

/-- Все фото, которые есть в состоянии. -/
def pending (s : State α) : List α := items (unfinished s)

def started : List (Action α) → List (Album α)
  | [] => []
  | .run a :: rest => a :: started rest
  | _ :: rest => started rest

/-- Пачка, которую закончило это событие. -/
def finishes (s : State α) : Event α → List (Album α)
  | .finished _ => s.current.toList
  | _ => []

/-- Фото, которое приняло это событие: повторы не считаются. -/
def admits (s : State α) : Event α → List (Int × α)
  | .photo update _ item => if update ∈ s.seen then [] else [(update, item)]
  | _ => []

/-- Пачка, которая собралась на этом событии. -/
def closes (s : State α) : Event α → List (Album α)
  | .quiet chat timer => ((take chat timer s.albums).map (·.1)).toList
  | _ => []

/-- Собирает значение `f` по всей цепочке событий. -/
def along {β : Type} (f : State α → Event α → List β) (s : State α) : List (Event α) → List β
  | [] => []
  | e :: es => f s e ++ along f (step s e).1 es

@[simp] theorem started_append (xs ys : List (Action α)) :
    started (xs ++ ys) = started xs ++ started ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [started, ih]

theorem put_items (chat : Int) (timer : Nat) (x : α) (as : List (Album α)) :
    (items (put chat timer x as)).Perm (x :: items as) := by
  induction as with
  | nil => simp [put, items]
  | cons a rest ih =>
    simp only [put]
    split
    · simp only [items, List.flatMap_cons, List.append_assoc]
      exact List.perm_middle
    · simp only [items, List.flatMap_cons] at ih ⊢
      exact (ih.append_left _).trans List.perm_middle

theorem take_items {chat : Int} {timer : Nat} {as rest : List (Album α)} {a : Album α}
    (h : take chat timer as = some (a, rest)) : (items as).Perm (a.items ++ items rest) := by
  induction as generalizing rest with
  | nil => simp [take] at h
  | cons b bs ih =>
    simp only [take] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [items]
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨c, others⟩, hc, rfl, rfl⟩ := h
      have := ih hc
      simp only [items, List.flatMap_cons] at this ⊢
      refine (this.append_left _).trans ?_
      simp only [← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- Пока никто не работает, очередь пуста: собранная пачка не может застрять. -/
def Ready (s : State α) : Prop := s.current = none → s.queue = []

theorem step_ready (s : State α) (e : Event α) (h : Ready s) : Ready (step s e).1 := by
  unfold Ready at *
  cases e <;> simp only [step] <;> repeat' split
  all_goals simp_all

theorem exec_ready (s : State α) (es : List (Event α)) (h : Ready s) : Ready (exec s es).1 := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (step_ready s e h)

theorem step_started (s : State α) (e : Event α) :
    s.current.toList ++ started (step s e).2 = finishes s e ++ (step s e).1.current.toList := by
  cases e <;> simp only [step, finishes] <;> repeat' split
  all_goals simp_all [started]

theorem exec_started (s : State α) (es : List (Event α)) :
    s.current.toList ++ started (exec s es).2
      = along finishes s es ++ (exec s es).1.current.toList := by
  induction es generalizing s with
  | nil => simp [exec, along, started]
  | cons e es ih =>
    simp only [exec, along, started_append, ← List.append_assoc, step_started]
    rw [List.append_assoc, ih, List.append_assoc]

/-- **Сессии не пересекаются.** Начатые пачки — это законченные и ещё не больше одной текущей. -/
theorem sessions_never_overlap (es : List (Event α)) :
    started (exec {} es).2 = along finishes {} es ++ (exec {} es).1.current.toList := by
  simpa using exec_started ({} : State α) es

theorem step_queue (s : State α) (e : Event α) (h : Ready s) :
    started (step s e).2 ++ (step s e).1.queue = s.queue ++ closes s e := by
  unfold Ready at h
  cases e <;> simp only [step, closes] <;> repeat' split
  all_goals simp_all [started]

theorem exec_queue (s : State α) (es : List (Event α)) (h : Ready s) :
    started (exec s es).2 ++ (exec s es).1.queue = s.queue ++ along closes s es := by
  induction es generalizing s with
  | nil => simp [exec, along, started]
  | cons e es ih =>
    simp only [exec, along, started_append, List.append_assoc]
    rw [ih _ (step_ready s e h), ← List.append_assoc, step_queue s e h, List.append_assoc]

/-- **Порядок сохраняется.** Пачки начинаются ровно в том порядке, в каком собрались. -/
theorem first_in_first_out (es : List (Event α)) :
    started (exec {} es).2 ++ (exec {} es).1.queue = along closes {} es := by
  simpa using exec_queue ({} : State α) es (fun _ => rfl)

theorem step_items (s : State α) (e : Event α) :
    ((admits s e).map (·.2) ++ pending s).Perm (items (finishes s e) ++ pending (step s e).1) := by
  cases e with
  | photo update chat item =>
    simp only [step, admits, finishes]
    split
    · simp [items]
    · simp only [pending, unfinished, items, List.flatMap_append, List.flatMap_nil, List.nil_append,
        List.map_cons, List.map_nil, List.cons_append]
      exact ((put_items chat s.timers item s.albums).append_left _ |>.trans List.perm_middle).symm
  | quiet chat timer =>
    simp only [step, admits, finishes]
    split
    · simp [items]
    · rename_i a rest h
      have h := take_items h
      split
      · rename_i hc
        simp only [pending, unfinished, items, hc, Option.toList, List.flatMap_append,
          List.flatMap_nil, List.nil_append, List.map_nil, List.flatMap_cons, List.append_nil] at h ⊢
        refine (h.append_left _).trans ?_
        simp only [← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · rename_i hc
        simp only [pending, unfinished, items, hc, Option.toList, List.flatMap_append,
          List.flatMap_nil, List.nil_append, List.map_nil, List.flatMap_cons, List.append_nil,
          List.append_assoc] at h ⊢
        exact (h.append_left _).append_left _
  | finished outcome =>
    simp only [step, admits, finishes]
    split <;> simp_all [pending, unfinished, items]

theorem exec_items (s : State α) (es : List (Event α)) :
    ((along admits s es).map (·.2) ++ pending s).Perm
      (items (along finishes s es) ++ pending (exec s es).1) := by
  induction es generalizing s with
  | nil => simp [exec, along, items]
  | cons e es ih =>
    have now := step_items s e
    have later := ih (step s e).1
    simp only [exec, along, List.map_append, items, List.flatMap_append, List.append_assoc]
      at now later ⊢
    have swap : ((admits s e).map (·.2) ++ ((along admits (step s e).1 es).map (·.2) ++ pending s)).Perm
        ((along admits (step s e).1 es).map (·.2) ++ ((admits s e).map (·.2) ++ pending s)) := by
      simp only [← List.append_assoc]
      exact List.perm_append_comm.append_right _
    refine swap.trans ((now.append_left _).trans ?_)
    refine List.Perm.trans ?_ (later.append_left _)
    simp only [← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- **Фото не теряются и не двоятся.** Принятые фото — это обработанные плюс те, что ещё в работе. -/
theorem photos_are_conserved (es : List (Event α)) :
    ((along admits {} es).map (·.2)).Perm
      (items (along finishes {} es) ++ pending (exec {} es).1) := by
  simpa [pending, unfinished, items] using exec_items ({} : State α) es

/-- **Бот не засыпает с работой.** Если он решил, что дел нет, все принятые фото уже обработаны. -/
theorem idle_means_done (es : List (Event α)) (h : idle (exec {} es).1 = true) :
    ((along admits {} es).map (·.2)).Perm (items (along finishes {} es)) := by
  have all := photos_are_conserved es
  have empty : pending (exec {} es).1 = [] := by
    simp only [idle, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
    simp [pending, unfinished, items, h.1.1, h.1.2, h.2]
  simpa [empty] using all

theorem exec_seen (s : State α) (es : List (Event α)) (h : s.seen.Nodup) :
    (exec s es).1.seen.Nodup ∧
      (exec s es).1.seen = ((along admits s es).map (·.1)).reverse ++ s.seen := by
  induction es generalizing s with
  | nil => simp [exec, along, h]
  | cons e es ih =>
    have now : (step s e).1.seen.Nodup ∧
        (step s e).1.seen = ((admits s e).map (·.1)).reverse ++ s.seen := by
      cases e <;> simp only [step, admits] <;> repeat' split
      all_goals simp_all
    have later := ih _ now.1
    exact ⟨later.1, by simp [exec, along, later.2, now.2]⟩

/-- **Повтор от Telegram не считается новым фото.** Каждый `update_id` принимается один раз. -/
theorem updates_are_admitted_once (es : List (Event α)) :
    ((along admits ({} : State α) es).map (·.1)).Nodup := by
  have h := exec_seen ({} : State α) es List.nodup_nil
  have := h.1
  rw [h.2] at this
  simpa using (List.reverse_perm _).nodup_iff.mp (by simpa using this)

/-- У каждой собирающейся пачки запущен таймер, который её закроет. -/
def Timed (s : State α) (acts : List (Action α)) : Prop :=
  ∀ a ∈ s.albums, Action.startTimer a.chat a.timer ∈ acts

theorem put_mem {chat : Int} {timer : Nat} {x : α} {as : List (Album α)} {a : Album α}
    (h : a ∈ put chat timer x as) : (a.chat = chat ∧ a.timer = timer) ∨ a ∈ as := by
  induction as with
  | nil => simp only [put, List.mem_singleton] at h; subst h; simp
  | cons b bs ih =>
    simp only [put] at h
    split at h
    · rename_i hb
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨hb, rfl⟩
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · simp
      · exact (ih h).imp_right (List.mem_cons_of_mem _)

theorem take_mem {chat : Int} {timer : Nat} {as rest : List (Album α)} {a : Album α}
    (h : take chat timer as = some (a, rest)) : a ∈ as ∧ ∀ b ∈ rest, b ∈ as := by
  induction as generalizing rest with
  | nil => simp [take] at h
  | cons b bs ih =>
    simp only [take] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_cons_self, fun _ => List.mem_cons_of_mem _⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨c, others⟩, hc, rfl, rfl⟩ := h
      have := ih hc
      refine ⟨List.mem_cons_of_mem _ this.1, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (this.2 d hd)

theorem step_timed (s : State α) (e : Event α) (acts : List (Action α)) (h : Timed s acts) :
    Timed (step s e).1 (acts ++ (step s e).2) := by
  intro a ha
  cases e with
  | photo update chat item =>
    simp only [step] at ha ⊢
    split at ha
    · rename_i hu; simp [hu, h a ha]
    · rename_i hu
      rcases put_mem ha with ⟨hc, ht⟩ | ha
      · simp [hu, hc, ht]
      · simp [hu, h a ha]
  | quiet chat timer =>
    refine List.mem_append_left _ (h a ?_)
    simp only [step] at ha
    split at ha
    · exact ha
    · rename_i found
      split at ha <;> exact (take_mem found).2 a ha
  | finished outcome =>
    refine List.mem_append_left _ (h a ?_)
    simp only [step] at ha
    split at ha <;> exact ha

theorem exec_timed (s : State α) (es : List (Event α)) (acts : List (Action α)) (h : Timed s acts) :
    Timed (exec s es).1 (acts ++ (exec s es).2) := by
  induction es generalizing s acts with
  | nil => simpa [exec] using h
  | cons e es ih => simpa [exec] using ih _ _ (step_timed s e acts h)

/-- **Пачка не зависает.** Для каждой собирающейся пачки таймер запущен… -/
theorem every_album_has_a_timer (es : List (Event α)) :
    Timed (exec {} es).1 (exec ({} : State α) es).2 := by
  simpa using exec_timed ({} : State α) es [] (by simp [Timed])

/-- …и когда он срабатывает, какая-то пачка этого чата закрывается. -/
theorem timer_closes_the_album (s : State α) (a : Album α) (h : a ∈ s.albums) :
    ∃ b, closes s (.quiet a.chat a.timer) = [b] ∧ b.chat = a.chat := by
  simp only [closes]
  generalize s.albums = as at h
  induction as with
  | nil => simp at h
  | cons b bs ih =>
    simp only [take]
    split
    · rename_i hb; exact ⟨b, by simp, hb.1⟩
    · rename_i hb
      rcases List.mem_cons.mp h with rfl | h
      · simp at hb
      · obtain ⟨c, hc, hchat⟩ := ih h
        refine ⟨c, ?_, hchat⟩
        cases ht : take a.chat a.timer bs <;> simp_all

/-! ### Чаты не смешиваются -/

/-- Из какого чата какое фото принято. -/
def sent (s : State α) : Event α → List (Int × α)
  | .photo update chat item => if update ∈ s.seen then [] else [(chat, item)]
  | _ => []

/-- Все фото пачки пришли из её чата. -/
def Own (from_ : List (Int × α)) (a : Album α) : Prop := ∀ x ∈ a.items, (a.chat, x) ∈ from_

theorem put_own {chat : Int} {timer : Nat} {x : α} {as : List (Album α)} {from_ : List (Int × α)}
    (h : ∀ a ∈ as, Own from_ a) (hx : (chat, x) ∈ from_) : ∀ a ∈ put chat timer x as, Own from_ a := by
  induction as with
  | nil =>
    intro a ha y hy
    simp only [put, List.mem_singleton] at ha
    subst ha
    simp_all
  | cons b bs ih =>
    intro a ha
    simp only [put] at ha
    split at ha
    · rename_i hb
      rcases List.mem_cons.mp ha with rfl | ha
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hb ▸ h b List.mem_cons_self y hy
        · simp only [List.mem_singleton] at hy
          exact hb ▸ hy ▸ hx
      · exact h a (List.mem_cons_of_mem _ ha)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact h _ List.mem_cons_self
      · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) a ha

theorem step_own (s : State α) (e : Event α) (from_ : List (Int × α))
    (h : ∀ a ∈ unfinished s, Own from_ a) :
    (∀ a ∈ unfinished (step s e).1, Own (from_ ++ sent s e) a) ∧
      ∀ a ∈ started (step s e).2, Own (from_ ++ sent s e) a := by
  have wide : ∀ a ∈ unfinished s, Own (from_ ++ sent s e) a := fun a ha x hx =>
    List.mem_append_left _ (h a ha x hx)
  cases e with
  | photo update chat item =>
    simp only [step]
    split
    · exact ⟨wide, by simp [started]⟩
    · rename_i hu
      refine ⟨fun a ha => ?_, by simp [started]⟩
      simp only [unfinished, List.mem_append] at ha wide
      rcases ha with ha | ha
      · exact wide a (.inl ha)
      · exact put_own (fun b hb => wide b (.inr hb)) (by simp [sent, hu]) a ha
  | quiet chat timer =>
    simp only [step]
    split
    · exact ⟨wide, by simp [started]⟩
    · rename_i b rest found
      have hb := take_mem found
      split <;> refine ⟨fun a ha => wide a ?_, fun a ha => wide a ?_⟩ <;>
        simp_all only [unfinished, started, List.mem_append, Option.toList, List.mem_cons,
          List.not_mem_nil, or_false, false_or] <;> grind
  | finished outcome =>
    simp only [step]
    split <;> refine ⟨fun a ha => wide a ?_, fun a ha => wide a ?_⟩ <;>
      simp_all only [unfinished, started, List.mem_append, Option.toList, List.mem_cons,
        List.not_mem_nil, or_false, false_or] <;> grind

theorem exec_own (s : State α) (es : List (Event α)) (from_ : List (Int × α))
    (h : ∀ a ∈ unfinished s, Own from_ a) :
    ∀ a ∈ started (exec s es).2, Own (from_ ++ along sent s es) a := by
  induction es generalizing s from_ with
  | nil => simp [exec, started]
  | cons e es ih =>
    have now := step_own s e from_ h
    intro a ha
    simp only [exec, started_append, List.mem_append, along, ← List.append_assoc] at ha ⊢
    rcases ha with ha | ha
    · exact fun x hx => List.mem_append_left _ (now.2 a ha x hx)
    · exact ih _ _ now.1 a ha

/-- **Чаты не смешиваются.** Каждое фото в пачке прислали из того чата, куда уйдёт ответ. -/
theorem chats_never_mix (es : List (Event α)) (a : Album α) (ha : a ∈ started (exec {} es).2)
    (x : α) (hx : x ∈ a.items) : (a.chat, x) ∈ along sent {} es := by
  simpa using exec_own ({} : State α) es [] (by simp [unfinished]) a ha x hx

/-! ### На каждую пачку один ответ -/

/-- В какие чаты ушли итоги. -/
def answers : List (Action α) → List Int
  | [] => []
  | .answer chat _ :: rest => chat :: answers rest
  | _ :: rest => answers rest

@[simp] theorem answers_append (xs ys : List (Action α)) :
    answers (xs ++ ys) = answers xs ++ answers ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [answers, ih]

theorem step_answers (s : State α) (e : Event α) :
    answers (step s e).2 = (finishes s e).map (·.chat) := by
  cases e <;> simp only [step, finishes] <;> repeat' split
  all_goals simp_all [answers]

theorem exec_answers (s : State α) (es : List (Event α)) :
    answers (exec s es).2 = (along finishes s es).map (·.chat) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [exec, along, ih, step_answers]

/--
**На каждую пачку приходит ровно один итог.** Начатые пачки — это те, на которые уже отвечено,
по порядку, и ещё не больше одной текущей.
-/
theorem one_answer_each (es : List (Event α)) :
    (started (exec ({} : State α) es).2).map (·.chat)
      = answers (exec ({} : State α) es).2 ++ ((exec {} es).1.current.toList).map (·.chat) := by
  rw [sessions_never_overlap, exec_answers, List.map_append]

/-- **При остановке предупреждены все,** чья работа не закончена. -/
theorem everyone_is_told (s : State α) (a : Album α) (h : a ∈ unfinished s) :
    a.chat ∈ interrupted s := by
  simp only [interrupted, List.mem_eraseDups, List.mem_map]
  exact ⟨a, h, rfl⟩

/-! ### Бот всегда засыпает -/

/-- Что ещё должно случиться само: сработают таймеры пачек и закончится текущая сессия. -/
def Due (s : State α) : Event α → Prop
  | .photo .. => False
  | .quiet chat timer => ∃ a ∈ s.albums, a.chat = chat ∧ a.timer = timer
  | .finished _ => s.current.isSome

/-- Сколько таких событий осталось. -/
def left (s : State α) : Nat := 2 * s.albums.length + s.queue.length + s.current.toList.length

theorem take_length {chat : Int} {timer : Nat} {as : List (Album α)}
    (h : ∃ a ∈ as, a.chat = chat ∧ a.timer = timer) :
    ∃ b rest, take chat timer as = some (b, rest) ∧ as.length = rest.length + 1 := by
  induction as with
  | nil => simp at h
  | cons b bs ih =>
    simp only [take]
    split
    · exact ⟨b, bs, rfl, rfl⟩
    · rename_i hb
      obtain ⟨a, ha, hc⟩ := h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hc hb
      · obtain ⟨c, rest, ht, hl⟩ := ih ⟨a, ha, hc⟩
        exact ⟨c, b :: rest, by simp [ht], by simp [hl]⟩

theorem due_brings_sleep_closer (s : State α) (e : Event α) (h : Due s e) :
    left (step s e).1 + 1 = left s := by
  cases e with
  | photo update chat item => exact h.elim
  | quiet chat timer =>
    obtain ⟨b, rest, ht, hl⟩ := take_length h
    simp only [step, ht, left]
    split <;> simp_all <;> omega
  | finished outcome =>
    simp only [Due, Option.isSome_iff_exists] at h
    obtain ⟨a, ha⟩ := h
    simp only [step, left]
    split <;> simp_all <;> omega

/-- Случается только то, что должно было случиться само: новых фото нет. -/
def Settling (s : State α) : List (Event α) → Prop
  | [] => True
  | e :: es => Due s e ∧ Settling (step s e).1 es

theorem exec_left (s : State α) (es : List (Event α)) (h : Settling s es) :
    left (exec s es).1 + es.length = left s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have now := due_brings_sleep_closer s e h.1
    have later := ih _ h.2
    simp only [exec, List.length_cons]
    omega

theorem nothing_due_means_idle (s : State α) (ready : Ready s) (h : ∀ e, ¬ Due s e) :
    idle s = true := by
  have hc : s.current = none := by
    cases hc : s.current with
    | none => rfl
    | some a => exact absurd (by simp [Due, hc]) (h (.finished .crashed))
  have ha : s.albums = [] := by
    cases ha : s.albums with
    | nil => rfl
    | cons a as => exact absurd ⟨a, by simp [ha], rfl, rfl⟩ (h (.quiet a.chat a.timer))
  simp [idle, hc, ha, ready hc]

theorem exec_append (s : State α) (xs ys : List (Event α)) :
    (exec s (xs ++ ys)).1 = (exec (exec s xs).1 ys).1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [exec, ih]

/--
**Бот всегда засыпает.** Что бы ни было до этого (`es`), если новых фото нет, то осталось ровно
`left` событий: таймеров и концов сессий. В каком бы порядке они ни шли, после них дел нет.
-/
theorem always_falls_asleep (es rest : List (Event α)) (h : Settling (exec {} es).1 rest) :
    rest.length ≤ left (exec {} es).1 ∧
      (rest.length = left (exec {} es).1 → idle (exec {} (es ++ rest)).1 = true) ∧
      (rest.length < left (exec {} es).1 → ∃ e, Due (exec {} (es ++ rest)).1 e) := by
  have count := exec_left _ rest h
  rw [exec_append]
  refine ⟨by omega, fun all => ?_, fun few => ?_⟩
  · have zero : left (exec (exec {} es).1 rest).1 = 0 := by omega
    simp only [left] at zero
    simp only [idle, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none]
    refine ⟨⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩, ?_⟩
    cases hc : (exec (exec {} es).1 rest).1.current with
    | none => rfl
    | some a => simp [hc] at zero
  · apply Classical.byContradiction
    intro none_
    have ready := exec_ready _ rest (exec_ready ({} : State α) es (fun _ => rfl))
    have asleep := nothing_due_means_idle _ ready (fun e he => none_ ⟨e, he⟩)
    simp only [idle, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at asleep
    have zero : left (exec (exec {} es).1 rest).1 = 0 := by
      simp [left, asleep.1.1, asleep.1.2, asleep.2]
    omega

end LaundryBot.Queue
