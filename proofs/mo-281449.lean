import OMAStatements.S_mo_281449

open OMA.S_mo_281449

theorem OMA.solution : type_of% @OMA.S_mo_281449.main := by
  have principal : ∀ (α : Type) (S : RedStruct α) (g : α),
      IsRCA S (down S g) := by
    intro α S g
    exact ⟨S.le_bot g, fun h hy => S.le_trans h hy, fun hx hy => S.join_le hx hy⟩
  have strict : ∀ (α : Type) (S : RedStruct α) (g : α),
      ¬ IsACA S (down S g) := by
    intro α S g h
    exact S.not_jump_le g (h.2 (x := g) (S.le_refl g))
  refine ⟨?_, ?_, strict, ?_, ?_⟩
  · intro α S M h x y
    exact ⟨fun hxy => h.2.2 hxy.1 hxy.2,
      fun hj => ⟨h.2.1 (S.le_join_left x y) hj, h.2.1 (S.le_join_right x y) hj⟩⟩
  · intro α S
    exact ⟨principal α S S.bot, fun M h x hx => h.2.1 hx h.1⟩
  · intro α S M h
    let a := fun n : ℕ => (S.jump^[n]) S.bot
    have step (n : ℕ) : a (n + 1) = S.jump (a n) := by
      exact Function.iterate_succ_apply' S.jump n S.bot
    change (∀ n, a n ∈ M) ∧ (∀ m n, S.le (a m) (a n) ↔ m ≤ n)
    have forward : ∀ m n, m ≤ n → S.le (a m) (a n) := by
      intro m n hmn
      induction hmn with
      | refl => exact S.le_refl _
      | @step n hmn ih =>
        exact S.le_trans ih (by rw [step n]; exact S.le_jump _)
    constructor
    · intro n
      induction n with
      | zero => exact h.1.1
      | succ n ih =>
        rw [step n]
        exact h.2 ih
    · intro m n
      constructor
      · intro hmn
        by_contra hn
        have hnext : n + 1 ≤ m := by omega
        have hback := S.le_trans (forward (n + 1) m hnext) hmn
        rw [step n] at hback
        exact S.not_jump_le _ hback
      · exact forward m n
  · let S : RedStruct ℕ :=
      { le := (· ≤ ·)
        join := max
        bot := 0
        jump := Nat.succ
        le_refl := Nat.le_refl
        le_trans := Nat.le_trans
        le_bot := Nat.zero_le
        le_join_left := le_max_left
        le_join_right := le_max_right
        join_le := max_le
        le_jump := Nat.le_succ
        not_jump_le := Nat.not_succ_le_self }
    exact ⟨ℕ, S, principal ℕ S S.bot, strict ℕ S S.bot,
      ⟨⟨Set.mem_univ _, fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩,
        fun _ => Set.mem_univ _⟩⟩
