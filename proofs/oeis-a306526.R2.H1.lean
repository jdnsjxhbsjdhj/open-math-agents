import OMAReductions.R_oeis_a306526_R2

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_oeis_a306526_R2.H1 := by
  intro b L U M hL hLU hlo hhi hmid
  have step (k : ℕ) : (k + 1).primeCounting = k.primeCounting +
      if (k + 1).Prime then 1 else 0 := Nat.count_succ _ _
  have mono (j k : ℕ) (h : j ≤ k) : k.primeCounting + j ≤ j.primeCounting + k := by
    induction k, h using Nat.le_induction
    · rfl
    · rw [step]; split_ifs <;> omega
  have := hlo L hL le_rfl
  have := hhi U le_rfl
  have := hmid L le_rfl hLU.le
  have := hmid U hLU.le le_rfl
  constructor
  · rintro ⟨c, ⟨-, hS⟩, -, hT⟩ ⟨p, hp, he⟩
    have := mono p L
    have := mono U p
    have := hmid p
    have := hmid (p - 1)
    have := step (p - 1)
    rw [show p - 1 + 1 = p by omega, if_pos hp] at this
    have : c ≤ p - 1 := hS ⟨by omega, by omega⟩
    have : p ≤ c := hT (by omega : (_ : ℕ) ≤ _)
    omega
  · intro hno
    obtain ⟨c, hc, hmin⟩ := Nat.findX
      (⟨U, hLU, fun _ => by omega⟩ : ∃ k, L < k ∧ (k ≤ U → k.primeCounting + M ≤ k + 1))
    have := hmin U
    have := hmin (c - 1)
    have := hlo (c - 1)
    have := hmid (c - 1)
    have := hmid c
    have := Nat.monotone_primeCounting (c.sub_le 1)
    have : c.primeCounting + M = c + 1 ∧ c ≤ U := by omega
    refine ⟨c, ⟨⟨by omega, by omega⟩, ?_⟩, (by omega : (_ : ℕ) ≤ _), ?_⟩
    · rintro k ⟨h1, _⟩
      have := hmin k
      have := hlo k h1
      have := hmid k
      omega
    · rintro k (hk : (_ : ℕ) ≤ _)
      have := hhi k
      have := hmid k
      have := mono (c + 1) k
      have := step c
      split_ifs at this with hp
      · exact hno.elim ⟨c + 1, hp, by omega⟩
      · omega
