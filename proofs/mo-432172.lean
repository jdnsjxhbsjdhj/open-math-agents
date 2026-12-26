import OMAStatements.S_mo_432172

open OMA.S_mo_432172

theorem OMA.solution : type_of% @OMA.S_mo_432172.main := by
  intro a b common p q handles ha hb hc
  have sign : ∀ n : ℕ, (-1 : ℤ)^n = if Even n then 1 else -1 := by
    intro n
    split
    · rename_i h
      exact h.neg_one_pow
    · rename_i h
      exact (Nat.not_even_iff_odd.mp h).neg_one_pow
  have parity : ∀ l : List ℕ, (l.map (fun k => (-1 : ℤ)^k)).sum % 2 = (l.length : ℤ) % 2 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [sign k]
      split <;> omega
  specialize parity handles
  rw [sign p] at ha
  rw [sign q] at hb
  constructor
  · rw [Nat.even_iff]
    split at ha <;> split at hb <;> omega
  · by_cases hp : Even p <;> by_cases hq : Even q <;> simp [hp, hq] at ha hb ⊢ <;> omega
