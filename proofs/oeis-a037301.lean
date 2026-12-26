import OMAStatements.S_oeis_a037301

open OMA.S_oeis_a037301 in
theorem OMA.solution : type_of% @OMA.S_oeis_a037301.main := by
  refine ⟨fun n run => ?_, by unfold equalDigitSums; decide⟩
  have p (x : ℕ) (l : n ≤ x) (u : x < n + 5) : (Nat.digits 2 x).sum % 2 = x % 2 := by
    have a := run (x - n) (by omega)
    rw [Nat.add_sub_of_le l] at a
    rw [show (Nat.digits 2 x).sum = _ from a]
    exact (Nat.modEq_digits_sum 2 3 (by decide) x).symm
  let k := (n + 2) / 4
  have u := p (1+2*(0+2*k)) (by omega) (by omega)
  have v := p (0+2*(1+2*k)) (by omega) (by omega)
  by_cases hk : k = 0
  · simp [hk] at v
  have d := Nat.digits_add 2 one_lt_two
  rw [d,d] at u v <;> simp [hk] at *
  omega
