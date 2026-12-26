import OMAStatements.S_oeis_a330904

open OMA.S_oeis_a330904 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330904.main := by
  have p (x : ℕ) : balancedTernaryDigitSum x % 2 = x % 2 := by
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      have := ih (x / 3)
      have := ih (x / 3 + 1)
      rw [balancedTernaryDigitSum]
      split_ifs <;> omega
  intro n run
  have b (x : ℕ) (l : n ≤ x) (u : x < n + 5) :
      (Nat.digits 2 x).count 1 % 2 = x % 2 := by
    have a := run ⟨x-n,by omega⟩
    simp only [MatchingDigitSums,Nat.add_sub_of_le l] at a
    have := p x
    omega
  let k := (n + 2) / 4
  have u := b (1+2*(0+2*k)) (by omega) (by omega)
  have v := b (0+2*(1+2*k)) (by omega) (by omega)
  by_cases hk : k = 0
  · simp [hk] at v
  have d := Nat.digits_add 2 one_lt_two
  rw [d,d] at u v <;> simp [hk] at *
  omega
