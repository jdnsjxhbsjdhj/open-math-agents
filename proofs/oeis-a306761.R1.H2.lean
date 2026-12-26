import OMAReductions.R_oeis_a306761_R1

theorem OMA.solution : OMA.R_oeis_a306761_R1.H2 := by
  intro n k member even
  by_cases zero : k = 0
  · simp [zero]
  have quotient (p : ℕ) (hp : p.Prime) (hd : p ∣ k) : k / p ≡ k [MOD 9] := by
    calc
      (k / p) % 9 = (Nat.digits 10 (k / p)).sum % 9 := Nat.modEq_nine_digits_sum _
      _ = (Nat.digits 10 k).sum % 9 := by rw [member.2 p (hp.mem_primeFactors hd zero)]
      _ = k % 9 := (Nat.modEq_nine_digits_sum k).symm
  have twice := (quotient 2 Nat.prime_two even.two_dvd).mul_left 2
  rw [Nat.mul_div_cancel' even.two_dvd, two_mul] at twice
  have hk : k ≡ 0 [MOD 9] := Nat.ModEq.add_left_cancel' k (by simpa using twice.symm)
  have nine : 9 ∣ k := Nat.modEq_zero_iff_dvd.mp hk
  have three : 3 ∣ k := dvd_trans (by decide : 3 ∣ 9) nine
  have third := Nat.modEq_zero_iff_dvd.mp ((quotient 3 Nat.prime_three three).trans hk)
  simpa [Nat.mul_div_cancel' three] using Nat.mul_dvd_mul_left 3 third
