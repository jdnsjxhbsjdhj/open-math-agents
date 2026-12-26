import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1

/-!
# Proof of `mo-503713.R1.H2.R1.H3.R1.H1`

Evaluating `X ^ (2 * n + 1) - X ^ n * S - 2 * S ^ 2 = ∏ j, (X - C (t j))` at `t i` yields
`t i ^ (2 * n + 1) - t i ^ n * S.eval (t i) - 2 * S.eval (t i) ^ 2 = 0`. Completing the square
gives `(4 * S.eval (t i) + t i ^ n) ^ 2 = (t i ^ n) ^ 2 * (8 * t i + 1)`. Cancelling the square
of `t i ^ n ≠ 0` produces an odd integer `q` with `4 * S.eval (t i) + t i ^ n = q * t i ^ n` and
`q ^ 2 = 8 * t i + 1`, so `y i = (q - 1) / 2` satisfies all three conclusions.
-/

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1.H1 := by
  intro n S _ t ht0 _ hpoly
  have hex : ∀ i : Fin (2 * n + 1), ∃ yi : ℤ,
      (yi ≠ 0 ∧ yi ≠ -1) ∧ yi * (yi + 1) / 2 = t i ∧ 2 * S.eval (t i) = yi * (t i) ^ n := by
    intro i
    have hev := congrArg (Polynomial.eval (t i)) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_prod, Polynomial.eval_C] at hev
    have hprod0 : (∏ j : Fin (2 * n + 1), (t i - t j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (t i))
    rw [hprod0] at hev
    set a : ℤ := (t i) ^ n
    set s : ℤ := S.eval (t i)
    have ha : a ≠ 0 := pow_ne_zero n (ht0 i)
    have hpow2 : (t i) ^ (2 * n + 1) = a ^ 2 * t i := by
      dsimp only [a]
      rw [pow_succ, pow_mul']
    have hsq : (4 * s + a) ^ 2 = a ^ 2 * (8 * t i + 1) := by
      rw [hpow2] at hev
      linarith
    have hdvd2 : a ^ 2 ∣ (4 * s + a) ^ 2 := ⟨8 * t i + 1, hsq⟩
    have hdvd : a ∣ 4 * s + a := by
      rw [← Int.natAbs_dvd_natAbs] at hdvd2 ⊢
      simp only [Int.natAbs_pow] at hdvd2 ⊢
      exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2
    obtain ⟨q, hq⟩ := hdvd
    have hqsq : q ^ 2 = 8 * t i + 1 := by
      have h1 : a ^ 2 * q ^ 2 = a ^ 2 * (8 * t i + 1) := by
        calc a ^ 2 * q ^ 2 = (a * q) ^ 2 := by ring
          _ = (4 * s + a) ^ 2 := by rw [hq]
          _ = a ^ 2 * (8 * t i + 1) := hsq
      exact mul_left_cancel₀ (pow_ne_zero 2 ha) h1
    have hq_odd : q % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q with h0 | h1
      · exfalso
        have hq2 : q = 2 * (q / 2) := by omega
        have h4 : (2 * (q / 2)) ^ 2 = 8 * t i + 1 := by rwa [← hq2]
        have h4' : 4 * (q / 2) ^ 2 = 8 * t i + 1 := by linarith
        omega
      · exact h1
    refine ⟨(q - 1) / 2, ?_, ?_, ?_⟩
    · have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
      have htri : ((q - 1) / 2) * (((q - 1) / 2) + 1) = 2 * t i := by
        have h1 : (2 * ((q - 1) / 2) + 1) ^ 2 = 8 * t i + 1 := by rwa [← hqeq]
        linarith
      have hti := ht0 i
      constructor <;> intro h0 <;> rw [h0] at htri <;> omega
    · have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
      have htri : ((q - 1) / 2) * (((q - 1) / 2) + 1) = 2 * t i := by
        have h1 : (2 * ((q - 1) / 2) + 1) ^ 2 = 8 * t i + 1 := by rwa [← hqeq]
        linarith
      omega
    · have hqeq : q = 2 * ((q - 1) / 2) + 1 := by omega
      have hlin : 4 * s + a = a * (2 * ((q - 1) / 2) + 1) := by rwa [← hqeq]
      linarith
  choose y hy1 hy2 hy3 using hex
  exact ⟨y, hy1, hy2, hy3⟩
