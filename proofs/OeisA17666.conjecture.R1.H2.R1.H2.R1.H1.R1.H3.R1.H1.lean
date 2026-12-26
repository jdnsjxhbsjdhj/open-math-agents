import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @Stewasev
-- H1 := ∀ m k : ℕ, m ≤ 300 → Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →     σ 1 (m ^ 2) ≠ k * m ^ 2

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro m _ hm hodd _ _ hcard
  have hne : m ≠ 0 := by rintro rfl; simp at hodd
  have h2 : 2 ^ m.primeFactors.card ≤ m := by
    have hprod : ∏ _p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [Finset.prod_const] at hprod
    exact hprod.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.prod_primeFactors_dvd m))
  have h9 : 9 ≤ m.primeFactors.card := by omega
  have hpow : 2 ^ 9 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by omega) h9
  omega
