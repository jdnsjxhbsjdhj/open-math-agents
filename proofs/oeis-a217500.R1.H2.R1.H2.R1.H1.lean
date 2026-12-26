import OMAReductions.R_oeis_a217500_R1_H2_R1_H2_R1

-- Step oeis-a217500.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a217500.R1.H2.R1.H2.R1
-- Credit: @k-karthik-pai
-- H1 := ∀ p : ℕ, 2015 ≤ p → p ≤ 3015 → p.Prime → p % 3 = 2 → ¬ (2 * p + 1).Prime →     (∃ y : ℕ, y ^ 2 = 2 * p + 1299) →     ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem OMA.solution : OMA.R_oeis_a217500_R1_H2_R1_H2_R1.H1 := by
  rintro p hp1 hp2 hp hp3 h2p ⟨y, hy⟩
  exfalso
  have hy1 : 73 ≤ y := by nlinarith
  have hy2 : y ≤ 85 := by nlinarith
  interval_cases y
  · have : p = 2015 := by omega
    subst this; exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · have : p = 2315 := by omega
    subst this; exact absurd hp (by norm_num)
  · omega
  · have : p = 2471 := by omega
    subst this; exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · have : p = 2795 := by omega
    subst this; exact absurd hp (by norm_num)
  · omega
  · have : p = 2963 := by omega
    subst this; exact h2p (by norm_num)

