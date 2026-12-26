import OMAReductions.R_oeis_a186265_R2_H1_R1

-- Credit: @remuonageru
-- The sibling upper-prime step also uses the zero at 311.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375036
open OMA.S_oeis_a186265

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma bounded_zeros :
    u 311 = 0 ∧ ∀ j ∈ Finset.Icc 107 311, u j = 0 → Nat.Prime j := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a186265_R2_H1_R1.H1 := by
  intro x y hx _ hy _ _ hz hnext _ _
  have htop : y ≤ 311 := by
    by_contra! h
    exact hnext 311 (by omega) h bounded_zeros.1
  exact bounded_zeros.2 y (Finset.mem_Icc.mpr ⟨hy, htop⟩) hz
