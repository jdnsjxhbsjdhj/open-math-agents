import OMAReductions.R_oeis_a208059_R1_H2_R1
import Mathlib

open OMA.S_oeis_a208059

private lemma quiet_of_zero {n k₀ : ℕ} (hk : (state n k₀).1 = 0) :
    ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
      ∀ i ≤ (state n t).2.length,
        (∀ j ≤ t + i, (state n j).1 ≠ 0) → (state n (t + i)).1.natAbs ≤ M := by
  refine ⟨0, fun T => ⟨max T k₀, le_max_left T k₀, fun i _ hno => ?_⟩⟩
  have hk_le : k₀ ≤ max T k₀ + i := by
    have := le_max_right T k₀
    omega
  exact False.elim (hno k₀ hk_le hk)

theorem OMA.solution : OMA.R_oeis_a208059_R1_H2_R1.H1 := by
  intro n hn
  interval_cases n
  · exact quiet_of_zero (k₀ := 0) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 1) (by decide)
  · exact quiet_of_zero (k₀ := 3) (by decide)
