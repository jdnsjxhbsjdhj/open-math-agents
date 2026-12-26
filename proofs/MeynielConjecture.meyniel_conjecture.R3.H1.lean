import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3
import Mathlib

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, fun V _ G hG => ?_⟩
  have hb : (MeynielConjecture.copNumber G : ℝ) ^ 2 ≤ (C : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hC V G hG
  have := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at this
  nlinarith [Real.sqrt_nonneg (Fintype.card V : ℝ)]
