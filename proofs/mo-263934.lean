import OMAStatements.S_mo_263934
import Mathlib

open OMA.S_mo_263934

private lemma det_skew4 (a b c d e f : ℝ) :
    (skew4 a b c d e f).det = (a * f - b * e + c * d) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove]
  simp [skew4, Fin.lt_def]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_263934.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact 4x4 skew determinant = Pfaffian^2
    intro a b c d e f K
    exact det_skew4 (a + K) b c d e f
  · -- (2) Nondegeneracy for all sufficiently large K
    intro a b c d e f hf
    refine ⟨(|b * e - c * d| + 1) / |f| - a, fun K hK => ?_⟩
    rw [det_skew4]
    refine pow_ne_zero 2 ?_
    intro h0
    have heq : (a + K) * f = b * e - c * d := by linarith
    have habs : |(a + K) * f| = |b * e - c * d| := by rw [heq]
    rw [abs_mul] at habs
    have hfp : 0 < |f| := abs_pos.mpr hf
    have hlt : |b * e - c * d| + 1 < (a + K) * |f| := by
      have : (|b * e - c * d| + 1) / |f| < a + K := by linarith
      exact (div_lt_iff₀ hfp).mp this
    have hak_pos : 0 < a + K := by
      have : 0 < (|b * e - c * d| + 1) / |f| := by positivity
      linarith
    rw [abs_of_pos hak_pos] at habs
    linarith
  · -- (3) Riemann-Hurwitz genus lower bound
    intro gC gB d R hgB hd hRH
    have hmul : 2 * gB - 2 ≤ d * (2 * gB - 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · -- (4) Thurston tameness quadratic positivity
    intro α β M K hα hβ hK h v hhv
    have hdisc : 0 < 4 * α * (K * β) - M ^ 2 := by linarith
    have hsq : 4 * α * (α * v ^ 2 - M * |h| * |v| + K * β * h ^ 2) =
        (2 * α * |v| - M * |h|) ^ 2 + (4 * α * (K * β) - M ^ 2) * h ^ 2 := by
      rw [← sq_abs v, ← sq_abs h]
      ring
    have hrhs : 0 < (2 * α * |v| - M * |h|) ^ 2 + (4 * α * (K * β) - M ^ 2) * h ^ 2 := by
      by_cases hh0 : h = 0
      · subst hh0
        have hv0 : v ≠ 0 := hhv.resolve_left (not_not.mpr rfl)
        simp only [abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') (abs_ne_zero.mpr hv0))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdisc (sq_pos_of_ne_zero hh0))
    rw [← hsq] at hrhs
    exact pos_of_mul_pos_right hrhs (by positivity)
  · -- (5) Existence of tameness threshold K0
    intro α β M hα hβ
    refine ⟨M ^ 2 / (4 * α * β), fun K hK h v hhv => ?_⟩
    have h4 : 0 < 4 * α * β := by positivity
    have hKM : M ^ 2 < 4 * α * β * K := by
      have := (div_lt_iff₀ h4).mp hK
      linarith
    have hdisc : 0 < 4 * α * (K * β) - M ^ 2 := by linarith
    have hsq : 4 * α * (α * v ^ 2 - M * |h| * |v| + K * β * h ^ 2) =
        (2 * α * |v| - M * |h|) ^ 2 + (4 * α * (K * β) - M ^ 2) * h ^ 2 := by
      rw [← sq_abs v, ← sq_abs h]
      ring
    have hrhs : 0 < (2 * α * |v| - M * |h|) ^ 2 + (4 * α * (K * β) - M ^ 2) * h ^ 2 := by
      by_cases hh0 : h = 0
      · subst hh0
        have hv0 : v ≠ 0 := hhv.resolve_left (not_not.mpr rfl)
        simp only [abs_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα.ne') (abs_ne_zero.mpr hv0))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdisc (sq_pos_of_ne_zero hh0))
    rw [← hsq] at hrhs
    exact pos_of_mul_pos_right hrhs (by positivity)
