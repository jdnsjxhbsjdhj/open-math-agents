import OMAStatements.S_mo_229385
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

open OMA.S_mo_229385
open MeasureTheory

namespace OMA.P_mo_229385

theorem diagonal {ι : Type} [DecidableEq ι] (s : ℝ) (scale : ι → ℕ)
    (i k : ι) (a b : ℝ) :
    sobolevInner s scale (a • waveletBasis i) (b • waveletBasis k) =
      if i = k then (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * a * b else 0 := by
  unfold sobolevInner
  rw [tsum_eq_single i]
  · by_cases h : i = k
    · subst k
      simp [waveletBasis, Pi.smul_apply, smul_eq_mul]
    · simp [h, waveletBasis, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h]
  · intro j hj
    simp [waveletBasis, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj]

theorem normalize_weight (t : ℝ) :
    (2 : ℝ) ^ (2 * t) * (2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t) = 1 := by
  have h : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_add h, ← Real.rpow_add h]
  rw [show 2 * t + -t + -t = 0 by ring, Real.rpow_zero]

end OMA.P_mo_229385

open OMA.P_mo_229385

theorem OMA.solution : type_of% @OMA.S_mo_229385.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ s scale i k
    constructor
    · simpa using diagonal s scale i k 1 1
    · unfold rescaledWavelet
      rw [diagonal]
      split_ifs with h
      · subst k
        rw [show 2 * (scale i : ℝ) * s = 2 * ((scale i : ℝ) * s) by ring]
        exact normalize_weight _
      · rfl
  · intro X ι _ μ s scale c Ψ F hInt hNorm
    let w : ι → ℝ := fun i => (2 : ℝ) ^ (2 * (scale i : ℝ) * s)
    change (∫ x, (Real.sqrt (∑ i ∈ F, w i * (c i * Ψ i x) ^ 2)) ^ 2 ∂μ) =
      ∑ i ∈ F, w i * (c i) ^ 2
    calc
      _ = ∫ x, ∑ i ∈ F, (w i * (c i) ^ 2) * (Ψ i x) ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _))]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [integral_finsetSum F (f := fun i x => (w i * (c i) ^ 2) * (Ψ i x) ^ 2)
          (fun i hi => (hInt i hi).const_mul _)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_const_mul, hNorm i hi, mul_one]
  · intro X ι _ _ μ s scale c Ψ hMeas hNorm
    let w : ι → ℝ := fun i => (2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i) ^ 2
    have hw (i : ι) : 0 ≤ w i :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)
    have hTerm (i : ι) (x : X) :
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (scale i : ℝ) * s) * (c i * Ψ i x) ^ 2) =
          ENNReal.ofReal (w i) * ENNReal.ofReal ((Ψ i x) ^ 2) := by
      rw [← ENNReal.ofReal_mul (hw i)]
      congr 1
      dsimp only [w]
      ring
    have hm (i : ι) : Measurable (fun x => ENNReal.ofReal ((Ψ i x) ^ 2)) :=
      ((hMeas i).pow_const 2).ennreal_ofReal
    simp_rw [hTerm]
    rw [lintegral_tsum (f := fun i x => ENNReal.ofReal (w i) * ENNReal.ofReal ((Ψ i x) ^ 2))
      (fun i => (measurable_const.mul (hm i)).aemeasurable)]
    congr 1
    funext i
    rw [lintegral_const_mul _ (hm i), hNorm i, mul_one]
