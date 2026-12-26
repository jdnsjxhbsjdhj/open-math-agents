import OMAStatements.S_mo_309630
import Mathlib

open MeasureTheory

namespace OMA.P_mo_309630

open OMA.S_mo_309630

lemma lintegral_linear {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LinearMap.det A.toLinearMap ≠ 0) (f : EuclideanSpace ℝ (Fin n) → ENNReal) :
    ∫⁻ x, f (A x) = ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| * ∫⁻ y, f y := by
  let e := (LinearMap.equivOfDetNeZero A.toLinearMap hA).toContinuousLinearEquiv.toHomeomorph
  have he : ⇑e.toMeasurableEquiv = fun x => A x := rfl
  have hmap : Measure.map e.toMeasurableEquiv volume
      = ENNReal.ofReal |(LinearMap.det A.toLinearMap)⁻¹| • volume := by
    rw [he]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hA
  have h := lintegral_map_equiv (μ := volume) f e.toMeasurableEquiv
  rw [hmap, lintegral_smul_measure] at h
  rw [he] at h
  simpa using h.symm

lemma pull_dil {n k : ℕ} (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k) (x : EuclideanSpace ℝ (Fin n)) :
    pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω x
      = t ^ k • ω (t • x) := by
  unfold pullback
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply]
  have := (ω (t • x)).toContinuousMultilinearMap.map_smul_univ (fun _ => t) v
  simpa [Function.comp_def] using this

lemma det_dil (n : ℕ) (t : ℝ) :
    LinearMap.det (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap
      = t ^ n := by
  have : (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap
      = t • LinearMap.id := rfl
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

lemma energy_dil {n k : ℕ} {p : ℝ} (hp : 0 ≤ p) {t : ℝ} (ht : 0 < t)
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k) :
    energy p (pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω)
      = ENNReal.ofReal (t ^ (p * k - n)) * energy p ω := by
  unfold energy
  have hd : LinearMap.det (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap
      ≠ 0 := by rw [det_dil]; positivity
  have h1 : ∀ x, ‖pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω x‖ₑ ^ p
      = ENNReal.ofReal (t ^ (p * k)) *
        ‖ω ((t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x)‖ₑ ^ p := by
    intro x
    rw [pull_dil, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp,
      Real.enorm_of_nonneg (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, mul_comm (k : ℝ) p]
    rfl
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_linear _ hd (fun y => ‖ω y‖ₑ ^ p), det_dil, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv]

end OMA.P_mo_309630

theorem OMA.solution : type_of% @OMA.S_mo_309630.main := by
  refine ⟨?_, ?_⟩
  · intro n k hk A K hA hK ω
    unfold OMA.S_mo_309630.energy
    set p : ℝ := (n : ℝ) / k with hp
    have hp0 : 0 ≤ p := by positivity
    have hkp : (k : ℝ) * p = n := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [hp]; field_simp
    have h1 : ∀ x, ‖OMA.S_mo_309630.pullback A ω x‖ₑ ^ p
        ≤ ENNReal.ofReal (‖A‖ ^ n) * ‖ω (A x)‖ₑ ^ p := by
      intro x
      have hb : ‖OMA.S_mo_309630.pullback A ω x‖ ≤ ‖A‖ ^ k * ‖ω (A x)‖ := by
        have := ContinuousAlternatingMap.norm_compContinuousLinearMap_le (ω (A x)) A
        rw [Fintype.card_fin, mul_comm] at this
        exact this
      have hb' : ‖OMA.S_mo_309630.pullback A ω x‖ₑ
          ≤ ENNReal.ofReal (‖A‖ ^ k) * ‖ω (A x)‖ₑ := by
        rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hb
      refine le_trans (ENNReal.rpow_le_rpow hb' hp0) (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _), hkp, Real.rpow_natCast]
    refine le_trans (lintegral_mono h1) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      OMA.P_mo_309630.lintegral_linear A hA (fun y => ‖ω y‖ₑ ^ p), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hpos : 0 < |LinearMap.det A.toLinearMap| := abs_pos.mpr hA
    rw [abs_inv, ← div_eq_mul_inv, div_le_iff₀ hpos]
    exact hK
  · rintro n k p hp ω h0 htop ⟨C, hC, hb⟩
    by_contra hne
    have he : p * k - n ≠ 0 := sub_ne_zero.mpr hne
    set M : ℝ := C.toReal + 1 with hM
    have hM0 : 0 < M := by positivity
    set t : ℝ := M ^ (p * k - n)⁻¹ with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hM0 _
    have htM : t ^ (p * k - n) = M := Real.rpow_inv_rpow hM0.le he
    have h := hb t ht0
    rw [OMA.P_mo_309630.energy_dil hp ht0, htM,
      ENNReal.mul_le_mul_iff_left h0 htop] at h
    have := ENNReal.toReal_mono hC h
    rw [ENNReal.toReal_ofReal hM0.le] at this
    linarith
