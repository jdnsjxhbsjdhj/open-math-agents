import OMAStatements.S_mo_138807
import Mathlib

namespace OMA_Helpers
open scoped RealInnerProductSpace
open OMA.S_mo_138807

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma posdet (B : F →L[ℝ] F →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (u v : F) (h : LinearIndependent ℝ ![u, v]) :
    0 < B u u * B v v - B u v ^ 2 := by
  have hu : u ≠ 0 := by simpa using h.ne_zero 0
  have hA := hp u hu
  have hw : (-(B u v)) • u + (B u u) • v ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.1 h _ _ h0).2
    exact hA.ne' this
  have h1 := hp _ hw
  have h2 : B ((-(B u v)) • u + (B u u) • v) ((-(B u v)) • u + (B u u) • v)
      = B u u * (B u u * B v v - B u v ^ 2) := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hs v u]
    ring
  rw [h2] at h1
  exact pos_of_mul_pos_right h1 hA.le

lemma isl (u v : F) : (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) u v = ⟪u, v⟫ := rfl

lemma gram (u v : F) (h : LinearIndependent ℝ ![u, v]) :
    0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 :=
  posdet (innerSL ℝ) (fun u v => real_inner_comm v u)
    (fun _ hu => real_inner_self_pos.2 hu) u v h

lemma gdet (u v : F) (p q : ℝ) :
    ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 ≤
    (⟪u, u⟫ + p * p) * (⟪v, v⟫ + q * q) - (⟪u, v⟫ + p * q) ^ 2 := by
  have h : 0 ≤ ⟪p • v - q • u, p • v - q • u⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v] at h
  nlinarith

lemma fd (a : ℝ) : fderiv ℝ (paraboloid a : F → ℝ) = fun x => (a • innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) x := by
  funext x
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2))
  have h2 : HasFDerivAt (paraboloid a : F → ℝ) _ x := h
  rw [h2.fderiv]
  ext u
  simp
  ring

lemma hs (a : ℝ) (x u v : F) : hess (paraboloid a) x u v = a * ⟪u, v⟫ := by
  unfold hess
  rw [fd, ContinuousLinearMap.fderiv]
  rfl

lemma great (a : ℝ) (h : ∃ u v : F, LinearIndependent ℝ ![u, v]) :
    IsGreatest (curvatures (paraboloid a : F → ℝ)) (a ^ 2) := by
  constructor
  · obtain ⟨u, v, h⟩ := h
    refine ⟨0, u, v, h, ?_⟩
    have hG := gram u v h
    unfold K g
    rw [hs, hs, hs, fd]
    simp only [map_zero, ContinuousLinearMap.zero_apply, norm_zero]
    rw [div_eq_iff (by simpa using hG.ne')]
    ring
  · rintro k ⟨x, u, v, h, rfl⟩
    have hG := gram u v h
    unfold K g
    rw [hs, hs, hs]
    have h1 := gdet u v (fderiv ℝ (paraboloid a) x u) (fderiv ℝ (paraboloid a) x v)
    set G := (⟪u, u⟫ + fderiv ℝ (paraboloid a) x u * fderiv ℝ (paraboloid a) x u) * (⟪v, v⟫ + fderiv ℝ (paraboloid a) x v * fderiv ℝ (paraboloid a) x v) - (⟪u, v⟫ + fderiv ℝ (paraboloid a) x u * fderiv ℝ (paraboloid a) x v) ^ 2
    have hN : 0 ≤ ‖fderiv ℝ (paraboloid a) x‖ ^ 2 := by positivity
    have hG' := hG.trans_le h1
    rw [div_le_iff₀ (by positivity)]
    have h3 : G ≤ (1 + ‖fderiv ℝ (paraboloid a) x‖ ^ 2) * G := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg a)
    linarith

end OMA_Helpers

open OMA.S_mo_138807 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_138807.main := by
  intro F _ _ _
  refine ⟨fun f hf hp => ⟨fun x u v h => ?_, fun x u => ?_, ?_⟩, fun hex => ⟨fun a ha => ⟨fun x u hu => ?_, great a hex⟩, fun a b ha hb hab => ?_⟩⟩
  · have hsym : IsSymmSndFDerivAt ℝ f x :=
      hf.contDiffAt.isSymmSndFDerivAt (by simp)
    have h1 := posdet (fderiv ℝ (fderiv ℝ f) x) (fun u v => hsym u v) (hp x) u v h
    have h2 := (gram u v h).trans_le (gdet u v (fderiv ℝ f x u) (fderiv ℝ f x v))
    unfold K g
    exact div_pos h1 (mul_pos (by positivity) h2)
  · unfold g
    rw [real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg (fderiv ℝ f x u)]
  · exact (isClosed_eq continuous_snd (hf.continuous.comp continuous_fst)).isComplete
  · rw [hs]
    exact mul_pos ha (real_inner_self_pos.2 hu)
  · have h1 := great a hex
    rw [hab] at h1
    have h2 := h1.unique (great b hex)
    exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 h2
