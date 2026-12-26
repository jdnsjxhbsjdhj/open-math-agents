import OMAStatements.S_mo_81597
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_81597

lemma lin3 (f : ℝ × ℝ × ℝ →L[ℝ] ℝ) (a b c : ℝ) :
    f (a, b, c) = a * f (1, 0, 0) + b * f (0, 1, 0) + c * f (0, 0, 1) := by
  have h : ((a, b, c) : ℝ × ℝ × ℝ) =
      a • ((1, 0, 0) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) + c • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]

lemma lin2 (f : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    f (a, b) = a * f (1, 0) + b * f (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    simp
  rw [h, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]

lemma comp_d (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (hF : Differentiable ℝ F)
    (hp : Differentiable ℝ p) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => F (z.1, z.2, p z))
      ((fderiv ℝ F (z.1, z.2, p z)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z)))) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => (z.1, z.2, p z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ p z))) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hp z).hasFDerivAt)
  exact HasFDerivAt.comp z (hF (z.1, z.2, p z)).hasFDerivAt h1

lemma part1 (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ)
    (hL : Differentiable ℝ L) (hq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p)
    (z : ℝ × ℝ) : fderiv ℝ (hilbA L p) z (0, 1) - fderiv ℝ (hilbB L p) z (1, 0) =
        fderiv ℝ L (z.1, z.2, p z) (0, 1, 0) - fderiv ℝ (Lq L) (z.1, z.2, p z) (1, 0, 0)
        - p z * fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 1, 0)
        - fderiv ℝ (Lq L) (z.1, z.2, p z) (0, 0, 1) * fderiv ℝ p z (1, p z) := by
  have hB := comp_d (Lq L) p hq hp z
  have hA := (comp_d L p hL hp z).sub ((hp z).hasFDerivAt.mul hB)
  have eA : fderiv ℝ (hilbA L p) z = _ := HasFDerivAt.fderiv hA
  have eB : fderiv ℝ (hilbB L p) z = _ := HasFDerivAt.fderiv hB
  rw [eA, eB, lin2 (fderiv ℝ p z) 1 (p z)]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rw [lin3 (fderiv ℝ L (z.1, z.2, p z)) 0 1, lin3 (fderiv ℝ (Lq L) (z.1, z.2, p z)) 0 1 (fderiv ℝ p z (0, 1)),
    lin3 (fderiv ℝ (Lq L) (z.1, z.2, p z)) 1 0 (fderiv ℝ p z (1, 0))]
  have : fderiv ℝ L (z.1, z.2, p z) (0, 0, 1) = Lq L (z.1, z.2, p z) := rfl
  rw [this]
  ring

lemma along (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ)
    (hq : Differentiable ℝ (Lq L)) (hp : Differentiable ℝ p)
    (u : ℝ → ℝ) (x : ℝ) (hu : HasDerivAt u (p (x, u x)) x) :
    HasDerivAt (fun t => Lq L (t, u t, p (t, u t)))
      (fderiv ℝ (Lq L) (x, u x, p (x, u x)) (1, 0, 0)
        + p (x, u x) * fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 1, 0)
        + fderiv ℝ (Lq L) (x, u x, p (x, u x)) (0, 0, 1)
          * fderiv ℝ p (x, u x) (1, p (x, u x))) x := by
  have h := (comp_d (Lq L) p hq hp (x, u x)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk hu)
  refine HasDerivAt.congr_deriv h ?_
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [lin3 _ 1 (p (x, u x))]
  ring

lemma alongS (L : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ → ℝ) (S : ℝ × ℝ → ℝ)
    (hS : ∀ z : ℝ × ℝ, HasFDerivAt S (hilbA L p z • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hilbB L p z • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
    (v : ℝ → ℝ) (x d : ℝ) (hv : HasDerivAt v d x) :
    HasDerivAt (fun t => S (t, v t)) (hilbA L p (x, v x) + hilbB L p (x, v x) * d) x := by
  have h := (hS (x, v x)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk hv)
  refine HasDerivAt.congr_deriv h ?_
  simp

end OMA_Helpers

open OMA.S_mo_81597 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_81597.main := by
  refine ⟨fun L p hL hq hp z => part1 L p hL hq hp z, ?_, ?_⟩
  · intro L p hL hq hp hex
    constructor
    · intro h u hu x
      refine (along L p hq hp u x (hu x)).congr_deriv ?_
      have h1 := part1 L p hL hq hp (x, u x)
      rw [h (x, u x)] at h1
      dsimp only at h1
      linarith
    · intro h z
      obtain ⟨u, huz, hu⟩ := hex z
      have h1 := part1 L p hL hq hp z
      have h2 := (along L p hq hp u z.1 (hu z.1)).unique (h u hu z.1)
      rw [huz] at h2
      have hz : ((z.1, z.2) : ℝ × ℝ) = z := rfl
      rw [hz] at h2
      linarith
  · intro L p S hL hp hS hE u v v' a b hab hu hv hv' hva hvb
    have cu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
    have cv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
    have h1 : ∫ x in a..b, L (x, u x, p (x, u x)) = S (b, u b) - S (a, u a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => S (t, u t)) ?_ ?_
      · intro x _
        refine (alongS L p S hS u x _ (hu x)).congr_deriv ?_
        simp only [hilbA, hilbB]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : S (b, v b) - S (a, v a) ≤ ∫ x in a..b, L (x, v x, v' x) := by
      refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun t => S (t, v t)) hab
        (fun x _ => (alongS L p S hS v x _ (hv x)).continuousAt.continuousWithinAt)
        (fun x _ => (alongS L p S hS v x _ (hv x)).hasDerivWithinAt)
        (Continuous.integrableOn_Icc (by fun_prop)) ?_
      intro x _
      have := hE x (v x) (v' x)
      simp only [hilbA, hilbB, excess] at this ⊢
      linarith
    rw [h1, ← hva, ← hvb]
    exact h2
