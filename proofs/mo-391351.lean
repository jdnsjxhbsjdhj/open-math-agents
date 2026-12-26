import OMAStatements.S_mo_391351
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_391351 MeasureTheory
open scoped ContDiff

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

lemma cliffSum (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (H : Fin n → Fin n → S) (hH : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, γ i (γ j (H i j)) = -∑ i, H i i := by
  have h1 : ∑ i, ∑ j, γ i (γ j (H i j)) = ∑ i, ∑ j, γ j (γ i (H i j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hH]
  have h2 : ∑ i, ∑ j, γ i (γ j (H i j)) + ∑ i, ∑ j, γ j (γ i (H i j))
      = (-2 : ℝ) • ∑ i, H i i := by
    simp only [← Finset.sum_add_distrib, h, Finset.smul_sum]
    simp
  rw [← h1, ← two_smul ℝ] at h2
  have h3 := congrArg (fun t => (2⁻¹ : ℝ) • t) h2
  simp only [smul_smul] at h3
  norm_num at h3
  exact h3

lemma real_smul (g : S →L[ℂ] S) (r : ℝ) (s : S) : g (r • s) = r • g s :=
  (g.restrictScalars ℝ).map_smul r s

lemma cliff_sq (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (v : EuclideanSpace ℝ (Fin n)) (s : S) :
    cliff γ v (cliff γ v s) = -((‖v‖ ^ 2 : ℝ) • s) := by
  have := cliffSum γ h (fun i j => (v i * v j) • s) (fun i j => by simp only [mul_comm])
  rw [← Finset.sum_smul] at this
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]
  rw [← this]
  unfold cliff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [real_smul, smul_smul]

lemma cliff_norm (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (h' : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (v : EuclideanSpace ℝ (Fin n)) (s : S) : ‖cliff γ v s‖ = ‖v‖ * ‖s‖ := by
  have hs : ∀ t, inner ℂ (cliff γ v s) t = -inner ℂ s (cliff γ v t) := by
    intro t
    unfold cliff
    rw [sum_inner, inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, h']
    simp
  have h1 := hs (cliff γ v s)
  rw [cliff_sq γ h, inner_neg_right, neg_neg, ← Complex.coe_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖cliff γ v s‖ ^ 2 = ‖v‖ ^ 2 * ‖s‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    push_cast at h1
    exact h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

lemma comm_eq (γ : Fin n → S →L[ℂ] S) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → S) (z : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f z) (hψ : DifferentiableAt ℝ ψ z) :
    OMA.S_mo_391351.comm γ f ψ z = cliff γ (gradient f z) (ψ z) := by
  unfold OMA.S_mo_391351.comm dirac cliff
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (gradient f z) i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [h1, fderiv_fun_smul hf hψ]
  simp [real_smul]

lemma norm_grad (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f z‖ = ‖fderiv ℝ f z‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

lemma dirac_sq (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (ψ : EuclideanSpace ℝ (Fin n) → S) (hψ : ContDiff ℝ 2 ψ) (z : EuclideanSpace ℝ (Fin n)) :
    dirac γ (dirac γ ψ) z = -Laplacian.laplacian ψ z := by
  have hd : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ ψ z := hψ.contDiffAt.isSymmSndFDerivAt (by simp)
  have key := cliffSum γ h (fun i j => fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)) (fun i j => hsym _ _)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← key]
  have h1 : ∀ e, fderiv ℝ (dirac γ ψ) z e
      = ∑ j, γ j (fderiv ℝ (fderiv ℝ ψ) z e (EuclideanSpace.single j 1)) := by
    intro e
    have : HasFDerivAt (dirac γ ψ) (∑ j, ((γ j).restrictScalars ℝ).comp
        ((ContinuousLinearMap.apply ℝ S (EuclideanSpace.single j (1:ℝ))).comp
          (fderiv ℝ (fderiv ℝ ψ) z))) z := by
      unfold dirac
      refine HasFDerivAt.fun_sum fun j _ => ?_
      exact ((γ j).restrictScalars ℝ).hasFDerivAt.comp z
        ((ContinuousLinearMap.apply ℝ S (EuclideanSpace.single j (1:ℝ))).hasFDerivAt.comp z
          (hd z).hasFDerivAt)
    rw [this.fderiv]
    simp
  conv_lhs => unfold dirac
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := h1 (EuclideanSpace.single i 1)
  unfold dirac at h2
  rw [h2, map_sum]

lemma grad_le [Nontrivial S] (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (h' : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ ∞ f) (hc : Contr γ f)
    (z : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ f z‖ ≤ 1 := by
  by_contra hz
  push Not at hz
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hcf : Continuous fun w => ‖fderiv ℝ f w‖ := (hf.continuous_fderiv (by simp)).norm
  have hU : {w | 1 < ‖fderiv ℝ f w‖} ∈ nhds z := (isOpen_lt continuous_const hcf).mem_nhds hz
  obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  have hψ : ContDiff ℝ ∞ fun w => φ w • s := h3.smul contDiff_const
  have hψc : HasCompactSupport fun w => φ w • s := h2.smul_right
  have hi := hc _ hψ hψc
  have e1 : ∀ w, ‖OMA.S_mo_391351.comm γ f (fun w => φ w • s) w‖ ^ 2
      = ‖fderiv ℝ f w‖ ^ 2 * (φ w ^ 2 * ‖s‖ ^ 2) := by
    intro w
    rw [comm_eq γ f _ w (hf.differentiable (by simp) w) (hψ.differentiable (by simp) w),
      cliff_norm γ h h', norm_grad, norm_smul, mul_pow, mul_pow]
    simp
  have e2 : ∀ w, ‖φ w • s‖ ^ 2 = φ w ^ 2 * ‖s‖ ^ 2 := by
    intro w
    rw [norm_smul, mul_pow]
    simp
  simp only [e1, e2] at hi
  have hφ := h3.continuous
  have c2 : HasCompactSupport fun w => φ w ^ 2 * ‖s‖ ^ 2 :=
    h2.mono fun w hw => by
      simp only [Function.mem_support] at hw ⊢
      intro h0
      simp [h0] at hw
  have c1 : HasCompactSupport fun w => ‖fderiv ℝ f w‖ ^ 2 * (φ w ^ 2 * ‖s‖ ^ 2) := c2.mul_left
  have i1 : Integrable fun w => ‖fderiv ℝ f w‖ ^ 2 * (φ w ^ 2 * ‖s‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) c1
  have i2 : Integrable fun w => φ w ^ 2 * ‖s‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) c2
  have hpos : 0 < ∫ w, (‖fderiv ℝ f w‖ ^ 2 * (φ w ^ 2 * ‖s‖ ^ 2) - φ w ^ 2 * ‖s‖ ^ 2) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z)
      (by fun_prop) (c1.sub c2) ?_ ?_
    · intro w
      by_cases hw : φ w = 0
      · simp [hw]
      · have : 1 < ‖fderiv ℝ f w‖ := h1 (subset_tsupport _ hw)
        have h6 : 0 ≤ φ w ^ 2 * ‖s‖ ^ 2 := by positivity
        have h7 : 1 ≤ ‖fderiv ℝ f w‖ ^ 2 := by nlinarith
        simp only [Pi.zero_apply]
        nlinarith
    · have h6 : 0 < ‖s‖ ^ 2 := by positivity
      have h7 : 1 < ‖fderiv ℝ f z‖ ^ 2 := by nlinarith
      simp only [h5]
      nlinarith
  rw [integral_sub i1 i2] at hpos
  linarith

lemma dist_formula [Nontrivial S] (γ : Fin n → S →L[ℂ] S)
    (h : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then (-2 : ℝ) • s else 0)
    (h' : ∀ i s t, inner ℂ (γ i s) t = -inner ℂ s (γ i t))
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsGreatest {r | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧ Contr γ f ∧ r = |f x - f y|} (dist x y) := by
  constructor
  · set u : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y) with hu
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have hd : ∀ z, HasFDerivAt (fun w => inner ℝ u w) (innerSL ℝ u) z :=
      fun z => (innerSL ℝ u).hasFDerivAt
    refine ⟨fun w => inner ℝ u w, (innerSL ℝ u).contDiff, ?_, ?_⟩
    · intro ψ hψ _
      have e1 : ∀ w, ‖OMA.S_mo_391351.comm γ (fun w => inner ℝ u w) ψ w‖ ^ 2
          = ‖u‖ ^ 2 * ‖ψ w‖ ^ 2 := by
        intro w
        rw [comm_eq γ _ _ w (hd w).differentiableAt (hψ.differentiable (by simp) w),
          cliff_norm γ h h', norm_grad, (hd w).fderiv, innerSL_apply_norm, mul_pow]
      simp only [e1]
      rw [integral_const_mul]
      exact mul_le_of_le_one_left (integral_nonneg fun _ => by positivity)
        (pow_le_one₀ (norm_nonneg _) hu1)
    · simp only
      rw [← inner_sub_right, hu, real_inner_smul_left, real_inner_self_eq_norm_sq, dist_eq_norm]
      by_cases h0 : ‖x - y‖ = 0
      · simp [h0]
      · rw [pow_two, inv_mul_cancel_left₀ h0, abs_norm]
  · rintro r ⟨f, hf, hc, rfl⟩
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := 1)
      (fun w _ => hf.differentiable (by simp) w) (fun w _ => grad_le γ h h' f hf hc w)
      (Set.mem_univ y) (Set.mem_univ x)
    rwa [one_mul, Real.norm_eq_abs, ← dist_eq_norm] at this

lemma two_norm (m : ℂ) (a : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ = ‖m‖ * ‖a 0 - a 1‖ * ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, D2, mul2, PiLp.sub_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
  have e1 : (starRingEnd ℂ) m * (a 1 * v 1) - a 0 * ((starRingEnd ℂ) m * v 1)
      = -((starRingEnd ℂ) m * (a 0 - a 1) * v 1) := by ring
  have e2 : m * (a 0 * v 0) - a 1 * (m * v 0) = m * (a 0 - a 1) * v 0 := by ring
  rw [e1, e2, norm_neg]
  simp only [norm_mul, RCLike.norm_conj]
  ring

lemma two_points (m : ℂ) (hm : m ≠ 0) :
    IsGreatest {r | ∃ a : Fin 2 → ℂ, (∀ v, ‖D2 m (mul2 a v) - mul2 a (D2 m v)‖ ≤ ‖v‖)
      ∧ r = ‖a 0 - a 1‖} (1 / ‖m‖) := by
  have hm' : 0 < ‖m‖ := norm_pos_iff.2 hm
  constructor
  · refine ⟨![m⁻¹, 0], fun v => ?_, by simp⟩
    rw [two_norm]
    simp [hm'.ne']
  · rintro r ⟨a, ha, rfl⟩
    have h1 := ha (EuclideanSpace.single 0 1)
    rw [two_norm] at h1
    simp only [EuclideanSpace.norm_single, norm_one, mul_one] at h1
    rw [le_div_iff₀ hm']
    linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_391351.main := by
  refine ⟨?_, fun m hm => OMA_Helpers.two_points m hm⟩
  intro n S _ _ _ _ γ h h'
  exact ⟨fun ψ hψ z => OMA_Helpers.dirac_sq γ h ψ hψ z,
    fun f ψ z hf hψ => OMA_Helpers.comm_eq γ f ψ z hf hψ,
    fun v s => OMA_Helpers.cliff_norm γ h h' v s,
    fun x y => OMA_Helpers.dist_formula γ h h' x y⟩
