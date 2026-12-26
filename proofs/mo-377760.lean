import OMAStatements.S_mo_377760
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_377760 Filter Topology Polynomial

lemma ext_ne {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z, z ≠ 0 → f z = g z) : f = g :=
  Continuous.ext_on (dense_compl_singleton (0:ℂ)) hf hg (fun z hz => h z hz)

lemma neg_case (k : ℤ) (hk : k < 0) (f g : ℂ → ℂ) (h : IsSection k f g) : f = 0 ∧ g = 0 := by
  obtain ⟨hf, hg, hfg⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m:ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have h1 : Tendsto (fun z : ℂ => (z⁻¹) ^ (m+1) * g z⁻¹) (cocompact ℂ) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => w ^ (m+1) * g w) := by
      have := hg.continuous
      fun_prop
    have := (hc.tendsto 0).comp hinv
    simpa [Function.comp_def] using this
  have h2 : Tendsto f (cocompact ℂ) (𝓝 0) := by
    refine h1.congr' ?_
    have : ({0}ᶜ : Set ℂ) ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact
    filter_upwards [this] with z hz
    rw [hfg z hz, zpow_neg, inv_pow]
    norm_cast
  have hf0 : f = 0 := by
    have := hf.eq_const_of_tendsto_cocompact h2
    rw [this]; rfl
  refine ⟨hf0, ext_ne hg.continuous continuous_const fun z hz => ?_⟩
  have := hfg z⁻¹ (inv_ne_zero hz)
  rw [hf0, inv_inv] at this
  have h3 := (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ (inv_ne_zero hz))
  simpa using h3

lemma pow_inv_cancel {z : ℂ} (hz : z ≠ 0) (d : ℕ) : z ^ d * z⁻¹ ^ d = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]

lemma poly_case (n : ℕ) : ∀ f g : ℂ → ℂ, IsSection ((n:ℤ) - 1) f g →
    ∃ p : ℂ[X], p.degree < n ∧ ∀ z, f z = p.eval z := by
  induction n with
  | zero =>
    intro f g h
    refine ⟨0, by simp, ?_⟩
    simp [(neg_case _ (by simp) f g h).1]
  | succ n ih =>
    rintro f g ⟨hf, hg, hfg⟩
    have hd : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ] at hf ⊢
      exact (Complex.differentiableOn_dslope univ_mem).2 hf
    obtain ⟨p, hp, hp'⟩ := ih (dslope f 0) (fun w => g w - f 0 * w ^ n) ⟨hd, by fun_prop, by
      intro z hz
      have h1 : ((n+1 : ℕ):ℤ) - 1 = n := by push_cast; ring
      have h2 := hfg z hz
      rw [h1, zpow_natCast] at h2
      rw [dslope_of_ne _ hz, slope_def_field, h2, zpow_sub_one₀ hz, zpow_natCast, sub_zero,
        div_eq_mul_inv]
      linear_combination (f 0 * z⁻¹) * pow_inv_cancel hz n⟩
    refine ⟨X * p + C (f 0), ?_, fun z => ?_⟩
    · rw [Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp [coeff_X_mul, coeff_C, hp m (by omega)]
    · have := sub_smul_dslope f 0 z
      simp only [sub_zero, smul_eq_mul] at this
      simp [← hp', this]

lemma eval_refl (d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) (z : ℂ) (hz : z ≠ 0) :
    (p.reflect d).eval z = z ^ d * p.eval z⁻¹ := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ d p hp
  simp only [invOf_eq_inv, inv_inv, eval₂_id] at this
  rw [← this]
  linear_combination (-(p.reflect d).eval z) * pow_inv_cancel hz d

lemma lap (d : ℕ) (c t : ℝ) (ht : 0 ≤ t) : radialLaplacian (weight d c) t =
    4 * (t * (-d / (1+t)^2 + 2 * c / (1+t)^3) + (d / (1+t) - c / (1+t)^2)) := by
  have h1 : ∀ s : ℝ, 1 + s ≠ 0 →
      HasDerivAt (weight d c) (d / (1+s) - c / (1+s)^2) s := by
    intro s hs
    have h0 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    have := ((h0.log hs).const_mul (d:ℝ)).add ((hasDerivAt_const s c).div h0 hs)
    refine this.congr_deriv ?_
    ring
  have ht' : 1 + t ≠ 0 := by positivity
  have h2 : HasDerivAt (fun s : ℝ => d / (1+s) - c / (1+s)^2)
      (-d / (1+t)^2 + 2 * c / (1+t)^3) t := by
    have h0 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h02 : HasDerivAt (fun x : ℝ => (1 + x)^2) (2 * (1 + t)) t :=
      (h0.pow 2).congr_deriv (by simp)
    have := ((hasDerivAt_const t (d:ℝ)).div h0 ht').sub
      ((hasDerivAt_const t c).div h02 (pow_ne_zero 2 ht'))
    refine this.congr_deriv ?_
    field_simp
    ring
  have h3 : deriv (weight d c) =ᶠ[𝓝 t] fun s : ℝ => d / (1+s) - c / (1+s)^2 := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < t by linarith)] with s hs
    exact (h1 s (by linarith)).deriv
  rw [radialLaplacian, h3.deriv_eq, h2.deriv, (h1 t ht').deriv]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_377760 in
theorem OMA.solution : type_of% @OMA.S_mo_377760.main := by
  refine ⟨neg_case, fun d f g => ⟨fun h => ?_, ?_⟩, fun d => ⟨d + 1, ?_, ?_⟩⟩
  · obtain ⟨p, hp, hfp⟩ := poly_case (d+1) f g (by simpa using h)
    have hp' : p.natDegree ≤ d := by
      rw [Polynomial.degree_lt_iff_coeff_zero] at hp
      exact Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => hp N hN
    refine ⟨p, hp', hfp, fun z => ?_⟩
    refine congrFun (ext_ne h.2.1.continuous (p.reflect d).continuous fun z hz => ?_) z
    rw [eval_refl d p hp' z hz, ← hfp, h.2.2 _ (inv_ne_zero hz), inv_inv, zpow_natCast,
      ← mul_assoc, pow_inv_cancel hz, one_mul]
  · rintro ⟨p, hp, hf, hg⟩
    obtain rfl : f = fun z => p.eval z := funext hf
    obtain rfl : g = fun z => (p.reflect d).eval z := funext hg
    refine ⟨p.differentiable, (p.reflect d).differentiable, fun z hz => ?_⟩
    simp only
    rw [eval_refl d p hp _ (inv_ne_zero hz), inv_inv, zpow_natCast,
      ← mul_assoc, pow_inv_cancel hz, one_mul]
  · rw [lap _ _ _ le_rfl]
    norm_num
  · rw [lap _ _ _ (by norm_num)]
    have : (0:ℝ) ≤ d := Nat.cast_nonneg d
    norm_num
    linarith
