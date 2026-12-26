import OMAStatements.S_mo_347538
import Mathlib

/-!
Proof for mo-347538 (a SOLUTION).

Let E = EuclideanSpace R (Fin d), gauss x y = exp(-|y - x|^2), and take for x any dense sequence u
in E (TopologicalSpace.exists_dense_seq). The closure of the span is everything iff its orthogonal
complement is trivial (Submodule.topologicalClosure_eq_top_iff). So let g in L^2 be orthogonal to
every gauss (u n), i.e. Phi g (u n) = 0 where Phi g x = integral of gauss x y * g y.
 (a) Phi g is continuous (dominated convergence), so Phi g = 0 on E by density.
 (b) Phi g x = exp(-|x|^2) * integral of hd g y exp(2 <y,x>), hd g y = exp(-|y|^2) g y. For fixed
     xi, Lw w = integral of hd g y cexp(w <y,xi>) is entire in w (differentiation under the
     integral sign) and vanishes for real w, hence everywhere (identity theorem); w = -2 pi i gives
     that the Fourier transform of the integrable function hd g vanishes.
 (c) L^1 Fourier injectivity via Schwartz test functions and the self-adjointness of the Fourier
     transform, then ae_eq_zero_of_integral_contDiff_smul_eq_zero. Hence g = 0 a.e.
-/

namespace OMA.P_mo_347538

open MeasureTheory

variable {d : ℕ}

/-- the Gaussian translated to x -/
noncomputable def gauss (x y : EuclideanSpace ℝ (Fin d)) : ℂ := ((Real.exp (-‖y - x‖ ^ 2) : ℝ) : ℂ)

lemma memLp_gauss (x : EuclideanSpace ℝ (Fin d)) : MemLp (gauss x) 2 volume := by
  have hc : Continuous (gauss x) := by unfold gauss; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (b := 2) (by norm_num) 0 0
  have h1 := (h0.norm.comp_sub_right x)
  refine h1.congr (Filter.Eventually.of_forall (fun y => ?_))
  simp only [gauss, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re]
  rw [← Real.exp_nat_mul]
  congr 1
  norm_cast
  ring

/-- Phi g x = integral of gauss x y * g y -/
noncomputable def Phi (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, gauss x y * g y

lemma inner_eq_Phi (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℂ ((memLp_gauss x).toLp _) g = Phi g x := by
  rw [L2.inner_def, Phi]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_gauss x).coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply]
  have hcj : (starRingEnd ℂ) (gauss x y) = gauss x y := Complex.conj_ofReal _
  rw [hcj, mul_comm]

/-- step (a): continuity of Phi g (dominated convergence). -/
lemma phi_continuous (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (Phi g) := by
  rw [continuous_iff_continuousAt]
  intro x0
  set R := ‖x0‖ + 1
  have hg2 : MemLp (fun y => ‖g y‖) 2 volume := (Lp.memLp g).norm
  have hk : MemLp (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 / 2)) 2 volume := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 / 2)) := by
      fun_prop
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := 1) (by norm_num) 0 0).norm
    refine h0.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [zero_mul, add_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp
    norm_cast
    ring
  have hint : Integrable (fun y => Real.exp (R ^ 2) * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖)) volume :=
    (hk.integrable_mul hg2).const_mul _
  apply continuousAt_of_dominated
    (bound := fun y => Real.exp (R ^ 2) * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖))
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have hc : Continuous (gauss x) := by unfold gauss; fun_prop
    exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · filter_upwards [Metric.ball_mem_nhds x0 one_pos] with x hx
    refine Filter.Eventually.of_forall (fun y => ?_)
    have hxR : ‖x‖ ≤ R := by
      have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      simpa [R] using this
    rw [norm_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [gauss, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      have := norm_add_le (y - x) x; simpa using this
    have h2 := mul_self_le_mul_self (norm_nonneg y) h1
    have h3 := mul_self_le_mul_self (norm_nonneg x) hxR
    nlinarith [sq_nonneg (‖y - x‖ - ‖x‖)]
  · exact hint
  · refine Filter.Eventually.of_forall (fun y => ?_)
    have : Continuous (fun x => gauss x y * g y) := by unfold gauss; fun_prop
    exact this.continuousAt

/-- the damped function h y = exp(-|y|^2) g y (integrable: product of two L^2 functions) -/
noncomputable def hd (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) * g y

lemma integrable_hd (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (hd g) := by
  have hk : MemLp (fun y : EuclideanSpace ℝ (Fin d) => ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ)) 2 volume := by
    have e : gauss (0 : EuclideanSpace ℝ (Fin d)) =
        fun y : EuclideanSpace ℝ (Fin d) => ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) := by
      funext y; simp [gauss]
    rw [← e]; exact memLp_gauss 0
  exact hk.integrable_mul (Lp.memLp g)

/-- the two-sided Laplace transform of hd g in direction xi, at a complex parameter w -/
noncomputable def Lw (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) (w : ℂ) : ℂ :=
  ∫ y, hd g y * Complex.exp (w * (inner ℝ y ξ : ℂ))

/-- step (b), differentiation under the integral sign:
w mapsto Lw g xi w is entire. Route: hasDerivAt_integral_of_dominated_loc_of_deriv_le on the
ball of radius 1 around w0, with derivative integrand hd g y * <y,xi> * cexp(w <y,xi>) and bound
exp(K^2/2) exp(-|y|^2/2) |g y| where K = (|w0| + 2) |xi|: indeed
|hd g y cexp(w <y,xi>)| (1 + |<y,xi>|) is at most exp(-|y|^2 + K |y|) |g y| (use 1 + s at most
exp s), and -s^2 + K s is at most K^2/2 - s^2/2. The bound is integrable exactly as in
phi_continuous (hk.integrable_mul hg2 there). Then Differentiable ℂ follows pointwise. -/
lemma Lw_differentiable (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) : Differentiable ℂ (Lw g ξ) := by
  intro w0
  set a := ‖ξ‖
  set K := (‖w0‖ + 2) * a
  have hg2 : MemLp (fun y => ‖g y‖) 2 volume := (Lp.memLp g).norm
  have hk : MemLp (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 / 2)) 2 volume := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 / 2)) := by
      fun_prop
    rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := 1) (by norm_num) 0 0).norm
    refine h0.congr (Filter.Eventually.of_forall (fun y => ?_))
    simp only [zero_mul, add_zero, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp
    norm_cast
    ring
  set bound := fun y : EuclideanSpace ℝ (Fin d) =>
    Real.exp (K ^ 2 / 2) * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖)
  have hint : Integrable bound volume := (hk.integrable_mul hg2).const_mul _
  have hhd : AEStronglyMeasurable (hd g) volume := (integrable_hd g).aestronglyMeasurable
  have hcont : ∀ w : ℂ, Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (w * (inner ℝ y ξ : ℂ))) := by
    intro w; fun_prop
  -- the key pointwise estimate
  have hest : ∀ (w : ℂ), ‖w‖ ≤ ‖w0‖ + 1 → ∀ y : EuclideanSpace ℝ (Fin d),
      ‖hd g y‖ * ((1 + |inner ℝ y ξ|) * ‖Complex.exp (w * (inner ℝ y ξ : ℂ))‖) ≤ bound y := by
    intro w hw y
    have hy1 : |inner ℝ y ξ| ≤ ‖y‖ * a := abs_real_inner_le_norm y ξ
    have hre : (w * (inner ℝ y ξ : ℂ)).re ≤ (‖w0‖ + 1) * (‖y‖ * a) := by
      calc (w * (inner ℝ y ξ : ℂ)).re ≤ ‖w * (inner ℝ y ξ : ℂ)‖ := Complex.re_le_norm _
        _ = ‖w‖ * |inner ℝ y ξ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖w0‖ + 1) * (‖y‖ * a) :=
          mul_le_mul hw hy1 (abs_nonneg _) (by positivity)
    have h1 : 1 + |inner ℝ y ξ| ≤ Real.exp (‖y‖ * a) := by
      have := Real.add_one_le_exp (‖y‖ * a); linarith
    have hnhd : ‖hd g y‖ = Real.exp (-‖y‖ ^ 2) * ‖g y‖ := by
      rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnhd, Complex.norm_exp]
    have h2 : (1 + |inner ℝ y ξ|) * Real.exp (w * (inner ℝ y ξ : ℂ)).re ≤
        Real.exp (‖y‖ * a) * Real.exp ((‖w0‖ + 1) * (‖y‖ * a)) :=
      mul_le_mul h1 (Real.exp_le_exp.2 hre) (Real.exp_pos _).le (Real.exp_pos _).le
    have h3 : Real.exp (-‖y‖ ^ 2) * (Real.exp (‖y‖ * a) * Real.exp ((‖w0‖ + 1) * (‖y‖ * a))) ≤
        Real.exp (K ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : K = (‖w0‖ + 2) * a := rfl
      nlinarith [sq_nonneg (‖y‖ - K)]
    calc Real.exp (-‖y‖ ^ 2) * ‖g y‖ * ((1 + |inner ℝ y ξ|) * Real.exp (w * (inner ℝ y ξ : ℂ)).re)
        = ‖g y‖ * (Real.exp (-‖y‖ ^ 2) * ((1 + |inner ℝ y ξ|) *
            Real.exp (w * (inner ℝ y ξ : ℂ)).re)) := by ring
      _ ≤ ‖g y‖ * (Real.exp (-‖y‖ ^ 2) *
            (Real.exp (‖y‖ * a) * Real.exp ((‖w0‖ + 1) * (‖y‖ * a)))) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ ‖g y‖ * (Real.exp (K ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = bound y := by simp only [bound]; ring
  have hball : Metric.ball w0 1 ∈ nhds w0 := Metric.ball_mem_nhds w0 one_pos
  have hinball : ∀ w ∈ Metric.ball w0 1, ‖w‖ ≤ ‖w0‖ + 1 := by
    intro w hw
    have := norm_le_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    linarith [norm_sub_norm_le w w0, (Metric.mem_ball.1 hw), dist_eq_norm w w0]
  have hF_int : Integrable (fun y => hd g y * Complex.exp (w0 * (inner ℝ y ξ : ℂ))) volume := by
    refine hint.mono' (hhd.mul (hcont w0).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun y => ?_))
    have := hest w0 (by linarith) y
    rw [norm_mul]
    refine le_trans ?_ this
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [abs_nonneg (inner ℝ y ξ), norm_nonneg (Complex.exp (w0 * (inner ℝ y ξ : ℂ)))]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w y => hd g y * Complex.exp (w * (inner ℝ y ξ : ℂ)))
    (F' := fun w y => hd g y * ((inner ℝ y ξ : ℂ) * Complex.exp (w * (inner ℝ y ξ : ℂ))))
    (bound := bound) hball
    (Filter.Eventually.of_forall (fun w => hhd.mul (hcont w).aestronglyMeasurable)) hF_int
    (hhd.mul ((by fun_prop : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      (inner ℝ y ξ : ℂ))).mul (hcont w0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun y w hw => ?_)) hint
    (Filter.Eventually.of_forall (fun y w hw => ?_))
  · exact key.2.differentiableAt
  · have := hest w (hinball w hw) y
    refine le_trans ?_ this
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [abs_nonneg (inner ℝ y ξ), norm_nonneg (Complex.exp (w * (inner ℝ y ξ : ℂ)))]
  · have h1 := ((hasDerivAt_id w).mul_const (inner ℝ y ξ : ℂ)).cexp.const_mul (hd g y)
    simp only [id, one_mul] at h1
    rw [mul_comm ((inner ℝ y ξ : ℂ))]
    exact h1

/-- step (b): analytic continuation from real to imaginary parameters. -/
lemma fourier_hd_eq_zero_of_laplace (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ x, ∫ y, hd g y * ((Real.exp (2 * inner ℝ y x) : ℝ) : ℂ) = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) : FourierTransform.fourier (hd g) ξ = 0 := by
  have hreal : ∀ t : ℝ, Lw g ξ t = 0 := by
    intro t
    have ht := h ((t / 2) • ξ)
    rw [← ht, Lw]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    simp only
    rw [inner_smul_right, Complex.ofReal_exp]
    push_cast
    ring_nf
  have han : AnalyticOnNhd ℂ (Lw g ξ) Set.univ :=
    fun z _ => (Lw_differentiable g ξ).analyticAt z
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, Lw g ξ z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hU
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, hreal _⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
  have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq
  have h2 := hz (Set.mem_univ (-2 * Real.pi * Complex.I))
  rw [Pi.zero_apply, Lw] at h2
  rw [Real.fourier_eq', ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
  simp only [smul_eq_mul]
  push_cast
  ring_nf

lemma fourier_hd_eq_zero (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ x, Phi g x = 0) (ξ : EuclideanSpace ℝ (Fin d)) : FourierTransform.fourier (hd g) ξ = 0 := by
  apply fourier_hd_eq_zero_of_laplace g _ ξ
  intro x
  have hx := h x
  have e : ∀ y, gauss x y * g y =
      ((Real.exp (-‖x‖ ^ 2) : ℝ) : ℂ) * (hd g y * ((Real.exp (2 * inner ℝ y x) : ℝ) : ℂ)) := by
    intro y
    have h1 : Real.exp (-‖y - x‖ ^ 2) =
        Real.exp (-‖x‖ ^ 2) * (Real.exp (-‖y‖ ^ 2) * Real.exp (2 * inner ℝ y x)) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
      ring_nf
    simp only [gauss, hd, h1]
    push_cast
    ring
  simp only [Phi, e] at hx
  rw [integral_const_mul] at hx
  rcases mul_eq_zero.1 hx with h0 | h0
  · exact absurd h0 (by exact_mod_cast (Real.exp_pos _).ne')
  · exact h0

/-- step (c): L^1 Fourier injectivity. Route: for a smooth compactly supported
real phi, psi := HasCompactSupport.toSchwartzMap of (phi : complex) is Schwartz, chi := Fourier^-1
psi is Schwartz with Fourier chi = phi (Schwartz inversion, fourier_coe), so by
VectorFourier.integral_fourierIntegral_smul_eq_flip the integral of phi * u equals the integral of
chi * Fourier u = 0; conclude with ae_eq_zero_of_integral_contDiff_smul_eq_zero. -/
lemma l1_fourier_inj (u : EuclideanSpace ℝ (Fin d) → ℂ) (hu : Integrable u)
    (hF : ∀ ξ, FourierTransform.fourier u ξ = 0) : ∀ᵐ y, u y = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hu.locallyIntegrable
  intro φ hφ hsupp
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    HasCompactSupport.toSchwartzMap (f := fun y => (φ y : ℂ))
      (hsupp.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hφ)
  let χ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := FourierTransformInv.fourierInv ψ
  have hχ : FourierTransform.fourier (χ : EuclideanSpace ℝ (Fin d) → ℂ) = (ψ : _ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg _ (FourierInvPair.fourier_fourierInv_eq ψ)
  have hflip : (innerₗ (EuclideanSpace ℝ (Fin d))).flip = innerₗ (EuclideanSpace ℝ (Fin d)) := by
    ext v w; simp
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (e := Real.fourierChar) (L := innerₗ (EuclideanSpace ℝ (Fin d)))
    Real.continuous_fourierChar continuous_inner χ.integrable hu
  rw [hflip] at key
  have e1 : ∀ y, φ y • u y =
      VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (EuclideanSpace ℝ (Fin d)))
        (χ : EuclideanSpace ℝ (Fin d) → ℂ) y • u y := by
    intro y
    have := congrFun hχ y
    change VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin d))) (χ : EuclideanSpace ℝ (Fin d) → ℂ) y = (φ y : ℂ) at this
    rw [this, Complex.real_smul, smul_eq_mul]
  simp_rw [e1]
  rw [key]
  have e2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin d))) u x = 0 := fun x => hF x
  simp [e2]

/-- steps (b) and (c) assembled: Phi g = 0 forces g = 0. -/
lemma eq_zero_of_phi_eq_zero (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h : ∀ x, Phi g x = 0) : g = 0 := by
  have h0 := l1_fourier_inj (hd g) (integrable_hd g) (fourier_hd_eq_zero g h)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h0] with y hy
  rw [Pi.zero_apply]
  simp only [hd, mul_eq_zero, Complex.ofReal_eq_zero] at hy
  rcases hy with hy | hy
  · exact absurd hy (Real.exp_pos _).ne'
  · simpa using hy

end OMA.P_mo_347538

open OMA.P_mo_347538 in
theorem OMA.solution : type_of% @OMA.S_mo_347538.main := by
  intro d
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  refine ⟨u, fun n => memLp_gauss (u n), ?_⟩
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  apply eq_zero_of_phi_eq_zero g
  have hz : Phi g ∘ u = (fun _ => (0 : ℂ)) ∘ u := by
    funext n
    simp only [Function.comp]
    rw [← inner_eq_Phi]
    exact (Submodule.mem_orthogonal _ _).1 hg _ (Submodule.subset_span ⟨n, rfl⟩)
  have := hu.equalizer (phi_continuous g) continuous_const hz
  intro x
  exact congrFun this x
