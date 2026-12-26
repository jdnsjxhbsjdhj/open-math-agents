import OMAReductions.R_mo_375198_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of mo-375198.R1.H3.R1.H4: energy-to-length regularity for smooth energy minimizers.

Given a closed connected smooth Riemannian surface (S, g) and a smooth loop gamma : Circle -> S
with q-winding integral 2*pi that minimizes the Dirichlet curve energy among all smooth loops
smoothly freely homotopic to gamma, we prove:
1. Smooth epsilon-reparametrization of any smooth variation Gamma(t, .) gives
   E(gamma) <= L(Gamma_t)^2 / (2*pi).
2. Cauchy-Schwarz implies gamma minimizes curveLength g over all smooth variations and has
   constant speed L(gamma) / (2*pi).
3. Nonzero q-winding integral implies L(gamma) > 0, so gamma has strictly positive speed
   everywhere and hence injective differential at every point.
4. The smooth inverse function theorem constructs local immersion charts around every point
   of Circle, proving IsImmersion (R 1) (R 2) infty gamma.
5. Differentiating curveLength g (Gamma_t) under the integral sign at t = 0 and applying
   Fermat's theorem at the local minimum t = 0 yields HasDerivAt ... 0 0.
-/

open OMA.S_mo_375198 OMA.R_mo_375198_R1 OMA.R_mo_375198_R1_H3_R1 Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace OMA.P_mo_375198_R1_H3_R1_H4

noncomputable section

private lemma contMDiff_coe_circle :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

/-- Smooth local right inverse of `Circle.exp` near any `u₀ : Circle` via `Real.arctan`. -/
private lemma exists_local_inv_circleExp (u₀ : Circle) :
    ∃ σ : Circle → ℝ,
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ σ u₀ ∧
      ∀ᶠ u in nhds u₀, Circle.exp (σ u) = u := by
  obtain ⟨θ₀, _, hθ₀⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u₀)
  let w : Circle → ℂ := fun u => (u : ℂ) * (u₀ : ℂ)⁻¹
  let σ : Circle → ℝ := fun u => θ₀ + Real.arctan ((w u).im / (w u).re)
  have hw_sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ w :=
    (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_coe_circle
  have hre_sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u => (w u).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hw_sm
  have him_sm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u => (w u).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hw_sm
  have hne : (u₀ : ℂ) ≠ 0 := by
    intro h0
    have hn : ‖(u₀ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hw0 : w u₀ = 1 := mul_inv_cancel₀ hne
  have hre0 : (w u₀).re = 1 := by simp [hw0]
  have hσ_sm : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ σ u₀ := by
    have hdiv_c : ContDiffAt ℝ ∞ (fun z : ℂ => z.im / z.re) (w u₀) :=
      Complex.imCLM.contDiff.contDiffAt.div Complex.reCLM.contDiff.contDiffAt (by rw [hre0]; norm_num)
    have hatan_c : ContDiffAt ℝ ∞ (fun z : ℂ => θ₀ + Real.arctan (z.im / z.re)) (w u₀) :=
      contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp (w u₀) hdiv_c)
    exact hatan_c.contMDiffAt.comp u₀ hw_sm.contMDiffAt
  refine ⟨σ, hσ_sm, ?_⟩
  have hopen : IsOpen {u : Circle | 0 < (w u).re} :=
    isOpen_lt continuous_const hre_sm.continuous
  have hmem : u₀ ∈ {u : Circle | 0 < (w u).re} := by simp [hre0]
  filter_upwards [hopen.mem_nhds hmem] with u hu
  have hre_pos : 0 < (w u).re := hu
  have hnorm_w : ‖w u‖ = 1 := by
    dsimp only [w]
    rw [norm_mul, norm_inv, mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u₀.2]
    norm_num
  have hsq : (w u).re ^ 2 + (w u).im ^ 2 = 1 := by
    have h1 : ‖w u‖ ^ 2 = (w u).re ^ 2 + (w u).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith
  have hsqrt : Real.sqrt (1 + ((w u).im / (w u).re) ^ 2) = 1 / (w u).re := by
    have h1 : 1 + ((w u).im / (w u).re) ^ 2 = (1 / (w u).re) ^ 2 := by
      field_simp [hre_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hexp_atan : (Circle.exp (Real.arctan ((w u).im / (w u).re)) : ℂ) = w u := by
    change Complex.exp ((Real.arctan ((w u).im / (w u).re) : ℂ) * Complex.I) = w u
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
      rw [Real.cos_arctan, hsqrt]
      field_simp [hre_pos.ne']
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, Complex.ofReal_re, mul_one, zero_add, add_zero]
      rw [Real.sin_arctan, hsqrt]
      field_simp [hre_pos.ne']
  apply Circle.coe_injective
  dsimp only [σ]
  rw [Circle.exp_add, Circle.coe_mul, hθ₀, hexp_atan]
  dsimp only [w]
  rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- Squared Riemannian speed of a smooth curve `η : Circle → S` is smooth, nonnegative, and
`2π`-periodic. -/
private lemma speedSq_props
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {η : Circle → S} (hη : ContMDiff (𝓡 1) (𝓡 2) ∞ η) :
    ContDiff ℝ ∞ (fun θ : ℝ =>
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1
      g.inner (η (Circle.exp θ)) v v) ∧
    (∀ θ : ℝ, 0 ≤ g.inner (η (Circle.exp θ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)) ∧
    Function.Periodic (fun θ : ℝ =>
      g.inner (η (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)) (2 * Real.pi) := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 2) (M := S)) := ⟨g.toRiemannianMetric⟩
  have hsm : ContDiff ℝ ∞ (fun θ : ℝ =>
      g.inner (η (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)) := by
    rw [← contMDiff_iff_contDiff]
    have hηe : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (η ∘ Circle.exp) := hη.comp contMDiff_circleExp
    have htm := hηe.contMDiff_tangentMap (m := ∞) (by simp)
    have hsec : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun θ : ℝ => (⟨θ, (1 : TangentSpace 𝓘(ℝ, ℝ) θ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
      intro θ
      rw [contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, ?_⟩
      have htriv : (fun x : ℝ => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) θ
          (⟨x, (1 : TangentSpace 𝓘(ℝ, ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2) = fun _ => (1 : ℝ) := by
        ext x
        simp
        rfl
      change ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun x : ℝ => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) θ
          (⟨x, (1 : TangentSpace 𝓘(ℝ, ℝ) x)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).2) θ
      rw [htriv]
      exact contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (x := θ) (c := (1 : ℝ))
    have hcomp := htm.comp hsec
    exact hcomp.inner_bundle hcomp
  have hnonneg : ∀ θ : ℝ, 0 ≤ g.inner (η (Circle.exp θ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1) := by
    intro θ
    by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1 = 0
    · rw [hv]
      have h0 : g.inner (η (Circle.exp θ)) 0 = 0 := map_zero _
      rw [h0]
      exact le_rfl
    · exact (g.pos _ _ hv).le
  have hper : Function.Periodic (fun θ : ℝ =>
      g.inner (η (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)) (2 * Real.pi) := by
    intro θ
    have hcomp_eq : (η ∘ Circle.exp) ∘ (fun r : ℝ => r + 2 * Real.pi) = η ∘ Circle.exp := by
      ext r
      simp [Circle.periodic_exp r]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) :=
      (hη.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + 2 * Real.pi) θ
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id θ).add_const (2 * Real.pi)).hasMFDerivAt
    have hmd := (h1.hasMFDerivAt.comp θ h2).mfderiv
    rw [hcomp_eq] at hmd
    have hv_eq : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) 1 :=
      DFunLike.congr_fun hmd 1
    have hfn : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates, g.inner y₁ u u = g.inner y₂ u u := by
      intro y₁ y₂ hy u; subst hy; rfl
    have hpt : η (Circle.exp (θ + 2 * Real.pi)) = η (Circle.exp θ) := by
      rw [Circle.periodic_exp θ]
    calc g.inner (η (Circle.exp (θ + 2 * Real.pi)))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) 1)
        = g.inner (η (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (θ + 2 * Real.pi) 1) := hfn _ _ hpt _
      _ = g.inner (η (Circle.exp θ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1) :=
          congrArg (fun u : Coordinates => g.inner (η (Circle.exp θ)) u u) hv_eq.symm
  exact ⟨hsm, hnonneg, hper⟩

/-- If `Circle.exp θ₁ = Circle.exp θ₂`, then `θ₁ - θ₂` is an integer multiple of `2π`. -/
private lemma exists_int_of_circleExp_eq {θ₁ θ₂ : ℝ} (h : Circle.exp θ₁ = Circle.exp θ₂) :
    ∃ k : ℤ, θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
  have hc : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    congrArg (fun z : Circle => (z : ℂ)) h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, mul_one, zero_mul, add_zero] at him
  linarith

/-- Smooth `ε`-reparametrization of a smooth variation `Γ(t, ·)` bounds `E(γ)` by
`(L(Γ_t) + 2π ε)² / (2π)`. -/
private lemma energy_le_length_add_eps_sq_div_two_pi
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (γ : Circle → S)
    (hγMin : ∀ η : Circle → S, ContMDiff (𝓡 1) (𝓡 2) ∞ η →
      (∃ H : ℝ × Circle → S,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H ∧
        (∀ u, H (0, u) = γ u) ∧ (∀ u, H (1, u) = η u)) →
      (∫ θ in Icc 0 (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
        g.inner (γ (Circle.exp θ)) v v) ≤
      (∫ θ in Icc 0 (2 * Real.pi),
        let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1
        g.inner (η (Circle.exp θ)) v v))
    (Γ : ℝ × Circle → S) (hΓ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ)
    (hΓ0 : ∀ u, Γ (0, u) = γ u) (t ε : ℝ) (hε : 0 < ε) :
    (∫ θ in Icc 0 (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
      g.inner (γ (Circle.exp θ)) v v) ≤
    ((∫ θ in Icc 0 (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
      Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) + 2 * Real.pi * ε) ^ 2 / (2 * Real.pi) := by
  let η : Circle → S := fun u => Γ (t, u)
  have hη : ContMDiff (𝓡 1) (𝓡 2) ∞ η := hΓ.comp (contMDiff_const.prodMk contMDiff_id)
  let spd : ℝ → ℝ := fun θ =>
    g.inner (η (Circle.exp θ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) θ 1)
  obtain ⟨hspd_sm, hspd_nonneg, hspd_per⟩ := speedSq_props g hη
  let f : ℝ → ℝ := fun θ => Real.sqrt (spd θ + ε ^ 2)
  have hf_ge : ∀ θ, ε ≤ f θ := fun θ => by
    dsimp only [f]
    have h1 : ε ^ 2 ≤ spd θ + ε ^ 2 := by linarith [hspd_nonneg θ]
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (spd θ + ε ^ 2) := Real.sqrt_le_sqrt h1
  have hf_pos : ∀ θ, 0 < f θ := fun θ => lt_of_lt_of_le hε (hf_ge θ)
  have hf_sm : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    have hpos : spd θ + ε ^ 2 ≠ 0 := by linarith [hspd_nonneg θ, sq_pos_of_pos hε]
    exact (Real.contDiffAt_sqrt hpos).comp θ (hspd_sm.contDiffAt.add contDiffAt_const)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
    dsimp only [f]
    rw [show spd (θ + 2 * Real.pi) = spd θ from hspd_per θ]
  let Sfun : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, f u
  have hS_deriv : ∀ x, HasDerivAt Sfun (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf_sm.continuous.intervalIntegrable 0 x)
      (hf_sm.continuous.stronglyMeasurableAtFilter volume (nhds x)) hf_sm.continuous.continuousAt
  have hS_diff : Differentiable ℝ Sfun := fun x => (hS_deriv x).differentiableAt
  have hS_sm : ContDiff ℝ ∞ Sfun := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero => exact contDiff_zero.mpr hS_diff.continuous
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hS_diff, by simp, ?_⟩
      have hdeq : deriv Sfun = f := funext fun x => (hS_deriv x).deriv
      rw [hdeq]
      exact hf_sm.of_le (WithTop.coe_le_coe.mpr le_top)
  have hS_strict : StrictMono Sfun :=
    strictMono_of_deriv_pos (fun x => by rw [(hS_deriv x).deriv]; exact hf_pos x)
  have hS_ge : ∀ x, 0 ≤ x → ε * x ≤ Sfun x := by
    intro x hx
    have h1 : ∫ u in (0 : ℝ)..x, ε ≤ ∫ u in (0 : ℝ)..x, f u :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hf_sm.continuous.intervalIntegrable 0 x) (fun u _ => hf_ge u)
    simpa [Sfun, mul_comm] using h1
  have hS_le : ∀ x, x ≤ 0 → Sfun x ≤ ε * x := by
    intro x hx
    have h1 : ∫ u in x..(0 : ℝ), ε ≤ ∫ u in x..(0 : ℝ), f u :=
      intervalIntegral.integral_mono_on hx intervalIntegrable_const
        (hf_sm.continuous.intervalIntegrable x 0) (fun u _ => hf_ge u)
    have h2 : ∫ u in x..(0 : ℝ), f u = -Sfun x := intervalIntegral.integral_symm 0 x
    have h3 : ∫ u in x..(0 : ℝ), ε = -x * ε := by simp
    linarith
  have hS_surj : Function.Surjective Sfun := by
    intro y
    let M : ℝ := |y| / ε + 1
    have hM_pos : 0 < M := by positivity
    have hlo : Sfun (-M) ≤ y := by
      have h1 := hS_le (-M) (by linarith)
      have h2 : ε * (-M) = -|y| - ε := by
        dsimp only [M]
        rw [mul_neg, mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
        ring
      have h3 : -|y| ≤ y := neg_abs_le y
      linarith
    have hhi : y ≤ Sfun M := by
      have h1 := hS_ge M hM_pos.le
      have h2 : ε * M = |y| + ε := by
        dsimp only [M]
        rw [mul_add, mul_div_cancel₀ _ hε.ne', mul_one]
      have h3 : y ≤ |y| := le_abs_self y
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hS_diff.continuous.continuousOn
      ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let eS : ℝ ≃ ℝ := Equiv.ofBijective Sfun ⟨hS_strict.injective, hS_surj⟩
  let Sinv : ℝ → ℝ := eS.symm
  have hS_inv_right : ∀ y, Sfun (Sinv y) = y := eS.apply_symm_apply
  have hS_inv_left : ∀ x, Sinv (Sfun x) = x := eS.symm_apply_apply
  let Lε : ℝ := Sfun (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hLε_pos : 0 < Lε := by
    have h1 := hS_ge (2 * Real.pi) h2pi_pos.le
    nlinarith
  have hS_shift : ∀ x, Sfun (x + 2 * Real.pi) = Sfun x + Lε := by
    intro x
    have h := hf_per.intervalIntegral_add_eq_add 0 x (fun a b => hf_sm.continuous.intervalIntegrable a b)
    simpa [Sfun, Lε] using h
  have hSinv_shift : ∀ y, Sinv (y + Lε) = Sinv y + 2 * Real.pi := by
    intro y
    apply hS_strict.injective
    rw [hS_inv_right, hS_shift, hS_inv_right]
  have hSinv_sm : ContDiff ℝ ∞ Sinv := by
    rw [contDiff_iff_contDiffAt]
    intro y₀
    let x₀ : ℝ := Sinv y₀
    let uL : ℝˣ := Units.mk0 (f x₀) (hf_pos x₀).ne'
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ uL
    have hF : HasFDerivAt Sfun (L : ℝ →L[ℝ] ℝ) x₀ := by
      have hd := (hS_deriv x₀).hasFDerivAt
      have heq : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f x₀) := by
        ext
        simp [L, uL]
      rwa [heq]
    have hloc := hS_sm.contDiffAt.to_localInverse hF (by simp)
    have hstrict := hS_sm.contDiffAt.hasStrictFDerivAt' hF (by simp)
    have hev : ∀ᶠ y in nhds (Sfun x₀), Sinv y = hS_sm.contDiffAt.localInverse hF (by simp) y :=
      hstrict.localInverse_unique (Filter.Eventually.of_forall hS_inv_left)
    rw [hS_inv_right y₀] at hloc hev
    exact hloc.congr_of_eventuallyEq hev
  have hSinv_deriv : ∀ y, HasDerivAt Sinv (1 / f (Sinv y)) y := by
    intro y
    have h1 : HasDerivAt (Sfun ∘ Sinv) (f (Sinv y) * deriv Sinv y) y :=
      (hS_deriv (Sinv y)).comp y (hSinv_sm.differentiable (by simp) y).hasDerivAt
    have hid : Sfun ∘ Sinv = id := funext hS_inv_right
    rw [hid] at h1
    have h2 : f (Sinv y) * deriv Sinv y = 1 := h1.unique (hasDerivAt_id y)
    have h3 : deriv Sinv y = 1 / f (Sinv y) := by
      field_simp [(hf_pos (Sinv y)).ne']
      linarith
    rw [← h3]
    exact (hSinv_sm.differentiable (by simp) y).hasDerivAt
  let ψ : ℝ → ℝ := fun τ => Sinv ((Lε / (2 * Real.pi)) * τ)
  have hψ_sm : ContDiff ℝ ∞ ψ := hSinv_sm.comp (contDiff_const.mul contDiff_id)
  have hψ_shift : ∀ τ, ψ (τ + 2 * Real.pi) = ψ τ + 2 * Real.pi := by
    intro τ
    dsimp only [ψ]
    have hmul : Lε / (2 * Real.pi) * (τ + 2 * Real.pi) = Lε / (2 * Real.pi) * τ + Lε := by
      field_simp [h2pi_pos.ne']
    rw [hmul, hSinv_shift]
  have hψ_zshift : ∀ (k : ℤ) (τ : ℝ), ψ (τ + (k : ℝ) * (2 * Real.pi)) = ψ τ + (k : ℝ) * (2 * Real.pi) := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro τ; simp
    · intro n ih τ
      have h1 : τ + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) = (τ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        push_cast; ring
      have ih' := ih τ
      push_cast at ih'
      rw [h1, hψ_shift, ih']
      push_cast; ring
    · intro n ih τ
      have h2 := hψ_shift (τ + (-(n : ℝ) - 1) * (2 * Real.pi))
      have h1 : τ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = τ + -(n : ℝ) * (2 * Real.pi) := by
        ring
      have ih' := ih τ
      push_cast at ih' ⊢
      rw [h1, ih'] at h2
      linarith
  have hψ_deriv : ∀ τ, HasDerivAt ψ ((Lε / (2 * Real.pi)) / f (ψ τ)) τ := by
    intro τ
    have hlin : HasDerivAt (fun r : ℝ => (Lε / (2 * Real.pi)) * r) (Lε / (2 * Real.pi)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Lε / (2 * Real.pi))
    have hc := (hSinv_deriv ((Lε / (2 * Real.pi)) * τ)).comp τ hlin
    have hval : 1 / f (Sinv ((Lε / (2 * Real.pi)) * τ)) * (Lε / (2 * Real.pi)) =
        (Lε / (2 * Real.pi)) / f (ψ τ) := by
      dsimp only [ψ]; ring
    rw [hval] at hc
    exact hc
  -- Define homotopy H : ℝ × Circle → S from γ to reparametrized Γ(t, ·)
  let pickAngle : Circle → ℝ := fun u => Classical.choose (Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u))
  have hpick : ∀ u, Circle.exp (pickAngle u) = u := fun u =>
    (Classical.choose_spec (Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u))).2
  let H : ℝ × Circle → S := fun p =>
    Γ (p.1 * t, Circle.exp ((1 - p.1) * pickAngle p.2 + p.1 * ψ (pickAngle p.2)))
  have hH_indep : ∀ (s θ : ℝ) (u : Circle), Circle.exp θ = u →
      H (s, u) = Γ (s * t, Circle.exp ((1 - s) * θ + s * ψ θ)) := by
    intro s θ u hθ
    dsimp only [H]
    obtain ⟨k, hk⟩ := exists_int_of_circleExp_eq ((hpick u).trans hθ.symm)
    have harg : (1 - s) * pickAngle u + s * ψ (pickAngle u) =
        ((1 - s) * θ + s * ψ θ) + (k : ℝ) * (2 * Real.pi) := by
      rw [hk, hψ_zshift]
      ring
    rw [harg, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ H := by
    intro p₀
    obtain ⟨σ, hσ_sm, hσ_ev⟩ := exists_local_inv_circleExp p₀.2
    let Hloc : ℝ × Circle → S := fun p =>
      Γ (p.1 * t, Circle.exp ((1 - p.1) * σ p.2 + p.1 * ψ (σ p.2)))
    have hHloc_sm : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Hloc p₀ := by
      have hf1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Circle => p.1 * t) p₀ :=
        contMDiffAt_fst.mul contMDiffAt_const
      have hσ_p : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Circle => σ p.2) p₀ :=
        hσ_sm.comp p₀ contMDiffAt_snd
      have hψσ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Circle => ψ (σ p.2)) p₀ :=
        hψ_sm.contMDiff.contMDiffAt.comp p₀ hσ_p
      have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × Circle => (1 - p.1) * σ p.2 + p.1 * ψ (σ p.2)) p₀ :=
        ((contMDiffAt_const.sub contMDiffAt_fst).mul hσ_p).add (contMDiffAt_fst.mul hψσ)
      have hexp : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
          (fun p : ℝ × Circle => Circle.exp ((1 - p.1) * σ p.2 + p.1 * ψ (σ p.2))) p₀ :=
        contMDiff_circleExp.contMDiffAt.comp p₀ harg
      exact hΓ.contMDiffAt.comp p₀ (hf1.prodMk hexp)
    have hev : H =ᶠ[nhds p₀] Hloc := by
      have hnhds : ∀ᶠ p : ℝ × Circle in nhds p₀, Circle.exp (σ p.2) = p.2 :=
        continuousAt_snd.eventually hσ_ev
      filter_upwards [hnhds] with p hp
      exact hH_indep p.1 (σ p.2) p.2 hp
    exact hHloc_sm.congr_of_eventuallyEq hev
  let η' : Circle → S := fun u => H (1, u)
  have hη'_sm : ContMDiff (𝓡 1) (𝓡 2) ∞ η' :=
    hH_sm.comp (contMDiff_const.prodMk contMDiff_id)
  have hH0 : ∀ u, H (0, u) = γ u := fun u => by
    dsimp only [H]
    simp [hpick u, hΓ0]
  have hMin_apply := hγMin η' hη'_sm ⟨H, hH_sm, hH0, fun _ => rfl⟩
  have hη'_exp : η' ∘ Circle.exp = (η ∘ Circle.exp) ∘ ψ := by
    ext τ
    change H (1, Circle.exp τ) = η (Circle.exp (ψ τ))
    rw [hH_indep 1 τ (Circle.exp τ) rfl]
    simp [η]
  have hE_η' : (∫ τ in Icc (0 : ℝ) (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1
      g.inner (η' (Circle.exp τ)) v v) ≤ Lε ^ 2 / (2 * Real.pi) := by
    have hpt : ∀ τ ∈ Icc (0 : ℝ) (2 * Real.pi),
        g.inner (η' (Circle.exp τ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1) ≤ (Lε / (2 * Real.pi)) ^ 2 := by
      intro τ _
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (ψ τ) :=
        (hη.comp contMDiff_circleExp).mdifferentiableAt (by simp)
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ψ τ
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((Lε / (2 * Real.pi)) / f (ψ τ))) :=
        (hψ_deriv τ).hasFDerivAt.hasMFDerivAt
      have hmd := (h1.hasMFDerivAt.comp τ h2).mfderiv
      rw [← hη'_exp] at hmd
      have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1 =
          ((Lε / (2 * Real.pi)) / f (ψ τ)) • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (ψ τ) 1 := by
        have h := DFunLike.congr_fun hmd 1
        have hsm1 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((Lε / (2 * Real.pi)) / f (ψ τ))) 1 = ((Lε / (2 * Real.pi)) / f (ψ τ)) • (1 : ℝ) := by
          simp
        exact h.trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (ψ τ)) hsm1).trans
          (map_smul _ _ _))
      have hpt_eq : η' (Circle.exp τ) = η (Circle.exp (ψ τ)) :=
        congrFun hη'_exp τ
      have hfn : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates, g.inner y₁ u u = g.inner y₂ u u := by
        intro y₁ y₂ hy u; subst hy; rfl
      have hlin : ∀ (a : ℝ) (y : S) (u : TangentSpace (𝓡 2) y),
          g.inner y (a • u) (a • u) = a ^ 2 * g.inner y u u := by
        intro a y u
        have h1' : g.inner y (a • u) = a • g.inner y u := map_smul (g.inner y) a u
        rw [map_smul, h1', smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      have hval : g.inner (η' (Circle.exp τ))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1) =
          ((Lε / (2 * Real.pi)) / f (ψ τ)) ^ 2 * spd (ψ τ) := by
        calc g.inner (η' (Circle.exp τ))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1)
            = g.inner (η (Circle.exp (ψ τ)))
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η' ∘ Circle.exp) τ 1) := hfn _ _ hpt_eq _
          _ = g.inner (η (Circle.exp (ψ τ)))
              (((Lε / (2 * Real.pi)) / f (ψ τ)) • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (ψ τ) 1)
              (((Lε / (2 * Real.pi)) / f (ψ τ)) • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (η ∘ Circle.exp) (ψ τ) 1) :=
              congrArg (fun u : Coordinates => g.inner (η (Circle.exp (ψ τ))) u u) hv
          _ = ((Lε / (2 * Real.pi)) / f (ψ τ)) ^ 2 * spd (ψ τ) := hlin _ _ _
      rw [hval]
      have hfsq : f (ψ τ) ^ 2 = spd (ψ τ) + ε ^ 2 :=
        Real.sq_sqrt (by linarith [hspd_nonneg (ψ τ), sq_nonneg ε])
      have hratio : spd (ψ τ) / f (ψ τ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (hf_pos (ψ τ))), hfsq]
        linarith [sq_nonneg ε]
      have hrearr : ((Lε / (2 * Real.pi)) / f (ψ τ)) ^ 2 * spd (ψ τ) =
          (Lε / (2 * Real.pi)) ^ 2 * (spd (ψ τ) / f (ψ τ) ^ 2) := by ring
      rw [hrearr]
      nlinarith [sq_nonneg (Lε / (2 * Real.pi))]
    obtain ⟨hspd'_sm, _, _⟩ := speedSq_props g hη'_sm
    have hmono := setIntegral_mono_on
      (hspd'_sm.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
      (continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc) measurableSet_Icc hpt
    have hconst : ∫ _ in Icc (0 : ℝ) (2 * Real.pi), (Lε / (2 * Real.pi)) ^ 2 =
        Lε ^ 2 / (2 * Real.pi) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le h2pi_pos.le, sub_zero]
      field_simp [h2pi_pos.ne']
    exact hmono.trans (le_of_eq hconst)
  have hLε_le : Lε ≤ (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      Real.sqrt (spd θ)) + 2 * Real.pi * ε := by
    have hLε_eq : Lε = ∫ θ in Icc (0 : ℝ) (2 * Real.pi), f θ := by
      dsimp only [Lε, Sfun]
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hLε_eq]
    have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f θ ≤ Real.sqrt (spd θ) + ε := by
      intro θ _
      dsimp only [f]
      have hsq_le : spd θ + ε ^ 2 ≤ (Real.sqrt (spd θ) + ε) ^ 2 := by
        have h1 : Real.sqrt (spd θ) ^ 2 = spd θ := Real.sq_sqrt (hspd_nonneg θ)
        nlinarith [Real.sqrt_nonneg (spd θ), hε]
      calc Real.sqrt (spd θ + ε ^ 2)
          ≤ Real.sqrt ((Real.sqrt (spd θ) + ε) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (spd θ) + ε := Real.sqrt_sq (by linarith [Real.sqrt_nonneg (spd θ), hε])
    have hmono := setIntegral_mono_on
      (hf_sm.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
      (((Real.continuous_sqrt.comp hspd_sm.continuous).add continuous_const).continuousOn.integrableOn_compact
        (μ := volume) isCompact_Icc) measurableSet_Icc hpt
    have hint_sq : IntegrableOn (fun θ : ℝ => Real.sqrt (spd θ)) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
      (Real.continuous_sqrt.comp hspd_sm.continuous).continuousOn.integrableOn_compact
        (μ := volume) isCompact_Icc
    have hint_eps : IntegrableOn (fun _ : ℝ => ε) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
      continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc
    have hadd : ∫ θ in Icc (0 : ℝ) (2 * Real.pi), (Real.sqrt (spd θ) + ε) =
        (∫ θ in Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (spd θ)) + 2 * Real.pi * ε := by
      rw [integral_add hint_sq hint_eps, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le h2pi_pos.le, sub_zero]
    exact hmono.trans (le_of_eq hadd)
  have hsq_mono : Lε ^ 2 / (2 * Real.pi) ≤
      ((∫ θ in Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (spd θ)) + 2 * Real.pi * ε) ^ 2 / (2 * Real.pi) := by
    apply div_le_div_of_nonneg_right _ h2pi_pos.le
    nlinarith [hLε_pos, hLε_le]
  exact hMin_apply.trans (hE_η'.trans hsq_mono)

/-- Cauchy-Schwarz identity for the speed function on `[0, 2π]`. -/
private lemma energy_sub_length_sq_eq_variance
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) {γ : Circle → S} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ) :
    let spd : ℝ → ℝ := fun θ =>
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
      g.inner (γ (Circle.exp θ)) v v
    let L : ℝ := ∫ θ in Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (spd θ)
    ∫ θ in Icc (0 : ℝ) (2 * Real.pi), (Real.sqrt (spd θ) - L / (2 * Real.pi)) ^ 2 =
      (∫ θ in Icc (0 : ℝ) (2 * Real.pi), spd θ) - L ^ 2 / (2 * Real.pi) := by
  intro spd L
  obtain ⟨hspd_sm, hspd_nonneg, _⟩ := speedSq_props g hγ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := L / (2 * Real.pi)
  have hexp : ∀ θ : ℝ, (Real.sqrt (spd θ) - c) ^ 2 =
      spd θ - 2 * c * Real.sqrt (spd θ) + c ^ 2 := by
    intro θ
    have hsq : Real.sqrt (spd θ) ^ 2 = spd θ := Real.sq_sqrt (hspd_nonneg θ)
    linarith [show (Real.sqrt (spd θ) - c) ^ 2 =
      Real.sqrt (spd θ) ^ 2 - 2 * c * Real.sqrt (spd θ) + c ^ 2 by ring]
  change ∫ θ in Icc (0 : ℝ) (2 * Real.pi), (Real.sqrt (spd θ) - c) ^ 2 = _
  simp_rw [hexp]
  have hint1 : IntegrableOn spd (Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hspd_sm.continuous.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc
  have hint2 : IntegrableOn (fun θ => 2 * c * Real.sqrt (spd θ)) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
    (continuous_const.mul (Real.continuous_sqrt.comp hspd_sm.continuous)).continuousOn.integrableOn_compact
      (μ := volume) isCompact_Icc
  have hint3 : IntegrableOn (fun _ : ℝ => c ^ 2) (Icc (0 : ℝ) (2 * Real.pi)) volume :=
    continuousOn_const.integrableOn_compact (μ := volume) isCompact_Icc
  have hint12 : IntegrableOn (fun θ : ℝ => spd θ - 2 * c * Real.sqrt (spd θ))
      (Icc (0 : ℝ) (2 * Real.pi)) volume := hint1.sub hint2
  rw [integral_add hint12 hint3, integral_sub hint1 hint2, integral_const_mul,
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le h2pi_pos.le, sub_zero]
  dsimp only [c, L]
  field_simp [h2pi_pos.ne']
  ring

/-- A continuous linear endomorphism of `Coordinates` with nonzero `2×2` determinant is a
continuous linear equivalence. -/
private def clmEquivOfDetNeZero (M : Coordinates →L[ℝ] Coordinates)
    (hdet : (M ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0])) 0 *
      (M ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1])) 1 -
      (M ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0])) 1 *
      (M ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1])) 0 ≠ 0) :
    Coordinates ≃L[ℝ] Coordinates := by
  let c0 : Coordinates := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let c1 : Coordinates := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let a00 : ℝ := (M c0) 0
  let a10 : ℝ := (M c0) 1
  let a01 : ℝ := (M c1) 0
  let a11 : ℝ := (M c1) 1
  let detM : ℝ := a00 * a11 - a10 * a01
  have hdetM : detM ≠ 0 := hdet
  have hM_apply : ∀ q : Coordinates, M q = (q 0) • (M c0) + (q 1) • (M c1) := by
    intro q
    have hq : q = (q 0) • c0 + (q 1) • c1 := by
      ext i; fin_cases i <;> simp [c0, c1]
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul]
  exact LinearEquiv.toContinuousLinearEquiv
    { toFun := M
      invFun := fun q => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(a11 * q 0 - a01 * q 1) / detM, (-a10 * q 0 + a00 * q 1) / detM]
      map_add' := M.map_add
      map_smul' := M.map_smul
      left_inv := fun q => by
        ext i
        fin_cases i
        · change (a11 * (M q) 0 - a01 * (M q) 1) / detM = q 0
          rw [hM_apply q]
          change (a11 * (q 0 * a00 + q 1 * a01) - a01 * (q 0 * a10 + q 1 * a11)) / detM = q 0
          rw [div_eq_iff hdetM]; dsimp only [detM]; ring
        · change (-a10 * (M q) 0 + a00 * (M q) 1) / detM = q 1
          rw [hM_apply q]
          change (-a10 * (q 0 * a00 + q 1 * a01) + a00 * (q 0 * a10 + q 1 * a11)) / detM = q 1
          rw [div_eq_iff hdetM]; dsimp only [detM]; ring
      right_inv := fun q => by
        ext i
        fin_cases i
        · rw [hM_apply]
          change (a11 * q 0 - a01 * q 1) / detM * a00 +
            (-a10 * q 0 + a00 * q 1) / detM * a01 = q 0
          have hnum : (a11 * q 0 - a01 * q 1) / detM * a00 +
              (-a10 * q 0 + a00 * q 1) / detM * a01 =
              ((a11 * q 0 - a01 * q 1) * a00 + (-a10 * q 0 + a00 * q 1) * a01) / detM := by ring
          rw [hnum, div_eq_iff hdetM]; dsimp only [detM]; ring
        · rw [hM_apply]
          change (a11 * q 0 - a01 * q 1) / detM * a10 +
            (-a10 * q 0 + a00 * q 1) / detM * a11 = q 1
          have hnum : (a11 * q 0 - a01 * q 1) / detM * a10 +
              (-a10 * q 0 + a00 * q 1) / detM * a11 =
              ((a11 * q 0 - a01 * q 1) * a10 + (-a10 * q 0 + a00 * q 1) * a11) / detM := by ring
          rw [hnum, div_eq_iff hdetM]; dsimp only [detM]; ring }

/-- A smooth map `γ : Circle → S` with nonzero derivative along `Circle.exp` everywhere is a
smooth immersion `IsImmersion (𝓡 1) (𝓡 2) ∞ γ`. -/
private lemma isImmersion_of_nonzero_velocity
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {γ : Circle → S} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ)
    (hvel : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1 ≠ 0) :
    IsImmersion (𝓡 1) (𝓡 2) ∞ γ := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let eqLin : (E1 × E1) ≃ₗ[ℝ] Coordinates :=
    { toFun := fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1 0, p.2 0]
      invFun := fun q => ((WithLp.equiv 2 (Fin 1 → ℝ)).symm ![q 0],
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![q 1])
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r p => by ext i; fin_cases i <;> rfl
      left_inv := fun p => by
        ext i <;> fin_cases i <;> rfl
      right_inv := fun q => by
        ext i; fin_cases i <;> rfl }
  let eqCL : (E1 × E1) ≃L[ℝ] Coordinates := eqLin.toContinuousLinearEquiv
  refine ⟨E1, inferInstance, inferInstance, fun u₀ => ?_⟩
  let φ : OpenPartialHomeomorph Circle E1 := chartAt E1 u₀
  let ψ : OpenPartialHomeomorph S Coordinates := chartAt Coordinates (γ u₀)
  have hφ_atlas : φ ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 1) (n := ∞) u₀
  have hψ_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) (γ u₀)
  have hφ_md : φ.MDifferentiable (𝓡 1) (𝓡 1) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ_atlas).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas hφ_atlas).mdifferentiableOn (by simp)⟩
  have hψ_md : ψ.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ_atlas).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas hψ_atlas).mdifferentiableOn (by simp)⟩
  have hu₀_src : u₀ ∈ φ.source := mem_chart_source E1 u₀
  have hγu₀_src : γ u₀ ∈ ψ.source := mem_chart_source Coordinates (γ u₀)
  let x₀ : E1 := φ u₀
  have hx₀_tgt : x₀ ∈ φ.target := φ.map_source hu₀_src
  let g₀ : E1 → Coordinates := ψ ∘ γ ∘ φ.symm
  have hg₀_sm : ContDiffAt ℝ ∞ g₀ x₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ φ.symm x₀ :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ_atlas).contMDiffAt (φ.open_target.mem_nhds hx₀_tgt)
    have h2 : ContMDiffAt (𝓡 1) (𝓡 2) ∞ γ (φ.symm x₀) := hγ.contMDiffAt
    have h3 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ ψ (γ (φ.symm x₀)) := by
      have hpt : φ.symm x₀ = u₀ := φ.left_inv hu₀_src
      rw [hpt]
      exact (contMDiffOn_of_mem_maximalAtlas hψ_atlas).contMDiffAt (ψ.open_source.mem_nhds hγu₀_src)
    exact h3.comp x₀ (h2.comp x₀ h1)
  let e0 : E1 := (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1]
  let v₀ : Coordinates := fderiv ℝ g₀ x₀ e0
  have hv₀_ne : v₀ ≠ 0 := by
    obtain ⟨θ₀, _, hθ₀⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ u₀)
    have hvel0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ₀ 1 ≠ 0 := hvel θ₀
    have hγd : MDifferentiableAt (𝓡 1) (𝓡 2) γ (Circle.exp θ₀) := hγ.mdifferentiableAt (by simp)
    have hexpd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ₀ :=
      (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
    let w1 : TangentSpace (𝓡 1) u₀ := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ₀ 1
    have hγw1_ne : mfderiv (𝓡 1) (𝓡 2) γ u₀ w1 ≠ 0 := by
      have hcomp := DFunLike.congr_fun (mfderiv_comp θ₀ hγd hexpd) 1
      have hfn : ∀ (y₁ y₂ : Circle), y₁ = y₂ → ∀ u : E1,
          mfderiv (𝓡 1) (𝓡 2) γ y₁ u = mfderiv (𝓡 1) (𝓡 2) γ y₂ u := by
        intro y₁ y₂ hy u; subst hy; rfl
      intro h0
      exact hvel0 (hcomp.trans ((hfn (Circle.exp θ₀) u₀ hθ₀ w1).trans h0))
    let w2 : E1 := mfderiv (𝓡 1) (𝓡 1) φ u₀ w1
    have hψ_inj := hψ_md.mfderiv_injective hγu₀_src
    have hψγ_ne : mfderiv (𝓡 2) (𝓡 2) ψ (γ u₀) (mfderiv (𝓡 1) (𝓡 2) γ u₀ w1) ≠ 0 := by
      intro h0
      exact hγw1_ne (hψ_inj (h0.trans (map_zero _).symm))
    have hchain : fderiv ℝ g₀ x₀ w2 =
        mfderiv (𝓡 2) (𝓡 2) ψ (γ u₀) (mfderiv (𝓡 1) (𝓡 2) γ u₀ w1) := by
      have hφ_symm_w2 : mfderiv (𝓡 1) (𝓡 1) φ.symm x₀ w2 = w1 := by
        have hcomp := mfderiv_comp u₀ (hφ_md.2.mdifferentiableAt (φ.open_target.mem_nhds hx₀_tgt))
          (hφ_md.1.mdifferentiableAt (φ.open_source.mem_nhds hu₀_src))
        have hev : (φ.symm ∘ φ) =ᶠ[nhds u₀] id := by
          filter_upwards [φ.open_source.mem_nhds hu₀_src] with y hy
          exact φ.left_inv hy
        have hid : mfderiv (𝓡 1) (𝓡 1) (φ.symm ∘ φ) u₀ =
            ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) u₀) := by
          rw [hev.mfderiv_eq, mfderiv_id]
        exact (DFunLike.congr_fun (hid.symm.trans hcomp) w1).symm
      have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) ψ (γ (φ.symm x₀)) := by
        rw [φ.left_inv hu₀_src]
        exact hψ_md.1.mdifferentiableAt (ψ.open_source.mem_nhds hγu₀_src)
      have hmd2 : MDifferentiableAt (𝓡 1) (𝓡 2) γ (φ.symm x₀) := hγ.mdifferentiableAt (by simp)
      have hmd3 : MDifferentiableAt (𝓡 1) (𝓡 1) φ.symm x₀ :=
        hφ_md.2.mdifferentiableAt (φ.open_target.mem_nhds hx₀_tgt)
      have hc1 := mfderiv_comp x₀ (hmd1.comp (φ.symm x₀) hmd2) hmd3
      have hc2 := mfderiv_comp (φ.symm x₀) hmd1 hmd2
      have hpt : φ.symm x₀ = u₀ := φ.left_inv hu₀_src
      have hev1 : mfderiv (𝓡 1) (𝓡 2) g₀ x₀ w2 =
          mfderiv (𝓡 2) (𝓡 2) ψ (γ (φ.symm x₀))
            (mfderiv (𝓡 1) (𝓡 2) γ (φ.symm x₀) (mfderiv (𝓡 1) (𝓡 1) φ.symm x₀ w2)) := by
        have ha := DFunLike.congr_fun hc1 w2
        have hb := DFunLike.congr_fun hc2 (mfderiv (𝓡 1) (𝓡 1) φ.symm x₀ w2)
        exact ha.trans hb
      have hfn : ∀ (y₁ y₂ : Circle), y₁ = y₂ → ∀ u : E1,
          mfderiv (𝓡 2) (𝓡 2) ψ (γ y₁) (mfderiv (𝓡 1) (𝓡 2) γ y₁ u) =
          mfderiv (𝓡 2) (𝓡 2) ψ (γ y₂) (mfderiv (𝓡 1) (𝓡 2) γ y₂ u) := by
        intro y₁ y₂ hy u; subst hy; rfl
      have hmf_fd : fderiv ℝ g₀ x₀ w2 = mfderiv (𝓡 1) (𝓡 2) g₀ x₀ w2 := by
        rw [mfderiv_eq_fderiv]; rfl
      exact (hmf_fd.trans hev1).trans
        ((hfn (φ.symm x₀) u₀ hpt (mfderiv (𝓡 1) (𝓡 1) φ.symm x₀ w2)).trans
          (congrArg (fun u : E1 => mfderiv (𝓡 2) (𝓡 2) ψ (γ u₀) (mfderiv (𝓡 1) (𝓡 2) γ u₀ u))
            hφ_symm_w2))
    have hw2_eq : w2 = (w2 0) • e0 := by
      ext i
      fin_cases i
      change w2 0 = (w2 0) * 1
      ring
    intro hv0
    apply hψγ_ne
    rw [← hchain, hw2_eq, map_smul, show fderiv ℝ g₀ x₀ e0 = 0 from hv0, smul_zero]
    rfl
  let n₀ : Coordinates := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(v₀ 1), v₀ 0]
  let d : ℝ := v₀ 0 ^ 2 + v₀ 1 ^ 2
  have hd_pos : 0 < d := by
    have hne : v₀ 0 ≠ 0 ∨ v₀ 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv₀_ne
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hne with h0 | h1
    · dsimp only [d]; positivity
    · dsimp only [d]; positivity
  let Llin : Coordinates ≃ₗ[ℝ] Coordinates :=
    { toFun := fun p => (p 0) • v₀ + (p 1) • n₀
      invFun := fun q => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(v₀ 0 * q 0 + v₀ 1 * q 1) / d, (-v₀ 1 * q 0 + v₀ 0 * q 1) / d]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [n₀] <;> ring
      map_smul' := fun r p => by
        ext i; fin_cases i <;> simp [n₀] <;> ring
      left_inv := fun p => by
        ext i
        fin_cases i
        · change (v₀ 0 * (p 0 * v₀ 0 + p 1 * -v₀ 1) + v₀ 1 * (p 0 * v₀ 1 + p 1 * v₀ 0)) / d = p 0
          rw [div_eq_iff hd_pos.ne']; dsimp only [d]; ring
        · change (-v₀ 1 * (p 0 * v₀ 0 + p 1 * -v₀ 1) + v₀ 0 * (p 0 * v₀ 1 + p 1 * v₀ 0)) / d = p 1
          rw [div_eq_iff hd_pos.ne']; dsimp only [d]; ring
      right_inv := fun q => by
        ext i
        fin_cases i
        · change (v₀ 0 * q 0 + v₀ 1 * q 1) / d * v₀ 0 + (-v₀ 1 * q 0 + v₀ 0 * q 1) / d * -v₀ 1 = q 0
          have hnum : (v₀ 0 * q 0 + v₀ 1 * q 1) / d * v₀ 0 + (-v₀ 1 * q 0 + v₀ 0 * q 1) / d * -v₀ 1 =
              ((v₀ 0 * q 0 + v₀ 1 * q 1) * v₀ 0 + (-v₀ 1 * q 0 + v₀ 0 * q 1) * -v₀ 1) / d := by ring
          rw [hnum, div_eq_iff hd_pos.ne']; dsimp only [d]; ring
        · change (v₀ 0 * q 0 + v₀ 1 * q 1) / d * v₀ 1 + (-v₀ 1 * q 0 + v₀ 0 * q 1) / d * v₀ 0 = q 1
          have hnum : (v₀ 0 * q 0 + v₀ 1 * q 1) / d * v₀ 1 + (-v₀ 1 * q 0 + v₀ 0 * q 1) / d * v₀ 0 =
              ((v₀ 0 * q 0 + v₀ 1 * q 1) * v₀ 1 + (-v₀ 1 * q 0 + v₀ 0 * q 1) * v₀ 0) / d := by ring
          rw [hnum, div_eq_iff hd_pos.ne']; dsimp only [d]; ring }
  let L : Coordinates ≃L[ℝ] Coordinates := Llin.toContinuousLinearEquiv
  let proj0 : Coordinates →L[ℝ] E1 :=
    (ContinuousLinearMap.fst ℝ E1 E1).comp eqCL.symm.toContinuousLinearMap
  let proj1 : Coordinates →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ E1 E1).comp eqCL.symm.toContinuousLinearMap)
  let Φ : Coordinates → Coordinates := fun p => g₀ (proj0 p) + (proj1 p) • n₀
  let p₀ : Coordinates := eqCL (x₀, 0)
  have hp₀_proj0 : proj0 p₀ = x₀ := by
    dsimp only [proj0, p₀]
    simp
  have hp₀_proj1 : proj1 p₀ = 0 := by
    dsimp only [proj1, p₀]
    simp
  have hΦ_sm : ContDiffAt ℝ ∞ Φ p₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun p => g₀ (proj0 p)) p₀ := by
      have h0 : ContDiffAt ℝ ∞ g₀ (proj0 p₀) := by rwa [hp₀_proj0]
      exact h0.comp p₀ proj0.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun p => (proj1 p) • n₀) p₀ :=
      proj1.contDiff.contDiffAt.smul contDiffAt_const
    exact h1.add h2
  have hΦ_fderiv : HasFDerivAt Φ (L : Coordinates →L[ℝ] Coordinates) p₀ := by
    have h1 : HasFDerivAt (fun p => g₀ (proj0 p)) ((fderiv ℝ g₀ x₀).comp proj0) p₀ := by
      have hg0d : HasFDerivAt g₀ (fderiv ℝ g₀ x₀) (proj0 p₀) := by
        rw [hp₀_proj0]
        exact (hg₀_sm.differentiableAt (by simp)).hasFDerivAt
      exact hg0d.comp p₀ proj0.hasFDerivAt
    have h2 : HasFDerivAt (fun p => (proj1 p) • n₀) (proj1.smulRight n₀) p₀ :=
      proj1.hasFDerivAt.smul_const n₀
    have hsum := h1.add h2
    have hLeq : ((fderiv ℝ g₀ x₀).comp proj0) + proj1.smulRight n₀ = (L : Coordinates →L[ℝ] Coordinates) := by
      ext p
      have hp0 : proj0 p = (p 0) • e0 := by
        ext i; fin_cases i
        change p 0 = (p 0) * 1
        ring
      have hp1 : proj1 p = p 1 := by
        simp [proj1, eqCL, eqLin]
      simp [L, Llin, hp0, hp1, map_smul, v₀]
    rwa [hLeq] at hsum
  let hΦ : OpenPartialHomeomorph Coordinates Coordinates :=
    hΦ_sm.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  have hp₀_src : p₀ ∈ hΦ.source := hΦ_sm.mem_toOpenPartialHomeomorph_source hΦ_fderiv (by simp)
  have hΦp₀ : hΦ p₀ = ψ (γ u₀) := by
    change g₀ (proj0 p₀) + (proj1 p₀) • n₀ = ψ (γ u₀)
    rw [hp₀_proj0, hp₀_proj1, zero_smul, add_zero]
    dsimp only [g₀, x₀]
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hu₀_src]
  have hΦp₀_tgt : ψ (γ u₀) ∈ hΦ.target := by
    rw [← hΦp₀]
    exact hΦ_sm.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by simp)
  -- Explicit open neighborhood U₁ of p₀ where Φ is C^∞
  let U₀ : Set E1 := φ.target ∩ φ.symm ⁻¹' (γ ⁻¹' ψ.source)
  have hU₀_open : IsOpen U₀ :=
    φ.symm.continuousOn.isOpen_inter_preimage φ.open_target (ψ.open_source.preimage hγ.continuous)
  let U₁ : Set Coordinates := proj0 ⁻¹' U₀
  have hU₁_open : IsOpen U₁ := hU₀_open.preimage proj0.continuous
  have hp₀_U₁ : p₀ ∈ U₁ := by
    change proj0 p₀ ∈ U₀
    rw [hp₀_proj0]
    refine ⟨hx₀_tgt, ?_⟩
    change γ (φ.symm (φ u₀)) ∈ ψ.source
    rwa [φ.left_inv hu₀_src]
  have hg₀_U₀ : ContDiffOn ℝ ∞ g₀ U₀ := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn (𝓡 1) (𝓡 1) ∞ φ.symm U₀ :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ_atlas).mono Set.inter_subset_left
    have h2 : ContMDiffOn (𝓡 1) (𝓡 2) ∞ (γ ∘ φ.symm) U₀ :=
      (hγ.contMDiffOn (s := Set.univ)).comp h1 (fun _ _ => Set.mem_univ _)
    exact (contMDiffOn_of_mem_maximalAtlas hψ_atlas).comp h2 (fun _ hx => hx.2)
  have hΦ_U₁ : ContDiffOn ℝ ∞ Φ U₁ :=
    (hg₀_U₀.comp proj0.contDiff.contDiffOn (fun _ hp => hp)).add
      (proj1.contDiff.contDiffOn.smul contDiffOn_const)
  let c0 : Coordinates := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let c1 : Coordinates := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let detΦ : Coordinates → ℝ := fun p =>
    (fderiv ℝ Φ p c0) 0 * (fderiv ℝ Φ p c1) 1 - (fderiv ℝ Φ p c0) 1 * (fderiv ℝ Φ p c1) 0
  have hdet_cont : ContinuousOn detΦ U₁ := by
    have hfd_on : ContDiffOn ℝ 0 (fun p => fderiv ℝ Φ p) U₁ := by
      have hfd_within := hΦ_U₁.fderivWithin hU₁_open.uniqueDiffOn (m := 0) (by simp)
      refine hfd_within.congr (fun p hp => ?_)
      exact (fderivWithin_of_isOpen hU₁_open hp).symm
    have hfd_cont : ContinuousOn (fun p => fderiv ℝ Φ p) U₁ := hfd_on.continuousOn
    have hc0 : ContinuousOn (fun p => fderiv ℝ Φ p c0) U₁ :=
      hfd_cont.clm_apply continuousOn_const
    have hc1 : ContinuousOn (fun p => fderiv ℝ Φ p c1) U₁ :=
      hfd_cont.clm_apply continuousOn_const
    have hp0 : Continuous (fun q : Coordinates => q 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have hp1 : Continuous (fun q : Coordinates => q 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((hp0.comp_continuousOn hc0).mul (hp1.comp_continuousOn hc1)).sub
      ((hp1.comp_continuousOn hc0).mul (hp0.comp_continuousOn hc1))
  have hdet_p₀ : detΦ p₀ ≠ 0 := by
    have hfd0 : fderiv ℝ Φ p₀ = (L : Coordinates →L[ℝ] Coordinates) := hΦ_fderiv.fderiv
    have hL0 : L c0 = v₀ := by
      ext i; fin_cases i <;> simp [L, Llin, c0, n₀]
    have hL1 : L c1 = n₀ := by
      ext i; fin_cases i <;> simp [L, Llin, c1, n₀]
    have hval : detΦ p₀ = d := by
      dsimp only [detΦ]
      rw [hfd0]
      change (L c0) 0 * (L c1) 1 - (L c0) 1 * (L c1) 0 = d
      rw [hL0, hL1]
      change v₀ 0 * v₀ 0 - v₀ 1 * (-v₀ 1) = v₀ 0 ^ 2 + v₀ 1 ^ 2
      ring
    rw [hval]
    exact hd_pos.ne'
  let V : Set Coordinates := hΦ.source ∩ (U₁ ∩ detΦ ⁻¹' {r : ℝ | r ≠ 0})
  have hV_open : IsOpen V :=
    hΦ.open_source.inter (hdet_cont.isOpen_inter_preimage hU₁_open isOpen_ne)
  have hp₀_V : p₀ ∈ V := ⟨hp₀_src, hp₀_U₁, hdet_p₀⟩
  let hΦ' : OpenPartialHomeomorph Coordinates Coordinates := hΦ.restr V
  have hΦ'_src : hΦ'.source = V := by
    rw [OpenPartialHomeomorph.restr_source, hV_open.interior_eq]
    exact Set.inter_eq_right.mpr (fun y hy => hy.1)
  have hp₀_src' : p₀ ∈ hΦ'.source := by rw [hΦ'_src]; exact hp₀_V
  have hΦ'p₀ : hΦ' p₀ = ψ (γ u₀) := hΦp₀
  have hΦ'p₀_tgt : ψ (γ u₀) ∈ hΦ'.target := by
    rw [← hΦ'p₀]
    exact hΦ'.map_source hp₀_src'
  have hΦ'_sm_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ hΦ' hΦ'.source := by
    rw [contMDiffOn_iff_contDiffOn]
    exact hΦ_U₁.mono (fun y hy => (hΦ'_src ▸ hy).2.1)
  have hΦ'_symm_sm_on : ContMDiffOn (𝓡 2) (𝓡 2) ∞ hΦ'.symm hΦ'.target := by
    rw [contMDiffOn_iff_contDiffOn]
    intro z hz
    let p : Coordinates := hΦ'.symm z
    have hpV : p ∈ V := hΦ'_src ▸ hΦ'.map_target hz
    have hpU₁ : p ∈ U₁ := hpV.2.1
    have hdet_p : detΦ p ≠ 0 := hpV.2.2
    have hΦ_at_p : ContDiffAt ℝ ∞ Φ p := hΦ_U₁.contDiffAt (hU₁_open.mem_nhds hpU₁)
    let Lp : Coordinates ≃L[ℝ] Coordinates := clmEquivOfDetNeZero (fderiv ℝ Φ p) hdet_p
    have hF_p : HasFDerivAt (hΦ' : Coordinates → Coordinates) (Lp : Coordinates →L[ℝ] Coordinates) p := by
      have heq : (Lp : Coordinates →L[ℝ] Coordinates) = fderiv ℝ Φ p := by
        ext q; rfl
      rw [heq]
      exact (hΦ_at_p.differentiableAt (by simp)).hasFDerivAt
    exact (hΦ'.contDiffAt_symm hz hF_p hΦ_at_p).contDiffWithinAt
  let codChart : OpenPartialHomeomorph S Coordinates := ψ.trans hΦ'.symm
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · refine hΦ'_symm_sm_on.comp
        ((contMDiffOn_of_mem_maximalAtlas hψ_atlas).mono Set.inter_subset_left) ?_
      intro y hy
      exact hy.2
    · refine (contMDiffOn_symm_of_mem_maximalAtlas hψ_atlas).comp
        (hΦ'_sm_on.mono Set.inter_subset_left) ?_
      intro z hz
      exact hz.2
  have hγu₀_cod : γ u₀ ∈ codChart.source := ⟨hγu₀_src, hΦ'p₀_tgt⟩
  let D : Set Circle := φ.source ∩ γ ⁻¹' codChart.source ∩
    φ ⁻¹' ((fun x : E1 => eqCL (x, 0)) ⁻¹' hΦ'.source)
  have hD_open : IsOpen D := by
    have h1 : IsOpen (γ ⁻¹' codChart.source) := codChart.open_source.preimage hγ.continuous
    have h2 : IsOpen ((fun x : E1 => eqCL (x, 0)) ⁻¹' hΦ'.source) :=
      hΦ'.open_source.preimage (eqCL.continuous.comp (continuous_id.prodMk continuous_const))
    have h3 : IsOpen (φ.source ∩ φ ⁻¹' ((fun x : E1 => eqCL (x, 0)) ⁻¹' hΦ'.source)) :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source h2
    have heq : D = (φ.source ∩ φ ⁻¹' ((fun x : E1 => eqCL (x, 0)) ⁻¹' hΦ'.source)) ∩
        γ ⁻¹' codChart.source := by
      ext y
      exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hc⟩, hb⟩, fun ⟨⟨ha, hc⟩, hb⟩ => ⟨⟨ha, hb⟩, hc⟩⟩
    rw [heq]
    exact h3.inter h1
  have hu₀_D : u₀ ∈ D := ⟨⟨hu₀_src, hγu₀_cod⟩, hp₀_src'⟩
  let domChart : OpenPartialHomeomorph Circle E1 := φ.restr D
  have hdom_src : domChart.source = D := by
    rw [OpenPartialHomeomorph.restr_source, hD_open.interior_eq]
    exact Set.inter_eq_right.mpr (fun y hy => hy.1.1)
  have hu₀_dom : u₀ ∈ domChart.source := by rw [hdom_src]; exact hu₀_D
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · exact (contMDiffOn_of_mem_maximalAtlas hφ_atlas).mono (fun y hy => (hdom_src ▸ hy).1.1)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ_atlas).mono (fun _ hx => hx.1)
  have hsrc_sub : domChart.source ⊆ γ ⁻¹' codChart.source := by
    intro y hy
    rw [hdom_src] at hy
    exact hy.1.2
  have hwritten : EqOn ((codChart.extend (𝓡 2)) ∘ γ ∘ (domChart.extend (𝓡 1)).symm)
      (eqCL ∘ (·, 0)) (domChart.extend (𝓡 1)).target := by
    intro x hx
    change hΦ'.symm (ψ (γ (φ.symm x))) = eqCL (x, 0)
    have hx' : x ∈ domChart.target := hx.2
    have hxs : φ.symm x ∈ domChart.source := domChart.map_target hx'
    rw [hdom_src] at hxs
    have hmem : eqCL (x, 0) ∈ hΦ'.source := by
      have h1 : eqCL (φ (φ.symm x), 0) ∈ hΦ'.source := hxs.2
      rwa [φ.right_inv hx'.1] at h1
    have hΦx : hΦ' (eqCL (x, 0)) = ψ (γ (φ.symm x)) := by
      change g₀ (proj0 (eqCL (x, 0))) + (proj1 (eqCL (x, 0))) • n₀ = ψ (γ (φ.symm x))
      have hp0 : proj0 (eqCL (x, 0)) = x := by dsimp only [proj0]; simp
      have hp1 : proj1 (eqCL (x, 0)) = 0 := by dsimp only [proj1]; simp
      rw [hp0, hp1, zero_smul, add_zero]
      rfl
    rw [← hΦx, hΦ'.left_inv hmem]
  exact IsImmersionAtOfComplement.mk_of_charts eqCL domChart codChart hu₀_dom hγu₀_cod
    hdom_mem hcod_mem hsrc_sub hwritten

/-- Smoothness of `g.inner (Γ(t, e^{iθ})) (∂_θ Γ) (∂_θ Γ)` in `(t, θ)`. -/
private lemma contDiff_variation_speedSq
    {S : Type} [TopologicalSpace S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (g : SurfaceMetric S) (Γ : ℝ × Circle → S)
    (hΓ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (p.1, u)) ∘ Circle.exp) p.2 1
      g.inner (Γ (p.1, Circle.exp p.2)) v v) := by
  let _ : Bundle.RiemannianBundle (TangentSpace (𝓡 2) (M := S)) := ⟨g.toRiemannianMetric⟩
  let F : ℝ × ℝ → S := fun p => Γ (p.1, Circle.exp p.2)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ F :=
    hΓ.comp ((contDiff_fst.contMDiff).prodMk (contMDiff_circleExp.comp contDiff_snd.contMDiff))
  have hpart : ∀ p : ℝ × ℝ,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (p.1, u)) ∘ Circle.exp) p.2 1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p (0, 1) := by
    intro p
    have hinc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun θ : ℝ => (p.1, θ)) p.2
        (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasMFDerivAt
    have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p := hF.mdifferentiableAt (by simp)
    have hcomp := (hFd.hasMFDerivAt.comp p.2 hinc).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (F ∘ fun θ => (p.1, θ)) p.2 1 = _
    rw [hcomp]
    rfl
  have htm := hF.contMDiff_tangentMap (m := ∞) (by simp)
  have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun p : ℝ × ℝ =>
        (⟨p, ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := by
    intro p
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have htriv : (fun q : ℝ × ℝ => (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p
        (⟨q, ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))).2) =
        fun _ => ((0, 1) : ℝ × ℝ) := by
      ext q
      · simp
      · simp
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : ℝ × ℝ => (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p
        (⟨q, ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))).2) p
    rw [htriv]
    exact contMDiffAt_const (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (x := p)
      (c := ((0, 1) : ℝ × ℝ))
  have hcomp := htm.comp hsec
  have hinner : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ =>
        g.inner (F p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p (0, 1))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p (0, 1))) := hcomp.inner_bundle hcomp
  rw [contMDiff_iff_contDiff] at hinner
  have heq : (fun p : ℝ × ℝ =>
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (p.1, u)) ∘ Circle.exp) p.2 1
      g.inner (Γ (p.1, Circle.exp p.2)) v v) =
      (fun p : ℝ × ℝ =>
        g.inner (F p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p (0, 1))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) F p (0, 1))) := by
    funext p
    dsimp only [F]
    rw [hpart p]
  rwa [heq]

/-- Differentiability at `t = 0` of `t ↦ ∫ θ in [0, 2π], √(H (t, θ))` when `H` is smooth and
strictly positive on `{0} × [0, 2π]`. -/
private lemma differentiableAt_setIntegral_sqrt_of_smooth_pos
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hHpos : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < H (0, θ)) :
    DifferentiableAt ℝ (fun t => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (H (t, θ))) 0 := by
  let s : Set ℝ := Icc (0 : ℝ) (2 * Real.pi)
  have hs_comp : IsCompact s := isCompact_Icc
  let W : Set (ℝ × ℝ) := {p | 0 < H p}
  have hW_open : IsOpen W := isOpen_lt continuous_const hH.continuous
  have h0s_sub : ({(0 : ℝ)} ×ˢ s) ⊆ W := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    simp only [Set.mem_singleton_iff] at ht
    subst ht
    exact hHpos θ hθ
  obtain ⟨U, V, hU_open, hV_open, h0U, hsV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hs_comp hW_open h0s_sub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U (Set.mem_singleton 0))
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hIcc_sub : Icc (-δ') δ' ×ˢ s ⊆ W := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    apply hUV_sub
    refine ⟨hball ?_, hsV hθ⟩
    dsimp only [δ'] at ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  let Φ : ℝ → ℝ → ℝ := fun t θ => Real.sqrt (H (t, θ))
  let Φ' : ℝ → ℝ → ℝ := fun t θ => fderiv ℝ H (t, θ) (1, 0) / (2 * Real.sqrt (H (t, θ)))
  have hΦ_deriv : ∀ θ ∈ s, ∀ t ∈ Icc (-δ') δ', HasDerivAt (fun r => Φ r θ) (Φ' t θ) t := by
    intro θ hθ t ht
    have hpos : 0 < H (t, θ) := hIcc_sub ⟨ht, hθ⟩
    have hpath : HasDerivAt (fun r : ℝ => (r, θ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
    have hHt : HasDerivAt (fun r : ℝ => H (r, θ)) (fderiv ℝ H (t, θ) (1, 0)) t :=
      ((hH.differentiable (by simp) (t, θ)).hasFDerivAt).comp_hasDerivAt t hpath
    have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp t hHt
    have hval : 1 / (2 * Real.sqrt (H (t, θ))) * fderiv ℝ H (t, θ) (1, 0) = Φ' t θ := by
      dsimp only [Φ']; ring
    rwa [hval] at hcomp
  have hΦ'_cont : ContinuousOn (fun p : ℝ × ℝ => Φ' p.1 p.2) (Icc (-δ') δ' ×ˢ s) := by
    have hfd_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ H p (1, 0)) :=
      ((hH.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const
    have hden_cont : Continuous (fun p : ℝ × ℝ => 2 * Real.sqrt (H p)) :=
      continuous_const.mul (Real.continuous_sqrt.comp hH.continuous)
    refine hfd_cont.continuousOn.div hden_cont.continuousOn ?_
    intro p hp
    exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hIcc_sub hp))
  have hcomp_prod : IsCompact (Icc (-δ') δ' ×ˢ s) := isCompact_Icc.prod hs_comp
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ Icc (-δ') δ' ×ˢ s, ‖Φ' p.1 p.2‖ ≤ C := by
    have hne : (Icc (-δ') δ' ×ˢ s).Nonempty :=
      ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, by positivity⟩⟩
    obtain ⟨p₀, _, hmax⟩ := hcomp_prod.exists_isMaxOn hne hΦ'_cont.norm
    exact ⟨‖Φ' p₀.1 p₀.2‖, fun p hp => hmax hp⟩
  have hμ_fin : IsFiniteMeasure (volume.restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hs_comp.measure_lt_top (μ := volume)⟩
  have hΦ_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (Φ t) (volume.restrict s) :=
    Filter.Eventually.of_forall (fun t =>
      (Real.continuous_sqrt.comp (hH.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
  have hΦ_int : Integrable (Φ 0) (volume.restrict s) :=
    (Real.continuous_sqrt.comp (hH.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact
      (μ := volume) hs_comp
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) (volume.restrict s) := by
    have hcont0 : ContinuousOn (Φ' 0) s :=
      hΦ'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨by linarith, by linarith⟩, hθ⟩)
    exact hcont0.aestronglyMeasurable measurableSet_Icc
  have h_bound : ∀ᵐ θ ∂(volume.restrict s), ∀ t ∈ Ioo (-δ') δ', ‖Φ' t θ‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ t ht
    exact hC (t, θ) ⟨Ioo_subset_Icc_self ht, hθ⟩
  have h_diff : ∀ᵐ θ ∂(volume.restrict s), ∀ t ∈ Ioo (-δ') δ', HasDerivAt (fun r => Φ r θ) (Φ' t θ) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ t ht
    exact hΦ_deriv θ hθ t (Ioo_subset_Icc_self ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := Φ) (F' := Φ') (bound := fun _ => C)
    (Ioo_mem_nhds (by linarith) hδ') hΦ_meas hΦ_int hΦ'_meas h_bound
    (integrable_const C) h_diff).2.differentiableAt

end

end OMA.P_mo_375198_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1.H4 := by
  intro S _ _ _ _ _ _ g γ hγSm hq hγMin
  let spd : ℝ → ℝ := fun θ =>
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1
    g.inner (γ (Circle.exp θ)) v v
  let Lγ : ℝ := ∫ θ in Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (spd θ)
  let Eγ : ℝ := ∫ θ in Icc (0 : ℝ) (2 * Real.pi), spd θ
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨hspd_sm, hspd_nonneg, hspd_per⟩ := OMA.P_mo_375198_R1_H3_R1_H4.speedSq_props g hγSm
  -- Step 1: For every smooth variation Γ of γ, Eγ ≤ L(Γ_t)^2 / (2π) and hence Lγ ≤ L(Γ_t)
  have hvar_min : ∀ (Γ : ℝ × Circle → S),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ Γ → (∀ u, Γ (0, u) = γ u) →
      ∀ t : ℝ,
        Eγ ≤ (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
          let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
          Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)) ^ 2 / (2 * Real.pi) := by
    intro Γ hΓ hΓ0 t
    let Lt : ℝ := ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
      Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)
    have hLt_nonneg : 0 ≤ Lt :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.sqrt_nonneg _)
    have hε_all : ∀ ε : ℝ, 0 < ε → Eγ ≤ (Lt + 2 * Real.pi * ε) ^ 2 / (2 * Real.pi) :=
      fun ε hε => OMA.P_mo_375198_R1_H3_R1_H4.energy_le_length_add_eps_sq_div_two_pi
        g γ hγMin Γ hΓ hΓ0 t ε hε
    by_contra hlt
    push Not at hlt
    let δ : ℝ := Eγ - Lt ^ 2 / (2 * Real.pi)
    have hδ_pos : 0 < δ := by linarith
    let ε : ℝ := min 1 (δ / (2 * Lt + 2 * Real.pi + 1))
    have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ_pos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ δ / (2 * Lt + 2 * Real.pi + 1) := min_le_right _ _
    have h1 := hε_all ε hε_pos
    have h2 : (Lt + 2 * Real.pi * ε) ^ 2 / (2 * Real.pi) - Lt ^ 2 / (2 * Real.pi) =
        2 * Lt * ε + 2 * Real.pi * ε ^ 2 := by
      field_simp [h2pi_pos.ne']
      ring
    have hεsq : ε ^ 2 ≤ ε := by nlinarith [hε_pos, hε_le1]
    have h3 : 2 * Lt * ε + 2 * Real.pi * ε ^ 2 ≤ (2 * Lt + 2 * Real.pi) * ε := by
      have hmul : 2 * Real.pi * ε ^ 2 ≤ 2 * Real.pi * ε :=
        mul_le_mul_of_nonneg_left hεsq h2pi_pos.le
      linarith
    have h4 : (2 * Lt + 2 * Real.pi) * ε < δ := by
      have hden : (0 : ℝ) < 2 * Lt + 2 * Real.pi + 1 := by positivity
      have hmul : (2 * Lt + 2 * Real.pi + 1) * ε ≤ δ := by
        have := (le_div_iff₀ hden).mp hε_le2
        linarith
      nlinarith [hε_pos]
    linarith
  -- Step 2: Apply Step 1 to the constant variation Γ(t, u) = γ u to get constant speed
  have hE_le_Lsq : Eγ ≤ Lγ ^ 2 / (2 * Real.pi) :=
    hvar_min (fun p => γ p.2) (hγSm.comp contMDiff_snd) (fun _ => rfl) 0
  have hvar_eq := OMA.P_mo_375198_R1_H3_R1_H4.energy_sub_length_sq_eq_variance g hγSm
  have hvar_nonneg : 0 ≤ ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      (Real.sqrt (spd θ) - Lγ / (2 * Real.pi)) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
  have hvar_zero : ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      (Real.sqrt (spd θ) - Lγ / (2 * Real.pi)) ^ 2 = 0 := by
    have hle : ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        (Real.sqrt (spd θ) - Lγ / (2 * Real.pi)) ^ 2 ≤ 0 := by
      dsimp only [Eγ, Lγ] at hE_le_Lsq ⊢
      linarith [hvar_eq]
    exact le_antisymm hle hvar_nonneg
  have hconst_spd : ∀ θ : ℝ, Real.sqrt (spd θ) = Lγ / (2 * Real.pi) := by
    have hcont : Continuous (fun θ : ℝ => (Real.sqrt (spd θ) - Lγ / (2 * Real.pi)) ^ 2) :=
      ((Real.continuous_sqrt.comp hspd_sm.continuous).sub continuous_const).pow 2
    have hIcc : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Real.sqrt (spd θ) = Lγ / (2 * Real.pi) := by
      intro θ hθ
      by_contra hne
      have hpos : 0 < (Real.sqrt (spd θ) - Lγ / (2 * Real.pi)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hae : (fun x : ℝ => (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) (2 * Real.pi))] 0 :=
        (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
          (hcont.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)).mp hvar_zero
      have hopen : IsOpen {x : ℝ | 0 < (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2} :=
        isOpen_lt continuous_const hcont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen θ hpos
      -- Pick a nonempty open subinterval inside (θ - δ, θ + δ) ∩ [0, 2π]
      let a : ℝ := max 0 (θ - δ / 2)
      let b : ℝ := min (2 * Real.pi) (θ + δ / 2)
      have hab : a < b := by
        simp only [a, b, max_lt_iff, lt_min_iff]
        exact ⟨⟨h2pi_pos, by linarith [hθ.2, hδ]⟩, ⟨by linarith [hθ.1, hδ], by linarith [hδ]⟩⟩
      have hsub : Ioo a b ⊆ {x : ℝ | 0 < (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2} ∩
          Icc (0 : ℝ) (2 * Real.pi) := by
        intro x hx
        have hx1 : 0 ≤ x := le_trans (le_max_left _ _) hx.1.le
        have hx2 : x ≤ 2 * Real.pi := le_trans hx.2.le (min_le_left _ _)
        have hx3 : θ - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
        have hx4 : x < θ + δ / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
        refine ⟨hball ?_, hx1, hx2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hmeas_pos : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      have hmeas_zero : volume ({x : ℝ | 0 < (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2} ∩
          Icc (0 : ℝ) (2 * Real.pi)) = 0 := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hae
        have hsub0 : {x : ℝ | 0 < (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2} ∩
            Icc (0 : ℝ) (2 * Real.pi) ⊆
            {x : ℝ | ¬ (x ∈ Icc (0 : ℝ) (2 * Real.pi) →
              (Real.sqrt (spd x) - Lγ / (2 * Real.pi)) ^ 2 = 0)} := by
          intro x ⟨hxpos, hxIcc⟩ hx0
          exact hxpos.ne' (hx0 hxIcc)
        exact MeasureTheory.measure_mono_null hsub0 hae
      have hle0 : volume (Ioo a b) ≤ 0 := (MeasureTheory.measure_mono hsub).trans (le_of_eq hmeas_zero)
      exact not_le_of_gt hmeas_pos hle0
    intro θ
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp h1
      have h2' : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp h2
      exact ⟨by linarith, by linarith⟩
    have hper_z : spd θ = spd θ' := by
      have h1 : θ = θ' + k • (2 * Real.pi) := by
        dsimp only [θ']
        rw [zsmul_eq_mul]
        ring
      rw [h1]
      exact hspd_per.zsmul k θ'
    rw [hper_z]
    exact hIcc θ' hθ'_mem
  -- Step 3: Show Lγ > 0 from the q-winding integral = 2π
  have hLγ_nonneg : 0 ≤ Lγ := setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.sqrt_nonneg _)
  have hLγ_pos : 0 < Lγ := by
    rcases lt_or_eq_of_le hLγ_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      rcases hq with ⟨q, hqSm, hqWind⟩
      have hvel0 : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1 = 0 := by
        intro θ
        by_contra hne
        have hpos := g.pos (γ (Circle.exp θ)) _ hne
        have hsq0 : Real.sqrt (spd θ) = 0 := by rw [hconst_spd θ, ← hzero, zero_div]
        have hspd0 : spd θ = 0 := by
          have := congrArg (fun r => r ^ 2) hsq0
          rwa [Real.sq_sqrt (hspd_nonneg θ), zero_pow (by norm_num)] at this
        exact hpos.ne' hspd0
      let z : ℝ → ℂ := fun t => (q (γ (Circle.exp t)) : ℂ)
      have hz_sm : ContDiff ℝ ∞ z := by
        rw [← contMDiff_iff_contDiff]
        exact (OMA.P_mo_375198_R1_H3_R1_H4.contMDiff_coe_circle.comp hqSm).comp
          (hγSm.comp contMDiff_circleExp)
      have hdz0 : ∀ θ : ℝ, deriv z θ = 0 := by
        intro θ
        have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) (γ (Circle.exp θ)) :=
          (OMA.P_mo_375198_R1_H3_R1_H4.contMDiff_coe_circle.comp hqSm).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ :=
          (hγSm.comp contMDiff_circleExp).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp θ h1 h2
        have hev := DFunLike.congr_fun hcomp.symm 1
        change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) (γ (Circle.exp θ))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1) =
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) z θ 1 at hev
        have hfd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) z θ 1 = deriv z θ := by
          rw [mfderiv_eq_fderiv]
          exact ((hz_sm.differentiable (by simp) θ).hasFDerivAt).hasDerivAt.deriv.symm
        rw [hvel0 θ, map_zero] at hev
        exact hfd.symm.trans hev.symm
      have hint0 : (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 0 := by
        simp [hdz0]
      change (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
        @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi at hqWind
      linarith
  have hspd_pos : ∀ θ : ℝ, 0 < spd θ := by
    intro θ
    have h1 : 0 < Real.sqrt (spd θ) := by rw [hconst_spd θ]; positivity
    have h2 : spd θ = Real.sqrt (spd θ) ^ 2 := (Real.sq_sqrt (hspd_nonneg θ)).symm
    rw [h2]
    exact sq_pos_of_pos h1
  have hvel_ne : ∀ θ : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ Circle.exp) θ 1 ≠ 0 := by
    intro θ h0
    have hpos := hspd_pos θ
    have hzero : spd θ = 0 := by
      dsimp only [spd]
      rw [h0]
      have h1 : g.inner (γ (Circle.exp θ)) 0 = 0 := map_zero _
      rw [h1]; rfl
    linarith
  -- Step 4: Conclude IsImmersion and vanishing first variation of length
  refine ⟨OMA.P_mo_375198_R1_H3_R1_H4.isImmersion_of_nonzero_velocity hγSm hvel_ne, ?_⟩
  intro Γ hΓ hΓ0
  let Lfun : ℝ → ℝ := fun t => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (t, u)) ∘ Circle.exp) θ 1
    Real.sqrt (g.inner (Γ (t, Circle.exp θ)) v v)
  have hE_eq_Lsq : Eγ = Lγ ^ 2 / (2 * Real.pi) := by
    dsimp only [Eγ, Lγ] at hvar_eq ⊢
    linarith [hvar_eq, hvar_zero]
  have hmin : IsLocalMin Lfun 0 := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    have h1 : Lγ ^ 2 / (2 * Real.pi) ≤ Lfun t ^ 2 / (2 * Real.pi) := by
      rw [← hE_eq_Lsq]
      exact hvar_min Γ hΓ hΓ0 t
    have h2 : Lγ ^ 2 ≤ Lfun t ^ 2 := by
      have := (div_le_div_iff_of_pos_right h2pi_pos).mp h1
      exact this
    have hLt_nonneg : 0 ≤ Lfun t :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => Real.sqrt_nonneg _)
    have hL0 : Lfun 0 = Lγ := by
      dsimp only [Lfun, Lγ, spd]
      have heq : (fun u => Γ (0, u)) = γ := funext hΓ0
      have hfn : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates, g.inner y₁ u u = g.inner y₂ u u := by
        intro y₁ y₂ hy u; subst hy; rfl
      congr 1
      ext θ
      congr 1
      have h1 := hfn (Γ (0, Circle.exp θ)) (γ (Circle.exp θ)) (hΓ0 (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (0, u)) ∘ Circle.exp) θ 1)
      rw [h1, heq]
    rw [hL0]
    nlinarith
  let H : ℝ × ℝ → ℝ := fun p =>
    let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (p.1, u)) ∘ Circle.exp) p.2 1
    g.inner (Γ (p.1, Circle.exp p.2)) v v
  have hH_sm : ContDiff ℝ ∞ H := OMA.P_mo_375198_R1_H3_R1_H4.contDiff_variation_speedSq g Γ hΓ
  have hH_pos : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < H (0, θ) := by
    intro θ _
    have heq : (fun u => Γ (0, u)) = γ := funext hΓ0
    have hfn : ∀ (y₁ y₂ : S), y₁ = y₂ → ∀ u : Coordinates, g.inner y₁ u u = g.inner y₂ u u := by
      intro y₁ y₂ hy u; subst hy; rfl
    have hval : H (0, θ) = spd θ := by
      dsimp only [H, spd]
      have h1 := hfn (Γ (0, Circle.exp θ)) (γ (Circle.exp θ)) (hΓ0 (Circle.exp θ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ((fun u => Γ (0, u)) ∘ Circle.exp) θ 1)
      rw [h1, heq]
    rw [hval]
    exact hspd_pos θ
  have hdiff : DifferentiableAt ℝ Lfun 0 :=
    OMA.P_mo_375198_R1_H3_R1_H4.differentiableAt_setIntegral_sqrt_of_smooth_pos hH_sm hH_pos
  have hd0 : deriv Lfun 0 = 0 := hmin.deriv_eq_zero
  have hd : HasDerivAt Lfun (deriv Lfun 0) 0 := hdiff.hasDerivAt
  rwa [hd0] at hd
