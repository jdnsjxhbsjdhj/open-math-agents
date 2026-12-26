import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_283568 InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Topology

/-- The solid extension of a spherical eigenfunction is harmonic off the origin. -/
def H1 : Prop :=
  ∀ (l : ℕ) (u : S2 → ℝ),
    (∃ P : MvPolynomial (Fin 3) ℝ, u = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) →
    (∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x) →
    HarmonicOnNhd (fun y : E3 => ‖y‖^l * radialExtend u y) ({0}ᶜ : Set E3)

/-- Interior derivative estimates for harmonic functions in three dimensions. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : E3 → ℝ),
    HarmonicOnNhd f (closedBall 0 1) →
    ∀ k : ℕ, k ≤ 2 →
      ‖iteratedFDeriv ℝ k f 0‖ ≤ A * Real.sqrt ((∫ y in ball (0 : E3) 1, (f y)^2))

/-- The ball energy is bounded by the energy in a thin shell about the sphere. -/
def H3 : Prop :=
  ∀ (l : ℕ) (u : S2 → ℝ), Continuous u → ∀ x : S2,
    (∫ y in ball (x : E3) ((2 * ((l : ℝ) + 1))⁻¹), (‖y‖^l * radialExtend u y)^2) ≤ 8 * (2 * ((l : ℝ) + 1))⁻¹ * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))

section Helpers

private lemma punctured_open : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton

private lemma sphere_norm (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma sphere_ne_zero (x : S2) : (x : E3) ≠ 0 := by
  intro h
  simpa [h] using sphere_norm x

private lemma normalize_norm {y : E3} (hy : y ≠ 0) : ‖(fun y : E3 => ‖y‖⁻¹ • y) y‖ = 1 := by
  change ‖‖y‖⁻¹ • y‖ = 1
  rw [norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

private lemma normalize_sphere (x : S2) : ‖(x : E3)‖⁻¹ • (x : E3) = (x : E3) := by
  simp [sphere_norm x]

private lemma normalize_smooth : ContDiffOn ℝ 2 (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) := by
  have hn : ContDiffOn ℝ 2 (fun y : E3 => ‖y‖) ({0}ᶜ : Set E3) := by
    intro y hy
    exact (contDiffAt_norm ℝ (show y ≠ 0 from hy)).contDiffWithinAt
  exact (hn.inv fun y hy => norm_ne_zero_iff.mpr (show y ≠ 0 from hy)).smul
    contDiff_id.contDiffOn

private lemma solid_normalize (l : ℕ) (u : S2 → ℝ) {y : E3} (hy : y ≠ 0) :
    (fun y : E3 => ‖y‖^l * radialExtend u y) ((fun y : E3 => ‖y‖⁻¹ • y) y) = radialExtend u y := by
  have hn : ‖(fun y : E3 => ‖y‖⁻¹ • y) y‖ = 1 := normalize_norm hy
  have hne : (fun y : E3 => ‖y‖⁻¹ • y) y ≠ 0 := by
    intro h
    simpa [h] using hn
  simp only [hn, one_pow, one_mul, radialExtend, dif_neg hne, dif_neg hy,
    inv_one, one_smul]

private lemma normalize_bound :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x : S2, ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ D^k := by
  have bounded (k : ℕ) (hk : k ≤ 2) :
      ∃ b : ℝ, ∀ x : S2, ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ b := by
    have hs : sphere (0 : E3) 1 ⊆ ({0}ᶜ : Set E3) := fun y hy => sphere_ne_zero ⟨y, hy⟩
    have hc := (normalize_smooth.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hk) punctured_open.uniqueDiffOn).norm.mono hs
    obtain ⟨b, hb⟩ := bddAbove_def.mp ((isCompact_sphere (0 : E3) 1).bddAbove_image hc)
    exact ⟨b, fun x => hb _ (mem_image_of_mem _ x.property)⟩
  obtain ⟨b₁, hb₁⟩ := bounded 1 (by decide)
  obtain ⟨b₂, hb₂⟩ := bounded 2 (by decide)
  let D := max 1 (max b₁ b₂)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, hD, fun x k h₁ h₂ => ?_⟩
  interval_cases k
  · simpa only [pow_one] using (hb₁ x).trans ((le_max_left b₁ b₂).trans (le_max_right 1 _))
  · exact (hb₂ x).trans (((le_max_right b₁ b₂).trans (le_max_right 1 _)).trans (by nlinarith))

private lemma normalize_jet_bound {f : E3 → ℝ} (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set E3))
    {D : ℝ} (hD : 1 ≤ D)
    (hN : ∀ x : S2, ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
      ‖iteratedFDerivWithin ℝ k (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) x‖ ≤ D^k)
    (l : ℕ) (u : S2 → ℝ) (he : f = (fun y : E3 => ‖y‖^l * radialExtend u y))
    (x : S2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k f x‖ ≤ C) :
    ∀ k : ℕ, k ≤ 2 → ‖iteratedFDeriv ℝ k (radialExtend u) x‖ ≤ 2 * D^2 * C := by
  intro k hk
  have hx : (x : E3) ∈ ({0}ᶜ : Set E3) := sphere_ne_zero x
  have hEq : f ∘ (fun y : E3 => ‖y‖⁻¹ • y) =ᶠ[𝓝 (x : E3)] radialExtend u :=
    Filter.eventually_of_mem (punctured_open.mem_nhds hx) fun y hy => by rw [he]; exact solid_normalize l u hy
  have hBd := norm_iteratedFDerivWithin_comp_le hf normalize_smooth
    (by exact_mod_cast hk) punctured_open.uniqueDiffOn punctured_open.uniqueDiffOn
    (show MapsTo (fun y : E3 => ‖y‖⁻¹ • y) ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) from fun y hy => by
      intro hzero
      have hn := normalize_norm hy
      rw [show (fun y : E3 => ‖y‖⁻¹ • y) y = 0 from hzero, norm_zero] at hn
      norm_num at hn) hx
    (C := C) (D := D) (fun i hi => by
      rw [normalize_sphere, iteratedFDerivWithin_of_isOpen _ punctured_open hx]
      exact h i (hi.trans hk))
    (fun i hi hik => hN x i hi (hik.trans hk))
  rw [iteratedFDerivWithin_of_isOpen _ punctured_open hx,
    (hEq.iteratedFDeriv ℝ k).eq_of_nhds] at hBd
  refine hBd.trans ?_
  interval_cases k <;> norm_num [Nat.factorial] <;> nlinarith [
    mul_nonneg (sub_nonneg.mpr hD) hC,
    mul_nonneg (sq_nonneg (D - 1)) hC]

private lemma energy_nonneg (u : S2 → ℝ) : 0 ≤ (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere)) :=
  integral_nonneg fun _ => sq_nonneg _

lemma affine_deriv {r : ℝ} (hr : 0 < r) (x y : E3) (f : E3 → ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => f (x + r • z)) y =
      r^k • iteratedFDeriv ℝ k f (x + r • y) := by
  let a : ℝˣ := Units.mk0 r hr.ne'
  let e : E3 ≃L[ℝ] E3 := a • ContinuousLinearEquiv.refl ℝ E3
  have he (z : E3) : e z = r • z := rfl
  let g : E3 → ℝ := fun z => f (x + z)
  have h := e.iteratedFDerivWithin_comp_right (s := univ) g uniqueDiffOn_univ (x := y) (mem_univ _) k
  simp only [preimage_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ k (g ∘ e) y = _
  rw [h]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, he, smul_apply]
  calc
    _ = (∏ _i : Fin k, r) • iteratedFDeriv ℝ k g (r • y) v :=
      (iteratedFDeriv ℝ k g (r • y)).map_smul_univ (fun _ => r) v
    _ = _ := by simp [g, iteratedFDeriv_comp_add_left']

lemma harmonic_affine {r : ℝ} (hr : 0 < r) {x y : E3} {f : E3 → ℝ}
    (hf : HarmonicAt f (x + r • y)) : HarmonicAt (fun z => f (x + r • z)) y := by
  have hc : Continuous (fun z : E3 => x + r • z) := by fun_prop
  refine ⟨hf.1.comp y (by fun_prop), ?_⟩
  filter_upwards [hc.continuousAt.eventually hf.2] with z hz
  change _ = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  rw [affine_deriv hr, show (∑ i : Fin 3, (r^2 • iteratedFDeriv ℝ 2 f (x + r • z))
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]) =
      r^2 * Laplacian.laplacian f (x + r • z) by
        rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
        simp [smul_eq_mul, Finset.mul_sum]]
  change Laplacian.laplacian f (x + r • z) = 0 at hz
  rw [hz, mul_zero]

private lemma ballEnergy_affine {r : ℝ} (hr : 0 < r) (x : E3) (f : E3 → ℝ) :
    (∫ y in ball (0 : E3) 1, (f (x + r • y))^2) = (∫ y in ball x r, (f y)^2) / r^3 := by
  let F := (ball x r).indicator fun y => (f y)^2
  have h (y : E3) : x + r • y ∈ ball x r ↔ y ∈ ball 0 1 := by
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, sub_zero]
    constructor <;> intro hy <;> nlinarith
  have hF : (ball (0 : E3) 1).indicator (fun y => (f (x + r • y))^2) =
      fun y => F (x + r • y) := by
    funext y
    by_cases hy : y ∈ ball (0 : E3) 1
    · simp [F, indicator_of_mem hy, indicator_of_mem ((h y).mpr hy)]
    · simp [F, indicator_of_notMem hy, indicator_of_notMem (hy ∘ (h y).mp)]
  rw [← integral_indicator measurableSet_ball, hF]
  change (∫ y, (fun z => F (x+z)) (r • y)) = _
  calc
    _ = (r ^ Module.finrank ℝ E3)⁻¹ • ∫ z, F (x+z) :=
      Measure.integral_comp_smul_of_nonneg volume (fun z => F (x+z)) r (hR := hr.le)
    _ = _ := by
      rw [integral_add_left_eq_self, show Module.finrank ℝ E3 = 3 by simp [E3]]
      change (r^3)⁻¹ • (∫ y, (ball x r).indicator (fun z => (f z)^2) y) = _
      rw [integral_indicator measurableSet_ball, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma scale_estimate (h₂ : H2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : E3 → ℝ) (x : E3) (r : ℝ), 0 < r →
      HarmonicOnNhd f (closedBall x r) →
      ∀ k : ℕ, k ≤ 2 →
        r^k * ‖iteratedFDeriv ℝ k f x‖ ≤ A * Real.sqrt ((∫ y in ball x r, (f y)^2) / r^3) := by
  obtain ⟨A, hA, h₂⟩ := h₂
  refine ⟨A, hA, fun f x r hr hf k hk => ?_⟩
  have hh : HarmonicOnNhd (fun y => f (x+r • y)) (closedBall 0 1) := by
    intro y hy
    apply harmonic_affine hr (hf _ ?_)
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_closedBall, dist_zero_right] at hy
    nlinarith
  have hb := h₂ _ hh k hk
  rw [ballEnergy_affine hr, affine_deriv hr, smul_zero, add_zero, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hb
  exact hb

private lemma solid_jet_bound (h₂ : H2) (h₃ : H3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (u : S2 → ℝ), Continuous u →
      HarmonicOnNhd (fun y : E3 => ‖y‖^l * radialExtend u y) ({0}ᶜ : Set E3) →
      ∀ x : S2, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖ ≤ K * ((l : ℝ) + 1)^3 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) := by
  obtain ⟨A, hA, h₂⟩ := scale_estimate h₂
  refine ⟨8 * A * Real.sqrt 8, by positivity, ?_⟩
  intro l u hu hh x k hk
  let r := (2 * ((l : ℝ) + 1))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hL : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have hr₁ : r < 1 := by
    unfold r
    apply (inv_lt_one₀ (by positivity)).mpr
    linarith
  have hb : closedBall (x : E3) r ⊆ ({0}ᶜ : Set E3) := by
    intro y hy he
    have hd : dist y (x : E3) ≤ r := mem_closedBall.mp hy
    rw [show y = 0 from he, dist_zero_left, sphere_norm x] at hd
    exact hr₁.not_ge hd
  have h := h₂ (fun y : E3 => ‖y‖^l * radialExtend u y) x r hr (hh.mono hb) k hk
  have hI : (∫ y in ball (x : E3) r, (‖y‖^l * radialExtend u y)^2) / r^3 ≤ (8 * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * (r⁻¹)^2 := by
    calc
      _ ≤ (8 * r * (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) / r^3 :=
        div_le_div_of_nonneg_right (h₃ l u hu x) (by positivity)
      _ = _ := by field_simp [hr.ne']
  have hs : Real.sqrt ((∫ y in ball (x : E3) r, (‖y‖^l * radialExtend u y)^2) / r^3) ≤
      Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹ := by
    apply (Real.sqrt_le_sqrt hI).trans
    rw [Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (energy_nonneg u)),
      Real.sqrt_sq (inv_nonneg.mpr hr.le), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
  have hi : r⁻¹ = 2 * ((l : ℝ) + 1) := inv_inv _
  have hpow : 1 ≤ r⁻¹ := by rw [hi]; linarith
  have hdiv : ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖ ≤
      A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^k := by
    have hh' := h.trans (mul_le_mul_of_nonneg_left hs hA)
    have hh'' := mul_le_mul_of_nonneg_right hh' (pow_nonneg (inv_nonneg.mpr hr.le) k)
    calc
      _ = (r^k * ‖iteratedFDeriv ℝ k (fun y : E3 => ‖y‖^l * radialExtend u y) x‖) * (r⁻¹)^k := by
        rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      _ ≤ _ := hh''
  calc
    _ ≤ A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^k := hdiv
    _ ≤ A * (Real.sqrt 8 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) * r⁻¹) * (r⁻¹)^2 := by
      gcongr
    _ = _ := by rw [hi]; ring

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃
  obtain ⟨K, hK, hK'⟩ := solid_jet_bound h₂ h₃
  obtain ⟨D, hD, hD'⟩ := normalize_bound
  refine ⟨2 * D^2 * K, by positivity, ?_⟩
  intro l u hu x
  have hs := h₁ l u hu.1 hu.2
  have hc : Continuous u := by
    have hval : (fun x : S2 => ‖(x : E3)‖^l * radialExtend u x) = u := by
      funext y
      have hy := solid_normalize l u (sphere_ne_zero y)
      dsimp only at hy
      rw [normalize_sphere] at hy
      rw [hy]
      unfold radialExtend
      rw [dif_neg (sphere_ne_zero y)]
      congr 1
      apply Subtype.ext
      exact normalize_sphere y
    rw [← hval]
    exact hs.continuousOn.comp_continuous continuous_subtype_val (fun y => sphere_ne_zero y)
  have hC : 0 ≤ K * ((l : ℝ) + 1)^3 * Real.sqrt ((∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))) := by positivity
  have hj := normalize_jet_bound hs.contDiffOn hD hD' l u rfl x hC (hK' l u hc hs x)
  have h0 := hj 0 (by decide)
  have h1 := hj 1 (by decide)
  have h2 := hj 2 (by decide)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  simp only [mul_assoc] at h0 h1 h2 ⊢
  exact ⟨h0, h1, h2⟩

end Helpers

end OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1_H2_R1
