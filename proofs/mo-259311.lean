import OMAStatements.S_mo_259311
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Hilbert Modular Surface: Eigenfunctions of The Laplacian

We prove unconditionally that for every real quadratic field `K` with distinct real embeddings
`σ₁, σ₂ : K →+* ℝ`, every finite-index subgroup `Γ ≤ SL₂(𝓞 K)`, and every measurable fundamental
domain `D ⊆ ℍ × ℍ`, every smooth `Γ`-automorphic `L²` eigenfunction `f` of the product hyperbolic
Laplace-Beltrami operator with eigenvalue `λ ≥ 1/4` belongs to `Lᵖ(D, hypMeasureH2)` for some
`p > 2`.

The proof combines `SL₂(ℝ)` invariance and fundamental domain comparison (`Mo259311`), one-variable
`L²` ODE decay and a two-dimensional polar subsolution estimate for `Δ w = V w` (`Mo259311PDE`),
Pell units, Minkowski reduction, and finite-cusp Siegel reduction over `ClassGroup (𝓞 K)` and
`SL₂(𝓞 K) ⧸ Γ` (`Mo259311Red`), and cusp Fourier-Whittaker analysis splitting the constant term
into Hecke-character modes (growing at most as `(y₁ y₂)^{β/2}` with `β < 1`, and vanishing for all
embedded eigenvalues `λ ≥ 1/2`) and uniformly bounded oscillatory modes (`Mo259311Asm`).
-/

open scoped ContDiff NumberField

namespace Mo259311

open scoped ContDiff NumberField ENNReal Topology
open MeasureTheory OMA.S_mo_259311

private def UH : Set ℂ := {z | 0 < z.im}

private lemma isOpen_UH : IsOpen UH :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isOpen_H2 : IsOpen H2 :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))

private lemma det2_eq (g : Matrix (Fin 2) (Fin 2) ℝ) :
    g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
  Matrix.det_fin_two g

private lemma sl2_denom_ne_zero {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1)
    {z : ℂ} (hz : 0 < z.im) (h0 : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) = 0) : False := by
  have him : g 1 0 * z.im = 0 := by
    have := congrArg Complex.im h0; simpa using this
  have hc0 : g 1 0 = 0 := (mul_eq_zero.mp him).resolve_right hz.ne'
  have hd0 : g 1 1 = 0 := by
    have := congrArg Complex.re h0; simpa [hc0] using this
  have hdet := det2_eq g
  rw [hg, hc0, hd0] at hdet; norm_num at hdet

private lemma mobius_im {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1)
    {z : ℂ} (hz : 0 < z.im) :
    (mobius g z).im = z.im / Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
  have hd : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := fun h => sl2_denom_ne_zero hg hz h
  have hdet := det2_eq g; rw [hg] at hdet
  dsimp only [mobius]
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith

private lemma mobius_mem_UH {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1)
    {z : ℂ} (hz : 0 < z.im) : 0 < (mobius g z).im := by
  rw [mobius_im hg hz]
  exact div_pos hz (Complex.normSq_pos.mpr fun h => sl2_denom_ne_zero hg hz h)

private lemma mobius_one (z : ℂ) : mobius 1 z = z := by
  simp [mobius]

private lemma mobius_neg (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : mobius (-g) z = mobius g z := by
  dsimp only [mobius]
  simp only [Matrix.neg_apply, Complex.ofReal_neg]
  rw [show (-(g 0 0 : ℂ) * z + -(g 0 1 : ℂ)) = -((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) by ring,
      show (-(g 1 0 : ℂ) * z + -(g 1 1 : ℂ)) = -((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) by ring,
      neg_div_neg_eq]

private lemma mobius_mul {g h : Matrix (Fin 2) (Fin 2) ℝ} (hh : h.det = 1)
    {z : ℂ} (hz : 0 < z.im) :
    mobius (g * h) z = mobius g (mobius h z) := by
  have hdh : (h 1 0 : ℂ) * z + (h 1 1 : ℂ) ≠ 0 := fun e => sl2_denom_ne_zero hh hz e
  dsimp only [mobius]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Complex.ofReal_add, Complex.ofReal_mul]
  rw [show (g 0 0 : ℂ) * (((h 0 0 : ℂ) * z + (h 0 1 : ℂ)) / ((h 1 0 : ℂ) * z + (h 1 1 : ℂ))) +
        (g 0 1 : ℂ) =
        (((g 0 0 : ℂ) * (h 0 0 : ℂ) + (g 0 1 : ℂ) * (h 1 0 : ℂ)) * z +
         ((g 0 0 : ℂ) * (h 0 1 : ℂ) + (g 0 1 : ℂ) * (h 1 1 : ℂ))) /
        ((h 1 0 : ℂ) * z + (h 1 1 : ℂ)) by rw [mul_div_assoc', div_add' _ _ _ hdh]; congr 1; ring,
      show (g 1 0 : ℂ) * (((h 0 0 : ℂ) * z + (h 0 1 : ℂ)) / ((h 1 0 : ℂ) * z + (h 1 1 : ℂ))) +
        (g 1 1 : ℂ) =
        (((g 1 0 : ℂ) * (h 0 0 : ℂ) + (g 1 1 : ℂ) * (h 1 0 : ℂ)) * z +
         ((g 1 0 : ℂ) * (h 0 1 : ℂ) + (g 1 1 : ℂ) * (h 1 1 : ℂ))) /
        ((h 1 0 : ℂ) * z + (h 1 1 : ℂ)) by rw [mul_div_assoc', div_add' _ _ _ hdh]; congr 1; ring,
      div_div_div_cancel_right₀ hdh]

private def sl2Inv (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g 1 1, -g 0 1; -g 1 0, g 0 0]

private lemma sl2Inv_det {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    (sl2Inv g).det = 1 := by
  rw [det2_eq] at hg ⊢; simp only [sl2Inv, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

private lemma sl2Inv_mul {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    sl2Inv g * g = 1 := by
  have hd := det2_eq g; rw [hg] at hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma mul_sl2Inv {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    g * sl2Inv g = 1 := by
  have hd := det2_eq g; rw [hg] at hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma mobius_hasDerivAt {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1)
    {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (mobius g) ((((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹) z := by
  have hd : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := fun e => sl2_denom_ne_zero hg hz e
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
    exact_mod_cast (det2_eq g).symm.trans hg
  have hnum : HasDerivAt (fun w : ℂ => (g 0 0 : ℂ) * w + (g 0 1 : ℂ)) (g 0 0 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (g 1 0 : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
  refine (hnum.div hden hd).congr_deriv ?_
  rw [inv_eq_one_div]; congr 1
  linear_combination hdet

private lemma mobius_contDiffOn {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    ContDiffOn ℝ ∞ (mobius g) UH := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => (g 0 0 : ℂ) * z + (g 0 1 : ℂ)) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => (g 1 0 : ℂ) * z + (g 1 1 : ℂ)) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  intro z hz
  have hm : mobius g = fun w => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) *
      ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [hm]
  exact (h1.contDiffAt.mul (h2.contDiffAt.inv (sl2_denom_ne_zero hg hz))).contDiffWithinAt

private lemma mobius_measurable (g : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (mobius g) :=
  ((measurable_const.mul measurable_id).add measurable_const).div
    ((measurable_const.mul measurable_id).add measurable_const)

private lemma real_det_mulLeft (w : ℂ) :
    LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ w).toLinearMap) = Complex.normSq w := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (ContinuousLinearMap.mul ℝ ℂ w).toLinearMap 0 0 = w.re := by
    simp [b, LinearMap.toMatrix_apply]
  have h10 : LinearMap.toMatrix b b (ContinuousLinearMap.mul ℝ ℂ w).toLinearMap 1 0 = w.im := by
    simp [b, LinearMap.toMatrix_apply]
  have h01 : LinearMap.toMatrix b b (ContinuousLinearMap.mul ℝ ℂ w).toLinearMap 0 1 = -w.im := by
    simp [b, LinearMap.toMatrix_apply]
  have h11 : LinearMap.toMatrix b b (ContinuousLinearMap.mul ℝ ℂ w).toLinearMap 1 1 = w.re := by
    simp [b, LinearMap.toMatrix_apply]
  rw [h00, h10, h01, h11, Complex.normSq_apply]; ring

private lemma measurePreserving_mobius {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    MeasurePreserving (mobius g) hypMeasure hypMeasure := by
  refine ⟨mobius_measurable g, Measure.ext fun s hs => ?_⟩
  have hdens_meas : Measurable (fun z : ℂ =>
      if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
      (ENNReal.measurable_ofReal.comp ((Complex.measurable_im.pow_const 2).inv)) measurable_const
  rw [Measure.map_apply (mobius_measurable g) hs]
  dsimp only [hypMeasure]
  rw [withDensity_apply _ hs, withDensity_apply _ (hs.preimage (mobius_measurable g))]
  let s₁ : Set ℂ := UH ∩ mobius g ⁻¹' s
  have hs₁_meas : MeasurableSet s₁ := isOpen_UH.measurableSet.inter (hs.preimage (mobius_measurable g))
  have hs₂_eq : mobius g '' s₁ = UH ∩ s := by
    ext w; constructor
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩; exact ⟨mobius_mem_UH hg hz, hzs⟩
    · rintro ⟨hw, hws⟩
      refine ⟨mobius (sl2Inv g) w, ⟨mobius_mem_UH (sl2Inv_det hg) hw, ?_⟩, ?_⟩
      · change mobius g (mobius (sl2Inv g) w) ∈ s
        rwa [← mobius_mul (sl2Inv_det hg) hw, mul_sl2Inv hg, mobius_one]
      · rw [← mobius_mul (sl2Inv_det hg) hw, mul_sl2Inv hg, mobius_one]
  have htrim : ∀ t : Set ℂ, MeasurableSet t →
      ∫⁻ z in t, (if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) =
      ∫⁻ z in UH ∩ t, ENNReal.ofReal ((z.im ^ 2)⁻¹) := fun t ht => by
    rw [← lintegral_indicator ht, ← lintegral_indicator (isOpen_UH.measurableSet.inter ht)]
    congr 1; ext z
    by_cases hz : 0 < z.im <;> by_cases hzt : z ∈ t <;> simp [UH, hz, hzt]
  rw [htrim _ (hs.preimage (mobius_measurable g)), htrim _ hs]
  change ∫⁻ z in s₁, ENNReal.ofReal ((z.im ^ 2)⁻¹) =
    ∫⁻ w in UH ∩ s, ENNReal.ofReal ((w.im ^ 2)⁻¹)
  rw [← hs₂_eq]
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    ContinuousLinearMap.mul ℝ ℂ ((((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹)
  have hfderiv : ∀ z ∈ s₁, HasFDerivWithinAt (mobius g) (f' z) s₁ z := fun z hz => by
    have h0 := (mobius_hasDerivAt hg hz.1).hasFDerivAt.restrictScalars ℝ
    have heq : (ContinuousLinearMap.toSpanSingleton ℂ
        ((((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹)).restrictScalars ℝ = f' z := by
      ext v; simp [f', mul_comm]
    exact (heq ▸ h0).hasFDerivWithinAt
  have hinj : Set.InjOn (mobius g) s₁ := fun z₁ hz₁ z₂ hz₂ he => by
    have h1 := congrArg (mobius (sl2Inv g)) he
    simpa [← mobius_mul hg hz₁.1, ← mobius_mul hg hz₂.1, sl2Inv_mul hg, mobius_one] using h1
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₁_meas hfderiv hinj]
  refine setLIntegral_congr_fun hs₁_meas fun z hz => ?_
  have hd_pos : 0 < Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) :=
    Complex.normSq_pos.mpr fun e => sl2_denom_ne_zero hg hz.1 e
  have hdet_z : |(f' z).det| = (Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ := by
    change |LinearMap.det (f' z).toLinearMap| = _
    rw [real_det_mulLeft, map_inv₀, map_pow, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hd_pos))]
  have hzim : 0 < z.im := hz.1
  rw [hdet_z, mobius_im hg hzim, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  congr 1
  field_simp [hzim.ne', hd_pos.ne']

private lemma measurePreserving_prod_mobius {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1) :
    MeasurePreserving (fun z : ℂ × ℂ => (mobius g₁ z.1, mobius g₂ z.2))
      hypMeasureH2 hypMeasureH2 :=
  by
  have : SFinite hypMeasure := by
    dsimp only [hypMeasure]; infer_instance
  exact (measurePreserving_mobius hg₁).prod (measurePreserving_mobius hg₂)

private lemma map_sl2_det {K : Type*} [Field K] (σ : K →+* ℝ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (g.1.map σ).det = 1 := by
  have h := RingHom.map_det σ g.1; rw [g.2, map_one] at h; exact h.symm

private lemma map_sl2_int_det {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) :
    (γ.1.map (σ ∘ algebraMap (𝓞 K) K)).det = 1 := by
  have h := RingHom.map_det (σ.comp (algebraMap (𝓞 K) K)) γ.1
  rw [γ.2, map_one] at h; exact h.symm

private lemma measurePreserving_hilbertAct {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) :
    MeasurePreserving (hilbertAct σ₁ σ₂ γ) hypMeasureH2 hypMeasureH2 :=
  measurePreserving_prod_mobius (map_sl2_int_det σ₁ γ) (map_sl2_int_det σ₂ γ)

private lemma hilbertAct_mem_H2 {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))
    {z : ℂ × ℂ} (hz : z ∈ H2) : hilbertAct σ₁ σ₂ γ z ∈ H2 :=
  ⟨mobius_mem_UH (map_sl2_int_det σ₁ γ) hz.1, mobius_mem_UH (map_sl2_int_det σ₂ γ) hz.2⟩

private lemma hilbertAct_one {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (z : ℂ × ℂ) : hilbertAct σ₁ σ₂ 1 z = z := by
  have hmap : ∀ σ : K →+* ℝ, ((1 : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)).1.map
      (σ ∘ algebraMap (𝓞 K) K)) = 1 := fun σ => by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  dsimp only [hilbertAct]; rw [hmap σ₁, hmap σ₂, mobius_one, mobius_one]

private lemma hilbertAct_neg_one {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (z : ℂ × ℂ) : hilbertAct σ₁ σ₂ (-1) z = z := by
  have hmap : ∀ σ : K →+* ℝ, ((-1 : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)).1.map
      (σ ∘ algebraMap (𝓞 K) K)) = -1 := fun σ => by
    ext i j
    have hij : ((-1 : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)).1) i j =
        -((1 : Matrix (Fin 2) (Fin 2) (𝓞 K)) i j) := rfl
    change σ (algebraMap (𝓞 K) K (((-1 : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)).1) i j)) =
      (- (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    rw [hij, map_neg, map_neg]; fin_cases i <;> fin_cases j <;> simp
  dsimp only [hilbertAct]; rw [hmap σ₁, hmap σ₂, mobius_neg, mobius_neg, mobius_one, mobius_one]

private lemma hilbertAct_mul {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (γ₁ γ₂ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))
    {z : ℂ × ℂ} (hz : z ∈ H2) :
    hilbertAct σ₁ σ₂ (γ₁ * γ₂) z = hilbertAct σ₁ σ₂ γ₁ (hilbertAct σ₁ σ₂ γ₂ z) := by
  have hmap : ∀ σ : K →+* ℝ, ((γ₁ * γ₂).1.map (σ ∘ algebraMap (𝓞 K) K)) =
      γ₁.1.map (σ ∘ algebraMap (𝓞 K) K) * γ₂.1.map (σ ∘ algebraMap (𝓞 K) K) := fun σ => by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only [hilbertAct]
  rw [hmap σ₁, hmap σ₂, mobius_mul (map_sl2_int_det σ₁ γ₂) hz.1,
    mobius_mul (map_sl2_int_det σ₂ γ₂) hz.2]

private lemma hypMeasure_compl_UH : hypMeasure UHᶜ = 0 := by
  dsimp only [hypMeasure]
  rw [withDensity_apply _ isOpen_UH.measurableSet.compl]
  exact setLIntegral_eq_zero isOpen_UH.measurableSet.compl fun z hz => if_neg hz

private lemma hypMeasureH2_compl_H2 : hypMeasureH2 H2ᶜ = 0 := by
  have hsub : H2ᶜ ⊆ UHᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ UHᶜ := fun z hz => by
    by_cases h1 : 0 < z.1.im
    · exact Or.inr ⟨trivial, fun h2 => hz ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, trivial⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have : SFinite hypMeasure := by dsimp only [hypMeasure]; infer_instance
    dsimp only [hypMeasureH2]; rw [Measure.prod_prod, hypMeasure_compl_UH, zero_mul]
  · have : SFinite hypMeasure := by dsimp only [hypMeasure]; infer_instance
    dsimp only [hypMeasureH2]; rw [Measure.prod_prod, hypMeasure_compl_UH, mul_zero]

private lemma euclidLap_comp_holomorphic {f φ : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {z : ℂ} (hφz : φ z ∈ U)
    (hφ : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w) :
    deriv (fun x : ℝ => deriv (fun x' : ℝ => f (φ (↑x' + ↑z.im * Complex.I))) x) z.re +
    deriv (fun y : ℝ => deriv (fun y' : ℝ => f (φ (↑z.re + ↑y' * Complex.I))) y) z.im =
    (Complex.normSq (deriv φ z) : ℂ) *
      (deriv (fun u : ℝ => deriv (fun u' : ℝ => f (↑u' + ↑(φ z).im * Complex.I)) u) (φ z).re +
       deriv (fun v : ℝ => deriv (fun v' : ℝ => f (↑(φ z).re + ↑v' * Complex.I)) v) (φ z).im) := by
  have hφ_an : AnalyticAt ℂ φ z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr hφ
  have hφ_cd : ContDiffAt ℝ 2 φ z :=
    (hφ_an.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hf_cd : ContDiffAt ℝ 2 f (φ z) := hf.contDiffAt (hUo.mem_nhds hφz)
  let L₁ : ℂ →L[ℝ] ℂ := fderiv ℝ f (φ z)
  let L₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ f) (φ z)
  have hsym : ∀ a b : ℂ, L₂ a b = L₂ b a :=
    hf_cd.isSymmSndFDerivAt (by simp)
  have dir2 : ∀ {g : ℂ → ℂ} {p e : ℂ} {t₀ : ℝ},
      ContDiffAt ℝ 2 g (p + (t₀ : ℂ) * e) →
      deriv (fun t : ℝ => deriv (fun t' : ℝ => g (p + (t' : ℂ) * e)) t) t₀ =
        fderiv ℝ (fderiv ℝ g) (p + (t₀ : ℂ) * e) e e := by
    intro g p e t₀ hgc
    let γ : ℝ → ℂ := fun t => p + (t : ℂ) * e
    have hγ : ∀ t : ℝ, HasDerivAt γ e t := fun t => by
      simpa [γ, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e |>.const_add p
    have hgd : ∀ᶠ w in 𝓝 (γ t₀), DifferentiableAt ℝ g w :=
      hgc.eventually (by simp) |>.mono fun w hw => hw.differentiableAt (by norm_num)
    have h1 : (fun t : ℝ => deriv (fun t' : ℝ => g (γ t')) t) =ᶠ[𝓝 t₀]
        (fun t : ℝ => fderiv ℝ g (γ t) e) := by
      filter_upwards [(hγ t₀).continuousAt.tendsto hgd] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
    have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) (γ t₀) :=
      (hgc.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (γ t) e)
        (fderiv ℝ (fderiv ℝ g) (γ t₀) e e) t₀ :=
      ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp_hasDerivAt t₀
        (hfg_diff.hasFDerivAt.comp_hasDerivAt t₀ (hγ t₀)))
    exact (h2.congr_of_eventuallyEq h1).deriv
  have hz_re : (z.im : ℂ) * Complex.I + (z.re : ℂ) * 1 = z := by
    simp [add_comm, Complex.re_add_im]
  have hz_im : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hw_re : ((φ z).im : ℂ) * Complex.I + ((φ z).re : ℂ) * 1 = φ z := by
    simp [add_comm, Complex.re_add_im]
  have hw_im : ((φ z).re : ℂ) + ((φ z).im : ℂ) * Complex.I = φ z := Complex.re_add_im (φ z)
  have hcomp_cd : ContDiffAt ℝ 2 (f ∘ φ) z := hf_cd.comp z hφ_cd
  have hlx : deriv (fun x : ℝ => deriv (fun x' : ℝ => f (φ (↑x' + ↑z.im * Complex.I))) x) z.re =
      fderiv ℝ (fderiv ℝ (f ∘ φ)) z 1 1 := by
    have := dir2 (g := f ∘ φ) (p := (z.im : ℂ) * Complex.I) (e := 1) (t₀ := z.re)
      (hz_re.symm ▸ hcomp_cd)
    rw [hz_re] at this
    simpa only [Function.comp, mul_one, add_comm ((z.im : ℂ) * Complex.I)] using this
  have hly : deriv (fun y : ℝ => deriv (fun y' : ℝ => f (φ (↑z.re + ↑y' * Complex.I))) y) z.im =
      fderiv ℝ (fderiv ℝ (f ∘ φ)) z Complex.I Complex.I := by
    have := dir2 (g := f ∘ φ) (p := (z.re : ℂ)) (e := Complex.I) (t₀ := z.im)
      (by simpa [hz_im] using hcomp_cd)
    simpa [Function.comp, hz_im] using this
  have hru : deriv (fun u : ℝ => deriv (fun u' : ℝ => f (↑u' + ↑(φ z).im * Complex.I)) u) (φ z).re =
      L₂ 1 1 := by
    have := dir2 (g := f) (p := ((φ z).im : ℂ) * Complex.I) (e := 1) (t₀ := (φ z).re)
      (hw_re.symm ▸ hf_cd)
    rw [hw_re] at this
    simpa only [L₂, mul_one, add_comm (((φ z).im : ℂ) * Complex.I)] using this
  have hrv : deriv (fun v : ℝ => deriv (fun v' : ℝ => f (↑(φ z).re + ↑v' * Complex.I)) v) (φ z).im =
      L₂ Complex.I Complex.I := by
    have := dir2 (g := f) (p := ((φ z).re : ℂ)) (e := Complex.I) (t₀ := (φ z).im)
      (by simpa [hw_im] using hf_cd)
    simpa [L₂, hw_im] using this
  rw [hlx, hly, hru, hrv]
  set c : ℂ := deriv φ z
  set c' : ℂ := deriv (deriv φ) z
  have hφ1 : ∀ᶠ w in 𝓝 z, fderiv ℝ φ w = ContinuousLinearMap.mul ℝ ℂ (deriv φ w) := by
    filter_upwards [hφ] with w hw
    ext v
    have h := congrArg (fun T : ℂ →L[ℝ] ℂ => T v)
      (hw.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    simpa [mul_comm] using h
  have hcomp1 : fderiv ℝ (f ∘ φ) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ f (φ w)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv φ w)) := by
    have hfd : ∀ᶠ w in 𝓝 (φ z), DifferentiableAt ℝ f w :=
      (hf_cd.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
    filter_upwards [hφ, hφ1, hφ_an.continuousAt.tendsto hfd] with w hw hw1 hfw
    rw [fderiv_comp w hfw (hw.restrictScalars ℝ), hw1]
  have hd2 : ∀ e : ℂ, fderiv ℝ (fderiv ℝ (f ∘ φ)) z e e =
      L₂ (c * e) (c * e) + L₁ (c' * e * e) := fun e => by
    have hev : (fun w => fderiv ℝ (f ∘ φ) w e) =ᶠ[𝓝 z]
        (fun w => fderiv ℝ f (φ w) (deriv φ w * e)) :=
      hcomp1.mono fun w hw => by simp [hw]
    have hA : HasFDerivAt (fun w => fderiv ℝ f (φ w))
        (L₂.comp (ContinuousLinearMap.mul ℝ ℂ c)) z := by
      have hff : HasFDerivAt (fderiv ℝ f) L₂ (φ z) :=
        ((hf_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hφf : HasFDerivAt φ (ContinuousLinearMap.mul ℝ ℂ c) z := by
        have heq : (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ =
            ContinuousLinearMap.mul ℝ ℂ c := by ext v; simp [mul_comm]
        exact heq ▸ (hφ_an.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      exact hff.comp z hφf
    let mr : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip e
    have hB : HasFDerivAt (fun w => deriv φ w * e)
        (mr.comp (ContinuousLinearMap.mul ℝ ℂ c')) z := by
      have hdφ : HasFDerivAt (deriv φ) (ContinuousLinearMap.mul ℝ ℂ c') z := by
        have heq : (ContinuousLinearMap.toSpanSingleton ℂ c').restrictScalars ℝ =
            ContinuousLinearMap.mul ℝ ℂ c' := by ext v; simp [mul_comm]
        exact heq ▸ (hφ_an.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      exact mr.hasFDerivAt.comp z hdφ
    have htot' := (hA.clm_apply hB).congr_of_eventuallyEq hev
    have happ := congrArg (fun T : ℂ →L[ℝ] ℂ => T e) htot'.fderiv
    have hfl : fderiv ℝ (fun w => fderiv ℝ (f ∘ φ) w e) z e =
        fderiv ℝ (fderiv ℝ (f ∘ φ)) z e e := by
      have hdcc : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ)) z :=
        (hcomp_cd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
      exact congrArg (fun T => T e)
        (((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp z hdcc.hasFDerivAt).fderiv)
    rw [← hfl, happ]
    simp only [mr, L₁, L₂, c, c', add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [add_comm]
  rw [hd2 1, hd2 Complex.I]
  have hcancel : L₁ (c' * 1 * 1) + L₁ (c' * Complex.I * Complex.I) = 0 := by
    rw [← map_add]
    have : c' * 1 * 1 + c' * Complex.I * Complex.I = 0 := by simp [mul_assoc]
    rw [this, map_zero]
  have expand_c : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w => by
    simp [Complex.real_smul, Complex.re_add_im]
  have hquad : L₂ (c * 1) (c * 1) + L₂ (c * Complex.I) (c * Complex.I) =
      Complex.normSq c • (L₂ 1 1 + L₂ Complex.I Complex.I) := by
    have h1 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by rw [mul_one]; exact expand_c c
    have h2 : c * Complex.I = (-c.im) • (1 : ℂ) + c.re • Complex.I := by
      rw [expand_c (c * Complex.I)]; simp
    rw [h1, h2]
    simp only [map_add, map_smul, add_apply, smul_apply, hsym Complex.I 1, smul_add, smul_smul,
      Complex.normSq_apply]
    module
  calc (L₂ (c * 1) (c * 1) + L₁ (c' * 1 * 1)) +
        (L₂ (c * Complex.I) (c * Complex.I) + L₁ (c' * Complex.I * Complex.I))
      = (L₂ (c * 1) (c * 1) + L₂ (c * Complex.I) (c * Complex.I)) +
        (L₁ (c' * 1 * 1) + L₁ (c' * Complex.I * Complex.I)) := by abel
    _ = Complex.normSq c • (L₂ 1 1 + L₂ Complex.I Complex.I) := by rw [hcancel, add_zero, hquad]
    _ = (Complex.normSq c : ℂ) * (L₂ 1 1 + L₂ Complex.I Complex.I) := by rw [Complex.real_smul]

private lemma hypLaplacian1_comp_mobius {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f UH) {z : ℂ} (hz : 0 < z.im) :
    hypLaplacian1 (fun w => f (mobius g w)) z = hypLaplacian1 f (mobius g z) := by
  have hev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (mobius g) w :=
    Filter.eventually_of_mem (isOpen_UH.mem_nhds hz) fun w hw =>
      (mobius_hasDerivAt hg hw).differentiableAt
  dsimp only [hypLaplacian1]
  rw [euclidLap_comp_holomorphic isOpen_UH hf (mobius_mem_UH hg hz) hev,
    (mobius_hasDerivAt hg hz).deriv, map_inv₀, map_pow, mobius_im hg hz, ← mul_assoc]
  congr 1
  have hd : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ≠ 0 :=
    (Complex.normSq_pos.mpr fun e => sl2_denom_ne_zero hg hz e).ne'
  push_cast; field_simp [hd]

private lemma hypLaplacianH2_comp_mobius {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1)
    {f : ℂ × ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f H2) {z : ℂ × ℂ} (hz : z ∈ H2) :
    hypLaplacianH2 (fun w => f (mobius g₁ w.1, mobius g₂ w.2)) z =
      hypLaplacianH2 f (mobius g₁ z.1, mobius g₂ z.2) := by
  have hf1 : ContDiffOn ℝ 2 (fun z₁ : ℂ => f (z₁, mobius g₂ z.2)) UH :=
    (hf.of_le (by norm_cast)).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun w hw => ⟨hw, mobius_mem_UH hg₂ hz.2⟩
  have hf2 : ContDiffOn ℝ 2 (fun z₂ : ℂ => f (mobius g₁ z.1, z₂)) UH :=
    (hf.of_le (by norm_cast)).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun w hw => ⟨mobius_mem_UH hg₁ hz.1, hw⟩
  dsimp only [hypLaplacianH2]
  rw [hypLaplacian1_comp_mobius hg₁ hf1 hz.1, hypLaplacian1_comp_mobius hg₂ hf2 hz.2]

private lemma countable_sl2_int (K : Type*) [Field K] [NumberField K] :
    Countable (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) := by
  have : Countable K := (Module.finBasis ℚ K).repr.toEquiv.injective.countable
  have : Countable (𝓞 K) := Subtype.val_injective.countable
  have : Countable (Matrix (Fin 2) (Fin 2) (𝓞 K)) :=
    (show Function.Injective (fun M : Matrix (Fin 2) (Fin 2) (𝓞 K) => fun i j => M i j)
      from fun _ _ h => Matrix.ext fun i j => congrFun (congrFun h i) j).countable
  exact Subtype.val_injective.countable

private lemma lintegral_fundDom_le_of_cover {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {D : Set (ℂ × ℂ)} (hD : IsFundamentalDomain σ₁ σ₂ Γ D)
    {S : Set (ℂ × ℂ)} (hSm : MeasurableSet S)
    (hcov : ∀ z ∈ H2, ∃ γ ∈ Γ, hilbertAct σ₁ σ₂ γ z ∈ S)
    {Φ : ℂ × ℂ → ℝ≥0∞} (hΦm : Measurable Φ)
    (hΦinv : ∀ γ ∈ Γ, ∀ z ∈ H2, Φ (hilbertAct σ₁ σ₂ γ z) = Φ z) :
    ∫⁻ z in D, Φ z ∂hypMeasureH2 ≤ ∫⁻ w in S, Φ w ∂hypMeasureH2 := by
  have : Countable (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) := countable_sl2_int K
  have : Countable Γ := inferInstance
  let r : Γ → Γ → Prop := fun a b => a.1 = b.1 ∨ a.1 = -b.1
  have hr : Equivalence r :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (by rw [e, neg_neg])),
     fun h1 h2 => by
       rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
       · exact Or.inl (e1.trans e2)
       · exact Or.inr (e1.trans e2)
       · exact Or.inr (by rw [e1, e2])
       · exact Or.inl (by rw [e1, e2, neg_neg])⟩
  let Q := Quot r
  have : Countable Q := Quot.mk_surjective.countable
  have : Encodable Q := Encodable.ofCountable Q
  have hrep : ∀ q : Q, ∃ g : Γ, Quot.mk r g = q := Quot.exists_rep
  choose rep hrep_eq using hrep
  have hact_meas : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
      Measurable (hilbertAct σ₁ σ₂ g) :=
    fun g => (measurePreserving_hilbertAct σ₁ σ₂ g).measurable
  let A : Q → Set (ℂ × ℂ) := fun q => D ∩ (hilbertAct σ₁ σ₂ (rep q).1) ⁻¹' S
  let B : Q → Set (ℂ × ℂ) := fun q => S ∩ (hilbertAct σ₁ σ₂ (rep q).1⁻¹) ⁻¹' D
  have hBm : ∀ q, MeasurableSet (B q) :=
    fun q => hSm.inter (hD.1.preimage (hact_meas _))
  have hD_sub : D ⊆ ⋃ q : Q, A q := fun z hz => by
    rcases hcov z (hD.2.1 hz) with ⟨γ, hγ, hzS⟩
    let q : Q := Quot.mk r ⟨γ, hγ⟩
    refine Set.mem_iUnion.mpr ⟨q, hz, ?_⟩
    have hrel : r (rep q) ⟨γ, hγ⟩ := by
      have hgen : ∀ a b : Γ, Relation.EqvGen r a b → r a b := fun a b hg => by
        induction hg with
        | rel _ _ h => exact h
        | refl _ => exact hr.refl _
        | symm _ _ _ ih => exact hr.symm ih
        | trans _ _ _ _ _ i1 i2 => exact hr.trans i1 i2
      exact hgen _ _ (Quot.eqvGen_exact (hrep_eq q))
    change hilbertAct σ₁ σ₂ (rep q).1 z ∈ S
    rcases hrel with he | he
    · rwa [he]
    · have hng : (rep q).1 = (-1) * γ := by rw [he, neg_one_mul]
      rwa [hng, hilbertAct_mul σ₁ σ₂ (-1) γ (hD.2.1 hz), hilbertAct_neg_one]
  have hAB : ∀ q : Q, ∫⁻ z in A q, Φ z ∂hypMeasureH2 = ∫⁻ w in B q, Φ w ∂hypMeasureH2 := fun q => by
    let g := (rep q).1
    have hmp := measurePreserving_hilbertAct σ₁ σ₂ g
    have hpre : hilbertAct σ₁ σ₂ g ⁻¹' B q ∩ H2 = A q := by
      ext z; constructor
      · rintro ⟨⟨hzS, hzD⟩, hzH⟩
        change hilbertAct σ₁ σ₂ g⁻¹ (hilbertAct σ₁ σ₂ g z) ∈ D at hzD
        rw [← hilbertAct_mul σ₁ σ₂ g⁻¹ g hzH, inv_mul_cancel, hilbertAct_one] at hzD
        exact ⟨hzD, hzS⟩
      · rintro ⟨hzD, hzS⟩
        have hzH := hD.2.1 hzD
        refine ⟨⟨hzS, ?_⟩, hzH⟩
        show hilbertAct σ₁ σ₂ g⁻¹ (hilbertAct σ₁ σ₂ g z) ∈ D
        rwa [← hilbertAct_mul σ₁ σ₂ g⁻¹ g hzH, inv_mul_cancel, hilbertAct_one]
    have hmap : ∫⁻ w in B q, Φ w ∂hypMeasureH2 =
        ∫⁻ z, (B q).indicator Φ (hilbertAct σ₁ σ₂ g z) ∂hypMeasureH2 := by
      conv_lhs => rw [← lintegral_indicator (hBm q), ← hmp.map_eq,
        lintegral_map (hΦm.indicator (hBm q)) hmp.measurable]
    rw [hmap, ← lintegral_indicator (hD.1.inter (hSm.preimage (hact_meas g)))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr hypMeasureH2_compl_H2] with z hzH
    by_cases hzA : z ∈ A q
    · have hzB : hilbertAct σ₁ σ₂ g z ∈ B q := (Set.ext_iff.mp hpre z).mpr hzA |>.1
      rw [Set.indicator_of_mem hzA, Set.indicator_of_mem hzB, hΦinv g (rep q).2 z hzH]
    · have hnzB : hilbertAct σ₁ σ₂ g z ∉ B q := fun hb => hzA ((Set.ext_iff.mp hpre z).mp ⟨hb, hzH⟩)
      rw [Set.indicator_of_notMem hzA, Set.indicator_of_notMem hnzB]
  have hdisj : Pairwise (Function.onFun (AEDisjoint hypMeasureH2) B) := fun q₁ q₂ hne => by
    let g₁ := (rep q₁).1; let g₂ := (rep q₂).1
    let δ := g₂⁻¹ * g₁
    have hδ_in : δ ∈ Γ := Γ.mul_mem (Γ.inv_mem (rep q₂).2) (rep q₁).2
    have hδ1 : δ ≠ 1 := fun h => hne (by
      have he : g₁ = g₂ := inv_mul_eq_one.mp h |>.symm
      rw [← hrep_eq q₁, ← hrep_eq q₂]; exact congrArg (Quot.mk r) (Subtype.ext he))
    have hδn1 : δ ≠ -1 := fun h => hne (by
      have he : g₁ = -g₂ := by
        have : g₂ * (g₂⁻¹ * g₁) = g₂ * (-1) := congrArg (g₂ * ·) h
        simpa [← mul_assoc] using this
      rw [← hrep_eq q₁, ← hrep_eq q₂]; exact Quot.sound (Or.inr he))
    have hsub : B q₁ ∩ B q₂ ∩ H2 ⊆ hilbertAct σ₁ σ₂ g₁⁻¹ ⁻¹'
        (D ∩ hilbertAct σ₁ σ₂ δ ⁻¹' D) := fun w ⟨⟨⟨_, hw1⟩, ⟨_, hw2⟩⟩, hwH⟩ => by
      refine ⟨hw1, ?_⟩
      show hilbertAct σ₁ σ₂ (g₂⁻¹ * g₁) (hilbertAct σ₁ σ₂ g₁⁻¹ w) ∈ D
      rwa [← hilbertAct_mul σ₁ σ₂ (g₂⁻¹ * g₁) g₁⁻¹ hwH, mul_assoc, mul_inv_cancel, mul_one]
    have hmp_inv := measurePreserving_hilbertAct σ₁ σ₂ g₁⁻¹
    have h0 : hypMeasureH2 (B q₁ ∩ B q₂ ∩ H2) = 0 :=
      measure_mono_null hsub (by
        rw [hmp_inv.measure_preimage (hD.1.inter (hD.1.preimage (hact_meas δ))).nullMeasurableSet]
        exact hD.2.2.2 δ hδ_in hδ1 hδn1)
    have : B q₁ ∩ B q₂ ⊆ (B q₁ ∩ B q₂ ∩ H2) ∪ H2ᶜ := fun w hw => by
      by_cases h : w ∈ H2; exacts [Or.inl ⟨hw, h⟩, Or.inr h]
    exact measure_mono_null this (measure_union_null h0 hypMeasureH2_compl_H2)
  calc ∫⁻ z in D, Φ z ∂hypMeasureH2
      ≤ ∫⁻ z in ⋃ q : Q, A q, Φ z ∂hypMeasureH2 := lintegral_mono_set hD_sub
    _ ≤ ∑' q : Q, ∫⁻ z in A q, Φ z ∂hypMeasureH2 := lintegral_iUnion_le _ _
    _ = ∑' q : Q, ∫⁻ w in B q, Φ w ∂hypMeasureH2 := tsum_congr hAB
    _ = ∫⁻ w in ⋃ q : Q, B q, Φ w ∂hypMeasureH2 :=
        (lintegral_iUnion₀ (fun q => (hBm q).nullMeasurableSet) hdisj Φ).symm
    _ ≤ ∫⁻ w in S, Φ w ∂hypMeasureH2 :=
        lintegral_mono_set (Set.iUnion_subset fun _ => Set.inter_subset_left)

private lemma fiber_tsum_le_card {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {T : Set (ℂ × ℂ)} {N : ℕ}
    (hfin : ∀ w ∈ T, ∃ F : Finset (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)),
      F.card ≤ N ∧ ∀ γ ∈ Γ, hilbertAct σ₁ σ₂ γ w ∈ T → γ ∈ F)
    {z : ℂ × ℂ} (hzH : z ∈ H2) :
    (∑' g : Γ, T.indicator (fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z)) ≤ N := by
  by_cases hex : ∃ g : Γ, hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T
  · rcases hex with ⟨g₀, hg₀⟩
    rcases hfin _ hg₀ with ⟨F, hF_le, hF_mem⟩
    let S₁ : Set Γ := {g | hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T}
    have hmaps : ∀ g ∈ S₁, g.1⁻¹ * g₀.1 ∈ F := fun g hg => by
      refine hF_mem (g.1⁻¹ * g₀.1) (Γ.mul_mem (Γ.inv_mem g.2) g₀.2) ?_
      rwa [hilbertAct_mul σ₁ σ₂ g.1⁻¹ g₀.1 (hilbertAct_mem_H2 σ₁ σ₂ g₀.1⁻¹ hzH),
        ← hilbertAct_mul σ₁ σ₂ g₀.1 g₀.1⁻¹ hzH, mul_inv_cancel, hilbertAct_one]
    have hinj : ∀ a b : Γ, a.1⁻¹ * g₀.1 = b.1⁻¹ * g₀.1 → a = b :=
      fun a b he => Subtype.ext (inv_injective (mul_right_cancel he))
    have hS₁_fin : S₁.Finite :=
      Set.Finite.of_finite_image
        (F.finite_toSet.subset (by rintro _ ⟨g, hg, rfl⟩; exact hmaps g hg))
        fun a _ b _ he => hinj a b he
    classical
    let fs : Finset Γ := hS₁_fin.toFinset
    have hout : ∀ g : Γ, g ∉ fs →
        T.indicator (fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) = 0 :=
      fun g hg => Set.indicator_of_notMem (s := T)
        (fun (hm : hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T) => hg (hS₁_fin.mem_toFinset.mpr hm)) _
    rw [tsum_eq_sum hout]
    have h1 : ∀ g ∈ fs, T.indicator (fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) = 1 :=
      fun g hg => Set.indicator_of_mem (s := T)
        (hS₁_fin.mem_toFinset.mp hg : hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T) _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one, Nat.cast_le]
    exact (Finset.card_le_card_of_injOn (s := fs) (t := F) (fun g : Γ => g.1⁻¹ * g₀.1)
      (fun g hg => hmaps g (hS₁_fin.mem_toFinset.mp hg))
      (fun a _ b _ he => hinj a b he)).trans hF_le
  · have h0 : ∀ g : Γ, T.indicator (fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) = 0 :=
      fun g => Set.indicator_of_notMem (f := fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) fun h => hex ⟨g, h⟩
    simp_rw [h0]; simp

private lemma lintegral_inter_preimage_eq {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {D T : Set (ℂ × ℂ)} (hD : IsFundamentalDomain σ₁ σ₂ Γ D) (hTm : MeasurableSet T)
    {Φ : ℂ × ℂ → ℝ≥0∞} (hΦm : Measurable Φ)
    (hΦinv : ∀ γ ∈ Γ, ∀ z ∈ H2, Φ (hilbertAct σ₁ σ₂ γ z) = Φ z) (g : Γ) :
    ∫⁻ w in T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D, Φ w ∂hypMeasureH2 =
      ∫⁻ z in D, T.indicator (fun _ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) * Φ z
        ∂hypMeasureH2 := by
  let hmp := measurePreserving_hilbertAct σ₁ σ₂ g.1⁻¹
  have hm1 : MeasurableSet (T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D) :=
    hTm.inter (hD.1.preimage (measurePreserving_hilbertAct σ₁ σ₂ g.1).measurable)
  conv_lhs => rw [← lintegral_indicator hm1, ← hmp.map_eq,
    lintegral_map (hΦm.indicator hm1) hmp.measurable]
  rw [← lintegral_indicator hD.1]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_iff.mpr hypMeasureH2_compl_H2] with z hzH
  by_cases hzD : z ∈ D
  ·
    have hback : hilbertAct σ₁ σ₂ g.1 (hilbertAct σ₁ σ₂ g.1⁻¹ z) = z := by
      rw [← hilbertAct_mul σ₁ σ₂ g.1 g.1⁻¹ hzH, mul_inv_cancel, hilbertAct_one]
    by_cases hzT : hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T
    · have hm : hilbertAct σ₁ σ₂ g.1⁻¹ z ∈ T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D :=
        ⟨hzT, by change hilbertAct σ₁ σ₂ g.1 _ ∈ D; rwa [hback]⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hzD, Set.indicator_of_mem hzT,
        one_mul, hΦinv g.1⁻¹ (Γ.inv_mem g.2) z hzH]
    · have hnm : hilbertAct σ₁ σ₂ g.1⁻¹ z ∉ T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D := fun h => hzT h.1
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem hzD, Set.indicator_of_notMem hzT,
        zero_mul]
  · have hnm : hilbertAct σ₁ σ₂ g.1⁻¹ z ∉ T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D := fun h => by
      have h2 : hilbertAct σ₁ σ₂ g.1 (hilbertAct σ₁ σ₂ g.1⁻¹ z) ∈ D := h.2
      exact hzD (by rwa [← hilbertAct_mul σ₁ σ₂ g.1 g.1⁻¹ hzH, mul_inv_cancel, hilbertAct_one] at h2)
    rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hzD]

private lemma ennr_tsum_mul_le {ι : Type*} (u : ι → ℝ≥0∞) (c b : ℝ≥0∞) (h : ∑' i, u i ≤ b) :
    (∑' i, u i * c) ≤ b * c :=
  ENNReal.tsum_mul_right.trans_le (mul_le_mul_left h c)

private lemma lintegral_le_tsum_fundDom {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {D : Set (ℂ × ℂ)} (hD : IsFundamentalDomain σ₁ σ₂ Γ D)
    {T : Set (ℂ × ℂ)} (hTm : MeasurableSet T)
    {Φ : ℂ × ℂ → ℝ≥0∞} (hΦm : Measurable Φ)
    (hΦinv : ∀ γ ∈ Γ, ∀ z ∈ H2, Φ (hilbertAct σ₁ σ₂ γ z) = Φ z) :
    ∫⁻ w in T, Φ w ∂hypMeasureH2 ≤
      ∑' g : Γ, ∫⁻ z in D,
        T.indicator (fun _ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) * Φ z
        ∂hypMeasureH2 := by
  have : Countable (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) := countable_sl2_int K
  have : Countable Γ := Subtype.val_injective.countable
  have hT_ae : ∀ᵐ w ∂hypMeasureH2, w ∈ T →
      w ∈ ⋃ g : Γ, T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D := by
    filter_upwards [hD.2.2.1] with w ⟨γ, hγ, hwD⟩ hwT
    exact Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hwT, hwD⟩
  have hmU : MeasurableSet (⋃ g : Γ, T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D) :=
    MeasurableSet.iUnion fun g =>
      hTm.inter (hD.1.preimage (measurePreserving_hilbertAct σ₁ σ₂ g.1).measurable)
  have h1 : ∫⁻ w in T, Φ w ∂hypMeasureH2 ≤
      ∫⁻ w in ⋃ g : Γ, T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D, Φ w ∂hypMeasureH2 := by
    rw [← lintegral_indicator hTm, ← lintegral_indicator hmU]
    refine lintegral_mono_ae (hT_ae.mono fun w h => ?_)
    by_cases hw : w ∈ T
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (h hw)]
    · rw [Set.indicator_of_notMem hw]; exact bot_le
  have h2 := lintegral_iUnion_le (μ := hypMeasureH2)
    (fun g : Γ => T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D) Φ
  have hterm : ∀ g : Γ, ∫⁻ w in T ∩ (hilbertAct σ₁ σ₂ g.1) ⁻¹' D, Φ w ∂hypMeasureH2 =
      ∫⁻ z in D, T.indicator (fun _ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z) * Φ z
        ∂hypMeasureH2 := fun g => lintegral_inter_preimage_eq σ₁ σ₂ hD hTm hΦm hΦinv g
  rw [← tsum_congr hterm]
  exact h1.trans h2

private lemma lintegral_le_card_mul_fundDom {K : Type*} [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {D : Set (ℂ × ℂ)} (hD : IsFundamentalDomain σ₁ σ₂ Γ D)
    {T : Set (ℂ × ℂ)} (hTm : MeasurableSet T)     {N : ℕ} (hfin : ∀ w ∈ T, ∃ F : Finset (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)),
      F.card ≤ N ∧ ∀ γ ∈ Γ, hilbertAct σ₁ σ₂ γ w ∈ T → γ ∈ F)
    {Φ : ℂ × ℂ → ℝ≥0∞} (hΦm : Measurable Φ)
    (hΦinv : ∀ γ ∈ Γ, ∀ z ∈ H2, Φ (hilbertAct σ₁ σ₂ γ z) = Φ z) :
    ∫⁻ w in T, Φ w ∂hypMeasureH2 ≤ (N : ℝ≥0∞) * ∫⁻ z in D, Φ z ∂hypMeasureH2 := by
  have : Countable (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) := countable_sl2_int K
  have : Countable Γ := Subtype.val_injective.countable
  classical
  have hact_meas : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
      Measurable (hilbertAct σ₁ σ₂ g) :=
    fun g => (measurePreserving_hilbertAct σ₁ σ₂ g).measurable
  let indT : Γ → ℂ × ℂ → ℝ≥0∞ := fun g z =>
    T.indicator (fun _ : ℂ × ℂ => (1 : ℝ≥0∞)) (hilbertAct σ₁ σ₂ g.1⁻¹ z)
  have hsum_le : ∀ z ∈ D, (∑' g : Γ, indT g z) ≤ N :=
    fun z hzD => fiber_tsum_le_card σ₁ σ₂ hfin (hD.2.1 hzD)
  have hs1 : ∫⁻ w in T, Φ w ∂hypMeasureH2 ≤
      ∑' g : Γ, ∫⁻ z in D, indT g z * Φ z ∂hypMeasureH2 :=
    lintegral_le_tsum_fundDom σ₁ σ₂ hD hTm hΦm hΦinv
  have hmeas_g : ∀ g : Γ, AEMeasurable (fun z => indT g z * Φ z) (hypMeasureH2.restrict D) :=
    fun g => (((measurable_const.indicator hTm).comp (hact_meas g.1⁻¹)).mul hΦm).aemeasurable
  have hs2a : (∑' g : Γ, ∫⁻ z in D, indT g z * Φ z ∂hypMeasureH2) =
      ∫⁻ z in D, (∑' g : Γ, indT g z * Φ z) ∂hypMeasureH2 := (lintegral_tsum hmeas_g).symm
  have hs2b : ∫⁻ z in D, (∑' g : Γ, indT g z * Φ z) ∂hypMeasureH2 ≤
      ∫⁻ z in D, (N : ℝ≥0∞) * Φ z ∂hypMeasureH2 :=
    setLIntegral_mono' hD.1 fun z hzD =>
      ennr_tsum_mul_le (fun g : Γ => indT g z) (Φ z) (N : ℝ≥0∞) (hsum_le z hzD)
  have hs2c : ∫⁻ z in D, (N : ℝ≥0∞) * Φ z ∂hypMeasureH2 =
      (N : ℝ≥0∞) * ∫⁻ z in D, Φ z ∂hypMeasureH2 := lintegral_const_mul (N : ℝ≥0∞) hΦm
  exact hs1.trans (hs2a ▸ hs2c ▸ hs2b)

end Mo259311

namespace Mo259311PDE

open scoped ContDiff ENNReal Real Topology
open MeasureTheory

private noncomputable def hypMeasure : Measure ℂ :=
  volume.withDensity (fun z => if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0)

private noncomputable def hypMeasureH2 : Measure (ℂ × ℂ) :=
  hypMeasure.prod hypMeasure

private def H2 : Set (ℂ × ℂ) := {z | 0 < z.1.im ∧ 0 < z.2.im}

private noncomputable def hypLaplacian1 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -((z.im ^ 2 : ℝ) : ℂ) *
    (deriv (fun x : ℝ => deriv (fun x' : ℝ => f ((x' : ℂ) + (z.im : ℂ) * Complex.I)) x) z.re +
     deriv (fun y : ℝ => deriv (fun y' : ℝ => f ((z.re : ℂ) + (y' : ℂ) * Complex.I)) y) z.im)

private noncomputable def hypLaplacianH2 (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  hypLaplacian1 (fun z₁ => f (z₁, z.2)) z.1 + hypLaplacian1 (fun z₂ => f (z.1, z₂)) z.2

private lemma const_on_Ici {g : ℝ → ℂ} {S₀ : ℝ}
    (hd : ∀ S ≥ S₀, HasDerivAt g 0 S) {S : ℝ} (hS : S₀ ≤ S) : g S = g S₀ := by
  rcases eq_or_lt_of_le hS with rfl | hlt
  · rfl
  have real_part : ∀ L : ℂ →L[ℝ] ℝ, L (g S) = L (g S₀) := fun L => by
    have hL : ∀ x ≥ S₀, HasDerivAt (fun t => L (g t)) 0 x := fun x hx =>
      (L.hasFDerivAt.comp_hasDerivAt x (hd x hx)).congr_deriv (map_zero L)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => L (g t)) (fun _ => (0 : ℝ)) hlt
      (fun x hx => (hL x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => hL x hx.1.le)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  exact Complex.ext (real_part Complex.reCLM) (real_part Complex.imCLM)

private lemma contDiff_one_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2

private lemma contDiff_zero_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) : Continuous (deriv (deriv f)) :=
  ((contDiff_one_iff_deriv.mp (contDiff_one_deriv hf)).2)

private lemma ode_l2_decay {q : ℝ → ℂ} (hq : ContDiff ℝ 2 q) {α S₀ : ℝ}
    (heq : ∀ S ≥ S₀, deriv (deriv q) S = (α : ℂ) * q S)
    (hl2 : IntegrableOn (fun S => ‖q S‖ ^ 2) (Set.Ici S₀) volume) :
    (α ≤ 0 → ∀ S ≥ S₀, q S = 0) ∧
    (0 < α → ∀ S ≥ S₀,
      q S = q S₀ * Complex.exp (-((Real.sqrt α * (S - S₀) : ℝ) : ℂ))) := by
  have hqd1 : ∀ S : ℝ, HasDerivAt q (deriv q S) S :=
    fun S => (hq.differentiable (by norm_num) S).hasDerivAt
  have hqd2 : ∀ S : ℝ, HasDerivAt (deriv q) (deriv (deriv q) S) S :=
    fun S => ((contDiff_one_deriv hq).differentiable one_ne_zero S).hasDerivAt
  have first_int : ∀ μ : ℂ, μ ^ 2 = (α : ℂ) → ∀ S ≥ S₀,
      deriv q S + μ * q S = (deriv q S₀ + μ * q S₀) * Complex.exp (μ * ((S - S₀ : ℝ) : ℂ)) := by
    intro μ hμ S hS
    let g : ℝ → ℂ := fun t => Complex.exp (-(μ * ((t - S₀ : ℝ) : ℂ))) * (deriv q t + μ * q t)
    have hgd : ∀ t ≥ S₀, HasDerivAt g 0 t := fun t ht => by
      have hsub_d : HasDerivAt (fun r : ℝ => ((r - S₀ : ℝ) : ℂ)) 1 t :=
        ((hasDerivAt_id t).sub_const S₀).ofReal_comp.congr_deriv (by simp)
      have hlin : HasDerivAt (fun r : ℝ => -(μ * ((r - S₀ : ℝ) : ℂ))) (-μ) t :=
        (hsub_d.const_mul μ).neg.congr_deriv (by simp)
      have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-(μ * ((r - S₀ : ℝ) : ℂ))))
          (Complex.exp (-(μ * ((t - S₀ : ℝ) : ℂ))) * (-μ)) t := hlin.cexp
      have hsum : HasDerivAt (fun r : ℝ => deriv q r + μ * q r)
          ((α : ℂ) * q t + μ * deriv q t) t :=
        ((hqd2 t).add ((hqd1 t).const_mul μ)).congr_deriv (by rw [heq t ht])
      exact (hexp.mul hsum).congr_deriv (by rw [← hμ]; ring)
    have he := const_on_Ici hgd hS
    simp only [g, sub_self, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at he
    calc deriv q S + μ * q S
        = Complex.exp (μ * ((S - S₀ : ℝ) : ℂ)) * g S := by
            dsimp only [g]; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = (deriv q S₀ + μ * q S₀) * Complex.exp (μ * ((S - S₀ : ℝ) : ℂ)) := by
            dsimp only [g]; rw [he, mul_comm]
  constructor
  · intro hα
    rcases lt_or_eq_of_le hα with hlt | rfl
    ·
      let ν : ℝ := Real.sqrt (-α)
      have hν : 0 < ν := Real.sqrt_pos.mpr (neg_pos.mpr hlt)
      let μ : ℂ := (ν : ℂ) * Complex.I
      have hμ2 : μ ^ 2 = (α : ℂ) := by
        dsimp only [μ]; rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
          Real.sq_sqrt (neg_nonneg.mpr hlt.le), Complex.ofReal_neg, neg_neg]
      have hμ_ne : (2 : ℂ) * μ ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hν.ne') Complex.I_ne_zero)
      have hper : ∀ S ≥ S₀, q (S + 2 * Real.pi / ν) = q S := fun S hS => by
        have hS' : S₀ ≤ S + 2 * Real.pi / ν := by linarith [div_pos Real.two_pi_pos hν]
        have hp1 := first_int μ hμ2 S hS
        have hm1 := first_int (-μ) (by rw [neg_sq, hμ2]) S hS
        have hp2 := first_int μ hμ2 (S + 2 * Real.pi / ν) hS'
        have hm2 := first_int (-μ) (by rw [neg_sq, hμ2]) (S + 2 * Real.pi / ν) hS'
        have hexp_p : Complex.exp (μ * ((S + 2 * Real.pi / ν - S₀ : ℝ) : ℂ)) =
            Complex.exp (μ * ((S - S₀ : ℝ) : ℂ)) := by
          have : μ * ((S + 2 * Real.pi / ν - S₀ : ℝ) : ℂ) =
              μ * ((S - S₀ : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
            dsimp only [μ]; push_cast; field_simp [hν.ne']; ring
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hexp_m : Complex.exp (-μ * ((S + 2 * Real.pi / ν - S₀ : ℝ) : ℂ)) =
            Complex.exp (-μ * ((S - S₀ : ℝ) : ℂ)) := by
          have : -μ * ((S + 2 * Real.pi / ν - S₀ : ℝ) : ℂ) =
              -μ * ((S - S₀ : ℝ) : ℂ) - (2 * Real.pi * Complex.I) := by
            dsimp only [μ]; push_cast; field_simp [hν.ne']; ring
          rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [hexp_p] at hp2; rw [hexp_m] at hm2
        have hdiff1 : (2 : ℂ) * μ * q S =
            (deriv q S + μ * q S) - (deriv q S + -μ * q S) := by ring
        have hdiff2 : (2 : ℂ) * μ * q (S + 2 * Real.pi / ν) =
            (deriv q (S + 2 * Real.pi / ν) + μ * q (S + 2 * Real.pi / ν)) -
            (deriv q (S + 2 * Real.pi / ν) + -μ * q (S + 2 * Real.pi / ν)) := by ring
        apply mul_left_cancel₀ hμ_ne
        rw [hdiff1, hdiff2, hp1, hm1, hp2, hm2]
      let P : ℝ := 2 * Real.pi / ν
      have hP : 0 < P := div_pos Real.two_pi_pos hν
      have hper_nat : ∀ (n : ℕ) {S : ℝ}, S₀ ≤ S → q (S + n * P) = q S := by
        intro n; induction n with
        | zero => intro S _; simp
        | succ n ih =>
          intro S hS
          rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper _ (by linarith [mul_nonneg n.cast_nonneg hP.le]), ih hS]
      let I0 : ℝ := ∫ S in Set.Ico S₀ (S₀ + P), ‖q S‖ ^ 2
      have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _
      have hblock : ∀ n : ℕ, ∫ S in Set.Ico (S₀ + n * P) (S₀ + (n + 1 : ℕ) * P), ‖q S‖ ^ 2 = I0 := by
        intro n
        have heq_on : Set.EqOn (fun S => ‖q (S + n * P)‖ ^ 2) (fun S => ‖q S‖ ^ 2)
            (Set.Ico S₀ (S₀ + P)) := fun S hS => by dsimp only; rw [hper_nat n hS.1]
        dsimp only [I0]
        rw [← setIntegral_congr_fun measurableSet_Ico heq_on]
        have hco : ∀ a b : ℝ, ∫ x in Set.Ico a b, ‖q x‖ ^ 2 = ∫ x in Set.Ioc a b, ‖q x‖ ^ 2 :=
          fun a b => integral_Ico_eq_integral_Ioo.trans integral_Ioc_eq_integral_Ioo.symm
        rw [hco (S₀ + ↑n * P) (S₀ + ↑(n + 1) * P),
          ← intervalIntegral.integral_of_le (by push_cast; linarith),
          show ∫ x in Set.Ico S₀ (S₀ + P), ‖q (x + ↑n * P)‖ ^ 2 =
            ∫ x in Set.Ioc S₀ (S₀ + P), ‖q (x + ↑n * P)‖ ^ 2 from
            integral_Ico_eq_integral_Ioo.trans integral_Ioc_eq_integral_Ioo.symm,
          ← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_comp_add_right (fun S => ‖q S‖ ^ 2) (↑n * P)]
        congr 1; push_cast; ring
      have hI0_le : ∀ N : ℕ, (N : ℝ) * I0 ≤ ∫ S in Set.Ici S₀, ‖q S‖ ^ 2 := fun N => by
        let fam : ℕ → Set ℝ := fun n => Set.Ico (S₀ + n * P) (S₀ + (n + 1 : ℕ) * P)
        have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) fam := fun i _ j _ hij => by
          rcases lt_trichotomy i j with h | h | h
          · exact Set.disjoint_left.mpr fun x hxi hxj =>
              not_lt.mpr (show S₀ + (i + 1 : ℕ) * P ≤ S₀ + j * P by
                have : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr h; nlinarith) (lt_of_le_of_lt hxj.1 hxi.2)
          · exact absurd h hij
          · exact Set.disjoint_left.mpr fun x hxi hxj =>
              not_lt.mpr (show S₀ + (j + 1 : ℕ) * P ≤ S₀ + i * P by
                have : ((j + 1 : ℕ) : ℝ) ≤ i := Nat.cast_le.mpr h; nlinarith) (lt_of_le_of_lt hxi.1 hxj.2)
        have hsub : (⋃ n ∈ Finset.range N, fam n) ⊆ Set.Ici S₀ := by
          intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨n, _, hxn⟩
          exact le_trans (by linarith [mul_nonneg n.cast_nonneg hP.le]) hxn.1
        calc (N : ℝ) * I0 = ∑ n ∈ Finset.range N, ∫ S in fam n, ‖q S‖ ^ 2 := by
              simp only [fam, hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = ∫ S in (⋃ n ∈ Finset.range N, fam n), ‖q S‖ ^ 2 :=
              (integral_biUnion_finset (Finset.range N) (fun _ _ => measurableSet_Ico) hdisj
                (fun n _ => hl2.mono_set fun x hx =>
                  le_trans (by linarith [mul_nonneg n.cast_nonneg hP.le]) hx.1)).symm
          _ ≤ ∫ S in Set.Ici S₀, ‖q S‖ ^ 2 :=
              setIntegral_mono_set hl2 (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
      have hI0_zero : I0 = 0 := by
        by_contra hne
        have hpos : 0 < I0 := lt_of_le_of_ne hI0_nn (Ne.symm hne)
        obtain ⟨N, hN⟩ := exists_nat_gt ((∫ S in Set.Ici S₀, ‖q S‖ ^ 2) / I0)
        linarith [(div_lt_iff₀ hpos).mp hN, hI0_le N]
      have hzero_block : ∀ S ∈ Set.Ico S₀ (S₀ + P), q S = 0 := by
        intro S hS
        by_contra hne
        have hpos : 0 < ‖q S‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hcont : Continuous (fun t => ‖q t‖ ^ 2) := (hq.continuous.norm).pow 2
        rcases Metric.continuousAt_iff.mp hcont.continuousAt (‖q S‖ ^ 2 / 2) (half_pos hpos) with
          ⟨δ, hδ, hbδ⟩
        let b := min (S₀ + P) (S + δ)
        have hSb : S < b := lt_min hS.2 (by linarith)
        have hsub : Set.Ico S b ⊆ Set.Ico S₀ (S₀ + P) :=
          fun t ht => ⟨le_trans hS.1 ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
        have hlow : ∀ t ∈ Set.Ico S b, ‖q S‖ ^ 2 / 2 ≤ ‖q t‖ ^ 2 := fun t ht => by
          have hd : dist t S < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, min_le_right (S₀ + P) (S + δ)]
          have := abs_lt.mp (by simpa [Real.dist_eq] using hbδ hd)
          linarith
        have hint_le : (b - S) * (‖q S‖ ^ 2 / 2) ≤ I0 := by
          calc (b - S) * (‖q S‖ ^ 2 / 2)
              = ∫ _ in Set.Ico S b, (‖q S‖ ^ 2 / 2) := by
                  simp [le_of_lt hSb, mul_comm]
            _ ≤ ∫ t in Set.Ico S b, ‖q t‖ ^ 2 :=
                setIntegral_mono_on (integrableOn_const (by simp))
                  (hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self) measurableSet_Ico hlow
            _ ≤ I0 := setIntegral_mono_set (hcont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ico_subset_Icc_self)
                (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE
        nlinarith [sub_pos.mpr hSb, half_pos hpos]
      intro S hS
      let n : ℕ := ⌊(S - S₀) / P⌋₊
      have hn1 : (n : ℝ) * P ≤ S - S₀ :=
        (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hS) hP.le))
      have hn2 : S - S₀ < ((n : ℝ) + 1) * P :=
        (div_lt_iff₀ hP).mp (Nat.lt_floor_add_one _)
      let S₁ : ℝ := S - n * P
      have hS₁ : S₁ ∈ Set.Ico S₀ (S₀ + P) := ⟨by linarith, by linarith⟩
      have : S = S₁ + n * P := by simp [S₁]
      rw [this, hper_nat n hS₁.1, hzero_block S₁ hS₁]
    ·
      have hq'_const : ∀ S ≥ S₀, deriv q S = deriv q S₀ := fun S hS => by
        simpa using first_int 0 (by simp) S hS
      have hlin : ∀ S ≥ S₀, q S = q S₀ + deriv q S₀ * ((S - S₀ : ℝ) : ℂ) := fun S hS => by
        let g : ℝ → ℂ := fun t => q t - (q S₀ + deriv q S₀ * ((t - S₀ : ℝ) : ℂ))
        have hgd : ∀ t ≥ S₀, HasDerivAt g 0 t := fun t ht => by
          have h1 := hqd1 t
          have hsub_d : HasDerivAt (fun r : ℝ => ((r - S₀ : ℝ) : ℂ)) 1 t :=
            ((hasDerivAt_id t).sub_const S₀).ofReal_comp.congr_deriv (by simp)
          have h2 : HasDerivAt (fun r : ℝ => q S₀ + deriv q S₀ * ((r - S₀ : ℝ) : ℂ))
              (deriv q S₀) t :=
            ((hsub_d.const_mul (deriv q S₀)).const_add (q S₀)).congr_deriv (by simp)
          exact (h1.sub h2).congr_deriv (by rw [hq'_const t ht, sub_self])
        have := const_on_Ici hgd hS
        simp only [g, sub_self, Complex.ofReal_zero, mul_zero, add_zero] at this
        exact sub_eq_zero.mp this
      have hd0 : deriv q S₀ = 0 := by
        by_contra hne
        have hpos : 0 < ‖deriv q S₀‖ := norm_pos_iff.mpr hne
        let S₁ : ℝ := max (S₀ + 1) (S₀ + (2 * ‖q S₀‖ + 2) / ‖deriv q S₀‖)
        have hlow : ∀ S ≥ S₁, (1 : ℝ) ≤ ‖q S‖ ^ 2 := fun S hS => by
          have hS0 : S₀ ≤ S := by linarith [le_max_left (S₀ + 1) (S₀ + (2 * ‖q S₀‖ + 2) / ‖deriv q S₀‖)]
          have hge : 2 * ‖q S₀‖ + 2 ≤ ‖deriv q S₀‖ * (S - S₀) := by
            have : (2 * ‖q S₀‖ + 2) / ‖deriv q S₀‖ ≤ S - S₀ := by
              linarith [le_max_right (S₀ + 1) (S₀ + (2 * ‖q S₀‖ + 2) / ‖deriv q S₀‖)]
            rw [div_le_iff₀ hpos] at this; linarith
          have htri : ‖deriv q S₀‖ * (S - S₀) - ‖q S₀‖ ≤ ‖q S‖ := by
            rw [hlin S hS0]
            have := norm_sub_norm_le (deriv q S₀ * ((S - S₀ : ℝ) : ℂ)) (-q S₀)
            have h' : ‖deriv q S₀ * ((S - S₀ : ℝ) : ℂ)‖ - ‖q S₀‖ ≤
                ‖q S₀ + deriv q S₀ * ((S - S₀ : ℝ) : ℂ)‖ := by
              simpa [sub_eq_add_neg, add_comm] using this
            rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hS0)] at h'
          have h1 : (1 : ℝ) ≤ ‖q S‖ := by linarith [norm_nonneg (q S₀)]
          nlinarith
        have hsub : Set.Ici S₁ ⊆ Set.Ici S₀ := Set.Ici_subset_Ici.mpr
          (le_trans (by linarith) (le_max_left (S₀ + 1) (S₀ + (2 * ‖q S₀‖ + 2) / ‖deriv q S₀‖)))
        have hc_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici S₁) volume :=
          Integrable.mono' (hl2.mono_set hsub) measurable_const.aestronglyMeasurable
            ((ae_restrict_mem measurableSet_Ici).mono fun S hS => by
              rw [Real.norm_eq_abs, abs_one]; exact hlow S hS)
        have hfin := (integrableOn_const_iff).mp hc_int
        simp [Real.volume_Ici] at hfin
      have hq0 : q S₀ = 0 := by
        by_contra hne
        have hpos : 0 < ‖q S₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
        have hc_int : IntegrableOn (fun _ : ℝ => ‖q S₀‖ ^ 2) (Set.Ici S₀) volume :=
          hl2.congr_fun (fun S hS => by simp [hlin S hS, hd0]) measurableSet_Ici
        have hfin := (integrableOn_const_iff).mp hc_int
        simp [Real.volume_Ici] at hfin; exact hne hfin
      intro S hS; simp [hlin S hS, hd0, hq0]
  ·
    intro hα
    let γ : ℝ := Real.sqrt α
    have hγ : 0 < γ := Real.sqrt_pos.mpr hα
    let μ : ℂ := (γ : ℂ)
    have hμ2 : μ ^ 2 = (α : ℂ) := by
      dsimp only [μ]; rw [← Complex.ofReal_pow, Real.sq_sqrt hα.le]
    have hμ_ne : (2 : ℂ) * μ ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne')
    let A : ℂ := (deriv q S₀ + μ * q S₀) / (2 * μ)
    let B : ℂ := (μ * q S₀ - deriv q S₀) / (2 * μ)
    have hform : ∀ S ≥ S₀, q S = A * Complex.exp (((γ * (S - S₀) : ℝ) : ℂ)) +
        B * Complex.exp (-((γ * (S - S₀) : ℝ) : ℂ)) := fun S hS => by
      have hp := first_int μ hμ2 S hS
      have hm := first_int (-μ) (by rw [neg_sq, hμ2]) S hS
      have h1 : μ * ((S - S₀ : ℝ) : ℂ) = ((γ * (S - S₀) : ℝ) : ℂ) := by simp [μ]
      have h2 : -μ * ((S - S₀ : ℝ) : ℂ) = -((γ * (S - S₀) : ℝ) : ℂ) := by simp [μ]
      rw [h1] at hp; rw [h2] at hm
      apply mul_left_cancel₀ hμ_ne
      have lhs : (2 : ℂ) * μ * q S = (deriv q S + μ * q S) - (deriv q S + -μ * q S) := by ring
      rw [lhs, hp, hm]
      have hμ0 : μ ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
      dsimp only [A, B]; field_simp [hμ0]; ring
    have hA0 : A = 0 := by
      by_contra hne
      have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hne
      obtain ⟨S₁, hS₁⟩ : ∃ S₁ ≥ S₀, ∀ S ≥ S₁, (‖A‖ / 2) ^ 2 ≤ ‖q S‖ ^ 2 := by
        let R := max 0 (Real.log ((2 * ‖B‖ + 1) / ‖A‖) / γ)
        refine ⟨S₀ + R, by linarith [le_max_left 0 (Real.log ((2 * ‖B‖ + 1) / ‖A‖) / γ)],
          fun S hS => ?_⟩
        have hS0 : S₀ ≤ S := by linarith [le_max_left 0 (Real.log ((2 * ‖B‖ + 1) / ‖A‖) / γ)]
        have ht_nn : 0 ≤ γ * (S - S₀) := mul_nonneg hγ.le (sub_nonneg.mpr hS0)
        have he_ge1 : (1 : ℝ) ≤ Real.exp (γ * (S - S₀)) := Real.one_le_exp ht_nn
        have he_le1 : Real.exp (-(γ * (S - S₀))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hbig : 2 * ‖B‖ ≤ ‖A‖ * Real.exp (γ * (S - S₀)) := by
          have hlog : Real.log ((2 * ‖B‖ + 1) / ‖A‖) ≤ γ * (S - S₀) := by
            have : Real.log ((2 * ‖B‖ + 1) / ‖A‖) / γ ≤ S - S₀ := by
              linarith [le_max_right 0 (Real.log ((2 * ‖B‖ + 1) / ‖A‖) / γ)]
            rw [div_le_iff₀ hγ] at this; linarith
          have hpos2 : 0 < (2 * ‖B‖ + 1) / ‖A‖ := by positivity
          have := (Real.log_le_iff_le_exp hpos2).mp hlog
          rw [div_le_iff₀ hApos] at this; linarith [mul_comm (Real.exp (γ * (S - S₀))) ‖A‖]
        have htri : ‖A‖ * Real.exp (γ * (S - S₀)) - ‖B‖ * Real.exp (-(γ * (S - S₀))) ≤ ‖q S‖ := by
          rw [hform S hS0]
          have := norm_sub_norm_le (A * Complex.exp (((γ * (S - S₀) : ℝ) : ℂ)))
            (-(B * Complex.exp (-((γ * (S - S₀) : ℝ) : ℂ))))
          have h' : ‖A * Complex.exp (((γ * (S - S₀) : ℝ) : ℂ))‖ -
              ‖B * Complex.exp (-((γ * (S - S₀) : ℝ) : ℂ))‖ ≤
              ‖A * Complex.exp (((γ * (S - S₀) : ℝ) : ℂ)) +
                B * Complex.exp (-((γ * (S - S₀) : ℝ) : ℂ))‖ := by
            simpa [sub_eq_add_neg] using this
          simpa only [norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.neg_re] using h'
        have h1 : ‖A‖ / 2 ≤ ‖q S‖ := by
          have : ‖B‖ * Real.exp (-(γ * (S - S₀))) ≤ ‖B‖ := mul_le_of_le_one_right (norm_nonneg B) he_le1
          have : ‖A‖ ≤ ‖A‖ * Real.exp (γ * (S - S₀)) := le_mul_of_one_le_right hApos.le he_ge1
          linarith
        nlinarith [half_pos hApos]
      rcases hS₁ with ⟨hS₁0, hlow⟩
      have hc_int : IntegrableOn (fun _ : ℝ => (‖A‖ / 2) ^ 2) (Set.Ici S₁) volume :=
        (hl2.mono_set (Set.Ici_subset_Ici.mpr hS₁0)).mono' measurable_const.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ici).mono fun S hS => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hlow S hS)
      have hfin := (integrableOn_const_iff).mp hc_int
      simp [Real.volume_Ici] at hfin; exact hne hfin
    have hB : B = q S₀ := by
      have := hform S₀ le_rfl; simpa [hA0] using this.symm
    intro S hS; simp [hform S hS, hA0, hB, γ]

private noncomputable def besselPoly (κ r : ℝ) : ℝ :=
  let a := 2 * κ ^ 2
  1 + a * r ^ 2 / 4 + a ^ 2 * r ^ 4 / 64 + a ^ 3 * r ^ 6 / 2304

private noncomputable def besselPoly' (κ r : ℝ) : ℝ :=
  let a := 2 * κ ^ 2
  a * r / 2 + a ^ 2 * r ^ 3 / 16 + a ^ 3 * r ^ 5 / 384

private lemma besselPoly_hasDerivAt (κ r : ℝ) :
    HasDerivAt (besselPoly κ) (besselPoly' κ r) r := by
  dsimp only [besselPoly, besselPoly']
  exact ((((hasDerivAt_const r (1 : ℝ)).add
    (((hasDerivAt_pow 2 r).const_mul (2 * κ ^ 2)).div_const 4)).add
    (((hasDerivAt_pow 4 r).const_mul ((2 * κ ^ 2) ^ 2)).div_const 64)).add
    (((hasDerivAt_pow 6 r).const_mul ((2 * κ ^ 2) ^ 3)).div_const 2304)).congr_deriv (by ring)

private lemma besselPoly_subsol (κ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s => s * besselPoly' κ s)
      (2 * κ ^ 2 * r * (1 + (2 * κ ^ 2) * r ^ 2 / 4 + (2 * κ ^ 2) ^ 2 * r ^ 4 / 64)) r ∧
    2 * κ ^ 2 * r * (1 + (2 * κ ^ 2) * r ^ 2 / 4 + (2 * κ ^ 2) ^ 2 * r ^ 4 / 64) ≤
      2 * κ ^ 2 * r * besselPoly κ r := by
  refine ⟨?_, ?_⟩
  · have hfn : (fun s : ℝ => s * besselPoly' κ s) = fun s =>
        (2 * κ ^ 2) * s ^ 2 / 2 + (2 * κ ^ 2) ^ 2 * s ^ 4 / 16 + (2 * κ ^ 2) ^ 3 * s ^ 6 / 384 := by
      ext s; dsimp only [besselPoly']; ring
    rw [hfn]
    exact (((((hasDerivAt_pow 2 r).const_mul (2 * κ ^ 2)).div_const 2).add
      (((hasDerivAt_pow 4 r).const_mul ((2 * κ ^ 2) ^ 2)).div_const 16)).add
      (((hasDerivAt_pow 6 r).const_mul ((2 * κ ^ 2) ^ 3)).div_const 384)).congr_deriv (by ring)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [besselPoly]
    have : 0 ≤ (2 * κ ^ 2) ^ 3 * r ^ 6 / 2304 := by positivity
    linarith

private lemma schrodinger_pointwise_bound {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ 3 w)
    {V : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hpde : ∀ q : ℝ × ℝ, (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ 1 →
      deriv (fun s => deriv (fun s' => w (s', q.2)) s) q.1 +
      deriv (fun s => deriv (fun s' => w (q.1, s')) s) q.2 = (V q : ℂ) * w q)
    (hV : ∀ q : ℝ × ℝ, (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ 1 → κ ^ 2 ≤ V q) :
    ‖w p‖ ^ 2 ≤ (15000 / κ ^ 6) *
      ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ‖w (p.1 + s.1, p.2 + s.2)‖ ^ 2 := by
  let u : ℝ × ℝ → ℝ := fun q => (w q).re ^ 2 + (w q).im ^ 2
  have hu_eq : ∀ q, u q = ‖w q‖ ^ 2 := fun q => by
    dsimp only [u]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : ContDiff ℝ 3 (fun q => (w q).re) := Complex.reCLM.contDiff.comp hw
  have him : ContDiff ℝ 3 (fun q => (w q).im) := Complex.imCLM.contDiff.comp hw
  have hu_cd : ContDiff ℝ 3 u := (hre.pow 2).add (him.pow 2)
  have hu_lap : ∀ q : ℝ × ℝ, (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ 1 →
      2 * κ ^ 2 * u q ≤
        deriv (fun s => deriv (fun s' => u (s', q.2)) s) q.1 +
        deriv (fun s => deriv (fun s' => u (q.1, s')) s) q.2 := by
    intro q hq
    have sq2 : ∀ {g : ℝ → ℝ}, ContDiff ℝ 2 g → ∀ t : ℝ,
        deriv (fun s => deriv (fun s' => g s' ^ 2) s) t =
          2 * (deriv g t ^ 2 + g t * deriv (deriv g) t) := fun {g} hg t => by
      have hd1 : ∀ s, HasDerivAt (fun s' => g s' ^ 2) (2 * g s * deriv g s) s := fun s =>
        ((hg.differentiable (by norm_num) s).hasDerivAt.pow 2).congr_deriv (by ring)
      have he1 : (fun s => deriv (fun s' => g s' ^ 2) s) = fun s => 2 * g s * deriv g s :=
        funext fun s => (hd1 s).deriv
      rw [he1]
      have hgd : HasDerivAt g (deriv g t) t := (hg.differentiable (by norm_num) t).hasDerivAt
      have hgdd : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
        ((contDiff_one_deriv hg).differentiable one_ne_zero t).hasDerivAt
      have h2g : HasDerivAt (fun s => 2 * g s) (2 * deriv g t) t := hgd.const_mul 2
      have hpr := (h2g.mul hgdd).deriv
      change deriv (fun s => 2 * g s * deriv g s) t = _ at hpr
      rw [hpr]; ring
    have sum2 : ∀ {a b : ℝ → ℝ}, ContDiff ℝ 2 a → ContDiff ℝ 2 b → ∀ t : ℝ,
        deriv (fun s => deriv (fun s' => a s' ^ 2 + b s' ^ 2) s) t =
          2 * (deriv a t ^ 2 + a t * deriv (deriv a) t) +
          2 * (deriv b t ^ 2 + b t * deriv (deriv b) t) := fun {a} {b} ha hb t => by
      have hda : ContDiff ℝ 2 (fun s => a s ^ 2) := ha.pow 2
      have hdb : ContDiff ℝ 2 (fun s => b s ^ 2) := hb.pow 2
      have he : (fun s => deriv (fun s' => a s' ^ 2 + b s' ^ 2) s) =
          fun s => deriv (fun s' => a s' ^ 2) s + deriv (fun s' => b s' ^ 2) s := funext fun s =>
        ((hda.differentiable (by norm_num) s).hasDerivAt.add
         (hdb.differentiable (by norm_num) s).hasDerivAt).deriv
      have had := (((contDiff_one_deriv hda).differentiable one_ne_zero t).hasDerivAt.add
        ((contDiff_one_deriv hdb).differentiable one_ne_zero t).hasDerivAt).deriv
      change deriv (fun s => deriv (fun s' => a s' ^ 2) s + deriv (fun s' => b s' ^ 2) s) t = _ at had
      rw [he, had, sq2 ha t, sq2 hb t]
    have hc1 : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 φ → ContDiff ℝ 2 (fun s => φ (s, q.2)) :=
      fun hφ => (hφ.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hc2 : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 3 φ → ContDiff ℝ 2 (fun s => φ (q.1, s)) :=
      fun hφ => (hφ.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    rw [sum2 (hc1 hre) (hc1 him) q.1, sum2 (hc2 hre) (hc2 him) q.2]
    have hre_deriv : ∀ {f : ℝ → ℂ}, ContDiff ℝ 2 f → ∀ t : ℝ,
        (deriv (deriv f) t).re = deriv (deriv (fun s => (f s).re)) t ∧
        (deriv (deriv f) t).im = deriv (deriv (fun s => (f s).im)) t := fun {f} hf t => by
      have h1 : deriv (fun s => (f s).re) = fun s => (deriv f s).re := funext fun s =>
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          (hf.differentiable (by norm_num) s).hasDerivAt).deriv)
      have h2 : deriv (fun s => (f s).im) = fun s => (deriv f s).im := funext fun s =>
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
          (hf.differentiable (by norm_num) s).hasDerivAt).deriv)
      have hdf : Differentiable ℝ (deriv f) :=
        (contDiff_one_deriv hf).differentiable one_ne_zero
      rw [h1, h2]
      exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hdf t).hasDerivAt).deriv.symm,
             (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hdf t).hasDerivAt).deriv.symm⟩
    have hw1 : ContDiff ℝ 2 (fun s => w (s, q.2)) :=
      (hw.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hw2 : ContDiff ℝ 2 (fun s => w (q.1, s)) :=
      (hw.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hp_re := congrArg Complex.re (hpde q hq)
    have hp_im := congrArg Complex.im (hpde q hq)
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      ] at hp_re hp_im
    rw [(hre_deriv hw1 q.1).1, (hre_deriv hw2 q.2).1] at hp_re
    rw [(hre_deriv hw1 q.1).2, (hre_deriv hw2 q.2).2] at hp_im
    have hVq := hV q hq
    have hu_nn : 0 ≤ u q := by dsimp only [u]; positivity
    have hmul : κ ^ 2 * u q ≤ V q * u q := mul_le_mul_of_nonneg_right hVq hu_nn
    change 2 * κ ^ 2 * ((w q).re ^ 2 + (w q).im ^ 2) ≤ _
    dsimp only [u] at hmul
    set rx := deriv (deriv (fun s => (w (s, q.2)).re)) q.1
    set ry := deriv (deriv (fun s => (w (q.1, s)).re)) q.2
    set ix := deriv (deriv (fun s => (w (s, q.2)).im)) q.1
    set iy := deriv (deriv (fun s => (w (q.1, s)).im)) q.2
    have hre_eq : rx + ry = V q * (w q).re := hp_re
    have him_eq : ix + iy = V q * (w q).im := hp_im
    have hlin : (w q).re * rx + (w q).re * ry + ((w q).im * ix + (w q).im * iy) =
        V q * ((w q).re ^ 2 + (w q).im ^ 2) := by
      linear_combination (w q).re * hre_eq + (w q).im * him_eq
    change 2 * κ ^ 2 * ((w q).re ^ 2 + (w q).im ^ 2) ≤
      (2 * (deriv (fun s => (w (s, q.2)).re) q.1 ^ 2 + (w q).re * rx) +
       2 * (deriv (fun s => (w (s, q.2)).im) q.1 ^ 2 + (w q).im * ix)) +
      (2 * (deriv (fun s => (w (q.1, s)).re) q.2 ^ 2 + (w q).re * ry) +
       2 * (deriv (fun s => (w (q.1, s)).im) q.2 ^ 2 + (w q).im * iy))
    nlinarith [hlin, hmul,
               sq_nonneg (deriv (fun s => (w (s, q.2)).re) q.1),
               sq_nonneg (deriv (fun s => (w (s, q.2)).im) q.1),
               sq_nonneg (deriv (fun s => (w (q.1, s)).re) q.2),
               sq_nonneg (deriv (fun s => (w (q.1, s)).im) q.2)]
  let Φ : ℝ → ℝ → ℝ × ℝ := fun r θ => (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ)
  let G : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), u (Φ r θ)
  let ux : ℝ × ℝ → ℝ := fun q => deriv (fun s => u (s, q.2)) q.1
  let uy : ℝ × ℝ → ℝ := fun q => deriv (fun s => u (q.1, s)) q.2
  let uxx : ℝ × ℝ → ℝ := fun q => deriv (fun s => ux (s, q.2)) q.1
  let uxy : ℝ × ℝ → ℝ := fun q => deriv (fun s => ux (q.1, s)) q.2
  let uyx : ℝ × ℝ → ℝ := fun q => deriv (fun s => uy (s, q.2)) q.1
  let uyy : ℝ × ℝ → ℝ := fun q => deriv (fun s => uy (q.1, s)) q.2
  have pderiv1 : ∀ {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (q : ℝ × ℝ),
      fderiv ℝ g q = (deriv (fun s => g (s, q.2)) q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun s => g (q.1, s)) q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro g hg q; apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    have hd := (hg.differentiable one_ne_zero q).hasFDerivAt
    have h1 : deriv (fun s => g (s, q.2)) q.1 = fderiv ℝ g q (1, 0) :=
      (hd.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    have h2 : deriv (fun s => g (q.1, s)) q.2 = fderiv ℝ g q (0, 1) :=
      (hd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul]; simp [h1, h2, mul_comm]
  have hux_cd : ContDiff ℝ 2 ux := by
    have : ux = fun q => fderiv ℝ u q (1, 0) := funext fun q =>
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (s, q.2)) q.1 (hu_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp
      (hu_cd.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
  have huy_cd : ContDiff ℝ 2 uy := by
    have : uy = fun q => fderiv ℝ u q (0, 1) := funext fun q =>
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2 (hu_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp
      (hu_cd.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
  have huxy_eq : ∀ q, uyx q = uxy q := fun q => by
    have hsym := (hu_cd.contDiffAt.of_le (by norm_num) : ContDiffAt ℝ 2 u q).isSymmSndFDerivAt (by simp)
    let ev1 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
    let ev2 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
    have hd := ((hu_cd.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).differentiable (by norm_num) q).hasFDerivAt
    have h1 : uxy q = fderiv ℝ (fderiv ℝ u) q (0, 1) (1, 0) := by
      have hfn : (fun s => ux (q.1, s)) = fun s => ev1 (fderiv ℝ u (q.1, s)) := funext fun s =>
        (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, s)) q.1
          (hu_cd.differentiable (by norm_num) (q.1, s)).hasFDerivAt
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 s))).deriv
      dsimp only [uxy]; rw [hfn]
      exact (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2
        (ev1.hasFDerivAt.comp q hd)
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    have h2 : uyx q = fderiv ℝ (fderiv ℝ u) q (1, 0) (0, 1) := by
      have hfn : (fun s => uy (s, q.2)) = fun s => ev2 (fderiv ℝ u (s, q.2)) := funext fun s =>
        (HasFDerivAt.comp_hasDerivAt (f := fun t => (s, t)) q.2
          (hu_cd.differentiable (by norm_num) (s, q.2)).hasFDerivAt
          ((hasDerivAt_const q.2 s).prodMk (hasDerivAt_id q.2))).deriv
      dsimp only [uyx]; rw [hfn]
      exact (HasFDerivAt.comp_hasDerivAt (f := fun s => (s, q.2)) q.1
        (ev2.hasFDerivAt.comp q hd)
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [h1, h2]; exact hsym (1, 0) (0, 1)
  have chain2 : ∀ {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ},
      HasDerivAt γ v t →
      HasDerivAt (fun s => g (γ s))
        (deriv (fun s => g (s, (γ t).2)) (γ t).1 * v.1 +
         deriv (fun s => g ((γ t).1, s)) (γ t).2 * v.2) t := by
    intro g hg γ v t hγ
    have hd := (hg.differentiable one_ne_zero (γ t)).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt t hd hγ).congr_deriv (by
      rw [pderiv1 hg (γ t)]; simp [mul_comm])
  let g1 : ℝ → ℝ → ℝ := fun r θ => ux (Φ r θ) * Real.cos θ + uy (Φ r θ) * Real.sin θ
  have huxx_cont : Continuous uxx := by
    have : uxx = fun q => fderiv ℝ ux q (1, 0) := funext fun q =>
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (s, q.2)) q.1 (hux_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
    rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp
      ((hux_cd.of_le (by norm_num) : ContDiff ℝ 1 ux).continuous_fderiv one_ne_zero)
  have huxy_cont : Continuous uxy := by
    have : uxy = fun q => fderiv ℝ ux q (0, 1) := funext fun q =>
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2 (hux_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp
      ((hux_cd.of_le (by norm_num) : ContDiff ℝ 1 ux).continuous_fderiv one_ne_zero)
  have huyy_cont : Continuous uyy := by
    have : uyy = fun q => fderiv ℝ uy q (0, 1) := funext fun q =>
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2 (huy_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    rw [this]; exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.comp
      ((huy_cd.of_le (by norm_num) : ContDiff ℝ 1 uy).continuous_fderiv one_ne_zero)
  have hΦ_cont : Continuous (Function.uncurry Φ) :=
    (continuous_const.add (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).prodMk
      (continuous_const.add (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))
  have leibniz : ∀ (K K' : ℝ → ℝ → ℝ),
      Continuous (Function.uncurry K) → Continuous (Function.uncurry K') →
      (∀ r θ, HasDerivAt (fun s => K s θ) (K' r θ) r) →
      ∀ r₀ : ℝ, HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), K r θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), K' r₀ θ) r₀ := by
    intro K K' hKc hK'c hd r₀
    let box : Set (ℝ × ℝ) := Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc 0 (2 * Real.pi)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := Function.uncurry K') hK'c.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun _ => B) (Metric.ball_mem_nhds r₀ zero_lt_one)
      (Filter.Eventually.of_forall fun r =>
        (hKc.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable)
      ((hKc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (hK'c.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun θ hθ r hr => by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
        have hrb : r ∈ Set.Icc (r₀ - 1) (r₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr; exact ⟨by linarith, by linarith⟩
        exact hB (r, θ) ⟨hrb, hθ.1.le, hθ.2⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ r _ => hd r θ)).2
  let G' : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), g1 r θ
  have hG_deriv : ∀ r : ℝ, HasDerivAt G (G' r) r :=
    leibniz (fun r θ => u (Φ r θ)) g1 (hu_cd.continuous.comp hΦ_cont)
      (((hux_cd.continuous.comp hΦ_cont).mul (Real.continuous_cos.comp continuous_snd)).add
       ((huy_cd.continuous.comp hΦ_cont).mul (Real.continuous_sin.comp continuous_snd)))
      (fun r θ => by
        have hΦd : HasDerivAt (fun s => Φ s θ) (Real.cos θ, Real.sin θ) r :=
          ((((hasDerivAt_id r).mul_const (Real.cos θ)).const_add p.1).prodMk
           (((hasDerivAt_id r).mul_const (Real.sin θ)).const_add p.2)).congr_deriv (by simp)
        exact chain2 (hu_cd.of_le (by norm_num)) hΦd)
  have hrG'_deriv : ∀ r : ℝ, HasDerivAt (fun s => s * G' s)
      (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (uxx (Φ r θ) + uyy (Φ r θ))) r := by
    intro r
    let g2 : ℝ → ℝ → ℝ := fun s θ =>
      (uxx (Φ s θ) * Real.cos θ + uxy (Φ s θ) * Real.sin θ) * Real.cos θ +
      (uyx (Φ s θ) * Real.cos θ + uyy (Φ s θ) * Real.sin θ) * Real.sin θ
    have hg1_d : HasDerivAt G' (∫ θ in (0 : ℝ)..(2 * Real.pi), g2 r θ) r :=
      leibniz g1 g2
        (((hux_cd.continuous.comp hΦ_cont).mul (Real.continuous_cos.comp continuous_snd)).add
         ((huy_cd.continuous.comp hΦ_cont).mul (Real.continuous_sin.comp continuous_snd)))
        (((((huxx_cont.comp hΦ_cont).mul (Real.continuous_cos.comp continuous_snd)).add
           ((huxy_cont.comp hΦ_cont).mul (Real.continuous_sin.comp continuous_snd))).mul
           (Real.continuous_cos.comp continuous_snd)).add
         (((((show Continuous uyx from (funext huxy_eq) ▸ huxy_cont).comp hΦ_cont).mul
            (Real.continuous_cos.comp continuous_snd)).add
           ((huyy_cont.comp hΦ_cont).mul (Real.continuous_sin.comp continuous_snd))).mul
           (Real.continuous_sin.comp continuous_snd)))
        (fun s θ => by
          have hΦd : HasDerivAt (fun t => Φ t θ) (Real.cos θ, Real.sin θ) s :=
            ((((hasDerivAt_id s).mul_const (Real.cos θ)).const_add p.1).prodMk
             (((hasDerivAt_id s).mul_const (Real.sin θ)).const_add p.2)).congr_deriv (by simp)
          exact ((chain2 (hux_cd.of_le (by norm_num)) hΦd).mul_const (Real.cos θ)).add
            ((chain2 (huy_cd.of_le (by norm_num)) hΦd).mul_const (Real.sin θ))) r
    have hprod : HasDerivAt (fun s => s * G' s)
        (G' r + r * ∫ θ in (0 : ℝ)..(2 * Real.pi), g2 r θ) r :=
      ((hasDerivAt_id r).mul hg1_d).congr_deriv (by simp)
    let hθ : ℝ → ℝ := fun θ => -ux (Φ r θ) * Real.sin θ + uy (Φ r θ) * Real.cos θ
    let hθ' : ℝ → ℝ := fun θ => r * (uxx (Φ r θ) + uyy (Φ r θ)) - (g1 r θ + r * g2 r θ)
    have hh_d : ∀ θ : ℝ, HasDerivAt hθ (hθ' θ) θ := fun θ => by
      have hΦθ : HasDerivAt (fun t => Φ r t) (-r * Real.sin θ, r * Real.cos θ) θ :=
        ((((Real.hasDerivAt_cos θ).const_mul r).const_add p.1).prodMk
          (((Real.hasDerivAt_sin θ).const_mul r).const_add p.2)).congr_deriv
          (by ext <;> (simp; try ring))
      have hd1 := ((chain2 (hux_cd.of_le (by norm_num)) hΦθ).neg.mul (Real.hasDerivAt_sin θ)).add
        ((chain2 (huy_cd.of_le (by norm_num)) hΦθ).mul (Real.hasDerivAt_cos θ))
      refine hd1.congr_deriv ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      have hsym : deriv (fun s => uy (s, (Φ r θ).2)) (Φ r θ).1 = uxy (Φ r θ) := huxy_eq (Φ r θ)
      change _ = r * (uxx (Φ r θ) + uyy (Φ r θ)) -
          (ux (Φ r θ) * Real.cos θ + uy (Φ r θ) * Real.sin θ +
            r * ((uxx (Φ r θ) * Real.cos θ + uxy (Φ r θ) * Real.sin θ) * Real.cos θ +
                 (uyx (Φ r θ) * Real.cos θ + uyy (Φ r θ) * Real.sin θ) * Real.sin θ))
      change _ = _ - (_ + r * (_ + (deriv (fun s => uy (s, (Φ r θ).2)) (Φ r θ).1 * _ + _) * _))
      dsimp only [uxx, uxy, uyy] at hsym ⊢
      rw [hsym]
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [hsc]
      set A := deriv (fun s => ux (s, (Φ r θ).2)) (Φ r θ).1
      set B := deriv (fun s => ux ((Φ r θ).1, s)) (Φ r θ).2
      set C := deriv (fun s => uy ((Φ r θ).1, s)) (Φ r θ).2
      change -(A * (-r * Real.sin θ) + B * (r * Real.cos θ)) * Real.sin θ +
          (-ux (Φ r θ)) * Real.cos θ +
          ((B * (-r * Real.sin θ) + C * (r * Real.cos θ)) * Real.cos θ +
            uy (Φ r θ) * (-Real.sin θ)) = _
      linear_combination r * (A + C) * h1
    have hint_hθ' : ∫ θ in (0 : ℝ)..(2 * Real.pi), hθ' θ = 0 := by
      have hc : Continuous hθ' := by
        have hΦr : Continuous (fun θ => Φ r θ) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
        have hc1 : Continuous (fun θ => g1 r θ) :=
          ((hux_cd.continuous.comp hΦr).mul Real.continuous_cos).add
            ((huy_cd.continuous.comp hΦr).mul Real.continuous_sin)
        have hc2 : Continuous (fun θ => g2 r θ) :=
          ((((huxx_cont.comp hΦr).mul Real.continuous_cos).add
            ((huxy_cont.comp hΦr).mul Real.continuous_sin)).mul Real.continuous_cos).add
          (((((show Continuous uyx from (funext huxy_eq) ▸ huxy_cont).comp hΦr).mul
              Real.continuous_cos).add
            ((huyy_cont.comp hΦr).mul Real.continuous_sin)).mul Real.continuous_sin)
        exact (continuous_const.mul ((huxx_cont.comp hΦr).add (huyy_cont.comp hΦr))).sub
          (hc1.add (continuous_const.mul hc2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hh_d θ)
        (hc.intervalIntegrable _ _)]
      have hΦper : Φ r (2 * Real.pi) = Φ r 0 := by simp [Φ]
      simp [hθ, hΦper]
    have hΦr : Continuous (fun θ => Φ r θ) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
    have hi_lap : IntervalIntegrable (fun θ => uxx (Φ r θ) + uyy (Φ r θ)) volume 0 (2 * Real.pi) :=
      ((huxx_cont.comp hΦr).add (huyy_cont.comp hΦr)).intervalIntegrable _ _
    have hi_g1 : IntervalIntegrable (fun θ => g1 r θ) volume 0 (2 * Real.pi) :=
      (((hux_cd.continuous.comp hΦr).mul Real.continuous_cos).add
       ((huy_cd.continuous.comp hΦr).mul Real.continuous_sin)).intervalIntegrable _ _
    have hi_g2 : IntervalIntegrable (fun θ => g2 r θ) volume 0 (2 * Real.pi) :=
      (((((huxx_cont.comp hΦr).mul Real.continuous_cos).add
         ((huxy_cont.comp hΦr).mul Real.continuous_sin)).mul Real.continuous_cos).add
       (((((show Continuous uyx from (funext huxy_eq) ▸ huxy_cont).comp hΦr).mul
           Real.continuous_cos).add
         ((huyy_cont.comp hΦr).mul Real.continuous_sin)).mul Real.continuous_sin)).intervalIntegrable _ _
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), hθ' θ =
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), (uxx (Φ r θ) + uyy (Φ r θ))) -
        (G' r + r * ∫ θ in (0 : ℝ)..(2 * Real.pi), g2 r θ) := by
      dsimp only [hθ', G']
      rw [intervalIntegral.integral_sub (hi_lap.const_mul r) (hi_g1.add (hi_g2.const_mul r)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_g1 (hi_g2.const_mul r),
        intervalIntegral.integral_const_mul]
    have heq_val : G' r + r * (∫ θ in (0 : ℝ)..(2 * Real.pi), g2 r θ) =
        r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (uxx (Φ r θ) + uyy (Φ r θ)) := by
      linarith [hint_hθ', hsplit]
    rwa [← heq_val]
  let H := besselPoly κ
  let H' := besselPoly' κ
  have hH_pos : ∀ {r : ℝ}, 0 ≤ r → 0 < H r := fun {r} hr => by dsimp only [H, besselPoly]; positivity
  have hG_nn : ∀ r : ℝ, 0 ≤ G r := fun r =>
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => by dsimp only [u]; positivity
  let W : ℝ → ℝ := fun r => (r * G' r) * H r - G r * (r * H' r)
  have hW_mono : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ W r := by
    have hWd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∃ w' : ℝ, 0 ≤ w' ∧ HasDerivAt W w' r := by
      rintro r ⟨hr0, hr1⟩
      rcases besselPoly_subsol κ hr0 with ⟨hrH', hrH'_le⟩
      have hd := ((hrG'_deriv r).mul (besselPoly_hasDerivAt κ r)).sub ((hG_deriv r).mul hrH')
      refine ⟨_, ?_, hd⟩
      have hlap_ge : 2 * κ ^ 2 * G r ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (uxx (Φ r θ) + uyy (Φ r θ)) := by
        have hΦr : Continuous (fun θ => Φ r θ) := hΦ_cont.comp (continuous_const.prodMk continuous_id)
        dsimp only [G]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (((hu_cd.continuous.comp hΦr).intervalIntegrable _ _).const_mul _)
          (((huxx_cont.comp hΦr).add (huyy_cont.comp hΦr)).intervalIntegrable _ _)
          fun θ _ => hu_lap (Φ r θ) ?_
        dsimp only [Φ]
        have : (p.1 + r * Real.cos θ - p.1) ^ 2 + (p.2 + r * Real.sin θ - p.2) ^ 2 = r ^ 2 := by
          linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
        rw [this]; nlinarith
      have h1 : 2 * κ ^ 2 * r * G r * H r ≤
          (r * ∫ θ in (0 : ℝ)..(2 * Real.pi), (uxx (Φ r θ) + uyy (Φ r θ))) * H r := by
        have : 2 * κ ^ 2 * r * G r = r * (2 * κ ^ 2 * G r) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlap_ge hr0) (hH_pos hr0).le
      have h2 : G r * (2 * κ ^ 2 * r *
          (1 + 2 * κ ^ 2 * r ^ 2 / 4 + (2 * κ ^ 2) ^ 2 * r ^ 4 / 64)) ≤
          G r * (2 * κ ^ 2 * r * H r) :=
        mul_le_mul_of_nonneg_left hrH'_le (hG_nn r)
      linarith
    intro r hr
    have h0 : W 0 = 0 := by simp [W]
    rw [← h0]
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx => by rcases hWd x hx with ⟨_, _, hd⟩; exact hd.continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rcases hWd x ⟨hx.1.le, hx.2.le⟩ with ⟨_, _, hd⟩; exact hd.differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; rcases hWd x ⟨hx.1.le, hx.2.le⟩ with ⟨w', hw', hd⟩; rwa [hd.deriv])
      ⟨le_rfl, zero_le_one⟩ hr hr.1
  have hGH : ∀ r ∈ Set.Icc (0 : ℝ) 1, 2 * Real.pi * ‖w p‖ ^ 2 * H r ≤ G r := by
    have hq_mono : MonotoneOn (fun r => G r / H r) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · intro r hr
        exact ((hG_deriv r).continuousAt.div (besselPoly_hasDerivAt κ r).continuousAt
          (hH_pos hr.1).ne').continuousWithinAt
      · intro r hr; rw [interior_Icc] at hr
        exact ((hG_deriv r).div (besselPoly_hasDerivAt κ r) (hH_pos hr.1.le).ne').differentiableAt.differentiableWithinAt
      · intro r hr; rw [interior_Icc] at hr
        have hqd : HasDerivAt (fun s => G s / H s)
            ((G' r * H r - G r * H' r) / H r ^ 2) r :=
          (hG_deriv r).div (besselPoly_hasDerivAt κ r) (hH_pos hr.1.le).ne'
        rw [hqd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hWr := hW_mono r ⟨hr.1.le, hr.2.le⟩
        have : r * (G' r * H r - G r * H' r) = W r := by dsimp only [W]; ring
        exact nonneg_of_mul_nonneg_right (this.symm ▸ hWr) hr.1
    intro r hr
    have hle := hq_mono ⟨le_rfl, zero_le_one⟩ hr hr.1
    have hG0 : G 0 = 2 * Real.pi * ‖w p‖ ^ 2 := by simp [G, Φ, hu_eq]
    have hH0 : H 0 = 1 := by simp [H, besselPoly]
    change G 0 / H 0 ≤ G r / H r at hle
    rw [hG0, hH0, div_one, le_div_iff₀ (hH_pos hr.1)] at hle
    exact hle
  have hH_half : ∀ r ∈ Set.Icc ((1 : ℝ) / 2) 1, κ ^ 6 / 18432 ≤ H r := by
    rintro r ⟨hr1, _⟩
    dsimp only [H, besselPoly]
    have hr6 : ((1 : ℝ) / 2) ^ 6 ≤ r ^ 6 := pow_le_pow_left₀ (by norm_num) hr1 6
    have hterm : κ ^ 6 / 18432 ≤ (2 * κ ^ 2) ^ 3 * r ^ 6 / 2304 := by
      have h8 : (2 * κ ^ 2) ^ 3 = 8 * κ ^ 6 := by ring
      rw [h8]
      have hκ6 : 0 ≤ κ ^ 6 := by positivity
      have := mul_le_mul_of_nonneg_left hr6 hκ6
      linarith
    have h12 : 0 ≤ 1 + 2 * κ ^ 2 * r ^ 2 / 4 + (2 * κ ^ 2) ^ 2 * r ^ 4 / 64 := by positivity
    linarith
  have hpolar_le : ∫ r in Set.Ioc ((1 : ℝ) / 2) 1, r * G r ≤
      ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, u (p.1 + s.1, p.2 + s.2) := by
    let Pmap : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)
    let ann : Set (ℝ × ℝ) := Set.Ioc ((1 : ℝ) / 2) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
    have hann_m : MeasurableSet ann := measurableSet_Ioc.prod measurableSet_Ioo
    have hinj : Set.InjOn Pmap ann := by
      rintro ⟨r₁, θ₁⟩ ⟨hr₁, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨hr₂, hθ₂⟩ he
      have h1 : r₁ * Real.cos θ₁ = r₂ * Real.cos θ₂ := congrArg Prod.fst he
      have h2 : r₁ * Real.sin θ₁ = r₂ * Real.sin θ₂ := congrArg Prod.snd he
      have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
        calc r₁ ^ 2 = (r₁ * Real.cos θ₁) ^ 2 + (r₁ * Real.sin θ₁) ^ 2 := by
              linear_combination -r₁ ^ 2 * Real.sin_sq_add_cos_sq θ₁
          _ = (r₂ * Real.cos θ₂) ^ 2 + (r₂ * Real.sin θ₂) ^ 2 := by rw [h1, h2]
          _ = r₂ ^ 2 := by linear_combination r₂ ^ 2 * Real.sin_sq_add_cos_sq θ₂
      have hr_eq : r₁ = r₂ := by nlinarith [hr₁.1, hr₂.1]
      subst hr_eq
      have hce : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        have hc : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ (by linarith [hr₁.1]) h1
        have hs : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ (by linarith [hr₁.1]) h2
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
      rcases Complex.exp_eq_exp_iff_exists_int.mp hce with ⟨n, hn⟩
      have hθ_eq : θ₁ = θ₂ + n * (2 * Real.pi) := by
        have := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
          zero_add] at this
        have h2p : (2 * (n : ℝ) * Real.pi) = n * (2 * Real.pi) := by ring
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have hn0 : n = 0 := by
        have hlt1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ₁.2, hθ₂.1]
        have hlt2 : (-1 : ℝ) * (2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
        have h1' : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hlt1
        have h2' : (-1 : ℝ) < n := (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hlt2
        have hi1 : n < 1 := by exact_mod_cast h1'
        have hi2 : (-1 : ℤ) < n := by exact_mod_cast h2'
        omega
      ext; · rfl
      · simp [hθ_eq, hn0]
    have hsub_sq : Pmap '' ann ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      rintro _ ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hcb := Real.abs_cos_le_one θ
      have hsb := Real.abs_sin_le_one θ
      refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
      · rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_one₀ hr.2 (abs_nonneg _) hcb
      · rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_one₀ hr.2 (abs_nonneg _) hsb
    let J : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun q =>
      (Real.cos q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(q.1 * Real.sin q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (Real.sin q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hPJ : ∀ q ∈ ann, HasFDerivWithinAt Pmap (J q) ann q := fun q _ => by
      have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1 * Real.cos x.2)
          (Real.cos q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-(q.1 * Real.sin q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((Real.hasDerivAt_cos q.2).comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
        have heq : (ContinuousLinearMap.fst ℝ ℝ ℝ q) • (-Real.sin q.2) •
              ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.cos q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ =
            Real.cos q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (-(q.1 * Real.sin q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
        exact heq ▸ hd
      have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.1 * Real.sin x.2)
          (Real.sin q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul
          ((Real.hasDerivAt_sin q.2).comp_hasFDerivAt q (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
        have heq : (ContinuousLinearMap.fst ℝ ℝ ℝ q) • Real.cos q.2 •
              ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.sin q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ =
            Real.sin q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (q.1 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; simp; ring
        exact heq ▸ hd
      exact (h1.prodMk h2).hasFDerivWithinAt
    have hdetJ : ∀ q ∈ ann, |(J q).det| = q.1 := fun q hq => by
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun x i => if i = 0 then x.1 else x.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun x => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun c x => by ext i; fin_cases i <;> simp }
      change |LinearMap.det (J q).toLinearMap| = q.1
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have hval : LinearMap.toMatrix b b (J q).toLinearMap 0 0 *
            LinearMap.toMatrix b b (J q).toLinearMap 1 1 -
          LinearMap.toMatrix b b (J q).toLinearMap 0 1 *
            LinearMap.toMatrix b b (J q).toLinearMap 1 0 = q.1 := by
        have hb0 : b 0 = (1, 0) := by simp [b, Module.Basis.coe_ofEquivFun]
        have hb1 : b 1 = (0, 1) := by simp [b, Module.Basis.coe_ofEquivFun]
        simp only [LinearMap.toMatrix_apply, hb0, hb1]
        simp only [ContinuousLinearMap.coe_coe]
        have h00 : (b.repr ((J q) (1, 0))) 0 = Real.cos q.2 := by simp [b, J]
        have h11 : (b.repr ((J q) (0, 1))) 1 = q.1 * Real.cos q.2 := by simp [b, J]
        have h01 : (b.repr ((J q) (0, 1))) 0 = -(q.1 * Real.sin q.2) := by simp [b, J]
        have h10 : (b.repr ((J q) (1, 0))) 1 = Real.sin q.2 := by simp [b, J]
        rw [h00, h11, h01, h10]
        linear_combination q.1 * Real.sin_sq_add_cos_sq q.2
      rw [hval, abs_of_pos (by linarith [hq.1.1])]
    let u0 : ℝ × ℝ → ℝ := fun s => u (p.1 + s.1, p.2 + s.2)
    have hu0_cont : Continuous u0 :=
      hu_cd.continuous.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd))
    have hu0_nn : ∀ s, 0 ≤ u0 s := fun s => by dsimp only [u0, u]; positivity
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hann_m hPJ hinj u0
    have hsq_int : IntegrableOn u0 (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) volume :=
      hu0_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hle1 : ∫ s in Pmap '' ann, u0 s ≤
        ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, u0 s :=
      setIntegral_mono_set hsq_int (ae_of_all _ hu0_nn) hsub_sq.eventuallyLE
    rw [hchg] at hle1
    have hcongr : ∫ q in ann, |(J q).det| • u0 (Pmap q) =
        ∫ q in ann, q.1 * u (Φ q.1 q.2) :=
      setIntegral_congr_fun hann_m fun q hq => by simp [hdetJ q hq, u0, Pmap, Φ]
    rw [hcongr] at hle1
    have hfub : ∫ q in ann, q.1 * u (Φ q.1 q.2) = ∫ r in Set.Ioc ((1 : ℝ) / 2) 1, r * G r := by
      have hint_ann : IntegrableOn (fun q : ℝ × ℝ => q.1 * u (Φ q.1 q.2)) ann volume :=
        (continuous_fst.mul (hu_cd.continuous.comp hΦ_cont)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self)
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_ann]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rwa [hfub] at hle1
  have hlow_r : (3 * Real.pi / 4) * (κ ^ 6 / 18432) * ‖w p‖ ^ 2 ≤
      ∫ r in Set.Ioc ((1 : ℝ) / 2) 1, r * G r := by
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun r => (hG_deriv r).continuousAt
    have hpt : ∀ r ∈ Set.Ioc ((1 : ℝ) / 2) 1,
        (2 * Real.pi * (κ ^ 6 / 18432) * ‖w p‖ ^ 2) * r ≤ r * G r := fun r hr => by
      have h1 := hGH r ⟨by linarith [hr.1], hr.2⟩
      have h2 := hH_half r ⟨hr.1.le, hr.2⟩
      have h3 : 2 * Real.pi * ‖w p‖ ^ 2 * (κ ^ 6 / 18432) ≤ G r :=
        le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
      have hr0 : 0 ≤ r := by linarith [hr.1]
      calc (2 * Real.pi * (κ ^ 6 / 18432) * ‖w p‖ ^ 2) * r
          = r * (2 * Real.pi * ‖w p‖ ^ 2 * (κ ^ 6 / 18432)) := by ring
        _ ≤ r * G r := mul_le_mul_of_nonneg_left h3 hr0
    have hint_lhs : ∫ r in Set.Ioc ((1 : ℝ) / 2) 1,
        (2 * Real.pi * (κ ^ 6 / 18432) * ‖w p‖ ^ 2) * r =
        (3 * Real.pi / 4) * (κ ^ 6 / 18432) * ‖w p‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [← hint_lhs]
    exact setIntegral_mono_on
      ((continuous_const.mul continuous_id).integrableOn_Ioc)
      ((continuous_id.mul hG_cont).integrableOn_Ioc)
      measurableSet_Ioc hpt
  have hcomb := le_trans hlow_r hpolar_le
  simp only [hu_eq] at hcomb
  set I := ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ‖w (p.1 + s.1, p.2 + s.2)‖ ^ 2
  have hI_nn : 0 ≤ I := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun _ _ => sq_nonneg _
  have hκ6 : 0 < κ ^ 6 := pow_pos hκ 6
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hcoeff : (1 : ℝ) / 15000 ≤ (3 * Real.pi / 4) / 18432 := by linarith
  have h1 : (κ ^ 6 / 15000) * ‖w p‖ ^ 2 ≤ I := by
    have : (κ ^ 6 / 15000) * ‖w p‖ ^ 2 ≤ (3 * Real.pi / 4) * (κ ^ 6 / 18432) * ‖w p‖ ^ 2 := by
      have ha : κ ^ 6 / 15000 ≤ (3 * Real.pi / 4) * (κ ^ 6 / 18432) := by
        have := mul_le_mul_of_nonneg_left hcoeff hκ6.le; linarith
      exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ6]
  linarith

private lemma fourier_1d_hasSum {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hper : ∀ t, g (t + 1) = g t) :
    let c : ℤ → ℂ := fun k =>
      ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
    Summable (fun k : ℤ => ‖c k‖) ∧
      ∀ t : ℝ, HasSum (fun k : ℤ =>
        c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) (g t) := by
  have hfper : Function.Periodic g (1 : ℝ) := hper
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    { toFun := hfper.lift
      continuous_toFun := continuous_coinduced_dom.mpr hg.continuous }
  let c : ℤ → ℂ := fun k =>
    ∫ t in (0 : ℝ)..1, g t * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
  have hfc : ∀ k : ℤ, fourierCoeff G k = c k := fun k => by
    have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    rw [fourierCoeff_eq_intervalIntegral G k 0, zero_add, one_div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    change fourier (-k) (t : AddCircle (1 : ℝ)) • g t = _
    rw [fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  have hg'_per : ∀ t, deriv g (t + 1) = deriv g t := fun t => by
    have h1 : HasDerivAt (fun s => g (s + 1)) (deriv g (t + 1)) t :=
      (hg.differentiable (by norm_num) (t + 1)).hasDerivAt.comp_add_const t 1
    have hfn : (fun s => g (s + 1)) = g := funext hper
    rw [hfn] at h1
    exact h1.unique (hg.differentiable (by norm_num) t).hasDerivAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (contDiff_zero_deriv2 hg).continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hck_bd : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ M / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2) := fun k hk => by
    let α : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
    have hα_ne : α ≠ 0 := by
      dsimp only [α]; apply neg_ne_zero.mpr
      exact mul_ne_zero (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
    have hexp_per : Complex.exp (α * (1 : ℂ)) = Complex.exp (α * (0 : ℂ)) := by
      have : α * (1 : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [α]; push_cast; ring
      rw [this, mul_zero, Complex.exp_zero, Complex.exp_int_mul_two_pi_mul_I]
    have ibp : ∀ (φ : ℝ → ℂ), ContDiff ℝ 1 φ → φ 1 = φ 0 →
        ∫ t in (0 : ℝ)..1, φ t * Complex.exp (α * (t : ℂ)) =
          -(α⁻¹) * ∫ t in (0 : ℝ)..1, deriv φ t * Complex.exp (α * (t : ℂ)) := by
      intro φ hφ hφp
      have hprod : ∀ t : ℝ, HasDerivAt (fun s => φ s * Complex.exp (α * (s : ℂ)))
          (deriv φ t * Complex.exp (α * (t : ℂ)) + α * (φ t * Complex.exp (α * (t : ℂ)))) t := by
        intro t
        have hlin : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t :=
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α).congr_deriv (by simp)
        have he : HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)))
            (Complex.exp (α * (t : ℂ)) * α) t := hlin.cexp
        exact ((hφ.differentiable one_ne_zero t).hasDerivAt.mul he).congr_deriv (by ring)
      have hc1 : IntervalIntegrable (fun t => deriv φ t * Complex.exp (α * (t : ℂ))) volume 0 1 :=
        ((hφ.continuous_deriv le_rfl).mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun t => φ t * Complex.exp (α * (t : ℂ))) volume 0 1 :=
        (hφ.continuous.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t)
        (hc1.add (hc2.const_mul α))
      have hend : φ 1 * Complex.exp (α * (1 : ℝ)) - φ 0 * Complex.exp (α * (0 : ℝ)) = 0 := by
        push_cast; rw [hφp, hexp_per, sub_self]
      rw [hend, intervalIntegral.integral_add hc1 (hc2.const_mul α),
        intervalIntegral.integral_const_mul] at hftc
      have : α * (∫ t in (0 : ℝ)..1, φ t * Complex.exp (α * (t : ℂ))) =
          -(∫ t in (0 : ℝ)..1, deriv φ t * Complex.exp (α * (t : ℂ))) :=
        eq_neg_of_add_eq_zero_right hftc
      calc ∫ t in (0 : ℝ)..1, φ t * Complex.exp (α * (t : ℂ))
          = α⁻¹ * (α * ∫ t in (0 : ℝ)..1, φ t * Complex.exp (α * (t : ℂ))) := by
              rw [inv_mul_cancel_left₀ hα_ne]
        _ = -(α⁻¹) * ∫ t in (0 : ℝ)..1, deriv φ t * Complex.exp (α * (t : ℂ)) := by
              rw [this]; ring
    have hceq : c k = (α ^ 2)⁻¹ *
        ∫ t in (0 : ℝ)..1, deriv (deriv g) t * Complex.exp (α * (t : ℂ)) := by
      have hc0 : c k = ∫ t in (0 : ℝ)..1, g t * Complex.exp (α * (t : ℂ)) :=
        intervalIntegral.integral_congr fun t _ => by dsimp only [α]; congr 2; ring
      rw [hc0, ibp g (hg.of_le (by norm_num)) (by simpa using hper 0),
        ibp (deriv g) (contDiff_one_deriv hg) (by simpa using hg'_per 0)]
      field_simp [hα_ne]
    rw [hceq, norm_mul, norm_inv, norm_pow]
    have hα_norm : ‖α‖ = 2 * Real.pi * |(k : ℝ)| := by
      dsimp only [α]
      rw [norm_neg, norm_mul, norm_mul, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg Real.two_pi_pos.le, Complex.norm_I, mul_one,
        ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hint_bd : ‖∫ t in (0 : ℝ)..1, deriv (deriv g) t * Complex.exp (α * (t : ℂ))‖ ≤ M := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := M) (f := fun t => deriv (deriv g) t * Complex.exp (α * (t : ℂ))) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have he1 : ‖Complex.exp (α * (t : ℂ))‖ = 1 := by
          have : α * (t : ℂ) = (-(2 * Real.pi * (k : ℝ) * t) : ℝ) * Complex.I := by
            dsimp only [α]; push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, he1, mul_one]
        exact hM t ⟨ht.1.le, ht.2⟩
      simpa using hbd
    rw [hα_norm, mul_pow, sq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hint_bd (by positivity)
  have hsum_norm : Summable (fun k : ℤ => ‖c k‖) := by
    have hdom : Summable (fun k : ℤ => if k = 0 then ‖c 0‖ else M / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2)) := by
      have hbase : Summable (fun k : ℤ => (M / (2 * Real.pi) ^ 2) * ((k : ℝ) ^ 2)⁻¹) :=
        (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _ |> fun h => by
          simpa [one_div] using h
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (hbase.add (hasSum_ite_eq (0 : ℤ) ‖c 0‖).summable)
      by_cases hk : k = 0
      · subst hk; simp
      · change _ ≤ (M / (2 * Real.pi) ^ 2) * ((k : ℝ) ^ 2)⁻¹ + if k = 0 then ‖c 0‖ else 0
        rw [if_neg hk, if_neg hk, add_zero]; ring_nf; exact le_rfl
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by by_cases hk : k = 0 <;> [simp [hk]; simp [hk, hck_bd k hk]]) hdom
  have hsum_fc : Summable (fourierCoeff G) :=
    Summable.of_norm (by simpa only [hfc] using hsum_norm)
  refine ⟨hsum_norm, fun t => ?_⟩
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hpt := (ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable hsum_fc)
    (t : AddCircle (1 : ℝ)))
  change HasSum (fun k : ℤ => fourierCoeff G k • fourier k (t : AddCircle (1 : ℝ))) (g t) at hpt
  refine hpt.congr_fun fun k => ?_
  rw [hfc k, fourier_coe_apply, smul_eq_mul]
  congr 2; push_cast; ring

private lemma fourier_2d_osc_le {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 3 g)
    (hp1 : ∀ s₁ s₂, g (s₁ + 1, s₂) = g (s₁, s₂))
    (hp2 : ∀ s₁ s₂, g (s₁, s₂ + 1) = g (s₁, s₂))
    {B : ℤ × ℤ → ℝ} (hB_sum : Summable B) (hB_nn : ∀ p, 0 ≤ B p)
    (hB : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      ‖∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        g (s₁, s₂) * Complex.exp (-(2 * Real.pi * Complex.I *
          ((p.1 : ℂ) * (s₁ : ℂ) + (p.2 : ℂ) * (s₂ : ℂ))))‖ ≤ B p)
    (θ₁ θ₂ : ℝ) :
    ‖g (θ₁, θ₂) - ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)‖ ≤ ∑' p : ℤ × ℤ, B p := by
  let e1 : ℤ → ℝ → ℂ := fun k t => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  have he1_norm : ∀ k t, ‖e1 k t‖ = 1 := fun k t => by
    dsimp only [e1]
    have : 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) = ((2 * Real.pi * k * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  let c2 : ℤ × ℤ → ℂ := fun p =>
    ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      g (s₁, s₂) * Complex.exp (-(2 * Real.pi * Complex.I *
        ((p.1 : ℂ) * (s₁ : ℂ) + (p.2 : ℂ) * (s₂ : ℂ))))
  let a : ℤ → ℝ → ℂ := fun m s₂ => ∫ s₁ in (0 : ℝ)..1, g (s₁, s₂) * e1 (-m) s₁
  have h1d := fourier_1d_hasSum ((hg.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
    (fun s₁ => hp1 s₁ θ₂)
  have h1d_hs : HasSum (fun m : ℤ => a m θ₂ * e1 m θ₁) (g (θ₁, θ₂)) := by
    refine (h1d.2 θ₁).congr_fun fun m => ?_
    dsimp only [a, e1]; congr 1
    refine intervalIntegral.integral_congr fun s₁ _ => ?_
    dsimp only [Function.comp, id]; congr 2; push_cast; ring
  have ha_sum : ∀ m : ℤ, HasSum (fun n : ℤ => c2 (m, n) * e1 n θ₂) (a m θ₂) := fun m => by
    have ha_cd : ContDiff ℝ 2 (a m) := by
      let gy : ℝ × ℝ → ℂ := fun q => deriv (fun s => g (q.1, s)) q.2
      let gyy : ℝ × ℝ → ℂ := fun q => deriv (fun s => gy (q.1, s)) q.2
      have hgy_cd : ContDiff ℝ 2 gy := by
        have : gy = fun q => fderiv ℝ g q (0, 1) := funext fun q =>
          (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2 (hg.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
        rw [this]; exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ).contDiff.comp
          (hg.fderiv_right (m := (2 : ℕ∞)) (by norm_num))
      have hgyy_cont : Continuous gyy := by
        have : gyy = fun q => fderiv ℝ gy q (0, 1) := funext fun q =>
          (HasFDerivAt.comp_hasDerivAt (f := fun s => (q.1, s)) q.2 (hgy_cd.differentiable (by norm_num) q).hasFDerivAt ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
        rw [this]; exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ)) : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ).continuous.comp
          ((hgy_cd.of_le (by norm_num) : ContDiff ℝ 1 gy).continuous_fderiv one_ne_zero)
      have he_cont : Continuous (e1 (-m)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have leib : ∀ (K K' : ℝ × ℝ → ℂ), Continuous K → Continuous K' →
          (∀ s₁ s₂, HasDerivAt (fun s => K (s₁, s)) (K' (s₁, s₂)) s₂) →
          ∀ s₂, HasDerivAt (fun s => ∫ s₁ in (0 : ℝ)..1, K (s₁, s) * e1 (-m) s₁)
            (∫ s₁ in (0 : ℝ)..1, K' (s₁, s₂) * e1 (-m) s₁) s₂ := by
        intro K K' hKc hK'c hd s₂
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (s₂ - 1) (s₂ + 1)) hK'c.continuousOn
        exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (bound := fun _ => M) (Metric.ball_mem_nhds s₂ zero_lt_one)
          (Filter.Eventually.of_forall fun s =>
            ((hKc.comp (continuous_id.prodMk continuous_const)).mul he_cont).stronglyMeasurable.aestronglyMeasurable)
          (((hKc.comp (continuous_id.prodMk continuous_const)).mul he_cont).intervalIntegrable _ _)
          (((hK'c.comp (continuous_id.prodMk continuous_const)).mul he_cont).stronglyMeasurable.aestronglyMeasurable)
          (ae_of_all _ fun s₁ hs₁ s hs => by
            rw [Set.uIoc_of_le zero_le_one] at hs₁
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
            rw [norm_mul, he1_norm, mul_one]
            exact hM (s₁, s) ⟨⟨hs₁.1.le, hs₁.2⟩, by linarith, by linarith⟩)
          intervalIntegrable_const
          (ae_of_all _ fun s₁ _ s _ => (hd s₁ s).mul_const _)).2
      have hd1 := leib g gy hg.continuous hgy_cd.continuous
        (fun s₁ s₂ => (HasFDerivAt.comp_hasDerivAt (f := fun s => (s₁, s)) s₂ (hg.differentiable (by norm_num) (s₁, s₂)).hasFDerivAt ((hasDerivAt_const s₂ s₁).prodMk (hasDerivAt_id s₂))).congr_deriv (HasFDerivAt.comp_hasDerivAt (f := fun s => (s₁, s)) s₂ (hg.differentiable (by norm_num) (s₁, s₂)).hasFDerivAt ((hasDerivAt_const s₂ s₁).prodMk (hasDerivAt_id s₂))).deriv.symm)
      have hd2 := leib gy gyy hgy_cd.continuous hgyy_cont
        (fun s₁ s₂ => (HasFDerivAt.comp_hasDerivAt (f := fun s => (s₁, s)) s₂ (hgy_cd.differentiable (by norm_num) (s₁, s₂)).hasFDerivAt ((hasDerivAt_const s₂ s₁).prodMk (hasDerivAt_id s₂))).congr_deriv (HasFDerivAt.comp_hasDerivAt (f := fun s => (s₁, s)) s₂ (hgy_cd.differentiable (by norm_num) (s₁, s₂)).hasFDerivAt ((hasDerivAt_const s₂ s₁).prodMk (hasDerivAt_id s₂))).deriv.symm)
      have hda_eq : deriv (a m) = fun s₂ => ∫ s₁ in (0 : ℝ)..1, gy (s₁, s₂) * e1 (-m) s₁ :=
        funext fun s₂ => (hd1 s₂).deriv
      have hd2_cont : Continuous (fun s₂ => ∫ s₁ in (0 : ℝ)..1, gyy (s₁, s₂) * e1 (-m) s₁) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun s₂ s₁ => gyy (s₁, s₂) * e1 (-m) s₁)
          ((hgyy_cont.comp (continuous_snd.prodMk continuous_fst)).mul
            (he_cont.comp continuous_snd)) 0 1
      refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun s₂ => (hd1 s₂).differentiableAt, by simp, ?_⟩
      rw [hda_eq]
      exact contDiff_one_iff_deriv.mpr ⟨fun s₂ => (hd2 s₂).differentiableAt,
        (show deriv _ = _ from funext fun s₂ => (hd2 s₂).deriv) ▸ hd2_cont⟩
    have ha_per : ∀ s₂, a m (s₂ + 1) = a m s₂ := fun s₂ => by simp [a, hp2]
    have h2d := (fourier_1d_hasSum ha_cd ha_per).2 θ₂
    convert h2d using 2 with n
    congr 1
    dsimp only [c2, a, e1]
    have hswap : ∫ s₂ in (0 : ℝ)..1, (∫ s₁ in (0 : ℝ)..1,
          g (s₁, s₂) * Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (s₁ : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ))) =
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
          g (s₁, s₂) * Complex.exp (-(2 * Real.pi * Complex.I *
            ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ)))) := by
      have hmul_in : ∀ s₂ : ℝ, (∫ s₁ in (0 : ℝ)..1,
            g (s₁, s₂) * Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (s₁ : ℂ))) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ))) =
          ∫ s₁ in (0 : ℝ)..1, g (s₁, s₂) * Complex.exp (-(2 * Real.pi * Complex.I *
            ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ)))) := fun s₂ => by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s₁ _ => ?_
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      simp_rw [hmul_in]
      let F2 : ℝ × ℝ → ℂ := fun q => g q * Complex.exp (-(2 * Real.pi * Complex.I *
        ((m : ℂ) * (q.1 : ℂ) + (n : ℂ) * (q.2 : ℂ))))
      have hF2c : Continuous F2 := hg.continuous.mul (Complex.continuous_exp.comp
        ((continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).neg))
      have hF2i : IntegrableOn F2 (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) :=
        (Measure.volume_eq_prod ℝ ℝ ▸
          (hF2c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
      simp only [intervalIntegral.integral_of_le zero_le_one]
      have hF2i' : Integrable (Function.uncurry fun s₂ s₁ : ℝ => F2 (s₁, s₂))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]; exact hF2i.swap
      exact integral_integral_swap hF2i'
    exact hswap.symm
  let B0 : ℤ × ℤ → ℝ := fun p => if p = (0, 0) then 0 else B p
  have hB0_sum : Summable B0 := Summable.of_nonneg_of_le
    (fun p => by dsimp only [B0]; split_ifs <;> [exact le_rfl; exact hB_nn p])
    (fun p => by dsimp only [B0]; split_ifs <;> [exact hB_nn p; exact le_rfl]) hB_sum
  have hterm_le : ∀ p : ℤ × ℤ,
      ‖(if p = (0, 0) then 0 else c2 p * e1 p.2 θ₂ * e1 p.1 θ₁)‖ ≤ B0 p := fun p => by
    dsimp only [B0]
    by_cases hp : p = (0, 0)
    · simp [hp]
    · simp only [if_neg hp, norm_mul, he1_norm, mul_one]; exact hB p hp
  have h2d_sum : Summable (fun p : ℤ × ℤ =>
      if p = (0, 0) then (0 : ℂ) else c2 p * e1 p.2 θ₂ * e1 p.1 θ₁) :=
    Summable.of_norm_bounded hB0_sum hterm_le
  have hrow : ∀ m : ℤ, HasSum (fun n : ℤ =>
      if (m, n) = ((0 : ℤ), (0 : ℤ)) then (0 : ℂ) else c2 (m, n) * e1 n θ₂ * e1 m θ₁)
      (a m θ₂ * e1 m θ₁ - if m = 0 then c2 (0, 0) else 0) := fun m => by
    have hmul := (ha_sum m).mul_right (e1 m θ₁)
    by_cases hm : m = 0
    · subst hm
      have hsingle := hasSum_ite_eq (0 : ℤ) (c2 (0, 0))
      have hsub := hmul.sub hsingle
      simp only [if_true]
      refine hsub.congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [e1]
      · have hne0 : ((0 : ℤ), n) ≠ (0, 0) := fun h => hn (congrArg Prod.snd h)
        simp [hn, hne0]
    · simp only [if_neg hm, sub_zero]
      refine hmul.congr_fun fun n => ?_
      have hne0 : (m, n) ≠ (0, 0) := fun h => hm (congrArg Prod.fst h)
      simp [hne0]
  have hcol : HasSum (fun m : ℤ => a m θ₂ * e1 m θ₁ - if m = 0 then c2 (0, 0) else 0)
      (g (θ₁, θ₂) - c2 (0, 0)) := by
    simpa using h1d_hs.sub (hasSum_ite_eq (0 : ℤ) (c2 (0, 0)))
  have htot : ∑' p : ℤ × ℤ,
      (if p = (0, 0) then (0 : ℂ) else c2 p * e1 p.2 θ₂ * e1 p.1 θ₁) =
      g (θ₁, θ₂) - c2 (0, 0) := by
    rw [h2d_sum.tsum_prod' fun m => (hrow m).summable]
    simp_rw [(hrow _).tsum_eq]
    exact hcol.tsum_eq
  have hc00 : c2 (0, 0) = ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂) := by
    simp [c2]
  rw [← hc00, ← htot]
  calc ‖∑' p : ℤ × ℤ, (if p = (0, 0) then (0 : ℂ) else c2 p * e1 p.2 θ₂ * e1 p.1 θ₁)‖
      ≤ ∑' p : ℤ × ℤ, ‖if p = (0, 0) then (0 : ℂ) else c2 p * e1 p.2 θ₂ * e1 p.1 θ₁‖ :=
        norm_tsum_le_tsum_norm h2d_sum.norm
    _ ≤ ∑' p : ℤ × ℤ, B0 p := h2d_sum.norm.tsum_le_tsum hterm_le hB0_sum
    _ ≤ ∑' p : ℤ × ℤ, B p := hB0_sum.tsum_le_tsum
        (fun p => by dsimp only [B0]; split_ifs <;> [exact hB_nn p; exact le_rfl]) hB_sum

end Mo259311PDE

namespace Mo259311Red

open scoped NumberField
open MeasureTheory

private lemma exists_int_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K] (x : K) :
    ∃ (m : ℤ), m ≠ 0 ∧ ∃ β : 𝓞 K, (m : K) * x = (β : K) := by
  let b := NumberField.RingOfIntegers.basis K
  classical
  have hsp : ∃ c : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℚ,
      x = ∑ i, (c i : K) * ((b i : 𝓞 K) : K) := by
    have hli : LinearIndependent ℚ (fun i => ((b i : 𝓞 K) : K)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let D : ℕ := ∏ i, (g i).den
      have hD : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (g i).den_nz)
      have hnum : ∀ i, ∃ n : ℤ, (D : ℚ) * g i = n := fun i => by
        refine ⟨(g i).num * ((∏ j ∈ Finset.univ.erase i, (g j).den : ℕ) : ℤ), ?_⟩
        have hprod : D = (g i).den * ∏ j ∈ Finset.univ.erase i, (g j).den :=
          (Finset.mul_prod_erase Finset.univ (fun j => (g j).den) (Finset.mem_univ i)).symm
        rw [hprod]; push_cast
        have := Rat.mul_den_eq_num (g i)
        linear_combination (∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ)) * this
      choose n hn using hnum
      have hO : ∑ i, n i • b i = 0 := by
        apply Subtype.ext
        have h0 : ∑ i, (g i : K) * ((b i : 𝓞 K) : K) = 0 := by
          simpa [Algebra.smul_def] using hg
        have h1 : ((D : ℚ) : K) * ∑ i, (g i : K) * ((b i : 𝓞 K) : K) = 0 := by
          rw [h0, mul_zero]
        rw [Finset.mul_sum] at h1
        change ((∑ i, n i • b i : 𝓞 K) : K) = 0
        push_cast; rw [← h1]; refine Finset.sum_congr rfl fun i _ => ?_
        have hni : ((D : ℚ) : K) * (g i : K) = (n i : K) := by exact_mod_cast hn i
        rw [← mul_assoc, hni]; simp [zsmul_eq_mul]
      have hall := Fintype.linearIndependent_iff.mp b.linearIndependent n hO
      intro i; exact mul_left_cancel₀ hD (by simp [hn i, hall i])
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Module.finrank ℚ K := by
      have h := NumberField.RingOfIntegers.rank K
      rwa [Module.finrank_eq_card_basis b] at h
    let bK : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℚ K :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    refine ⟨fun i => bK.repr x i, ?_⟩
    have := (bK.sum_repr x).symm
    simpa [bK, Algebra.smul_def] using this
  rcases hsp with ⟨c, hcx⟩
  let D : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
  have hnum : ∀ i, ∃ n : ℤ, ((D : ℤ) : ℚ) * c i = n := fun i => by
    refine ⟨(c i).num * ((∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) : ℤ), ?_⟩
    have hprod : D = (c i).den * ∏ j ∈ Finset.univ.erase i, (c j).den :=
      (Finset.mul_prod_erase Finset.univ (fun j => (c j).den) (Finset.mem_univ i)).symm
    rw [hprod]; push_cast
    linear_combination (∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ)) * Rat.mul_den_eq_num (c i)
  choose n hn using hnum
  refine ⟨(D : ℤ), Int.natCast_ne_zero.mpr hD_pos.ne', ∑ i, n i • b i, ?_⟩
  rw [hcx, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hni : (D : K) * (c i : K) = (n i : K) := by exact_mod_cast hn i
  rw [← mul_assoc, hni]; simp [zsmul_eq_mul]

private lemma exists_pos_pow_mem_of_finiteIndex {G : Type*} [Group G]
    (Γ : Subgroup G) [Γ.FiniteIndex] :
    ∃ M : ℕ, 0 < M ∧ ∀ g : G, g ^ M ∈ Γ := by
  let N := Γ.normalCore
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  refine ⟨Fintype.card (G ⧸ N), Fintype.card_pos, fun g => ?_⟩
  have h1 : ((g ^ Fintype.card (G ⧸ N) : G) : G ⧸ N) = 1 := by
    change ((g : G ⧸ N) ^ Fintype.card (G ⧸ N)) = 1; exact pow_card_eq_one
  exact Γ.normalCore_le ((QuotientGroup.eq_one_iff _).mp h1)

private lemma real_quad_basics (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂) :
    (∀ α : 𝓞 K, ∃ n : ℤ, σ₁ (α : K) * σ₂ (α : K) = (n : ℝ)) ∧
    (∀ α : 𝓞 K, α ≠ 0 → (1 : ℝ) ≤ |σ₁ (α : K) * σ₂ (α : K)|) ∧
    (∃ η : (𝓞 K)ˣ, 1 < σ₁ (η : K) ∧ σ₁ (η : K) * σ₂ (η : K) = 1) ∧
    (∀ e₁ e₂ : K, LinearIndependent ℚ ![e₁, e₂] →
      σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂ ≠ 0) := by
  have hint_norm : ∀ α : 𝓞 K, ∃ n : ℤ, σ₁ (α : K) * σ₂ (α : K) = (n : ℝ) := by
    intro α
    have hintZ : IsIntegral ℤ (α : K) := α.2
    let pZ := minpoly ℤ (α : K)
    have hmonZ : pZ.Monic := minpoly.monic hintZ
    have hpQ : minpoly ℚ (α : K) = pZ.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hintZ
    have hdvd : (minpoly ℚ (α : K)).natDegree ∣ 2 := by
      let F := IntermediateField.adjoin ℚ {(α : K)}
      have hmul := Module.finrank_mul_finrank ℚ F K
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (α : K)), hdeg] at hmul
      exact ⟨Module.finrank F K, hmul.symm⟩
    have hpos : 0 < (minpoly ℚ (α : K)).natDegree :=
      minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (α : K))
    have hdeg_cases : pZ.natDegree = 1 ∨ pZ.natDegree = 2 := by
      have heq : (minpoly ℚ (α : K)).natDegree = pZ.natDegree := by
        rw [hpQ]; exact hmonZ.natDegree_map (algebraMap ℤ ℚ)
      rw [heq] at hdvd hpos
      have hle : pZ.natDegree ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hroot : ∀ σ : K →+* ℝ, Polynomial.aeval (σ (α : K)) pZ = 0 := fun σ => by
      have h0 : Polynomial.aeval (α : K) pZ = 0 := minpoly.aeval ℤ (α : K)
      have := congrArg σ h0
      rw [map_zero] at this
      rw [← this, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rcases hdeg_cases with hd1 | hd2
    ·
      have hpZ_eq : pZ = Polynomial.X + Polynomial.C (pZ.coeff 0) := by
        have h1' : pZ.coeff 1 = 1 := by rw [← hd1]; exact hmonZ.leadingCoeff
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le]
        rw [h1', map_one, one_mul]
      have hr1 := hroot σ₁; have hr2 := hroot σ₂
      rw [hpZ_eq] at hr1 hr2
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one] at hr1 hr2
      refine ⟨pZ.coeff 0 ^ 2, ?_⟩
      have e1 : σ₁ (α : K) = -(pZ.coeff 0 : ℝ) := eq_neg_of_add_eq_zero_left (by simpa [Algebra.smul_def] using hr1)
      have e2 : σ₂ (α : K) = -(pZ.coeff 0 : ℝ) := eq_neg_of_add_eq_zero_left (by simpa [Algebra.smul_def] using hr2)
      rw [e1, e2]; push_cast; ring
    ·
      have hne_α : σ₁ (α : K) ≠ σ₂ (α : K) := by
        intro heq
        let F := IntermediateField.adjoin ℚ {(α : K)}
        have hF_fin : Module.finrank ℚ F = 2 := by
          rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (α : K)),
            hpQ, hmonZ.natDegree_map]; exact hd2
        have hF_top : F.toSubalgebra.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hF_fin.trans hdeg.symm)
        apply hne; ext x
        have hx : x ∈ Algebra.adjoin ℚ ({(α : K)} : Set K) := by
          have hmem : x ∈ F.toSubalgebra :=
            show x ∈ F.toSubalgebra.toSubmodule from hF_top.symm ▸ trivial
          rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsIntegral.isIntegral (α : K)).isAlgebraic] at hmem
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
        rcases hx with ⟨q, rfl⟩
        change σ₁ (Polynomial.aeval (α : K) q) = σ₂ (Polynomial.aeval (α : K) q)
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [heq]
      let pR : Polynomial ℝ := pZ.map (Int.castRingHom ℝ)
      have hmonR : pR.Monic := hmonZ.map _
      have hdegR : pR.natDegree = 2 := (hmonZ.natDegree_map _).trans hd2
      have hr1 : pR.IsRoot (σ₁ (α : K)) := by
        simpa [pR, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hroot σ₁
      have hr2 : pR.IsRoot (σ₂ (α : K)) := by
        simpa [pR, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hroot σ₂
      have hdvd1 : Polynomial.X - Polynomial.C (σ₁ (α : K)) ∣ pR := Polynomial.dvd_iff_isRoot.mpr hr1
      rcases hdvd1 with ⟨q, hq⟩
      have hqr2 : q.IsRoot (σ₂ (α : K)) := by
        have := hr2; rw [hq] at this
        simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] at this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne_α.symm)
      rcases Polynomial.dvd_iff_isRoot.mpr hqr2 with ⟨r, hr⟩
      have hfac : pR = (Polynomial.X - Polynomial.C (σ₁ (α : K))) *
          (Polynomial.X - Polynomial.C (σ₂ (α : K))) * r := by rw [hq, hr, mul_assoc]
      have hr_ne : r ≠ 0 := fun h => by simp [h] at hfac; exact hmonR.ne_zero hfac
      have hr_deg : r.natDegree = 0 := by
        have h12 : ((Polynomial.X - Polynomial.C (σ₁ (α : K))) *
            (Polynomial.X - Polynomial.C (σ₂ (α : K)))).Monic :=
          (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
        have hd := congrArg Polynomial.natDegree hfac
        rw [hdegR, Polynomial.natDegree_mul h12.ne_zero hr_ne,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hd
        omega
      have hr_eq1 : r = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
        have hlc := congrArg Polynomial.leadingCoeff hfac
        rw [hmonR.leadingCoeff, Polynomial.leadingCoeff_mul,
          ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).leadingCoeff, one_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hr_deg, Polynomial.leadingCoeff_C] at hlc
        rw [← hlc, map_one]
      rw [hr_eq1, mul_one] at hfac
      have hc0 := congrArg (fun P => Polynomial.eval 0 P) hfac
      simp only [pR, Polynomial.eval_map, Polynomial.eval₂_at_zero, eq_intCast,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub, neg_mul_neg] at hc0
      exact ⟨pZ.coeff 0, hc0.symm⟩
  have hnorm_ge1 : ∀ α : 𝓞 K, α ≠ 0 → (1 : ℝ) ≤ |σ₁ (α : K) * σ₂ (α : K)| := fun α hα => by
    rcases hint_norm α with ⟨n, hn⟩
    have hαK : (α : K) ≠ 0 := fun h => hα (Subtype.ext h)
    have hprod_ne : σ₁ (α : K) * σ₂ (α : K) ≠ 0 :=
      mul_ne_zero ((map_ne_zero σ₁).mpr hαK) ((map_ne_zero σ₂).mpr hαK)
    have hn_ne : n ≠ 0 := fun h => hprod_ne (by simp [hn, h])
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne
    rw [hn, ← Int.cast_abs]; exact_mod_cast h1
  have hex_ne : ∃ β : 𝓞 K, σ₁ (β : K) ≠ σ₂ (β : K) := by
    have : ∃ x : K, σ₁ x ≠ σ₂ x := by
      by_contra hall; apply hne; ext x; exact not_ne_iff.mp fun h => hall ⟨x, h⟩
    rcases this with ⟨x, hx⟩
    obtain ⟨m, hm, β, heq⟩ := exists_int_mul_mem_ringOfIntegers x
    refine ⟨β, fun h => ?_⟩
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have h1 : (m : ℝ) * σ₁ x = (m : ℝ) * σ₂ x := by
      calc (m : ℝ) * σ₁ x = σ₁ ((m : K) * x) := by simp
        _ = σ₁ (β : K) := by rw [heq]
        _ = σ₂ (β : K) := h
        _ = σ₂ ((m : K) * x) := by rw [← heq]
        _ = (m : ℝ) * σ₂ x := by simp
    exact hx (mul_left_cancel₀ hmR h1)
  rcases hex_ne with ⟨β, hβ_ne⟩
  let pβ := minpoly ℤ (β : K)
  have hmonβ : pβ.Monic := minpoly.monic β.2
  have hdegβ : pβ.natDegree = 2 := by
    have hpQ : minpoly ℚ (β : K) = pβ.map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ β.2
    have heq : (minpoly ℚ (β : K)).natDegree = pβ.natDegree := by
      rw [hpQ]; exact hmonβ.natDegree_map _
    have hle : pβ.natDegree ≤ 2 := by
      let F := IntermediateField.adjoin ℚ {(β : K)}
      have hmul := Module.finrank_mul_finrank ℚ F K
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (β : K)), hdeg, heq] at hmul
      exact Nat.le_of_dvd (by norm_num) ⟨_, hmul.symm⟩
    have hpos : 0 < pβ.natDegree := heq ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (β : K))
    by_contra hn2
    have hd1 : pβ.natDegree = 1 := by omega
    have hp1 : pβ = Polynomial.X + Polynomial.C (pβ.coeff 0) := by
      have h1' : pβ.coeff 1 = 1 := by rw [← hd1]; exact hmonβ.leadingCoeff
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le]
      rw [h1', map_one, one_mul]
    have h0 : Polynomial.aeval (β : K) pβ = 0 := minpoly.aeval ℤ (β : K)
    rw [hp1] at h0
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one] at h0
    have hβ_int : (β : K) = -(pβ.coeff 0 : K) := eq_neg_of_add_eq_zero_left (by simpa [Algebra.smul_def] using h0)
    exact hβ_ne (by simp [hβ_int])
  let b : ℤ := pβ.coeff 1
  let c : ℤ := pβ.coeff 0
  have hβ_quad : (β : K) ^ 2 + (b : K) * (β : K) + (c : K) = 0 := by
    have h0 := minpoly.aeval ℤ (β : K)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdegβ] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one, eq_intCast] at h0
    have hlc : pβ.coeff 2 = 1 := by rw [← hdegβ]; exact hmonβ.leadingCoeff
    rw [hlc] at h0; push_cast at h0; linear_combination h0
  let γ : 𝓞 K := 2 * β + (b : 𝓞 K)
  let d : ℤ := b ^ 2 - 4 * c
  have hγ_coe : (γ : K) = 2 * (β : K) + (b : K) := by dsimp only [γ]; push_cast; rfl
  have hγ_sq : γ ^ 2 = (d : 𝓞 K) := by
    apply Subtype.ext
    change (γ : K) ^ 2 = ((d : ℤ) : K)
    rw [hγ_coe]; dsimp only [d]; push_cast; linear_combination 4 * hβ_quad
  have hγ_ne : σ₁ (γ : K) ≠ σ₂ (γ : K) := by
    rw [hγ_coe]; simp only [map_add, map_mul, map_ofNat, map_intCast]
    intro h; apply hβ_ne; linarith
  have hσ1_sq : σ₁ (γ : K) ^ 2 = (d : ℝ) := by
    have := congrArg (fun x : 𝓞 K => σ₁ (x : K)) hγ_sq; simpa using this
  have hσ2_sq : σ₂ (γ : K) ^ 2 = (d : ℝ) := by
    have := congrArg (fun x : 𝓞 K => σ₂ (x : K)) hγ_sq; simpa using this
  have hσ2_neg : σ₂ (γ : K) = -σ₁ (γ : K) := by
    have : (σ₂ (γ : K) - σ₁ (γ : K)) * (σ₂ (γ : K) + σ₁ (γ : K)) = 0 := by
      linarith [hσ1_sq, hσ2_sq]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hγ_ne.symm))
  have hσ1_ne : σ₁ (γ : K) ≠ 0 := fun h => hγ_ne (by simp [h, hσ2_neg])
  have hd_pos : (0 : ℤ) < d := by
    have : (0 : ℝ) < (d : ℝ) := hσ1_sq ▸ sq_pos_of_ne_zero hσ1_ne
    exact_mod_cast this
  have hd_nsq : ¬ IsSquare d := by
    rintro ⟨r, hr⟩
    have hfac : (γ - (r : 𝓞 K)) * (γ + (r : 𝓞 K)) = 0 := by
      calc (γ - (r : 𝓞 K)) * (γ + (r : 𝓞 K)) = γ ^ 2 - ((r * r : ℤ) : 𝓞 K) := by push_cast; ring
        _ = 0 := by rw [hγ_sq, hr, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact hγ_ne (by simp [sub_eq_zero.mp h])
    · exact hγ_ne (by simp [eq_neg_of_add_eq_zero_left h])

  have hd_gt1 : (1 : ℤ) < d := by
    have : d ≠ 1 := fun h => hd_nsq ⟨1, by omega⟩
    omega
  have hpell : ∃ η : (𝓞 K)ˣ, 1 < σ₁ (η : K) ∧ σ₁ (η : K) * σ₂ (η : K) = 1 := by
    obtain ⟨x, y, hxy, hx1, hy0⟩ : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ 1 < x ∧ 0 < y := by
      obtain ⟨x, y, hxy, hy_ne⟩ := Pell.exists_of_not_isSquare (d := d) hd_pos hd_nsq
      have hy1 : 1 ≤ |y| := Int.one_le_abs hy_ne
      have hxy' : |x| ^ 2 - d * |y| ^ 2 = 1 := by simpa [sq_abs] using hxy
      have hx1 : 1 < |x| := by nlinarith [abs_nonneg x, abs_nonneg y]
      exact ⟨|x|, |y|, hxy', hx1, abs_pos.mpr hy_ne⟩
    let u₁ : 𝓞 K := (x : 𝓞 K) + (y : 𝓞 K) * γ
    let u₂ : 𝓞 K := (x : 𝓞 K) - (y : 𝓞 K) * γ
    have hu12 : u₁ * u₂ = 1 := by
      calc u₁ * u₂ = (x : 𝓞 K) ^ 2 - (y : 𝓞 K) ^ 2 * γ ^ 2 := by ring
        _ = ((x ^ 2 - d * y ^ 2 : ℤ) : 𝓞 K) := by rw [hγ_sq]; push_cast; ring
        _ = 1 := by rw [hxy]; simp
    let η : (𝓞 K)ˣ := ⟨u₁, u₂, hu12, mul_comm u₂ u₁ ▸ hu12⟩
    have hu1c : (u₁ : K) = (x : K) + (y : K) * (γ : K) := by dsimp only [u₁]; push_cast; rfl
    have hu2c : (u₂ : K) = (x : K) - (y : K) * (γ : K) := by dsimp only [u₂]; push_cast; rfl
    have hprod : σ₁ (u₁ : K) * σ₂ (u₁ : K) = 1 := by
      rw [hu1c]; simp only [map_add, map_mul, map_intCast, hσ2_neg]
      have : ((x : ℝ) + (y : ℝ) * σ₁ (γ : K)) * ((x : ℝ) + (y : ℝ) * -σ₁ (γ : K)) =
          (x : ℝ) ^ 2 - (d : ℝ) * (y : ℝ) ^ 2 := by linear_combination -(y : ℝ) ^ 2 * hσ1_sq
      rw [this]; exact_mod_cast hxy
    have hyR : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy0
    have hxR : (1 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    rcases lt_or_gt_of_ne hσ1_ne with hneg | hpos
    · refine ⟨η⁻¹, ?_, ?_⟩
      · change 1 < σ₁ (u₂ : K); rw [hu2c]; simp only [map_sub, map_mul, map_intCast]; nlinarith
      · change σ₁ (u₂ : K) * σ₂ (u₂ : K) = 1
        have h1' : σ₂ (u₂ : K) = σ₁ (u₁ : K) := by
          rw [hu1c, hu2c]; simp only [map_add, map_sub, map_mul, map_intCast, hσ2_neg]; ring
        have h2' : σ₁ (u₂ : K) = σ₂ (u₁ : K) := by
          rw [hu1c, hu2c]; simp only [map_add, map_sub, map_mul, map_intCast, hσ2_neg]; ring
        rw [h1', h2', mul_comm]; exact hprod
    · refine ⟨η, ?_, hprod⟩
      change 1 < σ₁ (u₁ : K); rw [hu1c]; simp only [map_add, map_mul, map_intCast]; nlinarith
  have hdet_ne : ∀ e₁ e₂ : K, LinearIndependent ℚ ![e₁, e₂] →
      σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂ ≠ 0 := by
    have hli_γ : LinearIndependent ℚ ![(1 : K), (γ : K)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg (σ₁ : K →+* ℝ) hab
      have h2 := congrArg (σ₂ : K →+* ℝ) hab
      simp only [Algebra.smul_def, map_add, map_mul, map_zero, mul_one,
        eq_ratCast, map_ratCast, hσ2_neg] at h1 h2
      have hb0 : (b : ℝ) = 0 := by
        have : 2 * ((b : ℝ) * σ₁ (γ : K)) = 0 := by linarith
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_right hσ1_ne
      have ha0 : (a : ℝ) = 0 := by linarith
      exact ⟨by exact_mod_cast ha0, by exact_mod_cast hb0⟩
    let bγ : Module.Basis (Fin 2) ℚ K := basisOfLinearIndependentOfCardEqFinrank hli_γ (by simp [hdeg])
    intro e₁ e₂ hli
    have he_eq : ∀ x : K, x = (bγ.repr x 0 : K) + (bγ.repr x 1 : K) * (γ : K) := fun x => by
      have := (bγ.sum_repr x).symm
      rw [Fin.sum_univ_two] at this
      simpa [bγ, Algebra.smul_def] using this
    let a0 := bγ.repr e₁ 0; let a1 := bγ.repr e₁ 1
    let b0 := bγ.repr e₂ 0; let b1 := bγ.repr e₂ 1
    have hM_det : a0 * b1 - a1 * b0 ≠ 0 := by
      intro h0
      by_cases hb10 : b1 = 0
      · have hb00 : b0 ≠ 0 := fun hb00 => hli.ne_zero 1 (by
          change e₂ = 0; rw [he_eq e₂]
          change (b0 : K) + (b1 : K) * (γ : K) = 0; simp [hb00, hb10])
        have ha10 : a1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h0 + a0 * hb10 : a1 * b0 = 0)).resolve_right hb00
        have hrel : b0 • e₁ + (-a0) • e₂ = 0 := by
          simp only [Algebra.smul_def, eq_ratCast]
          conv_lhs => rw [he_eq e₁, he_eq e₂]
          change (b0 : K) * ((a0 : K) + (a1 : K) * (γ : K)) +
            ((-a0 : ℚ) : K) * ((b0 : K) + (b1 : K) * (γ : K)) = 0
          rw [ha10, hb10]; push_cast; ring
        exact hb00 ((LinearIndependent.pair_iff.mp hli b0 (-a0) hrel).1)
      · have hrel : b1 • e₁ + (-a1) • e₂ = 0 := by
          have h0K : (a0 : K) * (b1 : K) - (a1 : K) * (b0 : K) = 0 := by exact_mod_cast h0
          simp only [Algebra.smul_def, eq_ratCast]
          conv_lhs => rw [he_eq e₁, he_eq e₂]
          change (b1 : K) * ((a0 : K) + (a1 : K) * (γ : K)) +
            ((-a1 : ℚ) : K) * ((b0 : K) + (b1 : K) * (γ : K)) = 0
          push_cast; linear_combination h0K
        exact hb10 ((LinearIndependent.pair_iff.mp hli b1 (-a1) hrel).1)
    have hcalc : σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂ =
        -2 * ((a0 * b1 - a1 * b0 : ℚ) : ℝ) * σ₁ (γ : K) := by
      conv_lhs => rw [he_eq e₁, he_eq e₂]
      change ((a0 : K) + (a1 : K) * (γ : K) |> σ₁) * ((b0 : K) + (b1 : K) * (γ : K) |> σ₂) -
        ((a0 : K) + (a1 : K) * (γ : K) |> σ₂) * ((b0 : K) + (b1 : K) * (γ : K) |> σ₁) = _
      simp only [map_add, map_mul, map_ratCast, hσ2_neg]
      push_cast; ring
    rw [hcalc]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr hM_det)) hσ1_ne
  exact ⟨hint_norm, hnorm_ge1, hpell, hdet_ne⟩

private lemma dual_lattice_norm_lower_bound (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂)
    {e₁ e₂ : K} (hli : LinearIndependent ℚ ![e₁, e₂]) :
    let Δ : ℝ := σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂
    let w₁ : ℝ × ℝ := (σ₂ e₂ / Δ, -(σ₁ e₂ / Δ))
    let w₂ : ℝ × ℝ := (-(σ₂ e₁ / Δ), σ₁ e₁ / Δ)
    Δ ≠ 0 ∧ ∃ c_dual : ℝ, 0 < c_dual ∧
      ∀ (m n : ℤ), (m, n) ≠ (0, 0) →
        c_dual ≤ |((m : ℝ) * w₁.1 + (n : ℝ) * w₂.1) * ((m : ℝ) * w₁.2 + (n : ℝ) * w₂.2)| := by
  rcases real_quad_basics K hdeg σ₁ σ₂ hne with ⟨_, hnorm_ge1, _, hdet_ne⟩
  intro Δ w₁ w₂
  have hΔ : Δ ≠ 0 := hdet_ne e₁ e₂ hli
  refine ⟨hΔ, ?_⟩
  obtain ⟨q₁, hq₁, α₁, hα₁⟩ := exists_int_mul_mem_ringOfIntegers e₁
  obtain ⟨q₂, hq₂, α₂, hα₂⟩ := exists_int_mul_mem_ringOfIntegers e₂
  let q : ℤ := q₁ * q₂
  have hq0 : q ≠ 0 := mul_ne_zero hq₁ hq₂
  let α₁' : 𝓞 K := (q₂ : 𝓞 K) * α₁
  let α₂' : 𝓞 K := (q₁ : 𝓞 K) * α₂
  have he1 : (q : K) * e₁ = (α₁' : K) := by
    have hq' : (q : K) = (q₁ : K) * (q₂ : K) := by dsimp only [q]; push_cast; rfl
    have ha' : (α₁' : K) = (q₂ : K) * (α₁ : K) := by dsimp only [α₁']; push_cast; rfl
    rw [hq', ha']; linear_combination (q₂ : K) * hα₁
  have he2 : (q : K) * e₂ = (α₂' : K) := by
    have hq' : (q : K) = (q₁ : K) * (q₂ : K) := by dsimp only [q]; push_cast; rfl
    have ha' : (α₂' : K) = (q₁ : K) * (α₂ : K) := by dsimp only [α₂']; push_cast; rfl
    rw [hq', ha']; linear_combination (q₁ : K) * hα₂
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
  have hqΔ_pos : 0 < (q : ℝ) ^ 2 * Δ ^ 2 := mul_pos (sq_pos_of_ne_zero hqR) (sq_pos_of_ne_zero hΔ)
  refine ⟨1 / ((q : ℝ) ^ 2 * Δ ^ 2), div_pos zero_lt_one hqΔ_pos, fun m n hmn => ?_⟩
  let β : 𝓞 K := m • α₂' - n • α₁'
  have hβ_ne : β ≠ 0 := by
    intro h0
    have hK : (m : ℚ) • e₂ + (-n : ℚ) • e₁ = 0 := by
      have h0K : (m : K) * (α₂' : K) - (n : K) * (α₁' : K) = 0 := by
        have h1 : (((m • α₂' - n • α₁' : 𝓞 K) : K)) = 0 := by change (β : K) = 0; simp [h0]
        push_cast at h1; simpa [zsmul_eq_mul] using h1
      rw [← he1, ← he2] at h0K
      have hqK : (q : K) ≠ 0 := Int.cast_ne_zero.mpr hq0
      have h1 : (m : K) * e₂ - (n : K) * e₁ = 0 :=
        mul_left_cancel₀ hqK (by rw [mul_zero]; linear_combination h0K)
      simp only [Algebra.smul_def, eq_ratCast]; push_cast; linear_combination h1
    rcases (LinearIndependent.pair_iff.mp hli) (-n : ℚ) (m : ℚ) (by simpa [add_comm] using hK) with
      ⟨hn0, hm0⟩
    apply hmn; ext
    · exact_mod_cast hm0
    · have : (n : ℚ) = 0 := neg_eq_zero.mp hn0; exact_mod_cast this
  have hge := hnorm_ge1 β hβ_ne
  have h1 : (m : ℝ) * w₁.1 + (n : ℝ) * w₂.1 = σ₂ (β : K) / ((q : ℝ) * Δ) := by
    have hs1 : (q : ℝ) * σ₂ e₁ = σ₂ (α₁' : K) := by simpa using congrArg σ₂ he1
    have hs2 : (q : ℝ) * σ₂ e₂ = σ₂ (α₂' : K) := by simpa using congrArg σ₂ he2
    have hβs : σ₂ (β : K) = (m : ℝ) * ((q : ℝ) * σ₂ e₂) - (n : ℝ) * ((q : ℝ) * σ₂ e₁) := by
      rw [hs1, hs2]; change σ₂ (((m • α₂' - n • α₁' : 𝓞 K) : K)) = _
      push_cast; simp [zsmul_eq_mul]
    rw [hβs]; dsimp only [w₁, w₂]; field_simp [hqR, hΔ]; ring
  have h2 : (m : ℝ) * w₁.2 + (n : ℝ) * w₂.2 = -(σ₁ (β : K) / ((q : ℝ) * Δ)) := by
    have hs1 : (q : ℝ) * σ₁ e₁ = σ₁ (α₁' : K) := by simpa using congrArg σ₁ he1
    have hs2 : (q : ℝ) * σ₁ e₂ = σ₁ (α₂' : K) := by simpa using congrArg σ₁ he2
    have hβs : σ₁ (β : K) = (m : ℝ) * ((q : ℝ) * σ₁ e₂) - (n : ℝ) * ((q : ℝ) * σ₁ e₁) := by
      rw [hs1, hs2]; change σ₁ (((m • α₂' - n • α₁' : 𝓞 K) : K)) = _
      push_cast; simp [zsmul_eq_mul]
    rw [hβs]; dsimp only [w₁, w₂]; field_simp [hqR, hΔ]; ring
  rw [h1, h2, mul_neg, abs_neg, div_mul_div_comm, abs_div, mul_comm (σ₂ _) (σ₁ _),
    show ((q : ℝ) * Δ) * ((q : ℝ) * Δ) = (q : ℝ) ^ 2 * Δ ^ 2 by ring,
    abs_of_pos hqΔ_pos]
  exact div_le_div_of_nonneg_right hge hqΔ_pos.le

private lemma finite_zspan_bounded (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂)
    {e₁ e₂ : K} (hli : LinearIndependent ℚ ![e₁, e₂]) (R : ℝ) :
    {p : ℤ × ℤ | |(p.1 : ℝ) * σ₁ e₁ + (p.2 : ℝ) * σ₁ e₂| ≤ R ∧
                 |(p.1 : ℝ) * σ₂ e₁ + (p.2 : ℝ) * σ₂ e₂| ≤ R}.Finite := by
  rcases real_quad_basics K hdeg σ₁ σ₂ hne with ⟨_, _, _, hdet_ne⟩
  set Δ : ℝ := σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂
  have hΔ : 0 < |Δ| := abs_pos.mpr (hdet_ne e₁ e₂ hli)
  let R' : ℝ := max R 0
  let M : ℤ := ⌈((|σ₁ e₁| + |σ₂ e₁| + |σ₁ e₂| + |σ₂ e₂|) * R') / |Δ|⌉
  refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset ?_
  rintro ⟨m, n⟩ ⟨h1, h2⟩
  set u₁ : ℝ := (m : ℝ) * σ₁ e₁ + (n : ℝ) * σ₁ e₂
  set u₂ : ℝ := (m : ℝ) * σ₂ e₁ + (n : ℝ) * σ₂ e₂
  have hu1 : |u₁| ≤ R' := le_trans h1 (le_max_left R 0)
  have hu2 : |u₂| ≤ R' := le_trans h2 (le_max_left R 0)
  have hR' : 0 ≤ R' := le_max_right R 0
  have hm_eq : (m : ℝ) * Δ = u₁ * σ₂ e₂ - u₂ * σ₁ e₂ := by dsimp only [u₁, u₂, Δ]; ring
  have hn_eq : (n : ℝ) * Δ = u₂ * σ₁ e₁ - u₁ * σ₂ e₁ := by dsimp only [u₁, u₂, Δ]; ring
  have hm_bd : |(m : ℝ)| ≤ (M : ℝ) := by
    have hle : |(m : ℝ)| * |Δ| ≤ (|σ₁ e₁| + |σ₂ e₁| + |σ₁ e₂| + |σ₂ e₂|) * R' := by
      rw [← abs_mul, hm_eq]
      calc |u₁ * σ₂ e₂ - u₂ * σ₁ e₂|
          ≤ |u₁ * σ₂ e₂| + |u₂ * σ₁ e₂| := abs_sub _ _
        _ = |u₁| * |σ₂ e₂| + |u₂| * |σ₁ e₂| := by rw [abs_mul, abs_mul]
        _ ≤ R' * |σ₂ e₂| + R' * |σ₁ e₂| :=
            add_le_add (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _))
        _ ≤ (|σ₁ e₁| + |σ₂ e₁| + |σ₁ e₂| + |σ₂ e₂|) * R' := by
            nlinarith [abs_nonneg (σ₁ e₁), abs_nonneg (σ₂ e₁)]
    exact le_trans ((le_div_iff₀ hΔ).mpr hle) (Int.le_ceil _)
  have hn_bd : |(n : ℝ)| ≤ (M : ℝ) := by
    have hle : |(n : ℝ)| * |Δ| ≤ (|σ₁ e₁| + |σ₂ e₁| + |σ₁ e₂| + |σ₂ e₂|) * R' := by
      rw [← abs_mul, hn_eq]
      calc |u₂ * σ₁ e₁ - u₁ * σ₂ e₁|
          ≤ |u₂ * σ₁ e₁| + |u₁ * σ₂ e₁| := abs_sub _ _
        _ = |u₂| * |σ₁ e₁| + |u₁| * |σ₂ e₁| := by rw [abs_mul, abs_mul]
        _ ≤ R' * |σ₁ e₁| + R' * |σ₂ e₁| :=
            add_le_add (mul_le_mul_of_nonneg_right hu2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
        _ ≤ (|σ₁ e₁| + |σ₂ e₁| + |σ₁ e₂| + |σ₂ e₂|) * R' := by
            nlinarith [abs_nonneg (σ₁ e₂), abs_nonneg (σ₂ e₂)]
    exact le_trans ((le_div_iff₀ hΔ).mpr hle) (Int.le_ceil _)
  have hmZ : |m| ≤ M := by exact_mod_cast (show |(m : ℝ)| ≤ (M : ℝ) from hm_bd)
  have hnZ : |n| ≤ M := by exact_mod_cast (show |(n : ℝ)| ≤ (M : ℝ) from hn_bd)
  exact ⟨abs_le.mp hmZ, abs_le.mp hnZ⟩

private lemma zli_to_qli {K : Type*} [Field K] [CharZero K] {e₁ e₂ : K}
    (hli : LinearIndependent ℤ ![e₁, e₂]) : LinearIndependent ℚ ![e₁, e₂] := by
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro a b hab
  let m : ℤ := (a.den * b.den : ℕ)
  have hm : m ≠ 0 := by positivity
  let na : ℤ := a.num * b.den
  let nb : ℤ := b.num * a.den
  have hna : (m : ℚ) * a = na := by
    dsimp only [m, na]; push_cast
    have := Rat.mul_den_eq_num a; linear_combination (b.den : ℚ) * this
  have hnb : (m : ℚ) * b = nb := by
    dsimp only [m, nb]; push_cast
    have := Rat.mul_den_eq_num b; linear_combination (a.den : ℚ) * this
  have hZ : na • e₁ + nb • e₂ = 0 := by
    have h1 : ((m : ℚ) : K) * ((a : K) * e₁ + (b : K) * e₂) = 0 := by
      simpa [Algebra.smul_def] using congrArg (((m : ℚ) : K) * ·) hab
    have hnaK : ((m : ℚ) : K) * (a : K) = (na : K) := by exact_mod_cast hna
    have hnbK : ((m : ℚ) : K) * (b : K) = (nb : K) := by exact_mod_cast hnb
    simp only [zsmul_eq_mul]; linear_combination h1 - hnaK * e₁ - hnbK * e₂
  rcases hli na nb hZ with ⟨h1, h2⟩
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  exact ⟨mul_left_cancel₀ hmQ (by simp [hna, h1]), mul_left_cancel₀ hmQ (by simp [hnb, h2])⟩

private noncomputable def ringOfIntegersBasis2 (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) : Module.Basis (Fin 2) ℤ (𝓞 K) :=
  let b := NumberField.RingOfIntegers.basis K
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 :=
    (Module.finrank_eq_card_basis b).symm.trans
      ((NumberField.RingOfIntegers.rank K).trans hdeg)
  b.reindex (Fintype.equivFinOfCardEq hc)

private lemma ringOfIntegersBasis2_qli (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    let b := ringOfIntegersBasis2 K hdeg
    LinearIndependent ℚ ![(b 0 : K), (b 1 : K)] := by
  intro b; apply zli_to_qli
  rw [LinearIndependent.pair_iff]; intro m n hmn
  have hO : m • b 0 + n • b 1 = 0 := Subtype.ext (by
    change (((m • b 0 + n • b 1 : 𝓞 K) : K)) = 0
    push_cast; simpa only [zsmul_eq_mul] using hmn)
  have h := Fintype.linearIndependent_iff.mp b.linearIndependent ![m, n]
    (by rw [Fin.sum_univ_two]; exact hO)
  exact ⟨h 0, h 1⟩

private lemma unit_abs_norm_one (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂) (u : (𝓞 K)ˣ) :
    |σ₁ (u : K) * σ₂ (u : K)| = 1 := by
  rcases real_quad_basics K hdeg σ₁ σ₂ hne with ⟨_, hnorm_ge1, _, _⟩
  have h1 := hnorm_ge1 u u.ne_zero
  have h2 := hnorm_ge1 (↑u⁻¹ : 𝓞 K) (Units.ne_zero u⁻¹)
  have huu : (u : K) * ((↑u⁻¹ : 𝓞 K) : K) = 1 := by exact_mod_cast u.mul_inv
  have habs : |σ₁ (u : K) * σ₂ (u : K)| * |σ₁ ((↑u⁻¹ : 𝓞 K) : K) * σ₂ ((↑u⁻¹ : 𝓞 K) : K)| = 1 := by
    have hmul : (σ₁ (u : K) * σ₂ (u : K)) * (σ₁ ((↑u⁻¹ : 𝓞 K) : K) * σ₂ ((↑u⁻¹ : 𝓞 K) : K)) = 1 := by
      rw [mul_mul_mul_comm, ← map_mul σ₁, ← map_mul σ₂, huu, map_one, map_one, one_mul]
    rw [← abs_mul, hmul, abs_one]
  nlinarith

private lemma finite_units_annulus (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂) {B : ℝ} (hB : 0 < B) :
    {u : (𝓞 K)ˣ | B⁻¹ ≤ |σ₁ (u : K)| ∧ |σ₁ (u : K)| ≤ B}.Finite := by
  let b := ringOfIntegersBasis2 K hdeg
  have hfin := finite_zspan_bounded K hdeg σ₁ σ₂ hne (ringOfIntegersBasis2_qli K hdeg) B
  let toZ : (𝓞 K)ˣ → ℤ × ℤ := fun u => (b.repr (u : 𝓞 K) 0, b.repr (u : 𝓞 K) 1)
  have hinj : Function.Injective toZ := fun u₁ u₂ he => by
    apply Units.ext; apply b.repr.injective; ext i; fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hrepr : ∀ (σ : K →+* ℝ) (x : 𝓞 K),
      σ (x : K) = (b.repr x 0 : ℝ) * σ (b 0 : K) + (b.repr x 1 : ℝ) * σ (b 1 : K) := fun σ x => by
    have hx := (b.sum_repr x).symm; rw [Fin.sum_univ_two] at hx
    have hK := congrArg (fun y : 𝓞 K => σ (y : K)) hx
    simpa [zsmul_eq_mul] using hK
  refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
  rintro _ ⟨u, ⟨hlo, hhi⟩, rfl⟩
  have hn := unit_abs_norm_one K hdeg σ₁ σ₂ hne u
  rw [abs_mul] at hn
  have h2 : |σ₂ (u : K)| ≤ B := by
    have hpos : 0 < |σ₁ (u : K)| := lt_of_lt_of_le (inv_pos.mpr hB) hlo
    have : |σ₂ (u : K)| = |σ₁ (u : K)|⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hn
    rw [this]; exact inv_anti₀ (inv_pos.mpr hB) hlo |>.trans (by rw [inv_inv])
  exact ⟨by dsimp only [toZ]; rwa [← hrepr σ₁ u], by dsimp only [toZ]; rwa [← hrepr σ₂ u]⟩

private lemma blichfeldt_fin4 (T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) {R : ℝ} (hR : 0 < R)
    (hvol : |LinearMap.det T.toLinearMap| < R ^ 4) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧ ∀ i : Fin 4, |T (fun j => (v j : ℝ)) i| ≤ R := by
  let box : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R
  let cube : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  have hbox_m : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hbox_vol : volume box = ENNReal.ofReal (R ^ 4) := by
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) box = _
    rw [Measure.pi_pi]; simp [Real.volume_Icc, hR.le, ENNReal.ofReal_pow]
  have hcube_vol : volume cube = 1 := by
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) cube = _
    rw [Measure.pi_pi]; simp [Real.volume_Ico]
  let Q : Set (Fin 4 → ℝ) := T.symm '' box
  have hTinv_det : |LinearMap.det T.symm.toLinearMap| = |LinearMap.det T.toLinearMap|⁻¹ := by
    have hmul : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => T.apply_symm_apply x
      rw [this, LinearMap.det_id]
    have habs : |LinearMap.det T.toLinearMap| * |LinearMap.det T.symm.toLinearMap| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    exact eq_inv_of_mul_eq_one_right habs
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := by
    refine abs_pos.mpr fun h0 => ?_
    have : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id from
        LinearMap.ext fun x => T.apply_symm_apply x, LinearMap.det_id]
    simp [h0] at this
  have hQ_vol : 1 < volume Q := by
    dsimp only [Q]; change 1 < volume (T.symm.toLinearMap '' box)
    rw [Measure.addHaar_image_linearMap volume T.symm.toLinearMap box, hTinv_det, hbox_vol,
      ← ENNReal.ofReal_mul (by positivity)]
    have : 1 < |LinearMap.det T.toLinearMap|⁻¹ * R ^ 4 := by
      rw [inv_mul_eq_div, one_lt_div hdet_pos]; exact hvol
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr this
  have hQm : MeasurableSet Q := by
    have : Q = T ⁻¹' box := by ext x; simp [Q, T.symm_apply_eq]
    rw [this]; exact hbox_m.preimage T.toLinearMap.continuous_of_finiteDimensional.measurable
  let sh : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun v =>
    cube ∩ (fun x : Fin 4 → ℝ => x + fun i => (v i : ℝ)) ⁻¹' Q
  have hshm : ∀ v, MeasurableSet (sh v) := fun v =>
    hcube_m.inter (hQm.preimage (continuous_id.add continuous_const).measurable)
  have hpart_vol : ∑' v : Fin 4 → ℤ, volume (sh v) = volume Q := by
    let piece : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun v =>
      Q ∩ (fun x : Fin 4 → ℝ => x - fun i => (v i : ℝ)) ⁻¹' cube
    have hpm : ∀ v, MeasurableSet (piece v) := fun v =>
      hQm.inter (hcube_m.preimage (continuous_id.sub continuous_const).measurable)
    have hdisj : Pairwise (Function.onFun Disjoint piece) := fun v₁ v₂ hne =>
      Set.disjoint_left.mpr fun x hx1 hx2 => hne (funext fun i => by
        have h1 : 0 ≤ x i - (v₁ i : ℝ) ∧ x i - (v₁ i : ℝ) < 1 := hx1.2 i trivial
        have h2 : 0 ≤ x i - (v₂ i : ℝ) ∧ x i - (v₂ i : ℝ) < 1 := hx2.2 i trivial
        have hlt1 : (v₁ i : ℝ) - (v₂ i : ℝ) < 1 := by linarith
        have hlt2 : (-1 : ℝ) < (v₁ i : ℝ) - (v₂ i : ℝ) := by linarith
        have hi1 : v₁ i - v₂ i < 1 := by exact_mod_cast hlt1
        have hi2 : (-1 : ℤ) < v₁ i - v₂ i := by exact_mod_cast hlt2
        omega)
    have hunion : (⋃ v : Fin 4 → ℤ, piece v) = Q := by
      ext x; constructor
      · rintro ⟨_, ⟨v, rfl⟩, hx, _⟩; exact hx
      · intro hx
        refine Set.mem_iUnion.mpr ⟨fun i => ⌊x i⌋, hx, fun i _ =>
          ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩⟩
    have heq_v : ∀ v, volume (sh v) = volume (piece v) := fun v => by
      have himg : (fun x : Fin 4 → ℝ => x + fun i => (v i : ℝ)) '' sh v = piece v := by
        ext y; constructor
        · rintro ⟨x, ⟨hxc, hxQ⟩, rfl⟩; exact ⟨hxQ, by simpa using hxc⟩
        · rintro ⟨hyQ, hyc⟩
          exact ⟨y - fun i => (v i : ℝ), ⟨hyc, by simpa using hyQ⟩, by simp⟩
      have hpre : sh v = (fun x : Fin 4 → ℝ => x + fun i => (v i : ℝ)) ⁻¹' piece v := by
        ext x; constructor
        · intro hx; rw [← himg]; exact ⟨x, hx, rfl⟩
        · rintro ⟨hxQ, hxc⟩; exact ⟨by simpa using hxc, hxQ⟩
      rw [hpre, measure_preimage_add_right]
    simp_rw [heq_v]
    rw [← measure_iUnion hdisj hpm, hunion]
  have hnot_disj : ¬ Pairwise (Function.onFun Disjoint sh) := fun hpd => by
    have hle : ∑' v : Fin 4 → ℤ, volume (sh v) ≤ volume cube := by
      rw [← measure_iUnion hpd hshm]
      exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
    rw [hpart_vol, hcube_vol] at hle
    exact not_lt_of_ge hle hQ_vol
  have hex : ∃ v₁ v₂ : Fin 4 → ℤ, v₁ ≠ v₂ ∧ (sh v₁ ∩ sh v₂).Nonempty := by
    by_contra hall; apply hnot_disj; intro v₁ v₂ hne
    change Disjoint (sh v₁) (sh v₂); rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => hall ⟨v₁, v₂, hne, x, hx⟩
  rcases hex with ⟨v₁, v₂, hne, x, ⟨_, hQ1⟩, ⟨_, hQ2⟩⟩
  rcases hQ1 with ⟨y₁, hy₁, he1⟩
  rcases hQ2 with ⟨y₂, hy₂, he2⟩
  refine ⟨v₁ - v₂, sub_ne_zero.mpr hne, fun i => ?_⟩
  have hTv : T (fun j => ((v₁ j - v₂ j : ℤ) : ℝ)) = y₁ - y₂ := by
    have hsub : (fun j => ((v₁ j - v₂ j : ℤ) : ℝ)) =
        (x + fun j => (v₁ j : ℝ)) - (x + fun j => (v₂ j : ℝ)) := by
      ext j; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
    have h1' : T (x + fun j => (v₁ j : ℝ)) = y₁ := (congrArg T he1).symm.trans (T.apply_symm_apply y₁)
    have h2' : T (x + fun j => (v₂ j : ℝ)) = y₂ := (congrArg T he2).symm.trans (T.apply_symm_apply y₂)
    rw [hsub, map_sub, h1', h2']
  simp only [Pi.sub_apply, hTv]
  have h1 := hy₁ i trivial; have h2 := hy₂ i trivial
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private lemma det_block_lattice4 (a₀ a₁ c₀ c₁ : ℝ)
    (E : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hE : ∀ v : Fin 4 → ℝ, E v =
      ![a₀ * v 0 + a₁ * v 1, c₀ * v 0 + c₁ * v 1, a₀ * v 2 + a₁ * v 3, c₀ * v 2 + c₁ * v 3]) :
    LinearMap.det E.toLinearMap = (a₀ * c₁ - c₀ * a₁) ^ 2 := by
  let B1 : Matrix (Fin 2) (Fin 2) ℝ := !![a₀, a₁; c₀, c₁]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    (Matrix.fromBlocks B1 0 0 B1).reindex finSumFinEquiv finSumFinEquiv
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) E.toLinearMap = M := by
    ext i j
    change E (Pi.single j 1) i = M i j
    rw [hE]
    have fs0 : (@finSumFinEquiv 2 2).symm 0 = Sum.inl 0 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inl 0)
    have fs1 : (@finSumFinEquiv 2 2).symm 1 = Sum.inl 1 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inl 1)
    have fs2 : (@finSumFinEquiv 2 2).symm 2 = Sum.inr 0 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inr 0)
    have fs3 : (@finSumFinEquiv 2 2).symm 3 = Sum.inr 1 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inr 1)
    fin_cases j <;> fin_cases i <;>
      simp [M, B1, Matrix.reindex_apply, Matrix.submatrix_apply, fs0, fs1, fs2, fs3]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)), hmat,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
  simp [B1]; ring

private lemma det_block_shear4 {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (x₁ x₂ : ℝ)
    (S : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hS : ∀ u : Fin 4 → ℝ, S u =
      ![s₁ * u 0, s₂ * u 1, (x₁ * u 0 + u 2) / s₁, (x₂ * u 1 + u 3) / s₂]) :
    LinearMap.det S.toLinearMap = 1 := by
  let B1 : Matrix (Fin 2) (Fin 2) ℝ := !![s₁, 0; 0, s₂]
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := !![x₁ / s₁, 0; 0, x₂ / s₂]
  let B3 : Matrix (Fin 2) (Fin 2) ℝ := !![s₁⁻¹, 0; 0, s₂⁻¹]
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    (Matrix.fromBlocks B1 0 B2 B3).reindex finSumFinEquiv finSumFinEquiv
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) S.toLinearMap = M := by
    ext i j
    change S (Pi.single j 1) i = M i j
    rw [hS]
    have fs0 : (@finSumFinEquiv 2 2).symm 0 = Sum.inl 0 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inl 0)
    have fs1 : (@finSumFinEquiv 2 2).symm 1 = Sum.inl 1 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inl 1)
    have fs2 : (@finSumFinEquiv 2 2).symm 2 = Sum.inr 0 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inr 0)
    have fs3 : (@finSumFinEquiv 2 2).symm 3 = Sum.inr 1 := (@finSumFinEquiv 2 2).symm_apply_apply (Sum.inr 1)
    fin_cases j <;> fin_cases i <;>
      simp [M, B1, B2, B3, Matrix.reindex_apply, Matrix.submatrix_apply, fs0, fs1, fs2, fs3, div_eq_mul_inv]
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)), hmat,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [B1, B3]; field_simp [hs₁, hs₂]

private lemma minkowski_pair_exists (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ z₁ z₂ : ℂ, 0 < z₁.im → 0 < z₂.im →
      ∃ c d : 𝓞 K, (c, d) ≠ (0, 0) ∧
        Complex.normSq ((σ₁ (c : K) : ℂ) * z₁ + (σ₁ (d : K) : ℂ)) ≤ C_m * z₁.im ∧
        Complex.normSq ((σ₂ (c : K) : ℂ) * z₂ + (σ₂ (d : K) : ℂ)) ≤ C_m * z₂.im := by
  rcases real_quad_basics K hdeg σ₁ σ₂ hne with ⟨_, _, _, hdet_ne⟩
  let b := ringOfIntegersBasis2 K hdeg
  set a₀ := σ₁ (b 0 : K); set a₁ := σ₁ (b 1 : K)
  set c₀ := σ₂ (b 0 : K); set c₁ := σ₂ (b 1 : K)
  set Δ : ℝ := a₀ * c₁ - c₀ * a₁
  have hΔ : Δ ≠ 0 := hdet_ne _ _ (ringOfIntegersBasis2_qli K hdeg)
  let R : ℝ := |Δ| + 1
  have hR : 0 < R := by positivity
  have hvol : Δ ^ 2 < R ^ 4 := by
    have h1 : |Δ| < R := by dsimp only [R]; linarith
    have h2 : (1 : ℝ) ≤ R := by dsimp only [R]; linarith [abs_nonneg Δ]
    have h3 : Δ ^ 2 < R ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg Δ]
    have h4 : R ^ 2 ≤ R ^ 4 := by
      have : 1 ≤ R ^ 2 := by nlinarith
      nlinarith
    linarith
  refine ⟨2 * R ^ 2, by positivity, fun z₁ z₂ hy₁ hy₂ => ?_⟩
  let s₁ := Real.sqrt z₁.im; let s₂ := Real.sqrt z₂.im
  have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr hy₁
  have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr hy₂
  let E : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v => ![a₀ * v 0 + a₁ * v 1, c₀ * v 0 + c₁ * v 1,
                          a₀ * v 2 + a₁ * v 3, c₀ * v 2 + c₁ * v 3]
      invFun := fun w => ![(c₁ * w 0 - a₁ * w 1) / Δ, (a₀ * w 1 - c₀ * w 0) / Δ,
                           (c₁ * w 2 - a₁ * w 3) / Δ, (a₀ * w 3 - c₀ * w 2) / Δ]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        have e0 : ∀ x y : ℝ, (c₁ * (a₀ * x + a₁ * y) - a₁ * (c₀ * x + c₁ * y)) / Δ = x :=
          fun x y => (div_eq_iff hΔ).mpr (by dsimp only [Δ]; ring)
        have e1 : ∀ x y : ℝ, (a₀ * (c₀ * x + c₁ * y) - c₀ * (a₀ * x + a₁ * y)) / Δ = y :=
          fun x y => (div_eq_iff hΔ).mpr (by dsimp only [Δ]; ring)
        ext i; fin_cases i <;> simp [e0, e1]
      right_inv := fun w => by
        have f0 : ∀ x y : ℝ, a₀ * ((c₁ * x - a₁ * y) / Δ) + a₁ * ((a₀ * y - c₀ * x) / Δ) = x :=
          fun x y => by field_simp [hΔ]; dsimp only [Δ]; ring
        have f1 : ∀ x y : ℝ, c₀ * ((c₁ * x - a₁ * y) / Δ) + c₁ * ((a₀ * y - c₀ * x) / Δ) = y :=
          fun x y => by field_simp [hΔ]; dsimp only [Δ]; ring
        ext i; fin_cases i <;> simp [f0, f1] }
  let S : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun u => ![s₁ * u 0, s₂ * u 1, (z₁.re * u 0 + u 2) / s₁, (z₂.re * u 1 + u 3) / s₂]
      invFun := fun w => ![w 0 / s₁, w 1 / s₂, s₁ * w 2 - z₁.re * (w 0 / s₁),
                           s₂ * w 3 - z₂.re * (w 1 / s₂)]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun u => by
        ext i; fin_cases i <;> (simp; field_simp [hs₁.ne', hs₂.ne']; try ring)
      right_inv := fun w => by
        ext i; fin_cases i <;> (simp; field_simp [hs₁.ne', hs₂.ne']; try ring) }
  let T := E.trans S
  have hdetT : |LinearMap.det T.toLinearMap| = Δ ^ 2 := by
    have hdE : LinearMap.det E.toLinearMap = Δ ^ 2 :=
      det_block_lattice4 a₀ a₁ c₀ c₁ E fun _ => rfl
    have hdS : LinearMap.det S.toLinearMap = 1 :=
      det_block_shear4 hs₁.ne' hs₂.ne' z₁.re z₂.re S fun _ => rfl
    change |LinearMap.det (S.toLinearMap.comp E.toLinearMap)| = _
    rw [LinearMap.det_comp, hdS, hdE, one_mul, abs_of_nonneg (sq_nonneg Δ)]
  obtain ⟨v, hv_ne, hv_bd⟩ := blichfeldt_fin4 T hR (hdetT.symm ▸ hvol)
  let c : 𝓞 K := v 0 • b 0 + v 1 • b 1
  let d : 𝓞 K := v 2 • b 0 + v 3 • b 1
  have hcd_ne : (c, d) ≠ (0, 0) := fun h => hv_ne (by
    have hc0 : c = 0 := congrArg Prod.fst h
    have hd0 : d = 0 := congrArg Prod.snd h
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
    have h1 := hli ![v 0, v 1] (by rw [Fin.sum_univ_two]; exact hc0)
    have h2 := hli ![v 2, v 3] (by rw [Fin.sum_univ_two]; exact hd0)
    ext i; fin_cases i
    · exact h1 0
    · exact h1 1
    · exact h2 0
    · exact h2 1)
  have hσ1c : σ₁ (c : K) = a₀ * v 0 + a₁ * v 1 := by simp [c, a₀, a₁, zsmul_eq_mul, mul_comm]
  have hσ2c : σ₂ (c : K) = c₀ * v 0 + c₁ * v 1 := by simp [c, c₀, c₁, zsmul_eq_mul, mul_comm]
  have hσ1d : σ₁ (d : K) = a₀ * v 2 + a₁ * v 3 := by simp [d, a₀, a₁, zsmul_eq_mul, mul_comm]
  have hσ2d : σ₂ (d : K) = c₀ * v 2 + c₁ * v 3 := by simp [d, c₀, c₁, zsmul_eq_mul, mul_comm]
  have hEv0 : E (fun j => (v j : ℝ)) 0 = σ₁ (c : K) := by rw [hσ1c]; rfl
  have hEv1 : E (fun j => (v j : ℝ)) 1 = σ₂ (c : K) := by rw [hσ2c]; rfl
  have hEv2 : E (fun j => (v j : ℝ)) 2 = σ₁ (d : K) := by rw [hσ1d]; rfl
  have hEv3 : E (fun j => (v j : ℝ)) 3 = σ₂ (d : K) := by rw [hσ2d]; rfl
  have b0 : |s₁ * σ₁ (c : K)| ≤ R := by rw [← hEv0]; exact hv_bd 0
  have b1 : |s₂ * σ₂ (c : K)| ≤ R := by rw [← hEv1]; exact hv_bd 1
  have b2 : |(z₁.re * σ₁ (c : K) + σ₁ (d : K)) / s₁| ≤ R := by rw [← hEv0, ← hEv2]; exact hv_bd 2
  have b3 : |(z₂.re * σ₂ (c : K) + σ₂ (d : K)) / s₂| ≤ R := by rw [← hEv1, ← hEv3]; exact hv_bd 3
  have sq_le : ∀ {x : ℝ}, |x| ≤ R → x ^ 2 ≤ R ^ 2 := fun {x} hx => by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  refine ⟨c, d, hcd_ne, ?_, ?_⟩
  · have hre : (σ₁ (c : K) * z₁.re + σ₁ (d : K)) ^ 2 ≤ R ^ 2 * z₁.im := by
      have h := sq_le b2
      rw [div_pow, Real.sq_sqrt hy₁.le, div_le_iff₀ hy₁] at h; linarith
    have him : (σ₁ (c : K) * z₁.im) ^ 2 ≤ R ^ 2 * z₁.im := by
      have h := sq_le b0
      rw [mul_pow, Real.sq_sqrt hy₁.le] at h
      calc (σ₁ (c : K) * z₁.im) ^ 2 = (z₁.im * σ₁ (c : K) ^ 2) * z₁.im := by ring
        _ ≤ R ^ 2 * z₁.im := mul_le_mul_of_nonneg_right h hy₁.le
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith [hre, him]
  · have hre : (σ₂ (c : K) * z₂.re + σ₂ (d : K)) ^ 2 ≤ R ^ 2 * z₂.im := by
      have h := sq_le b3
      rw [div_pow, Real.sq_sqrt hy₂.le, div_le_iff₀ hy₂] at h; linarith
    have him : (σ₂ (c : K) * z₂.im) ^ 2 ≤ R ^ 2 * z₂.im := by
      have h := sq_le b1
      rw [mul_pow, Real.sq_sqrt hy₂.le] at h
      calc (σ₂ (c : K) * z₂.im) ^ 2 = (z₂.im * σ₂ (c : K) ^ 2) * z₂.im := by ring
        _ ≤ R ^ 2 * z₂.im := mul_le_mul_of_nonneg_right h hy₂.le
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linarith [hre, him]

private lemma fractionalIdeal_zbasis2 (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2)
    (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hJ : J ≠ 0) :
    ∃ e₁ e₂ : K, LinearIndependent ℚ ![e₁, e₂] ∧
      ∀ x : K, x ∈ J ↔ ∃ m n : ℤ, x = (m : K) * e₁ + (n : K) * e₂ := by
  rcases FractionalIdeal.exists_eq_spanSingleton_mul J with ⟨a, I, ha, hJI⟩
  have hI_ne : I ≠ ⊥ := fun h => hJ (by simp [hJI, h])
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hI_ne with ⟨c, hcI, hc0⟩
  let IZ : Submodule ℤ (𝓞 K) := I.restrictScalars ℤ
  let bO := ringOfIntegersBasis2 K hdeg
  obtain ⟨n, bI⟩ := Submodule.basisOfPid bO IZ
  have hn_le : n ≤ 2 := by
    have hli' := bI.linearIndependent.map' IZ.subtype IZ.ker_subtype
    have := hli'.fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis bO, Fintype.card_fin, Fintype.card_fin] at this
  have h2_le : 2 ≤ n := by
    have h1 : c * bO 0 ∈ IZ := I.mul_mem_right (bO 0) hcI
    have h2 : c * bO 1 ∈ IZ := I.mul_mem_right (bO 1) hcI
    have hliZ : LinearIndependent ℤ ![ (⟨c * bO 0, h1⟩ : IZ), ⟨c * bO 1, h2⟩ ] := by
      rw [LinearIndependent.pair_iff]; intro r s hrs
      have hO : c * (r • bO 0 + s • bO 1) = 0 := by
        have := congrArg Subtype.val hrs
        simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] at this
        simp only [zsmul_eq_mul] at this ⊢; linear_combination this
      have hrs0 := (mul_eq_zero.mp hO).resolve_left hc0
      have hf := Fintype.linearIndependent_iff.mp bO.linearIndependent ![r, s]
        (by rw [Fin.sum_univ_two]; exact hrs0)
      exact ⟨hf 0, hf 1⟩
    have := hliZ.fintype_card_le_finrank
    rw [Module.finrank_eq_card_basis bI, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  have hn2 : n = 2 := le_antisymm hn_le h2_le
  let b2 : Module.Basis (Fin 2) ℤ IZ := bI.reindex (finCongr hn2)
  have ha0 : (a : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr (ha)
  have ha_inv : (a : K)⁻¹ ≠ 0 := inv_ne_zero ha0
  let e₁ : K := (a : K)⁻¹ * ((b2 0 : 𝓞 K) : K)
  let e₂ : K := (a : K)⁻¹ * ((b2 1 : 𝓞 K) : K)
  have hliZ : LinearIndependent ℤ ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]; intro r s hrs
    have hK : ((r • (b2 0 : 𝓞 K) + s • (b2 1 : 𝓞 K) : 𝓞 K) : K) = 0 := by
      push_cast; simp only [zsmul_eq_mul]
      apply mul_left_cancel₀ ha_inv
      rw [mul_zero]; dsimp only [e₁, e₂] at hrs
      simp only [zsmul_eq_mul] at hrs; linear_combination hrs
    have hIZ : r • b2 0 + s • b2 1 = 0 := Subtype.ext (Subtype.ext hK)
    have hf := Fintype.linearIndependent_iff.mp b2.linearIndependent ![r, s]
      (by rw [Fin.sum_univ_two]; exact hIZ)
    exact ⟨hf 0, hf 1⟩
  refine ⟨e₁, e₂, zli_to_qli hliZ, fun x => ?_⟩
  have hmemJ : x ∈ FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (a : K)⁻¹ *
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ↔ ∃ y ∈ I, x = (a : K)⁻¹ * (y : K) := by
    constructor
    · intro hx
      have hax : (a : K) * x ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        have h1 := FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mem_spanSingleton_self (nonZeroDivisors (𝓞 K)) (a : K)) hx
        rwa [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
          mul_inv_cancel₀ ha0, FractionalIdeal.spanSingleton_one, one_mul] at h1
      rw [FractionalIdeal.mem_coeIdeal] at hax; rcases hax with ⟨y, hy, he⟩
      have he' : (y : K) = (a : K) * x := he
      exact ⟨y, hy, by rw [he', ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]⟩
    · rintro ⟨y, hy, rfl⟩
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
        (by rw [FractionalIdeal.mem_coeIdeal]; exact ⟨y, hy, rfl⟩)
  rw [hJI, hmemJ]; constructor
  · rintro ⟨y, hy, rfl⟩
    let yI : IZ := ⟨y, hy⟩
    refine ⟨b2.repr yI 0, b2.repr yI 1, ?_⟩
    have hsum := (b2.sum_repr yI).symm; rw [Fin.sum_univ_two] at hsum
    have hO : y = b2.repr yI 0 • (b2 0 : 𝓞 K) + b2.repr yI 1 • (b2 1 : 𝓞 K) :=
      congrArg Subtype.val hsum
    have hK : (y : K) = (b2.repr yI 0 : K) * ((b2 0 : 𝓞 K) : K) +
        (b2.repr yI 1 : K) * ((b2 1 : 𝓞 K) : K) := by
      conv_lhs => rw [hO]
      push_cast; simp [zsmul_eq_mul]
    rw [hK]; dsimp only [e₁, e₂]; ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨m • (b2 0 : 𝓞 K) + n • (b2 1 : 𝓞 K),
      I.add_mem (IZ.smul_mem m (b2 0).2) (IZ.smul_mem n (b2 1).2), ?_⟩
    dsimp only [e₁, e₂]; push_cast; simp only [zsmul_eq_mul]; ring

private structure CuspPacket (K : Type*) [Field K] [NumberField K]
    (σ₁ σ₂ : K →+* ℝ) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))) where
  g₁ : Matrix (Fin 2) (Fin 2) ℝ
  g₂ : Matrix (Fin 2) (Fin 2) ℝ
  hg₁ : g₁.det = 1
  hg₂ : g₂.det = 1
  v₁ : ℝ × ℝ
  v₂ : ℝ × ℝ
  hdet_v : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0
  c_dual : ℝ
  hc_dual : 0 < c_dual
  hdual : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
    let Δ := v₁.1 * v₂.2 - v₁.2 * v₂.1
    c_dual ≤ |((m : ℝ) * (v₂.2 / Δ) + (n : ℝ) * (-(v₁.2 / Δ))) *
              ((m : ℝ) * (-(v₂.1 / Δ)) + (n : ℝ) * (v₁.1 / Δ))|
  u₀ : ℝ
  hu₀ : 1 < u₀
  umat : Matrix (Fin 2) (Fin 2) ℤ
  humat_det : |umat.det| = 1
  humat_v1 : (u₀ * v₁.1, u₀⁻¹ * v₁.2) =
    ((umat 0 0 : ℝ) * v₁.1 + (umat 0 1 : ℝ) * v₂.1,
     (umat 0 0 : ℝ) * v₁.2 + (umat 0 1 : ℝ) * v₂.2)
  humat_v2 : (u₀ * v₂.1, u₀⁻¹ * v₂.2) =
    ((umat 1 0 : ℝ) * v₁.1 + (umat 1 1 : ℝ) * v₂.1,
     (umat 1 0 : ℝ) * v₁.2 + (umat 1 1 : ℝ) * v₂.2)
  tr₁ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)
  htr₁ : tr₁ ∈ Γ
  htr₁_act : ∀ w ∈ OMA.S_mo_259311.H2,
    OMA.S_mo_259311.hilbertAct σ₁ σ₂ tr₁
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
      (OMA.S_mo_259311.mobius g₁ (w.1 + (v₁.1 : ℂ)),
       OMA.S_mo_259311.mobius g₂ (w.2 + (v₁.2 : ℂ)))
  tr₂ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)
  htr₂ : tr₂ ∈ Γ
  htr₂_act : ∀ w ∈ OMA.S_mo_259311.H2,
    OMA.S_mo_259311.hilbertAct σ₁ σ₂ tr₂
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
      (OMA.S_mo_259311.mobius g₁ (w.1 + (v₂.1 : ℂ)),
       OMA.S_mo_259311.mobius g₂ (w.2 + (v₂.2 : ℂ)))
  un : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)
  hun : un ∈ Γ
  hun_act : ∀ w ∈ OMA.S_mo_259311.H2,
    OMA.S_mo_259311.hilbertAct σ₁ σ₂ un
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
      (OMA.S_mo_259311.mobius g₁ ((u₀ : ℂ) * w.1),
       OMA.S_mo_259311.mobius g₂ (((u₀⁻¹ : ℝ) : ℂ) * w.2))
  hfib : ∀ B : ℝ, 1 ≤ B →
    let strip : Set (ℂ × ℂ) :=
      {w ∈ OMA.S_mo_259311.H2 |
        (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
          w.1.re = s₁ * v₁.1 + s₂ * v₂.1 ∧ w.2.re = s₁ * v₁.2 + s₂ * v₂.2) ∧
        B⁻¹ ≤ w.1.im / w.2.im ∧ w.1.im / w.2.im ≤ B ∧ 2 ≤ w.1.im * w.2.im}
    ∃ F : Finset (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)),
      ∀ w ∈ strip, ∀ γ ∈ Γ,
        OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ
          (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) ∈
          (fun w' : ℂ × ℂ =>
            (OMA.S_mo_259311.mobius g₁ w'.1, OMA.S_mo_259311.mobius g₂ w'.2)) '' strip →
        γ ∈ F

private def cuspSiegelSet {K : Type*} [Field K] [NumberField K]
    {σ₁ σ₂ : K →+* ℝ} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    (C : CuspPacket K σ₁ σ₂ Γ) (Y₀ : ℝ) : Set (ℂ × ℂ) :=
  {w ∈ OMA.S_mo_259311.H2 |
    (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
      w.1.re = s₁ * C.v₁.1 + s₂ * C.v₂.1 ∧ w.2.re = s₁ * C.v₁.2 + s₂ * C.v₂.2) ∧
    1 ≤ w.1.im / w.2.im ∧ w.1.im / w.2.im ≤ C.u₀ ^ 2 ∧ Y₀ ≤ w.1.im * w.2.im}

private lemma map_det2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) : (A.map f).det = f A.det := by
  simp [Matrix.det_fin_two]

private lemma mul2_eq {R : Type*} [CommRing R] (A B C : Matrix (Fin 2) (Fin 2) R)
    (h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = C 0 0)
    (h01 : A 0 0 * B 0 1 + A 0 1 * B 1 1 = C 0 1)
    (h10 : A 1 0 * B 0 0 + A 1 1 * B 1 0 = C 1 0)
    (h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = C 1 1) : A * B = C := by
  ext i j; fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mem_coeIdeal_iff' {K : Type*} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {x : K} :
    x ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ↔ ∃ α ∈ I, (α : K) = x :=
  FractionalIdeal.mem_coeIdeal (S := nonZeroDivisors (𝓞 K))

private lemma mem_one_frac_iff {K : Type*} [Field K] [NumberField K] {x : K} :
    x ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ↔ ∃ α : 𝓞 K, (α : K) = x :=
  FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 K))

private lemma exists_inv_bezout {K : Type*} [Field K] [NumberField K]
    {u v : 𝓞 K} (huv : (u, v) ≠ (0, 0)) :
    let I : Ideal (𝓞 K) := Ideal.span ({u, v} : Set (𝓞 K))
    let IF : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := I
    IF ≠ 0 ∧ ∃ u' v' : K, u' ∈ IF⁻¹ ∧ v' ∈ IF⁻¹ ∧ (u : K) * v' - (v : K) * u' = 1 := by
  intro I IF
  have hI_ne : I ≠ ⊥ := by
    intro h0
    apply huv
    have hu : u = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (by simp))
    have hv : v = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span (by simp))
    exact Prod.ext hu hv
  have hIF_ne : IF ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hI_ne
  refine ⟨hIF_ne, ?_⟩
  have h1 : (1 : K) ∈ (IF * IF⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    rw [mul_inv_cancel₀ hIF_ne]; exact mem_one_frac_iff.mpr ⟨1, map_one _⟩
  have h1' : (1 : K) ∈ IF.coeToSubmodule * IF⁻¹.coeToSubmodule := by
    rwa [← FractionalIdeal.coe_mul]
  let P : K → Prop := fun x => ∃ a b : K, a ∈ IF⁻¹ ∧ b ∈ IF⁻¹ ∧ x = (u : K) * a + (v : K) * b
  have hP1 : P 1 := by
    refine Submodule.mul_induction_on h1' (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · obtain ⟨α, hαI, rfl⟩ : ∃ α ∈ I, (α : K) = x := mem_coeIdeal_iff'.mp hx
      obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.mp hαI
      refine ⟨r • y, s • y, IF⁻¹.coeToSubmodule.smul_mem r hy,
        IF⁻¹.coeToSubmodule.smul_mem s hy, ?_⟩
      simp only [Algebra.smul_def]; push_cast; ring
    · rcases hx with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
      rcases hy with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      exact ⟨a₁ + a₂, b₁ + b₂, IF⁻¹.coeToSubmodule.add_mem ha₁ ha₂,
        IF⁻¹.coeToSubmodule.add_mem hb₁ hb₂, by ring⟩
  rcases hP1 with ⟨a, b, ha, hb, heq⟩
  exact ⟨-b, a, IF⁻¹.coeToSubmodule.neg_mem hb, ha, by linear_combination -heq⟩

private lemma lift_sl2_of_mem_one {K : Type*} [Field K] [NumberField K]
    (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1)
    (hent : ∀ i j : Fin 2, A i j ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    ∃ δ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K),
      δ.1.map (algebraMap (𝓞 K) K) = A := by
  choose M hM using fun i j => mem_one_frac_iff.mp (hent i j)
  have hMdet : (Matrix.of M).det = 1 := by
    apply Subtype.ext
    have := congrArg Matrix.det (Matrix.ext fun i j => hM i j : (Matrix.of M).map (algebraMap (𝓞 K) K) = A)
    rw [map_det2 (algebraMap (𝓞 K) K), hdet] at this
    exact this
  exact ⟨⟨Matrix.of M, hMdet⟩, Matrix.ext fun i j => hM i j⟩

private lemma unipotent_pow_nat {K : Type*} [Field K] (f : K) :
    ∀ n : ℕ, (!![(1 : K), f; 0, 1]) ^ n = !![(1 : K), (n : K) * f; 0, 1]
  | 0 => by ext i j; fin_cases i <;> fin_cases j <;> simp
  | n + 1 => by
    rw [pow_succ, unipotent_pow_nat f n, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> (simp; try ring)

private lemma diag_pow_nat {K : Type*} [Field K] (a b : K) :
    ∀ n : ℕ, (!![a, (0 : K); 0, b]) ^ n = !![a ^ n, (0 : K); 0, b ^ n]
  | 0 => by ext i j; fin_cases i <;> fin_cases j <;> simp
  | n + 1 => by
    rw [pow_succ, diag_pow_nat a b n, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]

private lemma abs_mem_annulus_of_pow4_ratio {a B r r' : ℝ} (ha : a ≠ 0) (hB : 1 ≤ B)
    (hr : B⁻¹ ≤ r ∧ r ≤ B) (hr' : B⁻¹ ≤ r' ∧ r' ≤ B) (heq : r' = a ^ 4 * r) :
    B⁻¹ ≤ |a| ∧ |a| ≤ B := by
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hrp : 0 < r := lt_of_lt_of_le (inv_pos.mpr hBp) hr.1
  have ha4 : (|a| ^ 2) ^ 2 = a ^ 4 := by rw [sq_abs]; ring
  constructor
  · by_contra hlt
    have hlt' : |a| < B⁻¹ := lt_of_not_ge hlt
    have hap : 0 < |a| := abs_pos.mpr ha
    have hbi : 0 < B⁻¹ := inv_pos.mpr hBp
    have hbi1 : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    have hs1 : |a| ^ 2 < (B⁻¹) ^ 2 := pow_lt_pow_left₀ hlt' hap.le two_ne_zero
    have hs2 : a ^ 4 < (B⁻¹) ^ 2 := by
      rw [← ha4]
      exact (pow_lt_pow_left₀ hs1 (sq_nonneg _) two_ne_zero).trans_le
        (by have : (B⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hbi.le hbi1
            simpa [sq] using mul_le_of_le_one_right (sq_nonneg B⁻¹) this)
    have h1 : r' < (B⁻¹) ^ 2 * B := by
      rw [heq]; exact (mul_lt_mul_of_pos_right hs2 hrp).trans_le
        (mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _))
    rw [sq, inv_mul_cancel_right₀ hBp.ne'] at h1
    linarith [hr'.1]
  · by_contra hgt
    have hgt' : B < |a| := lt_of_not_ge hgt
    have hs1 : B ^ 2 < |a| ^ 2 := pow_lt_pow_left₀ hgt' hBp.le two_ne_zero
    have hs2 : B ^ 2 < a ^ 4 := by
      rw [← ha4]
      have hB4 : B ^ 2 ≤ (B ^ 2) ^ 2 := by
        simpa [sq] using le_mul_of_one_le_right (sq_nonneg B) (one_le_pow₀ (n := 2) hB)
      exact hB4.trans_lt (pow_lt_pow_left₀ hs1 (sq_nonneg B) two_ne_zero)
    have h1 : B ^ 2 * B⁻¹ < r' := by
      rw [heq]; exact (mul_le_mul_of_nonneg_left hr.1 (sq_nonneg B)).trans_lt
        (mul_lt_mul_of_pos_right hs2 hrp)
    rw [sq, mul_inv_cancel_right₀ hBp.ne'] at h1
    linarith [hr'.2]

private lemma cusp_un_zpow {K : Type*} [Field K] [NumberField K]
    {σ₁ σ₂ : K →+* ℝ} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    (C : CuspPacket K σ₁ σ₂ Γ) (k : ℤ) {w : ℂ × ℂ} (hw : w ∈ OMA.S_mo_259311.H2) :
    OMA.S_mo_259311.hilbertAct σ₁ σ₂ (C.un ^ k)
      (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) =
    (OMA.S_mo_259311.mobius C.g₁ (((C.u₀ ^ k : ℝ) : ℂ) * w.1),
     OMA.S_mo_259311.mobius C.g₂ (((C.u₀ ^ (-k) : ℝ) : ℂ) * w.2)) := by
  have hCu0_pos : 0 < C.u₀ := lt_trans zero_lt_one C.hu₀
  have hnat : ∀ (n : ℕ) {w : ℂ × ℂ}, w ∈ OMA.S_mo_259311.H2 →
      OMA.S_mo_259311.hilbertAct σ₁ σ₂ (C.un ^ n)
        (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) =
      (OMA.S_mo_259311.mobius C.g₁ (((C.u₀ ^ n : ℝ) : ℂ) * w.1),
       OMA.S_mo_259311.mobius C.g₂ ((((C.u₀⁻¹) ^ n : ℝ) : ℂ) * w.2)) := by
    intro n; induction n with
    | zero => intro w _; simp [Mo259311.hilbertAct_one]
    | succ n ih =>
      intro w hw
      have hwn : (((C.u₀ ^ n : ℝ) : ℂ) * w.1, (((C.u₀⁻¹) ^ n : ℝ) : ℂ) * w.2) ∈
          OMA.S_mo_259311.H2 :=
        ⟨by dsimp only; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]; exact mul_pos (pow_pos hCu0_pos n) hw.1,
         by dsimp only; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]; exact mul_pos (pow_pos (inv_pos.mpr hCu0_pos) n) hw.2⟩
      have hgm : (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) ∈
          OMA.S_mo_259311.H2 :=
        ⟨Mo259311.mobius_mem_UH C.hg₁ hw.1, Mo259311.mobius_mem_UH C.hg₂ hw.2⟩
      rw [pow_succ', Mo259311.hilbertAct_mul _ _ _ _ hgm, ih hw, C.hun_act _ hwn]
      simp [pow_succ', mul_assoc]
  cases k with
  | ofNat n => simpa [inv_zpow] using hnat n hw
  | negSucc n =>
    let w' : ℂ × ℂ := (((C.u₀ ^ (Int.negSucc n) : ℝ) : ℂ) * w.1,
                       (((C.u₀ ^ (-Int.negSucc n) : ℝ) : ℂ) * w.2))
    have hw' : w' ∈ OMA.S_mo_259311.H2 :=
      ⟨by dsimp only [w']; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]; exact mul_pos (zpow_pos hCu0_pos _) hw.1,
       by dsimp only [w']; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]; exact mul_pos (zpow_pos hCu0_pos _) hw.2⟩
    have hback_eq : OMA.S_mo_259311.hilbertAct σ₁ σ₂ (C.un ^ (n + 1))
        (OMA.S_mo_259311.mobius C.g₁ w'.1, OMA.S_mo_259311.mobius C.g₂ w'.2) =
        (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) := by
      rw [hnat (n + 1) hw']; dsimp only [w']
      have e1 : C.u₀ ^ (n + 1) * C.u₀ ^ (Int.negSucc n) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ hCu0_pos.ne']; simp [Int.negSucc_eq]
      have e2 : (C.u₀⁻¹) ^ (n + 1) * C.u₀ ^ (-Int.negSucc n) = 1 := by
        rw [inv_pow, ← zpow_neg_coe_of_pos _ (Nat.succ_pos n), ← zpow_add₀ hCu0_pos.ne']
        simp [Int.negSucc_eq]
      simp only [← mul_assoc, ← Complex.ofReal_mul, e1, e2, Complex.ofReal_one, one_mul]
    have hgm' : (OMA.S_mo_259311.mobius C.g₁ w'.1, OMA.S_mo_259311.mobius C.g₂ w'.2) ∈
        OMA.S_mo_259311.H2 :=
      ⟨Mo259311.mobius_mem_UH C.hg₁ hw'.1, Mo259311.mobius_mem_UH C.hg₂ hw'.2⟩
    rw [← hback_eq, zpow_negSucc, ← Mo259311.hilbertAct_mul _ _ _ _ hgm',
      inv_mul_cancel, Mo259311.hilbertAct_one]

private lemma cusp_tr_zpow {K : Type*} [Field K] [NumberField K]
    {σ₁ σ₂ : K →+* ℝ} {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℝ} (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1)
    (tr : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) (v : ℝ × ℝ)
    (hact : ∀ w ∈ OMA.S_mo_259311.H2,
      OMA.S_mo_259311.hilbertAct σ₁ σ₂ tr
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
      (OMA.S_mo_259311.mobius g₁ (w.1 + (v.1 : ℂ)),
       OMA.S_mo_259311.mobius g₂ (w.2 + (v.2 : ℂ))))
    (m : ℤ) {w : ℂ × ℂ} (hw : w ∈ OMA.S_mo_259311.H2) :
    OMA.S_mo_259311.hilbertAct σ₁ σ₂ (tr ^ m)
      (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
    (OMA.S_mo_259311.mobius g₁ (w.1 + (((m : ℝ) * v.1 : ℝ) : ℂ)),
     OMA.S_mo_259311.mobius g₂ (w.2 + (((m : ℝ) * v.2 : ℝ) : ℂ))) := by
  have hnat : ∀ (n : ℕ) {w : ℂ × ℂ}, w ∈ OMA.S_mo_259311.H2 →
      OMA.S_mo_259311.hilbertAct σ₁ σ₂ (tr ^ n)
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
      (OMA.S_mo_259311.mobius g₁ (w.1 + (((n : ℝ) * v.1 : ℝ) : ℂ)),
       OMA.S_mo_259311.mobius g₂ (w.2 + (((n : ℝ) * v.2 : ℝ) : ℂ))) := by
    intro n; induction n with
    | zero => intro w _; simp [Mo259311.hilbertAct_one]
    | succ n ih =>
      intro w hw
      have hwn : (w.1 + (((n : ℝ) * v.1 : ℝ) : ℂ), w.2 + (((n : ℝ) * v.2 : ℝ) : ℂ)) ∈
          OMA.S_mo_259311.H2 := ⟨by simpa using hw.1, by simpa using hw.2⟩
      have hgm : (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) ∈
          OMA.S_mo_259311.H2 :=
        ⟨Mo259311.mobius_mem_UH hg₁ hw.1, Mo259311.mobius_mem_UH hg₂ hw.2⟩
      rw [pow_succ', Mo259311.hilbertAct_mul _ _ _ _ hgm, ih hw, hact _ hwn]
      congr 1 <;> congr 1 <;> (push_cast; ring)
  cases m with
  | ofNat n => simpa using hnat n hw
  | negSucc n =>
    let w' : ℂ × ℂ := (w.1 + ((((Int.negSucc n : ℤ) : ℝ) * v.1 : ℝ) : ℂ),
                       w.2 + ((((Int.negSucc n : ℤ) : ℝ) * v.2 : ℝ) : ℂ))
    have hw' : w' ∈ OMA.S_mo_259311.H2 := ⟨by simpa [w'] using hw.1, by simpa [w'] using hw.2⟩
    have hback : OMA.S_mo_259311.hilbertAct σ₁ σ₂ (tr ^ (n + 1))
        (OMA.S_mo_259311.mobius g₁ w'.1, OMA.S_mo_259311.mobius g₂ w'.2) =
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) := by
      rw [hnat (n + 1) hw']; dsimp only [w']
      congr 1 <;> congr 1 <;> (simp only [Int.negSucc_eq]; push_cast; ring)
    have hgm' : (OMA.S_mo_259311.mobius g₁ w'.1, OMA.S_mo_259311.mobius g₂ w'.2) ∈
        OMA.S_mo_259311.H2 :=
      ⟨Mo259311.mobius_mem_UH hg₁ hw'.1, Mo259311.mobius_mem_UH hg₂ hw'.2⟩
    rw [← hback, zpow_negSucc, ← Mo259311.hilbertAct_mul _ _ _ _ hgm',
      inv_mul_cancel, Mo259311.hilbertAct_one]

private lemma cusp_packet_finite_fiber {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂)
    (hnorm_ge1 : ∀ α : 𝓞 K, α ≠ 0 → (1 : ℝ) ≤ |σ₁ (α : K) * σ₂ (α : K)|)
    (_ : ∀ e₁ e₂ : K, LinearIndependent ℚ ![e₁, e₂] →
      σ₁ e₁ * σ₂ e₂ - σ₂ e₁ * σ₁ e₂ ≠ 0)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)))
    (IF : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hIF_ne : IF ≠ 0)
    (hIF_le1 : ∀ {z : K}, z ∈ IF → z ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (urc vrc : 𝓞 K) (u'rc v'rc : K)
    (hu_mem : (urc : K) ∈ IF) (hv_mem : (vrc : K) ∈ IF)
    (hu'_mem : u'rc ∈ IF⁻¹) (hv'_mem : v'rc ∈ IF⁻¹)
    (r : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))
    (pm pmi : Matrix (Fin 2) (Fin 2) K)
    (hpm_def : pm = ((r⁻¹ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) :
        Matrix (Fin 2) (Fin 2) (𝓞 K)).map (algebraMap (𝓞 K) K) *
        !![(urc : K), u'rc; (vrc : K), v'rc])
    (hpmi_def : pmi = !![v'rc, -u'rc; -(vrc : K), (urc : K)] *
        ((r : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) :
        Matrix (Fin 2) (Fin 2) (𝓞 K)).map (algebraMap (𝓞 K) K))
    (hpm_det : pm.det = 1) (hpm_mul : pm * pmi = 1) (hpmi_mul : pmi * pm = 1)
    (f₁ f₂ : K) (hf_qli : LinearIndependent ℚ ![f₁, f₂])
    (hf_mem : ∀ x : K, x ∈ (IF ^ 2)⁻¹ ↔ ∃ a b : ℤ, x = (a : K) * f₁ + (b : K) * f₂)
    (v₁ v₂ : ℝ × ℝ) (B : ℝ) (hB : 1 ≤ B) :
    let g₁ := pm.map σ₁
    let g₂ := pm.map σ₂
    ∃ F : Finset (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)),
      ∀ w : ℂ × ℂ,
        (w ∈ OMA.S_mo_259311.H2 ∧
          (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
            w.1.re = s₁ * v₁.1 + s₂ * v₂.1 ∧ w.2.re = s₁ * v₁.2 + s₂ * v₂.2) ∧
          B⁻¹ ≤ w.1.im / w.2.im ∧ w.1.im / w.2.im ≤ B ∧ 2 ≤ w.1.im * w.2.im) →
        ∀ γ ∈ Γ,
          OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ
            (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) ∈
            (fun w' : ℂ × ℂ => (OMA.S_mo_259311.mobius g₁ w'.1,
                                OMA.S_mo_259311.mobius g₂ w'.2)) ''
            {w' : ℂ × ℂ | w' ∈ OMA.S_mo_259311.H2 ∧
              (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
                w'.1.re = s₁ * v₁.1 + s₂ * v₂.1 ∧ w'.2.re = s₁ * v₁.2 + s₂ * v₂.2) ∧
              B⁻¹ ≤ w'.1.im / w'.2.im ∧ w'.1.im / w'.2.im ≤ B ∧
              2 ≤ w'.1.im * w'.2.im} →
          γ ∈ F := by
  intro g₁ g₂
  let toK : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) → Matrix (Fin 2) (Fin 2) K :=
    fun δ => (δ : Matrix (Fin 2) (Fin 2) (𝓞 K)).map (algebraMap (𝓞 K) K)
  have toK_mul : ∀ a b, toK (a * b) = toK a * toK b := fun a b =>
    map_mul ((algebraMap (𝓞 K) K).mapMatrix) (a : Matrix (Fin 2) (Fin 2) (𝓞 K)) b
  have toK_det : ∀ a, (toK a).det = 1 := fun a => by
    dsimp only [toK]; rw [map_det2 (algebraMap (𝓞 K) K), a.2, map_one]
  have toK_inv_mul : ∀ a, toK a⁻¹ * toK a = 1 := fun a => by
    rw [← toK_mul, inv_mul_cancel]; exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
  have toK_mul_inv : ∀ a, toK a * toK a⁻¹ = 1 := fun a => by
    rw [← toK_mul, mul_inv_cancel]; exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
  have map_mul_σ : ∀ (σ : K →+* ℝ) (A B : Matrix (Fin 2) (Fin 2) K),
      (A * B).map σ = A.map σ * B.map σ := fun σ A B => map_mul σ.mapMatrix A B
  have mem1_int : ∀ α : 𝓞 K, (α : K) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    fun α => mem_one_frac_iff.mpr ⟨α, rfl⟩
  have mem1_of_pair : ∀ {x y : K}, x ∈ IF → y ∈ IF⁻¹ →
      x * y ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := fun hx hy => by
    rw [← mul_inv_cancel₀ hIF_ne]; exact FractionalIdeal.mul_mem_mul hx hy
  let pcl : Matrix (Fin 2) (Fin 2) K := !![(urc : K), u'rc; (vrc : K), v'rc]
  let pcl_inv : Matrix (Fin 2) (Fin 2) K := !![v'rc, -u'rc; -(vrc : K), (urc : K)]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let strip : Set (ℂ × ℂ) := {w | w ∈ OMA.S_mo_259311.H2 ∧
    (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
      w.1.re = s₁ * v₁.1 + s₂ * v₂.1 ∧ w.2.re = s₁ * v₁.2 + s₂ * v₂.2) ∧
    B⁻¹ ≤ w.1.im / w.2.im ∧ w.1.im / w.2.im ≤ B ∧ 2 ≤ w.1.im * w.2.im}
  let L₁ : ℝ := |v₁.1| + |v₂.1|
  let L₂ : ℝ := |v₁.2| + |v₂.2|
  let R_tr : ℝ := B * (1 + B ^ 2) * max L₁ L₂
  let S_u : Set (𝓞 K)ˣ := {α | B⁻¹ ≤ |σ₁ (α : K)| ∧ |σ₁ (α : K)| ≤ B}
  have hSu_fin : S_u.Finite := finite_units_annulus K hdeg σ₁ σ₂ hne hB_pos
  let S_t : Set (ℤ × ℤ) := {mn |
    |(mn.1 : ℝ) * σ₁ f₁ + (mn.2 : ℝ) * σ₁ f₂| ≤ R_tr ∧
    |(mn.1 : ℝ) * σ₂ f₁ + (mn.2 : ℝ) * σ₂ f₂| ≤ R_tr}
  have hSt_fin : S_t.Finite :=
    finite_zspan_bounded K hdeg σ₁ σ₂ hne hf_qli R_tr
  let S_good : Set (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) :=
    {γ | ∃ w ∈ strip,
      OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ
        (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) ∈
        (fun w' : ℂ × ℂ =>
          (OMA.S_mo_259311.mobius g₁ w'.1, OMA.S_mo_259311.mobius g₂ w'.2)) '' strip}
  have hclass : ∀ γ ∈ S_good, ∃ α ∈ S_u, ∃ mn ∈ S_t,
      pmi * toK γ * pm =
        !![(α : K), (mn.1 : K) * f₁ + (mn.2 : K) * f₂; 0, ((α : K))⁻¹] := by
    rintro γ ⟨w, hw, w', hw', heq⟩
    let qm : Matrix (Fin 2) (Fin 2) K := pmi * toK γ * pm
    have hqm_det : qm.det = 1 := by
      have h1 : (pmi).det * (pm).det = 1 := by
        rw [← Matrix.det_mul, hpmi_mul, Matrix.det_one]
      simp only [qm, Matrix.det_mul, toK_det, mul_one]; exact h1
    have hqm_act : OMA.S_mo_259311.mobius (qm.map σ₁) w.1 = w'.1 ∧
        OMA.S_mo_259311.mobius (qm.map σ₂) w.2 = w'.2 := by
      have apply_inv : ∀ (σ : K →+* ℝ) {z₁ z₂ : ℂ}, 0 < z₁.im → 0 < z₂.im →
          OMA.S_mo_259311.mobius (γ.1.map (σ ∘ algebraMap (𝓞 K) K))
            (OMA.S_mo_259311.mobius ((pm).map σ) z₁) =
          OMA.S_mo_259311.mobius ((pm).map σ) z₂ →
          OMA.S_mo_259311.mobius (qm.map σ) z₁ = z₂ := by
        intro σ z₁ z₂ hz₁ hz₂ he
        have hpinv_d : ((pmi).map σ).det = 1 := by
          have h1 : (pmi).det * (pm).det = 1 := by
            rw [← Matrix.det_mul, hpmi_mul, Matrix.det_one]
          rw [hpm_det, mul_one] at h1; rw [map_det2 σ, h1, map_one]
        have hp_d : ((pm).map σ).det = 1 := by
          rw [map_det2 σ, hpm_det, map_one]
        have hγ_d : ((toK γ).map σ).det = 1 := by
          rw [map_det2 σ, toK_det, map_one]
        have hmap : γ.1.map (σ ∘ algebraMap (𝓞 K) K) = (toK γ).map σ := by
          ext i j; simp [toK]
        rw [hmap, ← Mo259311.mobius_mul hp_d hz₁] at he
        have h2 := congrArg (OMA.S_mo_259311.mobius ((pmi).map σ)) he
        rw [← Mo259311.mobius_mul (by rw [Matrix.det_mul, hγ_d, hp_d, one_mul]) hz₁,
          ← Mo259311.mobius_mul hp_d hz₂,
          ← map_mul_σ σ (pmi) (pm), hpmi_mul,
          show (1 : Matrix (Fin 2) (Fin 2) K).map σ = 1 from map_one σ.mapMatrix,
          Mo259311.mobius_one] at h2
        simpa only [qm, map_mul_σ, Matrix.mul_assoc] using h2
      exact ⟨apply_inv σ₁ hw.1.1 hw'.1.1 (congrArg Prod.fst heq).symm,
             apply_inv σ₂ hw.1.2 hw'.1.2 (congrArg Prod.snd heq).symm⟩
    let δ := r * γ * r⁻¹
    have hqm_δ : qm = pcl_inv * toK δ * pcl := by
      simp only [qm, δ, hpm_def, hpmi_def, pcl, pcl_inv, toK_mul, toK, Matrix.mul_assoc]
    let x0 : K := v'rc * (δ.1 0 0 : K) - u'rc * (δ.1 1 0 : K)
    let x1 : K := v'rc * (δ.1 0 1 : K) - u'rc * (δ.1 1 1 : K)
    let y0 : K := -(vrc : K) * (δ.1 0 0 : K) + (urc : K) * (δ.1 1 0 : K)
    let y1 : K := -(vrc : K) * (δ.1 0 1 : K) + (urc : K) * (δ.1 1 1 : K)
    have hmul_int : ∀ {S : FractionalIdeal (nonZeroDivisors (𝓞 K)) K} {s : K},
        s ∈ S → ∀ a : 𝓞 K, s * (a : K) ∈ S := fun {S} {s} hs a => by
      simpa [Algebra.smul_def, mul_comm] using S.coeToSubmodule.smul_mem a hs
    have hx0 : x0 ∈ IF⁻¹ := IF⁻¹.coeToSubmodule.sub_mem
      (hmul_int (hv'_mem) _) (hmul_int (hu'_mem) _)
    have hx1 : x1 ∈ IF⁻¹ := IF⁻¹.coeToSubmodule.sub_mem
      (hmul_int (hv'_mem) _) (hmul_int (hu'_mem) _)
    have hy0 : y0 ∈ IF := by
      have : y0 = -((vrc : K) * (δ.1 0 0 : K)) + (urc : K) * (δ.1 1 0 : K) := by
        dsimp only [y0]; ring
      rw [this]; exact IF.coeToSubmodule.add_mem
        (IF.coeToSubmodule.neg_mem (hmul_int (hv_mem) _)) (hmul_int (hu_mem) _)
    have hy1 : y1 ∈ IF := by
      have : y1 = -((vrc : K) * (δ.1 0 1 : K)) + (urc : K) * (δ.1 1 1 : K) := by
        dsimp only [y1]; ring
      rw [this]; exact IF.coeToSubmodule.add_mem
        (IF.coeToSubmodule.neg_mem (hmul_int (hv_mem) _)) (hmul_int (hu_mem) _)
    have hqm_entries : qm = !![x0 * (urc : K) + x1 * (vrc : K),
                               x0 * u'rc + x1 * v'rc;
                               y0 * (urc : K) + y1 * (vrc : K),
                               y0 * u'rc + y1 * v'rc] := by
      have h1 : pcl_inv * toK δ = !![x0, x1; y0, y1] :=
        mul2_eq _ _ _ (by dsimp [pcl_inv, toK, x0]; ring) (by dsimp [pcl_inv, toK, x1]; ring)
          (by simp [pcl_inv, toK, y0]) (by simp [pcl_inv, toK, y1])
      rw [hqm_δ, h1]
      exact mul2_eq _ _ _ (by dsimp [pcl]) (by dsimp [pcl]) (by dsimp [pcl]) (by dsimp [pcl])
    have h10_int : qm 1 0 ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [hqm_entries]
      have to1 : ∀ {z : K}, z ∈ IF → z ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := hIF_le1
      have prod1 : ∀ {a b : K}, a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) → b ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) → a * b ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := fun ha hb => by
        have := FractionalIdeal.mul_mem_mul (I := (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
          (J := 1) ha hb
        rwa [mul_one] at this
      exact (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).coeToSubmodule.add_mem (prod1 (to1 hy0) (to1 (hu_mem)))
        (prod1 (to1 hy1) (to1 (hv_mem)))
    have h10_zero : qm 1 0 = 0 := by
      rcases mem_one_frac_iff.mp h10_int with ⟨c0, hc0⟩
      by_contra hne0
      have hc0_ne : c0 ≠ 0 := fun h => hne0 (by simp [← hc0, h])
      have hcn := hnorm_ge1 c0 hc0_ne
      have him_bound : ∀ (σ : K →+* ℝ) (z z' : ℂ), 0 < z.im →
          OMA.S_mo_259311.mobius (qm.map σ) z = z' → σ (c0 : K) ≠ 0 →
          z'.im ≤ 1 / (σ (c0 : K) ^ 2 * z.im) := by
        intro σ z z' hz hm hsc
        have hqd : (qm.map σ).det = 1 := by rw [map_det2 σ, hqm_det, map_one]
        have him : z'.im = z.im / Complex.normSq (((qm.map σ) 1 0 : ℂ) * z + ((qm.map σ) 1 1 : ℂ)) := by
          rw [← hm, Mo259311.mobius_im hqd hz]
        have hnsq : (σ (c0 : K) * z.im) ^ 2 ≤
            Complex.normSq (((qm.map σ) 1 0 : ℂ) * z + ((qm.map σ) 1 1 : ℂ)) := by
          have h10s : (qm.map σ) 1 0 = σ (c0 : K) := by rw [Matrix.map_apply, ← hc0]
          rw [h10s, Complex.normSq_apply]
          have himp : (((σ (c0 : K) : ℂ) * z + ((qm.map σ) 1 1 : ℂ)).im) = σ (c0 : K) * z.im := by
            simp
          rw [himp]; nlinarith [sq_nonneg (((σ (c0 : K) : ℂ) * z + ((qm.map σ) 1 1 : ℂ)).re)]
        rw [him]
        have hpos : 0 < (σ (c0 : K) * z.im) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hsc hz.ne')
        calc z.im / Complex.normSq _ ≤ z.im / (σ (c0 : K) * z.im) ^ 2 :=
              div_le_div_of_nonneg_left hz.le hpos hnsq
          _ = 1 / (σ (c0 : K) ^ 2 * z.im) := by field_simp [hsc, hz.ne']
      have hc0K : (c0 : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hc0_ne
      have hb1 := him_bound σ₁ w.1 w'.1 hw.1.1 hqm_act.1 ((map_ne_zero σ₁).mpr hc0K)
      have hb2 := him_bound σ₂ w.2 w'.2 hw.1.2 hqm_act.2 ((map_ne_zero σ₂).mpr hc0K)
      have hprod : w'.1.im * w'.2.im ≤
          1 / ((σ₁ (c0 : K) * σ₂ (c0 : K)) ^ 2 * (w.1.im * w.2.im)) := by
        calc w'.1.im * w'.2.im
            ≤ (1 / (σ₁ (c0 : K) ^ 2 * w.1.im)) * (1 / (σ₂ (c0 : K) ^ 2 * w.2.im)) :=
              mul_le_mul hb1 hb2 hw'.1.2.le (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hw.1.1.le))
          _ = 1 / ((σ₁ (c0 : K) * σ₂ (c0 : K)) ^ 2 * (w.1.im * w.2.im)) := by ring
      have hden : 2 ≤ (σ₁ (c0 : K) * σ₂ (c0 : K)) ^ 2 * (w.1.im * w.2.im) := by
        have hsq1 : 1 ≤ (σ₁ (c0 : K) * σ₂ (c0 : K)) ^ 2 := by
          rw [← sq_abs]; exact one_le_pow₀ hcn
        exact le_trans (by simpa using hw.2.2.2.2)
          (le_mul_of_one_le_left (mul_nonneg hw.1.1.le hw.1.2.le) hsq1)
      have hle_half : w'.1.im * w'.2.im ≤ 1 / 2 :=
        hprod.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hden)
      linarith [hw'.2.2.2.2]
    have h00_int : qm 0 0 ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [hqm_entries]
      have p1 : ∀ {a b}, a ∈ IF⁻¹ → b ∈ IF → a * b ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
        fun {a b} ha hb => mul_comm a b ▸ mem1_of_pair hb ha
      exact (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).coeToSubmodule.add_mem (p1 hx0 (hu_mem)) (p1 hx1 (hv_mem))
    have h11_int : qm 1 1 ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [hqm_entries]
      exact (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).coeToSubmodule.add_mem (mem1_of_pair hy0 (hu'_mem))
        (mem1_of_pair hy1 (hv'_mem))
    rcases mem_one_frac_iff.mp h00_int with ⟨α0, hα0⟩
    rcases mem_one_frac_iff.mp h11_int with ⟨β0, hβ0⟩
    have hαβK : (α0 : K) * (β0 : K) = 1 := by
      rw [hα0, hβ0]
      have hd := hqm_det; rw [Matrix.det_fin_two, h10_zero, mul_zero, sub_zero] at hd
      exact hd
    have hαβ : α0 * β0 = 1 := Subtype.ext (by exact hαβK)
    let α : (𝓞 K)ˣ := ⟨α0, β0, hαβ, mul_comm β0 α0 ▸ hαβ⟩
    have h00_eq : qm 0 0 = ((α : 𝓞 K) : K) := hα0.symm
    have h11_eq : qm 1 1 = ((α : 𝓞 K) : K)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by change (α0 : K) * qm 1 1 = 1; rwa [← hβ0])
    have hmob_ut : ∀ (σ : K →+* ℝ) (z : ℂ),
        OMA.S_mo_259311.mobius (qm.map σ) z =
          ((σ ((α : 𝓞 K) : K) ^ 2 : ℝ) : ℂ) * z +
          ((σ ((α : 𝓞 K) : K) * σ (qm 0 1) : ℝ) : ℂ) := fun σ z => by
      have ha_ne : σ ((α : 𝓞 K) : K) ≠ 0 :=
        (map_ne_zero σ).mpr (ZeroMemClass.coe_eq_zero.not.mpr α.ne_zero)
      have haC : (σ ((α : 𝓞 K) : K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
      simp only [OMA.S_mo_259311.mobius, Matrix.map_apply, h00_eq, h10_zero, h11_eq,
        map_zero, map_inv₀, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_mul]
      field_simp [haC]
    have him1 : w'.1.im = σ₁ ((α : 𝓞 K) : K) ^ 2 * w.1.im := by
      rw [← hqm_act.1, hmob_ut σ₁ w.1, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
      ring
    have him2 : w'.2.im = σ₂ ((α : 𝓞 K) : K) ^ 2 * w.2.im := by
      rw [← hqm_act.2, hmob_ut σ₂ w.2, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]
      ring
    have hα_un := unit_abs_norm_one K hdeg σ₁ σ₂ hne α
    have hσ2α_sq : σ₂ ((α : 𝓞 K) : K) ^ 2 = (σ₁ ((α : 𝓞 K) : K) ^ 2)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← mul_pow, ← sq_abs, hα_un, one_pow])
    have hσ1α_ne : σ₁ ((α : 𝓞 K) : K) ≠ 0 :=
      (map_ne_zero σ₁).mpr (ZeroMemClass.coe_eq_zero.not.mpr α.ne_zero)
    have hrat : w'.1.im / w'.2.im = σ₁ ((α : 𝓞 K) : K) ^ 4 * (w.1.im / w.2.im) := by
      rw [him1, him2, hσ2α_sq]; field_simp [hσ1α_ne, hw.1.2.ne']
    have hα_mem : α ∈ S_u := abs_mem_annulus_of_pow4_ratio hσ1α_ne hB
      ⟨hw.2.2.1, hw.2.2.2.1⟩ ⟨hw'.2.2.1, hw'.2.2.2.1⟩ hrat
    have h01_J : qm 0 1 ∈ (IF ^ 2)⁻¹ := by
      rw [← inv_pow, sq, hqm_entries]
      exact (IF⁻¹ * IF⁻¹ : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).coeToSubmodule.add_mem
        (FractionalIdeal.mul_mem_mul hx0 (hu'_mem))
        (FractionalIdeal.mul_mem_mul hx1 (hv'_mem))
    obtain ⟨m0, n0, h01_eq⟩ := (hf_mem (qm 0 1)).mp h01_J
    have re_bd : ∀ {z : ℂ × ℂ}, z ∈ strip → |z.1.re| ≤ L₁ ∧ |z.2.re| ≤ L₂ := by
      rintro z ⟨_, ⟨s₁, hs₁, s₂, hs₂, hr1, hr2⟩, _⟩
      have hs1a : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
      have hs2a : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
      refine ⟨?_, ?_⟩
      · rw [hr1]; exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
            (mul_le_of_le_one_left (abs_nonneg _) hs2a))
      · rw [hr2]; exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
            (mul_le_of_le_one_left (abs_nonneg _) hs2a))
    have trans_bd : ∀ (σ : K →+* ℝ) {z z' : ℂ},
        OMA.S_mo_259311.mobius (qm.map σ) z = z' →
        B⁻¹ ≤ |σ ((α : 𝓞 K) : K)| → |σ ((α : 𝓞 K) : K)| ≤ B →
        |z.re| ≤ max L₁ L₂ → |z'.re| ≤ max L₁ L₂ →
        |σ (qm 0 1)| ≤ R_tr := by
      intro σ z z' hm hlo hhi hzr hz'r
      have hre : z'.re = σ ((α : 𝓞 K) : K) ^ 2 * z.re + σ ((α : 𝓞 K) : K) * σ (qm 0 1) := by
        rw [← hm, hmob_ut σ z, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
        ring
      have hprod_eq : σ ((α : 𝓞 K) : K) * σ (qm 0 1) = z'.re - σ ((α : 𝓞 K) : K) ^ 2 * z.re := by
        linarith
      have ha_pos : 0 < |σ ((α : 𝓞 K) : K)| := lt_of_lt_of_le (inv_pos.mpr hB_pos) hlo
      have hmul_le : |σ ((α : 𝓞 K) : K)| * |σ (qm 0 1)| ≤ (1 + B ^ 2) * max L₁ L₂ := by
        rw [← abs_mul, hprod_eq]
        have hsq_le : σ ((α : 𝓞 K) : K) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhi 2
        calc |z'.re - σ ((α : 𝓞 K) : K) ^ 2 * z.re|
            ≤ |z'.re| + |σ ((α : 𝓞 K) : K) ^ 2 * z.re| := abs_sub _ _
          _ = |z'.re| + σ ((α : 𝓞 K) : K) ^ 2 * |z.re| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (σ ((α : 𝓞 K) : K)))]
          _ ≤ max L₁ L₂ + B ^ 2 * max L₁ L₂ :=
              add_le_add hz'r (mul_le_mul hsq_le hzr (abs_nonneg _) (sq_nonneg B))
          _ = (1 + B ^ 2) * max L₁ L₂ := by ring
      calc |σ (qm 0 1)| = |σ ((α : 𝓞 K) : K)|⁻¹ * (|σ ((α : 𝓞 K) : K)| * |σ (qm 0 1)|) := by
            field_simp [ha_pos.ne']
        _ ≤ B * ((1 + B ^ 2) * max L₁ L₂) :=
            mul_le_mul (by simpa using inv_anti₀ (inv_pos.mpr hB_pos) hlo) hmul_le
              (by positivity) hB_pos.le
        _ = R_tr := by dsimp only [R_tr]; ring
    have hσ2α_ann : B⁻¹ ≤ |σ₂ ((α : 𝓞 K) : K)| ∧ |σ₂ ((α : 𝓞 K) : K)| ≤ B := by
      have ha_pos : 0 < |σ₁ ((α : 𝓞 K) : K)| := abs_pos.mpr hσ1α_ne
      have he : |σ₂ ((α : 𝓞 K) : K)| = |σ₁ ((α : 𝓞 K) : K)|⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rwa [← abs_mul])
      rw [he]
      exact ⟨inv_anti₀ ha_pos hα_mem.2, by simpa using inv_anti₀ (inv_pos.mpr hB_pos) hα_mem.1⟩
    have hmn_mem : (m0, n0) ∈ S_t := by
      have h1 := trans_bd σ₁ hqm_act.1 hα_mem.1 hα_mem.2
        ((re_bd hw).1.trans (le_max_left _ _)) ((re_bd hw').1.trans (le_max_left _ _))
      have h2 := trans_bd σ₂ hqm_act.2 hσ2α_ann.1 hσ2α_ann.2
        ((re_bd hw).2.trans (le_max_right _ _)) ((re_bd hw').2.trans (le_max_right _ _))
      rw [h01_eq] at h1 h2
      exact ⟨by simpa using h1, by simpa using h2⟩
    refine ⟨α, hα_mem, (m0, n0), hmn_mem, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · exact h00_eq
    · exact h01_eq
    · exact h10_zero
    · exact h11_eq
  have hSg_fin : S_good.Finite := by
    let mkMat : (𝓞 K)ˣ × (ℤ × ℤ) → Matrix (Fin 2) (Fin 2) K := fun p =>
      !![((p.1 : 𝓞 K) : K), (p.2.1 : K) * f₁ + (p.2.2 : K) * f₂; 0, ((p.1 : 𝓞 K) : K)⁻¹]
    have hsub : toK '' S_good ⊆ (fun p => pm * mkMat p * pmi) '' (S_u ×ˢ S_t) := by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨α, hα, mn, hmn, heq⟩ := hclass γ hγ
      refine ⟨(α, mn), ⟨hα, hmn⟩, ?_⟩
      dsimp only [mkMat]; rw [← heq]
      calc pm * (pmi * toK γ * pm) * pmi
          = (pm * pmi) * toK γ * (pm * pmi) := by
            simp only [Matrix.mul_assoc]
        _ = toK γ := by rw [hpm_mul, Matrix.one_mul, Matrix.mul_one]
    have hfin_img : (toK '' S_good).Finite := ((hSu_fin.prod hSt_fin).image _).subset hsub
    refine Set.Finite.of_finite_image hfin_img fun a _ b _ hab =>
      Subtype.ext (Matrix.ext fun i j => Subtype.ext (by
        have hij := congrArg (fun M => M i j) hab
        dsimp only [toK, Matrix.map_apply] at hij
        exact hij))
  classical
  exact ⟨hSg_fin.toFinset, fun w hw γ _ him => hSg_fin.mem_toFinset.mpr ⟨w, hw, him⟩⟩

private lemma exists_cusp_packets (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (σ₁ σ₂ : K →+* ℝ) (hne : σ₁ ≠ σ₂)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))) (hΓ : Γ.FiniteIndex) :
    ∃ (Y₀ : ℝ) (_ : 0 < Y₀) (n : ℕ) (cusps : Fin n → CuspPacket K σ₁ σ₂ Γ),
      ∀ z ∈ OMA.S_mo_259311.H2, ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) (_ : γ ∈ Γ)
        (i : Fin n) (w : ℂ × ℂ), w ∈ cuspSiegelSet (cusps i) Y₀ ∧
          OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ z =
            (OMA.S_mo_259311.mobius (cusps i).g₁ w.1,
             OMA.S_mo_259311.mobius (cusps i).g₂ w.2) := by
  have : Γ.FiniteIndex := hΓ
  obtain ⟨M, hM, hpowM⟩ := exists_pos_pow_mem_of_finiteIndex Γ
  have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rcases real_quad_basics K hdeg σ₁ σ₂ hne with ⟨_, hnorm_ge1, ⟨η, hη1, hη_norm⟩, hdet_ne⟩
  let ε : (𝓞 K)ˣ := η ^ M
  have hε_coe : ((ε : 𝓞 K) : K) = ((η : 𝓞 K) : K) ^ M := by
    change (((η ^ M : (𝓞 K)ˣ) : 𝓞 K) : K) = _; simp
  have hεinv_coe : ((↑ε⁻¹ : 𝓞 K) : K) = ((ε : 𝓞 K) : K)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast ε.mul_inv)
  have hηinv_coe : ((↑η⁻¹ : 𝓞 K) : K) = ((η : 𝓞 K) : K)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast η.mul_inv)
  have hσ1ε_gt1 : 1 < σ₁ ((ε : 𝓞 K) : K) := by
    rw [hε_coe, map_pow]; exact one_lt_pow₀ hη1 hM.ne'
  have hσ1ε_pos : 0 < σ₁ ((ε : 𝓞 K) : K) := by linarith
  have hε_norm : σ₁ ((ε : 𝓞 K) : K) * σ₂ ((ε : 𝓞 K) : K) = 1 := by
    rw [hε_coe, map_pow, map_pow, ← mul_pow, hη_norm, one_pow]
  let u₀ : ℝ := σ₁ ((ε : 𝓞 K) : K) ^ 2
  have hu₀ : 1 < u₀ := by dsimp only [u₀]; nlinarith
  have hu₀_pos : 0 < u₀ := by linarith
  have hσ2ε_sq : σ₂ ((ε : 𝓞 K) : K) ^ 2 = u₀⁻¹ :=
    eq_inv_of_mul_eq_one_right (by dsimp only [u₀]; rw [← mul_pow, hε_norm, one_pow])
  have conj_pow : ∀ {P Q X : Matrix (Fin 2) (Fin 2) K}, P * Q = 1 → Q * P = 1 →
      ∀ n : ℕ, (P * X * Q) ^ n = P * X ^ n * Q := by
    intro P Q X hPQ hQP n
    induction n with
    | zero => simpa using hPQ.symm
    | succ n ih =>
      rw [pow_succ, ih]
      calc P * X ^ n * Q * (P * X * Q)
          = P * X ^ n * (Q * P) * X * Q := by simp only [Matrix.mul_assoc]
        _ = P * X ^ (n + 1) * Q := by rw [hQP, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  have mem1_of_pair : ∀ {IF : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}, IF ≠ 0 →
      ∀ {x y : K}, x ∈ IF → y ∈ IF⁻¹ → x * y ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    fun {IF} hIF {x} {y} hx hy => by
      rw [← mul_inv_cancel₀ hIF]; exact FractionalIdeal.mul_mem_mul hx hy
  have mem1_of_sq : ∀ {IF : FractionalIdeal (nonZeroDivisors (𝓞 K)) K}, IF ≠ 0 →
      ∀ {x y f : K}, x ∈ IF → y ∈ IF → f ∈ (IF ^ 2)⁻¹ →
        x * y * f ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    fun {IF} hIF {x} {y} {f} hx hy hf => by
      have hIF2 : IF ^ 2 ≠ 0 := pow_ne_zero 2 hIF
      rw [← mul_inv_cancel₀ hIF2]
      exact FractionalIdeal.mul_mem_mul (by rw [sq]; exact FractionalIdeal.mul_mem_mul hx hy) hf
  have mem1_int : ∀ α : 𝓞 K, (α : K) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    fun α => mem_one_frac_iff.mpr ⟨α, rfl⟩
  let pairNeBot : ∀ {u v : 𝓞 K}, (u, v) ≠ (0, 0) →
      Ideal.span ({u, v} : Set (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := fun {u} {v} huv =>
    mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 => huv (Prod.ext
      (Ideal.mem_bot.mp (by change Ideal.span ({u, v} : Set (𝓞 K)) = ⊥ at h0; rw [← h0]; exact Ideal.subset_span (by simp)))
      (Ideal.mem_bot.mp (by change Ideal.span ({u, v} : Set (𝓞 K)) = ⊥ at h0; rw [← h0]; exact Ideal.subset_span (by simp))))
  let RC := {cl : ClassGroup (𝓞 K) //
    ∃ (u v : 𝓞 K) (h : (u, v) ≠ (0, 0)),
      ClassGroup.mk0 ⟨Ideal.span ({u, v} : Set (𝓞 K)), pairNeBot h⟩ = cl}
  have : Finite RC := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype RC := Fintype.ofFinite RC
  choose u_rc v_rc huv_rc hmk_rc using fun rc : RC => rc.2
  let Q := Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) ⧸ Γ
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q := Fintype.ofFinite Q
  have hrep_ex : ∀ q : Q, ∃ r : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), (r : Q) = q :=
    fun q => QuotientGroup.mk_surjective q
  choose rep hrep using hrep_ex
  let toK : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) → Matrix (Fin 2) (Fin 2) K :=
    fun δ => δ.1.map (algebraMap (𝓞 K) K)
  have toK_mul : ∀ a b, toK (a * b) = toK a * toK b := fun a b => by
    exact Matrix.map_mul
  have toK_det : ∀ a, (toK a).det = 1 := fun a => by
    dsimp only [toK]; rw [map_det2 (algebraMap (𝓞 K) K), a.2, map_one]
  have toK_inv_mul : ∀ a, toK a⁻¹ * toK a = 1 := fun a => by
    rw [← toK_mul, inv_mul_cancel]; dsimp only [toK]
    exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
  have toK_mul_inv : ∀ a, toK a * toK a⁻¹ = 1 := fun a => by
    rw [← toK_mul, mul_inv_cancel]; dsimp only [toK]
    exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
  have hbez := fun rc : RC => exists_inv_bezout (K := K) (huv_rc rc)
  let IF_rc : RC → FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    fun rc => (Ideal.span ({u_rc rc, v_rc rc} : Set (𝓞 K)) : Ideal (𝓞 K))
  have hIF_ne : ∀ rc, IF_rc rc ≠ 0 := fun rc => (hbez rc).1
  choose u'_rc v'_rc hu'_rc hv'_rc hdet_rc using fun rc : RC => (hbez rc).2
  let pcl : RC → Matrix (Fin 2) (Fin 2) K :=
    fun rc => !![(u_rc rc : K), u'_rc rc; (v_rc rc : K), v'_rc rc]
  let pcl_inv : RC → Matrix (Fin 2) (Fin 2) K :=
    fun rc => !![v'_rc rc, -u'_rc rc; -(v_rc rc : K), (u_rc rc : K)]
  have hpcl_det : ∀ rc, (pcl rc).det = 1 := fun rc => by
    have hd := hdet_rc rc; dsimp only [pcl]; rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination hd
  have hpcl_mul : ∀ rc, pcl rc * pcl_inv rc = 1 := fun rc =>
    mul2_eq _ _ _ (by simp [pcl, pcl_inv]; linear_combination hdet_rc rc)
      (by simp [pcl, pcl_inv]; ring) (by simp [pcl, pcl_inv]; ring)
      (by simp [pcl, pcl_inv]; linear_combination hdet_rc rc)
  have hpcl_inv_mul : ∀ rc, pcl_inv rc * pcl rc = 1 := fun rc =>
    mul2_eq _ _ _ (by simp [pcl, pcl_inv]; linear_combination hdet_rc rc)
      (by simp [pcl, pcl_inv]; ring) (by simp [pcl, pcl_inv]; ring)
      (by simp [pcl, pcl_inv]; linear_combination hdet_rc rc)
  have hu_mem : ∀ rc, (u_rc rc : K) ∈ IF_rc rc := fun rc =>
    mem_coeIdeal_iff'.mpr ⟨u_rc rc, Ideal.subset_span (by simp), rfl⟩
  have hv_mem : ∀ rc, (v_rc rc : K) ∈ IF_rc rc := fun rc =>
    mem_coeIdeal_iff'.mpr ⟨v_rc rc, Ideal.subset_span (by simp), rfl⟩
  let pmat : RC × Q → Matrix (Fin 2) (Fin 2) K := fun idx => toK (rep idx.2)⁻¹ * pcl idx.1
  let pmat_inv : RC × Q → Matrix (Fin 2) (Fin 2) K := fun idx => pcl_inv idx.1 * toK (rep idx.2)
  have hpmat_det : ∀ idx, (pmat idx).det = 1 := fun idx => by
    simp [pmat, Matrix.det_mul, toK_det, hpcl_det]
  have hpmat_mul : ∀ idx, pmat idx * pmat_inv idx = 1 := fun idx => by
    dsimp only [pmat, pmat_inv]
    calc toK (rep idx.2)⁻¹ * pcl idx.1 * (pcl_inv idx.1 * toK (rep idx.2))
        = toK (rep idx.2)⁻¹ * (pcl idx.1 * pcl_inv idx.1) * toK (rep idx.2) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hpcl_mul, Matrix.mul_one, toK_inv_mul]
  have hpmat_inv_mul : ∀ idx, pmat_inv idx * pmat idx = 1 := fun idx => by
    dsimp only [pmat, pmat_inv]
    calc pcl_inv idx.1 * toK (rep idx.2) * (toK (rep idx.2)⁻¹ * pcl idx.1)
        = pcl_inv idx.1 * (toK (rep idx.2) * toK (rep idx.2)⁻¹) * pcl idx.1 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [toK_mul_inv, Matrix.mul_one, hpcl_inv_mul]
  let oneSub : Submodule (𝓞 K) K := (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).coeToSubmodule
  have hpacket : ∀ idx : RC × Q, ∃ C : CuspPacket K σ₁ σ₂ Γ,
      C.g₁ = (pmat idx).map σ₁ ∧ C.g₂ = (pmat idx).map σ₂ := fun idx => by
    let rc := idx.1; let r := rep idx.2
    let IF := IF_rc rc
    let J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K := (IF ^ 2)⁻¹
    have hJ_ne : J ≠ 0 := inv_ne_zero (pow_ne_zero 2 (hIF_ne rc))
    obtain ⟨f₁, f₂, hf_qli, hf_mem⟩ := fractionalIdeal_zbasis2 K hdeg J hJ_ne
    have hf_zli : LinearIndependent ℤ ![f₁, f₂] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have hq := LinearIndependent.pair_iff.mp hf_qli (a : ℚ) (b : ℚ)
        (by simp only [Algebra.smul_def, eq_ratCast]; push_cast; simpa [zsmul_eq_mul] using hab)
      exact ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
    let e₁ : K := (M : K) * f₁
    let e₂ : K := (M : K) * f₂
    have he_qli : LinearIndependent ℚ ![e₁, e₂] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have hq := LinearIndependent.pair_iff.mp hf_qli (a * M) (b * M)
        (by simp only [Algebra.smul_def, eq_ratCast] at hab ⊢; dsimp only [e₁, e₂] at hab
            push_cast; linear_combination hab)
      have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      exact ⟨(mul_eq_zero.mp hq.1).resolve_right hMQ, (mul_eq_zero.mp hq.2).resolve_right hMQ⟩
    obtain ⟨hΔe, c_dual, hc_dual, hdual_e⟩ :=
      dual_lattice_norm_lower_bound K hdeg σ₁ σ₂ hne he_qli
    let v₁ : ℝ × ℝ := (σ₁ e₁, σ₂ e₁)
    let v₂ : ℝ × ℝ := (σ₁ e₂, σ₂ e₂)
    have hJ_unit : ∀ (wu : (𝓞 K)ˣ) {x : K}, x ∈ J → ((wu : 𝓞 K) : K) ^ 2 * x ∈ J :=
      fun wu {x} hx => by
        have := J.coeToSubmodule.smul_mem ((wu : 𝓞 K) ^ 2) hx
        simpa [Algebra.smul_def] using this
    have hf1J : f₁ ∈ J := (hf_mem f₁).mpr ⟨1, 0, by simp⟩
    have hf2J : f₂ ∈ J := (hf_mem f₂).mpr ⟨0, 1, by simp⟩
    obtain ⟨a00, a01, ha0⟩ := (hf_mem _).mp (hJ_unit ε hf1J)
    obtain ⟨a10, a11, ha1⟩ := (hf_mem _).mp (hJ_unit ε hf2J)
    obtain ⟨b00, b01, hb0⟩ := (hf_mem _).mp (hJ_unit ε⁻¹ hf1J)
    obtain ⟨b10, b11, hb1⟩ := (hf_mem _).mp (hJ_unit ε⁻¹ hf2J)
    let umat : Matrix (Fin 2) (Fin 2) ℤ := !![a00, a01; a10, a11]
    let bmat : Matrix (Fin 2) (Fin 2) ℤ := !![b00, b01; b10, b11]
    have hub_one : bmat * umat = 1 := by
      have hε2_inv : ((ε : 𝓞 K) : K) ^ 2 * ((↑ε⁻¹ : 𝓞 K) : K) ^ 2 = 1 := by
        rw [← mul_pow, show ((ε : 𝓞 K) : K) * ((↑ε⁻¹ : 𝓞 K) : K) = 1 by exact_mod_cast ε.mul_inv, one_pow]
      have hrow0 : (b00 * a00 + b01 * a10 - 1) • f₁ + (b00 * a01 + b01 * a11) • f₂ = 0 := by
        simp only [zsmul_eq_mul]; push_cast
        calc ((b00 : K) * a00 + b01 * a10 - 1) * f₁ + (b00 * a01 + b01 * a11) * f₂
            = (b00 : K) * ((a00 : K) * f₁ + a01 * f₂) + b01 * ((a10 : K) * f₁ + a11 * f₂) - f₁ := by ring
          _ = ((ε : 𝓞 K) : K) ^ 2 * ((b00 : K) * f₁ + b01 * f₂) - f₁ := by rw [← ha0, ← ha1]; ring
          _ = (((ε : 𝓞 K) : K) ^ 2 * ((↑ε⁻¹ : 𝓞 K) : K) ^ 2 - 1) * f₁ := by rw [← hb0]; ring
          _ = 0 := by rw [hε2_inv, sub_self, zero_mul]
      have hrow1 : (b10 * a00 + b11 * a10) • f₁ + (b10 * a01 + b11 * a11 - 1) • f₂ = 0 := by
        simp only [zsmul_eq_mul]; push_cast
        calc ((b10 : K) * a00 + b11 * a10) * f₁ + (b10 * a01 + b11 * a11 - 1) * f₂
            = (b10 : K) * ((a00 : K) * f₁ + a01 * f₂) + b11 * ((a10 : K) * f₁ + a11 * f₂) - f₂ := by ring
          _ = ((ε : 𝓞 K) : K) ^ 2 * ((b10 : K) * f₁ + b11 * f₂) - f₂ := by rw [← ha0, ← ha1]; ring
          _ = (((ε : 𝓞 K) : K) ^ 2 * ((↑ε⁻¹ : 𝓞 K) : K) ^ 2 - 1) * f₂ := by rw [← hb1]; ring
          _ = 0 := by rw [hε2_inv, sub_self, zero_mul]
      rcases LinearIndependent.pair_iff.mp hf_zli _ _ hrow0 with ⟨e00, e01⟩
      rcases LinearIndependent.pair_iff.mp hf_zli _ _ hrow1 with ⟨e10, e11⟩
      have hba : bmat * umat = 1 := by
        dsimp only [umat, bmat]; rw [Matrix.mul_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> (simp; omega)
      exact hba
    have humat_det : |umat.det| = 1 := by
      have hdet1 : (bmat * umat).det = 1 := by rw [hub_one, Matrix.det_one]
      rw [Matrix.det_mul] at hdet1
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet1 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have humat_v1 : (u₀ * v₁.1, u₀⁻¹ * v₁.2) =
        ((umat 0 0 : ℝ) * v₁.1 + (umat 0 1 : ℝ) * v₂.1,
         (umat 0 0 : ℝ) * v₁.2 + (umat 0 1 : ℝ) * v₂.2) := by
      have he : ((ε : 𝓞 K) : K) ^ 2 * e₁ = (a00 : K) * e₁ + (a01 : K) * e₂ := by
        dsimp only [e₁, e₂]; linear_combination (M : K) * ha0
      have h1 := congrArg σ₁ he; have h2 := congrArg σ₂ he
      simp only [map_mul, map_add, map_pow, map_intCast] at h1 h2
      ext
      · simpa [v₁, v₂, umat, u₀] using h1
      · rw [hσ2ε_sq] at h2; simpa [v₁, v₂, umat] using h2
    have humat_v2 : (u₀ * v₂.1, u₀⁻¹ * v₂.2) =
        ((umat 1 0 : ℝ) * v₁.1 + (umat 1 1 : ℝ) * v₂.1,
         (umat 1 0 : ℝ) * v₁.2 + (umat 1 1 : ℝ) * v₂.2) := by
      have he : ((ε : 𝓞 K) : K) ^ 2 * e₂ = (a10 : K) * e₁ + (a11 : K) * e₂ := by
        dsimp only [e₁, e₂]; linear_combination (M : K) * ha1
      have h1 := congrArg σ₁ he; have h2 := congrArg σ₂ he
      simp only [map_mul, map_add, map_pow, map_intCast] at h1 h2
      ext
      · simpa [v₁, v₂, umat, u₀] using h1
      · rw [hσ2ε_sq] at h2; simpa [v₁, v₂, umat] using h2
    have mk_par : ∀ f ∈ J, ∃ tr : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), tr ∈ Γ ∧
        toK tr * pmat idx = pmat idx * !![(1 : K), (M : K) * f; 0, 1] := fun f hf => by
      let A : Matrix (Fin 2) (Fin 2) K := pcl rc * !![(1 : K), f; 0, 1] * pcl_inv rc
      have hAdet : A.det = 1 := by
        have h1 : (pcl rc).det * (pcl_inv rc).det = 1 := by
          rw [← Matrix.det_mul, hpcl_mul, Matrix.det_one]
        have hu : (!![(1 : K), f; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
        rw [show A = pcl rc * !![(1 : K), f; 0, 1] * pcl_inv rc from rfl,
          Matrix.det_mul, Matrix.det_mul, hu, mul_one]; exact h1
      have hAent : ∀ i j, A i j ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        have hAeq : A = !![1 - (u_rc rc : K) * (v_rc rc : K) * f,
                           (u_rc rc : K) * (u_rc rc : K) * f;
                           -((v_rc rc : K) * (v_rc rc : K) * f),
                           1 + (u_rc rc : K) * (v_rc rc : K) * f] := by
          have h1 : pcl rc * !![(1 : K), f; 0, 1] =
              !![(u_rc rc : K), (u_rc rc : K) * f + u'_rc rc;
                 (v_rc rc : K), (v_rc rc : K) * f + v'_rc rc] :=
            mul2_eq _ _ _ (by simp [pcl]) (by simp [pcl]) (by simp [pcl]) (by simp [pcl])
          dsimp only [A]; rw [h1]
          exact mul2_eq _ _ _ (by dsimp [pcl_inv]; linear_combination hdet_rc rc)
            (by dsimp [pcl_inv]; ring) (by dsimp [pcl_inv]; ring)
            (by dsimp [pcl_inv]; linear_combination hdet_rc rc)
        intro i j; rw [hAeq]
        have huv := mem1_of_sq (hIF_ne rc) (hu_mem rc) (hv_mem rc) hf
        have huu := mem1_of_sq (hIF_ne rc) (hu_mem rc) (hu_mem rc) hf
        have hvv := mem1_of_sq (hIF_ne rc) (hv_mem rc) (hv_mem rc) hf
        have h1 : (1 : K) ∈ oneSub := mem1_int 1
        fin_cases i <;> fin_cases j
        · exact oneSub.sub_mem h1 huv
        · exact huu
        · exact oneSub.neg_mem hvv
        · exact oneSub.add_mem h1 huv
      obtain ⟨δ₀, hδ₀⟩ := lift_sl2_of_mem_one A hAdet hAent
      let tr := (r⁻¹ * δ₀ * r) ^ M
      refine ⟨tr, hpowM _, ?_⟩
      have htrK : toK tr = pmat idx * !![(1 : K), (M : K) * f; 0, 1] * pmat_inv idx := by
        have hbase : toK (r⁻¹ * δ₀ * r) = pmat idx * !![(1 : K), f; 0, 1] * pmat_inv idx := by
          have hδK : toK δ₀ = A := hδ₀
          change toK ((r⁻¹ * δ₀) * r) = _
          rw [toK_mul, toK_mul, hδK]; dsimp only [A, pmat, pmat_inv, r, rc]; simp only [Matrix.mul_assoc]
        have hpow_toK : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) (k : ℕ),
            toK (g ^ k) = (toK g) ^ k := fun g k => by
          induction k with
          | zero => dsimp only [toK]; exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
          | succ k ih => rw [pow_succ, toK_mul, ih, pow_succ]
        rw [hpow_toK, hbase, conj_pow (hpmat_mul idx) (hpmat_inv_mul idx) M, unipotent_pow_nat]
      rw [htrK, Matrix.mul_assoc, hpmat_inv_mul idx, Matrix.mul_one]
    obtain ⟨tr₁, htr₁, htr₁_eq⟩ := mk_par f₁ hf1J
    obtain ⟨tr₂, htr₂, htr₂_eq⟩ := mk_par f₂ hf2J
    obtain ⟨un, hun, hun_eq⟩ : ∃ un : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), un ∈ Γ ∧
        toK un * pmat idx = pmat idx * !![((ε : 𝓞 K) : K), 0; 0, ((ε : 𝓞 K) : K)⁻¹] := by
      let ηK : K := ((η : 𝓞 K) : K)
      let Dη : Matrix (Fin 2) (Fin 2) K := !![ηK, 0; 0, ηK⁻¹]
      have hη_mul : ηK * ηK⁻¹ = 1 := mul_inv_cancel₀ (ZeroMemClass.coe_eq_zero.not.mpr η.ne_zero)
      let A : Matrix (Fin 2) (Fin 2) K := pcl rc * Dη * pcl_inv rc
      have hAdet : A.det = 1 := by
        have h1 : (pcl rc).det * (pcl_inv rc).det = 1 := by
          rw [← Matrix.det_mul, hpcl_mul, Matrix.det_one]
        have hD : Dη.det = 1 := by simp [Dη, Matrix.det_fin_two, hη_mul]
        rw [Matrix.det_mul, Matrix.det_mul, hD, mul_one]; exact h1
      have hAent : ∀ i j, A i j ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        have hAeq : A =
            !![(u_rc rc : K) * v'_rc rc * ηK - (v_rc rc : K) * u'_rc rc * ηK⁻¹,
               (u_rc rc : K) * u'_rc rc * (ηK⁻¹ - ηK);
               (v_rc rc : K) * v'_rc rc * (ηK - ηK⁻¹),
               (u_rc rc : K) * v'_rc rc * ηK⁻¹ - (v_rc rc : K) * u'_rc rc * ηK] := by
          dsimp only [A, Dη, pcl, pcl_inv]
          rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
          ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)
        intro i j; rw [hAeq]
        have huv' := mem1_of_pair (hIF_ne rc) (hu_mem rc) (hv'_rc rc)
        have hvu' := mem1_of_pair (hIF_ne rc) (hv_mem rc) (hu'_rc rc)
        have huu' := mem1_of_pair (hIF_ne rc) (hu_mem rc) (hu'_rc rc)
        have hvv' := mem1_of_pair (hIF_ne rc) (hv_mem rc) (hv'_rc rc)
        have hmul_o : ∀ {x : K}, x ∈ oneSub → ∀ α : 𝓞 K, x * (α : K) ∈ oneSub := fun hx α => by
          simpa [Algebra.smul_def, mul_comm] using oneSub.smul_mem α hx
        have hηi : ηK⁻¹ = ((↑η⁻¹ : 𝓞 K) : K) := hηinv_coe.symm
        fin_cases i <;> fin_cases j
        · rw [hηi]; exact oneSub.sub_mem (hmul_o huv' η) (hmul_o hvu' (↑η⁻¹))
        · have : ηK⁻¹ - ηK = ((↑η⁻¹ - (η : 𝓞 K) : 𝓞 K) : K) := by rw [hηi]; push_cast; rfl
          rw [this]; exact hmul_o huu' _
        · have : ηK - ηK⁻¹ = (((η : 𝓞 K) - ↑η⁻¹ : 𝓞 K) : K) := by rw [hηi]; push_cast; rfl
          rw [this]; exact hmul_o hvv' _
        · rw [hηi]; exact oneSub.sub_mem (hmul_o huv' (↑η⁻¹)) (hmul_o hvu' η)
      obtain ⟨δ₀, hδ₀⟩ := lift_sl2_of_mem_one A hAdet hAent
      let un := (r⁻¹ * δ₀ * r) ^ M
      refine ⟨un, hpowM _, ?_⟩
      have hpow_toK : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)) (k : ℕ),
          toK (g ^ k) = (toK g) ^ k := fun g k => by
        induction k with
        | zero => dsimp only [toK]; exact map_one ((algebraMap (𝓞 K) K).mapMatrix)
        | succ k ih => rw [pow_succ, toK_mul, ih, pow_succ]
      have hbase : toK (r⁻¹ * δ₀ * r) = pmat idx * Dη * pmat_inv idx := by
        have hδK : toK δ₀ = A := hδ₀
        change toK ((r⁻¹ * δ₀) * r) = _
        rw [toK_mul, toK_mul, hδK]; dsimp only [A, pmat, pmat_inv, r, rc]; simp only [Matrix.mul_assoc]
      have hunK : toK un = pmat idx * (Dη ^ M) * pmat_inv idx := by
        rw [hpow_toK, hbase, conj_pow (hpmat_mul idx) (hpmat_inv_mul idx) M]
      rw [hunK, Matrix.mul_assoc, hpmat_inv_mul idx, Matrix.mul_one, diag_pow_nat, inv_pow]
      change pmat idx * !![((η : 𝓞 K) : K) ^ M, 0; 0, (((η : 𝓞 K) : K) ^ M)⁻¹] =
        pmat idx * !![((ε : 𝓞 K) : K), 0; 0, ((ε : 𝓞 K) : K)⁻¹]
      rw [hε_coe]
    let g₁ := (pmat idx).map σ₁
    let g₂ := (pmat idx).map σ₂
    have hg₁ : g₁.det = 1 := by dsimp only [g₁]; rw [map_det2 σ₁, hpmat_det idx, map_one]
    have hg₂ : g₂.det = 1 := by dsimp only [g₂]; rw [map_det2 σ₂, hpmat_det idx, map_one]
    have map_mul_σ : ∀ (σ : K →+* ℝ) (A B : Matrix (Fin 2) (Fin 2) K),
        (A * B).map σ = A.map σ * B.map σ := fun σ A B =>
      map_mul σ.mapMatrix A B
    have act_conj : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))
        (X : Matrix (Fin 2) (Fin 2) K), X.det = 1 → toK g * pmat idx = pmat idx * X →
        ∀ w ∈ OMA.S_mo_259311.H2,
          OMA.S_mo_259311.hilbertAct σ₁ σ₂ g
            (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
          (OMA.S_mo_259311.mobius g₁ (OMA.S_mo_259311.mobius (X.map σ₁) w.1),
           OMA.S_mo_259311.mobius g₂ (OMA.S_mo_259311.mobius (X.map σ₂) w.2)) := by
      intro g X hXd heq w hw
      have hmap : ∀ σ : K →+* ℝ, g.1.map (σ ∘ algebraMap (𝓞 K) K) = (toK g).map σ :=
        fun σ => by ext i j; simp [toK]
      have hXdσ : ∀ σ : K →+* ℝ, (X.map σ).det = 1 := fun σ => by
        rw [map_det2 σ, hXd, map_one]
      dsimp only [OMA.S_mo_259311.hilbertAct]
      rw [hmap σ₁, hmap σ₂,
        ← Mo259311.mobius_mul hg₁ hw.1,
        ← Mo259311.mobius_mul hg₂ hw.2,
        ← map_mul_σ σ₁, ← map_mul_σ σ₂, heq, map_mul_σ σ₁, map_mul_σ σ₂,
        Mo259311.mobius_mul (hXdσ σ₁) hw.1,
        Mo259311.mobius_mul (hXdσ σ₂) hw.2]
    have mob_trans : ∀ (t : ℝ) (z : ℂ),
        OMA.S_mo_259311.mobius !![(1 : ℝ), t; 0, 1] z = z + (t : ℂ) := fun t z => by
      simp [OMA.S_mo_259311.mobius]
    have mob_diag : ∀ (a : ℝ), a ≠ 0 → ∀ (z : ℂ),
        OMA.S_mo_259311.mobius !![a, (0 : ℝ); 0, a⁻¹] z = ((a ^ 2 : ℝ) : ℂ) * z :=
      fun a ha z => by
        have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
        simp only [OMA.S_mo_259311.mobius, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul,
          add_zero, zero_add, Complex.ofReal_inv, Complex.ofReal_pow]
        field_simp [haC]
    have htr₁_act : ∀ w ∈ OMA.S_mo_259311.H2,
        OMA.S_mo_259311.hilbertAct σ₁ σ₂ tr₁
          (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
        (OMA.S_mo_259311.mobius g₁ (w.1 + (v₁.1 : ℂ)),
         OMA.S_mo_259311.mobius g₂ (w.2 + (v₁.2 : ℂ))) := fun w hw => by
      rw [act_conj tr₁ _ (by simp [Matrix.det_fin_two]) htr₁_eq w hw]
      have m1 : (!![(1 : K), (M : K) * f₁; 0, 1]).map σ₁ = !![(1 : ℝ), v₁.1; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [v₁, e₁]
      have m2 : (!![(1 : K), (M : K) * f₁; 0, 1]).map σ₂ = !![(1 : ℝ), v₁.2; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [v₁, e₁]
      rw [m1, m2, mob_trans, mob_trans]
    have htr₂_act : ∀ w ∈ OMA.S_mo_259311.H2,
        OMA.S_mo_259311.hilbertAct σ₁ σ₂ tr₂
          (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
        (OMA.S_mo_259311.mobius g₁ (w.1 + (v₂.1 : ℂ)),
         OMA.S_mo_259311.mobius g₂ (w.2 + (v₂.2 : ℂ))) := fun w hw => by
      rw [act_conj tr₂ _ (by simp [Matrix.det_fin_two]) htr₂_eq w hw]
      have m1 : (!![(1 : K), (M : K) * f₂; 0, 1]).map σ₁ = !![(1 : ℝ), v₂.1; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [v₂, e₂]
      have m2 : (!![(1 : K), (M : K) * f₂; 0, 1]).map σ₂ = !![(1 : ℝ), v₂.2; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [v₂, e₂]
      rw [m1, m2, mob_trans, mob_trans]
    have hεK_ne : ((ε : 𝓞 K) : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr ε.ne_zero
    have hun_act : ∀ w ∈ OMA.S_mo_259311.H2,
        OMA.S_mo_259311.hilbertAct σ₁ σ₂ un
          (OMA.S_mo_259311.mobius g₁ w.1, OMA.S_mo_259311.mobius g₂ w.2) =
        (OMA.S_mo_259311.mobius g₁ ((u₀ : ℂ) * w.1),
         OMA.S_mo_259311.mobius g₂ (((u₀⁻¹ : ℝ) : ℂ) * w.2)) := fun w hw => by
      rw [act_conj un _ (by simp [Matrix.det_fin_two, hεK_ne]) hun_eq w hw]
      have m1 : (!![((ε : 𝓞 K) : K), 0; 0, ((ε : 𝓞 K) : K)⁻¹]).map σ₁ =
          !![σ₁ ((ε : 𝓞 K) : K), 0; 0, (σ₁ ((ε : 𝓞 K) : K))⁻¹] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have m2 : (!![((ε : 𝓞 K) : K), 0; 0, ((ε : 𝓞 K) : K)⁻¹]).map σ₂ =
          !![σ₂ ((ε : 𝓞 K) : K), 0; 0, (σ₂ ((ε : 𝓞 K) : K))⁻¹] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hσ2ε_ne : σ₂ ((ε : 𝓞 K) : K) ≠ 0 := fun h0 => by simp [h0] at hε_norm
      rw [m1, m2, mob_diag _ hσ1ε_pos.ne', mob_diag _ hσ2ε_ne, hσ2ε_sq]
    have hfib := fun (B : ℝ) (hB : 1 ≤ B) =>
      cusp_packet_finite_fiber hdeg σ₁ σ₂ hne hnorm_ge1 hdet_ne Γ (IF_rc rc) (hIF_ne rc)
        (fun hz => by rcases mem_coeIdeal_iff'.mp hz with ⟨a, _, rfl⟩; exact mem1_int a)
        (u_rc rc) (v_rc rc) (u'_rc rc) (v'_rc rc)
        (hu_mem rc) (hv_mem rc) (hu'_rc rc) (hv'_rc rc)
        r (pmat idx) (pmat_inv idx) rfl rfl
        (hpmat_det idx) (hpmat_mul idx) (hpmat_inv_mul idx) f₁ f₂ hf_qli hf_mem v₁ v₂ B hB
    refine ⟨{
      g₁ := g₁, g₂ := g₂, hg₁ := hg₁, hg₂ := hg₂,
      v₁ := v₁, v₂ := v₂, hdet_v := hΔe,
      c_dual := c_dual, hc_dual := hc_dual, hdual := hdual_e,
      u₀ := u₀, hu₀ := hu₀, umat := umat, humat_det := humat_det,
      humat_v1 := humat_v1, humat_v2 := humat_v2,
      tr₁ := tr₁, htr₁ := htr₁, htr₁_act := htr₁_act,
      tr₂ := tr₂, htr₂ := htr₂, htr₂_act := htr₂_act,
      un := un, hun := hun, hun_act := hun_act, hfib := hfib }, rfl, rfl⟩
  choose pkt hpkt1 hpkt2 using hpacket
  obtain ⟨C_m, hCm, hmink⟩ := minkowski_pair_exists K hdeg σ₁ σ₂ hne
  classical
  let w_rc : RC → 𝓞 K := fun rc => if u_rc rc ≠ 0 then u_rc rc else v_rc rc
  have hw_ne : ∀ rc, w_rc rc ≠ 0 := fun rc => by
    dsimp only [w_rc]; split_ifs with h
    · exact h
    · push Not at h; exact fun hv => huv_rc rc (Prod.ext h hv)
  have hw_mem : ∀ rc, w_rc rc ∈ Ideal.span ({u_rc rc, v_rc rc} : Set (𝓞 K)) := fun rc => by
    dsimp only [w_rc]; split_ifs <;> exact Ideal.subset_span (by simp)
  let N_max : ℝ := (∑ rc : RC, |σ₁ (w_rc rc : K) * σ₂ (w_rc rc : K)|) + 1
  have hNmax_pos : 0 < N_max := by
    have : (0 : ℝ) ≤ ∑ rc : RC, |σ₁ (w_rc rc : K) * σ₂ (w_rc rc : K)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [N_max]; linarith
  have hN_le : ∀ rc : RC, |σ₁ (w_rc rc : K) * σ₂ (w_rc rc : K)| ≤ N_max := fun rc => by
    have hle : |σ₁ (w_rc rc : K) * σ₂ (w_rc rc : K)| ≤
        ∑ r' : RC, |σ₁ (w_rc r' : K) * σ₂ (w_rc r' : K)| :=
      Finset.single_le_sum (f := fun r' : RC => |σ₁ (w_rc r' : K) * σ₂ (w_rc r' : K)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ rc)
    dsimp only [N_max]; linarith
  let Y₀ : ℝ := 1 / (C_m ^ 2 * N_max ^ 2)
  have hY₀ : 0 < Y₀ := by positivity
  let n_c : ℕ := Fintype.card (RC × Q)
  let eFin : Fin n_c ≃ RC × Q := (Fintype.equivFin (RC × Q)).symm
  refine ⟨Y₀, hY₀, n_c, fun i => pkt (eFin i), fun z hz => ?_⟩
  obtain ⟨c, d, hcd_ne, hcd1, hcd2⟩ := hmink z.1 z.2 hz.1 hz.2
  let I_cd : Ideal (𝓞 K) := Ideal.span ({c, d} : Set (𝓞 K))
  let rc : RC := ⟨ClassGroup.mk0 ⟨I_cd, pairNeBot hcd_ne⟩, ⟨c, d, hcd_ne, rfl⟩⟩
  have hmk_eq : ClassGroup.mk0 (⟨I_cd, pairNeBot hcd_ne⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
      ClassGroup.mk0 (⟨Ideal.span ({u_rc rc, v_rc rc} : Set (𝓞 K)), pairNeBot (huv_rc rc)⟩ : nonZeroDivisors (Ideal (𝓞 K))) :=
    (hmk_rc rc).symm
  obtain ⟨a, b, ha0, hb0, hab_eq⟩ : ∃ a b : 𝓞 K, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.span ({a} : Set (𝓞 K)) * I_cd =
        Ideal.span ({b} : Set (𝓞 K)) * Ideal.span ({u_rc rc, v_rc rc} : Set (𝓞 K)) := by
    rcases ClassGroup.mk0_eq_mk0_iff.mp hmk_eq with ⟨x, y, hx, hy, he⟩
    exact ⟨x, y, hx, hy, he⟩
  have haK : (a : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr ha0
  have hbK : (b : K) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hb0
  let ξ : K := (b : K) / (a : K)
  have hξ_ne : ξ ≠ 0 := div_ne_zero hbK haK
  have hmem_iff : ∀ x : K, x ∈ (I_cd : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ↔
      x / ξ ∈ IF_rc rc := fun x => by
    constructor
    · intro hx
      rcases mem_coeIdeal_iff'.mp hx with ⟨m, hm, rfl⟩
      have ham : a * m ∈ Ideal.span ({b} : Set (𝓞 K)) *
          Ideal.span ({u_rc rc, v_rc rc} : Set (𝓞 K)) := by
        rw [← hab_eq]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hm
      rcases Ideal.mem_span_singleton_mul.mp ham with ⟨t, ht, hbt⟩
      refine mem_coeIdeal_iff'.mpr ⟨t, ht, ?_⟩
      have hbtK : (b : K) * (t : K) = (a : K) * (m : K) := by
        simpa only [map_mul] using congrArg (algebraMap (𝓞 K) K) hbt
      dsimp only [ξ]; field_simp [haK, hbK]; linear_combination hbtK
    · intro hx
      rcases mem_coeIdeal_iff'.mp hx with ⟨t, ht, hteq⟩
      have hbt : b * t ∈ Ideal.span ({a} : Set (𝓞 K)) * I_cd := by
        rw [hab_eq]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) ht
      rcases Ideal.mem_span_singleton_mul.mp hbt with ⟨m, hm, ham⟩
      refine mem_coeIdeal_iff'.mpr ⟨m, hm, ?_⟩
      have hamK : (a : K) * (m : K) = (b : K) * (t : K) := by exact_mod_cast ham
      dsimp only [ξ] at hteq
      have htx : (b : K) * (t : K) = (a : K) * x := by
        have := congrArg ((b : K) * ·) hteq; field_simp [haK, hbK] at this ⊢; linear_combination this
      exact mul_left_cancel₀ haK (hamK.trans htx)
  have hξ_norm : N_max⁻¹ ≤ |σ₁ ξ * σ₂ ξ| := by
    have hmem : ξ * (w_rc rc : K) ∈ (I_cd : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [hmem_iff, mul_div_cancel_left₀ _ hξ_ne]
      exact mem_coeIdeal_iff'.mpr ⟨w_rc rc, hw_mem rc, rfl⟩
    rcases mem_coeIdeal_iff'.mp hmem with ⟨α, _, hα⟩
    have hα_ne : α ≠ 0 := fun h0 => mul_ne_zero hξ_ne
      (ZeroMemClass.coe_eq_zero.not.mpr (hw_ne rc))
      (by have h0' := hα; rw [h0] at h0'; exact h0'.symm)
    have h1 : (1 : ℝ) ≤ |σ₁ ξ * σ₂ ξ| * |σ₁ (w_rc rc : K) * σ₂ (w_rc rc : K)| := by
      rw [← abs_mul, mul_mul_mul_comm, ← map_mul, ← map_mul, ← hα]
      exact hnorm_ge1 α hα_ne
    have h2 : (1 : ℝ) ≤ |σ₁ ξ * σ₂ ξ| * N_max :=
      h1.trans (mul_le_mul_of_nonneg_left (hN_le rc) (abs_nonneg _))
    calc N_max⁻¹ = 1 / N_max := inv_eq_one_div _
      _ ≤ |σ₁ ξ * σ₂ ξ| := (div_le_iff₀ hNmax_pos).mpr h2
  let c' : K := (c : K) / ξ
  let d' : K := (d : K) / ξ
  have hc'_mem : c' ∈ IF_rc rc := (hmem_iff c).mp
    (mem_coeIdeal_iff'.mpr ⟨c, Ideal.subset_span (by simp), rfl⟩)
  have hd'_mem : d' ∈ IF_rc rc := (hmem_iff d).mp
    (mem_coeIdeal_iff'.mpr ⟨d, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a', b', ha'_mem, hb'_mem, hh_det⟩ :
      ∃ a' b' : K, a' ∈ (IF_rc rc)⁻¹ ∧ b' ∈ (IF_rc rc)⁻¹ ∧ a' * d' - b' * c' = 1 := by
    obtain ⟨_, u1, v1, hu1, hv1, hcd1'⟩ := exists_inv_bezout (K := K) hcd_ne
    have hmul_inv : ∀ {y : K}, y ∈ ((I_cd : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))⁻¹ →
        ξ * y ∈ (IF_rc rc)⁻¹ := fun {y} hy => by
      rw [FractionalIdeal.mem_inv_iff (hIF_ne rc)]
      intro x hx
      have hξx : ξ * x ∈ (I_cd : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        rw [hmem_iff, mul_div_cancel_left₀ _ hξ_ne]; exact hx
      have := (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp (pairNeBot hcd_ne)))).mp hy (ξ * x) hξx
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    refine ⟨-(ξ * u1), -(ξ * v1), (IF_rc rc)⁻¹.coeToSubmodule.neg_mem (hmul_inv hu1),
      (IF_rc rc)⁻¹.coeToSubmodule.neg_mem (hmul_inv hv1), ?_⟩
    dsimp only [c', d']; field_simp [hξ_ne]; linear_combination hcd1'
  let hmat : Matrix (Fin 2) (Fin 2) K := !![a', b'; c', d']
  have hhmat_det : hmat.det = 1 := by rw [Matrix.det_fin_two]; exact hh_det
  obtain ⟨δ, hδ⟩ : ∃ δ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), toK δ = pcl rc * hmat := by
    refine lift_sl2_of_mem_one (pcl rc * hmat)
      (by rw [Matrix.det_mul, hpcl_det, hhmat_det, one_mul]) fun i j => ?_
    dsimp only [pcl, hmat]; rw [Matrix.mul_fin_two]
    have p12 : ∀ {x y}, x ∈ IF_rc rc → y ∈ (IF_rc rc)⁻¹ → x * y ∈ oneSub :=
      fun hx hy => mem1_of_pair (hIF_ne rc) hx hy
    have p21 : ∀ {x y}, x ∈ (IF_rc rc)⁻¹ → y ∈ IF_rc rc → x * y ∈ oneSub :=
      fun {x y} hx hy => mul_comm x y ▸ p12 hy hx
    fin_cases i <;> fin_cases j
    · exact oneSub.add_mem (p12 (hu_mem rc) ha'_mem) (p21 (hu'_rc rc) hc'_mem)
    · exact oneSub.add_mem (p12 (hu_mem rc) hb'_mem) (p21 (hu'_rc rc) hd'_mem)
    · exact oneSub.add_mem (p12 (hv_mem rc) ha'_mem) (p21 (hv'_rc rc) hc'_mem)
    · exact oneSub.add_mem (p12 (hv_mem rc) hb'_mem) (p21 (hv'_rc rc) hd'_mem)
  let q : Q := (δ : Q)
  let idx : RC × Q := (rc, q)
  let i : Fin (Fintype.card (RC × Q)) := eFin.symm idx
  have hi : eFin i = idx := eFin.apply_symm_apply idx
  let C := pkt idx
  let γ₀ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) := (rep q)⁻¹ * δ
  have hγ₀_mem : γ₀ ∈ Γ := QuotientGroup.eq.mp (hrep q)
  have hγ₀_eq : toK γ₀ = pmat idx * hmat := by
    simp only [γ₀, toK_mul, hδ, pmat, idx, Matrix.mul_assoc]
  have hhσ_det : ∀ σ : K →+* ℝ, (hmat.map σ).det = 1 := fun σ => by
    rw [map_det2 σ, hhmat_det, map_one]
  let w₀ : ℂ × ℂ := (OMA.S_mo_259311.mobius (hmat.map σ₁) z.1,
                      OMA.S_mo_259311.mobius (hmat.map σ₂) z.2)
  have hw₀_H2 : w₀ ∈ OMA.S_mo_259311.H2 :=
    ⟨Mo259311.mobius_mem_UH (hhσ_det σ₁) hz.1, Mo259311.mobius_mem_UH (hhσ_det σ₂) hz.2⟩
  have hγ₀_act : OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ₀ z =
      (OMA.S_mo_259311.mobius C.g₁ w₀.1, OMA.S_mo_259311.mobius C.g₂ w₀.2) := by
    dsimp only [OMA.S_mo_259311.hilbertAct, w₀, C]
    rw [hpkt1 idx, hpkt2 idx]
    have hcomp : ∀ (σ : K →+* ℝ) (ζ : ℂ), 0 < ζ.im →
        OMA.S_mo_259311.mobius (γ₀.1.map (σ ∘ algebraMap (𝓞 K) K)) ζ =
        OMA.S_mo_259311.mobius ((pmat idx).map σ) (OMA.S_mo_259311.mobius (hmat.map σ) ζ) := by
      intro σ ζ hζ
      rw [← Mo259311.mobius_mul (hhσ_det σ) hζ,
        ← (show ((pmat idx * hmat).map σ) = (pmat idx).map σ * (hmat.map σ)
          from map_mul σ.mapMatrix _ _), ← hγ₀_eq]
      exact congrArg (fun M => OMA.S_mo_259311.mobius M ζ) (by ext i j; simp [toK])
    exact Prod.ext (hcomp σ₁ z.1 hz.1) (hcomp σ₂ z.2 hz.2)
  have hw₀_prod : Y₀ ≤ w₀.1.im * w₀.2.im := by
    have him_lb : ∀ (σ : K →+* ℝ) (ζ : ℂ), 0 < ζ.im →
        Complex.normSq ((σ (c : K) : ℂ) * ζ + (σ (d : K) : ℂ)) ≤ C_m * ζ.im →
        σ ξ ^ 2 / C_m ≤ (OMA.S_mo_259311.mobius (hmat.map σ) ζ).im := by
      intro σ ζ hζ hbd
      rw [Mo259311.mobius_im (hhσ_det σ) hζ]
      have hsξ : σ ξ ≠ 0 := (map_ne_zero σ).mpr hξ_ne
      have hden_eq : ((hmat.map σ) 1 0 : ℂ) * ζ + ((hmat.map σ) 1 1 : ℂ) =
          ((σ (c : K) : ℂ) * ζ + (σ (d : K) : ℂ)) / (σ ξ : ℂ) := by
        have hsC : (σ ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsξ
        simp only [hmat, c', d', Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_div₀, Complex.ofReal_div]
        field_simp [hsC]
      rw [hden_eq, Complex.normSq_div, Complex.normSq_ofReal]
      have hpos_nsq : 0 < Complex.normSq ((σ (c : K) : ℂ) * ζ + (σ (d : K) : ℂ)) := by
        have := Mo259311.sl2_denom_ne_zero (hhσ_det σ) hζ
        rw [hden_eq] at this
        exact Complex.normSq_pos.mpr fun h0 => this (by simp [h0])
      calc σ ξ ^ 2 / C_m = ζ.im / (C_m * ζ.im / (σ ξ * σ ξ)) := by
            field_simp [hsξ, hζ.ne', hCm.ne']
        _ ≤ ζ.im / (Complex.normSq ((σ (c : K) : ℂ) * ζ + (σ (d : K) : ℂ)) / (σ ξ * σ ξ)) :=
            div_le_div_of_nonneg_left hζ.le (div_pos hpos_nsq (mul_self_pos.mpr hsξ))
              (div_le_div_of_nonneg_right hbd (mul_self_nonneg _))
    have h1 := him_lb σ₁ z.1 hz.1 hcd1
    have h2 := him_lb σ₂ z.2 hz.2 hcd2
    have hξ2 : (N_max⁻¹) ^ 2 ≤ (σ₁ ξ * σ₂ ξ) ^ 2 := by
      rw [← sq_abs (σ₁ ξ * σ₂ ξ)]; exact pow_le_pow_left₀ (inv_nonneg.mpr hNmax_pos.le) hξ_norm 2
    calc Y₀ = (N_max⁻¹) ^ 2 / C_m ^ 2 := by dsimp only [Y₀]; field_simp [hCm.ne', hNmax_pos.ne']
      _ ≤ (σ₁ ξ * σ₂ ξ) ^ 2 / C_m ^ 2 := div_le_div_of_nonneg_right hξ2 (sq_nonneg _)
      _ = (σ₁ ξ ^ 2 / C_m) * (σ₂ ξ ^ 2 / C_m) := by ring
      _ ≤ w₀.1.im * w₀.2.im := mul_le_mul h1 h2 (by positivity) hw₀_H2.1.le
  have hCu0_pos : 0 < C.u₀ := lt_trans zero_lt_one C.hu₀
  let lu2 : ℝ := Real.log (C.u₀ ^ 2)
  have hlu2 : 0 < lu2 := Real.log_pos (by nlinarith [C.hu₀])
  let k : ℤ := -⌊Real.log (w₀.1.im / w₀.2.im) / lu2⌋
  let w₁ : ℂ × ℂ := (((C.u₀ ^ k : ℝ) : ℂ) * w₀.1, ((C.u₀ ^ (-k) : ℝ) : ℂ) * w₀.2)
  have hw₁_H2 : w₁ ∈ OMA.S_mo_259311.H2 :=
    ⟨by dsimp only [w₁]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]; exact mul_pos (zpow_pos hCu0_pos k) hw₀_H2.1,
     by dsimp only [w₁]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]; exact mul_pos (zpow_pos hCu0_pos (-k)) hw₀_H2.2⟩
  have hw₁_prod : Y₀ ≤ w₁.1.im * w₁.2.im := by
    have he : w₁.1.im * w₁.2.im = w₀.1.im * w₀.2.im := by
      simp only [w₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc (C.u₀ ^ k * w₀.1.im) * (C.u₀ ^ (-k) * w₀.2.im)
          = (C.u₀ ^ k * C.u₀ ^ (-k)) * (w₀.1.im * w₀.2.im) := by ring
        _ = w₀.1.im * w₀.2.im := by rw [← zpow_add₀ hCu0_pos.ne', add_neg_cancel, zpow_zero, one_mul]
    rwa [he]
  have hw₁_rat : 1 ≤ w₁.1.im / w₁.2.im ∧ w₁.1.im / w₁.2.im ≤ C.u₀ ^ 2 := by
    set fl : ℤ := ⌊Real.log (w₀.1.im / w₀.2.im) / lu2⌋
    have hfl_le := Int.floor_le (Real.log (w₀.1.im / w₀.2.im) / lu2)
    have hfl_lt := Int.lt_floor_add_one (Real.log (w₀.1.im / w₀.2.im) / lu2)
    have hlog_eq : Real.log (w₁.1.im / w₁.2.im) =
        Real.log (w₀.1.im / w₀.2.im) - (fl : ℝ) * lu2 := by
      have hrat_eq : w₁.1.im / w₁.2.im = (C.u₀ ^ 2) ^ k * (w₀.1.im / w₀.2.im) := by
        simp only [w₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hkn : C.u₀ ^ (-k) = (C.u₀ ^ k)⁻¹ := zpow_neg C.u₀ k
        have hk2 : (C.u₀ ^ 2) ^ k = C.u₀ ^ k * C.u₀ ^ k := by
          rw [sq, mul_zpow]
        rw [hkn, hk2]; field_simp [(zpow_pos hCu0_pos k).ne', hw₀_H2.2.ne']
      rw [hrat_eq, Real.log_mul (zpow_pos (sq_pos_of_pos hCu0_pos) k).ne'
        (div_pos hw₀_H2.1 hw₀_H2.2).ne', Real.log_zpow]
      dsimp only [k, lu2]; push_cast; ring
    have hlo : 0 ≤ Real.log (w₁.1.im / w₁.2.im) := by
      rw [hlog_eq]; have := (le_div_iff₀ hlu2).mp hfl_le; linarith
    have hhi : Real.log (w₁.1.im / w₁.2.im) ≤ lu2 := by
      rw [hlog_eq]; have := (div_lt_iff₀ hlu2).mp hfl_lt; linarith
    have hr_pos : 0 < w₁.1.im / w₁.2.im := div_pos hw₁_H2.1 hw₁_H2.2
    exact ⟨by rwa [← Real.log_le_log_iff zero_lt_one hr_pos, Real.log_one],
           by rwa [← Real.log_le_log_iff hr_pos (sq_pos_of_pos hCu0_pos)]⟩
  let Δv : ℝ := C.v₁.1 * C.v₂.2 - C.v₁.2 * C.v₂.1
  have hΔv : Δv ≠ 0 := C.hdet_v
  let α₁ : ℝ := (w₁.1.re * C.v₂.2 - w₁.2.re * C.v₂.1) / Δv
  let α₂ : ℝ := (C.v₁.1 * w₁.2.re - C.v₁.2 * w₁.1.re) / Δv
  let m₁ : ℤ := -⌊α₁⌋
  let m₂ : ℤ := -⌊α₂⌋
  let w₂ : ℂ × ℂ :=
    (w₁.1 + (((m₂ : ℝ) * C.v₂.1 : ℝ) : ℂ) + (((m₁ : ℝ) * C.v₁.1 : ℝ) : ℂ),
     w₁.2 + (((m₂ : ℝ) * C.v₂.2 : ℝ) : ℂ) + (((m₁ : ℝ) * C.v₁.2 : ℝ) : ℂ))
  have hw₂_im1 : w₂.1.im = w₁.1.im := by simp [w₂]
  have hw₂_im2 : w₂.2.im = w₁.2.im := by simp [w₂]
  have hw₂_siegel : w₂ ∈ cuspSiegelSet C Y₀ := by
    refine ⟨⟨hw₂_im1 ▸ hw₁_H2.1, hw₂_im2 ▸ hw₁_H2.2⟩, ?_,
      hw₂_im1 ▸ hw₂_im2 ▸ hw₁_rat.1, hw₂_im1 ▸ hw₂_im2 ▸ hw₁_rat.2,
      hw₂_im1 ▸ hw₂_im2 ▸ hw₁_prod⟩
    refine ⟨α₁ + m₁, ⟨by dsimp only [m₁]; push_cast; linarith [Int.lt_floor_add_one α₁, Int.floor_le α₁],
                      by dsimp only [m₁]; push_cast; linarith [Int.lt_floor_add_one α₁]⟩,
            α₂ + m₂, ⟨by dsimp only [m₂]; push_cast; linarith [Int.floor_le α₂],
                      by dsimp only [m₂]; push_cast; linarith [Int.lt_floor_add_one α₂]⟩, ?_, ?_⟩
    · have h1 : α₁ * C.v₁.1 + α₂ * C.v₂.1 = w₁.1.re := by
        dsimp only [α₁, α₂]; field_simp [hΔv]; dsimp only [Δv]; ring
      simp only [w₂, Complex.add_re, Complex.ofReal_re]; linear_combination -h1
    · have h2 : α₁ * C.v₁.2 + α₂ * C.v₂.2 = w₁.2.re := by
        dsimp only [α₁, α₂]; field_simp [hΔv]; dsimp only [Δv]; ring
      simp only [w₂, Complex.add_re, Complex.ofReal_re]; linear_combination -h2
  let γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K) :=
    C.tr₁ ^ m₁ * (C.tr₂ ^ m₂ * (C.un ^ k * γ₀))
  have hγ_mem : γ ∈ Γ :=
    Γ.mul_mem (Γ.zpow_mem C.htr₁ m₁)
      (Γ.mul_mem (Γ.zpow_mem C.htr₂ m₂) (Γ.mul_mem (Γ.zpow_mem C.hun k) hγ₀_mem))
  refine ⟨γ, hγ_mem, i, w₂, by simpa [hi] using hw₂_siegel, ?_⟩
  have h1 : OMA.S_mo_259311.hilbertAct σ₁ σ₂ (C.un ^ k * γ₀) z =
      (OMA.S_mo_259311.mobius C.g₁ w₁.1, OMA.S_mo_259311.mobius C.g₂ w₁.2) := by
    rw [Mo259311.hilbertAct_mul _ _ _ _ hz, hγ₀_act, cusp_un_zpow C k hw₀_H2]
  have hw₁a : (w₁.1 + (((m₂ : ℝ) * C.v₂.1 : ℝ) : ℂ),
               w₁.2 + (((m₂ : ℝ) * C.v₂.2 : ℝ) : ℂ)) ∈ OMA.S_mo_259311.H2 :=
    ⟨by simpa using hw₁_H2.1, by simpa using hw₁_H2.2⟩
  have h2 : OMA.S_mo_259311.hilbertAct σ₁ σ₂ (C.tr₂ ^ m₂ * (C.un ^ k * γ₀)) z =
      (OMA.S_mo_259311.mobius C.g₁ (w₁.1 + (((m₂ : ℝ) * C.v₂.1 : ℝ) : ℂ)),
       OMA.S_mo_259311.mobius C.g₂ (w₁.2 + (((m₂ : ℝ) * C.v₂.2 : ℝ) : ℂ))) := by
    rw [Mo259311.hilbertAct_mul _ _ _ _ hz, h1, cusp_tr_zpow C.hg₁ C.hg₂ C.tr₂ C.v₂ C.htr₂_act m₂ hw₁_H2]
  have h3 : OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ z =
      (OMA.S_mo_259311.mobius C.g₁ w₂.1, OMA.S_mo_259311.mobius C.g₂ w₂.2) := by
    dsimp only [γ]
    rw [Mo259311.hilbertAct_mul _ _ _ _ hz, h2, cusp_tr_zpow C.hg₁ C.hg₂ C.tr₁ C.v₁ C.htr₁_act m₁ hw₁a]
  simpa only [hi] using h3

end Mo259311Red

namespace Mo259311Asm

open MeasureTheory Complex Real
open scoped ContDiff NumberField ENNReal

private def siegelBox (v₁ v₂ : ℝ × ℝ) (r₁ r₂ Y_lo : ℝ) : Set (ℂ × ℂ) :=
  {w ∈ OMA.S_mo_259311.H2 |
    (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
      w.1.re = s₁ * v₁.1 + s₂ * v₂.1 ∧ w.2.re = s₁ * v₁.2 + s₂ * v₂.2) ∧
    r₁ ≤ w.1.im / w.2.im ∧ w.1.im / w.2.im ≤ r₂ ∧ Y_lo ≤ w.1.im * w.2.im}

private lemma paral_iff_coords {v₁ v₂ : ℝ × ℝ} (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    (x₁ x₂ : ℝ) :
    (∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
      x₁ = s₁ * v₁.1 + s₂ * v₂.1 ∧ x₂ = s₁ * v₁.2 + s₂ * v₂.2) ↔
    (x₁ * v₂.2 - x₂ * v₂.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1 ∧
    (v₁.1 * x₂ - v₁.2 * x₁) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1 := by
  set Δ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  constructor
  · rintro ⟨s₁, hs₁, s₂, hs₂, rfl, rfl⟩
    have e1 : ((s₁ * v₁.1 + s₂ * v₂.1) * v₂.2 - (s₁ * v₁.2 + s₂ * v₂.2) * v₂.1) / Δ = s₁ :=
      (div_eq_iff hΔ).mpr (by dsimp only [Δ]; ring)
    have e2 : (v₁.1 * (s₁ * v₁.2 + s₂ * v₂.2) - v₁.2 * (s₁ * v₁.1 + s₂ * v₂.1)) / Δ = s₂ :=
      (div_eq_iff hΔ).mpr (by dsimp only [Δ]; ring)
    exact ⟨e1.symm ▸ hs₁, e2.symm ▸ hs₂⟩
  · rintro ⟨hs₁, hs₂⟩
    refine ⟨(x₁ * v₂.2 - x₂ * v₂.1) / Δ, hs₁, (v₁.1 * x₂ - v₁.2 * x₁) / Δ, hs₂, ?_, ?_⟩
    · field_simp [hΔ]; dsimp only [Δ]; ring
    · field_simp [hΔ]; dsimp only [Δ]; ring

private lemma measurableSet_siegelBox {v₁ v₂ : ℝ × ℝ}
    (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0) (r₁ r₂ Y_lo : ℝ) :
    MeasurableSet (siegelBox v₁ v₂ r₁ r₂ Y_lo) := by
  have heq : siegelBox v₁ v₂ r₁ r₂ Y_lo =
      {w : ℂ × ℂ | 0 < w.1.im} ∩ {w | 0 < w.2.im} ∩
      {w | (w.1.re * v₂.2 - w.2.re * v₂.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1} ∩
      {w | (v₁.1 * w.2.re - v₁.2 * w.1.re) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1} ∩
      {w | r₁ ≤ w.1.im / w.2.im} ∩ {w | w.1.im / w.2.im ≤ r₂} ∩
      {w | Y_lo ≤ w.1.im * w.2.im} := by
    ext w; simp only [siegelBox, OMA.S_mo_259311.H2, Set.mem_inter_iff,
      Set.mem_ofPred, paral_iff_coords hΔ]; tauto
  rw [heq]
  have mr1 : Measurable (fun w : ℂ × ℂ => w.1.re) := Complex.measurable_re.comp measurable_fst
  have mr2 : Measurable (fun w : ℂ × ℂ => w.2.re) := Complex.measurable_re.comp measurable_snd
  have mi1 : Measurable (fun w : ℂ × ℂ => w.1.im) := Complex.measurable_im.comp measurable_fst
  have mi2 : Measurable (fun w : ℂ × ℂ => w.2.im) := Complex.measurable_im.comp measurable_snd
  refine ((((((measurableSet_lt measurable_const mi1).inter
    (measurableSet_lt measurable_const mi2)).inter
    (measurableSet_Icc.preimage (((mr1.mul_const _).sub (mr2.mul_const _)).div_const _))).inter
    (measurableSet_Icc.preimage (((mr2.const_mul _).sub (mr1.const_mul _)).div_const _))).inter
    (measurableSet_le measurable_const (mi1.div mi2))).inter
    (measurableSet_le (mi1.div mi2) measurable_const)).inter
    (measurableSet_le measurable_const (mi1.mul mi2))

private lemma hypMeasure_lintegral_im_fn {L : ℝ} (_ : 0 ≤ L)
    {s : Set ℝ} (hsm : MeasurableSet s) (hs_pos : ∀ y ∈ s, 0 < y)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z in {z : ℂ | z.re ∈ Set.Icc (-L) L ∧ z.im ∈ s}, φ z.im ∂OMA.S_mo_259311.hypMeasure =
      ENNReal.ofReal (2 * L) *
        ∫⁻ y in s, φ y * ENNReal.ofReal ((y ^ 2)⁻¹) ∂volume := by
  let S : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (-L) L ∧ z.im ∈ s}
  have hSm : MeasurableSet S :=
    (measurableSet_Icc.preimage Complex.measurable_re).inter
      (hsm.preimage Complex.measurable_im)
  have hdens : Measurable (fun z : ℂ =>
      if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
      (ENNReal.measurable_ofReal.comp ((Complex.measurable_im.pow_const 2).inv)) measurable_const
  dsimp only [OMA.S_mo_259311.hypMeasure]
  have hind_pull : ∀ z : ℂ,
      (if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) *
          S.indicator (fun w : ℂ => φ w.im) z =
        S.indicator (fun w : ℂ =>
          (if 0 < w.im then ENNReal.ofReal ((w.im ^ 2)⁻¹) else 0) * φ w.im) z := fun z => by
    by_cases hz : z ∈ S <;> simp [hz]
  have hwd := lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure ℂ))
    hdens.aemeasurable ((show Measurable (fun w : ℂ => φ w.im) from
      hφ.comp Complex.measurable_im).indicator hSm).aemeasurable
  rw [← lintegral_indicator hSm]
  have hwd2 : ∫⁻ z, S.indicator (fun w : ℂ => φ w.im) z ∂
        (volume.withDensity fun z : ℂ => if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) =
      ∫⁻ z, S.indicator (fun w : ℂ =>
        (if 0 < w.im then ENNReal.ofReal ((w.im ^ 2)⁻¹) else 0) * φ w.im) z ∂volume :=
    hwd.trans (lintegral_congr hind_pull)
  rw [hwd2]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hfn : (fun p : ℝ × ℝ => S.indicator (fun z =>
        (if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0) * φ z.im)
        (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ =>
        (Set.Icc (-L) L).indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
        s.indicator (fun y => φ y * ENNReal.ofReal ((y ^ 2)⁻¹)) p.2 := by
    ext ⟨x, y⟩
    have hre : (Complex.measurableEquivRealProd.symm (x, y)).re = x := rfl
    have him : (Complex.measurableEquivRealProd.symm (x, y)).im = y := rfl
    by_cases hx : x ∈ Set.Icc (-L) L <;> by_cases hy : y ∈ s
    · have hm : Complex.measurableEquivRealProd.symm (x, y) ∈ S := ⟨hx, hy⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        one_mul, him, if_pos (hs_pos y hy), mul_comm]
    · have hm : Complex.measurableEquivRealProd.symm (x, y) ∉ S := fun h => hy h.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy, mul_zero]
    · have hm : Complex.measurableEquivRealProd.symm (x, y) ∉ S := fun h => hx h.1
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hx, zero_mul]
    · have hm : Complex.measurableEquivRealProd.symm (x, y) ∉ S := fun h => hx h.1
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hx, zero_mul]
  rw [hfn]
  have hpm := lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := (Set.Icc (-L) L).indicator fun _ : ℝ => (1 : ℝ≥0∞))
    (g := s.indicator fun y : ℝ => φ y * ENNReal.ofReal ((y ^ 2)⁻¹))
    (measurable_const.indicator measurableSet_Icc).aemeasurable
    ((hφ.mul (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv))).indicator
      hsm).aemeasurable
  refine hpm.trans ?_
  rw [lintegral_indicator measurableSet_Icc, lintegral_indicator hsm]
  simp only [setLIntegral_one, Real.volume_Icc]
  congr 2; ring

private lemma siegelBox_rpow_lintegral_lt_top (v₁ v₂ : ℝ × ℝ)
    {r₁ r₂ Y_lo α : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hY : 0 < Y_lo) (hα : α < 1) :
    ∫⁻ w in siegelBox v₁ v₂ r₁ r₂ Y_lo,
      ENNReal.ofReal ((w.1.im * w.2.im) ^ α) ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  let L₁ : ℝ := |v₁.1| + |v₂.1|
  let L₂ : ℝ := |v₁.2| + |v₂.2|
  let b₀ : ℝ := Real.sqrt (Y_lo / r₂)
  have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr (div_pos hY hr₂)
  let U' : Set (ℂ × ℂ) :=
    {w | w.2.re ∈ Set.Icc (-L₂) L₂ ∧ w.2.im ∈ Set.Ici b₀ ∧
      w.1.re ∈ Set.Icc (-L₁) L₁ ∧ w.1.im ∈ Set.Icc (r₁ * w.2.im) (r₂ * w.2.im)}
  have hsub : siegelBox v₁ v₂ r₁ r₂ Y_lo ⊆ U' := by
    rintro w ⟨⟨hy₁, hy₂⟩, ⟨s₁, hs₁, s₂, hs₂, hr1, hr2⟩, hlo, hhi, hprod⟩
    have hs1a : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
    have hs2a : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
    have hx1 : w.1.re ∈ Set.Icc (-L₁) L₁ := abs_le.mp (by
      rw [hr1]; exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
          (mul_le_of_le_one_left (abs_nonneg _) hs2a)))
    have hx2 : w.2.re ∈ Set.Icc (-L₂) L₂ := abs_le.mp (by
      rw [hr2]; exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
          (mul_le_of_le_one_left (abs_nonneg _) hs2a)))
    have hy1_hi : w.1.im ≤ r₂ * w.2.im := (div_le_iff₀ hy₂).mp hhi
    have hy1_lo : r₁ * w.2.im ≤ w.1.im := (le_div_iff₀ hy₂).mp hlo
    have hy2_lo : b₀ ≤ w.2.im := by
      have hsq : Y_lo / r₂ ≤ w.2.im ^ 2 := by
        rw [div_le_iff₀ hr₂]
        calc Y_lo ≤ w.1.im * w.2.im := hprod
          _ ≤ (r₂ * w.2.im) * w.2.im := mul_le_mul_of_nonneg_right hy1_hi hy₂.le
          _ = w.2.im ^ 2 * r₂ := by ring
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hy₂.le])
    exact ⟨hx2, hy2_lo, hx1, hy1_lo, hy1_hi⟩
  have hU'm : MeasurableSet U' := by
    have mr1 : Measurable (fun w : ℂ × ℂ => w.1.re) := Complex.measurable_re.comp measurable_fst
    have mr2 : Measurable (fun w : ℂ × ℂ => w.2.re) := Complex.measurable_re.comp measurable_snd
    have mi1 : Measurable (fun w : ℂ × ℂ => w.1.im) := Complex.measurable_im.comp measurable_fst
    have mi2 : Measurable (fun w : ℂ × ℂ => w.2.im) := Complex.measurable_im.comp measurable_snd
    exact (measurableSet_Icc.preimage mr2).inter
      ((measurableSet_Ici.preimage mi2).inter
        ((measurableSet_Icc.preimage mr1).inter
          ((measurableSet_le (mi2.const_mul r₁) mi1).inter
            (measurableSet_le mi1 (mi2.const_mul r₂)))))
  let Φ : ℂ × ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal ((w.1.im * w.2.im) ^ α)
  have hΦm : Measurable Φ := ENNReal.measurable_ofReal.comp
    (((Complex.measurable_im.comp measurable_fst).mul
      (Complex.measurable_im.comp measurable_snd)).pow_const α)
  have : SFinite OMA.S_mo_259311.hypMeasure := by
    dsimp only [OMA.S_mo_259311.hypMeasure]; infer_instance
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  rw [← lintegral_indicator hU'm]
  dsimp only [OMA.S_mo_259311.hypMeasureH2]
  rw [lintegral_prod_symm _ (hΦm.indicator hU'm).aemeasurable]
  let Cα : ℝ := max (r₁ ^ α) (r₂ ^ α)
  have hCα_pos : 0 < Cα := lt_of_lt_of_le (Real.rpow_pos_of_pos hr₁ α) (le_max_left _ _)
  let K : ℝ := 2 * L₁ * (r₂ - r₁) * Cα * (r₁ ^ 2)⁻¹
  have hK_nn : 0 ≤ K := by
    dsimp only [K, L₁]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr₁₂)) hCα_pos.le)
      (by positivity)
  let S₂ : Set ℂ := {z₂ | z₂.re ∈ Set.Icc (-L₂) L₂ ∧ z₂.im ∈ Set.Ici b₀}
  have hinner : ∀ z₂ : ℂ,
      ∫⁻ z₁, U'.indicator Φ (z₁, z₂) ∂OMA.S_mo_259311.hypMeasure ≤
        S₂.indicator (fun z => ENNReal.ofReal (K * z.im ^ (2 * α - 1))) z₂ := by
    intro z₂
    by_cases hz₂ : z₂ ∈ S₂
    · rw [Set.indicator_of_mem hz₂]
      have hy₂ : 0 < z₂.im := lt_of_lt_of_le hb₀ hz₂.2
      let S₁ : Set ℂ := {z₁ | z₁.re ∈ Set.Icc (-L₁) L₁ ∧ z₁.im ∈ Set.Icc (r₁ * z₂.im) (r₂ * z₂.im)}
      have hind : (fun z₁ => U'.indicator Φ (z₁, z₂)) =
          S₁.indicator (fun z₁ => ENNReal.ofReal ((z₁.im * z₂.im) ^ α)) := by
        ext z₁
        by_cases hz₁ : z₁ ∈ S₁
        · have hm : (z₁, z₂) ∈ U' := ⟨hz₂.1, hz₂.2, hz₁.1, hz₁.2⟩
          simp [hm, hz₁, Φ]
        · have hm : (z₁, z₂) ∉ U' := fun h => hz₁ ⟨h.2.2.1, h.2.2.2⟩
          simp [hm, hz₁]
      have hS₁m : MeasurableSet S₁ :=
        (measurableSet_Icc.preimage Complex.measurable_re).inter
          (measurableSet_Icc.preimage Complex.measurable_im)
      rw [hind, lintegral_indicator hS₁m]
      have hL1_nn : 0 ≤ L₁ := add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [hypMeasure_lintegral_im_fn (φ := fun y => ENNReal.ofReal ((y * z₂.im) ^ α))
          hL1_nn measurableSet_Icc (fun y hy => lt_of_lt_of_le (mul_pos hr₁ hy₂) hy.1)
          (ENNReal.measurable_ofReal.comp ((measurable_id.mul_const z₂.im).pow_const α))]
      have hpt : ∀ y ∈ Set.Icc (r₁ * z₂.im) (r₂ * z₂.im),
          ENNReal.ofReal ((y * z₂.im) ^ α) * ENNReal.ofReal ((y ^ 2)⁻¹) ≤
            ENNReal.ofReal (Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 2)) := fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hr₁ hy₂) hy.1
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hrp : (y * z₂.im) ^ α ≤ Cα * z₂.im ^ (2 * α) := by
          have hratio : (y / z₂.im) ^ α ≤ Cα := by
            have h1 : r₁ ≤ y / z₂.im := (le_div_iff₀ hy₂).mpr hy.1
            have h2 : y / z₂.im ≤ r₂ := (div_le_iff₀ hy₂).mpr hy.2
            rcases le_or_gt 0 α with hα0 | hα0
            · exact (Real.rpow_le_rpow (div_pos hy_pos hy₂).le h2 hα0).trans (le_max_right _ _)
            · exact (Real.rpow_le_rpow_of_nonpos hr₁ h1 hα0.le).trans (le_max_left _ _)
          have heq : y * z₂.im = (y / z₂.im) * z₂.im ^ 2 := by field_simp [hy₂.ne']
          rw [heq, Real.mul_rpow (div_pos hy_pos hy₂).le (sq_nonneg _),
            ← Real.rpow_natCast z₂.im 2, ← Real.rpow_mul hy₂.le]
          exact mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hy₂.le _)
        have hinv : (y ^ 2)⁻¹ ≤ (r₁ ^ 2)⁻¹ * (z₂.im ^ 2)⁻¹ := by
          rw [← mul_inv, ← mul_pow]
          exact inv_anti₀ (pow_pos (mul_pos hr₁ hy₂) 2)
            (pow_le_pow_left₀ (mul_pos hr₁ hy₂).le hy.1 2)
        calc (y * z₂.im) ^ α * (y ^ 2)⁻¹
            ≤ (Cα * z₂.im ^ (2 * α)) * ((r₁ ^ 2)⁻¹ * (z₂.im ^ 2)⁻¹) :=
              mul_le_mul hrp hinv (by positivity) (by positivity)
          _ = Cα * (r₁ ^ 2)⁻¹ * (z₂.im ^ (2 * α) * z₂.im ^ (-(2 : ℝ))) := by
              have : (z₂.im ^ 2)⁻¹ = z₂.im ^ (-(2 : ℝ)) := by
                rw [Real.rpow_neg hy₂.le]; norm_cast
              rw [this]; ring
          _ = Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 2) := by
              rw [← Real.rpow_add hy₂]; ring_nf
      calc ENNReal.ofReal (2 * L₁) * ∫⁻ y in Set.Icc (r₁ * z₂.im) (r₂ * z₂.im), _
          ≤ ENNReal.ofReal (2 * L₁) * ∫⁻ _ in Set.Icc (r₁ * z₂.im) (r₂ * z₂.im),
              ENNReal.ofReal (Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 2)) :=
            mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hpt) _
        _ = ENNReal.ofReal (K * z₂.im ^ (2 * α - 1)) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
              Real.volume_Icc,
              mul_comm (ENNReal.ofReal (Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 2))) _,
              ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hL1_nn),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hL1_nn)
                (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hr₁₂ hy₂.le)))]
            congr 1
            have hsub_y : r₂ * z₂.im - r₁ * z₂.im = (r₂ - r₁) * z₂.im := by ring
            have hrpow1 : z₂.im * z₂.im ^ (2 * α - 2) = z₂.im ^ (2 * α - 1) := by
              conv_lhs => arg 1; rw [← Real.rpow_one z₂.im]
              rw [← Real.rpow_add hy₂]
              congr 1; ring
            rw [hsub_y]; dsimp only [K]
            calc 2 * L₁ * ((r₂ - r₁) * z₂.im) * (Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 2))
                = 2 * L₁ * (r₂ - r₁) * Cα * (r₁ ^ 2)⁻¹ * (z₂.im * z₂.im ^ (2 * α - 2)) := by ring
              _ = 2 * L₁ * (r₂ - r₁) * Cα * (r₁ ^ 2)⁻¹ * z₂.im ^ (2 * α - 1) := by rw [hrpow1]
    · rw [Set.indicator_of_notMem hz₂]
      have h0 : (fun z₁ => U'.indicator Φ (z₁, z₂)) = 0 := funext fun z₁ =>
        Set.indicator_of_notMem (fun (h : (z₁, z₂) ∈ U') => hz₂ ⟨h.1, h.2.1⟩) Φ
      rw [h0]; change (∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂OMA.S_mo_259311.hypMeasure) ≤ 0; simp
  have hS₂m : MeasurableSet S₂ :=
    (measurableSet_Icc.preimage Complex.measurable_re).inter
      (measurableSet_Ici.preimage Complex.measurable_im)
  refine lt_of_le_of_lt (lintegral_mono hinner) ?_
  rw [lintegral_indicator hS₂m,
    hypMeasure_lintegral_im_fn (φ := fun y => ENNReal.ofReal (K * y ^ (2 * α - 1)))
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) measurableSet_Ici
      (fun y (hy : b₀ ≤ y) => lt_of_lt_of_le hb₀ hy)
      (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const _).const_mul K))]
  have htail_int : IntegrableOn (fun y : ℝ => y ^ (2 * α - 3)) (Set.Ioi (b₀ / 2)) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (half_pos hb₀)
  have htail_lt : ∫⁻ y in Set.Ici b₀,
      ENNReal.ofReal (K * y ^ (2 * α - 1)) * ENNReal.ofReal ((y ^ 2)⁻¹) < ⊤ := by
    have heq : ∀ y ∈ Set.Ici b₀,
        ENNReal.ofReal (K * y ^ (2 * α - 1)) * ENNReal.ofReal ((y ^ 2)⁻¹) =
          ENNReal.ofReal K * ENNReal.ofReal (y ^ (2 * α - 3)) := fun y (hy : b₀ ≤ y) => by
      have hyp : 0 < y := lt_of_lt_of_le hb₀ hy
      rw [← ENNReal.ofReal_mul (mul_nonneg hK_nn (Real.rpow_nonneg hyp.le _)),
        ← ENNReal.ofReal_mul hK_nn]
      congr 1
      have : (y ^ 2)⁻¹ = y ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hyp.le]; norm_cast
      rw [mul_assoc, this, ← Real.rpow_add hyp]; ring_nf
    have hmr : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ (2 * α - 3))) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (2 * α - 3))
    rw [setLIntegral_congr_fun measurableSet_Ici heq, lintegral_const_mul (ENNReal.ofReal K) hmr]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hIci : IntegrableOn (fun y : ℝ => y ^ (2 * α - 3)) (Set.Ici b₀) volume :=
      htail_int.mono_set (fun y (hy : b₀ ≤ y) => show b₀ / 2 < y by linarith)
    have hnn : ∀ᵐ y ∂(volume.restrict (Set.Ici b₀)), 0 ≤ y ^ (2 * α - 3) :=
      (ae_restrict_mem measurableSet_Ici).mono fun y (hy : b₀ ≤ y) =>
        Real.rpow_nonneg (lt_of_lt_of_le hb₀ hy).le _
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hIci.2
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail_lt

private lemma siegelBox_measure_lt_top (v₁ v₂ : ℝ × ℝ)
    {r₁ r₂ Y_lo : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hY : 0 < Y_lo) :
    OMA.S_mo_259311.hypMeasureH2 (siegelBox v₁ v₂ r₁ r₂ Y_lo) < ⊤ := by
  simpa using siegelBox_rpow_lintegral_lt_top v₁ v₂ hr₁ hr₁₂ hY (zero_lt_one : (0 : ℝ) < 1)

private lemma isCompact_siegelSlab {v₁ v₂ : ℝ × ℝ}
    (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {r₁ r₂ Y_lo Y_hi : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hY : 0 < Y_lo) :
    IsCompact {w ∈ siegelBox v₁ v₂ r₁ r₂ Y_lo | w.1.im * w.2.im ≤ Y_hi} := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  let S := {w ∈ siegelBox v₁ v₂ r₁ r₂ Y_lo | w.1.im * w.2.im ≤ Y_hi}
  let L₁ : ℝ := |v₁.1| + |v₂.1|
  let L₂ : ℝ := |v₁.2| + |v₂.2|
  let b_lo : ℝ := Real.sqrt (Y_lo / r₂)
  let b_hi : ℝ := Real.sqrt (max Y_hi Y_lo / r₁)
  let a_lo : ℝ := r₁ * b_lo
  let a_hi : ℝ := r₂ * b_hi
  have hb_lo : 0 < b_lo := Real.sqrt_pos.mpr (div_pos hY hr₂)
  have ha_lo : 0 < a_lo := mul_pos hr₁ hb_lo
  have hsub : S ⊆ Metric.closedBall (0 : ℂ × ℂ) (L₁ + L₂ + a_hi + b_hi + 1) := by
    rintro w ⟨⟨⟨hy₁, hy₂⟩, ⟨s₁, hs₁, s₂, hs₂, hr1, hr2⟩, hlo, hhi, hplo⟩, hphi⟩
    have hs1a : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
    have hs2a : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
    have hx1 : |w.1.re| ≤ L₁ := by
      rw [hr1]; exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
          (mul_le_of_le_one_left (abs_nonneg _) hs2a))
    have hx2 : |w.2.re| ≤ L₂ := by
      rw [hr2]; exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs1a)
          (mul_le_of_le_one_left (abs_nonneg _) hs2a))
    have hy2_hi : w.2.im ≤ b_hi := by
      have h1 : r₁ * w.2.im ≤ w.1.im := (le_div_iff₀ hy₂).mp hlo
      have h2 : w.2.im ^ 2 ≤ max Y_hi Y_lo / r₁ := by
        rw [le_div_iff₀ hr₁]
        calc w.2.im ^ 2 * r₁ = (r₁ * w.2.im) * w.2.im := by ring
          _ ≤ w.1.im * w.2.im := mul_le_mul_of_nonneg_right h1 hy₂.le
          _ ≤ max Y_hi Y_lo := hphi.trans (le_max_left _ _)
      exact (by rw [← Real.sqrt_sq hy₂.le]; exact Real.sqrt_le_sqrt h2)
    have hy1_hi : w.1.im ≤ a_hi :=
      ((div_le_iff₀ hy₂).mp hhi).trans (mul_le_mul_of_nonneg_left hy2_hi hr₂.le)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have hn1 : ‖w.1‖ ≤ L₁ + a_hi :=
      (Complex.norm_le_abs_re_add_abs_im w.1).trans
        (add_le_add hx1 (by rw [abs_of_pos hy₁]; exact hy1_hi))
    have hn2 : ‖w.2‖ ≤ L₂ + b_hi :=
      (Complex.norm_le_abs_re_add_abs_im w.2).trans
        (add_le_add hx2 (by rw [abs_of_pos hy₂]; exact hy2_hi))
    have hL1 : 0 ≤ L₁ := by dsimp only [L₁]; positivity
    have hL2 : 0 ≤ L₂ := by dsimp only [L₂]; positivity
    exact max_le (by linarith [hy₂.le]) (by linarith [hy₁.le])
  have hclosed : IsClosed S := by
    have heq : S =
        {w : ℂ × ℂ | b_lo ≤ w.2.im} ∩ {w | a_lo ≤ w.1.im} ∩
        {w | (w.1.re * v₂.2 - w.2.re * v₂.1) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1} ∩
        {w | (v₁.1 * w.2.re - v₁.2 * w.1.re) / (v₁.1 * v₂.2 - v₁.2 * v₂.1) ∈ Set.Icc (0 : ℝ) 1} ∩
        {w | r₁ * w.2.im ≤ w.1.im} ∩ {w | w.1.im ≤ r₂ * w.2.im} ∩
        {w | Y_lo ≤ w.1.im * w.2.im} ∩ {w | w.1.im * w.2.im ≤ Y_hi} := by
      ext w
      simp only [S, siegelBox, OMA.S_mo_259311.H2, Set.mem_inter_iff,
        paral_iff_coords hΔ]
      constructor
      · rintro ⟨⟨⟨hy₁, hy₂⟩, ⟨hc1, hc2⟩, hlo, hhi, hplo⟩, hphi⟩
        have h1 : r₁ * w.2.im ≤ w.1.im := (le_div_iff₀ hy₂).mp hlo
        have h2 : w.1.im ≤ r₂ * w.2.im := (div_le_iff₀ hy₂).mp hhi
        have hblo : b_lo ≤ w.2.im := by
          have hsq : Y_lo / r₂ ≤ w.2.im ^ 2 := by
            rw [div_le_iff₀ hr₂]; nlinarith
          exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hy₂.le])
        have halo : a_lo ≤ w.1.im := (mul_le_mul_of_nonneg_left hblo hr₁.le).trans h1
        exact ⟨⟨⟨⟨⟨⟨⟨hblo, halo⟩, hc1⟩, hc2⟩, h1⟩, h2⟩, hplo⟩, hphi⟩
      · rintro ⟨⟨⟨⟨⟨⟨⟨hblo, halo⟩, hc1⟩, hc2⟩, h1⟩, h2⟩, hplo⟩, hphi⟩
        have hy₂ : 0 < w.2.im := lt_of_lt_of_le hb_lo hblo
        have hy₁ : 0 < w.1.im := lt_of_lt_of_le ha_lo halo
        exact ⟨⟨⟨hy₁, hy₂⟩, ⟨hc1, hc2⟩, (le_div_iff₀ hy₂).mpr h1, (div_le_iff₀ hy₂).mpr h2, hplo⟩,
          hphi⟩
    rw [heq]
    have cr1 : Continuous (fun w : ℂ × ℂ => w.1.re) := Complex.continuous_re.comp continuous_fst
    have cr2 : Continuous (fun w : ℂ × ℂ => w.2.re) := Complex.continuous_re.comp continuous_snd
    have ci1 : Continuous (fun w : ℂ × ℂ => w.1.im) := Complex.continuous_im.comp continuous_fst
    have ci2 : Continuous (fun w : ℂ × ℂ => w.2.im) := Complex.continuous_im.comp continuous_snd
    refine (((((((isClosed_le continuous_const ci2).inter
      (isClosed_le continuous_const ci1)).inter
      (isClosed_Icc.preimage (((cr1.mul continuous_const).sub (cr2.mul continuous_const)).div_const _))).inter
      (isClosed_Icc.preimage (((continuous_const.mul cr2).sub (continuous_const.mul cr1)).div_const _))).inter
      (isClosed_le (continuous_const.mul ci2) ci1)).inter
      (isClosed_le ci1 (continuous_const.mul ci2))).inter
      (isClosed_le continuous_const (ci1.mul ci2))).inter
      (isClosed_le (ci1.mul ci2) continuous_const)
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

private lemma integral_torus_gl2_int (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : |A.det| = 1)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hp1 : ∀ s₁ s₂, g (s₁ + 1, s₂) = g (s₁, s₂))
    (hp2 : ∀ s₁ s₂, g (s₁, s₂ + 1) = g (s₁, s₂)) :
    (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      g ((A 0 0 : ℝ) * s₁ + (A 1 0 : ℝ) * s₂, (A 0 1 : ℝ) * s₁ + (A 1 1 : ℝ) * s₂)) =
    ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂) := by
  have hper1 : ∀ (k : ℤ) (s₁ s₂ : ℝ), g (s₁ + (k : ℝ), s₂) = g (s₁, s₂) := by
    have hnat : ∀ (n : ℕ) (s₁ s₂ : ℝ), g (s₁ + (n : ℝ), s₂) = g (s₁, s₂) := fun n => by
      induction n with
      | zero => intro s₁ s₂; simp
      | succ n ih => intro s₁ s₂; push_cast; rw [← add_assoc, hp1, ih]
    intro k s₁ s₂; cases k with
    | ofNat n => simpa using hnat n s₁ s₂
    | negSucc n =>
      have := hnat (n + 1) (s₁ + (Int.negSucc n : ℝ)) s₂
      rw [show s₁ + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s₁ by
        simp only [Int.negSucc_eq]; push_cast; ring] at this
      exact this.symm
  have hper2 : ∀ (k : ℤ) (s₁ s₂ : ℝ), g (s₁, s₂ + (k : ℝ)) = g (s₁, s₂) := by
    have hnat : ∀ (n : ℕ) (s₁ s₂ : ℝ), g (s₁, s₂ + (n : ℝ)) = g (s₁, s₂) := fun n => by
      induction n with
      | zero => intro s₁ s₂; simp
      | succ n ih => intro s₁ s₂; push_cast; rw [← add_assoc, hp2, ih]
    intro k s₁ s₂; cases k with
    | ofNat n => simpa using hnat n s₁ s₂
    | negSucc n =>
      have := hnat (n + 1) s₁ (s₂ + (Int.negSucc n : ℝ))
      rw [show s₂ + (Int.negSucc n : ℝ) + ((n + 1 : ℕ) : ℝ) = s₂ by
        simp only [Int.negSucc_eq]; push_cast; ring] at this
      exact this.symm
  have hper : ∀ (v : ℤ × ℤ) (x : ℝ × ℝ), g (x.1 + (v.1 : ℝ), x.2 + (v.2 : ℝ)) = g x :=
    fun v x => (hper1 v.1 x.1 _).trans (hper2 v.2 x.1 x.2)
  let d : ℤ := A.det
  have hd2 : d * d = 1 := by
    have : |d| * |d| = 1 := by rw [hA, mul_one]
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg d)] at this
  have hdet_eq : A 0 0 * A 1 1 - A 0 1 * A 1 0 = d := (Matrix.det_fin_two A).symm
  have hdR2 : (d : ℝ) * ((A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ)) = 1 := by
    exact_mod_cast (by rw [hdet_eq]; exact hd2 : d * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 1)
  let B00 : ℤ := d * A 1 1; let B01 : ℤ := -(d * A 1 0)
  let B10 : ℤ := -(d * A 0 1); let B11 : ℤ := d * A 0 0
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((A 0 0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     (A 1 0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((A 0 1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     (A 1 1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Linv : ℝ × ℝ → ℝ × ℝ := fun u =>
    ((B00 : ℝ) * u.1 + (B01 : ℝ) * u.2, (B10 : ℝ) * u.1 + (B11 : ℝ) * u.2)
  have hleft : ∀ s : ℝ × ℝ, Linv (L s) = s := fun ⟨s₁, s₂⟩ => by
    ext <;> (simp only [L, Linv, B00, B01, B10, B11, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply,
      smul_eq_mul]; push_cast)
    · linear_combination s₁ * hdR2
    · linear_combination s₂ * hdR2
  have hright : ∀ u : ℝ × ℝ, L (Linv u) = u := fun ⟨u₁, u₂⟩ => by
    ext <;> (simp only [L, Linv, B00, B01, B10, B11, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply,
      smul_eq_mul]; push_cast)
    · linear_combination u₁ * hdR2
    · linear_combination u₂ * hdR2
  have hdetL : |L.det| = 1 := by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun x i => if i = 0 then x.1 else x.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun _ => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    change |LinearMap.det L.toLinearMap| = 1
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hb0 : b 0 = (1, 0) := by simp [b, Module.Basis.coe_ofEquivFun]
    have hb1 : b 1 = (0, 1) := by simp [b, Module.Basis.coe_ofEquivFun]
    have hval : LinearMap.toMatrix b b L.toLinearMap 0 0 *
          LinearMap.toMatrix b b L.toLinearMap 1 1 -
        LinearMap.toMatrix b b L.toLinearMap 0 1 *
          LinearMap.toMatrix b b L.toLinearMap 1 0 = (d : ℝ) := by
      simp only [LinearMap.toMatrix_apply, hb0, hb1, ContinuousLinearMap.coe_coe]
      have e00 : (b.repr (L (1, 0))) 0 = (A 0 0 : ℝ) := by simp [b, L]
      have e11 : (b.repr (L (0, 1))) 1 = (A 1 1 : ℝ) := by simp [b, L]
      have e01 : (b.repr (L (0, 1))) 0 = (A 1 0 : ℝ) := by simp [b, L]
      have e10 : (b.repr (L (1, 0))) 1 = (A 0 1 : ℝ) := by simp [b, L]
      rw [e00, e11, e01, e10]
      have hdR : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = (d : ℝ) := by exact_mod_cast hdet_eq
      linarith
    have hAR : |(A.det : ℝ)| = 1 := by rw [← Int.cast_abs]; exact_mod_cast hA
    rw [hval, hAR]
  let cube : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hcm : MeasurableSet cube := measurableSet_Ico.prod measurableSet_Ico
  have iter_eq : ∀ {φ : ℝ × ℝ → ℂ}, Continuous φ →
      (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, φ (s₁, s₂)) = ∫ s in cube, φ s := fun {φ} hφ => by
    have hi : IntegrableOn φ cube (volume.prod volume) :=
      (hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
    calc (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, φ (s₁, s₂))
        = ∫ s₁ in Set.Ioc (0 : ℝ) 1, ∫ s₂ in Set.Ico (0 : ℝ) 1, φ (s₁, s₂) := by
          simp only [intervalIntegral.integral_of_le zero_le_one,
            integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
      _ = ∫ s₁ in Set.Ico (0 : ℝ) 1, ∫ s₂ in Set.Ico (0 : ℝ) 1, φ (s₁, s₂) := by
          rw [integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
      _ = ∫ s in cube, φ s := (setIntegral_prod φ hi).symm
  change (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (L (s₁, s₂))) =
    ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)
  rw [iter_eq (φ := fun s => g (L s)) (hg.comp L.continuous), iter_eq hg]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hcm
    (fun s _ => L.hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ hab => by rw [← hleft a, ← hleft b, hab]) g
  simp only [hdetL, one_smul] at hjac
  rw [← hjac]
  let M : ℕ := (A 0 0).natAbs + (A 1 0).natAbs + (A 0 1).natAbs + (A 1 1).natAbs + 2
  let fs : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  have hmem_fs : ∀ s ∈ cube, ∀ u ∈ cube, ∀ v : ℤ × ℤ,
      L s = (u.1 + (v.1 : ℝ), u.2 + (v.2 : ℝ)) → v ∈ fs := by
    rintro ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩ ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ⟨m, n⟩ he
    have hs1a : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2.le⟩
    have hs2a : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2.le⟩
    have hL1 : |(L (s₁, s₂)).1| ≤ |(A 0 0 : ℝ)| + |(A 1 0 : ℝ)| := by
      change |(A 0 0 : ℝ) * s₁ + (A 1 0 : ℝ) * s₂| ≤ _; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs1a) (mul_le_of_le_one_right (abs_nonneg _) hs2a)
    have hL2 : |(L (s₁, s₂)).2| ≤ |(A 0 1 : ℝ)| + |(A 1 1 : ℝ)| := by
      change |(A 0 1 : ℝ) * s₁ + (A 1 1 : ℝ) * s₂| ≤ _; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hs1a) (mul_le_of_le_one_right (abs_nonneg _) hs2a)
    have ha_eq : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [ha_eq, ha_eq] at hL1; rw [ha_eq, ha_eq] at hL2
    have hm_bd : |(m : ℝ)| ≤ (M : ℝ) := by
      have he1 : (m : ℝ) = (L (s₁, s₂)).1 - u₁ := by linarith [congrArg Prod.fst he]
      rw [he1]; refine (abs_sub _ _).trans ?_
      have hu1a : |u₁| ≤ 1 := abs_le.mpr ⟨by linarith [hu₁.1], hu₁.2.le⟩
      dsimp only [M]; push_cast; linarith
    have hn_bd : |(n : ℝ)| ≤ (M : ℝ) := by
      have he2 : (n : ℝ) = (L (s₁, s₂)).2 - u₂ := by linarith [congrArg Prod.snd he]
      rw [he2]; refine (abs_sub _ _).trans ?_
      have hu2a : |u₂| ≤ 1 := abs_le.mpr ⟨by linarith [hu₂.1], hu₂.2.le⟩
      dsimp only [M]; push_cast; linarith
    have hmi : |m| ≤ (M : ℤ) := by exact_mod_cast hm_bd
    have hni : |n| ≤ (M : ℤ) := by exact_mod_cast hn_bd
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hmi),
      Finset.mem_Icc.mpr (abs_le.mp hni)⟩
  have hLcm : MeasurableSet (L '' cube) := by
    have : L '' cube = Linv ⁻¹' cube := by
      ext y; constructor
      · rintro ⟨s, hs, rfl⟩; change Linv (L s) ∈ cube; rwa [hleft]
      · intro hy; exact ⟨Linv y, hy, hright y⟩
    rw [this]; exact hcm.preimage
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).prodMk
       ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).measurable
  let P : ℤ × ℤ → Set (ℝ × ℝ) := fun v =>
    (L '' cube) ∩ (fun y : ℝ × ℝ => (y.1 - (v.1 : ℝ), y.2 - (v.2 : ℝ))) ⁻¹' cube
  let Qs : ℤ × ℤ → Set (ℝ × ℝ) := fun v =>
    cube ∩ (fun u : ℝ × ℝ => (u.1 + (v.1 : ℝ), u.2 + (v.2 : ℝ))) ⁻¹' (L '' cube)
  have hPm : ∀ v, MeasurableSet (P v) := fun v => hLcm.inter (hcm.preimage
    ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)).measurable)
  have hQm : ∀ v, MeasurableSet (Qs v) := fun v => hcm.inter (hLcm.preimage
    ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)).measurable)
  have hP_union : (⋃ v ∈ fs, P v) = L '' cube := by
    ext y; simp only [Set.mem_iUnion, P, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨_, _, hy, _⟩; exact hy
    · rintro ⟨s, hs, rfl⟩
      let v : ℤ × ℤ := (⌊(L s).1⌋, ⌊(L s).2⌋)
      have hu : ((L s).1 - (v.1 : ℝ), (L s).2 - (v.2 : ℝ)) ∈ cube :=
        ⟨⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩,
         ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩⟩
      exact ⟨v, hmem_fs s hs _ hu v (by ext <;> simp [v]), ⟨s, hs, rfl⟩, hu⟩
  have hQ_union : (⋃ v ∈ fs, Qs v) = cube := by
    ext u; simp only [Set.mem_iUnion, Qs, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨_, _, hu, _⟩; exact hu
    · intro hu
      let x := Linv u
      let k₁ : ℤ := -⌊x.1⌋; let k₂ : ℤ := -⌊x.2⌋
      let s : ℝ × ℝ := (x.1 + (k₁ : ℝ), x.2 + (k₂ : ℝ))
      have hs : s ∈ cube :=
        ⟨⟨by dsimp only [s, k₁]; push_cast; linarith [Int.floor_le x.1],
          by dsimp only [s, k₁]; push_cast; linarith [Int.lt_floor_add_one x.1]⟩,
         ⟨by dsimp only [s, k₂]; push_cast; linarith [Int.floor_le x.2],
          by dsimp only [s, k₂]; push_cast; linarith [Int.lt_floor_add_one x.2]⟩⟩
      let v : ℤ × ℤ := (A 0 0 * k₁ + A 1 0 * k₂, A 0 1 * k₁ + A 1 1 * k₂)
      have hLs : L s = (u.1 + (v.1 : ℝ), u.2 + (v.2 : ℝ)) := by
        have h1 : s = x + ((k₁ : ℝ), (k₂ : ℝ)) := rfl
        rw [h1, map_add, hright u]
        ext <;> (simp [L, v]; try ring)
      exact ⟨v, hmem_fs s hs u hu v hLs, hu, ⟨s, hs, hLs⟩⟩
  have hP_disj : (fs : Set (ℤ × ℤ)).PairwiseDisjoint P := fun v₁ _ v₂ _ hne =>
    Set.disjoint_left.mpr fun y hy1 hy2 => hne (by
      have a1 : 0 ≤ y.1 - v₁.1 ∧ y.1 - v₁.1 < 1 := hy1.2.1
      have a2 : 0 ≤ y.1 - v₂.1 ∧ y.1 - v₂.1 < 1 := hy2.2.1
      have b1 : 0 ≤ y.2 - v₁.2 ∧ y.2 - v₁.2 < 1 := hy1.2.2
      have b2 : 0 ≤ y.2 - v₂.2 ∧ y.2 - v₂.2 < 1 := hy2.2.2
      have e1 : v₁.1 = v₂.1 := by
        have l1 : v₁.1 - v₂.1 < 1 := by exact_mod_cast (show (v₁.1 : ℝ) - v₂.1 < 1 by linarith)
        have l2 : (-1 : ℤ) < v₁.1 - v₂.1 := by exact_mod_cast (show (-1 : ℝ) < v₁.1 - v₂.1 by linarith)
        omega
      have e2 : v₁.2 = v₂.2 := by
        have l1 : v₁.2 - v₂.2 < 1 := by exact_mod_cast (show (v₁.2 : ℝ) - v₂.2 < 1 by linarith)
        have l2 : (-1 : ℤ) < v₁.2 - v₂.2 := by exact_mod_cast (show (-1 : ℝ) < v₁.2 - v₂.2 by linarith)
        omega
      exact Prod.ext e1 e2)
  have hQ_disj : (fs : Set (ℤ × ℤ)).PairwiseDisjoint Qs := fun v₁ _ v₂ _ hne =>
    Set.disjoint_left.mpr fun u ⟨_, s₁, hs₁, he1⟩ ⟨_, s₂, hs₂, he2⟩ => hne (by
      let d1 : ℤ := v₁.1 - v₂.1; let d2 : ℤ := v₁.2 - v₂.2
      let m1 : ℤ := B00 * d1 + B01 * d2; let m2 : ℤ := B10 * d1 + B11 * d2
      have hs_diff : (s₁.1 - s₂.1, s₁.2 - s₂.2) = ((m1 : ℝ), (m2 : ℝ)) := by
        have hLdiff : L (s₁ - s₂) = ((d1 : ℝ), (d2 : ℝ)) := by
          rw [map_sub, he1, he2]; ext <;> (simp [d1, d2]; try ring)
        have := congrArg Linv hLdiff; rw [hleft] at this
        exact Prod.ext (by simpa [Linv, m1] using congrArg Prod.fst this)
          (by simpa [Linv, m2] using congrArg Prod.snd this)
      have hm1 : m1 = 0 := by
        have r1 : (m1 : ℝ) = s₁.1 - s₂.1 := (congrArg Prod.fst hs_diff).symm
        have l1 : m1 < 1 := by exact_mod_cast (show (m1 : ℝ) < 1 by linarith [hs₁.1.2, hs₂.1.1])
        have l2 : (-1 : ℤ) < m1 := by exact_mod_cast (show (-1 : ℝ) < m1 by linarith [hs₁.1.1, hs₂.1.2])
        omega
      have hm2 : m2 = 0 := by
        have r2 : (m2 : ℝ) = s₁.2 - s₂.2 := (congrArg Prod.snd hs_diff).symm
        have l1 : m2 < 1 := by exact_mod_cast (show (m2 : ℝ) < 1 by linarith [hs₁.2.2, hs₂.2.1])
        have l2 : (-1 : ℤ) < m2 := by exact_mod_cast (show (-1 : ℝ) < m2 by linarith [hs₁.2.1, hs₂.2.2])
        omega
      have hs_eq : s₁ = s₂ := by
        ext
        · linarith [show s₁.1 - s₂.1 = (m1 : ℝ) from congrArg Prod.fst hs_diff,
            show (m1 : ℝ) = 0 by simp [hm1]]
        · linarith [show s₁.2 - s₂.2 = (m2 : ℝ) from congrArg Prod.snd hs_diff,
            show (m2 : ℝ) = 0 by simp [hm2]]
      rw [hs_eq, he2] at he1
      exact Prod.ext (by exact_mod_cast add_left_cancel (congrArg Prod.fst he1).symm)
        (by exact_mod_cast add_left_cancel (congrArg Prod.snd he1).symm))
  have hLc_int : IntegrableOn g (L '' cube) volume :=
    (hg.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).image L.continuous)).mono_set
      (Set.image_mono (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self))
  have hc_int : IntegrableOn g cube volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  have hPQ : ∀ v, ∫ y in P v, g y = ∫ u in Qs v, g u := fun v => by
    let sh : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))
    have hpre : (fun u : ℝ × ℝ => u + sh) ⁻¹' P v = Qs v := by
      ext u; exact ⟨fun ⟨⟨s, hs, h⟩, hu⟩ => ⟨by simpa [sh] using hu, ⟨s, hs, h⟩⟩,
        fun ⟨hu, ⟨s, hs, h⟩⟩ => ⟨⟨s, hs, h⟩, by simpa [sh] using hu⟩⟩
    rw [← integral_indicator (hPm v), ← integral_add_right_eq_self (fun y => (P v).indicator g y) sh,
      ← integral_indicator (hQm v)]
    congr 1; ext u
    have hmem_pre : ∀ w : ℝ × ℝ, w + sh ∈ P v ↔ w ∈ Qs v := fun w => by
      simpa only [Set.mem_preimage] using Set.ext_iff.mp hpre w
    by_cases hu : u ∈ Qs v
    · have hp : u + sh ∈ P v := by rwa [← hpre] at hu
      simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hu]
      exact hper v u
    · have hp : u + sh ∉ P v := by rwa [← hpre] at hu
      simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [← hP_union, ← hQ_union,
    integral_biUnion_finset fs (fun v _ => hPm v) hP_disj
      (fun v _ => hLc_int.mono_set Set.inter_subset_left),
    integral_biUnion_finset fs (fun v _ => hQm v) hQ_disj
      (fun v _ => hc_int.mono_set Set.inter_subset_left)]
  exact Finset.sum_congr rfl fun v _ => hPQ v

private lemma torus_y_lintegral_le_hyp {v₁ v₂ : ℝ × ℝ}
    (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {T : Set (ℂ × ℂ)} (hTm : MeasurableSet T)
    {Ω : Set (ℝ × ℝ)} (hΩm : MeasurableSet Ω) (hΩ_pos : ∀ y ∈ Ω, 0 < y.1 ∧ 0 < y.2)
    (hsub : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Ω,
      (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I,
       ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I) ∈ T)
    {Φ : ℂ × ℂ → ℝ≥0∞} (hΦm : Measurable Φ) :
    ∫⁻ y in Ω,
      (∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Φ (((s.1 * v₁.1 + s.2 * v₂.1 : ℝ) : ℂ) + (y.1 : ℂ) * Complex.I,
           ((s.1 * v₁.2 + s.2 * v₂.2 : ℝ) : ℂ) + (y.2 : ℂ) * Complex.I) ∂(volume.prod volume)) *
      ENNReal.ofReal ((y.1 ^ 2)⁻¹ * (y.2 ^ 2)⁻¹) ∂(volume.prod volume) ≤
    ENNReal.ofReal (|v₁.1 * v₂.2 - v₁.2 * v₂.1|⁻¹) *
      ∫⁻ w in T, Φ w ∂OMA.S_mo_259311.hypMeasureH2 := by
  set Δ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  let Lv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun s => (s.1 * v₁.1 + s.2 * v₂.1, s.1 * v₁.2 + s.2 * v₂.2)
      invFun := fun x => ((x.1 * v₂.2 - x.2 * v₂.1) / Δ, (v₁.1 * x.2 - v₁.2 * x.1) / Δ)
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp <;> ring
      left_inv := fun ⟨s₁, s₂⟩ => by
        ext <;> (dsimp only; rw [div_eq_iff hΔ]; dsimp only [Δ]; ring)
      right_inv := fun ⟨x₁, x₂⟩ => by
        ext <;> (dsimp only; field_simp [hΔ]; dsimp only [Δ]; ring) }
  have hdetLv : |LinearMap.det Lv.toLinearMap| = |Δ| := by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun x i => if i = 0 then x.1 else x.2
          invFun := fun f => (f 0, f 1)
          left_inv := fun _ => by simp
          right_inv := fun f => by ext i; fin_cases i <;> simp
          map_add' := fun _ _ => by ext i; fin_cases i <;> simp
          map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hb0 : b 0 = (1, 0) := by simp [b, Module.Basis.coe_ofEquivFun]
    have hb1 : b 1 = (0, 1) := by simp [b, Module.Basis.coe_ofEquivFun]
    have hval : LinearMap.toMatrix b b Lv.toLinearMap 0 0 *
          LinearMap.toMatrix b b Lv.toLinearMap 1 1 -
        LinearMap.toMatrix b b Lv.toLinearMap 0 1 *
          LinearMap.toMatrix b b Lv.toLinearMap 1 0 = Δ := by
      simp only [LinearMap.toMatrix_apply, hb0, hb1]
      have e00 : (b.repr (Lv (1, 0))) 0 = v₁.1 := by simp [b, Lv]
      have e11 : (b.repr (Lv (0, 1))) 1 = v₂.2 := by simp [b, Lv]
      have e01 : (b.repr (Lv (0, 1))) 0 = v₂.1 := by simp [b, Lv]
      have e10 : (b.repr (Lv (1, 0))) 1 = v₁.2 := by simp [b, Lv]
      dsimp only [Δ]; change (b.repr (Lv (1, 0))) 0 * (b.repr (Lv (0, 1))) 1 -
        (b.repr (Lv (0, 1))) 0 * (b.repr (Lv (1, 0))) 1 = _
      rw [e00, e11, e01, e10]; ring
    rw [hval]
  let sq01 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hsqm : MeasurableSet sq01 := measurableSet_Icc.prod measurableSet_Icc
  let P : Set (ℝ × ℝ) := Lv '' sq01
  have hPm : MeasurableSet P := by
    have : P = Lv.symm ⁻¹' sq01 := by
      ext x; exact ⟨fun ⟨s, hs, h⟩ => by simpa [← h] using hs,
        fun hx => ⟨Lv.symm x, hx, Lv.apply_symm_apply x⟩⟩
    rw [this]; exact hsqm.preimage Lv.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hmap_Lv : ∀ {ψ : ℝ × ℝ → ℝ≥0∞}, Measurable ψ →
      ∫⁻ s in sq01, ψ (Lv s) ∂(volume.prod volume) =
        ENNReal.ofReal (|Δ|⁻¹) * ∫⁻ x in P, ψ x ∂(volume.prod volume) := fun {ψ} hψ => by
    have hme : MeasurableEquiv (ℝ × ℝ) (ℝ × ℝ) :=
      Lv.toLinearMap.continuous_of_finiteDimensional |> fun hc =>
      { toEquiv := Lv.toEquiv
        measurable_toFun := hc.measurable
        measurable_invFun := Lv.symm.toLinearMap.continuous_of_finiteDimensional.measurable }
    have hmap : Measure.map Lv (volume : Measure (ℝ × ℝ)) =
        ENNReal.ofReal (|Δ|⁻¹) • (volume : Measure (ℝ × ℝ)) := by
      ext S hS
      have hLv_m : Measurable (Lv : ℝ × ℝ → ℝ × ℝ) := Lv.toLinearMap.continuous_of_finiteDimensional.measurable
      rw [Measure.map_apply hLv_m hS, Measure.smul_apply, smul_eq_mul]
      have hpre : Lv ⁻¹' S = Lv.symm.toLinearMap '' S := by
        ext s; exact ⟨fun h => ⟨Lv s, h, Lv.symm_apply_apply s⟩, fun ⟨x, hx, he⟩ => by simpa [← he] using hx⟩
      have hdet_inv : |LinearMap.det Lv.symm.toLinearMap| = |Δ|⁻¹ := by
        have hm : LinearMap.det Lv.toLinearMap * LinearMap.det Lv.symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp, show Lv.toLinearMap.comp Lv.symm.toLinearMap = LinearMap.id from
            LinearMap.ext Lv.apply_symm_apply, LinearMap.det_id]
        exact eq_inv_of_mul_eq_one_right (by rw [← hdetLv, ← abs_mul, hm, abs_one])
      rw [hpre, Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) Lv.symm.toLinearMap S, hdet_inv]
    have hind : ∀ s, sq01.indicator (ψ ∘ Lv) s = (P.indicator ψ) (Lv s) := fun s => by
      by_cases hs : s ∈ sq01
      · have hP : Lv s ∈ P := ⟨s, hs, rfl⟩; simp [hs, hP]
      · have hP : Lv s ∉ P := by rintro ⟨s', hs', he⟩; exact hs (Lv.injective he ▸ hs')
        simp [hs, hP]
    have hLv_m : Measurable (Lv : ℝ × ℝ → ℝ × ℝ) := Lv.toLinearMap.continuous_of_finiteDimensional.measurable
    calc ∫⁻ s in sq01, ψ (Lv s) ∂(volume.prod volume)
        = ∫⁻ s, (P.indicator ψ) (Lv s) ∂(volume : Measure (ℝ × ℝ)) := by
            rw [← lintegral_indicator hsqm]; exact lintegral_congr hind
      _ = ∫⁻ x, P.indicator ψ x ∂(Measure.map Lv (volume : Measure (ℝ × ℝ))) :=
            (lintegral_map (hψ.indicator hPm) hLv_m).symm
      _ = ENNReal.ofReal (|Δ|⁻¹) * ∫⁻ x in P, ψ x ∂(volume.prod volume) := by
            rw [hmap, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hPm]; rfl
  let mkC : (ℝ × ℝ) × (ℝ × ℝ) → ℂ × ℂ := fun ⟨x, y⟩ =>
    ((x.1 : ℂ) + (y.1 : ℂ) * Complex.I, (x.2 : ℂ) + (y.2 : ℂ) * Complex.I)
  have hmp_mkC : MeasurePreserving mkC
      ((volume.prod volume).prod (volume.prod volume))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) := by
    let eC := Complex.measurableEquivRealProd.symm
    have heC : MeasurePreserving eC (volume.prod volume) (volume : Measure ℂ) :=
      Complex.volume_preserving_equiv_real_prod.symm
    have htr : MeasurePreserving (Equiv.prodProdProdComm ℝ ℝ ℝ ℝ)
        ((volume.prod volume).prod (volume.prod volume))
        ((volume.prod volume).prod (volume.prod volume)) := by
      let μ : Measure ℝ := volume
      have ha1 := measurePreserving_prodAssoc μ μ (μ.prod μ)
      have ha1s := ha1.symm MeasurableEquiv.prodAssoc
      have ha2 := measurePreserving_prodAssoc μ μ μ
      have ha2s := ha2.symm MeasurableEquiv.prodAssoc
      have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (μ.prod μ) (μ.prod μ) :=
        ⟨measurable_swap, Measure.prod_swap⟩
      have hmid := ha2.comp ((hsw.prod (MeasurePreserving.id μ)).comp ha2s)
      have htot := ha1s.comp (((MeasurePreserving.id μ).prod hmid).comp ha1)
      have hfeq : (Equiv.prodProdProdComm ℝ ℝ ℝ ℝ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) =
          ⇑MeasurableEquiv.prodAssoc.symm ∘
            Prod.map id (⇑MeasurableEquiv.prodAssoc ∘
              Prod.map Prod.swap id ∘ ⇑MeasurableEquiv.prodAssoc.symm) ∘
            ⇑MeasurableEquiv.prodAssoc := by
        funext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
      rw [hfeq]; exact htot
    let tr : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
      { toEquiv := Equiv.prodProdProdComm ℝ ℝ ℝ ℝ
        measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    have hcomp : (Prod.map eC eC) ∘ tr = mkC := by
      funext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
      have heC_ap : ∀ a b : ℝ, eC (a, b) = (a : ℂ) + (b : ℂ) * Complex.I := fun a b =>
        Complex.ext (by change (Complex.equivRealProdCLM.symm (a, b)).re = _; simp)
                    (by change (Complex.equivRealProdCLM.symm (a, b)).im = _; simp)
      change (eC (x₁, y₁), eC (x₂, y₂)) = mkC ((x₁, x₂), (y₁, y₂))
      rw [heC_ap, heC_ap]
    rw [← hcomp]; exact (heC.prod heC).comp htr
  let d1 : ℂ → ℝ≥0∞ := fun z => if 0 < z.im then ENNReal.ofReal ((z.im ^ 2)⁻¹) else 0
  have hd1m : Measurable d1 :=
    Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
      (ENNReal.measurable_ofReal.comp ((Complex.measurable_im.pow_const 2).inv)) measurable_const
  have hprod_eq : ∫⁻ w in T, Φ w ∂OMA.S_mo_259311.hypMeasureH2 =
      ∫⁻ w, T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) w ∂((volume : Measure ℂ).prod volume) := by
    have : SFinite OMA.S_mo_259311.hypMeasure := by
      dsimp only [OMA.S_mo_259311.hypMeasure]; infer_instance
    rw [← lintegral_indicator hTm]
    dsimp only [OMA.S_mo_259311.hypMeasureH2, OMA.S_mo_259311.hypMeasure]
    rw [lintegral_prod _ (hΦm.indicator hTm).aemeasurable]
    have hstep : ∀ z₁ : ℂ,
        ∫⁻ z₂, T.indicator Φ (z₁, z₂) ∂(volume.withDensity d1) =
          ∫⁻ z₂, d1 z₂ * T.indicator Φ (z₁, z₂) ∂volume := fun z₁ =>
      lintegral_withDensity_eq_lintegral_mul₀ hd1m.aemeasurable
        ((hΦm.indicator hTm).comp (measurable_const.prodMk measurable_id)).aemeasurable
    conv_lhs => arg 2; ext z₁; rw [hstep z₁]
    have hm2 : Measurable (fun z₁ : ℂ => ∫⁻ z₂, d1 z₂ * T.indicator Φ (z₁, z₂) ∂volume) :=
      ((hd1m.comp measurable_snd).mul (hΦm.indicator hTm)).lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd1m.aemeasurable hm2.aemeasurable]
    have hpull : ∀ z₁ : ℂ, d1 z₁ * ∫⁻ z₂, d1 z₂ * T.indicator Φ (z₁, z₂) ∂volume =
        ∫⁻ z₂, T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (z₁, z₂) ∂volume := fun z₁ => by
      have hmf : Measurable (fun z₂ : ℂ => d1 z₂ * T.indicator Φ (z₁, z₂)) :=
        hd1m.mul ((hΦm.indicator hTm).comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_const_mul (d1 z₁) hmf]
      refine lintegral_congr fun z₂ => ?_
      by_cases hz : (z₁, z₂) ∈ T
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, mul_assoc]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero, mul_zero]
    exact (lintegral_congr hpull).trans
      (lintegral_prod _ ((((hd1m.comp measurable_fst).mul (hd1m.comp measurable_snd)).mul hΦm).indicator hTm).aemeasurable).symm
  have hmkC_emb : MeasurableEmbedding mkC := by
    let eC := Complex.measurableEquivRealProd.symm
    let tr : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
      { toEquiv := Equiv.prodProdProdComm ℝ ℝ ℝ ℝ
        measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
        measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
    have hcomp : (eC.prodCongr eC) ∘ tr = mkC := by
      funext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
      have heC_ap : ∀ a b : ℝ, eC (a, b) = (a : ℂ) + (b : ℂ) * Complex.I := fun a b =>
        Complex.ext (by change (Complex.equivRealProdCLM.symm (a, b)).re = _; simp)
                    (by change (Complex.equivRealProdCLM.symm (a, b)).im = _; simp)
      change (eC (x₁, y₁), eC (x₂, y₂)) = mkC ((x₁, x₂), (y₁, y₂))
      rw [heC_ap, heC_ap]
    rw [← hcomp]
    exact ((eC.prodCongr eC).measurableEmbedding).comp tr.measurableEmbedding
  have hmkC_int : ∫⁻ p, T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (mkC p)
        ∂((volume.prod volume).prod (volume.prod volume)) =
      ∫⁻ y, ∫⁻ x, T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (mkC (x, y))
        ∂(volume.prod volume) ∂(volume.prod volume) :=
    lintegral_prod_symm _ (((((hd1m.comp measurable_fst).mul (hd1m.comp measurable_snd)).mul hΦm).indicator hTm).comp
      hmp_mkC.measurable).aemeasurable
  have hmy : Measurable (fun y : ℝ × ℝ => ∫⁻ x : ℝ × ℝ,
      T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (mkC (x, y)) ∂(volume.prod volume)) :=
    (((((hd1m.comp measurable_fst).mul (hd1m.comp measurable_snd)).mul hΦm).indicator hTm).comp
      hmp_mkC.measurable).lintegral_prod_left'
  have hcm_eq : ENNReal.ofReal |Δ|⁻¹ * ∫⁻ y, ∫⁻ x,
        T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (mkC (x, y))
        ∂(volume.prod volume) ∂(volume.prod volume) =
      ∫⁻ y, ENNReal.ofReal |Δ|⁻¹ * ∫⁻ x,
        T.indicator (fun z => d1 z.1 * d1 z.2 * Φ z) (mkC (x, y))
        ∂(volume.prod volume) ∂(volume.prod volume) :=
    (lintegral_const_mul (ENNReal.ofReal |Δ|⁻¹) hmy).symm
  rw [hprod_eq, ← hmp_mkC.lintegral_comp_emb hmkC_emb, hmkC_int, hcm_eq]
  rw [← lintegral_indicator hΩm]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ Ω
  · rw [Set.indicator_of_mem hy]
    rcases hΩ_pos y hy with ⟨hy₁, hy₂⟩
    have hmv : (∫⁻ s in sq01, Φ (mkC (Lv s, y)) ∂(volume.prod volume)) =
        ENNReal.ofReal |Δ|⁻¹ * ∫⁻ x in P, Φ (mkC (x, y)) ∂(volume.prod volume) :=
      hmap_Lv (ψ := fun x => Φ (mkC (x, y)))
        (hΦm.comp (hmp_mkC.measurable.comp (measurable_id.prodMk measurable_const)))
    have hmv2 : (∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Φ (mkC ((s.1 * v₁.1 + s.2 * v₂.1, s.1 * v₁.2 + s.2 * v₂.2), y))
          ∂(volume.prod volume)) =
      ENNReal.ofReal |Δ|⁻¹ * ∫⁻ x in P, Φ (mkC (x, y)) ∂(volume.prod volume) := hmv
    change (∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        Φ (mkC ((s.1 * v₁.1 + s.2 * v₂.1, s.1 * v₁.2 + s.2 * v₂.2), y))
          ∂(volume.prod volume)) * _ ≤ _
    rw [hmv2, mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_mul_const (ENNReal.ofReal ((y.1 ^ 2)⁻¹ * (y.2 ^ 2)⁻¹))
      (f := fun x : ℝ × ℝ => Φ (mkC (x, y)))
      (hΦm.comp (hmp_mkC.measurable.comp (measurable_id.prodMk measurable_const))),
      ← lintegral_indicator hPm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ P
    · rcases hx with ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩
      have hmT : mkC (Lv (s₁, s₂), y) ∈ T := hsub s₁ hs₁ s₂ hs₂ y hy
      have hd1_1 : d1 (mkC (Lv (s₁, s₂), y)).1 = ENNReal.ofReal ((y.1 ^ 2)⁻¹) := by
        simp [d1, mkC, hy₁]
      have hd1_2 : d1 (mkC (Lv (s₁, s₂), y)).2 = ENNReal.ofReal ((y.2 ^ 2)⁻¹) := by
        simp [d1, mkC, hy₂]
      have hxP : Lv (s₁, s₂) ∈ P := ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, rfl⟩
      rw [Set.indicator_of_mem hxP, Set.indicator_of_mem hmT,
        hd1_1, hd1_2, ENNReal.ofReal_mul (by positivity), mul_comm (Φ _), mul_assoc]
    · simp [hx]
  · simp [hy]

private lemma norm_sq_integral_unit_le {g : ℝ → ℂ} (hg : Continuous g) :
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
  have h1 : ‖∫ t in (0 : ℝ)..1, g t‖ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ :=
    intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hsq : (∫ t in (0 : ℝ)..1, ‖g t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
    let c : ℝ := ∫ t in (0 : ℝ)..1, ‖g t‖
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..1, (‖g t‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : (fun t => (‖g t‖ - c) ^ 2) = fun t => (‖g t‖ ^ 2 - 2 * c * ‖g t‖) + c ^ 2 :=
      funext fun t => by ring
    have hi2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 1 :=
      (hg.norm.pow 2).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun t => 2 * c * ‖g t‖) volume 0 1 :=
      (continuous_const.mul hg.norm).intervalIntegrable 0 1
    rw [hexp, intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h0
    simp only [sub_zero, one_smul] at h0
    change 0 ≤ (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) - 2 * c * c + c ^ 2 at h0
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq

private lemma norm_sq_integral_torus_le {g : ℝ × ℝ → ℂ} (hg : Continuous g) :
    ‖∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)‖ ^ 2 ≤
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ‖g (s₁, s₂)‖ ^ 2 := by
  have hinner_c : Continuous (fun s₁ : ℝ => ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s₁ s₂ => g (s₁, s₂)) hg 0 1
  have hinner2_c : Continuous (fun s₁ : ℝ => ∫ s₂ in (0 : ℝ)..1, ‖g (s₁, s₂)‖ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s₁ s₂ => ‖g (s₁, s₂)‖ ^ 2) (by fun_prop) 0 1
  refine (norm_sq_integral_unit_le hinner_c).trans
    (intervalIntegral.integral_mono_on zero_le_one ((hinner_c.norm.pow 2).intervalIntegrable 0 1)
      (hinner2_c.intervalIntegrable 0 1) fun s₁ _ =>
      norm_sq_integral_unit_le (hg.comp (continuous_const.prodMk continuous_id)))

private lemma hasDerivAt_integral_unit {K K' : ℝ → ℝ → ℂ}
    (hK : Continuous (Function.uncurry K)) (hK' : Continuous (Function.uncurry K'))
    (hd : ∀ r t, HasDerivAt (fun s => K s t) (K' r t) r) (r₀ : ℝ) :
    HasDerivAt (fun r => ∫ t in (0 : ℝ)..1, K r t) (∫ t in (0 : ℝ)..1, K' r₀ t) r₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) hK'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun r =>
      (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hK.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    (hK'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      intro r hr
      have hr' := abs_le.mp (le_of_lt (by simpa [Real.dist_eq] using hr))
      exact hM (r, t) ⟨⟨by linarith, by linarith⟩, ⟨ht.1.le, ht.2⟩⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ r _ => hd r t)).2

private lemma contDiff_integral_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : E × ℝ → ℂ} (hK : ContDiff ℝ ∞ K) :
    ∀ n : ℕ, ContDiff ℝ n (fun p : E => ∫ t in (0 : ℝ)..1, K (p, t))
  | 0 => contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p t => K (p, t)) (hK.continuous.comp (continuous_fst.prodMk continuous_snd)) 0 1)
  | n + 1 => by
    let K1 : E × ℝ → (E →L[ℝ] ℂ) := fun q =>
      (fderiv ℝ K q).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hK1 : ContDiff ℝ ∞ K1 :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℂ).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp (hK.fderiv_right (by simp))
    have hfderiv : ∀ p₀ : E, HasFDerivAt (fun p => ∫ t in (0 : ℝ)..1, K (p, t))
        (∫ t in (0 : ℝ)..1, K1 (p₀, t)) p₀ := fun p₀ => by
      obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn
        hK1.continuous.continuousOn
      exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (𝕜 := ℝ) (F := fun p t => K (p, t)) (F' := fun p t => K1 (p, t))
        (x₀ := p₀) (a := 0) (b := 1) (bound := fun _ => M)
        (Metric.ball_mem_nhds p₀ zero_lt_one)
        (Filter.Eventually.of_forall fun p =>
          (hK.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hK.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        (hK1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun t ht p (hp : p ∈ Metric.ball p₀ 1) => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          exact hM (p, t) ⟨Metric.ball_subset_closedBall hp, ⟨ht.1.le, ht.2⟩⟩)
        intervalIntegrable_const
        (ae_of_all _ fun t _ p _ =>
          ((hK.differentiable (by simp) (p, t)).hasFDerivAt.comp p
            ((hasFDerivAt_id p).prodMk (hasFDerivAt_const t p))))
    have hK1_cd : ContDiff ℝ n (fun p : E => ∫ t in (0 : ℝ)..1, K1 (p, t)) := by
      let b := Module.finBasis ℝ E
      have hcoord : ∀ i, ContDiff ℝ n (fun p : E => (∫ t in (0 : ℝ)..1, K1 (p, t)) (b i)) :=
        fun i => by
          let ev : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (b i)
          have heq : (fun p : E => (∫ t in (0 : ℝ)..1, K1 (p, t)) (b i)) =
              fun p : E => ∫ t in (0 : ℝ)..1, ev (K1 (p, t)) := funext fun p =>
            (ev.intervalIntegral_comp_comm
              ((hK1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)).symm
          rw [heq]; exact contDiff_integral_unit (ev.contDiff.comp hK1) n
      let proj : ∀ i, E →L[ℝ] ℝ := fun i =>
        (b.coord i).toContinuousLinearMap
      let mkCLM : ∀ i, ℂ →L[ℝ] (E →L[ℝ] ℂ) := fun i =>
        (ContinuousLinearMap.smulRightL ℝ E ℂ (proj i))
      have hsum : (fun p : E => ∫ t in (0 : ℝ)..1, K1 (p, t)) =
          fun p : E => ∑ i, mkCLM i ((∫ t in (0 : ℝ)..1, K1 (p, t)) (b i)) := by
        ext p v
        rw [sum_apply]
        conv_lhs => rw [← b.sum_repr v]
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]; rfl
      rw [hsum]
      exact ContDiff.sum fun i _ => (mkCLM i).contDiff.comp (hcoord i)
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hfderiv p).differentiableAt, by simp, ?_⟩
    rwa [show fderiv ℝ (fun p => ∫ t in (0 : ℝ)..1, K (p, t)) =
      fun p => ∫ t in (0 : ℝ)..1, K1 (p, t) from funext fun p => (hfderiv p).fderiv]

private lemma periodic_ibp_1d {φ φ' : ℝ → ℂ} (hφc : Continuous φ) (hφ'c : Continuous φ')
    (hφd : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφp : φ 1 = φ 0) (k : ℤ) :
    (∫ t in (0 : ℝ)..1, φ' t *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))) =
      (2 * Real.pi * Complex.I * (k : ℂ)) *
        ∫ t in (0 : ℝ)..1, φ t *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
  let α : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)))
      (α * Complex.exp (α * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.const_mul α
    simpa only [mul_comm] using h1.cexp
  have hprod : ∀ t : ℝ, HasDerivAt (fun s : ℝ => φ s * Complex.exp (α * (s : ℂ)))
      (φ' t * Complex.exp (α * (t : ℂ)) + α * (φ t * Complex.exp (α * (t : ℂ)))) t := fun t => by
    exact ((hφd t).mul (he t)).congr_deriv (by ring)
  have hec : Continuous (fun s : ℝ => Complex.exp (α * (s : ℂ))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t)
    (((hφ'c.mul hec).add ((hφc.mul hec).const_mul α)).intervalIntegrable 0 1)
  have he1 : Complex.exp (α * (1 : ℂ)) = Complex.exp (α * (0 : ℂ)) := by
    simp only [α, mul_one, mul_zero, Complex.exp_zero]
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  have hbd0 : φ 1 * Complex.exp (α * ((1 : ℝ) : ℂ)) -
      φ 0 * Complex.exp (α * ((0 : ℝ) : ℂ)) = 0 := by
    push_cast at he1 ⊢; rw [he1, hφp, sub_self]
  rw [hbd0,
    intervalIntegral.integral_add (f := fun t => φ' t * Complex.exp (α * (t : ℂ)))
      (g := fun t => α * (φ t * Complex.exp (α * (t : ℂ))))
      ((hφ'c.mul hec).intervalIntegrable 0 1)
      (((hφc.mul hec).const_mul α).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul] at hftc
  have hres : (∫ t in (0 : ℝ)..1, φ' t * Complex.exp (α * (t : ℂ))) =
      -α * ∫ t in (0 : ℝ)..1, φ t * Complex.exp (α * (t : ℂ)) := by linear_combination hftc
  have hfn : ∀ t : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      Complex.exp (α * (t : ℂ)) := fun t => by dsimp only [α]; ring_nf
  simp_rw [hfn]; rw [hres]; dsimp only [α]; ring

private lemma fourier_torus_ibp {v₁ v₂ : ℝ × ℝ} (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    (m n : ℤ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) {G : ℂ × ℂ → ℂ}
    (hG : ContDiffOn ℝ ∞ G OMA.S_mo_259311.H2)
    (hpG1 : ∀ z ∈ OMA.S_mo_259311.H2, G (z.1 + (v₁.1 : ℂ), z.2 + (v₁.2 : ℂ)) = G z)
    (hpG2 : ∀ z ∈ OMA.S_mo_259311.H2, G (z.1 + (v₂.1 : ℂ), z.2 + (v₂.2 : ℂ)) = G z) :
    let Δ : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
    let ξ₁ : ℝ := (m : ℝ) * (v₂.2 / Δ) + (n : ℝ) * (-(v₁.2 / Δ))
    let ξ₂ : ℝ := (m : ℝ) * (-(v₂.1 / Δ)) + (n : ℝ) * (v₁.1 / Δ)
    let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ a b =>
      (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I,
       ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
    let E : ℝ → ℝ → ℂ := fun s₁ s₂ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))
    (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        fderiv ℝ G (mkZ s₁ s₂ y₁ y₂) (1, 0) * E s₁ s₂ =
      (2 * Real.pi * Complex.I * (ξ₁ : ℂ)) *
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) ∧
    (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        fderiv ℝ G (mkZ s₁ s₂ y₁ y₂) (0, 1) * E s₁ s₂ =
      (2 * Real.pi * Complex.I * (ξ₂ : ℂ)) *
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) := by
  intro Δ ξ₁ ξ₂ mkZ E
  have hH2_open : IsOpen OMA.S_mo_259311.H2 :=
    (isOpen_lt continuous_const Complex.continuous_im).prod
      (isOpen_lt continuous_const Complex.continuous_im)
  have torus_cmul : ∀ (c : ℂ) {A : ℝ × ℝ → ℂ},
      (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, c * A (s₁, s₂)) =
        c * (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, A (s₁, s₂)) := fun c {_} => by
    simp_rw [intervalIntegral.integral_const_mul]
  have hmk_H2 : ∀ s₁ s₂, mkZ s₁ s₂ y₁ y₂ ∈ OMA.S_mo_259311.H2 :=
    fun _ _ => ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
  have hE_cont : Continuous (fun s : ℝ × ℝ => E s.1 s.2) := by
    dsimp only [E]; fun_prop
  have hmk_cont : Continuous (fun s : ℝ × ℝ => mkZ s.1 s.2 y₁ y₂) := by
    dsimp only [mkZ]; fun_prop
  let g1 : ℝ × ℝ → ℂ := fun s => fderiv ℝ G (mkZ s.1 s.2 y₁ y₂) (1, 0)
  let g2 : ℝ × ℝ → ℂ := fun s => fderiv ℝ G (mkZ s.1 s.2 y₁ y₂) (0, 1)
  have hfG_cont : ∀ v : ℂ × ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z v) OMA.S_mo_259311.H2 :=
    fun v => ((ContDiffOn.fderivWithin hG hH2_open.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := v))).congr fun z hz => by
        simp [fderivWithin_eq_fderiv (hH2_open.uniqueDiffWithinAt hz)
          ((hG.contDiffAt (hH2_open.mem_nhds hz)).differentiableAt (by simp))]
  have hg1c : Continuous g1 :=
    (hfG_cont (1, 0)).continuousOn.comp_continuous hmk_cont fun s => hmk_H2 s.1 s.2
  have hg2c : Continuous g2 :=
    (hfG_cont (0, 1)).continuousOn.comp_continuous hmk_cont fun s => hmk_H2 s.1 s.2
  have hGc : Continuous (fun s : ℝ × ℝ => G (mkZ s.1 s.2 y₁ y₂)) :=
    hG.continuousOn.comp_continuous hmk_cont fun s => hmk_H2 s.1 s.2
  have ibp1 := fun (φ φ' : ℝ → ℂ) (k : ℤ) h1 h2 h3 h4 => @periodic_ibp_1d φ φ' h1 h2 h3 h4 k
  have hE_split : ∀ s₁ s₂, E s₁ s₂ =
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s₁ : ℂ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ))) := fun s₁ s₂ => by
    dsimp only [E]; rw [← Complex.exp_add]; congr 1; ring
  have hds1 : ∀ s₁ s₂, HasDerivAt (fun r => G (mkZ r s₂ y₁ y₂))
      ((v₁.1 : ℂ) * g1 (s₁, s₂) + (v₁.2 : ℂ) * g2 (s₁, s₂)) s₁ := fun s₁ s₂ => by
    have hd := (hG.contDiffAt (hH2_open.mem_nhds (hmk_H2 s₁ s₂))).differentiableAt
      (by simp) |>.hasFDerivAt
    have hm : HasDerivAt (fun r : ℝ => mkZ r s₂ y₁ y₂) ((v₁.1 : ℂ), (v₁.2 : ℂ)) s₁ := by
      dsimp only [mkZ]
      exact ((((((hasDerivAt_id s₁).mul_const v₁.1).add_const _).ofReal_comp).add_const _).prodMk
        (((((hasDerivAt_id s₁).mul_const v₁.2).add_const _).ofReal_comp).add_const _)).congr_deriv
        (by simp)
    refine (hd.comp_hasDerivAt s₁ hm).congr_deriv ?_
    have hv : ((v₁.1 : ℂ), (v₁.2 : ℂ)) = v₁.1 • ((1 : ℂ), (0 : ℂ)) + v₁.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; simp [g1, g2, real_smul]
  have hds2 : ∀ s₁ s₂, HasDerivAt (fun r => G (mkZ s₁ r y₁ y₂))
      ((v₂.1 : ℂ) * g1 (s₁, s₂) + (v₂.2 : ℂ) * g2 (s₁, s₂)) s₂ := fun s₁ s₂ => by
    have hd := (hG.contDiffAt (hH2_open.mem_nhds (hmk_H2 s₁ s₂))).differentiableAt
      (by simp) |>.hasFDerivAt
    have hm : HasDerivAt (fun r : ℝ => mkZ s₁ r y₁ y₂) ((v₂.1 : ℂ), (v₂.2 : ℂ)) s₂ := by
      dsimp only [mkZ]
      exact ((((((hasDerivAt_id s₂).mul_const v₂.1).const_add _).ofReal_comp).add_const _).prodMk
        (((((hasDerivAt_id s₂).mul_const v₂.2).const_add _).ofReal_comp).add_const _)).congr_deriv
        (by simp)
    refine (hd.comp_hasDerivAt s₂ hm).congr_deriv ?_
    have hv : ((v₂.1 : ℂ), (v₂.2 : ℂ)) = v₂.1 • ((1 : ℂ), (0 : ℂ)) + v₂.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul]; simp [g1, g2, real_smul]
  let IG : ℂ := ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂
  let I1 : ℂ := ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g1 (s₁, s₂) * E s₁ s₂
  let I2 : ℂ := ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g2 (s₁, s₂) * E s₁ s₂
  have lin_comb : ∀ a b : ℂ,
      (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        (a * g1 (s₁, s₂) + b * g2 (s₁, s₂)) * E s₁ s₂) = a * I1 + b * I2 := fun a b => by
    have step : ∀ s₁, (∫ s₂ in (0 : ℝ)..1, (a * g1 (s₁, s₂) + b * g2 (s₁, s₂)) * E s₁ s₂) =
        a * (∫ s₂ in (0 : ℝ)..1, g1 (s₁, s₂) * E s₁ s₂) +
        b * (∫ s₂ in (0 : ℝ)..1, g2 (s₁, s₂) * E s₁ s₂) := fun s₁ => by
      have he : (fun s₂ => (a * g1 (s₁, s₂) + b * g2 (s₁, s₂)) * E s₁ s₂) =
          fun s₂ => a * (g1 (s₁, s₂) * E s₁ s₂) + b * (g2 (s₁, s₂) * E s₁ s₂) :=
        funext fun _ => by ring
      have c1 : Continuous (fun s₂ => g1 (s₁, s₂) * E s₁ s₂) :=
        (hg1c.mul hE_cont).comp (continuous_const.prodMk continuous_id)
      have c2 : Continuous (fun s₂ => g2 (s₁, s₂) * E s₁ s₂) :=
        (hg2c.mul hE_cont).comp (continuous_const.prodMk continuous_id)
      simp_rw [he]
      rw [intervalIntegral.integral_add ((c1.const_mul _).intervalIntegrable 0 1)
        ((c2.const_mul _).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp_rw [step]
    have ic1 : Continuous (fun s₁ => ∫ s₂ in (0 : ℝ)..1, g1 (s₁, s₂) * E s₁ s₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s₁ s₂ => g1 (s₁, s₂) * E s₁ s₂) (hg1c.mul hE_cont) 0 1
    have ic2 : Continuous (fun s₁ => ∫ s₂ in (0 : ℝ)..1, g2 (s₁, s₂) * E s₁ s₂) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s₁ s₂ => g2 (s₁, s₂) * E s₁ s₂) (hg2c.mul hE_cont) 0 1
    rw [intervalIntegral.integral_add ((ic1.const_mul _).intervalIntegrable 0 1)
      ((ic2.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have heq2 : (v₂.1 : ℂ) * I1 + (v₂.2 : ℂ) * I2 =
      (2 * Real.pi * Complex.I * (n : ℂ)) * IG := by
    rw [← lin_comb]
    have hinner : ∀ s₁,
        (∫ s₂ in (0 : ℝ)..1, ((v₂.1 : ℂ) * g1 (s₁, s₂) + (v₂.2 : ℂ) * g2 (s₁, s₂)) * E s₁ s₂) =
          (2 * Real.pi * Complex.I * (n : ℂ)) *
            ∫ s₂ in (0 : ℝ)..1, G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ := fun s₁ => by
      let em := Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s₁ : ℂ)))
      have hl : (fun s₂ => ((v₂.1 : ℂ) * g1 (s₁, s₂) + (v₂.2 : ℂ) * g2 (s₁, s₂)) * E s₁ s₂) =
          fun s₂ => em * (((v₂.1 : ℂ) * g1 (s₁, s₂) + (v₂.2 : ℂ) * g2 (s₁, s₂)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ)))) :=
        funext fun s₂ => by rw [hE_split]; ring
      have hr : (fun s₂ => G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
          fun s₂ => em * (G (mkZ s₁ s₂ y₁ y₂) *
            Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ)))) :=
        funext fun s₂ => by rw [hE_split]; ring
      have hp : G (mkZ s₁ 1 y₁ y₂) = G (mkZ s₁ 0 y₁ y₂) := by
        have hmz : mkZ s₁ 1 y₁ y₂ =
            ((mkZ s₁ 0 y₁ y₂).1 + (v₂.1 : ℂ), (mkZ s₁ 0 y₁ y₂).2 + (v₂.2 : ℂ)) := by
          ext <;> (simp [mkZ]; ring)
        rw [hmz]; exact hpG2 _ (hmk_H2 s₁ 0)
      rw [hl, hr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ibp1 (fun s₂ => G (mkZ s₁ s₂ y₁ y₂))
          (fun s₂ => (v₂.1 : ℂ) * g1 (s₁, s₂) + (v₂.2 : ℂ) * g2 (s₁, s₂)) n
          (hGc.comp (continuous_const.prodMk continuous_id))
          (((continuous_const.mul hg1c).add (continuous_const.mul hg2c)).comp
            (continuous_const.prodMk continuous_id))
          (hds2 s₁) hp]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]; rfl
  have heq1 : (v₁.1 : ℂ) * I1 + (v₁.2 : ℂ) * I2 =
      (2 * Real.pi * Complex.I * (m : ℂ)) * IG := by
    rw [← lin_comb]
    have swap_unit : ∀ {ψ : ℝ × ℝ → ℂ}, Continuous ψ →
        (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ψ (s₁, s₂)) =
          ∫ s₂ in (0 : ℝ)..1, ∫ s₁ in (0 : ℝ)..1, ψ (s₁, s₂) := fun {ψ} hψ => by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      have hi : Integrable (Function.uncurry fun s₁ s₂ : ℝ => ψ (s₁, s₂))
          ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        exact (hψ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact integral_integral_swap hi
    rw [swap_unit (ψ := fun p : ℝ × ℝ =>
      ((v₁.1 : ℂ) * g1 p + (v₁.2 : ℂ) * g2 p) * E p.1 p.2)
      (((continuous_const.mul hg1c).add (continuous_const.mul hg2c)).mul hE_cont)]
    have hinner : ∀ s₂,
        (∫ s₁ in (0 : ℝ)..1, ((v₁.1 : ℂ) * g1 (s₁, s₂) + (v₁.2 : ℂ) * g2 (s₁, s₂)) * E s₁ s₂) =
          (2 * Real.pi * Complex.I * (m : ℂ)) *
            ∫ s₁ in (0 : ℝ)..1, G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ := fun s₂ => by
      let en := Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (s₂ : ℂ)))
      have hl : (fun s₁ => ((v₁.1 : ℂ) * g1 (s₁, s₂) + (v₁.2 : ℂ) * g2 (s₁, s₂)) * E s₁ s₂) =
          fun s₁ => en * (((v₁.1 : ℂ) * g1 (s₁, s₂) + (v₁.2 : ℂ) * g2 (s₁, s₂)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s₁ : ℂ)))) :=
        funext fun s₁ => by rw [hE_split]; ring
      have hr : (fun s₁ => G (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
          fun s₁ => en * (G (mkZ s₁ s₂ y₁ y₂) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s₁ : ℂ)))) :=
        funext fun s₁ => by rw [hE_split]; ring
      have hp : G (mkZ 1 s₂ y₁ y₂) = G (mkZ 0 s₂ y₁ y₂) := by
        have hmz : mkZ 1 s₂ y₁ y₂ =
            ((mkZ 0 s₂ y₁ y₂).1 + (v₁.1 : ℂ), (mkZ 0 s₂ y₁ y₂).2 + (v₁.2 : ℂ)) := by
          ext <;> (simp [mkZ]; ring)
        rw [hmz]; exact hpG1 _ (hmk_H2 0 s₂)
      rw [hl, hr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        ibp1 (fun s₁ => G (mkZ s₁ s₂ y₁ y₂))
          (fun s₁ => (v₁.1 : ℂ) * g1 (s₁, s₂) + (v₁.2 : ℂ) * g2 (s₁, s₂)) m
          (hGc.comp (continuous_id.prodMk continuous_const))
          (((continuous_const.mul hg1c).add (continuous_const.mul hg2c)).comp
            (continuous_id.prodMk continuous_const))
          (fun s₁ => hds1 s₁ s₂) hp]
      ring
    simp_rw [hinner, intervalIntegral.integral_const_mul]
    dsimp only [IG]; rw [swap_unit (ψ := fun p : ℝ × ℝ => G (mkZ p.1 p.2 y₁ y₂) * E p.1 p.2) (hGc.mul hE_cont)]
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  refine ⟨?_, ?_⟩
  · change I1 = _
    apply mul_left_cancel₀ hΔC
    have hlhs : (Δ : ℂ) * I1 =
        (v₂.2 : ℂ) * ((v₁.1 : ℂ) * I1 + (v₁.2 : ℂ) * I2) -
        (v₁.2 : ℂ) * ((v₂.1 : ℂ) * I1 + (v₂.2 : ℂ) * I2) := by
      dsimp only [Δ]; push_cast; ring
    rw [hlhs, heq1, heq2]; dsimp only [ξ₁]; push_cast; field_simp [hΔC]; ring
  · change I2 = _
    apply mul_left_cancel₀ hΔC
    have hlhs : (Δ : ℂ) * I2 =
        (v₁.1 : ℂ) * ((v₂.1 : ℂ) * I1 + (v₂.2 : ℂ) * I2) -
        (v₂.1 : ℂ) * ((v₁.1 : ℂ) * I1 + (v₁.2 : ℂ) * I2) := by
      dsimp only [Δ]; push_cast; ring
    rw [hlhs, heq1, heq2]; dsimp only [ξ₂]; push_cast; field_simp [hΔC]; ring

private lemma fourier_log_y1_deriv {v₁ v₂ : ℝ × ℝ} (m n : ℤ) (t : ℝ × ℝ)
    {F Fy1 Fyy1 : ℂ × ℂ → ℂ}
    (hF : ContDiffOn ℝ ∞ F OMA.S_mo_259311.H2)
    (hFy1_cd : ContDiffOn ℝ ∞ Fy1 OMA.S_mo_259311.H2)
    (hFyy1_cd : ContDiffOn ℝ ∞ Fyy1 OMA.S_mo_259311.H2)
    (hFy1_f : ∀ z ∈ OMA.S_mo_259311.H2, Fy1 z = fderiv ℝ F z (Complex.I, 0))
    (hFyy1_f : ∀ z ∈ OMA.S_mo_259311.H2, Fyy1 z = fderiv ℝ Fy1 z (Complex.I, 0)) :
    let y₁ : ℝ := Real.exp t.1
    let y₂ : ℝ := Real.exp t.2
    let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ a b =>
      (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I,
       ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
    let E : ℝ → ℝ → ℂ := fun s₁ s₂ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))
    let h : ℝ × ℝ → ℂ := fun q => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      F (mkZ s₁ s₂ (Real.exp q.1) (Real.exp q.2)) * E s₁ s₂
    deriv (fun r => deriv (fun r' => h (r', t.2)) r) t.1 -
        deriv (fun r => h (r, t.2)) t.1 =
      ((y₁ ^ 2 : ℝ) : ℂ) * ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ := by
  intro y₁ y₂ mkZ E h
  have hy₂ : 0 < y₂ := Real.exp_pos t.2
  have hH2_open : IsOpen OMA.S_mo_259311.H2 :=
    (isOpen_lt continuous_const Complex.continuous_im).prod
      (isOpen_lt continuous_const Complex.continuous_im)
  have leib2 : ∀ (K K' : (ℝ × ℝ) × ℝ → ℂ), Continuous K → Continuous K' →
      (∀ r s₁ s₂, HasDerivAt (fun u => K ((u, s₁), s₂)) (K' ((r, s₁), s₂)) r) →
      ∀ r₀, HasDerivAt (fun r => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, K ((r, s₁), s₂))
        (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, K' ((r₀, s₁), s₂)) r₀ :=
    fun K K' hKc hK'c hKd r₀ => by
      have hin : ∀ r s₁, HasDerivAt (fun u => ∫ s₂ in (0 : ℝ)..1, K ((u, s₁), s₂))
          (∫ s₂ in (0 : ℝ)..1, K' ((r, s₁), s₂)) r := fun r s₁ =>
        hasDerivAt_integral_unit (K := fun u s₂ => K ((u, s₁), s₂))
          (K' := fun u s₂ => K' ((u, s₁), s₂))
          (show Continuous (fun p : ℝ × ℝ => K ((p.1, s₁), p.2)) from
            hKc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
          (show Continuous (fun p : ℝ × ℝ => K' ((p.1, s₁), p.2)) from
            hK'c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
          (fun u s₂ => hKd u s₁ s₂) r
      exact hasDerivAt_integral_unit
        (K := fun u s₁ => ∫ s₂ in (0 : ℝ)..1, K ((u, s₁), s₂))
        (K' := fun u s₁ => ∫ s₂ in (0 : ℝ)..1, K' ((u, s₁), s₂))
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun p s₂ => K (p, s₂)) hKc 0 1)
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun p s₂ => K' (p, s₂)) hK'c 0 1)
        hin r₀
  have hEc : Continuous (fun s : ℝ × ℝ => E s.1 s.2) := by dsimp only [E]; fun_prop
  have mkc : Continuous (fun q : (ℝ × ℝ) × ℝ => mkZ q.1.2 q.2 (Real.exp q.1.1) y₂) := by
    dsimp only [mkZ]; fun_prop
  have hEc : Continuous (fun q : (ℝ × ℝ) × ℝ => E q.1.2 q.2) := by dsimp only [E]; fun_prop
  have hH : ∀ q : (ℝ × ℝ) × ℝ, mkZ q.1.2 q.2 (Real.exp q.1.1) y₂ ∈ OMA.S_mo_259311.H2 :=
    fun q => ⟨by simp [mkZ]; exact Real.exp_pos _, by simp [mkZ, hy₂]⟩
  have d1_pt : ∀ r s₁ s₂, HasDerivAt (fun u => F (mkZ s₁ s₂ (Real.exp u) y₂) * E s₁ s₂)
      ((Real.exp r : ℂ) * Fy1 (mkZ s₁ s₂ (Real.exp r) y₂) * E s₁ s₂) r := fun r s₁ s₂ => by
    have hz0 : mkZ s₁ s₂ (Real.exp r) y₂ ∈ OMA.S_mo_259311.H2 :=
      ⟨by simp [mkZ]; exact Real.exp_pos r, by simp [mkZ, hy₂]⟩
    have hf : HasDerivAt (fun y : ℝ => F (mkZ s₁ s₂ y y₂))
        (Fy1 (mkZ s₁ s₂ (Real.exp r) y₂)) (Real.exp r) := by
      have hd : HasDerivAt (fun y : ℝ => F (mkZ s₁ s₂ y y₂))
          (fderiv ℝ F (mkZ s₁ s₂ (Real.exp r) y₂) (Complex.I, 0)) (Real.exp r) :=
        ((hF.contDiffAt (hH2_open.mem_nhds hz0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          (Real.exp r) (((((hasDerivAt_id' (Real.exp r)).ofReal_comp.mul_const Complex.I).const_add _).congr_deriv
            (one_mul Complex.I)).prodMk (hasDerivAt_const (Real.exp r) _))
      rwa [← hFy1_f _ hz0] at hd
    have hfc : HasDerivAt (fun u => F (mkZ s₁ s₂ (Real.exp u) y₂))
        ((Real.exp r : ℂ) * Fy1 (mkZ s₁ s₂ (Real.exp r) y₂)) r :=
      (hf.scomp r (Real.hasDerivAt_exp r)).congr_deriv Complex.real_smul
    exact (hfc.mul_const (E s₁ s₂)).congr_deriv (by ring)
  have d2_pt : ∀ r s₁ s₂, HasDerivAt
      (fun u => (Real.exp u : ℂ) * Fy1 (mkZ s₁ s₂ (Real.exp u) y₂) * E s₁ s₂)
      (((Real.exp r : ℂ) * Fy1 (mkZ s₁ s₂ (Real.exp r) y₂) +
        ((Real.exp r ^ 2 : ℝ) : ℂ) * Fyy1 (mkZ s₁ s₂ (Real.exp r) y₂)) * E s₁ s₂) r :=
    fun r s₁ s₂ => by
      have hf : HasDerivAt (fun y : ℝ => Fy1 (mkZ s₁ s₂ y y₂))
          (Fyy1 (mkZ s₁ s₂ (Real.exp r) y₂)) (Real.exp r) := by
        have hz0 : mkZ s₁ s₂ (Real.exp r) y₂ ∈ OMA.S_mo_259311.H2 :=
          ⟨by simp [mkZ]; exact Real.exp_pos _, by simp [mkZ, hy₂]⟩
        have hd := ((hFy1_cd.contDiffAt (hH2_open.mem_nhds hz0)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt (Real.exp r)
          ((((((hasDerivAt_id' (Real.exp r)).ofReal_comp.mul_const Complex.I).const_add (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ))).congr_deriv (one_mul Complex.I)).prodMk (hasDerivAt_const (Real.exp r) (((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I))))
        have he : Fyy1 (mkZ s₁ s₂ (Real.exp r) y₂) =
            fderiv ℝ Fy1 (mkZ s₁ s₂ (Real.exp r) y₂) (Complex.I, 0) := by
          exact hFyy1_f _ hz0
        rwa [← he] at hd
      have hexpC : HasDerivAt (fun u : ℝ => (Real.exp u : ℂ)) (Real.exp r : ℂ) r :=
        (Real.hasDerivAt_exp r).ofReal_comp
      have hfc2 := (hf.scomp r (Real.hasDerivAt_exp r)).congr_deriv Complex.real_smul
      exact ((hexpC.mul hfc2).mul_const (E s₁ s₂)).congr_deriv
          (by dsimp only [Function.comp_apply]; push_cast; ring)
  have cF : Continuous (fun q : (ℝ × ℝ) × ℝ => F (mkZ q.1.2 q.2 (Real.exp q.1.1) y₂) * E q.1.2 q.2) :=
    (hF.continuousOn.comp_continuous mkc hH).mul hEc
  have cFy : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (Real.exp q.1.1 : ℂ) * Fy1 (mkZ q.1.2 q.2 (Real.exp q.1.1) y₂) * E q.1.2 q.2) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_fst.comp continuous_fst))).mul
      (hFy1_cd.continuousOn.comp_continuous mkc hH)).mul hEc
  have cFyy : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (((Real.exp q.1.1 : ℂ) * Fy1 (mkZ q.1.2 q.2 (Real.exp q.1.1) y₂) +
        ((Real.exp q.1.1 ^ 2 : ℝ) : ℂ) * Fyy1 (mkZ q.1.2 q.2 (Real.exp q.1.1) y₂)) * E q.1.2 q.2)) :=
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_fst.comp continuous_fst))).mul
        (hFy1_cd.continuousOn.comp_continuous mkc hH)).add
      ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
        (continuous_fst.comp continuous_fst)).pow 2)).mul
        (hFyy1_cd.continuousOn.comp_continuous mkc hH))).mul hEc
  have hd1 : ∀ r, deriv (fun r' => h (r', t.2)) r =
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        (Real.exp r : ℂ) * Fy1 (mkZ s₁ s₂ (Real.exp r) y₂) * E s₁ s₂ :=
    fun r => (leib2 _ _ cF cFy d1_pt r).deriv
  have hd2 : deriv (fun r => deriv (fun r' => h (r', t.2)) r) t.1 =
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        ((y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) + ((y₁ ^ 2 : ℝ) : ℂ) * Fyy1 (mkZ s₁ s₂ y₁ y₂)) *
          E s₁ s₂ := by
    rw [show (fun r => deriv (fun r' => h (r', t.2)) r) = _ from funext hd1]
    exact (leib2 _ _ cFy cFyy d2_pt t.1).deriv
  rw [hd2, hd1 t.1]
  have c1 : Continuous (fun s : ℝ × ℝ => (y₁ : ℂ) * Fy1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2) :=
    cFy.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have c2 : Continuous (fun s : ℝ × ℝ =>
      ((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2)) :=
    continuous_const.mul
      ((hFyy1_cd.continuousOn.comp_continuous
        (mkc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
        fun s => hH ((t.1, s.1), s.2)).mul
        (hEc.comp (((continuous_const (y := t.1)).prodMk continuous_fst).prodMk continuous_snd)))
  have hsplit : ∀ s₁,
      (∫ s₂ in (0 : ℝ)..1, ((y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) +
        ((y₁ ^ 2 : ℝ) : ℂ) * Fyy1 (mkZ s₁ s₂ y₁ y₂)) * E s₁ s₂) =
      (∫ s₂ in (0 : ℝ)..1, (y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) +
      ((y₁ ^ 2 : ℝ) : ℂ) * ∫ s₂ in (0 : ℝ)..1, Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ := fun s₁ => by
    have he : (fun s₂ => ((y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) +
        ((y₁ ^ 2 : ℝ) : ℂ) * Fyy1 (mkZ s₁ s₂ y₁ y₂)) * E s₁ s₂) =
        fun s₂ => (y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ +
          ((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) := funext fun _ => by ring
    rw [he, intervalIntegral.integral_add
      (f := fun s₂ => (y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)
      (g := fun s₂ => ((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂))
      ((c1.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((c2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
    (f := fun s₁ => ∫ s₂ in (0 : ℝ)..1, (y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)
    (g := fun s₁ => ((y₁ ^ 2 : ℝ) : ℂ) *
      ∫ s₂ in (0 : ℝ)..1, Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun s₁ s₂ => (y₁ : ℂ) * Fy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) c1 0 1).intervalIntegrable 0 1)
    ((continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s₁ s₂ => Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)
        ((hFyy1_cd.continuousOn.comp_continuous
          (mkc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
          fun s => hH ((t.1, s.1), s.2)).mul
          (hEc.comp (((continuous_const (y := t.1)).prodMk continuous_fst).prodMk continuous_snd)))
        0 1)).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, add_sub_cancel_left]

private lemma fourier_coeff_log_pde {v₁ v₂ : ℝ × ℝ}
    (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {F : ℂ × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F OMA.S_mo_259311.H2) {lam : ℝ}
    (heig : ∀ z ∈ OMA.S_mo_259311.H2, OMA.S_mo_259311.hypLaplacianH2 F z = (lam : ℂ) * F z)
    (hper1 : ∀ z ∈ OMA.S_mo_259311.H2, F (z.1 + (v₁.1 : ℂ), z.2 + (v₁.2 : ℂ)) = F z)
    (hper2 : ∀ z ∈ OMA.S_mo_259311.H2, F (z.1 + (v₂.1 : ℂ), z.2 + (v₂.2 : ℂ)) = F z)
    (m n : ℤ) :
    let Δ := v₁.1 * v₂.2 - v₁.2 * v₂.1
    let ξ₁ := (m : ℝ) * (v₂.2 / Δ) + (n : ℝ) * (-(v₁.2 / Δ))
    let ξ₂ := (m : ℝ) * (-(v₂.1 / Δ)) + (n : ℝ) * (v₁.1 / Δ)
    let E : ℝ → ℝ → ℂ := fun s₁ s₂ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))
    let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ y₁ y₂ =>
      (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I,
       ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I)
    let h : ℝ × ℝ → ℂ := fun t =>
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        F (mkZ s₁ s₂ (Real.exp t.1) (Real.exp t.2)) * E s₁ s₂
    ContDiff ℝ 4 h ∧
      ∀ t : ℝ × ℝ,
        (deriv (fun r => deriv (fun r' => h (r', t.2)) r) t.1 -
          deriv (fun r => h (r, t.2)) t.1) +
        (deriv (fun r => deriv (fun r' => h (t.1, r')) r) t.2 -
          deriv (fun r => h (t.1, r)) t.2) =
        (((4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) -
          lam : ℝ) : ℂ)) * h t := by
  intro Δ ξ₁ ξ₂ E mkZ h
  have hH2_open : IsOpen OMA.S_mo_259311.H2 :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have hK_smooth : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      F (mkZ q.1.2 q.2 (Real.exp q.1.1.1) (Real.exp q.1.1.2)) * E q.1.2 q.2) := by
    have hs1 : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hs2 : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.2) := contDiff_snd
    have ht1 : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1) :=
      contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
    have ht2 : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2) :=
      contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
    have cof := Complex.ofRealCLM.contDiff (n := (∞ : ℕ∞ω))
    have hZ : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        mkZ q.1.2 q.2 (Real.exp q.1.1.1) (Real.exp q.1.1.2)) :=
      ((cof.comp ((hs1.mul contDiff_const).add (hs2.mul contDiff_const))).add
        ((cof.comp (Real.contDiff_exp.comp ht1)).mul contDiff_const)).prodMk
      ((cof.comp ((hs1.mul contDiff_const).add (hs2.mul contDiff_const))).add
        ((cof.comp (Real.contDiff_exp.comp ht2)).mul contDiff_const))
    have hE : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℝ) × ℝ => E q.1.2 q.2) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul
        ((contDiff_const.mul (cof.comp hs1)).add (contDiff_const.mul (cof.comp hs2)))).neg)
    exact (hF.comp_contDiff hZ fun q => ⟨by simp [mkZ]; exact Real.exp_pos _,
      by simp [mkZ]; exact Real.exp_pos _⟩).mul hE
  have hK1_smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      ∫ s₂ in (0 : ℝ)..1, F (mkZ p.2 s₂ (Real.exp p.1.1) (Real.exp p.1.2)) * E p.2 s₂) :=
    contDiff_infty.mpr (contDiff_integral_unit hK_smooth)
  have hh_cd : ContDiff ℝ 4 h := contDiff_integral_unit hK1_smooth 4
  refine ⟨hh_cd, fun t => ?_⟩
  let y₁ := Real.exp t.1; let y₂ := Real.exp t.2
  have hy₁ : 0 < y₁ := Real.exp_pos t.1
  have hy₂ : 0 < y₂ := Real.exp_pos t.2
  let Fx1 : ℂ × ℂ → ℂ := fun z => deriv (fun x : ℝ => F ((x : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) z.1.re
  let Fx2 : ℂ × ℂ → ℂ := fun z => deriv (fun x : ℝ => F (z.1, (x : ℂ) + (z.2.im : ℂ) * Complex.I)) z.2.re
  let Fxx1 : ℂ × ℂ → ℂ := fun z => deriv (fun x : ℝ =>
    deriv (fun x' : ℝ => F ((x' : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) x) z.1.re
  let Fxx2 : ℂ × ℂ → ℂ := fun z => deriv (fun x : ℝ =>
    deriv (fun x' : ℝ => F (z.1, (x' : ℂ) + (z.2.im : ℂ) * Complex.I)) x) z.2.re
  let Fy1 : ℂ × ℂ → ℂ := fun z => deriv (fun y : ℝ => F ((z.1.re : ℂ) + (y : ℂ) * Complex.I, z.2)) z.1.im
  let Fy2 : ℂ × ℂ → ℂ := fun z => deriv (fun y : ℝ => F (z.1, (z.2.re : ℂ) + (y : ℂ) * Complex.I)) z.2.im
  let Fyy1 : ℂ × ℂ → ℂ := fun z => deriv (fun y : ℝ =>
    deriv (fun y' : ℝ => F ((z.1.re : ℂ) + (y' : ℂ) * Complex.I, z.2)) y) z.1.im
  let Fyy2 : ℂ × ℂ → ℂ := fun z => deriv (fun y : ℝ =>
    deriv (fun y' : ℝ => F (z.1, (z.2.re : ℂ) + (y' : ℂ) * Complex.I)) y) z.2.im
  have dir_eq : ∀ {G : ℂ × ℂ → ℂ}, ContDiffOn ℝ ∞ G OMA.S_mo_259311.H2 →
      (∀ z ∈ OMA.S_mo_259311.H2,
        deriv (fun x : ℝ => G ((x : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) z.1.re =
          fderiv ℝ G z (1, 0) ∧
        deriv (fun x : ℝ => G (z.1, (x : ℂ) + (z.2.im : ℂ) * Complex.I)) z.2.re =
          fderiv ℝ G z (0, 1) ∧
        deriv (fun y : ℝ => G ((z.1.re : ℂ) + (y : ℂ) * Complex.I, z.2)) z.1.im =
          fderiv ℝ G z (Complex.I, 0) ∧
        deriv (fun y : ℝ => G (z.1, (z.2.re : ℂ) + (y : ℂ) * Complex.I)) z.2.im =
          fderiv ℝ G z (0, Complex.I)) ∧
      ∀ e : ℂ × ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ G z e) OMA.S_mo_259311.H2 := by
    intro G hG; refine ⟨fun z hz => ?_, fun e => ?_⟩
    · have hd := (hG.contDiffAt (hH2_open.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
      have hz1 : (z.1.re : ℂ) + (z.1.im : ℂ) * Complex.I = z.1 := Complex.re_add_im z.1
      have hz2 : (z.2.re : ℂ) + (z.2.im : ℂ) * Complex.I = z.2 := Complex.re_add_im z.2
      have d1 : HasDerivAt (fun x : ℝ => ((x : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) (1, 0) z.1.re :=
        (((hasDerivAt_id z.1.re).ofReal_comp.add_const _).prodMk (hasDerivAt_const _ _))
      have d2 : HasDerivAt (fun x : ℝ => (z.1, (x : ℂ) + (z.2.im : ℂ) * Complex.I)) (0, 1) z.2.re :=
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id z.2.re).ofReal_comp.add_const _))
      have d3 : HasDerivAt (fun y : ℝ => ((z.1.re : ℂ) + (y : ℂ) * Complex.I, z.2))
          (Complex.I, 0) z.1.im :=
        (((((hasDerivAt_id z.1.im).ofReal_comp.mul_const Complex.I).const_add _)).prodMk
          (hasDerivAt_const _ _)).congr_deriv (by simp)
      have d4 : HasDerivAt (fun y : ℝ => (z.1, (z.2.re : ℂ) + (y : ℂ) * Complex.I))
          (0, Complex.I) z.2.im :=
        ((hasDerivAt_const _ _).prodMk
          (((hasDerivAt_id z.2.im).ofReal_comp.mul_const Complex.I).const_add _)).congr_deriv
          (by simp)
      exact ⟨((show HasFDerivAt G (fderiv ℝ G z) ((z.1.re : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)
                by rwa [hz1]).comp_hasDerivAt z.1.re d1).deriv,
             ((show HasFDerivAt G (fderiv ℝ G z) (z.1, (z.2.re : ℂ) + (z.2.im : ℂ) * Complex.I)
                by rwa [hz2]).comp_hasDerivAt z.2.re d2).deriv,
             ((show HasFDerivAt G (fderiv ℝ G z) ((z.1.re : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)
                by rwa [hz1]).comp_hasDerivAt z.1.im d3).deriv,
             ((show HasFDerivAt G (fderiv ℝ G z) (z.1, (z.2.re : ℂ) + (z.2.im : ℂ) * Complex.I)
                by rwa [hz2]).comp_hasDerivAt z.2.im d4).deriv⟩
    · exact (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp_contDiffOn
        (hG.fderiv_of_isOpen hH2_open (by simp))
  have hFx1_cd : ContDiffOn ℝ ∞ Fx1 OMA.S_mo_259311.H2 :=
    ((dir_eq hF).2 (1, 0)).congr fun z hz => ((dir_eq hF).1 z hz).1
  have hFx2_cd : ContDiffOn ℝ ∞ Fx2 OMA.S_mo_259311.H2 :=
    ((dir_eq hF).2 (0, 1)).congr fun z hz => ((dir_eq hF).1 z hz).2.1
  have hFy1_cd : ContDiffOn ℝ ∞ Fy1 OMA.S_mo_259311.H2 :=
    ((dir_eq hF).2 (Complex.I, 0)).congr fun z hz => ((dir_eq hF).1 z hz).2.2.1
  have hFy2_cd : ContDiffOn ℝ ∞ Fy2 OMA.S_mo_259311.H2 :=
    ((dir_eq hF).2 (0, Complex.I)).congr fun z hz => ((dir_eq hF).1 z hz).2.2.2
  have hFxx1_eq : ∀ z ∈ OMA.S_mo_259311.H2,
      Fxx1 z = deriv (fun x : ℝ => Fx1 ((x : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) z.1.re :=
    fun z _ => by dsimp only [Fxx1, Fx1]; congr 1; ext x; simp
  have hFxx2_eq : ∀ z ∈ OMA.S_mo_259311.H2,
      Fxx2 z = deriv (fun x : ℝ => Fx2 (z.1, (x : ℂ) + (z.2.im : ℂ) * Complex.I)) z.2.re :=
    fun z _ => by dsimp only [Fxx2, Fx2]; congr 1; ext x; simp
  have hFyy1_cd : ContDiffOn ℝ ∞ Fyy1 OMA.S_mo_259311.H2 :=
    ((dir_eq hFy1_cd).2 (Complex.I, 0)).congr fun z hz => by
      have he : Fyy1 z = deriv (fun y : ℝ => Fy1 ((z.1.re : ℂ) + (y : ℂ) * Complex.I, z.2)) z.1.im := by
        dsimp only [Fyy1, Fy1]; refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [lt_mem_nhds hz.1] with y _; simp
      exact he.trans ((dir_eq hFy1_cd).1 z hz).2.2.1
  have hFyy2_cd : ContDiffOn ℝ ∞ Fyy2 OMA.S_mo_259311.H2 :=
    ((dir_eq hFy2_cd).2 (0, Complex.I)).congr fun z hz => by
      have he : Fyy2 z = deriv (fun y : ℝ => Fy2 (z.1, (z.2.re : ℂ) + (y : ℂ) * Complex.I)) z.2.im := by
        dsimp only [Fyy2, Fy2]; refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [lt_mem_nhds hz.2] with y _; simp
      exact he.trans ((dir_eq hFy2_cd).1 z hz).2.2.2
  have torus_ibp := fun {G : ℂ × ℂ → ℂ} =>
    @fourier_torus_ibp v₁ v₂ hΔ m n y₁ y₂ hy₁ hy₂ G
  have hFx1_per : ∀ (v : ℝ × ℝ),
      (∀ z ∈ OMA.S_mo_259311.H2, F (z.1 + (v.1 : ℂ), z.2 + (v.2 : ℂ)) = F z) →
      ∀ z ∈ OMA.S_mo_259311.H2, Fx1 (z.1 + (v.1 : ℂ), z.2 + (v.2 : ℂ)) = Fx1 z :=
    fun v hp z hz => by
      dsimp only [Fx1]
      have hfn : (fun x : ℝ => F ((x : ℂ) + ((z.1 + (v.1 : ℂ)).im : ℂ) * Complex.I,
          z.2 + (v.2 : ℂ))) = fun x : ℝ =>
          F (((x - v.1 : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I, z.2) := funext fun x => by
        have := hp (((x - v.1 : ℝ) : ℂ) + (z.1.im : ℂ) * Complex.I, z.2) ⟨by simpa using hz.1, hz.2⟩
        rw [← this]; congr 1; ext <;> (simp; try ring)
      rw [hfn]
      have hre : (z.1 + (v.1 : ℂ)).re = z.1.re + v.1 := by simp
      have hdc := deriv_comp_sub_const (fun x : ℝ => F ((x : ℂ) + (z.1.im : ℂ) * Complex.I, z.2)) v.1 (z.1.re + v.1)
      rw [hre]; simpa using hdc
  have hFx2_per : ∀ (v : ℝ × ℝ),
      (∀ z ∈ OMA.S_mo_259311.H2, F (z.1 + (v.1 : ℂ), z.2 + (v.2 : ℂ)) = F z) →
      ∀ z ∈ OMA.S_mo_259311.H2, Fx2 (z.1 + (v.1 : ℂ), z.2 + (v.2 : ℂ)) = Fx2 z :=
    fun v hp z hz => by
      dsimp only [Fx2]
      have hfn : (fun x : ℝ => F (z.1 + (v.1 : ℂ),
          (x : ℂ) + ((z.2 + (v.2 : ℂ)).im : ℂ) * Complex.I)) = fun x : ℝ =>
          F (z.1, ((x - v.2 : ℝ) : ℂ) + (z.2.im : ℂ) * Complex.I) := funext fun x => by
        have := hp (z.1, ((x - v.2 : ℝ) : ℂ) + (z.2.im : ℂ) * Complex.I) ⟨hz.1, by simpa using hz.2⟩
        rw [← this]; congr 1; ext <;> (simp; try ring)
      rw [hfn]
      have hre : (z.2 + (v.2 : ℂ)).re = z.2.re + v.2 := by simp
      have hdc := deriv_comp_sub_const (fun x : ℝ => F (z.1, (x : ℂ) + (z.2.im : ℂ) * Complex.I)) v.2 (z.2.re + v.2)
      rw [hre]; simpa using hdc
  have hFxx1_int : (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      Fxx1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
      -((4 * Real.pi ^ 2 * ξ₁ ^ 2 : ℝ) : ℂ) * h t := by
    have h1 : ∀ s₁ s₂, Fxx1 (mkZ s₁ s₂ y₁ y₂) = fderiv ℝ Fx1 (mkZ s₁ s₂ y₁ y₂) (1, 0) :=
      fun s₁ s₂ => (hFxx1_eq _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).trans
        ((dir_eq hFx1_cd).1 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).1
    have h2 : ∀ s₁ s₂, Fx1 (mkZ s₁ s₂ y₁ y₂) = fderiv ℝ F (mkZ s₁ s₂ y₁ y₂) (1, 0) :=
      fun s₁ s₂ => ((dir_eq hF).1 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).1
    simp_rw [h1]
    rw [(torus_ibp hFx1_cd (hFx1_per v₁ hper1) (hFx1_per v₂ hper2)).1,
      show (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, Fx1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
          fderiv ℝ F (mkZ s₁ s₂ y₁ y₂) (1, 0) * E s₁ s₂ by
        congr 1; ext s₁; congr 1; ext s₂; rw [h2 s₁ s₂],
      (torus_ibp hF hper1 hper2).1]
    change (2 * ↑π * I * ↑ξ₁) * ((2 * ↑π * I * ↑ξ₁) * h t) = _
    rw [← mul_assoc]; congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    calc (2 * (Real.pi : ℂ) * Complex.I * (ξ₁ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I * (ξ₁ : ℂ))
        = 4 * (Real.pi : ℂ) ^ 2 * (ξ₁ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -(4 * (Real.pi : ℂ) ^ 2 * (ξ₁ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  have hFxx2_int : (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      Fxx2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
      -((4 * Real.pi ^ 2 * ξ₂ ^ 2 : ℝ) : ℂ) * h t := by
    have h1 : ∀ s₁ s₂, Fxx2 (mkZ s₁ s₂ y₁ y₂) = fderiv ℝ Fx2 (mkZ s₁ s₂ y₁ y₂) (0, 1) :=
      fun s₁ s₂ => (hFxx2_eq _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).trans
        ((dir_eq hFx2_cd).1 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).2.1
    have h2 : ∀ s₁ s₂, Fx2 (mkZ s₁ s₂ y₁ y₂) = fderiv ℝ F (mkZ s₁ s₂ y₁ y₂) (0, 1) :=
      fun s₁ s₂ => ((dir_eq hF).1 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).2.1
    simp_rw [h1]
    rw [(torus_ibp hFx2_cd (hFx2_per v₁ hper1) (hFx2_per v₂ hper2)).2,
      show (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, Fx2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
          fderiv ℝ F (mkZ s₁ s₂ y₁ y₂) (0, 1) * E s₁ s₂ by
        congr 1; ext s₁; congr 1; ext s₂; rw [h2 s₁ s₂],
      (torus_ibp hF hper1 hper2).2]
    change (2 * ↑π * I * ↑ξ₂) * ((2 * ↑π * I * ↑ξ₂) * h t) = _
    rw [← mul_assoc]; congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    calc (2 * (Real.pi : ℂ) * Complex.I * (ξ₂ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I * (ξ₂ : ℂ))
        = 4 * (Real.pi : ℂ) ^ 2 * (ξ₂ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = -(4 * (Real.pi : ℂ) ^ 2 * (ξ₂ : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  have leib2 : ∀ (K K' : ℝ → ℝ → ℝ → ℂ),
      Continuous (fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.1.2 q.2) →
      Continuous (fun q : (ℝ × ℝ) × ℝ => K' q.1.1 q.1.2 q.2) →
      (∀ r s₁ s₂, HasDerivAt (fun u => K u s₁ s₂) (K' r s₁ s₂) r) →
      ∀ r₀, HasDerivAt (fun r => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, K r s₁ s₂)
        (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, K' r₀ s₁ s₂) r₀ := by
    intro K K' hKc hK'c hd r₀
    have hd1 : ∀ r s₁, HasDerivAt (fun u => ∫ s₂ in (0 : ℝ)..1, K u s₁ s₂)
        (∫ s₂ in (0 : ℝ)..1, K' r s₁ s₂) r := fun r s₁ =>
      hasDerivAt_integral_unit (K := fun u s₂ => K u s₁ s₂) (K' := fun u s₂ => K' u s₁ s₂)
        (hKc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        (hK'c.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        (fun u s₂ => hd u s₁ s₂) r
    exact hasDerivAt_integral_unit
      (K := fun u s₁ => ∫ s₂ in (0 : ℝ)..1, K u s₁ s₂)
      (K' := fun u s₁ => ∫ s₂ in (0 : ℝ)..1, K' u s₁ s₂)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p : ℝ × ℝ => fun s₂ : ℝ => K p.1 p.2 s₂) hKc 0 1)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p : ℝ × ℝ => fun s₂ : ℝ => K' p.1 p.2 s₂) hK'c 0 1)
      hd1 r₀
  have hdt1_eq : deriv (fun r => deriv (fun r' => h (r', t.2)) r) t.1 -
      deriv (fun r => h (r, t.2)) t.1 =
      ((y₁ ^ 2 : ℝ) : ℂ) * ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ :=
    fourier_log_y1_deriv m n t hF hFy1_cd hFyy1_cd
      (fun z hz => ((dir_eq hF).1 z hz).2.2.1)
      (fun z hz => by
        rw [← ((dir_eq hFy1_cd).1 z hz).2.2.1]
        dsimp only [Fyy1, Fy1]; refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [lt_mem_nhds hz.1] with y _; simp)
  have hdt2_eq : deriv (fun r => deriv (fun r' => h (t.1, r')) r) t.2 -
      deriv (fun r => h (t.1, r)) t.2 =
      ((y₂ ^ 2 : ℝ) : ℂ) * ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        Fyy2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂ := by
    have hsw : ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => (z.2, z.1)) OMA.S_mo_259311.H2 :=
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
    have hswH : Set.MapsTo (fun z : ℂ × ℂ => (z.2, z.1)) OMA.S_mo_259311.H2 OMA.S_mo_259311.H2 :=
      fun _ hz => ⟨hz.2, hz.1⟩
    exact fourier_log_y1_deriv (v₁ := (v₁.2, v₁.1)) (v₂ := (v₂.2, v₂.1)) m n (t.2, t.1)
      (F := fun z => F (z.2, z.1)) (Fy1 := fun z => Fy2 (z.2, z.1))
      (Fyy1 := fun z => Fyy2 (z.2, z.1))
      (hF.comp hsw hswH) (hFy2_cd.comp hsw hswH) (hFyy2_cd.comp hsw hswH)
      (fun z hz => by
        have hd := (((hF.contDiffAt (hH2_open.mem_nhds ⟨hz.2, hz.1⟩)).differentiableAt
          (by simp)).hasFDerivAt.comp z
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.prodMk
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt)).fderiv
        have he : (fderiv ℝ (fun w : ℂ × ℂ => F (w.2, w.1)) z) (Complex.I, 0) =
            (fderiv ℝ F (z.2, z.1)) (0, Complex.I) := by
          exact DFunLike.congr_fun hd (Complex.I, 0)
        rw [he]; exact ((dir_eq hF).1 (z.2, z.1) ⟨hz.2, hz.1⟩).2.2.2)
      (fun z hz => by
        have hd := (((hFy2_cd.contDiffAt (hH2_open.mem_nhds ⟨hz.2, hz.1⟩)).differentiableAt
          (by simp)).hasFDerivAt.comp z
          ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.prodMk
            (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt)).fderiv
        have he : (fderiv ℝ (fun w : ℂ × ℂ => Fy2 (w.2, w.1)) z) (Complex.I, 0) =
            (fderiv ℝ Fy2 (z.2, z.1)) (0, Complex.I) := by
          exact DFunLike.congr_fun hd (Complex.I, 0)
        rw [he, ← ((dir_eq hFy2_cd).1 (z.2, z.1) ⟨hz.2, hz.1⟩).2.2.2]
        dsimp only [Fyy2, Fy2]; refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [lt_mem_nhds hz.1] with y _; simp)
  have hpde_pt : ∀ s₁ s₂,
      ((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) +
      ((y₂ ^ 2 : ℝ) : ℂ) * (Fyy2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) =
      -(((y₁ ^ 2 : ℝ) : ℂ) * (Fxx1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)) -
      (((y₂ ^ 2 : ℝ) : ℂ) * (Fxx2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)) -
      (lam : ℂ) * (F (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) := fun s₁ s₂ => by
    have he := heig (mkZ s₁ s₂ y₁ y₂) ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
    dsimp only [OMA.S_mo_259311.hypLaplacianH2, OMA.S_mo_259311.hypLaplacian1] at he
    have im1 : (mkZ s₁ s₂ y₁ y₂).1.im = y₁ := by simp [mkZ]
    have im2 : (mkZ s₁ s₂ y₁ y₂).2.im = y₂ := by simp [mkZ]
    change -(((mkZ s₁ s₂ y₁ y₂).1.im ^ 2 : ℝ) : ℂ) *
        (Fxx1 (mkZ s₁ s₂ y₁ y₂) + Fyy1 (mkZ s₁ s₂ y₁ y₂)) +
      -(((mkZ s₁ s₂ y₁ y₂).2.im ^ 2 : ℝ) : ℂ) *
        (Fxx2 (mkZ s₁ s₂ y₁ y₂) + Fyy2 (mkZ s₁ s₂ y₁ y₂)) =
      (lam : ℂ) * F (mkZ s₁ s₂ y₁ y₂) at he
    rw [im1, im2] at he
    linear_combination -E s₁ s₂ * he
  have hFxx1_cd : ContDiffOn ℝ ∞ Fxx1 OMA.S_mo_259311.H2 :=
    ((dir_eq hFx1_cd).2 (1, 0)).congr fun z hz =>
      (hFxx1_eq z hz).trans ((dir_eq hFx1_cd).1 z hz).1
  have hFxx2_cd : ContDiffOn ℝ ∞ Fxx2 OMA.S_mo_259311.H2 :=
    ((dir_eq hFx2_cd).2 (0, 1)).congr fun z hz =>
      (hFxx2_eq z hz).trans ((dir_eq hFx2_cd).1 z hz).2.1
  have hcont_term : ∀ {G : ℂ × ℂ → ℂ}, ContDiffOn ℝ ∞ G OMA.S_mo_259311.H2 →
      Continuous (fun s : ℝ × ℝ => G (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2) := fun {G} hG =>
    (hG.continuousOn.comp_continuous (by dsimp only [mkZ]; fun_prop)
      fun s => ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).mul (by dsimp only [E]; fun_prop)
  have torus_add : ∀ {A B : ℝ × ℝ → ℂ}, Continuous A → Continuous B →
      (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, (A (s₁, s₂) + B (s₁, s₂))) =
        (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, A (s₁, s₂)) +
        (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, B (s₁, s₂)) := fun {A} {B} hA hB => by
    have hs : ∀ s₁, (∫ s₂ in (0 : ℝ)..1, (A (s₁, s₂) + B (s₁, s₂))) =
        (∫ s₂ in (0 : ℝ)..1, A (s₁, s₂)) + (∫ s₂ in (0 : ℝ)..1, B (s₁, s₂)) := fun s₁ =>
      intervalIntegral.integral_add
        ((hA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        ((hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
    simp_rw [hs]
    exact intervalIntegral.integral_add
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s₁ s₂ => A (s₁, s₂)) hA 0 1).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s₁ s₂ => B (s₁, s₂)) hB 0 1).intervalIntegrable 0 1)
  have torus_cmul : ∀ (c : ℂ) {A : ℝ × ℝ → ℂ},
      c * (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, A (s₁, s₂)) =
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, c * A (s₁, s₂) := fun c {A} => by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s₁; rw [← intervalIntegral.integral_const_mul]
  rw [hdt1_eq, hdt2_eq,
    torus_cmul ((y₁ ^ 2 : ℝ) : ℂ) (A := fun s => Fyy1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2),
    torus_cmul ((y₂ ^ 2 : ℝ) : ℂ) (A := fun s => Fyy2 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2),
    ← torus_add (A := fun s => ((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
      (B := fun s => ((y₂ ^ 2 : ℝ) : ℂ) * (Fyy2 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
      (continuous_const.mul (hcont_term hFyy1_cd))
      (continuous_const.mul (hcont_term hFyy2_cd))]
  have hsum_eq : (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      (((y₁ ^ 2 : ℝ) : ℂ) * (Fyy1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) +
       ((y₂ ^ 2 : ℝ) : ℂ) * (Fyy2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂))) =
      -((y₁ ^ 2 : ℝ) : ℂ) * (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, Fxx1 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) +
      (-((y₂ ^ 2 : ℝ) : ℂ) * (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, Fxx2 (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂) +
       (-(lam : ℂ) * h t)) := by
    simp_rw [hpde_pt, sub_eq_add_neg, ← neg_mul]
    rw [torus_cmul (-((y₁ ^ 2 : ℝ) : ℂ)) (A := fun s => Fxx1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2),
      torus_cmul (-((y₂ ^ 2 : ℝ) : ℂ)) (A := fun s => Fxx2 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2),
      show -(lam : ℂ) * h t =
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, -(lam : ℂ) * (F (mkZ s₁ s₂ y₁ y₂) * E s₁ s₂)
        by dsimp only [h]; simp_rw [intervalIntegral.integral_const_mul]; rfl]
    rw [← torus_add (A := fun s => -((y₂ ^ 2 : ℝ) : ℂ) * (Fxx2 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
          (B := fun s => -(lam : ℂ) * (F (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
          (continuous_const.mul (hcont_term hFxx2_cd))
          (continuous_const.mul (hcont_term hF)),
        ← torus_add (A := fun s => -((y₁ ^ 2 : ℝ) : ℂ) * (Fxx1 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
          (B := fun s => -((y₂ ^ 2 : ℝ) : ℂ) * (Fxx2 (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2) +
            -(lam : ℂ) * (F (mkZ s.1 s.2 y₁ y₂) * E s.1 s.2))
          (continuous_const.mul (hcont_term hFxx1_cd))
          ((continuous_const.mul (hcont_term hFxx2_cd)).add (continuous_const.mul (hcont_term hF)))]
    congr 1; ext s₁; congr 1; ext s₂; ring
  rw [hsum_eq, hFxx1_int, hFxx2_int]
  have hy1_sq : y₁ ^ 2 = Real.exp (2 * t.1) := by dsimp only [y₁]; rw [← Real.exp_nat_mul]; norm_cast
  have hy2_sq : y₂ ^ 2 = Real.exp (2 * t.2) := by dsimp only [y₂]; rw [← Real.exp_nat_mul]; norm_cast
  rw [hy1_sq, hy2_sq]; push_cast; ring

private lemma summable_const_term_tail (lam L S₀ M₀ : ℝ) (hL : 0 < L) (hM₀_nn : 0 ≤ M₀) :
    let α : ℤ → ℝ := fun k => 1 - 2 * lam + (2 * Real.pi * (k : ℝ) / L) ^ 2
    Summable (fun k : ℤ =>
      if 4 < α k then Real.exp S₀ * M₀ * Real.exp (-(Real.sqrt (α k) - 1)) else 0) := by
  intro α
  let B_tail : ℤ → ℝ := fun k =>
    if 4 < α k then Real.exp S₀ * M₀ * Real.exp (-(Real.sqrt (α k) - 1)) else 0
  have hBtail_nn : ∀ k, 0 ≤ B_tail k := fun k => by
    dsimp only [B_tail]; split_ifs
    · exact mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn) (Real.exp_pos _).le
    · exact le_rfl
  let K_big : ℕ := Nat.ceil (L / Real.pi * (Real.sqrt (|1 - 2 * lam|) + 2)) + 1
  let c : ℝ := Real.pi / L
  have hc : 0 < c := div_pos Real.pi_pos hL
  have hdom_sum : Summable (fun k : ℤ =>
      if k = 0 then (0 : ℝ) else Real.exp S₀ * M₀ * (2 / c ^ 2) * ((k : ℝ) ^ 2)⁻¹) := by
    have hb := (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left
      (Real.exp S₀ * M₀ * (2 / c ^ 2))
    refine Summable.of_nonneg_of_le (fun k => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn)
          (div_nonneg zero_le_two (sq_nonneg c))) (inv_nonneg.mpr (sq_nonneg (k : ℝ))))
      (fun k => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn)
            (div_nonneg zero_le_two (sq_nonneg c))) (div_nonneg zero_le_one (sq_nonneg (k : ℝ)))
        · simp [one_div]) hb
  let dom2 : ℤ → ℝ := fun k =>
    (if |k| ≤ (K_big : ℤ) then B_tail k else 0) +
    (if k = 0 then (0 : ℝ) else Real.exp S₀ * M₀ * (2 / c ^ 2) * ((k : ℝ) ^ 2)⁻¹)
  have hfin_sum : Summable (fun k : ℤ => if |k| ≤ (K_big : ℤ) then B_tail k else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(K_big : ℤ)) K_big) fun k hk =>
      if_neg fun hle => hk (Finset.mem_Icc.mpr (abs_le.mp hle))
  refine Summable.of_nonneg_of_le hBtail_nn (fun k => ?_) (hfin_sum.add hdom_sum)
  change B_tail k ≤ (if |k| ≤ (K_big : ℤ) then B_tail k else 0) +
    (if k = 0 then (0 : ℝ) else Real.exp S₀ * M₀ * (2 / c ^ 2) * ((k : ℝ) ^ 2)⁻¹)
  by_cases hle : |k| ≤ (K_big : ℤ)
  · rw [if_pos hle]; refine le_add_of_nonneg_right ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn)
        (div_nonneg zero_le_two (sq_nonneg c))) (inv_nonneg.mpr (sq_nonneg (k : ℝ)))
  · have hgt : (K_big : ℤ) < |k| := lt_of_not_ge hle
    have hk0 : k ≠ 0 := fun h => by
      rw [h, abs_zero] at hgt; exact not_le_of_gt hgt (Int.natCast_nonneg K_big)
    rw [if_neg hle, zero_add, if_neg hk0]
    dsimp only [B_tail]; split_ifs with h4
    · have hkR : (K_big : ℝ) < |(k : ℝ)| := by
        have : (K_big : ℤ) < |k| := hgt
        have h' : ((K_big : ℤ) : ℝ) < ((|k| : ℤ) : ℝ) := by exact_mod_cast this
        simpa [Int.cast_abs] using h'
      have hck : Real.sqrt (|1 - 2 * lam|) + 2 ≤ c * |(k : ℝ)| := by
        have : L / Real.pi * (Real.sqrt (|1 - 2 * lam|) + 2) ≤ |(k : ℝ)| :=
          (Nat.le_ceil _).trans (by dsimp only [K_big] at hkR; push_cast at hkR; linarith)
        dsimp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀ hL]
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at this; linarith
      have hα_ge : (c * |(k : ℝ)| + 1) ^ 2 ≤ α k := by
        dsimp only [α, c]
        have h1 : (2 * Real.pi * (k : ℝ) / L) ^ 2 = 4 * (Real.pi / L * |(k : ℝ)|) ^ 2 := by
          have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
          have hLne : L ≠ 0 := hL.ne'
          field_simp [hLne]; rw [hsq]; ring
        have h2 : |1 - 2 * lam| ≤ (Real.pi / L * |(k : ℝ)| - 2) ^ 2 := by
          have hs : 0 ≤ Real.sqrt (|1 - 2 * lam|) := Real.sqrt_nonneg _
          have : Real.sqrt (|1 - 2 * lam|) ^ 2 ≤ (Real.pi / L * |(k : ℝ)| - 2) ^ 2 := by nlinarith
          rwa [Real.sq_sqrt (abs_nonneg _)] at this
        have h3 := neg_abs_le (1 - 2 * lam)
        set u := Real.pi / L * |(k : ℝ)|
        have hu2 : 2 ≤ u := by linarith [Real.sqrt_nonneg (|1 - 2 * lam|)]
        nlinarith
      have hsqrt_ge : c * |(k : ℝ)| ≤ Real.sqrt (α k) - 1 := by
        have := Real.sqrt_le_sqrt hα_ge
        rw [Real.sqrt_sq (by positivity)] at this; linarith
      have hx_pos : 0 < c * |(k : ℝ)| := mul_pos hc (abs_pos.mpr (Int.cast_ne_zero.mpr hk0))
      have hexp_le : Real.exp (-(Real.sqrt (α k) - 1)) ≤ 2 / (c ^ 2 * (k : ℝ) ^ 2) := by
        have h1 : Real.exp (-(Real.sqrt (α k) - 1)) ≤ Real.exp (-(c * |(k : ℝ)|)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : (c * |(k : ℝ)|) ^ 2 / 2 ≤ Real.exp (c * |(k : ℝ)|) := by
          have := Real.sum_le_exp_of_nonneg hx_pos.le 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial, Nat.cast_one, pow_zero, pow_one] at this
          linarith
        have h1' : Real.exp (-(Real.sqrt (α k) - 1)) ≤ (Real.exp (c * |(k : ℝ)|))⁻¹ :=
          h1.trans (Real.exp_neg (c * |(k : ℝ)|)).le
        refine h1'.trans ?_
        have hinv : (Real.exp (c * |(k : ℝ)|))⁻¹ ≤ ((c * |(k : ℝ)|) ^ 2 / 2)⁻¹ :=
          inv_anti₀ (div_pos (sq_pos_of_pos hx_pos) zero_lt_two) h2
        refine hinv.trans (le_of_eq ?_)
        rw [inv_div, mul_pow, sq_abs]
      calc Real.exp S₀ * M₀ * Real.exp (-(Real.sqrt (α k) - 1))
          ≤ Real.exp S₀ * M₀ * (2 / (c ^ 2 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (Real.exp_pos S₀).le hM₀_nn)
        _ = Real.exp S₀ * M₀ * (2 / c ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by ring
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn)
        (div_nonneg zero_le_two (sq_nonneg c))) (inv_nonneg.mpr (sq_nonneg (k : ℝ)))

private lemma const_term_q_decay {Q : ℝ × ℝ → ℂ} (hQ_cd : ContDiff ℝ 4 Q)
    {lam L S₀ : ℝ} (hL : 0 < L)
    (hQ_per : ∀ S τ, Q (S, τ + 1) = Q (S, τ))
    (hQ_pde : ∀ S τ : ℝ,
      deriv (fun s => deriv (fun s' => Q (s', τ)) s) S +
      ((L ^ 2)⁻¹ : ℝ) * deriv (fun u => deriv (fun u' => Q (S, u')) u) τ =
      (((1 - 2 * lam : ℝ) : ℂ)) * Q (S, τ))
    (hl2 : ∀ k : ℤ, IntegrableOn
      (fun S : ℝ => ‖∫ τ in (0 : ℝ)..1, Q (S, τ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))‖ ^ 2)
      (Set.Ici S₀) volume)
    (k : ℤ) :
    let ek : ℤ → ℝ → ℂ := fun k τ =>
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))
    let q : ℤ → ℝ → ℂ := fun k S => ∫ τ in (0 : ℝ)..1, Q (S, τ) * ek k τ
    let α : ℤ → ℝ := fun k => 1 - 2 * lam + (2 * Real.pi * (k : ℝ) / L) ^ 2
    (α k ≤ 0 → ∀ S ≥ S₀, q k S = 0) ∧
    (0 < α k → ∀ S ≥ S₀, q k S = q k S₀ *
      Complex.exp (-((Real.sqrt (α k) * (S - S₀) : ℝ) : ℂ))) := by
  intro ek q α
  have hQ1_cd : ContDiff ℝ 3 (fun p : ℝ × ℝ => deriv (fun s => Q (s, p.2)) p.1) := by
    have he : (fun p : ℝ × ℝ => deriv (fun s => Q (s, p.2)) p.1) =
        fun p => fderiv ℝ Q p (1, 0) := funext fun p => by
      have h4 : (4 : ℕ∞ω) ≠ 0 := by norm_num
      have h := ((hQ_cd.differentiable h4 p).hasFDerivAt).comp_hasDerivAt p.1
        ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      change HasDerivAt (fun s : ℝ => Q (s, p.2)) (fderiv ℝ Q p (1, 0)) p.1 at h
      exact h.deriv
    rw [he]; exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
      (hQ_cd.fderiv_right (m := 3) (by norm_num))
  have hQ2_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ =>
      deriv (fun s => deriv (fun s' => Q (s', p.2)) s) p.1) := by
    have he : (fun p : ℝ × ℝ => deriv (fun s => deriv (fun s' => Q (s', p.2)) s) p.1) =
        fun p => fderiv ℝ (fun x : ℝ × ℝ => deriv (fun s => Q (s, x.2)) x.1) p (1, 0) :=
      funext fun p => by
        let Q1 : ℝ × ℝ → ℂ := fun x => deriv (fun s => Q (s, x.2)) x.1
        have h3 : (3 : ℕ∞ω) ≠ 0 := by norm_num
        have h := ((hQ1_cd.differentiable h3 p).hasFDerivAt).comp_hasDerivAt p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
        change HasDerivAt (fun s : ℝ => Q1 (s, p.2)) (fderiv ℝ Q1 p (1, 0)) p.1 at h
        exact h.deriv
    rw [he]; exact (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
      (hQ1_cd.fderiv_right (m := 2) (by norm_num))
  have hekc : Continuous (ek k) := by dsimp only [ek]; fun_prop
  have hd1 : ∀ S, HasDerivAt (q k)
      (∫ τ in (0 : ℝ)..1, deriv (fun s => Q (s, τ)) S * ek k τ) S := fun S =>
    hasDerivAt_integral_unit (K := fun S τ => Q (S, τ) * ek k τ) (K' := fun S τ => deriv (fun s => Q (s, τ)) S * ek k τ) (hQ_cd.continuous.mul (hekc.comp continuous_snd))
      (hQ1_cd.continuous.mul (hekc.comp continuous_snd))
      (fun r τ => (((hQ_cd.of_le (by norm_num) |>.comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero r).hasDerivAt).mul_const _) S
  have hd2 : ∀ S, HasDerivAt (deriv (q k))
      (∫ τ in (0 : ℝ)..1, deriv (fun s => deriv (fun s' => Q (s', τ)) s) S * ek k τ) S := fun S => by
    rw [show deriv (q k) = _ from funext fun r => (hd1 r).deriv]
    exact hasDerivAt_integral_unit (K := fun S τ => deriv (fun s => Q (s, τ)) S * ek k τ) (K' := fun S τ => deriv (fun s => deriv (fun s' => Q (s', τ)) s) S * ek k τ) (hQ1_cd.continuous.mul (hekc.comp continuous_snd))
      (hQ2_cd.continuous.mul (hekc.comp continuous_snd))
      (fun r τ => (((hQ1_cd.of_le (by norm_num) |>.comp
        (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero r).hasDerivAt).mul_const _) S
  have hq_cd : ContDiff ℝ 2 (q k) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun S => (hd1 S).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
      ⟨fun S => (hd2 S).differentiableAt, ?_⟩⟩
    rw [show deriv (deriv (q k)) = _ from funext fun S => (hd2 S).deriv]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun S τ => deriv (fun s => deriv (fun s' => Q (s', τ)) s) S * ek k τ)
      (hQ2_cd.continuous.mul (hekc.comp continuous_snd)) 0 1
  have hq_ode : ∀ S ≥ S₀, deriv (deriv (q k)) S = (α k : ℂ) * q k S := fun S _ => by
    rw [(hd2 S).deriv]
    let g : ℝ → ℂ := fun τ => Q (S, τ)
    have hg : ContDiff ℝ 2 g := (hQ_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hg_per : ∀ τ, g (τ + 1) = g τ := hQ_per S
    have hg'_per : ∀ τ, deriv g (τ + 1) = deriv g τ := fun τ => by
      have h1 := (hg.differentiable (by norm_num) (τ + 1)).hasDerivAt.comp_add_const τ 1
      rw [show (fun u => g (u + 1)) = g from funext hg_per] at h1
      exact h1.unique (hg.differentiable (by norm_num) τ).hasDerivAt
    let c0 : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
    have ibp : ∀ (φ : ℝ → ℂ), ContDiff ℝ 1 φ → φ 1 = φ 0 →
        (∫ τ in (0 : ℝ)..1, deriv φ τ * ek k τ) = -c0 * ∫ τ in (0 : ℝ)..1, φ τ * ek k τ := by
      intro φ hφ hφp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => φ τ * ek k τ)
        (f' := fun τ => deriv φ τ * ek k τ + c0 * (φ τ * ek k τ))
        (fun τ _ => by
          have he : HasDerivAt (ek k) (ek k τ * c0) τ := by
            have h1 : HasDerivAt (fun u : ℝ => c0 * (u : ℂ)) c0 τ :=
              ((hasDerivAt_id τ).ofReal_comp.const_mul c0).congr_deriv (mul_one c0)
            simpa [ek, c0, mul_assoc] using h1.cexp
          exact ((hφ.differentiable (one_ne_zero : (1 : ℕ∞ω) ≠ 0) τ).hasDerivAt.mul he).congr_deriv (by ring))
        ((((hφ.continuous_deriv le_rfl).mul hekc).add
          (continuous_const.mul (hφ.continuous.mul hekc))).intervalIntegrable 0 1)
      have hek1 : ek k 1 = ek k 0 := by
        dsimp only [ek]; simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero,
          mul_zero, neg_zero, Complex.exp_zero]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = (-k : ℤ) * (2 * Real.pi * Complex.I)
          by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      rw [hφp, hek1, sub_self,
        intervalIntegral.integral_add (f := fun τ => deriv φ τ * ek k τ)
          (g := fun τ => c0 * (φ τ * ek k τ))
          (((hφ.continuous_deriv le_rfl).mul hekc).intervalIntegrable 0 1)
          (((hφ.continuous.mul hekc).const_mul c0).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul] at hftc
      linear_combination hftc
    have hττ : (∫ τ in (0 : ℝ)..1, deriv (deriv g) τ * ek k τ) =
        -((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) * q k S := by
      rw [ibp (deriv g) (Mo259311PDE.contDiff_one_deriv hg) (by simpa using hg'_per 0),
        ibp g (hg.of_le (by norm_num)) (by simpa using hg_per 0), ← mul_assoc]
      dsimp only [q, g, c0]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hsub : ∀ τ, deriv (fun s => deriv (fun s' => Q (s', τ)) s) S * ek k τ =
        (((1 - 2 * lam : ℝ) : ℂ)) * (Q (S, τ) * ek k τ) -
        (((L ^ 2)⁻¹ : ℝ) : ℂ) * (deriv (deriv g) τ * ek k τ) := fun τ => by
      have hp := hQ_pde S τ; dsimp only [g]; push_cast at hp ⊢
      linear_combination ek k τ * hp
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub
        (f := fun τ => (((1 - 2 * lam : ℝ) : ℂ)) * (Q (S, τ) * ek k τ))
        (g := fun τ => (((L ^ 2)⁻¹ : ℝ) : ℂ) * (deriv (deriv g) τ * ek k τ))
        (((hg.continuous.mul hekc).const_mul _).intervalIntegrable 0 1)
        ((((Mo259311PDE.contDiff_zero_deriv2 hg).mul hekc).const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hττ]
    dsimp only [q, α]; have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hLC]; ring
  have hq_l2 : IntegrableOn (fun S => ‖q k S‖ ^ 2) (Set.Ici S₀) volume := hl2 k
  exact Mo259311PDE.ode_l2_decay hq_cd hq_ode hq_l2

private lemma const_term_growth_bound {h₀ : ℝ × ℝ → ℂ} (hh₀ : ContDiff ℝ 4 h₀)
    {lam L S₀ : ℝ} (hL : 0 < L) (hS₀ : 0 ≤ S₀)
    (hpde : ∀ t : ℝ × ℝ,
      (deriv (fun r => deriv (fun r' => h₀ (r', t.2)) r) t.1 - deriv (fun r => h₀ (r, t.2)) t.1) +
      (deriv (fun r => deriv (fun r' => h₀ (t.1, r')) r) t.2 - deriv (fun r => h₀ (t.1, r)) t.2) =
      -((lam : ℂ) * h₀ t))
    (hper : ∀ t₁ t₂ : ℝ, h₀ (t₁ + L, t₂ - L) = h₀ (t₁, t₂))
    (hl2 : ∀ k : ℤ, IntegrableOn
      (fun S : ℝ => ‖Complex.exp (-(S : ℂ)) *
        ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))‖ ^ 2)
      (Set.Ici S₀) volume) :
    ∃ β K₁ : ℝ, 0 ≤ β ∧ β < 1 ∧ 0 ≤ K₁ ∧
      ∀ t₁ t₂ : ℝ, 2 * (S₀ + 1) ≤ t₁ + t₂ →
        ‖h₀ (t₁, t₂)‖ ≤ K₁ * Real.exp (β * ((t₁ + t₂) / 2)) := by
  let Q : ℝ × ℝ → ℂ := fun p => Complex.exp (-(p.1 : ℂ)) * h₀ (p.1 + L * p.2, p.1 - L * p.2)
  have hQ_cd : ContDiff ℝ 4 Q :=
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.comp contDiff_fst).neg).mul
      (hh₀.comp ((contDiff_fst.add (contDiff_const.mul contDiff_snd)).prodMk
        (contDiff_fst.sub (contDiff_const.mul contDiff_snd))))
  have hQ_per : ∀ S τ, Q (S, τ + 1) = Q (S, τ) := fun S τ => by
    dsimp only [Q]
    rw [show S + L * (τ + 1) = (S + L * τ) + L by ring,
        show S - L * (τ + 1) = (S - L * τ) - L by ring, hper]
  have hQ_pde : ∀ S τ : ℝ,
      deriv (fun s => deriv (fun s' => Q (s', τ)) s) S +
      ((L ^ 2)⁻¹ : ℝ) * deriv (fun u => deriv (fun u' => Q (S, u')) u) τ =
      (((1 - 2 * lam : ℝ) : ℂ)) * Q (S, τ) := fun S τ => by
    let p₀ : ℝ × ℝ := (S + L * τ, S - L * τ)
    have hh2 : ContDiff ℝ 2 h₀ := hh₀.of_le (by norm_num)
    let D1 : (ℝ × ℝ) →L[ℝ] ℂ := fderiv ℝ h₀ p₀
    let D2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ h₀) p₀
    have hsym : ∀ a b, D2 a b = D2 b a := hh2.contDiffAt.isSymmSndFDerivAt (by simp)
    have dir_line : ∀ (v : ℝ × ℝ),
        HasDerivAt (fun r : ℝ => h₀ (p₀ + r • v)) (D1 v) (0 : ℝ) ∧
        deriv (fun r : ℝ => deriv (fun r' : ℝ => h₀ (p₀ + r' • v)) r) (0 : ℝ) = D2 v v := fun v => by
      have hd1 : ∀ r : ℝ, HasDerivAt (fun r' => h₀ (p₀ + r' • v))
          (fderiv ℝ h₀ (p₀ + r • v) v) r := fun r =>
        ((hh2.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r
          (((hasDerivAt_id r).smul_const v).const_add p₀)).congr_deriv (by simp)
      have he : (fun r => deriv (fun r' => h₀ (p₀ + r' • v)) r) =
          fun r => ((ContinuousLinearMap.apply ℝ ℂ v) (fderiv ℝ h₀ (p₀ + r • v))) :=
        funext fun r => (hd1 r).deriv
      have hd2 : HasDerivAt (fun r : ℝ => (ContinuousLinearMap.apply ℝ ℂ v)
          (fderiv ℝ h₀ (p₀ + r • v))) (D2 v v) (0 : ℝ) := by
        have h1cd : ContDiff ℝ 1 (fderiv ℝ h₀) := hh2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)
        have hdf0 : HasFDerivAt (fderiv ℝ h₀) D2 p₀ :=
          (h1cd.differentiable (one_ne_zero : (1 : ℕ∞ω) ≠ 0) p₀).hasFDerivAt
        have hline : HasDerivAt (fun r : ℝ => p₀ + r • v) v 0 :=
          (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p₀).congr_deriv (one_smul ℝ v)
        have hcomp : HasDerivAt (fun r : ℝ => fderiv ℝ h₀ (p₀ + r • v)) (D2 v) 0 :=
          HasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (by simpa only [zero_smul, add_zero] using hdf0) hline
        exact ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp
      have hd10 : HasDerivAt (fun r : ℝ => h₀ (p₀ + r • v)) (D1 v) 0 := by
        simpa only [zero_smul, add_zero] using hd1 0
      exact ⟨hd10, by rw [he]; exact hd2.deriv⟩
    have shift2 : ∀ (g : ℝ → ℂ) (a : ℝ),
        deriv g a = deriv (fun r => g (a + r)) 0 ∧
        deriv (fun s => deriv g s) a = deriv (fun r => deriv (fun r' => g (a + r')) r) 0 :=
      fun g a => by
        have h1 : ∀ r, deriv (fun r' => g (a + r')) r = deriv g (a + r) :=
          fun r => deriv_comp_const_add g a r
        refine ⟨by simpa using (h1 0).symm, ?_⟩
        simp_rw [h1]; simpa using (deriv_comp_const_add (fun s => deriv g s) a 0).symm
    let cS : ℝ → ℂ := fun s => h₀ (s + L * τ, s - L * τ)
    have hcS_eq : ∀ r, cS (S + r) = h₀ (p₀ + r • ((1 : ℝ), (1 : ℝ))) := fun r => by
      dsimp only [cS, p₀]; congr 1; ext <;> (simp; ring)
    have hcS1 : deriv cS S = D1 (1, 1) := by
      rw [(shift2 cS S).1]; simp_rw [hcS_eq]; exact (dir_line (1, 1)).1.deriv
    have hcS2 : deriv (deriv cS) S = D2 (1, 1) (1, 1) := by
      rw [(shift2 cS S).2]; simp_rw [hcS_eq]; exact (dir_line (1, 1)).2
    have hQSS : deriv (fun s => deriv (fun s' => Q (s', τ)) s) S =
        Complex.exp (-(S : ℂ)) * (D2 (1, 1) (1, 1) - 2 * D1 (1, 1) + h₀ p₀) := by
      have hcS_cd : ContDiff ℝ 2 cS :=
        hh2.comp ((contDiff_id.add contDiff_const).prodMk (contDiff_id.sub contDiff_const))
      have hd1 : ∀ s : ℝ, HasDerivAt (fun s' : ℝ => Q (s', τ))
          (Complex.exp (-(s : ℂ)) * (deriv cS s - cS s)) s := fun s => by
        have he : HasDerivAt (fun s' : ℝ => Complex.exp (-(s' : ℂ))) (-Complex.exp (-(s : ℂ))) s := by
          have h1 : HasDerivAt (fun s' : ℝ => -(s' : ℂ)) (-1) s := (hasDerivAt_id s).ofReal_comp.neg
          exact h1.cexp.congr_deriv (by ring)
        have hcSd : HasDerivAt cS (deriv cS s) s :=
          (hcS_cd.differentiable (by norm_num) s).hasDerivAt
        exact (he.mul hcSd).congr_deriv (by ring)
      have hfn : (fun s : ℝ => deriv (fun s' : ℝ => Q (s', τ)) s) =
          fun s : ℝ => Complex.exp (-(s : ℂ)) * (deriv cS s - cS s) := funext fun s => (hd1 s).deriv
      have heS : HasDerivAt (fun s' : ℝ => Complex.exp (-(s' : ℂ))) (-Complex.exp (-(S : ℂ))) S := by
        have h1 : HasDerivAt (fun s' : ℝ => -(s' : ℂ)) (-1) S := (hasDerivAt_id S).ofReal_comp.neg
        exact h1.cexp.congr_deriv (by ring)
      have hdd : HasDerivAt (fun s => deriv cS s - cS s) (deriv (deriv cS) S - deriv cS S) S :=
        (((Mo259311PDE.contDiff_one_deriv hcS_cd).differentiable (one_ne_zero : (1 : ℕ∞ω) ≠ 0) S).hasDerivAt).sub
          ((hcS_cd.differentiable (by norm_num) S).hasDerivAt)
      have hmd : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ)) * (deriv cS s - cS s))
          (-Complex.exp (-(S : ℂ)) * (deriv cS S - cS S) +
            Complex.exp (-(S : ℂ)) * (deriv (deriv cS) S - deriv cS S)) S := heS.mul hdd
      rw [hfn, hmd.deriv, hcS1, hcS2]; dsimp only [cS, p₀]; ring
    have hQττ : deriv (fun u => deriv (fun u' => Q (S, u')) u) τ =
        Complex.exp (-(S : ℂ)) * D2 (L, -L) (L, -L) := by
      let cU : ℝ → ℂ := fun u => h₀ (S + L * u, S - L * u)
      have hcU_eq : ∀ r, cU (τ + r) = h₀ (p₀ + r • (L, -L)) := fun r => by
        dsimp only [cU, p₀]; congr 1; ext <;> (simp; ring)
      have hcU2 : deriv (deriv cU) τ = D2 (L, -L) (L, -L) := by
        rw [(shift2 cU τ).2]; simp_rw [hcU_eq]; exact (dir_line (L, -L)).2
      have h1 : (fun u : ℝ => deriv (fun u' : ℝ => Q (S, u')) u) =
          fun u : ℝ => Complex.exp (-(S : ℂ)) * deriv cU u := funext fun u =>
        deriv_const_mul_field (Complex.exp (-(S : ℂ)))
      rw [h1, deriv_const_mul_field, hcU2]
    have hp1_1 : deriv (fun r => h₀ (r, p₀.2)) p₀.1 = D1 (1, 0) := by
      rw [(shift2 (fun r => h₀ (r, p₀.2)) p₀.1).1]
      have he : (fun r => h₀ (p₀.1 + r, p₀.2)) = fun r => h₀ (p₀ + r • ((1 : ℝ), (0 : ℝ))) :=
        funext fun r => by congr 1; ext <;> simp
      rw [he]; exact (dir_line (1, 0)).1.deriv
    have hp1_2 : deriv (fun r => deriv (fun r' => h₀ (r', p₀.2)) r) p₀.1 = D2 (1, 0) (1, 0) := by
      rw [(shift2 (fun r => h₀ (r, p₀.2)) p₀.1).2]
      have he : ∀ r', h₀ (p₀.1 + r', p₀.2) = h₀ (p₀ + r' • ((1 : ℝ), (0 : ℝ))) :=
        fun r' => by congr 1; ext <;> simp
      simp_rw [he]; exact (dir_line (1, 0)).2
    have hp2_1 : deriv (fun r => h₀ (p₀.1, r)) p₀.2 = D1 (0, 1) := by
      rw [(shift2 (fun r => h₀ (p₀.1, r)) p₀.2).1]
      have he : (fun r => h₀ (p₀.1, p₀.2 + r)) = fun r => h₀ (p₀ + r • ((0 : ℝ), (1 : ℝ))) :=
        funext fun r => by congr 1; ext <;> simp
      rw [he]; exact (dir_line (0, 1)).1.deriv
    have hp2_2 : deriv (fun r => deriv (fun r' => h₀ (p₀.1, r')) r) p₀.2 = D2 (0, 1) (0, 1) := by
      rw [(shift2 (fun r => h₀ (p₀.1, r)) p₀.2).2]
      have he : ∀ r', h₀ (p₀.1, p₀.2 + r') = h₀ (p₀ + r' • ((0 : ℝ), (1 : ℝ))) :=
        fun r' => by congr 1; ext <;> simp
      simp_rw [he]; exact (dir_line (0, 1)).2
    have hp0 := hpde p₀
    rw [hp1_2, hp1_1, hp2_2, hp2_1] at hp0
    have hD2_L : ((L ^ 2)⁻¹ : ℝ) * D2 (L, -L) (L, -L) = D2 (1, -1) (1, -1) := by
      have hv : ((L : ℝ), -L) = L • ((1 : ℝ), (-1 : ℝ)) := by ext <;> simp
      rw [hv, D2.map_smul, smul_apply, (D2 _).map_smul, real_smul, real_smul]
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast; field_simp [hLC]
    have hD2_sum : D2 (1, 1) (1, 1) + D2 (1, -1) (1, -1) =
        2 * (D2 (1, 0) (1, 0) + D2 (0, 1) (0, 1)) := by
      have vp : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      have vm : ((1 : ℝ), (-1 : ℝ)) = (1, 0) - (0, 1) := by ext <;> simp
      rw [vp, vm, D2.map_add, D2.map_sub, add_apply,
        sub_apply, (D2 _).map_add, (D2 _).map_add, (D2 _).map_sub, (D2 _).map_sub,
        hsym (0, 1) (1, 0)]
      ring
    have hD1_sum : D1 (1, 1) = D1 (1, 0) + D1 (0, 1) := by
      have vp : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      rw [vp, map_add]
    rw [hQSS, hQττ]
    have hmulL : (((L ^ 2)⁻¹ : ℝ) : ℂ) * (Complex.exp (-(S : ℂ)) * D2 (L, -L) (L, -L)) =
        Complex.exp (-(S : ℂ)) * D2 (1, -1) (1, -1) := by
      rw [← mul_left_comm, hD2_L]
    rw [hmulL]; dsimp only [Q, p₀] at hp0 ⊢; push_cast
    linear_combination Complex.exp (-(S : ℂ)) * (hD2_sum - 2 * hD1_sum + 2 * hp0)
  let ek : ℤ → ℝ → ℂ := fun k τ =>
    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))
  let q : ℤ → ℝ → ℂ := fun k S => ∫ τ in (0 : ℝ)..1, Q (S, τ) * ek k τ
  let α : ℤ → ℝ := fun k => 1 - 2 * lam + (2 * Real.pi * (k : ℝ) / L) ^ 2
  have hq_decay : ∀ k : ℤ,
      (α k ≤ 0 → ∀ S ≥ S₀, q k S = 0) ∧
      (0 < α k → ∀ S ≥ S₀,
        q k S = q k S₀ * Complex.exp (-((Real.sqrt (α k) * (S - S₀) : ℝ) : ℂ))) :=
    const_term_q_decay hQ_cd hL hQ_per hQ_pde fun k => by
      have hfn : (fun S : ℝ => ‖q k S‖ ^ 2) = fun S : ℝ => ‖Complex.exp (-(S : ℂ)) *
          ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) * ek k τ‖ ^ 2 := funext fun S => by
        dsimp only [q, Q]; simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul]
      exact hfn ▸ hl2 k
  obtain ⟨M₀', hM₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (hQ_cd.continuous.comp (continuous_const.prodMk continuous_id) : Continuous fun τ => Q (S₀, τ)).continuousOn
  let M₀ : ℝ := max M₀' 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hqk0_le : ∀ k : ℤ, ‖q k S₀‖ ≤ M₀ := fun k => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M₀) (f := fun τ => Q (S₀, τ) * ek k τ) fun τ hτ => by
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have he1 : ‖ek k τ‖ = 1 := by
        dsimp only [ek]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ : ℂ)) =
          ((-(2 * Real.pi * (k : ℝ) * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, mul_one]
      exact (hM₀' τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left _ _)
    simpa using this
  let K_cut : ℕ := Nat.ceil (L / (2 * Real.pi) * Real.sqrt (4 + |1 - 2 * lam|)) + 1
  let fs_slow : Finset ℤ := (Finset.Icc (-(K_cut : ℤ)) K_cut).filter fun k => 0 < α k ∧ α k ≤ 4
  have hmem_slow : ∀ k : ℤ, 0 < α k → α k ≤ 4 → k ∈ fs_slow := fun k h1 h2 => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp ?_), h1, h2⟩
    have hsq : (2 * Real.pi * (k : ℝ) / L) ^ 2 ≤ 4 + |1 - 2 * lam| := by
      have := neg_abs_le (1 - 2 * lam); dsimp only [α] at h2; linarith
    have habs : 2 * Real.pi * |(k : ℝ)| / L ≤ Real.sqrt (4 + |1 - 2 * lam|) := by
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hL] at this
      exact this
    have hkR : |(k : ℝ)| ≤ (K_cut : ℝ) := by
      have : |(k : ℝ)| ≤ L / (2 * Real.pi) * Real.sqrt (4 + |1 - 2 * lam|) := by
        have hpos := Real.two_pi_pos
        rw [div_le_iff₀ hL] at habs
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith
      have hceil := Nat.le_ceil (L / (2 * Real.pi) * Real.sqrt (4 + |1 - 2 * lam|))
      have hKc : (K_cut : ℝ) = (Nat.ceil (L / (2 * Real.pi) * Real.sqrt (4 + |1 - 2 * lam|)) : ℝ) + 1 := by
        dsimp only [K_cut]; push_cast; ring
      linarith
    have : |k| ≤ (K_cut : ℤ) := by
      rw [← Int.cast_abs] at hkR; exact_mod_cast hkR
    exact this
  let γs : Finset ℝ := insert (1 : ℝ) (fs_slow.image fun k => Real.sqrt (α k))
  let γ_min : ℝ := γs.min' (Finset.insert_nonempty _ _)
  have hγ_le1 : γ_min ≤ 1 := Finset.min'_le γs 1 (Finset.mem_insert_self _ _)
  have hγ_pos : 0 < γ_min := by
    have hmem := Finset.min'_mem γs (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with h | h
    · linarith
    · rcases Finset.mem_image.mp h with ⟨k, hk, he⟩
      have hp : 0 < Real.sqrt (α k) := Real.sqrt_pos.mpr (Finset.mem_filter.mp hk).2.1
      dsimp only [γ_min]; rwa [← he]
  have hγ_le_slow : ∀ k ∈ fs_slow, γ_min ≤ Real.sqrt (α k) := fun k hk =>
    Finset.min'_le γs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
  let β : ℝ := 1 - γ_min
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp only [β]; linarith
  let B_tail : ℤ → ℝ := fun k =>
    if 4 < α k then Real.exp S₀ * M₀ * Real.exp (-(Real.sqrt (α k) - 1)) else 0
  have hBtail_nn : ∀ k, 0 ≤ B_tail k := fun k => by
    dsimp only [B_tail]; split_ifs <;> positivity
  have hBtail_sum : Summable B_tail := summable_const_term_tail lam L S₀ M₀ hL hM₀_nn
  let K_slow : ℝ := (fs_slow.card : ℝ) * (Real.exp S₀ * M₀)
  let K₁ : ℝ := K_slow + ∑' k : ℤ, B_tail k
  have hK₁_nn : 0 ≤ K₁ :=
    add_nonneg (by positivity) (tsum_nonneg hBtail_nn)
  refine ⟨β, K₁, hβ_nn, hβ_lt1, hK₁_nn, fun t₁ t₂ ht => ?_⟩
  let S : ℝ := (t₁ + t₂) / 2
  let τ₀ : ℝ := (t₁ - t₂) / (2 * L)
  have hS1 : S₀ + 1 ≤ S := by dsimp only [S]; linarith
  have hS0 : S₀ ≤ S := by linarith
  have hS_nn : 0 ≤ S := by linarith
  have ht_eq : h₀ (t₁, t₂) = Complex.exp (S : ℂ) * Q (S, τ₀) := by
    dsimp only [Q, S, τ₀]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    congr 1; ext <;> (field_simp [hL.ne']; ring)
  have hfour := Mo259311PDE.fourier_1d_hasSum (g := fun τ => Q (S, τ))
    ((hQ_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)) (hQ_per S)
  have hsum_norm : ‖Q (S, τ₀)‖ ≤ ∑' k : ℤ, ‖q k S‖ := by
    have hts := (hfour.2 τ₀).tsum_eq.symm
    rw [hts]
    refine (norm_tsum_le_tsum_norm (hfour.1.congr fun k => ?_)).trans (le_of_eq (tsum_congr fun k => ?_))
    all_goals
      have he1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ₀ : ℂ))‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ₀ : ℂ) =
          ((2 * Real.pi * (k : ℝ) * τ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, mul_one]
  let B_mode : ℤ → ℝ := fun k =>
    (if k ∈ fs_slow then Real.exp S₀ * M₀ * Real.exp (β * S) else 0) + B_tail k
  have hmode_le : ∀ k : ℤ, Real.exp S * ‖q k S‖ ≤ B_mode k := fun k => by
    by_cases hle0 : α k ≤ 0
    · rw [(hq_decay k).1 hle0 S hS0, norm_zero, mul_zero]
      exact add_nonneg (by split_ifs <;> positivity) (hBtail_nn k)
    · push Not at hle0
      have hform : Real.exp S * ‖q k S‖ =
          Real.exp S₀ * ‖q k S₀‖ * Real.exp ((1 - Real.sqrt (α k)) * (S - S₀)) := by
        rw [(hq_decay k).2 hle0 S hS0, norm_mul, Complex.norm_exp]
        simp only [Complex.neg_re, Complex.ofReal_re]
        calc Real.exp S * (‖q k S₀‖ * Real.exp (-(Real.sqrt (α k) * (S - S₀))))
            = ‖q k S₀‖ * (Real.exp S * Real.exp (-(Real.sqrt (α k) * (S - S₀)))) := by ring
          _ = ‖q k S₀‖ * Real.exp (S₀ + (1 - Real.sqrt (α k)) * (S - S₀)) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = Real.exp S₀ * ‖q k S₀‖ * Real.exp ((1 - Real.sqrt (α k)) * (S - S₀)) := by
              rw [Real.exp_add]; ring
      rw [hform]
      by_cases hle4 : α k ≤ 4
      · have hkm : k ∈ fs_slow := hmem_slow k hle0 hle4
        dsimp only [B_mode]; rw [if_pos hkm]
        refine le_trans ?_ (le_add_of_nonneg_right (hBtail_nn k))
        have hexp_le : Real.exp ((1 - Real.sqrt (α k)) * (S - S₀)) ≤ Real.exp (β * S) :=
          Real.exp_le_exp.mpr (by
            have h1 : 1 - Real.sqrt (α k) ≤ β := by dsimp only [β]; linarith [hγ_le_slow k hkm]
            have h2 : (1 - Real.sqrt (α k)) * (S - S₀) ≤ β * (S - S₀) :=
              mul_le_mul_of_nonneg_right h1 (by linarith)
            linarith [mul_nonneg hβ_nn hS₀])
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hqk0_le k) (Real.exp_pos S₀).le) hexp_le
          (by positivity) (by positivity)
      · push Not at hle4
        refine le_trans ?_ (le_add_of_nonneg_left (by
          split_ifs
          · exact mul_nonneg (mul_nonneg (Real.exp_pos S₀).le hM₀_nn) (Real.exp_pos _).le
          · exact le_rfl))
        dsimp only [B_tail]; rw [if_pos hle4]
        have hsq2 : 2 < Real.sqrt (α k) := by
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) hle4
        have hexp_le : Real.exp ((1 - Real.sqrt (α k)) * (S - S₀)) ≤
            Real.exp (-(Real.sqrt (α k) - 1)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hqk0_le k) (Real.exp_pos S₀).le) hexp_le
          (by positivity) (by positivity)
  have hfs_sum : Summable (fun k : ℤ =>
      if k ∈ fs_slow then Real.exp S₀ * M₀ * Real.exp (β * S) else 0) :=
    summable_of_ne_finset_zero (s := fs_slow) fun k hk => if_neg hk
  rw [ht_eq, norm_mul, Complex.norm_exp, Complex.ofReal_re]
  calc Real.exp S * ‖Q (S, τ₀)‖
      ≤ Real.exp S * ∑' k : ℤ, ‖q k S‖ := mul_le_mul_of_nonneg_left hsum_norm (Real.exp_pos S).le
    _ = ∑' k : ℤ, Real.exp S * ‖q k S‖ := tsum_mul_left.symm
    _ ≤ ∑' k : ℤ, B_mode k :=
        Summable.tsum_le_tsum hmode_le (hfour.1.mul_left _) (hfs_sum.add hBtail_sum)
    _ = K_slow * Real.exp (β * S) + ∑' k : ℤ, B_tail k := by
        rw [Summable.tsum_add hfs_sum hBtail_sum, tsum_eq_sum (s := fs_slow) fun k hk => if_neg hk]
        simp [K_slow, mul_assoc]
    _ ≤ K₁ * Real.exp (β * S) := by
        have h1 : (1 : ℝ) ≤ Real.exp (β * S) := Real.one_le_exp (mul_nonneg hβ_nn hS_nn)
        have h2 : (∑' k : ℤ, B_tail k) ≤ (∑' k : ℤ, B_tail k) * Real.exp (β * S) :=
          le_mul_of_one_le_right (tsum_nonneg hBtail_nn) h1
        dsimp only [K₁]; linarith

private lemma summable_inv_norm_cube_z2 :
    Summable (fun p : ℤ × ℤ =>
      if p = (0, 0) then (0 : ℝ) else (Real.sqrt (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 3))⁻¹) := by
  let g : ℤ → ℝ := fun k => if k = 0 then (1 : ℝ) else ((|(k : ℝ)|) ^ ((3 : ℝ) / 2))⁻¹
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; split_ifs <;> positivity
  have hg_sum : Summable g := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
      simpa [one_div] using Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_nonneg_of_le (fun n => hg_nn n) (fun n => ?_)
        (hnat.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable)
      by_cases hn : n = 0
      · subst hn; simp [g]
      · have hni : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
        simp [g, hn]
    · refine Summable.of_nonneg_of_le (fun n => hg_nn _) (fun n => ?_)
        (hnat.add (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable)
      by_cases hn : n = 0
      · subst hn; simp [g]
      · simp [g, hn]
  have hprod : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) :=
    Summable.mul_of_nonneg hg_sum hg_sum hg_nn hg_nn
  have hrpow32 : ∀ x : ℝ, 0 < x → x ^ ((3 : ℝ) / 2) = Real.sqrt (x ^ 3) := fun x hx => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]; norm_num
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun ⟨m, n⟩ => ?_) hprod
  by_cases hp : (m, n) = (0, 0)
  · rw [if_pos hp]; exact mul_nonneg (hg_nn _) (hg_nn _)
  · rw [if_neg hp]
    by_cases hm : m = 0
    · have hn : n ≠ 0 := fun hn => hp (Prod.ext hm hn)
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      simp only [g, hm, hn, ↓reduceIte, one_mul, hrpow32 _ (lt_of_lt_of_le zero_lt_one hn1),
        Int.cast_zero, zero_pow two_ne_zero, zero_add]
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
      rw [← sq_abs (n : ℝ)]
      have h3 : (1 : ℝ) ≤ |(n : ℝ)| ^ 3 := one_le_pow₀ hn1
      calc |(n : ℝ)| ^ 3 ≤ |(n : ℝ)| ^ 3 * |(n : ℝ)| ^ 3 := le_mul_of_one_le_right (by positivity) h3
        _ = (|(n : ℝ)| ^ 2) ^ 3 := by ring
    · by_cases hn : n = 0
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        simp only [g, hm, hn, ↓reduceIte, mul_one, hrpow32 _ (lt_of_lt_of_le zero_lt_one hm1),
          Int.cast_zero, zero_pow two_ne_zero, add_zero]
        refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
        rw [← sq_abs (m : ℝ)]
        have h3 : (1 : ℝ) ≤ |(m : ℝ)| ^ 3 := one_le_pow₀ hm1
        calc |(m : ℝ)| ^ 3 ≤ |(m : ℝ)| ^ 3 * |(m : ℝ)| ^ 3 := le_mul_of_one_le_right (by positivity) h3
          _ = (|(m : ℝ)| ^ 2) ^ 3 := by ring
      · have hm0 : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
        have hn0 : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
        simp only [g, hm, hn, ↓reduceIte, hrpow32 _ hm0, hrpow32 _ hn0, ← mul_inv,
          ← Real.sqrt_mul (pow_nonneg hm0.le 3)]
        refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
        have ham : 2 * (|(m : ℝ)| * |(n : ℝ)|) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by
          have := sq_nonneg (|(m : ℝ)| - |(n : ℝ)|)
          rw [← sq_abs (m : ℝ), ← sq_abs (n : ℝ)]; linarith
        calc |(m : ℝ)| ^ 3 * |(n : ℝ)| ^ 3
            ≤ 8 * (|(m : ℝ)| ^ 3 * |(n : ℝ)| ^ 3) := by linarith [mul_pos (pow_pos hm0 3) (pow_pos hn0 3)]
          _ = (2 * (|(m : ℝ)| * |(n : ℝ)|)) ^ 3 := by ring
          _ ≤ ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) ham 3

private lemma log_cone_jac_det {L : ℝ} (hL : 0 < L) (p : ℝ × ℝ) :
    let J1 : (ℝ × ℝ) →L[ℝ] ℝ :=
      Real.exp (p.1 + L * p.2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + L • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let J2 : (ℝ × ℝ) →L[ℝ] ℝ :=
      Real.exp (p.1 - L * p.2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ - L • ContinuousLinearMap.snd ℝ ℝ ℝ)
    |(J1.prod J2).det| = 2 * L * Real.exp (2 * p.1) := by
  intro J1 J2
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.prod (Module.Basis.singleton (Fin 1) ℝ) (Module.Basis.singleton (Fin 1) ℝ)
      |>.reindex (finSumFinEquiv.trans (Equiv.cast (by rfl)))
  have hb0 : b 0 = (1, 0) := by
    have h0 : (@finSumFinEquiv 1 1).symm 0 = Sum.inl 0 :=
      (@finSumFinEquiv 1 1).symm_apply_apply (Sum.inl 0)
    simp [b, h0, Module.Basis.prod_apply]
  have hb1 : b 1 = (0, 1) := by
    have h1 : (@finSumFinEquiv 1 1).symm 1 = Sum.inr 0 :=
      (@finSumFinEquiv 1 1).symm_apply_apply (Sum.inr 0)
    simp [b, h1, Module.Basis.prod_apply]
  have hrep : ∀ v : ℝ × ℝ, (b.repr v) 0 = v.1 ∧ (b.repr v) 1 = v.2 := fun v => by
    have hv : v = v.1 • b 0 + v.2 • b 1 := by rw [hb0, hb1]; ext <;> simp
    constructor <;> (conv_lhs => rw [hv]; simp [map_add, map_smul, Finsupp.single_apply])
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hb0, hb1, ContinuousLinearMap.coe_coe]
  rw [(hrep _).1, (hrep _).2, (hrep _).1, (hrep _).2]
  have j10 : (J1.prod J2 (1, 0)).1 = Real.exp (p.1 + L * p.2) := by simp [J1]
  have j11 : (J1.prod J2 (0, 1)).2 = -(L * Real.exp (p.1 - L * p.2)) := by simp [J2]; ring
  have j01 : (J1.prod J2 (0, 1)).1 = L * Real.exp (p.1 + L * p.2) := by simp [J1]; ring
  have j10b : (J1.prod J2 (1, 0)).2 = Real.exp (p.1 - L * p.2) := by simp [J2]
  rw [j10, j11, j01, j10b]
  have hexp : Real.exp (p.1 + L * p.2) * Real.exp (p.1 - L * p.2) = Real.exp (2 * p.1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show Real.exp (p.1 + L * p.2) * -(L * Real.exp (p.1 - L * p.2)) -
      L * Real.exp (p.1 + L * p.2) * Real.exp (p.1 - L * p.2) =
    -(2 * L * Real.exp (2 * p.1)) by linear_combination -2 * L * hexp,
    abs_neg, abs_of_pos (by positivity)]

private lemma log_cone_img_sub {u₀ R : ℝ} (hu₀ : 1 < u₀) :
    let L : ℝ := Real.log u₀
    let S₀ : ℝ := Real.log 2 / 2
    (fun p : ℝ × ℝ => (Real.exp (p.1 + L * p.2), Real.exp (p.1 - L * p.2))) ''
      (Set.Ioo S₀ R ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
    {y : ℝ × ℝ | 0 < y.1 ∧ 0 < y.2 ∧ 1 ≤ y.1 / y.2 ∧ y.1 / y.2 ≤ u₀ ^ 2 ∧ 2 ≤ y.1 * y.2} := by
  intro L S₀
  have hL : 0 < L := Real.log_pos hu₀
  rintro _ ⟨⟨S, τ⟩, ⟨hS, hτ⟩, rfl⟩
  refine ⟨Real.exp_pos _, Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [← Real.exp_sub, show (S + L * τ) - (S - L * τ) = 2 * (L * τ) by ring]
    exact Real.one_le_exp (mul_nonneg zero_le_two (mul_pos hL hτ.1).le)
  · rw [← Real.exp_sub, show (S + L * τ) - (S - L * τ) = 2 * (L * τ) by ring,
      show u₀ ^ 2 = Real.exp (2 * L) by
        dsimp only [L]
        rw [show (2 : ℝ) * Real.log u₀ = ((2 : ℕ) : ℝ) * Real.log u₀ by norm_num,
          Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hu₀)]]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hL.le hτ.2.le)) zero_le_two)
  · have h2e : (2 : ℝ) = Real.exp (2 * S₀) := by
      dsimp only [S₀]
      rw [show (2 : ℝ) * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log zero_lt_two]
    calc (2 : ℝ) = Real.exp (2 * S₀) := h2e
      _ ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS.1.le zero_le_two)
      _ = Real.exp (S + L * τ) * Real.exp (S - L * τ) := by
          rw [← Real.exp_add]; congr 1; ring

private lemma integrableOn_Ici_of_Ioo_bound {g : ℝ → ℝ} (hgc : Continuous g)
    (hgnn : ∀ x, 0 ≤ g x) {S₀ C : ℝ}
    (hbd : ∀ N : ℕ, ∫⁻ S in Set.Ioo S₀ (S₀ + (N : ℝ) + 1),
      ENNReal.ofReal (g S) ∂volume ≤ ENNReal.ofReal C) :
    IntegrableOn g (Set.Ici S₀) volume := by
  have hlt : ∫⁻ S in Set.Ioi S₀, ENNReal.ofReal (g S) ∂volume < ⊤ := by
    let fn : ℕ → ℝ → ℝ≥0∞ := fun N =>
      (Set.Ioo S₀ (S₀ + (N : ℝ) + 1)).indicator fun S => ENNReal.ofReal (g S)
    have hmono : Monotone fn := fun a b hab => Set.indicator_le_indicator_of_subset
      (Set.Ioo_subset_Ioo_right (by have : (a : ℝ) ≤ b := Nat.cast_le.mpr hab; linarith))
      (fun _ => bot_le)
    have hsup : (fun S => ⨆ N : ℕ, fn N S) =
        (Set.Ioi S₀).indicator (fun S => ENNReal.ofReal (g S)) := funext fun S => by
      by_cases hS : S ∈ Set.Ioi S₀
      · rw [Set.indicator_of_mem hS]
        refine le_antisymm (iSup_le fun N => by
          dsimp only [fn]
          by_cases hN : S ∈ Set.Ioo S₀ (S₀ + (N : ℝ) + 1)
          · rw [Set.indicator_of_mem hN]
          · rw [Set.indicator_of_notMem hN]; exact bot_le) ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (S - S₀)
        have hm : S ∈ Set.Ioo S₀ (S₀ + (N : ℝ) + 1) := ⟨hS, by linarith⟩
        exact le_iSup_of_le N (by dsimp only [fn]; rw [Set.indicator_of_mem hm])
      · rw [Set.indicator_of_notMem hS]
        have h0 : ∀ N : ℕ, fn N S = 0 := fun N =>
          Set.indicator_of_notMem (fun h => hS h.1) _
        simp_rw [h0]; exact ciSup_const
    rw [← lintegral_indicator measurableSet_Ioi, ← hsup,
      lintegral_iSup (f := fn) (fun N => (ENNReal.measurable_ofReal.comp hgc.measurable).indicator
        measurableSet_Ioo) hmono]
    exact lt_of_le_of_lt (iSup_le fun N => by
      dsimp only [fn]; rw [lintegral_indicator measurableSet_Ioo]; exact hbd N)
      ENNReal.ofReal_lt_top
  have hIoi : IntegrableOn g (Set.Ioi S₀) volume :=
    ⟨hgc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgnn)).mpr hlt⟩
  exact hIoi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm

private lemma const_term_mode_l2 {v₁ v₂ : ℝ × ℝ} (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {u₀ B₀ E₂ : ℝ} (hu₀ : 1 < u₀) (_ : 0 < B₀)
    (hB₀_def : B₀ = Real.exp 2 * u₀ ^ 2) (_ : 0 ≤ E₂)
    {F : ℂ × ℂ → ℂ} (hF_cd : ContDiffOn ℝ ∞ F OMA.S_mo_259311.H2)
    {ΦF : ℂ × ℂ → ℝ≥0∞} (hΦFm : Measurable ΦF)
    (hE₂_ΦF : ∫⁻ w in siegelBox v₁ v₂ B₀⁻¹ B₀ 2, ΦF w ∂OMA.S_mo_259311.hypMeasureH2 =
      ENNReal.ofReal E₂)
    (avg_le_lintegral : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → 0 < y₂ →
      ENNReal.ofReal (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        ‖F ((((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I,
            ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I))‖ ^ 2) ≤
        ∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ΦF ((((s.1 * v₁.1 + s.2 * v₂.1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I,
              ((s.1 * v₁.2 + s.2 * v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I)) ∂(volume.prod volume))
    {h₀ : ℝ × ℝ → ℂ} (hh₀_cd : ContDiff ℝ 4 h₀)
    (hh₀_def : ∀ t : ℝ × ℝ, h₀ t = ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
      F ((((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (Real.exp t.1 : ℂ) * Complex.I,
          ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (Real.exp t.2 : ℂ) * Complex.I)))
    (k : ℤ) :
    let L := Real.log u₀
    let S₀ := Real.log 2 / 2
    IntegrableOn (fun S : ℝ => ‖Complex.exp (-(S : ℂ)) *
      ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))‖ ^ 2)
      (Set.Ici S₀) volume := by
  intro L S₀
  have hu₀_pos : 0 < u₀ := lt_trans zero_lt_one hu₀
  have hL : 0 < L := Real.log_pos hu₀
  let Δ : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  let T_thick : Set (ℂ × ℂ) := siegelBox v₁ v₂ B₀⁻¹ B₀ 2
  have hTm : MeasurableSet T_thick := measurableSet_siegelBox hΔ _ _ _
  have hB₀_ge1 : 1 ≤ B₀ := by
    rw [hB₀_def]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hu₀.le)
  let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ y₁ y₂ =>
    (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I,
     ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I)
  have hmkH : ∀ s₁ s₂ a b : ℝ, mkZ s₁ s₂ (Real.exp a) (Real.exp b) ∈ OMA.S_mo_259311.H2 :=
    fun s₁ s₂ a b =>
      ⟨by simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
            add_zero, zero_add]; exact Real.exp_pos a,
       by simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
            add_zero, zero_add]; exact Real.exp_pos b⟩
  let gk : ℝ → ℝ := fun S => ‖Complex.exp (-(S : ℂ)) *
    ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))‖ ^ 2
  have hgkc : Continuous gk := by
    have hc1 : Continuous (fun p : ℝ × ℝ => h₀ (p.1 + L * p.2, p.1 - L * p.2) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (p.2 : ℂ)))) :=
      (hh₀_cd.continuous.comp ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk
        (continuous_fst.sub (continuous_const.mul continuous_snd)))).mul (by fun_prop)
    have hc2 : Continuous (fun S : ℝ => ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun S τ => h₀ (S + L * τ, S - L * τ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))) hc1 0 1
    exact ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul hc2).norm.pow 2
  let AF : ℝ × ℝ → ℝ := fun y => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ‖F (mkZ s₁ s₂ y.1 y.2)‖ ^ 2
  have hgk_le : ∀ S : ℝ, gk S ≤
      Real.exp (-2 * S) * ∫ τ in (0 : ℝ)..1, AF (Real.exp (S + L * τ), Real.exp (S - L * τ)) :=
    fun S => by
      dsimp only [gk]
      rw [norm_mul, mul_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -S = -2 * S by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h1 := norm_sq_integral_unit_le (g := fun τ => h₀ (S + L * τ, S - L * τ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ))))
        ((hh₀_cd.continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_const.sub (continuous_const.mul continuous_id)))).mul (by fun_prop))
      have hAFc : Continuous (fun τ : ℝ => AF (Real.exp (S + L * τ), Real.exp (S - L * τ))) := by
        let K0 : (ℝ × ℝ) × ℝ → ℝ := fun q =>
          ‖F (mkZ q.1.2 q.2 (Real.exp (S + L * q.1.1)) (Real.exp (S - L * q.1.1)))‖ ^ 2
        have hqZ : Continuous (fun q : (ℝ × ℝ) × ℝ =>
            mkZ q.1.2 q.2 (Real.exp (S + L * q.1.1)) (Real.exp (S - L * q.1.1))) := by
          dsimp only [mkZ]; fun_prop
        have hc0 : Continuous K0 :=
          (hF_cd.continuousOn.comp_continuous hqZ
            fun q => hmkH q.1.2 q.2 (S + L * q.1.1) (S - L * q.1.1)).norm.pow 2
        have hc1 : Continuous (fun p : ℝ × ℝ => ∫ s₂ in (0 : ℝ)..1, K0 (p, s₂)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun p s₂ => K0 (p, s₂)) hc0 0 1
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun τ s₁ => ∫ s₂ in (0 : ℝ)..1, K0 ((τ, s₁), s₂)) hc1 0 1
      refine h1.trans (intervalIntegral.integral_mono_on zero_le_one
        ((((hh₀_cd.continuous.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          (continuous_const.sub (continuous_const.mul continuous_id)))).mul
          (by fun_prop)).norm.pow 2).intervalIntegrable 0 1)
        (hAFc.intervalIntegrable 0 1) fun τ _ => ?_)
      have he1 : ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ : ℂ)))‖ = 1 := by
        rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (τ : ℂ)) =
          ((-(2 * Real.pi * (k : ℝ) * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he1, mul_one, hh₀_def (S + L * τ, S - L * τ)]
      exact norm_sq_integral_torus_le
        (hF_cd.continuousOn.comp_continuous (by dsimp only [mkZ]; fun_prop)
          fun s => hmkH s.1 s.2 (S + L * τ) (S - L * τ))
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (Real.exp (p.1 + L * p.2), Real.exp (p.1 - L * p.2))
  let Ω₀ : Set (ℝ × ℝ) := {y | 0 < y.1 ∧ 0 < y.2 ∧ 1 ≤ y.1 / y.2 ∧ y.1 / y.2 ≤ u₀ ^ 2 ∧
    2 ≤ y.1 * y.2}
  have hΩ₀m : MeasurableSet Ω₀ :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le measurable_const (measurable_fst.div measurable_snd)).inter
          ((measurableSet_le (measurable_fst.div measurable_snd) measurable_const).inter
            (measurableSet_le measurable_const (measurable_fst.mul measurable_snd)))))
  have hΩ₀_int : ∫⁻ y in Ω₀,
      ENNReal.ofReal (AF y * ((y.1 ^ 2)⁻¹ * (y.2 ^ 2)⁻¹)) ∂(volume.prod volume) ≤
      ENNReal.ofReal (|Δ|⁻¹ * E₂) := by
    have h1 := torus_y_lintegral_le_hyp hΔ hTm hΩ₀m (fun y hy => ⟨hy.1, hy.2.1⟩)
      (fun s₁ hs₁ s₂ hs₂ y hy => ⟨⟨by simp [hy.1], by simp [hy.2.1]⟩,
        ⟨s₁, hs₁, s₂, hs₂, by simp, by simp⟩,
        by simp; exact (inv_le_one_of_one_le₀ hB₀_ge1).trans hy.2.2.1,
        (by simp; rw [hB₀_def]; exact hy.2.2.2.1.trans (le_mul_of_one_le_left (sq_nonneg u₀) (Real.one_le_exp (by norm_num)))),
        by simp; exact hy.2.2.2.2⟩) hΦFm
    rw [hE₂_ΦF, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg Δ))] at h1
    refine le_trans (setLIntegral_mono' hΩ₀m fun y hy => ?_) h1
    rw [ENNReal.ofReal_mul (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)]
    exact mul_le_mul_left (avg_le_lintegral hy.1 hy.2.1) _
  have hbound_N : ∀ N : ℕ, ∫⁻ S in Set.Ioo S₀ (S₀ + (N : ℝ) + 1),
      ENNReal.ofReal (gk S) ∂volume ≤ ENNReal.ofReal ((2 * L)⁻¹ * (|Δ|⁻¹ * E₂)) := fun N => by
    let R := S₀ + (N : ℝ) + 1
    have hSR : S₀ < R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) N]
    let rect : Set (ℝ × ℝ) := Set.Ioo S₀ R ×ˢ Set.Ioo (0 : ℝ) 1
    have hrm : MeasurableSet rect := measurableSet_Ioo.prod measurableSet_Ioo
    have hinj : Set.InjOn Ψ rect := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ he => by
      have e1 := Real.exp_injective (congrArg Prod.fst he)
      have e2 := Real.exp_injective (congrArg Prod.snd he)
      dsimp only at e1 e2
      have ha : a₁ = a₂ := by linarith
      have hb : L * b₁ = L * b₂ := by linarith
      exact Prod.ext ha (mul_left_cancel₀ hL.ne' hb)
    let JΨ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
      (Real.exp (p.1 + L * p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        L • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (Real.exp (p.1 - L * p.2) • (ContinuousLinearMap.fst ℝ ℝ ℝ -
        L • ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hJΨ : ∀ p ∈ rect, HasFDerivWithinAt Ψ (JΨ p) rect p := fun p _ => by
      have l1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + L * q.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ + L • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul L)
      have l2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 - L * q.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ - L • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul L)
      exact (((Real.hasDerivAt_exp _).comp_hasFDerivAt p l1).prodMk
        ((Real.hasDerivAt_exp _).comp_hasFDerivAt p l2)).hasFDerivWithinAt
    have hdetJ : ∀ p ∈ rect, |(JΨ p).det| = 2 * L * Real.exp (2 * p.1) :=
      fun p _ => log_cone_jac_det hL p
    let gY : ℝ × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (AF y * ((y.1 ^ 2)⁻¹ * (y.2 ^ 2)⁻¹))
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hrm
      hJΨ hinj gY
    have hint_eq : ∀ p ∈ rect,
        ENNReal.ofReal |(JΨ p).det| * gY (Ψ p) =
          ENNReal.ofReal (2 * L) * ENNReal.ofReal (Real.exp (-2 * p.1) * AF (Ψ p)) := fun p hp => by
      have hAF_nn : 0 ≤ AF (Ψ p) := intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      rw [hdetJ p hp]; dsimp only [gY, Ψ]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsq : (Real.exp (p.1 + L * p.2) ^ 2)⁻¹ * (Real.exp (p.1 - L * p.2) ^ 2)⁻¹ =
          Real.exp (-4 * p.1) := by
        rw [← mul_inv, ← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [hsq]
      have he : Real.exp (2 * p.1) * Real.exp (-4 * p.1) = Real.exp (-2 * p.1) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination AF (Real.exp (p.1 + L * p.2), Real.exp (p.1 - L * p.2)) * 2 * L * he
    have hAFΨ_c : Continuous (fun p : ℝ × ℝ => AF (Ψ p)) := by
      have hqZ2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
          mkZ q.1.2 q.2 (Ψ q.1.1).1 (Ψ q.1.1).2) := by dsimp only [mkZ, Ψ]; fun_prop
      have hc_in : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
          ‖F (mkZ q.1.2 q.2 (Ψ q.1.1).1 (Ψ q.1.1).2)‖ ^ 2) :=
        (hF_cd.continuousOn.comp_continuous hqZ2
          fun q => hmkH q.1.2 q.2 (q.1.1.1 + L * q.1.1.2) (q.1.1.1 - L * q.1.1.2)).norm.pow 2
      have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          ∫ s₂ in (0 : ℝ)..1, ‖F (mkZ p.2 s₂ (Ψ p.1).1 (Ψ p.1).2)‖ ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : (ℝ × ℝ) × ℝ) (s₂ : ℝ) => ‖F (mkZ p.2 s₂ (Ψ p.1).1 (Ψ p.1).2)‖ ^ 2)
          hc_in 0 1
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun p s₁ => ∫ s₂ in (0 : ℝ)..1, ‖F (mkZ s₁ s₂ (Ψ p).1 (Ψ p).2)‖ ^ 2) hc1 0 1
    have hlhs : ENNReal.ofReal (2 * L) *
        ∫⁻ S in Set.Ioo S₀ R, ENNReal.ofReal (gk S) ∂volume ≤
        ∫⁻ p in rect, ENNReal.ofReal |(JΨ p).det| * gY (Ψ p) ∂(volume.prod volume) := by
      have hm_in : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1) * AF (Ψ p))) :=
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hAFΨ_c).measurable
      rw [setLIntegral_congr_fun hrm hint_eq, lintegral_const_mul (ENNReal.ofReal (2 * L)) hm_in]
      refine mul_le_mul_right ?_ _
      have hpr : ∫⁻ a in rect, ENNReal.ofReal (Real.exp (-2 * a.1) * AF (Ψ a))
            ∂(volume.prod volume) =
          ∫⁻ S in Set.Ioo S₀ R, ∫⁻ τ in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.exp (-2 * S) * AF (Ψ (S, τ))) ∂volume ∂volume := by
        rw [show (volume.prod volume : Measure (ℝ × ℝ)).restrict rect =
              (volume.restrict (Set.Ioo S₀ R)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) from
              (Measure.prod_restrict (Set.Ioo S₀ R) (Set.Ioo (0 : ℝ) 1)).symm]
        exact lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-2 * p.1) * AF (Ψ p)))
          hm_in.aemeasurable
      rw [hpr]
      refine setLIntegral_mono' measurableSet_Ioo fun S _ => ?_
      have hci : IntegrableOn (fun τ => AF (Ψ (S, τ))) (Set.Ioo (0 : ℝ) 1) volume :=
        ((hAFΨ_c.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      have heq_in : ∫⁻ τ in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-2 * S) * AF (Ψ (S, τ))) ∂volume =
          ENNReal.ofReal (Real.exp (-2 * S) * ∫ τ in (0 : ℝ)..1, AF (Ψ (S, τ))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hci.const_mul _)
            (ae_of_all _ fun τ => mul_nonneg (Real.exp_pos _).le
              (intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
                intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)),
          integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one]
      rw [heq_in]; exact ENNReal.ofReal_le_ofReal (hgk_le S)
    have himg_sub : Ψ '' rect ⊆ Ω₀ := log_cone_img_sub hu₀
    have htot : ENNReal.ofReal (2 * L) *
        ∫⁻ S in Set.Ioo S₀ R, ENNReal.ofReal (gk S) ∂volume ≤
        ENNReal.ofReal (|Δ|⁻¹ * E₂) :=
      hlhs.trans (hjac.symm.le.trans ((lintegral_mono_set himg_sub).trans hΩ₀_int))
    calc ∫⁻ S in Set.Ioo S₀ R, ENNReal.ofReal (gk S) ∂volume
        = ENNReal.ofReal ((2 * L)⁻¹) * (ENNReal.ofReal (2 * L) *
            ∫⁻ S in Set.Ioo S₀ R, ENNReal.ofReal (gk S) ∂volume) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((2 * L)⁻¹) * ENNReal.ofReal (|Δ|⁻¹ * E₂) := mul_le_mul_right htot _
      _ = ENNReal.ofReal ((2 * L)⁻¹ * (|Δ|⁻¹ * E₂)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  exact integrableOn_Ici_of_Ioo_bound hgkc (fun _ => sq_nonneg _) hbound_N

private lemma exp_half_shift_pde {hp : ℝ × ℝ → ℂ} (hhp_cd : ContDiff ℝ 4 hp)
    {ξ₁ ξ₂ lam : ℝ}
    (hhp_pde : ∀ t : ℝ × ℝ,
      (deriv (fun r => deriv (fun r' => hp (r', t.2)) r) t.1 - deriv (fun r => hp (r, t.2)) t.1) +
      (deriv (fun r => deriv (fun r' => hp (t.1, r')) r) t.2 - deriv (fun r => hp (t.1, r)) t.2) =
      (((4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) -
        lam : ℝ) : ℂ)) * hp t)
    (t : ℝ × ℝ) :
    let wp : ℝ × ℝ → ℂ := fun q => Complex.exp (-(((q.1 + q.2) / 2 : ℝ) : ℂ)) * hp q
    deriv (fun r => deriv (fun r' => wp (r', t.2)) r) t.1 +
      deriv (fun r => deriv (fun r' => wp (t.1, r')) r) t.2 =
      (((4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) +
        1 / 2 - lam : ℝ) : ℂ)) * wp t := by
  intro wp
  let V : ℝ × ℝ → ℝ := fun q =>
    4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * q.1) + ξ₂ ^ 2 * Real.exp (2 * q.2)) + 1 / 2 - lam
  have exp_shift : ∀ (φ : ℝ → ℂ) (c r₀ : ℝ), ContDiff ℝ 2 φ →
      deriv (fun r => deriv (fun r' =>
        Complex.exp (-(((r' + c) / 2 : ℝ) : ℂ)) * φ r') r) r₀ =
      Complex.exp (-(((r₀ + c) / 2 : ℝ) : ℂ)) *
        (deriv (deriv φ) r₀ - deriv φ r₀ + (1 / 4 : ℂ) * φ r₀) := by
    intro φ c r₀ hφ
    let em : ℝ → ℂ := fun r => Complex.exp (-(((r + c) / 2 : ℝ) : ℂ))
    have hemd : ∀ r, HasDerivAt em (-(1 / 2 : ℂ) * em r) r := fun r => by
      have hl : HasDerivAt (fun u : ℝ => -(((u + c) / 2 : ℝ) : ℂ)) (-(1 / 2 : ℂ)) r :=
        ((((hasDerivAt_id r).add_const c).div_const 2).ofReal_comp.neg).congr_deriv
          (by push_cast; ring)
      exact hl.cexp.congr_deriv (by dsimp only [em]; ring)
    have hd1 : ∀ r, HasDerivAt (fun r' => em r' * φ r')
        (em r * (deriv φ r - (1 / 2 : ℂ) * φ r)) r := fun r =>
      ((hemd r).mul (hφ.differentiable (by norm_num) r).hasDerivAt).congr_deriv (by ring)
    have hdd : HasDerivAt (fun r => deriv φ r - (1 / 2 : ℂ) * φ r)
        (deriv (deriv φ) r₀ - (1 / 2 : ℂ) * deriv φ r₀) r₀ :=
      ((Mo259311PDE.contDiff_one_deriv hφ).differentiable (one_ne_zero : (1 : ℕ∞ω) ≠ 0) r₀).hasDerivAt.sub
        (((hφ.differentiable (by norm_num) r₀).hasDerivAt).const_mul _)
    have hmd : HasDerivAt (fun r : ℝ => em r * (deriv φ r - (1 / 2 : ℂ) * φ r))
        (-(1 / 2 : ℂ) * em r₀ * (deriv φ r₀ - (1 / 2 : ℂ) * φ r₀) +
          em r₀ * (deriv (deriv φ) r₀ - (1 / 2 : ℂ) * deriv φ r₀)) r₀ :=
      (hemd r₀).mul hdd
    rw [show (fun r => deriv (fun r' => em r' * φ r') r) =
        fun r => em r * (deriv φ r - (1 / 2 : ℂ) * φ r) from funext fun r => (hd1 r).deriv,
      hmd.deriv]
    ring
  have h1 := exp_shift (fun r => hp (r, t.2)) t.2 t.1
    ((hhp_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const))
  have h2 := exp_shift (fun r => hp (t.1, r)) t.1 t.2
    ((hhp_cd.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id))
  rw [show (t.2 + t.1) / 2 = (t.1 + t.2) / 2 by ring] at h2
  have h2' : deriv (fun r => deriv (fun r' => wp (t.1, r')) r) t.2 =
      Complex.exp (-(((t.1 + t.2) / 2 : ℝ) : ℂ)) *
        (deriv (fun r => deriv (fun r' => hp (t.1, r')) r) t.2 -
         deriv (fun r => hp (t.1, r)) t.2 + (1 / 4 : ℂ) * hp t) := by
    have hfn : ∀ r', wp (t.1, r') =
        Complex.exp (-(((r' + t.1) / 2 : ℝ) : ℂ)) * hp (t.1, r') := fun r' => by
      dsimp only [wp]; rw [add_comm t.1 r']
    simpa only [hfn] using h2
  have hp0 : (deriv (fun r => deriv (fun r' => hp (r', t.2)) r) t.1 -
        deriv (fun r => hp (r, t.2)) t.1) +
      (deriv (fun r => deriv (fun r' => hp (t.1, r')) r) t.2 -
        deriv (fun r => hp (t.1, r)) t.2) =
      (((4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) -
        lam : ℝ) : ℂ)) * hp t := hhp_pde t
  change deriv (fun r => deriv (fun r' =>
      Complex.exp (-(((r' + t.2) / 2 : ℝ) : ℂ)) * hp (r', t.2)) r) t.1 + _ = _
  rw [h1, h2']; set ex : ℂ := Complex.exp (-(((t.1 + t.2) / 2 : ℝ) : ℂ))
  have hwp_t : wp t = ex * hp t := rfl
  rw [hwp_t]; push_cast at hp0 ⊢
  linear_combination ex * hp0

private lemma osc_disk_l2_le {v₁ v₂ : ℝ × ℝ} (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {u₀ B₀ E₂ y₁ y₂ Y₁ : ℝ} (hu₀ : 1 < u₀) (_ : 0 < B₀)
    (hB₀_def : B₀ = Real.exp 2 * u₀ ^ 2) (hE₂_nn : 0 ≤ E₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hrat1 : 1 ≤ y₁ / y₂) (hrat2 : y₁ / y₂ ≤ u₀ ^ 2)
    (hprod : Y₁ ≤ y₁ * y₂) (hY₁_ge2e2 : 2 * Real.exp 2 ≤ Y₁)
    {F : ℂ × ℂ → ℂ} (hF_cd : ContDiffOn ℝ ∞ F OMA.S_mo_259311.H2)
    {ΦF : ℂ × ℂ → ℝ≥0∞} (hΦFm : Measurable ΦF)
    (hE₂_ΦF : ∫⁻ w in siegelBox v₁ v₂ B₀⁻¹ B₀ 2, ΦF w ∂OMA.S_mo_259311.hypMeasureH2 =
      ENNReal.ofReal E₂)
    (avg_le_lintegral : ∀ {a b : ℝ}, 0 < a → 0 < b →
      ENNReal.ofReal (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        ‖F ((((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I,
            ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (b : ℂ) * Complex.I))‖ ^ 2) ≤
        ∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ΦF ((((s.1 * v₁.1 + s.2 * v₂.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I,
              ((s.1 * v₁.2 + s.2 * v₂.2 : ℝ) : ℂ) + (b : ℂ) * Complex.I)) ∂(volume.prod volume))
    {wp : ℝ × ℝ → ℂ} (hwp_cd : ContDiff ℝ 3 wp) (m n : ℤ)
    (hwp_def : ∀ q : ℝ × ℝ, wp q = Complex.exp (-(((q.1 + q.2) / 2 : ℝ) : ℂ)) *
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        F ((((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (Real.exp q.1 : ℂ) * Complex.I,
            ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (Real.exp q.2 : ℂ) * Complex.I)) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ)))))
    {t₀ : ℝ × ℝ} (ht₀_def : t₀ = (Real.log y₁, Real.log y₂)) :
    ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      ‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2 ≤ |v₁.1 * v₂.2 - v₁.2 * v₂.1|⁻¹ * E₂ := by
  have hu₀_pos : 0 < u₀ := lt_trans zero_lt_one hu₀
  have hB₀_ge1 : 1 ≤ B₀ := by
    rw [hB₀_def]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ hu₀.le)
  let Δ : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  let T_thick : Set (ℂ × ℂ) := siegelBox v₁ v₂ B₀⁻¹ B₀ 2
  have hTm : MeasurableSet T_thick := measurableSet_siegelBox hΔ _ _ _
  let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ a b =>
    (((s₁ * v₁.1 + s₂ * v₂.1 : ℝ) : ℂ) + (a : ℂ) * Complex.I,
     ((s₁ * v₁.2 + s₂ * v₂.2 : ℝ) : ℂ) + (b : ℂ) * Complex.I)
  let E : ℝ → ℝ → ℂ := fun s₁ s₂ =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))
  let hp : ℝ × ℝ → ℂ := fun t => ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
    F (mkZ s₁ s₂ (Real.exp t.1) (Real.exp t.2)) * E s₁ s₂
  let sq1 : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1
  have hsq1m : MeasurableSet sq1 := measurableSet_Ioo.prod measurableSet_Ioo
  let Φe : ℝ × ℝ → ℝ × ℝ := fun s => (Real.exp (t₀.1 + s.1), Real.exp (t₀.2 + s.2))
  have hinj : Set.InjOn Φe sq1 := fun a _ b _ he =>
    Prod.ext (add_left_cancel (Real.exp_injective (congrArg Prod.fst he)))
      (add_left_cancel (Real.exp_injective (congrArg Prod.snd he)))
  let JΦ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s =>
    (Real.exp (t₀.1 + s.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Real.exp (t₀.2 + s.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJΦ : ∀ s ∈ sq1, HasFDerivWithinAt Φe (JΦ s) sq1 s := fun s _ => by
    have l1 : HasFDerivAt (fun x : ℝ × ℝ => t₀.1 + x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) s :=
      ((hasFDerivAt_const t₀.1 s).add (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (zero_add _)
    have l2 : HasFDerivAt (fun x : ℝ × ℝ => t₀.2 + x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) s :=
      ((hasFDerivAt_const t₀.2 s).add (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (zero_add _)
    have h1 := (Real.hasDerivAt_exp (t₀.1 + s.1)).comp_hasFDerivAt s l1
    have h2 := (Real.hasDerivAt_exp (t₀.2 + s.2)).comp_hasFDerivAt s l2
    exact (h1.prodMk h2).hasFDerivWithinAt
  have hdetJ : ∀ s ∈ sq1, |(JΦ s).det| = Real.exp (t₀.1 + s.1) * Real.exp (t₀.2 + s.2) :=
    fun s _ => by
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
        Module.Basis.ofEquivFun
          { toFun := fun x i => if i = 0 then x.1 else x.2
            invFun := fun f => (f 0, f 1)
            left_inv := fun _ => by simp
            right_inv := fun f => by ext i; fin_cases i <;> simp
            map_add' := fun _ _ => by ext i; fin_cases i <;> simp
            map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
      change |LinearMap.det (JΦ s).toLinearMap| = _
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have hb0 : b 0 = (1, 0) := by simp [b, Module.Basis.coe_ofEquivFun]
      have hb1 : b 1 = (0, 1) := by simp [b, Module.Basis.coe_ofEquivFun]
      have hv : LinearMap.toMatrix b b (JΦ s).toLinearMap 0 0 *
            LinearMap.toMatrix b b (JΦ s).toLinearMap 1 1 -
          LinearMap.toMatrix b b (JΦ s).toLinearMap 0 1 *
            LinearMap.toMatrix b b (JΦ s).toLinearMap 1 0 =
          Real.exp (t₀.1 + s.1) * Real.exp (t₀.2 + s.2) := by
        simp only [LinearMap.toMatrix_apply, hb0, hb1, ContinuousLinearMap.coe_coe]
        have e00 : (b.repr (JΦ s (1, 0))) 0 = Real.exp (t₀.1 + s.1) := by simp [b, JΦ]
        have e11 : (b.repr (JΦ s (0, 1))) 1 = Real.exp (t₀.2 + s.2) := by simp [b, JΦ]
        have e01 : (b.repr (JΦ s (0, 1))) 0 = 0 := by simp [b, JΦ]
        have e10 : (b.repr (JΦ s (1, 0))) 1 = 0 := by simp [b, JΦ]
        rw [e00, e11, e01, e10, mul_zero, sub_zero]
      rw [hv, abs_of_pos (by positivity)]
  let Ωs : Set (ℝ × ℝ) := Φe '' sq1
  have hΩsm : MeasurableSet Ωs := by
    have : Ωs = Set.Ioo (y₁ * Real.exp (-1)) (y₁ * Real.exp 1) ×ˢ
        Set.Ioo (y₂ * Real.exp (-1)) (y₂ * Real.exp 1) := by
      ext ⟨u₁, u₂⟩; constructor
      · rintro ⟨⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, heq⟩
        rw [← heq]
        simp only [Φe, ht₀_def, Real.exp_add, Real.exp_log hy₁, Real.exp_log hy₂]
        exact ⟨⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs₁.1) hy₁,
                mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs₁.2) hy₁⟩,
               ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs₂.1) hy₂,
                mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs₂.2) hy₂⟩⟩
      · rintro ⟨hu₁, hu₂⟩
        have hu1p : 0 < u₁ := lt_trans (by positivity) hu₁.1
        have hu2p : 0 < u₂ := lt_trans (by positivity) hu₂.1
        refine ⟨(Real.log (u₁ / y₁), Real.log (u₂ / y₂)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
        · rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _)
            ((lt_div_iff₀ hy₁).mpr (by linarith [hu₁.1]))
        · rw [← Real.log_exp 1]; exact Real.log_lt_log (div_pos hu1p hy₁)
            ((div_lt_iff₀ hy₁).mpr (by linarith [hu₁.2]))
        · rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _)
            ((lt_div_iff₀ hy₂).mpr (by linarith [hu₂.1]))
        · rw [← Real.log_exp 1]; exact Real.log_lt_log (div_pos hu2p hy₂)
            ((div_lt_iff₀ hy₂).mpr (by linarith [hu₂.2]))
        · apply Prod.ext
          · simp only [Φe, ht₀_def, Real.exp_add, Real.exp_log hy₁,
              Real.exp_log (div_pos hu1p hy₁), mul_div_cancel₀ _ hy₁.ne']
          · simp only [Φe, ht₀_def, Real.exp_add, Real.exp_log hy₂,
              Real.exp_log (div_pos hu2p hy₂), mul_div_cancel₀ _ hy₂.ne']
    rw [this]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have hΩs_T : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Ωs,
      mkZ s₁ s₂ y.1 y.2 ∈ T_thick := by
    rintro s₁ hs₁ s₂ hs₂ _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁, hτ₂⟩, rfl⟩
    have e1 : (Φe (τ₁, τ₂)).1 = y₁ * Real.exp τ₁ := by
      simp only [Φe, ht₀_def, Real.exp_add, Real.exp_log hy₁]
    have e2 : (Φe (τ₁, τ₂)).2 = y₂ * Real.exp τ₂ := by
      simp only [Φe, ht₀_def, Real.exp_add, Real.exp_log hy₂]
    refine ⟨⟨by simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              add_zero, zero_add, e1]; positivity,
             by simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              add_zero, zero_add, e2]; positivity⟩,
      ⟨s₁, hs₁, s₂, hs₂, by simp [mkZ], by simp [mkZ]⟩, ?_, ?_, ?_⟩
    · simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, e1, e2]
      rw [mul_div_mul_comm, ← Real.exp_sub]
      have h1 : B₀⁻¹ ≤ 1 * Real.exp (-2) := by
        rw [hB₀_def]; rw [one_mul, mul_inv, ← Real.exp_neg]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (inv_le_one_of_one_le₀ (one_le_pow₀ hu₀.le))
      exact h1.trans (mul_le_mul hrat1 (Real.exp_le_exp.mpr (by linarith [hτ₁.1, hτ₂.2]))
        (Real.exp_pos _).le (by positivity))
    · simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, e1, e2]
      rw [mul_div_mul_comm, ← Real.exp_sub, hB₀_def, mul_comm (Real.exp 2) (u₀ ^ 2)]
      exact mul_le_mul hrat2 (Real.exp_le_exp.mpr (by linarith [hτ₁.2, hτ₂.1]))
        (Real.exp_pos _).le (sq_nonneg _)
    · simp only [mkZ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, e1, e2]
      calc (2 : ℝ) = (2 * Real.exp 2) * Real.exp (-2) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ (y₁ * y₂) * Real.exp (τ₁ + τ₂) :=
            mul_le_mul (hY₁_ge2e2.trans hprod)
              (Real.exp_le_exp.mpr (by linarith [hτ₁.1, hτ₂.1]))
              (Real.exp_pos _).le (by positivity)
        _ = y₁ * Real.exp τ₁ * (y₂ * Real.exp τ₂) := by rw [Real.exp_add]; ring
  let gY : ℝ × ℝ → ℝ≥0∞ := fun y =>
    (∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ΦF (mkZ s.1 s.2 y.1 y.2) ∂(volume.prod volume)) *
    ENNReal.ofReal ((y.1 ^ 2)⁻¹ * (y.2 ^ 2)⁻¹)
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsq1m
    hJΦ hinj gY
  have hpt : ∀ s ∈ sq1, ENNReal.ofReal (‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2) ≤
      ENNReal.ofReal |(JΦ s).det| * gY (Φe s) := fun s hs => by
    have hcs : ‖hp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2 ≤
        ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
          ‖F (mkZ s₁ s₂ (Φe s).1 (Φe s).2)‖ ^ 2 := by
      have hmc : Continuous (fun p : ℝ × ℝ => mkZ p.1 p.2 (Φe s).1 (Φe s).2) := by
        dsimp only [mkZ]; fun_prop
      have hmH : ∀ p : ℝ × ℝ, mkZ p.1 p.2 (Φe s).1 (Φe s).2 ∈ OMA.S_mo_259311.H2 := fun _ =>
        ⟨by simp only [mkZ, Φe, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              add_zero, zero_add]; exact Real.exp_pos _,
         by simp only [mkZ, Φe, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              add_zero, zero_add]; exact Real.exp_pos _⟩
      have hEc : Continuous (fun p : ℝ × ℝ => E p.1 p.2) := by dsimp only [E]; fun_prop
      refine (norm_sq_integral_torus_le
        ((hF_cd.continuousOn.comp_continuous hmc hmH).mul hEc)).trans (le_of_eq ?_)
      congr 1; ext s₁; congr 1; ext s₂
      have he1 : ‖E s₁ s₂‖ = 1 := by
        dsimp only [E]
        rw [show -(2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))) =
          ((-(2 * Real.pi * ((m : ℝ) * s₁ + (n : ℝ) * s₂)) : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      change ‖F (mkZ s₁ s₂ (Φe s).1 (Φe s).2) * E s₁ s₂‖ ^ 2 = _
      rw [norm_mul, he1, mul_one]
    have hwp_n : ‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2 =
        ((Φe s).1 * (Φe s).2)⁻¹ * ‖hp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2 := by
      rw [hwp_def]; dsimp only [Φe]
      rw [norm_mul, mul_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
      congr 2; push_cast; ring
    have hfac : ENNReal.ofReal |(JΦ s).det| *
        ENNReal.ofReal (((Φe s).1 ^ 2)⁻¹ * ((Φe s).2 ^ 2)⁻¹) =
        ENNReal.ofReal (((Φe s).1 * (Φe s).2)⁻¹) := by
      rw [hdetJ s hs, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [Φe]
      field_simp [(Real.exp_pos (t₀.1 + s.1)).ne', (Real.exp_pos (t₀.2 + s.2)).ne']
    rw [hwp_n, ENNReal.ofReal_mul (by positivity)]
    dsimp only [gY]; rw [mul_left_comm, hfac, mul_comm]
    exact mul_le_mul' ((ENNReal.ofReal_le_ofReal hcs).trans
      (avg_le_lintegral (Real.exp_pos _) (Real.exp_pos _))) le_rfl
  have hlin_le : ∫⁻ s in sq1, ENNReal.ofReal (‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2) ≤
      ENNReal.ofReal (|Δ|⁻¹ * E₂) := by
    refine (setLIntegral_mono' hsq1m hpt).trans (hjac.symm.le.trans ?_)
    have h1 := torus_y_lintegral_le_hyp hΔ hTm hΩsm
      (fun y hy => by rcases hy with ⟨q, _, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_pos _⟩) hΩs_T hΦFm
    rwa [hE₂_ΦF, ← ENNReal.ofReal_mul (by positivity)] at h1
  let fn : ℝ × ℝ → ℝ := fun s => ‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2
  have hfnc : Continuous fn :=
    (hwp_cd.continuous.comp ((continuous_const.add continuous_fst).prodMk
      (continuous_const.add continuous_snd))).norm.pow 2
  have hfni : IntegrableOn fn (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume.prod volume) :=
    hfnc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have heq_ioo : ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, fn s = ∫ s in sq1, fn s := by
    change (∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, fn s ∂(volume.prod volume)) =
      ∫ s in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1, fn s ∂(volume.prod volume)
    rw [setIntegral_prod fn hfni, setIntegral_prod fn
      (hfni.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))]
    simp only [integral_Icc_eq_integral_Ioo]
  rw [heq_ioo, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  change ENNReal.ofReal (∫ s in Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1,
      fn s ∂(volume.prod volume)) ≤ _
  rw [ofReal_integral_eq_lintegral_ofReal
      (hfni.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
      (ae_of_all _ fun _ => sq_nonneg _)]
  exact hlin_le

private lemma cusp_potential_lb {v₁ v₂ : ℝ × ℝ} (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {u₀ c_dual lam Y₁ y₁ y₂ : ℝ} (hu₀ : 1 < u₀) (hc_dual : 0 < c_dual)
    (hY₁_ge_lam : (max 0 (lam - 1 / 2) + 1) * Real.exp 2 / (4 * Real.pi ^ 2 * c_dual) ≤ Y₁)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hrat1 : 1 ≤ y₁ / y₂) (hrat2 : y₁ / y₂ ≤ u₀ ^ 2) (hprod : Y₁ ≤ y₁ * y₂)
    {m n : ℤ} (hdual : c_dual ≤
      |((m : ℝ) * (v₂.2 / (v₁.1 * v₂.2 - v₁.2 * v₂.1)) +
          (n : ℝ) * (-(v₁.2 / (v₁.1 * v₂.2 - v₁.2 * v₂.1)))) *
       ((m : ℝ) * (-(v₂.1 / (v₁.1 * v₂.2 - v₁.2 * v₂.1))) +
          (n : ℝ) * (v₁.1 / (v₁.1 * v₂.2 - v₁.2 * v₂.1)))|)
    {q : ℝ × ℝ} (hq : (q.1 - Real.log y₁) ^ 2 + (q.2 - Real.log y₂) ^ 2 ≤ 1) :
    let Δ : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
    let ξ₁ : ℝ := (m : ℝ) * (v₂.2 / Δ) + (n : ℝ) * (-(v₁.2 / Δ))
    let ξ₂ : ℝ := (m : ℝ) * (-(v₂.1 / Δ)) + (n : ℝ) * (v₁.1 / Δ)
    let Mv : ℝ := v₁.1 ^ 2 + v₁.2 ^ 2 + v₂.1 ^ 2 + v₂.2 ^ 2 + 1
    let cκ : ℝ := 2 * Real.pi ^ 2 * Real.exp (-2) * (u₀ ^ 2)⁻¹ * Mv⁻¹
    let r2_mn : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2
    let κ : ℝ := Real.sqrt (cκ * (y₁ * y₂) * r2_mn)
    let V : ℝ × ℝ → ℝ := fun t =>
      4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) +
        1 / 2 - lam
    κ ^ 2 ≤ V q := by
  intro Δ ξ₁ ξ₂ Mv cκ r2_mn κ V
  let t₀ : ℝ × ℝ := (Real.log y₁, Real.log y₂)
  have hu₀_pos : 0 < u₀ := zero_lt_one.trans hu₀
  have hMv_pos : 0 < Mv := by dsimp only [Mv]; positivity
  have hcκ_pos : 0 < cκ := by dsimp only [cκ]; positivity
  have hr2_nn : 0 ≤ r2_mn := by dsimp only [r2_mn]; positivity
  have hq1 : t₀.1 - 1 ≤ q.1 := by
    have : (q.1 - t₀.1) ^ 2 ≤ 1 := by linarith [sq_nonneg (q.2 - t₀.2)]
    linarith [(abs_le.mp (by simpa using Real.sqrt_le_sqrt this : |q.1 - t₀.1| ≤ 1)).1]
  have hq2 : t₀.2 - 1 ≤ q.2 := by
    have : (q.2 - t₀.2) ^ 2 ≤ 1 := by linarith [sq_nonneg (q.1 - t₀.1)]
    linarith [(abs_le.mp (by simpa using Real.sqrt_le_sqrt this : |q.2 - t₀.2| ≤ 1)).1]
  have he1 : Real.exp (-2) * y₁ ^ 2 ≤ Real.exp (2 * q.1) := by
    rw [show y₁ ^ 2 = Real.exp (2 * t₀.1) by
      rw [show (2 : ℝ) * t₀.1 = ((2 : ℕ) : ℝ) * Real.log y₁ by simp [t₀],
        Real.exp_nat_mul, Real.exp_log hy₁], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-2) * y₂ ^ 2 ≤ Real.exp (2 * q.2) := by
    rw [show y₂ ^ 2 = Real.exp (2 * t₀.2) by
      rw [show (2 : ℝ) * t₀.2 = ((2 : ℕ) : ℝ) * Real.log y₂ by simp [t₀],
        Real.exp_nat_mul, Real.exp_log hy₂], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let Qq : ℝ := ξ₁ ^ 2 * Real.exp (2 * q.1) + ξ₂ ^ 2 * Real.exp (2 * q.2)
  have hamgm : 2 * c_dual * Real.exp (-2) * (y₁ * y₂) ≤ Qq := by
    have h1 : 2 * (|ξ₁| * Real.exp q.1) * (|ξ₂| * Real.exp q.2) ≤ Qq := by
      have := sq_nonneg (|ξ₁| * Real.exp q.1 - |ξ₂| * Real.exp q.2)
      dsimp only [Qq]
      have s1 : (|ξ₁| * Real.exp q.1) ^ 2 = ξ₁ ^ 2 * Real.exp (2 * q.1) := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; norm_cast
      have s2 : (|ξ₂| * Real.exp q.2) ^ 2 = ξ₂ ^ 2 * Real.exp (2 * q.2) := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; norm_cast
      linarith
    have h2 : Real.exp (-2) * (y₁ * y₂) ≤ Real.exp q.1 * Real.exp q.2 := by
      rw [← Real.exp_add, show y₁ * y₂ = Real.exp (t₀.1 + t₀.2) by
        dsimp only [t₀]; rw [Real.exp_add, Real.exp_log hy₁, Real.exp_log hy₂],
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h3 : c_dual ≤ |ξ₁| * |ξ₂| := by rw [← abs_mul]; exact hdual
    calc 2 * c_dual * Real.exp (-2) * (y₁ * y₂)
        = 2 * (c_dual * (Real.exp (-2) * (y₁ * y₂))) := by ring
      _ ≤ 2 * ((|ξ₁| * |ξ₂|) * (Real.exp q.1 * Real.exp q.2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h3 h2 (by positivity) (by positivity)) (by norm_num)
      _ = 2 * (|ξ₁| * Real.exp q.1) * (|ξ₂| * Real.exp q.2) := by ring
      _ ≤ Qq := h1
  have hlam_le : lam - 1 / 2 ≤ 2 * Real.pi ^ 2 * Qq := by
    have hc_pos : 0 < 4 * Real.pi ^ 2 * c_dual := mul_pos (by positivity) hc_dual
    have hY1' : max 0 (lam - 1 / 2) + 1 ≤
        4 * Real.pi ^ 2 * c_dual * Real.exp (-2) * (y₁ * y₂) := by
      have := (div_le_iff₀ hc_pos).mp (hY₁_ge_lam.trans hprod)
      have he : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_right this (Real.exp_pos (-2)).le
      calc max 0 (lam - 1 / 2) + 1
          = (max 0 (lam - 1 / 2) + 1) * (Real.exp 2 * Real.exp (-2)) := by rw [he, mul_one]
        _ ≤ y₁ * y₂ * (4 * Real.pi ^ 2 * c_dual) * Real.exp (-2) := by linarith
        _ = 4 * Real.pi ^ 2 * c_dual * Real.exp (-2) * (y₁ * y₂) := by ring
    have := mul_le_mul_of_nonneg_left hamgm (show (0 : ℝ) ≤ 2 * Real.pi ^ 2 by positivity)
    linarith [le_max_right (0 : ℝ) (lam - 1 / 2)]
  have hV_half : 2 * Real.pi ^ 2 * Qq ≤ V q := by dsimp only [V, Qq]; linarith
  have hy1_sq : (u₀ ^ 2)⁻¹ * (y₁ * y₂) ≤ y₁ ^ 2 := by
    have h1 : y₂ ≤ y₁ := (one_le_div hy₂).mp hrat1
    calc (u₀ ^ 2)⁻¹ * (y₁ * y₂)
        ≤ 1 * (y₁ * y₂) := mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ (one_le_pow₀ hu₀.le)) (by positivity)
      _ ≤ y₁ ^ 2 := by rw [one_mul, sq]; exact mul_le_mul_of_nonneg_left h1 hy₁.le
  have hy2_sq : (u₀ ^ 2)⁻¹ * (y₁ * y₂) ≤ y₂ ^ 2 := by
    have h1 : y₁ ≤ u₀ ^ 2 * y₂ := (div_le_iff₀ hy₂).mp hrat2
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hu₀_pos)]
    nlinarith
  have hξ_lb : Mv⁻¹ * r2_mn ≤ ξ₁ ^ 2 + ξ₂ ^ 2 := by
    have hΔ' : Δ ≠ 0 := hΔ
    have hm_eq : (m : ℝ) = v₁.1 * ξ₁ + v₁.2 * ξ₂ := by
      dsimp only [ξ₁, ξ₂]; field_simp [hΔ']; dsimp only [Δ]; ring
    have hn_eq : (n : ℝ) = v₂.1 * ξ₁ + v₂.2 * ξ₂ := by
      dsimp only [ξ₁, ξ₂]; field_simp [hΔ']; dsimp only [Δ]; ring
    have hcs1 : (m : ℝ) ^ 2 ≤ (v₁.1 ^ 2 + v₁.2 ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
      have : (v₁.1 ^ 2 + v₁.2 ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2) - (m : ℝ) ^ 2 =
          (v₁.1 * ξ₂ - v₁.2 * ξ₁) ^ 2 := by rw [hm_eq]; ring
      linarith [sq_nonneg (v₁.1 * ξ₂ - v₁.2 * ξ₁)]
    have hcs2 : (n : ℝ) ^ 2 ≤ (v₂.1 ^ 2 + v₂.2 ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
      have : (v₂.1 ^ 2 + v₂.2 ^ 2) * (ξ₁ ^ 2 + ξ₂ ^ 2) - (n : ℝ) ^ 2 =
          (v₂.1 * ξ₂ - v₂.2 * ξ₁) ^ 2 := by rw [hn_eq]; ring
      linarith [sq_nonneg (v₂.1 * ξ₂ - v₂.2 * ξ₁)]
    rw [inv_mul_le_iff₀ hMv_pos]
    have hsum : r2_mn ≤ (Mv - 1) * (ξ₁ ^ 2 + ξ₂ ^ 2) := by
      have : Mv - 1 = (v₁.1 ^ 2 + v₁.2 ^ 2) + (v₂.1 ^ 2 + v₂.2 ^ 2) := by dsimp only [Mv]; ring
      rw [this, add_mul]; exact add_le_add hcs1 hcs2
    have hnn : 0 ≤ ξ₁ ^ 2 + ξ₂ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [show Mv * (ξ₁ ^ 2 + ξ₂ ^ 2) = (Mv - 1) * (ξ₁ ^ 2 + ξ₂ ^ 2) + (ξ₁ ^ 2 + ξ₂ ^ 2)
      by ring]
  have hQq_lb : Real.exp (-2) * (u₀ ^ 2)⁻¹ * (y₁ * y₂) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ Qq := by
    have a1 : Real.exp (-2) * ((u₀ ^ 2)⁻¹ * (y₁ * y₂)) ≤ Real.exp (2 * q.1) :=
      (mul_le_mul_of_nonneg_left hy1_sq (Real.exp_pos _).le).trans he1
    have a2 : Real.exp (-2) * ((u₀ ^ 2)⁻¹ * (y₁ * y₂)) ≤ Real.exp (2 * q.2) :=
      (mul_le_mul_of_nonneg_left hy2_sq (Real.exp_pos _).le).trans he2
    calc Real.exp (-2) * (u₀ ^ 2)⁻¹ * (y₁ * y₂) * (ξ₁ ^ 2 + ξ₂ ^ 2)
        = ξ₁ ^ 2 * (Real.exp (-2) * ((u₀ ^ 2)⁻¹ * (y₁ * y₂))) +
          ξ₂ ^ 2 * (Real.exp (-2) * ((u₀ ^ 2)⁻¹ * (y₁ * y₂))) := by ring
      _ ≤ Qq := add_le_add (mul_le_mul_of_nonneg_left a1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left a2 (sq_nonneg _))
  rw [Real.sq_sqrt (by positivity)]
  calc cκ * (y₁ * y₂) * r2_mn
      = 2 * Real.pi ^ 2 * (Real.exp (-2) * (u₀ ^ 2)⁻¹ * (y₁ * y₂) *
          (Mv⁻¹ * r2_mn)) := by dsimp only [cκ]; ring
    _ ≤ 2 * Real.pi ^ 2 * (Real.exp (-2) * (u₀ ^ 2)⁻¹ * (y₁ * y₂) *
          (ξ₁ ^ 2 + ξ₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_lb (by positivity))
          (by positivity)
    _ ≤ 2 * Real.pi ^ 2 * Qq := mul_le_mul_of_nonneg_left hQq_lb (by positivity)
    _ ≤ V q := hV_half

private lemma siegel_tail_lp_lt_top (v₁ v₂ : ℝ × ℝ) (hΔ : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0)
    {u₀ Y₁ S₀ β p K₁ K₂ : ℝ} (hu₀ : 1 < u₀) (hY₁_pos : 0 < Y₁)
    (hY₁_S₀ : Real.exp (2 * (S₀ + 1)) ≤ Y₁)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hp_pos : 0 < p) (hpβ_lt1 : p * (β / 2) < 1)
    {F : ℂ × ℂ → ℂ} {h₀ : ℝ × ℝ → ℂ}
    (hosc : ∀ w ∈ siegelBox v₁ v₂ 1 (u₀ ^ 2) Y₁,
      ‖F w - h₀ (Real.log w.1.im, Real.log w.2.im)‖ ≤ K₂)
    (hh₀ : ∀ t₁ t₂ : ℝ, 2 * (S₀ + 1) ≤ t₁ + t₂ →
      ‖h₀ (t₁, t₂)‖ ≤ K₁ * Real.exp (β * ((t₁ + t₂) / 2))) :
    ∫⁻ w in siegelBox v₁ v₂ 1 (u₀ ^ 2) Y₁,
      ENNReal.ofReal (‖F w‖ ^ p) ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
  let tail : Set (ℂ × ℂ) := siegelBox v₁ v₂ 1 (u₀ ^ 2) Y₁
  have hpt : ∀ w ∈ tail, ENNReal.ofReal (‖F w‖ ^ p) ≤
      ENNReal.ofReal ((2 * K₂) ^ p) +
      ENNReal.ofReal ((2 * K₁) ^ p) *
        ENNReal.ofReal ((w.1.im * w.2.im) ^ (p * (β / 2))) := fun w hw => by
    have hy₁ : 0 < w.1.im := hw.1.1
    have hy₂ : 0 < w.2.im := hw.1.2
    have hlog_ge : 2 * (S₀ + 1) ≤ Real.log w.1.im + Real.log w.2.im := by
      rw [← Real.log_mul hy₁.ne' hy₂.ne']
      have := Real.log_le_log (Real.exp_pos _) (hY₁_S₀.trans hw.2.2.2.2)
      rwa [Real.log_exp] at this
    have hc0 : ‖h₀ (Real.log w.1.im, Real.log w.2.im)‖ ≤
        K₁ * (w.1.im * w.2.im) ^ (β / 2) := by
      refine (hh₀ _ _ hlog_ge).trans (le_of_eq ?_)
      congr 1
      rw [Real.rpow_def_of_pos (mul_pos hy₁ hy₂), Real.log_mul hy₁.ne' hy₂.ne']; ring_nf
    have hFn : ‖F w‖ ≤ K₂ + K₁ * (w.1.im * w.2.im) ^ (β / 2) := by
      have h1 := norm_add_le (F w - h₀ (Real.log w.1.im, Real.log w.2.im))
        (h₀ (Real.log w.1.im, Real.log w.2.im))
      rw [sub_add_cancel] at h1; exact h1.trans (add_le_add (hosc w hw) hc0)
    have hpa : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ (2 * a) ^ p + (2 * b) ^ p :=
      fun {a} {b} ha hb => by
        rcases le_total a b with hab | hba
        · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp_pos.le).trans
            (le_add_of_nonneg_left (by positivity))
        · exact (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp_pos.le).trans
            (le_add_of_nonneg_right (by positivity))
    have hFp : ‖F w‖ ^ p ≤
        (2 * K₂) ^ p + (2 * K₁) ^ p * (w.1.im * w.2.im) ^ (p * (β / 2)) := by
      refine (Real.rpow_le_rpow (norm_nonneg _) hFn hp_pos.le).trans
        ((hpa hK₂ (by positivity)).trans (le_of_eq ?_))
      congr 1
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm (β / 2) p]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hFp
  have htail_m : MeasurableSet tail := measurableSet_siegelBox hΔ _ _ _
  have hrm : Measurable (fun w : ℂ × ℂ => ENNReal.ofReal ((w.1.im * w.2.im) ^ (p * (β / 2)))) :=
    ENNReal.measurable_ofReal.comp (((Complex.measurable_im.comp measurable_fst).mul
      (Complex.measurable_im.comp measurable_snd)).pow_const _)
  refine lt_of_le_of_lt (setLIntegral_mono' htail_m hpt) ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, lintegral_const_mul _ hrm]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (siegelBox_measure_lt_top v₁ v₂ zero_lt_one (one_le_pow₀ hu₀.le) hY₁_pos),
     ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (siegelBox_rpow_lintegral_lt_top v₁ v₂ zero_lt_one (one_le_pow₀ hu₀.le)
        hY₁_pos hpβ_lt1)⟩

private lemma cusp_lp_lt_top {K : Type*} [Field K] [NumberField K]
    {σ₁ σ₂ : K →+* ℝ} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K))}
    {D : Set (ℂ × ℂ)} (hD : OMA.S_mo_259311.IsFundamentalDomain σ₁ σ₂ Γ D)
    {f : ℂ × ℂ → ℂ} {lam : ℝ}
    (hf : ContDiffOn ℝ ∞ f OMA.S_mo_259311.H2)
    (haut : OMA.S_mo_259311.IsAutomorphic σ₁ σ₂ Γ f)
    (heig : ∀ z ∈ OMA.S_mo_259311.H2, OMA.S_mo_259311.hypLaplacianH2 f z = (lam : ℂ) * f z)
    (hl2 : MemLp f 2 (OMA.S_mo_259311.hypMeasureH2.restrict D))
    (C : Mo259311Red.CuspPacket K σ₁ σ₂ Γ) {Y₀ : ℝ} (hY₀ : 0 < Y₀) :
    ∃ P : ℝ, 2 < P ∧ ∀ p : ℝ, 2 < p → p < P →
      ∫⁻ w in Mo259311Red.cuspSiegelSet C Y₀,
        ENNReal.ofReal (‖f (OMA.S_mo_259311.mobius C.g₁ w.1,
                            OMA.S_mo_259311.mobius C.g₂ w.2)‖ ^ p)
        ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
  let pAct : ℂ × ℂ → ℂ × ℂ := fun w =>
    (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2)
  let F : ℂ × ℂ → ℂ := fun w => f (pAct w)
  have hpAct_H2 : ∀ w ∈ OMA.S_mo_259311.H2, pAct w ∈ OMA.S_mo_259311.H2 := fun w hw =>
    ⟨Mo259311.mobius_mem_UH C.hg₁ hw.1, Mo259311.mobius_mem_UH C.hg₂ hw.2⟩
  have hF_cd : ContDiffOn ℝ ∞ F OMA.S_mo_259311.H2 :=
    hf.comp (((Mo259311.mobius_contDiffOn C.hg₁).comp contDiffOn_fst fun _ hw => hw.1).prodMk
      ((Mo259311.mobius_contDiffOn C.hg₂).comp contDiffOn_snd fun _ hw => hw.2)) hpAct_H2
  have hF_eig : ∀ w ∈ OMA.S_mo_259311.H2, OMA.S_mo_259311.hypLaplacianH2 F w = (lam : ℂ) * F w :=
    fun w hw => (Mo259311.hypLaplacianH2_comp_mobius C.hg₁ C.hg₂ hf hw).trans (heig _ (hpAct_H2 w hw))
  have hF_per1 : ∀ w ∈ OMA.S_mo_259311.H2, F (w.1 + (C.v₁.1 : ℂ), w.2 + (C.v₁.2 : ℂ)) = F w :=
    fun w hw => by dsimp only [F, pAct]; rw [← C.htr₁_act w hw]; exact haut C.tr₁ C.htr₁ _ (hpAct_H2 w hw)
  have hF_per2 : ∀ w ∈ OMA.S_mo_259311.H2, F (w.1 + (C.v₂.1 : ℂ), w.2 + (C.v₂.2 : ℂ)) = F w :=
    fun w hw => by dsimp only [F, pAct]; rw [← C.htr₂_act w hw]; exact haut C.tr₂ C.htr₂ _ (hpAct_H2 w hw)
  have hu₀_pos : 0 < C.u₀ := lt_trans zero_lt_one C.hu₀
  have hF_unit : ∀ w ∈ OMA.S_mo_259311.H2,
      F ((C.u₀ : ℂ) * w.1, ((C.u₀⁻¹ : ℝ) : ℂ) * w.2) = F w :=
    fun w hw => by dsimp only [F, pAct]; rw [← C.hun_act w hw]; exact haut C.un C.hun _ (hpAct_H2 w hw)
  let B₀ : ℝ := Real.exp 2 * C.u₀ ^ 2
  have hB₀_ge1 : 1 ≤ B₀ := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ C.u₀ ^ 2 := one_le_pow₀ C.hu₀.le
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
  let T_thick : Set (ℂ × ℂ) := siegelBox C.v₁ C.v₂ B₀⁻¹ B₀ 2
  have hTm : MeasurableSet T_thick := measurableSet_siegelBox C.hdet_v _ _ _
  have hE₂_lt : ∫⁻ w in T_thick, ENNReal.ofReal (‖F w‖ ^ 2) ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
    have hH2m : MeasurableSet OMA.S_mo_259311.H2 :=
      (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_fst)).inter
        (measurableSet_lt measurable_const (Complex.measurable_im.comp measurable_snd))
    let Φ₀ : ℂ × ℂ → ℝ≥0∞ := OMA.S_mo_259311.H2.indicator fun z => ENNReal.ofReal (‖f z‖ ^ 2)
    have hΦ₀m : Measurable Φ₀ := by
      refine measurable_of_Ioi fun a => ?_
      have hopen : IsOpen (OMA.S_mo_259311.H2 ∩
          {z : ℂ × ℂ | a < ENNReal.ofReal (‖f z‖ ^ 2)}) :=
        hf.continuousOn.norm.pow 2 |> fun hc =>
          (ENNReal.continuous_ofReal.comp_continuousOn hc).isOpen_inter_preimage
            ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
             (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))) isOpen_Ioi
      have heq : Φ₀ ⁻¹' Set.Ioi a =
          OMA.S_mo_259311.H2 ∩ {z | a < ENNReal.ofReal (‖f z‖ ^ 2)} := by
        ext z; by_cases hz : z ∈ OMA.S_mo_259311.H2 <;> simp [Φ₀, hz]
      rw [heq]; exact hopen.measurableSet
    have hΦ₀_inv : ∀ γ ∈ Γ, ∀ z ∈ OMA.S_mo_259311.H2,
        Φ₀ (OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ z) = Φ₀ z := fun γ hγ z hz => by
      simp [Φ₀, hz, Mo259311.hilbertAct_mem_H2 σ₁ σ₂ γ hz, haut γ hγ z hz]
    obtain ⟨Fset, hFset⟩ := C.hfib B₀ hB₀_ge1
    let g₁i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₁ 1 1, -C.g₁ 0 1; -C.g₁ 1 0, C.g₁ 0 0]
    let g₂i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₂ 1 1, -C.g₂ 0 1; -C.g₂ 1 0, C.g₂ 0 0]
    have hinv_mat : ∀ {g : Matrix (Fin 2) (Fin 2) ℝ}, g.det = 1 →
        let gi := !![g 1 1, -g 0 1; -g 1 0, g 0 0]
        gi.det = 1 ∧ gi * g = 1 ∧ g * gi = 1 := fun {g} hg => by
      have hd := (Matrix.det_fin_two g).symm.trans hg
      refine ⟨by rw [Matrix.det_fin_two]; simp; linarith, ?_, ?_⟩
      all_goals ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; try linarith)
    have h1i := hinv_mat C.hg₁; have h2i := hinv_mat C.hg₂
    let pInv : ℂ × ℂ → ℂ × ℂ := fun z =>
      (OMA.S_mo_259311.mobius g₁i z.1, OMA.S_mo_259311.mobius g₂i z.2)
    have himg_eq : pAct '' T_thick = OMA.S_mo_259311.H2 ∩ pInv ⁻¹' T_thick := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hpAct_H2 w hw.1, ?_⟩
        have hback : pInv (pAct w) = w := by
          dsimp only [pInv, pAct]
          rw [← Mo259311.mobius_mul C.hg₁ hw.1.1, ← Mo259311.mobius_mul C.hg₂ hw.1.2,
            h1i.2.1, h2i.2.1, Mo259311.mobius_one, Mo259311.mobius_one]
        change pInv (pAct w) ∈ T_thick; rwa [hback]
      · rintro ⟨hz, hw⟩
        refine ⟨pInv z, hw, ?_⟩
        dsimp only [pInv, pAct]
        rw [← Mo259311.mobius_mul h1i.1 hz.1, ← Mo259311.mobius_mul h2i.1 hz.2,
          h1i.2.2, h2i.2.2, Mo259311.mobius_one, Mo259311.mobius_one]
    have hpInv_m : Measurable pInv :=
      ((Mo259311.mobius_measurable g₁i).comp measurable_fst).prodMk
      ((Mo259311.mobius_measurable g₂i).comp measurable_snd)
    have hImg_m : MeasurableSet (pAct '' T_thick) := by
      rw [himg_eq]; exact hH2m.inter (hTm.preimage hpInv_m)
    have hmp := Mo259311.measurePreserving_prod_mobius C.hg₁ C.hg₂
    have heq_int : ∫⁻ w in T_thick, ENNReal.ofReal (‖F w‖ ^ 2) ∂OMA.S_mo_259311.hypMeasureH2 =
        ∫⁻ z in pAct '' T_thick, Φ₀ z ∂OMA.S_mo_259311.hypMeasureH2 := by
      conv_rhs => rw [← lintegral_indicator hImg_m, ← hmp.map_eq,
        lintegral_map (hΦ₀m.indicator hImg_m) hmp.measurable]
      rw [← lintegral_indicator hTm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr Mo259311.hypMeasureH2_compl_H2] with w hwH
      by_cases hw : w ∈ T_thick
      · have him : pAct w ∈ pAct '' T_thick := ⟨w, hw, rfl⟩
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem him]
        exact (Set.indicator_of_mem (hpAct_H2 w hw.1)
          (fun z : ℂ × ℂ => ENNReal.ofReal (‖f z‖ ^ 2))).symm
      · have hnim : pAct w ∉ pAct '' T_thick := fun him => by
          rw [himg_eq] at him
          have hback : pInv (pAct w) = w := by
            dsimp only [pInv, pAct]
            rw [← Mo259311.mobius_mul C.hg₁ hwH.1, ← Mo259311.mobius_mul C.hg₂ hwH.2,
              h1i.2.1, h2i.2.1, Mo259311.mobius_one, Mo259311.mobius_one]
          exact hw (hback ▸ him.2)
        have h0a : T_thick.indicator (fun w => ENNReal.ofReal (‖F w‖ ^ 2)) w = 0 :=
          Set.indicator_of_notMem hw _
        have h0b : (pAct '' T_thick).indicator Φ₀ (pAct w) = 0 :=
          Set.indicator_of_notMem hnim _
        exact h0a.trans h0b.symm
    have hD_lt : ∫⁻ z in D, Φ₀ z ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
      have hlp := (hl2.eLpNorm_lt_top)
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)] at hlp
      simp only [ENNReal.toReal_ofNat] at hlp
      refine lt_of_le_of_lt (setLIntegral_mono' hD.1 fun z hz => ?_) hlp
      dsimp only [Φ₀]
      rw [Set.indicator_of_mem (hD.2.1 hz), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      norm_cast
    rw [heq_int]
    refine lt_of_le_of_lt (Mo259311.lintegral_le_card_mul_fundDom σ₁ σ₂ hD hImg_m
      (N := Fset.card) (fun z hz => by
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨Fset, le_rfl, fun γ hγ him => hFset w hw γ hγ him⟩) hΦ₀m hΦ₀_inv)
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top Fset.card) hD_lt)
  set E₂ : ℝ := (∫⁻ w in T_thick, ENNReal.ofReal (‖F w‖ ^ 2) ∂OMA.S_mo_259311.hypMeasureH2).toReal
  have hE₂_nn : 0 ≤ E₂ := ENNReal.toReal_nonneg
  let Δ : ℝ := C.v₁.1 * C.v₂.2 - C.v₁.2 * C.v₂.1
  have hΔ : Δ ≠ 0 := C.hdet_v
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ
  let mkZ : ℝ → ℝ → ℝ → ℝ → ℂ × ℂ := fun s₁ s₂ y₁ y₂ =>
    (((s₁ * C.v₁.1 + s₂ * C.v₂.1 : ℝ) : ℂ) + (y₁ : ℂ) * Complex.I,
     ((s₁ * C.v₁.2 + s₂ * C.v₂.2 : ℝ) : ℂ) + (y₂ : ℂ) * Complex.I)
  let ΦF : ℂ × ℂ → ℝ≥0∞ := OMA.S_mo_259311.H2.indicator fun w => ENNReal.ofReal (‖F w‖ ^ 2)
  have hΦFm : Measurable ΦF := by
    refine measurable_of_Ioi fun a => ?_
    have hopen : IsOpen (OMA.S_mo_259311.H2 ∩ {w : ℂ × ℂ | a < ENNReal.ofReal (‖F w‖ ^ 2)}) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (hF_cd.continuousOn.norm.pow 2)).isOpen_inter_preimage
        ((isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
         (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))) isOpen_Ioi
    have heq : ΦF ⁻¹' Set.Ioi a =
        OMA.S_mo_259311.H2 ∩ {w | a < ENNReal.ofReal (‖F w‖ ^ 2)} := by
      ext w; by_cases hw : w ∈ OMA.S_mo_259311.H2 <;> simp [ΦF, hw]
    rw [heq]; exact hopen.measurableSet
  have hE₂_ΦF : ∫⁻ w in T_thick, ΦF w ∂OMA.S_mo_259311.hypMeasureH2 = ENNReal.ofReal E₂ := by
    have he : ∫⁻ w in T_thick, ΦF w ∂OMA.S_mo_259311.hypMeasureH2 =
        ∫⁻ w in T_thick, ENNReal.ofReal (‖F w‖ ^ 2) ∂OMA.S_mo_259311.hypMeasureH2 :=
      setLIntegral_congr_fun hTm fun w hw => Set.indicator_of_mem hw.1 _
    rw [he, ENNReal.ofReal_toReal hE₂_lt.ne]
  have avg_le_lintegral : ∀ {y₁ y₂ : ℝ}, 0 < y₁ → 0 < y₂ →
      ENNReal.ofReal (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, ‖F (mkZ s₁ s₂ y₁ y₂)‖ ^ 2) ≤
        ∫⁻ s in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
          ΦF (mkZ s.1 s.2 y₁ y₂) ∂(volume.prod volume) := fun {y₁} {y₂} hy₁ hy₂ => by
    let g : ℝ × ℝ → ℝ := fun s => ‖F (mkZ s.1 s.2 y₁ y₂)‖ ^ 2
    have hgc : Continuous g :=
      (hF_cd.continuousOn.comp_continuous (by dsimp only [mkZ]; fun_prop)
        fun _ => ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).norm.pow 2
    let sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hgi : IntegrableOn g sq (volume.prod volume) :=
      hgc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hit : (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)) =
        ∫ s in sq, g s ∂(volume.prod volume) := by
      rw [setIntegral_prod g hgi]
      simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    rw [hit, ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _)]
    refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun s _ => ?_
    have hm : mkZ s.1 s.2 y₁ y₂ ∈ OMA.S_mo_259311.H2 :=
      ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
    dsimp only [ΦF]; rw [Set.indicator_of_mem hm]
  let h₀ : ℝ × ℝ → ℂ := fun t =>
    ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, F (mkZ s₁ s₂ (Real.exp t.1) (Real.exp t.2))
  have hh₀_00 := fourier_coeff_log_pde hΔ hF_cd hF_eig hF_per1 hF_per2 0 0
  have hh₀_cd : ContDiff ℝ 4 h₀ := by simpa [h₀, mkZ] using hh₀_00.1
  have hh₀_pde : ∀ t : ℝ × ℝ,
      (deriv (fun r => deriv (fun r' => h₀ (r', t.2)) r) t.1 - deriv (fun r => h₀ (r, t.2)) t.1) +
      (deriv (fun r => deriv (fun r' => h₀ (t.1, r')) r) t.2 - deriv (fun r => h₀ (t.1, r)) t.2) =
      -((lam : ℂ) * h₀ t) := fun t => by
    simpa [h₀, mkZ, neg_mul] using hh₀_00.2 t
  let L : ℝ := Real.log C.u₀
  have hL : 0 < L := Real.log_pos C.hu₀
  have hh₀_per : ∀ t₁ t₂ : ℝ, h₀ (t₁ + L, t₂ - L) = h₀ (t₁, t₂) := fun t₁ t₂ => by
    let y₁ : ℝ := Real.exp t₁
    let y₂ : ℝ := Real.exp t₂
    have hy₁ : 0 < y₁ := Real.exp_pos t₁
    have hy₂ : 0 < y₂ := Real.exp_pos t₂
    have huy₁ : 0 < C.u₀ * y₁ := mul_pos hu₀_pos hy₁
    have huy₂ : 0 < C.u₀⁻¹ * y₂ := mul_pos (inv_pos.mpr hu₀_pos) hy₂
    have he1 : Real.exp (t₁ + L) = C.u₀ * y₁ := by
      rw [Real.exp_add, Real.exp_log hu₀_pos, mul_comm]
    have he2 : Real.exp (t₂ - L) = C.u₀⁻¹ * y₂ := by
      rw [Real.exp_sub, Real.exp_log hu₀_pos, div_eq_inv_mul]
    let g : ℝ × ℝ → ℂ := fun s => F (mkZ s.1 s.2 y₁ y₂)
    let g' : ℝ × ℝ → ℂ := fun s => F (mkZ s.1 s.2 (C.u₀ * y₁) (C.u₀⁻¹ * y₂))
    have hg'c : Continuous g' :=
      hF_cd.continuousOn.comp_continuous (by dsimp only [mkZ]; fun_prop)
        fun _ => ⟨by simp [mkZ, huy₁], by simp [mkZ, huy₂]⟩
    have hg'p1 : ∀ s₁ s₂, g' (s₁ + 1, s₂) = g' (s₁, s₂) := fun s₁ s₂ => by
      have hm : mkZ (s₁ + 1) s₂ (C.u₀ * y₁) (C.u₀⁻¹ * y₂) =
          ((mkZ s₁ s₂ (C.u₀ * y₁) (C.u₀⁻¹ * y₂)).1 + (C.v₁.1 : ℂ),
           (mkZ s₁ s₂ (C.u₀ * y₁) (C.u₀⁻¹ * y₂)).2 + (C.v₁.2 : ℂ)) := by
        ext <;> (simp [mkZ]; try ring)
      dsimp only [g']; rw [hm]; exact hF_per1 _ ⟨by simp [mkZ, huy₁], by simp [mkZ, huy₂]⟩
    have hg'p2 : ∀ s₁ s₂, g' (s₁, s₂ + 1) = g' (s₁, s₂) := fun s₁ s₂ => by
      have hm : mkZ s₁ (s₂ + 1) (C.u₀ * y₁) (C.u₀⁻¹ * y₂) =
          ((mkZ s₁ s₂ (C.u₀ * y₁) (C.u₀⁻¹ * y₂)).1 + (C.v₂.1 : ℂ),
           (mkZ s₁ s₂ (C.u₀ * y₁) (C.u₀⁻¹ * y₂)).2 + (C.v₂.2 : ℂ)) := by
        ext <;> (simp [mkZ]; try ring)
      dsimp only [g']; rw [hm]; exact hF_per2 _ ⟨by simp [mkZ, huy₁], by simp [mkZ, huy₂]⟩
    have hrel : ∀ s₁ s₂,
        g' ((C.umat 0 0 : ℝ) * s₁ + (C.umat 1 0 : ℝ) * s₂,
            (C.umat 0 1 : ℝ) * s₁ + (C.umat 1 1 : ℝ) * s₂) = g (s₁, s₂) := fun s₁ s₂ => by
      have hu1 := congrArg Prod.fst C.humat_v1; have hu2 := congrArg Prod.snd C.humat_v1
      have hv1 := congrArg Prod.fst C.humat_v2; have hv2 := congrArg Prod.snd C.humat_v2
      dsimp only at hu1 hu2 hv1 hv2
      have hsc : mkZ ((C.umat 0 0 : ℝ) * s₁ + (C.umat 1 0 : ℝ) * s₂)
          ((C.umat 0 1 : ℝ) * s₁ + (C.umat 1 1 : ℝ) * s₂) (C.u₀ * y₁) (C.u₀⁻¹ * y₂) =
          ((C.u₀ : ℂ) * (mkZ s₁ s₂ y₁ y₂).1, ((C.u₀⁻¹ : ℝ) : ℂ) * (mkZ s₁ s₂ y₁ y₂).2) := by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
        · simp [mkZ]; linear_combination -(s₁ * hu1 + s₂ * hv1)
        · simp [mkZ]
        · simp [mkZ]; linear_combination -(s₁ * hu2 + s₂ * hv2)
        · simp [mkZ]
      dsimp only [g', g]; rw [hsc]
      exact hF_unit _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
    dsimp only [h₀]; rw [he1, he2]
    change (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g' (s₁, s₂)) =
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂)
    rw [← integral_torus_gl2_int C.umat C.humat_det hg'c hg'p1 hg'p2]
    simp_rw [hrel]
  let S₀ : ℝ := Real.log 2 / 2
  have hS₀_nn : 0 ≤ S₀ := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hqk_l2 : ∀ k : ℤ, IntegrableOn
      (fun S : ℝ => ‖Complex.exp (-(S : ℂ)) *
        ∫ τ in (0 : ℝ)..1, h₀ (S + L * τ, S - L * τ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (τ : ℂ)))‖ ^ 2)
      (Set.Ici S₀) volume :=
    const_term_mode_l2 hΔ C.hu₀ hB₀_pos rfl hE₂_nn hF_cd hΦFm hE₂_ΦF
      avg_le_lintegral hh₀_cd (fun _ => rfl)
  obtain ⟨β, K₁, hβ_nn, hβ_lt1, hK₁_nn, hh₀_bd⟩ :=
    const_term_growth_bound hh₀_cd hL hS₀_nn hh₀_pde hh₀_per hqk_l2
  let Y₁ : ℝ := max (max Y₀ 1)
    (max (max (2 * Real.exp 2) (Real.exp (2 * (S₀ + 1))))
      ((max 0 (lam - 1 / 2) + 1) * Real.exp 2 / (4 * Real.pi ^ 2 * C.c_dual)))
  have hY₁_ge_Y₀ : Y₀ ≤ Y₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hY₁_ge1 : 1 ≤ Y₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hY₁_pos : 0 < Y₁ := lt_of_lt_of_le zero_lt_one hY₁_ge1
  have hY₁_ge_2e2 : 2 * Real.exp 2 ≤ Y₁ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hY₁_ge_S₀ : Real.exp (2 * (S₀ + 1)) ≤ Y₁ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hY₁_ge_lam : (max 0 (lam - 1 / 2) + 1) * Real.exp 2 / (4 * Real.pi ^ 2 * C.c_dual) ≤ Y₁ :=
    (le_max_right _ _).trans (le_max_right _ _)
  let Mv : ℝ := C.v₁.1 ^ 2 + C.v₁.2 ^ 2 + C.v₂.1 ^ 2 + C.v₂.2 ^ 2 + 1
  have hMv_pos : 0 < Mv := by dsimp only [Mv]; positivity
  let cκ : ℝ := 2 * Real.pi ^ 2 * Real.exp (-2) * (C.u₀ ^ 2)⁻¹ * Mv⁻¹
  have hcκ_pos : 0 < cκ := by dsimp only [cκ]; positivity
  let K_coeff : ℝ := Real.sqrt (15000 * |Δ|⁻¹ * E₂ / cκ ^ 3)
  let B_osc : ℤ × ℤ → ℝ := fun p =>
    if p = (0, 0) then 0 else K_coeff * (Real.sqrt (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 3))⁻¹
  have hBosc_nn : ∀ p, 0 ≤ B_osc p := fun p => by dsimp only [B_osc]; split_ifs <;> positivity
  have hBosc_sum : Summable B_osc := by
    have := summable_inv_norm_cube_z2.mul_left K_coeff
    refine this.congr fun p => by dsimp only [B_osc]; split_ifs <;> simp
  have hosc_bound : ∀ w ∈ siegelBox C.v₁ C.v₂ 1 (C.u₀ ^ 2) Y₁,
      ‖F w - h₀ (Real.log w.1.im, Real.log w.2.im)‖ ≤ ∑' p : ℤ × ℤ, B_osc p := by
    intro w ⟨⟨hy₁, hy₂⟩, ⟨θ₁, _, θ₂, _, hwre1, hwre2⟩, hrat1, hrat2, hprod⟩
    let t₀ : ℝ × ℝ := (Real.log w.1.im, Real.log w.2.im)
    let g : ℝ × ℝ → ℂ := fun s => F (mkZ s.1 s.2 w.1.im w.2.im)
    have hgw : g (θ₁, θ₂) = F w := by
      dsimp only [g, mkZ]; congr 1
      exact Prod.ext (Complex.ext (by simp [hwre1]) (by simp))
        (Complex.ext (by simp [hwre2]) (by simp))
    have hg_cd : ContDiff ℝ 3 g := by
      have hZ : ContDiff ℝ ∞ (fun s : ℝ × ℝ => mkZ s.1 s.2 w.1.im w.2.im) := by
        have cof := Complex.ofRealCLM.contDiff (n := (∞ : ℕ∞ω))
        exact ((cof.comp ((contDiff_fst.mul contDiff_const).add
          (contDiff_snd.mul contDiff_const))).add contDiff_const).prodMk
          ((cof.comp ((contDiff_fst.mul contDiff_const).add
          (contDiff_snd.mul contDiff_const))).add contDiff_const)
      exact (hF_cd.comp_contDiff hZ fun s => ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩).of_le
        (by norm_cast)
    have hgp1 : ∀ s₁ s₂, g (s₁ + 1, s₂) = g (s₁, s₂) := fun s₁ s₂ => by
      have hm : mkZ (s₁ + 1) s₂ w.1.im w.2.im =
          ((mkZ s₁ s₂ w.1.im w.2.im).1 + (C.v₁.1 : ℂ),
           (mkZ s₁ s₂ w.1.im w.2.im).2 + (C.v₁.2 : ℂ)) := by ext <;> (simp [mkZ]; try ring)
      dsimp only [g]; rw [hm]; exact hF_per1 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
    have hgp2 : ∀ s₁ s₂, g (s₁, s₂ + 1) = g (s₁, s₂) := fun s₁ s₂ => by
      have hm : mkZ s₁ (s₂ + 1) w.1.im w.2.im =
          ((mkZ s₁ s₂ w.1.im w.2.im).1 + (C.v₂.1 : ℂ),
           (mkZ s₁ s₂ w.1.im w.2.im).2 + (C.v₂.2 : ℂ)) := by ext <;> (simp [mkZ]; try ring)
      dsimp only [g]; rw [hm]; exact hF_per2 _ ⟨by simp [mkZ, hy₁], by simp [mkZ, hy₂]⟩
    have hh₀_eq : h₀ t₀ = ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1, g (s₁, s₂) := by
      simp [h₀, t₀, g, Real.exp_log hy₁, Real.exp_log hy₂]
    rw [← hgw, hh₀_eq]
    refine Mo259311PDE.fourier_2d_osc_le hg_cd hgp1 hgp2 hBosc_sum hBosc_nn (fun ⟨m, n⟩ hmn => ?_) θ₁ θ₂
    let ξ₁ : ℝ := (m : ℝ) * (C.v₂.2 / Δ) + (n : ℝ) * (-(C.v₁.2 / Δ))
    let ξ₂ : ℝ := (m : ℝ) * (-(C.v₂.1 / Δ)) + (n : ℝ) * (C.v₁.1 / Δ)
    let E : ℝ → ℝ → ℂ := fun s₁ s₂ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))
    let hp : ℝ × ℝ → ℂ := fun t =>
      ∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        F (mkZ s₁ s₂ (Real.exp t.1) (Real.exp t.2)) * E s₁ s₂
    obtain ⟨hhp_cd, hhp_pde⟩ := fourier_coeff_log_pde C.hdet_v hF_cd hF_eig hF_per1 hF_per2 m n
    let wp : ℝ × ℝ → ℂ := fun t => Complex.exp (-(((t.1 + t.2) / 2 : ℝ) : ℂ)) * hp t
    have hwp_cd : ContDiff ℝ 3 wp :=
      ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.add contDiff_snd).div_const 2)).neg)).mul hhp_cd).of_le (by norm_num)
    let V : ℝ × ℝ → ℝ := fun t =>
      4 * Real.pi ^ 2 * (ξ₁ ^ 2 * Real.exp (2 * t.1) + ξ₂ ^ 2 * Real.exp (2 * t.2)) + 1 / 2 - lam
    have hwp_pde : ∀ t : ℝ × ℝ,
        deriv (fun r => deriv (fun r' => wp (r', t.2)) r) t.1 +
        deriv (fun r => deriv (fun r' => wp (t.1, r')) r) t.2 =
        ((V t : ℝ) : ℂ) * wp t :=
      exp_half_shift_pde hhp_cd hhp_pde
    let r2_mn : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2
    have hr2_pos : 0 < r2_mn := by
      rcases not_and_or.mp (fun h : m = 0 ∧ n = 0 => hmn (Prod.ext h.1 h.2)) with hm | hn
      · have : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hm)
        dsimp only [r2_mn]; linarith [sq_nonneg (n : ℝ)]
      · have : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
        dsimp only [r2_mn]; linarith [sq_nonneg (m : ℝ)]
    let κ : ℝ := Real.sqrt (cκ * (w.1.im * w.2.im) * r2_mn)
    have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (by positivity)
    have hV_lb : ∀ q : ℝ × ℝ, (q.1 - t₀.1) ^ 2 + (q.2 - t₀.2) ^ 2 ≤ 1 → κ ^ 2 ≤ V q :=
      fun q hq => cusp_potential_lb hΔ C.hu₀ C.hc_dual hY₁_ge_lam hy₁ hy₂ hrat1 hrat2 hprod
        (C.hdual m n hmn) hq
    have hsq_l2 : ∫ s in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
        ‖wp (t₀.1 + s.1, t₀.2 + s.2)‖ ^ 2 ≤ |Δ|⁻¹ * E₂ :=
      osc_disk_l2_le hΔ C.hu₀ hB₀_pos rfl hE₂_nn hy₁ hy₂ hrat1 hrat2 hprod hY₁_ge_2e2
        hF_cd hΦFm hE₂_ΦF avg_le_lintegral hwp_cd m n (fun _ => rfl) rfl
    have hpt_bd := Mo259311PDE.schrodinger_pointwise_bound hwp_cd hκ_pos
      (fun q _ => hwp_pde q) hV_lb
    have hκ6 : κ ^ 6 = cκ ^ 3 * (w.1.im * w.2.im) ^ 3 * r2_mn ^ 3 := by
      have : κ ^ 6 = (κ ^ 2) ^ 3 := by ring
      rw [this, Real.sq_sqrt (by positivity)]; ring
    have hcp_sq : ‖hp t₀‖ ^ 2 = (w.1.im * w.2.im) * ‖wp t₀‖ ^ 2 := by
      dsimp only [wp]
      rw [norm_mul, mul_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        ← Real.exp_nat_mul]
      have : Real.exp (((2 : ℕ) : ℝ) * -((t₀.1 + t₀.2) / 2)) = (w.1.im * w.2.im)⁻¹ := by
        rw [show ((2 : ℕ) : ℝ) * -((t₀.1 + t₀.2) / 2) = -(t₀.1 + t₀.2) by push_cast; ring,
          Real.exp_neg, Real.exp_add]; dsimp only [t₀]; rw [Real.exp_log hy₁, Real.exp_log hy₂]
      rw [this, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hY_ge1 : 1 ≤ (w.1.im * w.2.im) ^ 2 := one_le_pow₀ (hY₁_ge1.trans hprod)
    have hcp_sq_le : ‖hp t₀‖ ^ 2 ≤ (K_coeff * (Real.sqrt (r2_mn ^ 3))⁻¹) ^ 2 := by
      rw [hcp_sq, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      calc (w.1.im * w.2.im) * ‖wp t₀‖ ^ 2
          ≤ (w.1.im * w.2.im) * ((15000 / κ ^ 6) * (|Δ|⁻¹ * E₂)) :=
            mul_le_mul_of_nonneg_left
              (hpt_bd.trans (mul_le_mul_of_nonneg_left hsq_l2 (by positivity))) (by positivity)
        _ = (15000 * |Δ|⁻¹ * E₂ / cκ ^ 3) * (r2_mn ^ 3)⁻¹ * ((w.1.im * w.2.im) ^ 2)⁻¹ := by
            rw [hκ6]; field_simp [hcκ_pos.ne', hr2_pos.ne', hy₁.ne', hy₂.ne']
        _ ≤ (15000 * |Δ|⁻¹ * E₂ / cκ ^ 3) * (r2_mn ^ 3)⁻¹ :=
            mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hY_ge1)
    have hhp_eq : (∫ s₁ in (0 : ℝ)..1, ∫ s₂ in (0 : ℝ)..1,
        g (s₁, s₂) * Complex.exp (-(2 * Real.pi * Complex.I *
          ((m : ℂ) * (s₁ : ℂ) + (n : ℂ) * (s₂ : ℂ))))) = hp t₀ := by
      simp [hp, g, E, t₀, Real.exp_log hy₁, Real.exp_log hy₂]
    rw [hhp_eq]; dsimp only [B_osc]; rw [if_neg hmn]
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      (Real.sqrt_le_sqrt hcp_sq_le).trans
        (le_of_eq (Real.sqrt_sq (by positivity)))
  let P : ℝ := if β = 0 then 4 else 2 / β
  have hP_gt2 : 2 < P := by
    dsimp only [P]; split_ifs with h0
    · norm_num
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm h0)
      rwa [lt_div_iff₀ hβ_pos, mul_comm, ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_self two_ne_zero]
  refine ⟨P, hP_gt2, fun p hp2 hpP => ?_⟩
  have hp_pos : 0 < p := by linarith
  have hpβ_lt1 : p * (β / 2) < 1 := by
    dsimp only [P] at hpP; split_ifs at hpP with h0
    · simp [h0]
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ_nn (Ne.symm h0)
      have := (lt_div_iff₀ hβ_pos).mp hpP; linarith
  let slab : Set (ℂ × ℂ) := {w ∈ siegelBox C.v₁ C.v₂ 1 (C.u₀ ^ 2) Y₀ | w.1.im * w.2.im ≤ Y₁}
  let tail : Set (ℂ × ℂ) := siegelBox C.v₁ C.v₂ 1 (C.u₀ ^ 2) Y₁
  have hsplit_set : Mo259311Red.cuspSiegelSet C Y₀ ⊆ slab ∪ tail := fun w hw => by
    rcases le_or_gt (w.1.im * w.2.im) Y₁ with hle | hgt
    · exact Or.inl ⟨hw, hle⟩
    · exact Or.inr ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hgt.le⟩
  have hslab_lt : ∫⁻ w in slab, ENNReal.ofReal (‖F w‖ ^ p) ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := by
    have hcomp : IsCompact slab :=
      isCompact_siegelSlab C.hdet_v zero_lt_one (one_le_pow₀ C.hu₀.le) hY₀
    obtain ⟨Ms, hMs⟩ := hcomp.exists_bound_of_continuousOn
      (hF_cd.continuousOn.mono fun w hw => hw.1.1)
    let Ms' := max Ms 0
    have hle : ∫⁻ w in slab, ENNReal.ofReal (‖F w‖ ^ p) ∂OMA.S_mo_259311.hypMeasureH2 ≤
        ENNReal.ofReal (Ms' ^ p) * OMA.S_mo_259311.hypMeasureH2 slab := by
      calc ∫⁻ w in slab, ENNReal.ofReal (‖F w‖ ^ p) ∂OMA.S_mo_259311.hypMeasureH2
          ≤ ∫⁻ _ in slab, ENNReal.ofReal (Ms' ^ p) ∂OMA.S_mo_259311.hypMeasureH2 :=
            setLIntegral_mono' hcomp.isClosed.measurableSet fun w hw =>
              ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
                ((hMs w hw).trans (le_max_left _ _)) hp_pos.le)
        _ = ENNReal.ofReal (Ms' ^ p) * OMA.S_mo_259311.hypMeasureH2 slab := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (measure_mono fun w hw => hw.1)
        (siegelBox_measure_lt_top C.v₁ C.v₂ zero_lt_one (one_le_pow₀ C.hu₀.le) hY₀)))
  have htail_lt : ∫⁻ w in tail, ENNReal.ofReal (‖F w‖ ^ p)
      ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ :=
    siegel_tail_lp_lt_top C.v₁ C.v₂ C.hdet_v C.hu₀ hY₁_pos hY₁_ge_S₀ hK₁_nn
      (tsum_nonneg hBosc_nn) hp_pos hpβ_lt1 hosc_bound hh₀_bd
  exact lt_of_le_of_lt ((lintegral_mono_set hsplit_set).trans (lintegral_union_le _ _ _))
    (ENNReal.add_lt_top.mpr ⟨hslab_lt, htail_lt⟩)

end Mo259311Asm

theorem OMA.solution : type_of% @OMA.S_mo_259311.main := by
  intro K _ _ hdeg σ₁ σ₂ hne Γ hΓ D hD f lam _ hf haut heig hl2
  obtain ⟨Y₀, hY₀, n, cusps, hcov⟩ :=
    Mo259311Red.exists_cusp_packets K hdeg σ₁ σ₂ hne Γ hΓ
  choose P hP_gt2 hP_int using fun i : Fin n =>
    Mo259311Asm.cusp_lp_lt_top hD hf haut heig hl2 (cusps i) hY₀
  let Ps : Finset ℝ := insert (4 : ℝ) (Finset.univ.image P)
  let Pmin : ℝ := Ps.min' (Finset.insert_nonempty _ _)
  have hPmin_gt2 : 2 < Pmin := by
    have hm := Finset.min'_mem Ps (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hm with h | h
    · linarith
    · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
      have hp := hP_gt2 i; dsimp only [Pmin]; rwa [← hi]
  let p : ℝ := (2 + Pmin) / 2
  have hp2 : 2 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_lt : ∀ i : Fin n, p < P i := fun i => by
    have : Pmin ≤ P i := Finset.min'_le Ps _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    dsimp only [p]; linarith
  refine ⟨p, hp2, hl2.1, ?_⟩
  rw [MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by simp [hp_pos]) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  let Φ : ℂ × ℂ → ENNReal := OMA.S_mo_259311.H2.indicator fun z => ENNReal.ofReal (‖f z‖ ^ p)
  have hH2_open : IsOpen OMA.S_mo_259311.H2 :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have hH2m : MeasurableSet OMA.S_mo_259311.H2 := hH2_open.measurableSet
  have hΦm : Measurable Φ := by
    refine measurable_of_Ioi fun a => ?_
    have hopen : IsOpen (OMA.S_mo_259311.H2 ∩ {z : ℂ × ℂ | a < ENNReal.ofReal (‖f z‖ ^ p)}) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (hf.continuousOn.norm.rpow_const
        fun _ _ => Or.inr hp_pos.le)).isOpen_inter_preimage hH2_open isOpen_Ioi
    have heq : Φ ⁻¹' Set.Ioi a =
        OMA.S_mo_259311.H2 ∩ {z | a < ENNReal.ofReal (‖f z‖ ^ p)} := by
      ext z; by_cases hz : z ∈ OMA.S_mo_259311.H2 <;> simp [Φ, hz]
    rw [heq]; exact hopen.measurableSet
  have hΦ_inv : ∀ γ ∈ Γ, ∀ z ∈ OMA.S_mo_259311.H2,
      Φ (OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ z) = Φ z := fun γ hγ z hz => by
    simp [Φ, hz, Mo259311.hilbertAct_mem_H2 σ₁ σ₂ γ hz, haut γ hγ z hz]
  let img : Fin n → Set (ℂ × ℂ) := fun i =>
    (fun w : ℂ × ℂ => (OMA.S_mo_259311.mobius (cusps i).g₁ w.1,
                       OMA.S_mo_259311.mobius (cusps i).g₂ w.2)) ''
      Mo259311Red.cuspSiegelSet (cusps i) Y₀
  have himg_m : ∀ i : Fin n, MeasurableSet (img i) := fun i => by
    let C := cusps i
    let g₁i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₁ 1 1, -C.g₁ 0 1; -C.g₁ 1 0, C.g₁ 0 0]
    let g₂i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₂ 1 1, -C.g₂ 0 1; -C.g₂ 1 0, C.g₂ 0 0]
    have hinv : ∀ {g : Matrix (Fin 2) (Fin 2) ℝ}, g.det = 1 →
        let gi := !![g 1 1, -g 0 1; -g 1 0, g 0 0]
        gi.det = 1 ∧ gi * g = 1 ∧ g * gi = 1 := fun {g} hg => by
      have hd := (Matrix.det_fin_two g).symm.trans hg
      refine ⟨by rw [Matrix.det_fin_two]; simp; linarith, ?_, ?_⟩
      all_goals ext a b; fin_cases a <;> fin_cases b <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; try linarith)
    have h1i := hinv C.hg₁; have h2i := hinv C.hg₂
    let pInv : ℂ × ℂ → ℂ × ℂ := fun z =>
      (OMA.S_mo_259311.mobius g₁i z.1, OMA.S_mo_259311.mobius g₂i z.2)
    have heq : img i = OMA.S_mo_259311.H2 ∩ pInv ⁻¹' Mo259311Red.cuspSiegelSet C Y₀ := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨⟨Mo259311.mobius_mem_UH C.hg₁ hw.1.1, Mo259311.mobius_mem_UH C.hg₂ hw.1.2⟩, ?_⟩
        have hb : pInv (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) = w := by
          dsimp only [pInv]
          rw [← Mo259311.mobius_mul C.hg₁ hw.1.1, ← Mo259311.mobius_mul C.hg₂ hw.1.2,
            h1i.2.1, h2i.2.1, Mo259311.mobius_one, Mo259311.mobius_one]
        change pInv _ ∈ Mo259311Red.cuspSiegelSet C Y₀; rwa [hb]
      · rintro ⟨hz, hw⟩
        refine ⟨pInv z, hw, ?_⟩
        dsimp only [pInv]
        rw [← Mo259311.mobius_mul h1i.1 hz.1, ← Mo259311.mobius_mul h2i.1 hz.2,
          h1i.2.2, h2i.2.2, Mo259311.mobius_one, Mo259311.mobius_one]
    rw [heq]
    exact hH2m.inter ((Mo259311Asm.measurableSet_siegelBox C.hdet_v 1 (C.u₀ ^ 2) Y₀).preimage
      (((Mo259311.mobius_measurable g₁i).comp measurable_fst).prodMk
       ((Mo259311.mobius_measurable g₂i).comp measurable_snd)))
  let S : Set (ℂ × ℂ) := ⋃ i : Fin n, img i
  have hSm : MeasurableSet S := MeasurableSet.iUnion himg_m
  have hScov : ∀ z ∈ OMA.S_mo_259311.H2, ∃ γ ∈ Γ, OMA.S_mo_259311.hilbertAct σ₁ σ₂ γ z ∈ S :=
    fun z hz => by
      obtain ⟨γ, hγ, i, w, hw, he⟩ := hcov z hz
      exact ⟨γ, hγ, Set.mem_iUnion.mpr ⟨i, w, hw, he.symm⟩⟩
  have hD_eq : ∫⁻ z in D, ‖f z‖ₑ ^ p ∂OMA.S_mo_259311.hypMeasureH2 =
      ∫⁻ z in D, Φ z ∂OMA.S_mo_259311.hypMeasureH2 :=
    MeasureTheory.setLIntegral_congr_fun hD.1 fun z hz => by
      dsimp only [Φ]
      rw [Set.indicator_of_mem (hD.2.1 hz), ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have himg_lt : ∀ i : Fin n, ∫⁻ z in img i, Φ z ∂OMA.S_mo_259311.hypMeasureH2 < ⊤ := fun i => by
    let C := cusps i
    have hmp := Mo259311.measurePreserving_prod_mobius C.hg₁ C.hg₂
    conv_lhs => rw [← MeasureTheory.lintegral_indicator (himg_m i), ← hmp.map_eq,
      MeasureTheory.lintegral_map (hΦm.indicator (himg_m i)) hmp.measurable]
    have hle : ∫⁻ w, (img i).indicator Φ
          (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2)
          ∂OMA.S_mo_259311.hypMeasureH2 ≤
        ∫⁻ w in Mo259311Red.cuspSiegelSet C Y₀,
          ENNReal.ofReal (‖f (OMA.S_mo_259311.mobius C.g₁ w.1,
                              OMA.S_mo_259311.mobius C.g₂ w.2)‖ ^ p)
          ∂OMA.S_mo_259311.hypMeasureH2 := by
      have hCm : MeasurableSet (Mo259311Red.cuspSiegelSet C Y₀) :=
        Mo259311Asm.measurableSet_siegelBox C.hdet_v 1 (C.u₀ ^ 2) Y₀
      rw [← MeasureTheory.lintegral_indicator hCm]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [MeasureTheory.ae_iff.mpr Mo259311.hypMeasureH2_compl_H2] with w hwH
      by_cases hw : w ∈ Mo259311Red.cuspSiegelSet C Y₀
      · have him : (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) ∈ img i :=
          ⟨w, hw, rfl⟩
        have hpH : (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) ∈
            OMA.S_mo_259311.H2 :=
          ⟨Mo259311.mobius_mem_UH C.hg₁ hwH.1, Mo259311.mobius_mem_UH C.hg₂ hwH.2⟩
        simp [hw, him, Φ, hpH]
      · have hnim : (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) ∉ img i := by
          rintro ⟨w', hw', he⟩
          let g₁i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₁ 1 1, -C.g₁ 0 1; -C.g₁ 1 0, C.g₁ 0 0]
          let g₂i : Matrix (Fin 2) (Fin 2) ℝ := !![C.g₂ 1 1, -C.g₂ 0 1; -C.g₂ 1 0, C.g₂ 0 0]
          have h1 : g₁i * C.g₁ = 1 := by
            have hd := (Matrix.det_fin_two C.g₁).symm.trans C.hg₁
            ext a b; fin_cases a <;> fin_cases b <;> (simp [g₁i, Matrix.mul_apply, Fin.sum_univ_two]; try linarith)
          have h2 : g₂i * C.g₂ = 1 := by
            have hd := (Matrix.det_fin_two C.g₂).symm.trans C.hg₂
            ext a b; fin_cases a <;> fin_cases b <;> (simp [g₂i, Matrix.mul_apply, Fin.sum_univ_two]; try linarith)
          have he' : (OMA.S_mo_259311.mobius C.g₁ w'.1, OMA.S_mo_259311.mobius C.g₂ w'.2) =
              (OMA.S_mo_259311.mobius C.g₁ w.1, OMA.S_mo_259311.mobius C.g₂ w.2) := he
          have ew1 : w'.1 = w.1 := by
            have := congrArg (OMA.S_mo_259311.mobius g₁i) (congrArg Prod.fst he')
            simpa only [← Mo259311.mobius_mul C.hg₁ hw'.1.1, ← Mo259311.mobius_mul C.hg₁ hwH.1,
              h1, Mo259311.mobius_one] using this
          have ew2 : w'.2 = w.2 := by
            have := congrArg (OMA.S_mo_259311.mobius g₂i) (congrArg Prod.snd he')
            simpa only [← Mo259311.mobius_mul C.hg₂ hw'.1.2, ← Mo259311.mobius_mul C.hg₂ hwH.2,
              h2, Mo259311.mobius_one] using this
          exact hw (Prod.ext ew1 ew2 ▸ hw')
        simp [hw, hnim]
    exact lt_of_le_of_lt hle (hP_int i p hp2 (hp_lt i))
  rw [hD_eq]
  have hU : ∫⁻ z in S, Φ z ∂OMA.S_mo_259311.hypMeasureH2 ≤
      ∑' i : Fin n, ∫⁻ z in img i, Φ z ∂OMA.S_mo_259311.hypMeasureH2 :=
    MeasureTheory.lintegral_iUnion_le img Φ
  refine lt_of_le_of_lt
    ((Mo259311.lintegral_fundDom_le_of_cover σ₁ σ₂ hD hSm hScov hΦm hΦ_inv).trans hU) ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => himg_lt i
