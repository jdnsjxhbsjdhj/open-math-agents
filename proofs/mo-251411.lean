import OMAStatements.S_mo_251411
import Mathlib

/-!
# Disproof of MathOverflow 251411

We construct an explicit closed-form counterexample showing that the Hermitian-Einstein metric on
a stable holomorphic vector bundle admitting a Griffiths non-negative Hermitian metric need not be
Griffiths non-negative.

* Projective manifold: `X = ℙ¹(ℂ) × ℙ¹(ℂ)` (`n = 2`), realized as `OnePoint ℂ × OnePoint ℂ` and
  Segre-embedded in `ℙ³(ℂ)`.
* First spherical harmonics: `u([z₀:z₁]) = (|z₀|² - |z₁|²) / (|z₀|² + |z₁|²) ∈ [-1, 1]` on each
  `ℙ¹(ℂ)` factor, satisfying `∂_z ∂_{z̄} u = -2 u / (1 + |z|²)²`, and `ψ(p, q) = (1/10) u(p) u(q)`.
* Polarization: `L = 𝒪(1, 1)` with Hermitian metric `h_L = e^{-2ψ} (h_FS ⊠ h_FS)` and Kähler form
  `ω = (i / 2π) F(L, h_L)`, strictly positive-definite everywhere since `|u| ≤ 1` gives diagonal
  entries `≥ 3/5` and normalized determinant `≥ 8/25 > 0`.
* Stable bundle and Griffiths non-negative metric: `E = 𝒪(1, 0)` (rank `r = 1`, hence
  `ω`-slope-stable) with `h₀ = pr₁* h_FS`, whose Chern curvature `dz ∧ dz̄ / (1 + |z|²)²` is
  Griffiths non-negative everywhere.
* Hermitian-Einstein metric: `h = e^{-ψ} h₀`, whose Chern curvature `F(E, h) = F(E, h₀) + ∂∂̄ψ`
  satisfies the exact pointwise identity `tr_ω((i / 2π) F(E, h)) = 1 · Id_E` everywhere on `X`
  (matching `λ = (2 / 1) · (∫_X c₁(E) ∧ ω) / (∫_X ω²) = 1`), yet at `x = ([1:0], [1:0])` and
  `v = (0, ∂_w)` satisfies `h(F(E, h)(v, v̄) e, ē) = -(1/5) e^{-1/10} |e|² < 0`.
-/

namespace Mo251411Disproof

open scoped Topology ComplexOrder
open MeasureTheory OMA.S_mo_251411

/-! ## Section 1: Wirtinger derivative calculus on `ℂ²` -/

lemma wirtingerDel_eq {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {L : (Fin n → ℂ) →L[ℝ] ℂ}
    {z : Fin n → ℂ} (hf : HasFDerivAt f L z) :
    wirtingerDel j f z =
      (2 : ℂ)⁻¹ * (L (Pi.single j 1) - Complex.I * L (Pi.single j Complex.I)) := by
  simp [wirtingerDel, hf.fderiv]

lemma wirtingerDbar_eq {n : ℕ} (k : Fin n) {f : (Fin n → ℂ) → ℂ} {L : (Fin n → ℂ) →L[ℝ] ℂ}
    {z : Fin n → ℂ} (hf : HasFDerivAt f L z) :
    wirtingerDbar k f z =
      (2 : ℂ)⁻¹ * (L (Pi.single k 1) + Complex.I * L (Pi.single k Complex.I)) := by
  simp [wirtingerDbar, hf.fderiv]

lemma wirtingerDel_congr {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (h : f =ᶠ[𝓝 z] g) : wirtingerDel j f z = wirtingerDel j g z := by
  simp [wirtingerDel, h.fderiv_eq]

lemma wirtingerDbar_congr {n : ℕ} (k : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (h : f =ᶠ[𝓝 z] g) : wirtingerDbar k f z = wirtingerDbar k g z := by
  simp [wirtingerDbar, h.fderiv_eq]

lemma wirtingerDel_holo {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {L : (Fin n → ℂ) →L[ℂ] ℂ}
    {z : Fin n → ℂ} (hf : HasFDerivAt f L z) :
    wirtingerDel j f z = L (Pi.single j 1) := by
  rw [wirtingerDel_eq j (hf.restrictScalars ℝ)]
  have hI : (Pi.single j Complex.I : Fin n → ℂ) = Complex.I • Pi.single j (1 : ℂ) := by
    ext l; by_cases h : l = j <;> simp [h]
  change (2 : ℂ)⁻¹ * (L (Pi.single j 1) - Complex.I * L (Pi.single j Complex.I)) = _
  rw [hI, L.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

lemma wirtingerDbar_holo {n : ℕ} (k : Fin n) {f : (Fin n → ℂ) → ℂ} {L : (Fin n → ℂ) →L[ℂ] ℂ}
    {z : Fin n → ℂ} (hf : HasFDerivAt f L z) :
    wirtingerDbar k f z = 0 := by
  rw [wirtingerDbar_eq k (hf.restrictScalars ℝ)]
  have hI : (Pi.single k Complex.I : Fin n → ℂ) = Complex.I • Pi.single k (1 : ℂ) := by
    ext l; by_cases h : l = k <;> simp [h]
  change (2 : ℂ)⁻¹ * (L (Pi.single k 1) + Complex.I * L (Pi.single k Complex.I)) = 0
  rw [hI, L.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

lemma wirtingerDel_const {n : ℕ} (j : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    wirtingerDel j (fun _ => c) z = 0 := by
  rw [wirtingerDel_eq j (hasFDerivAt_const c z)]; simp

lemma wirtingerDbar_const {n : ℕ} (k : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    wirtingerDbar k (fun _ => c) z = 0 := by
  rw [wirtingerDbar_eq k (hasFDerivAt_const c z)]; simp

lemma wirtingerDel_add {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel j (fun w => f w + g w) z = wirtingerDel j f z + wirtingerDel j g z := by
  rw [wirtingerDel_eq j (hf.hasFDerivAt.fun_add hg.hasFDerivAt),
    wirtingerDel_eq j hf.hasFDerivAt, wirtingerDel_eq j hg.hasFDerivAt]
  simp only [add_apply]; ring

lemma wirtingerDbar_add {n : ℕ} (k : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar k (fun w => f w + g w) z = wirtingerDbar k f z + wirtingerDbar k g z := by
  rw [wirtingerDbar_eq k (hf.hasFDerivAt.fun_add hg.hasFDerivAt),
    wirtingerDbar_eq k hf.hasFDerivAt, wirtingerDbar_eq k hg.hasFDerivAt]
  simp only [add_apply]; ring

lemma wirtingerDel_sub {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel j (fun w => f w - g w) z = wirtingerDel j f z - wirtingerDel j g z := by
  rw [wirtingerDel_eq j (hf.hasFDerivAt.fun_sub hg.hasFDerivAt),
    wirtingerDel_eq j hf.hasFDerivAt, wirtingerDel_eq j hg.hasFDerivAt]
  simp only [sub_apply]; ring

lemma wirtingerDbar_sub {n : ℕ} (k : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar k (fun w => f w - g w) z = wirtingerDbar k f z - wirtingerDbar k g z := by
  rw [wirtingerDbar_eq k (hf.hasFDerivAt.fun_sub hg.hasFDerivAt),
    wirtingerDbar_eq k hf.hasFDerivAt, wirtingerDbar_eq k hg.hasFDerivAt]
  simp only [sub_apply]; ring

lemma wirtingerDel_neg {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wirtingerDel j (fun w => -f w) z = -wirtingerDel j f z := by
  have : fderiv ℝ (fun w => -f w) z = -fderiv ℝ f z := fderiv_neg
  simp only [wirtingerDel, this, neg_apply]; ring

lemma wirtingerDbar_neg {n : ℕ} (k : Fin n) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wirtingerDbar k (fun w => -f w) z = -wirtingerDbar k f z := by
  have : fderiv ℝ (fun w => -f w) z = -fderiv ℝ f z := fderiv_neg
  simp only [wirtingerDbar, this, neg_apply]; ring

lemma wirtingerDel_mul {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel j (fun w => f w * g w) z =
      wirtingerDel j f z * g z + f z * wirtingerDel j g z := by
  rw [wirtingerDel_eq j (hf.hasFDerivAt.fun_mul hg.hasFDerivAt),
    wirtingerDel_eq j hf.hasFDerivAt, wirtingerDel_eq j hg.hasFDerivAt]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma wirtingerDbar_mul {n : ℕ} (k : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDbar k (fun w => f w * g w) z =
      wirtingerDbar k f z * g z + f z * wirtingerDbar k g z := by
  rw [wirtingerDbar_eq k (hf.hasFDerivAt.fun_mul hg.hasFDerivAt),
    wirtingerDbar_eq k hf.hasFDerivAt, wirtingerDbar_eq k hg.hasFDerivAt]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma wirtingerDel_const_mul {n : ℕ} (j : Fin n) (c : ℂ) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDel j (fun w => c * f w) z = c * wirtingerDel j f z := by
  rw [wirtingerDel_mul j (differentiableAt_const c) hf, wirtingerDel_const, zero_mul, zero_add]

lemma wirtingerDbar_const_mul {n : ℕ} (k : Fin n) (c : ℂ) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDbar k (fun w => c * f w) z = c * wirtingerDbar k f z := by
  rw [wirtingerDbar_mul k (differentiableAt_const c) hf, wirtingerDbar_const, zero_mul, zero_add]

lemma hasFDerivAt_inv_comp {n : ℕ} {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    HasFDerivAt (fun w => (f w)⁻¹)
      (((ContinuousLinearMap.toSpanSingleton ℂ (-(f z ^ 2)⁻¹)).restrictScalars ℝ).comp
        (fderiv ℝ f z)) z :=
  (((hasDerivAt_inv hz).hasFDerivAt).restrictScalars ℝ).comp z hf.hasFDerivAt

lemma wirtingerDel_inv {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    wirtingerDel j (fun w => (f w)⁻¹) z = -(wirtingerDel j f z) / (f z) ^ 2 := by
  rw [wirtingerDel_eq j (hasFDerivAt_inv_comp hf hz), wirtingerDel_eq j hf.hasFDerivAt]
  change (2 : ℂ)⁻¹ * ((fderiv ℝ f z (Pi.single j 1)) • (-(f z ^ 2)⁻¹) -
    Complex.I * ((fderiv ℝ f z (Pi.single j Complex.I)) • (-(f z ^ 2)⁻¹))) = _
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

lemma wirtingerDbar_inv {n : ℕ} (k : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    wirtingerDbar k (fun w => (f w)⁻¹) z = -(wirtingerDbar k f z) / (f z) ^ 2 := by
  rw [wirtingerDbar_eq k (hasFDerivAt_inv_comp hf hz), wirtingerDbar_eq k hf.hasFDerivAt]
  change (2 : ℂ)⁻¹ * ((fderiv ℝ f z (Pi.single k 1)) • (-(f z ^ 2)⁻¹) +
    Complex.I * ((fderiv ℝ f z (Pi.single k Complex.I)) • (-(f z ^ 2)⁻¹))) = _
  simp only [smul_eq_mul, div_eq_mul_inv]; ring

lemma wirtingerDel_div {n : ℕ} (j : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) :
    wirtingerDel j (fun w => f w / g w) z =
      (wirtingerDel j f z * g z - f z * wirtingerDel j g z) / (g z) ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [wirtingerDel_mul j hf (hg.fun_inv hz), wirtingerDel_inv j hg hz]
  field_simp; ring

lemma wirtingerDbar_div {n : ℕ} (k : Fin n) {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) :
    wirtingerDbar k (fun w => f w / g w) z =
      (wirtingerDbar k f z * g z - f z * wirtingerDbar k g z) / (g z) ^ 2 := by
  simp only [div_eq_mul_inv]
  rw [wirtingerDbar_mul k hf (hg.fun_inv hz), wirtingerDbar_inv k hg hz]
  field_simp; ring

lemma wirtingerDel_exp {n : ℕ} (j : Fin n) {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDel j (fun w => Complex.exp (f w)) z =
      Complex.exp (f z) * wirtingerDel j f z := by
  have hc := (((Complex.hasDerivAt_exp (f z)).hasFDerivAt).restrictScalars ℝ).comp z hf.hasFDerivAt
  change wirtingerDel j (Complex.exp ∘ f) z = _
  rw [wirtingerDel_eq j hc, wirtingerDel_eq j hf.hasFDerivAt]
  change (2 : ℂ)⁻¹ * ((fderiv ℝ f z (Pi.single j 1)) • Complex.exp (f z) -
    Complex.I * ((fderiv ℝ f z (Pi.single j Complex.I)) • Complex.exp (f z))) = _
  simp only [smul_eq_mul]; ring

lemma wirtingerDel_coord {n : ℕ} (j l : Fin n) (z : Fin n → ℂ) :
    wirtingerDel j (fun w => w l) z = if l = j then 1 else 0 := by
  rw [wirtingerDel_holo j (hasFDerivAt_apply l z)]
  simp [Pi.single_apply]

lemma wirtingerDbar_coord {n : ℕ} (k l : Fin n) (z : Fin n → ℂ) :
    wirtingerDbar k (fun w => w l) z = 0 :=
  wirtingerDbar_holo k (hasFDerivAt_apply l z)

lemma hasFDerivAt_star_coord {n : ℕ} (l : Fin n) (z : Fin n → ℂ) :
    HasFDerivAt (fun w : Fin n → ℂ => star (w l))
      (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj (R := ℝ) l)) z :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_apply l z)

lemma wirtingerDel_star_coord {n : ℕ} (j l : Fin n) (z : Fin n → ℂ) :
    wirtingerDel j (fun w => star (w l)) z = 0 := by
  rw [wirtingerDel_eq j (hasFDerivAt_star_coord l z)]
  by_cases h : l = j
  · subst h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_one, Complex.conj_I, mul_neg, Complex.I_mul_I]; ring
  · simp [Pi.single_eq_of_ne h]

lemma wirtingerDbar_star_coord {n : ℕ} (k l : Fin n) (z : Fin n → ℂ) :
    wirtingerDbar k (fun w => star (w l)) z = if l = k then 1 else 0 := by
  rw [wirtingerDbar_eq k (hasFDerivAt_star_coord l z)]
  by_cases h : l = k
  · subst h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_one, Complex.conj_I, mul_neg, Complex.I_mul_I, ↓reduceIte]; norm_num
  · simp [h]

/-! ## Section 2: First spherical harmonic `u₀` and explicit Wirtinger derivatives -/

/-- `A₀(z) = 1 + ‖z‖² ≥ 1`. -/
noncomputable def A0 (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2

/-- First spherical harmonic `u₀(z) = (1 - ‖z‖²) / (1 + ‖z‖²) ∈ [-1, 1]` on `ℂ ⊆ ℙ¹(ℂ)`. -/
noncomputable def u0 (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)

lemma A0_pos (z : ℂ) : 0 < A0 z := by unfold A0; positivity

lemma A0_ne_zero (z : ℂ) : A0 z ≠ 0 := (A0_pos z).ne'

lemma A0_coe_ne_zero (z : ℂ) : (A0 z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A0_ne_zero z)

lemma norm_sq_coe (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]

lemma norm_sq_coe' (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  simpa using norm_sq_coe z

lemma A0_coe (z : ℂ) : (A0 z : ℂ) = 1 + z * star z := by
  unfold A0; rw [Complex.ofReal_add, Complex.ofReal_one, norm_sq_coe]

lemma u0_coe (z : ℂ) : (u0 z : ℂ) = (1 - z * star z) / (A0 z : ℂ) := by
  unfold u0; rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, norm_sq_coe]; rfl

lemma abs_u0_le_one (z : ℂ) : |u0 z| ≤ 1 := by
  rw [u0, abs_div, abs_of_pos (by positivity : 0 < 1 + ‖z‖ ^ 2),
    div_le_one (by positivity : 0 < 1 + ‖z‖ ^ 2), abs_le]
  have h : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖
  constructor <;> linarith

lemma four_norm_sq_div_A0_sq (z : ℂ) :
    4 * ‖z‖ ^ 2 / (A0 z) ^ 2 = 1 - (u0 z) ^ 2 := by
  have h : A0 z ≠ 0 := A0_ne_zero z
  unfold u0 A0 at *
  field_simp
  ring

lemma A0_inv {z : ℂ} (hz : z ≠ 0) : A0 z⁻¹ = A0 z / ‖z‖ ^ 2 := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  unfold A0; rw [norm_inv, inv_pow]; field_simp; ring

lemma u0_inv {z : ℂ} (hz : z ≠ 0) : u0 z⁻¹ = -u0 z := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (‖z‖ ^ 2)⁻¹ ≠ 0 := by positivity
  unfold u0; rw [norm_inv, inv_pow]; field_simp; ring

lemma contDiff_norm_sq : ContDiff ℝ ⊤ (fun z : ℂ => ‖z‖ ^ 2) := by
  have h : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => z.re * z.re + z.im * z.im := by
    ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

lemma contDiff_A0 : ContDiff ℝ ⊤ A0 := contDiff_const.add contDiff_norm_sq

lemma contDiff_u0 : ContDiff ℝ ⊤ u0 :=
  (contDiff_const.sub contDiff_norm_sq).div contDiff_A0 (fun z => A0_ne_zero z)

lemma diffAt_coord (l : Fin 2) (z : Fin 2 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 2 → ℂ => w l) z :=
  differentiableAt_apply (𝕜 := ℝ) l z

lemma diffAt_star_coord (l : Fin 2) (z : Fin 2 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 2 → ℂ => star (w l)) z :=
  (hasFDerivAt_star_coord l z).differentiableAt

lemma diffAt_A0 (l : Fin 2) (z : Fin 2 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 2 → ℂ => (A0 (w l) : ℂ)) z := by
  simp_rw [A0_coe]
  exact (differentiableAt_const (1 : ℂ)).fun_add ((diffAt_coord l z).fun_mul (diffAt_star_coord l z))

lemma diffAt_fun_div {f g : (Fin 2 → ℂ) → ℂ}
    {z : Fin 2 → ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) :
    DifferentiableAt ℝ (fun w => f w / g w) z :=
  (hf.fun_mul (hg.fun_inv hz)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => (div_eq_mul_inv (f w) (g w)).symm)

lemma diffAt_fun_divC {f g : (Fin 2 → ℂ) → ℂ}
    {z : Fin 2 → ℂ} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hz : g z ≠ 0) :
    DifferentiableAt ℂ (fun w => f w / g w) z :=
  (hf.fun_mul (hg.fun_inv hz)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => (div_eq_mul_inv (f w) (g w)).symm)

lemma diffAt_A0_pow (p : ℕ) (l : Fin 2) (z : Fin 2 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 2 → ℂ => (A0 (w l) : ℂ) ^ p) z :=
  DifferentiableAt.pow (diffAt_A0 l z) p

lemma diffAt_u0 (l : Fin 2) (z : Fin 2 → ℂ) :
    DifferentiableAt ℝ (fun w : Fin 2 → ℂ => (u0 (w l) : ℂ)) z := by
  simp_rw [u0_coe]
  simpa only [div_eq_mul_inv] using
    ((differentiableAt_const (1 : ℂ)).fun_sub
      ((diffAt_coord l z).fun_mul (diffAt_star_coord l z))).fun_mul
      ((diffAt_A0 l z).fun_inv (A0_coe_ne_zero (z l)))

lemma wirtingerDel_A0 (j l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDel j (fun w => (A0 (w l) : ℂ)) z = if l = j then star (z l) else 0 := by
  simp_rw [A0_coe]
  rw [wirtingerDel_add j (differentiableAt_const (1 : ℂ))
      ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)),
    wirtingerDel_const, zero_add,
    wirtingerDel_mul j (diffAt_coord l z) (diffAt_star_coord l z),
    wirtingerDel_coord, wirtingerDel_star_coord]
  by_cases h : l = j <;> simp [h]

lemma wirtingerDbar_A0 (k l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDbar k (fun w => (A0 (w l) : ℂ)) z = if l = k then z l else 0 := by
  simp_rw [A0_coe]
  rw [wirtingerDbar_add k (differentiableAt_const (1 : ℂ))
      ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)),
    wirtingerDbar_const, zero_add,
    wirtingerDbar_mul k (diffAt_coord l z) (diffAt_star_coord l z),
    wirtingerDbar_coord, wirtingerDbar_star_coord]
  by_cases h : l = k <;> simp [h]

lemma wirtingerDel_A0_sq (j l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDel j (fun w => (A0 (w l) : ℂ) ^ 2) z =
      if l = j then 2 * (A0 (z l) : ℂ) * star (z l) else 0 := by
  have hsq : (fun w : Fin 2 → ℂ => (A0 (w l) : ℂ) ^ 2) =
      fun w => (A0 (w l) : ℂ) * (A0 (w l) : ℂ) := by ext w; ring
  rw [hsq, wirtingerDel_mul j (diffAt_A0 l z) (diffAt_A0 l z), wirtingerDel_A0]
  by_cases h : l = j <;> simp [h]; ring

lemma wirtingerDbar_A0_sq (k l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDbar k (fun w => (A0 (w l) : ℂ) ^ 2) z =
      if l = k then 2 * (A0 (z l) : ℂ) * z l else 0 := by
  have hsq : (fun w : Fin 2 → ℂ => (A0 (w l) : ℂ) ^ 2) =
      fun w => (A0 (w l) : ℂ) * (A0 (w l) : ℂ) := by ext w; ring
  rw [hsq, wirtingerDbar_mul k (diffAt_A0 l z) (diffAt_A0 l z), wirtingerDbar_A0]
  by_cases h : l = k <;> simp [h]; ring

lemma wirtingerDel_u0 (j l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDel j (fun w => (u0 (w l) : ℂ)) z =
      if l = j then -2 * star (z l) / (A0 (z l) : ℂ) ^ 2 else 0 := by
  simp_rw [u0_coe]
  rw [wirtingerDel_div j
      ((differentiableAt_const (1 : ℂ)).fun_sub ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)))
      (diffAt_A0 l z) (A0_coe_ne_zero (z l)),
    wirtingerDel_sub j (differentiableAt_const (1 : ℂ))
      ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)),
    wirtingerDel_const, wirtingerDel_mul j (diffAt_coord l z) (diffAt_star_coord l z),
    wirtingerDel_coord, wirtingerDel_star_coord, wirtingerDel_A0]
  by_cases h : l = j
  · simp only [h, ↓reduceIte, A0_coe]; congr 1; ring
  · simp [h]

lemma wirtingerDbar_u0 (k l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDbar k (fun w => (u0 (w l) : ℂ)) z =
      if l = k then -2 * z l / (A0 (z l) : ℂ) ^ 2 else 0 := by
  simp_rw [u0_coe]
  rw [wirtingerDbar_div k
      ((differentiableAt_const (1 : ℂ)).fun_sub ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)))
      (diffAt_A0 l z) (A0_coe_ne_zero (z l)),
    wirtingerDbar_sub k (differentiableAt_const (1 : ℂ))
      ((diffAt_coord l z).fun_mul (diffAt_star_coord l z)),
    wirtingerDbar_const, wirtingerDbar_mul k (diffAt_coord l z) (diffAt_star_coord l z),
    wirtingerDbar_coord, wirtingerDbar_star_coord, wirtingerDbar_A0]
  by_cases h : l = k
  · simp only [h, ↓reduceIte, A0_coe]; congr 1; ring
  · simp [h]

lemma wirtingerDbar_del_u0 (j k l : Fin 2) (z : Fin 2 → ℂ) :
    wirtingerDbar k (fun w => wirtingerDel j (fun v => (u0 (v l) : ℂ)) w) z =
      if l = j ∧ l = k then -2 * (u0 (z l) : ℂ) / (A0 (z l) : ℂ) ^ 2 else 0 := by
  simp_rw [wirtingerDel_u0]
  by_cases hlj : l = j
  · subst hlj; simp only [↓reduceIte, true_and]
    have hA2 : (A0 (z l) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (A0_coe_ne_zero (z l))
    have hA : (A0 (z l) : ℂ) ≠ 0 := A0_coe_ne_zero (z l)
    rw [wirtingerDbar_div k ((differentiableAt_const (-2 : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0_pow 2 l z) hA2,
      wirtingerDbar_const_mul k (-2) (diffAt_star_coord l z),
      wirtingerDbar_star_coord, wirtingerDbar_A0_sq]
    by_cases hlk : l = k
    · simp only [hlk, ↓reduceIte, u0_coe]
      rw [A0_coe]; field_simp; ring
    · simp [hlk]
  · simp [hlj, wirtingerDbar_const]

/-- Closed-form `(j, k)`-entry of the Chern curvature of a metric
`H(w) = exp(-c · u₀(w₀) u₀(w₁)) · A₀(w₀)^{-p} · A₀(w₁)^{-q}` on `ℂ²`. -/
noncomputable def modelCurv (p q c : ℝ) (z : Fin 2 → ℂ) (j k : Fin 2) : ℂ :=
  match j, k with
  | 0, 0 => ((p - 2 * c * u0 (z 0) * u0 (z 1) : ℝ) : ℂ) / (A0 (z 0) : ℂ) ^ 2
  | 0, 1 => (4 * (c : ℂ) * star (z 0) * z 1) / ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2)
  | 1, 0 => (4 * (c : ℂ) * z 0 * star (z 1)) / ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2)
  | 1, 1 => ((q - 2 * c * u0 (z 0) * u0 (z 1) : ℝ) : ℂ) / (A0 (z 1) : ℂ) ^ 2

/-- Local scalar Hermitian metric factor `exp(-c u₀(w₀) u₀(w₁)) / (A₀(w₀)^p A₀(w₁)^q)`. -/
noncomputable def modelMetricVal (p q : ℕ) (c : ℝ) (w : Fin 2 → ℂ) : ℝ :=
  Real.exp (-c * u0 (w 0) * u0 (w 1)) / (A0 (w 0) ^ p * A0 (w 1) ^ q)

lemma modelMetricVal_pos (p q : ℕ) (c : ℝ) (w : Fin 2 → ℂ) : 0 < modelMetricVal p q c w := by
  unfold modelMetricVal
  exact div_pos (Real.exp_pos _) (mul_pos (pow_pos (A0_pos _) p) (pow_pos (A0_pos _) q))

lemma matrix_fin1_inv (a : ℂ) :
    (Matrix.of fun _ _ : Fin 1 => a)⁻¹ = Matrix.of fun _ _ : Fin 1 => a⁻¹ := by
  ext i j; fin_cases i; fin_cases j
  by_cases ha : a = 0
  · simp [ha]
  · simp

lemma wirtingerDel_pow_A0 (p : ℕ) (j l : Fin 2) (w : Fin 2 → ℂ) :
    wirtingerDel j (fun v => (A0 (v l) : ℂ) ^ p) w =
      (p : ℂ) * (A0 (w l) : ℂ) ^ (p - 1) * wirtingerDel j (fun v => (A0 (v l) : ℂ)) w := by
  induction p with
  | zero => simp [wirtingerDel_const]
  | succ m ih =>
      simp_rw [pow_succ]
      rw [wirtingerDel_mul j (diffAt_A0_pow m l w) (diffAt_A0 l w), ih]
      cases m with
      | zero => simp
      | succ r => simp [pow_succ, Nat.cast_succ]; ring

lemma log_del_modelMetric (p q : ℕ) (c : ℝ) (j : Fin 2) (w : Fin 2 → ℂ) :
    ((modelMetricVal p q c w : ℂ))⁻¹ *
        wirtingerDel j (fun v => (modelMetricVal p q c v : ℂ)) w =
      -(c : ℂ) * wirtingerDel j (fun v => (u0 (v 0) : ℂ) * (u0 (v 1) : ℂ)) w -
        (if (0 : Fin 2) = j then (p : ℂ) * star (w 0) / (A0 (w 0) : ℂ) else 0) -
        (if (1 : Fin 2) = j then (q : ℂ) * star (w 1) / (A0 (w 1) : ℂ) else 0) := by
  have hcoe : ∀ v : Fin 2 → ℂ, (modelMetricVal p q c v : ℂ) =
      Complex.exp (-(c : ℂ) * ((u0 (v 0) : ℂ) * (u0 (v 1) : ℂ))) *
        ((A0 (v 0) : ℂ) ^ p)⁻¹ * ((A0 (v 1) : ℂ) ^ q)⁻¹ := by
    intro v; unfold modelMetricVal
    push_cast [Complex.ofReal_exp, div_eq_mul_inv, mul_inv]
    ring_nf
  simp_rw [hcoe]
  have hdu : DifferentiableAt ℝ (fun v : Fin 2 → ℂ => (u0 (v 0) : ℂ) * (u0 (v 1) : ℂ)) w :=
    (diffAt_u0 0 w).fun_mul (diffAt_u0 1 w)
  have hde : DifferentiableAt ℝ
      (fun v : Fin 2 → ℂ => Complex.exp (-(c : ℂ) * ((u0 (v 0) : ℂ) * (u0 (v 1) : ℂ)))) w :=
    (((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp w
      ((differentiableAt_const (-(c : ℂ))).fun_mul hdu))
  have hA0w : (A0 (w 0) : ℂ) ≠ 0 := A0_coe_ne_zero (w 0)
  have hA1w : (A0 (w 1) : ℂ) ≠ 0 := A0_coe_ne_zero (w 1)
  have hd0 : DifferentiableAt ℝ (fun v : Fin 2 → ℂ => ((A0 (v 0) : ℂ) ^ p)⁻¹) w :=
    (diffAt_A0_pow p 0 w).fun_inv (pow_ne_zero p hA0w)
  have hd1 : DifferentiableAt ℝ (fun v : Fin 2 → ℂ => ((A0 (v 1) : ℂ) ^ q)⁻¹) w :=
    (diffAt_A0_pow q 1 w).fun_inv (pow_ne_zero q hA1w)
  have hew : Complex.exp (-(c : ℂ) * ((u0 (w 0) : ℂ) * (u0 (w 1) : ℂ))) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [wirtingerDel_mul j (hde.fun_mul hd0) hd1, wirtingerDel_mul j hde hd0,
    wirtingerDel_exp j ((differentiableAt_const (-(c : ℂ))).fun_mul hdu),
    wirtingerDel_const_mul j (-(c : ℂ)) hdu,
    wirtingerDel_inv j (diffAt_A0_pow p 0 w) (pow_ne_zero p hA0w),
    wirtingerDel_inv j (diffAt_A0_pow q 1 w) (pow_ne_zero q hA1w),
    wirtingerDel_pow_A0, wirtingerDel_pow_A0, wirtingerDel_A0, wirtingerDel_A0]
  have hp_simp : ∀ s : ℂ, (p : ℂ) * (A0 (w 0) : ℂ) ^ (p - 1) * s * (A0 (w 0) : ℂ) ^ p /
      ((A0 (w 0) : ℂ) ^ p) ^ 2 = (p : ℂ) * s / (A0 (w 0) : ℂ) := by
    intro s; cases p with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
  have hq_simp : ∀ s : ℂ, (q : ℂ) * (A0 (w 1) : ℂ) ^ (q - 1) * s * (A0 (w 1) : ℂ) ^ q /
      ((A0 (w 1) : ℂ) ^ q) ^ 2 = (q : ℂ) * s / (A0 (w 1) : ℂ) := by
    intro s; cases q with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
  have hA0p : (A0 (w 0) : ℂ) ^ p ≠ 0 := pow_ne_zero p hA0w
  have hA1q : (A0 (w 1) : ℂ) ^ q ≠ 0 := pow_ne_zero q hA1w
  have h10 : ¬((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  have h01 : ¬((0 : Fin 2) = 1) := Fin.zero_ne_one
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, h10, mul_zero, neg_zero, zero_div, sub_zero]
    rw [← hp_simp (star (w 0))]
    field_simp; ring
  · simp only [Fin.mk_one, ↓reduceIte, h01, mul_zero, neg_zero, zero_div, sub_zero]
    rw [← hq_simp (star (w 1))]
    field_simp; ring

lemma chernCurvature_model (p q : ℕ) (c : ℝ) (j k : Fin 2) (z : Fin 2 → ℂ) :
    chernCurvatureFromMat
        (fun w => Matrix.of fun _ _ : Fin 1 => (modelMetricVal p q c w : ℂ)) j k z 0 0 =
      modelCurv p q c z j k := by
  simp only [chernCurvatureFromMat, Matrix.neg_apply, matDbar, Matrix.of_apply]
  have hentry : (fun w : Fin 2 → ℂ =>
      ((Matrix.of fun _ _ : Fin 1 => (modelMetricVal p q c w : ℂ))⁻¹ *
        matDel j (fun v => Matrix.of fun _ _ : Fin 1 => (modelMetricVal p q c v : ℂ)) w) 0 0) =
      fun w => ((modelMetricVal p q c w : ℂ))⁻¹ *
        wirtingerDel j (fun v => (modelMetricVal p q c v : ℂ)) w := by
    ext w
    rw [matrix_fin1_inv, Matrix.mul_apply, Fin.sum_univ_one]
    simp [matDel]
  rw [hentry]
  simp_rw [log_del_modelMetric]
  have hdu_eq : ∀ w : Fin 2 → ℂ,
      wirtingerDel j (fun v => (u0 (v 0) : ℂ) * (u0 (v 1) : ℂ)) w =
        wirtingerDel j (fun v => (u0 (v 0) : ℂ)) w * (u0 (w 1) : ℂ) +
          (u0 (w 0) : ℂ) * wirtingerDel j (fun v => (u0 (v 1) : ℂ)) w :=
    fun w => wirtingerDel_mul j (diffAt_u0 0 w) (diffAt_u0 1 w)
  simp_rw [hdu_eq]
  have hbar_log : ∀ l : Fin 2, (r : ℕ) →
      wirtingerDbar k (fun w => (r : ℂ) * star (w l) / (A0 (w l) : ℂ)) z =
        if l = k then (r : ℂ) / (A0 (z l) : ℂ) ^ 2 else 0 := by
    intro l r
    rw [wirtingerDbar_div k ((differentiableAt_const (r : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0 l z) (A0_coe_ne_zero (z l)),
      wirtingerDbar_const_mul k (r : ℂ) (diffAt_star_coord l z),
      wirtingerDbar_star_coord, wirtingerDbar_A0]
    by_cases h : l = k
    · simp only [h, ↓reduceIte]; congr 1; rw [A0_coe]; ring
    · simp [h]
  have hd_del_u : ∀ l : Fin 2,
      DifferentiableAt ℝ (fun w => wirtingerDel j (fun v => (u0 (v l) : ℂ)) w) z := by
    intro l; simp_rw [wirtingerDel_u0]
    by_cases h : l = j
    · subst h; simp only [↓reduceIte]
      exact diffAt_fun_div ((differentiableAt_const (-2 : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0_pow 2 l z) (pow_ne_zero 2 (A0_coe_ne_zero (z l)))
    · simp only [h, ↓reduceIte]; exact differentiableAt_const (0 : ℂ)
  have hd_sum : DifferentiableAt ℝ
      (fun w => wirtingerDel j (fun v => (u0 (v 0) : ℂ)) w * (u0 (w 1) : ℂ) +
        (u0 (w 0) : ℂ) * wirtingerDel j (fun v => (u0 (v 1) : ℂ)) w) z :=
    ((hd_del_u 0).fun_mul (diffAt_u0 1 z)).fun_add ((diffAt_u0 0 z).fun_mul (hd_del_u 1))
  have hd_t : ∀ (l : Fin 2) (r : ℕ),
      DifferentiableAt ℝ (fun w => if l = j then (r : ℂ) * star (w l) / (A0 (w l) : ℂ) else 0) z := by
    intro l r; by_cases h : l = j
    · subst h; simp only [↓reduceIte]
      exact diffAt_fun_div ((differentiableAt_const (r : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0 l z) (A0_coe_ne_zero (z l))
    · simp only [h, ↓reduceIte]; exact differentiableAt_const (0 : ℂ)
  rw [wirtingerDbar_sub k (((differentiableAt_const (-(c : ℂ))).fun_mul hd_sum).fun_sub (hd_t 0 p)) (hd_t 1 q),
    wirtingerDbar_sub k ((differentiableAt_const (-(c : ℂ))).fun_mul hd_sum) (hd_t 0 p),
    wirtingerDbar_const_mul k (-(c : ℂ)) hd_sum,
    wirtingerDbar_add k ((hd_del_u 0).fun_mul (diffAt_u0 1 z)) ((diffAt_u0 0 z).fun_mul (hd_del_u 1)),
    wirtingerDbar_mul k (hd_del_u 0) (diffAt_u0 1 z),
    wirtingerDbar_mul k (diffAt_u0 0 z) (hd_del_u 1),
    wirtingerDbar_del_u0, wirtingerDbar_del_u0,
    wirtingerDel_u0, wirtingerDel_u0, wirtingerDbar_u0, wirtingerDbar_u0]
  have hA0 : (A0 (z 0) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (A0_coe_ne_zero (z 0))
  have hA1 : (A0 (z 1) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (A0_coe_ne_zero (z 1))
  have hA0s : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero (z 0)
  have hA1s : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero (z 1)
  have h10 : ¬((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  have h01 : ¬((0 : Fin 2) = 1) := Fin.zero_ne_one
  have hbar_t : ∀ (l : Fin 2) (r : ℕ),
      wirtingerDbar k (fun w => if l = j then (r : ℂ) * star (w l) / (A0 (w l) : ℂ) else 0) z =
        if l = j then (if l = k then (r : ℂ) / (A0 (z l) : ℂ) ^ 2 else 0) else 0 := by
    intro l r; by_cases h : l = j
    · simp only [h, ↓reduceIte]; exact hbar_log j r
    · simp only [h, ↓reduceIte, wirtingerDbar_const]
  rw [hbar_t 0 p, hbar_t 1 q]
  fin_cases j <;> fin_cases k <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, modelCurv, ↓reduceIte, h10, h01,
       and_self, and_false, false_and]
     push_cast; field_simp [hA0, hA1, hA0s, hA1s]; ring)

/-- Gauge invariance of rank-1 Chern curvature under `H'(w) = ‖g(w)‖² · H(w)` for nonvanishing
holomorphic `g`. -/
lemma chernCurvature_rank1_holo_gauge {H H' g : (Fin 2 → ℂ) → ℂ} {z : Fin 2 → ℂ}
    (hH_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ H w)
    (hH_ne : ∀ᶠ w in 𝓝 z, H w ≠ 0)
    (hlog_diff : ∀ j : Fin 2, DifferentiableAt ℝ (fun w => (H w)⁻¹ * wirtingerDel j H w) z)
    (hg_holo : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w)
    (hg_der_holo : ∀ j : Fin 2, DifferentiableAt ℂ (fun w => fderiv ℂ g w (Pi.single j 1)) z)
    (hg_ne : ∀ᶠ w in 𝓝 z, g w ≠ 0)
    (hrel : ∀ᶠ w in 𝓝 z, H' w = (g w * star (g w)) * H w)
    (j k : Fin 2) :
    chernCurvatureFromMat (fun w => Matrix.of fun _ _ : Fin 1 => H' w) j k z =
      chernCurvatureFromMat (fun w => Matrix.of fun _ _ : Fin 1 => H w) j k z := by
  ext a b; fin_cases a; fin_cases b
  simp only [chernCurvatureFromMat, Matrix.neg_apply, matDbar, Matrix.of_apply]
  congr 1
  have hlog : (fun w =>
      ((Matrix.of fun _ _ : Fin 1 => H' w)⁻¹ *
        matDel j (fun v => Matrix.of fun _ _ : Fin 1 => H' v) w) 0 0) =ᶠ[𝓝 z]
      fun w => ((Matrix.of fun _ _ : Fin 1 => H w)⁻¹ *
        matDel j (fun v => Matrix.of fun _ _ : Fin 1 => H v) w) 0 0 +
        (g w)⁻¹ * (fderiv ℂ g w (Pi.single j 1)) := by
    filter_upwards [hH_diff, hH_ne, hg_holo, hg_ne, hrel.eventually_nhds] with w hHd hHn hgh hgn hr
    simp only [matrix_fin1_inv, Matrix.mul_apply, Fin.sum_univ_one, matDel, Matrix.of_apply]
    rw [wirtingerDel_congr j hr, hr.self_of_nhds]
    have hgdR : DifferentiableAt ℝ g w := hgh.restrictScalars ℝ
    have hgsd : DifferentiableAt ℝ (fun v => star (g v)) w :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w hgdR.hasFDerivAt).differentiableAt
    have hdel_star : wirtingerDel j (fun v => star (g v)) w = 0 := by
      have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w
        (hgh.hasFDerivAt.restrictScalars ℝ)
      change wirtingerDel j (⇑Complex.conjCLE.toContinuousLinearMap ∘ g) w = 0
      rw [wirtingerDel_eq j hc]
      have hI : (Pi.single j Complex.I : Fin 2 → ℂ) = Complex.I • Pi.single j (1 : ℂ) := by
        ext l; by_cases hl : l = j <;> simp [hl]
      change (2 : ℂ)⁻¹ * (star (fderiv ℂ g w (Pi.single j 1)) -
        Complex.I * star (fderiv ℂ g w (Pi.single j Complex.I))) = 0
      rw [hI, (fderiv ℂ g w).map_smul, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_I]
      have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc (2 : ℂ)⁻¹ * ((starRingEnd ℂ) ((fderiv ℂ g w) (Pi.single j 1)) -
            Complex.I * ((starRingEnd ℂ) ((fderiv ℂ g w) (Pi.single j 1)) * -Complex.I))
          = (2 : ℂ)⁻¹ * ((1 - Complex.I * (-Complex.I)) *
              (starRingEnd ℂ) ((fderiv ℂ g w) (Pi.single j 1))) := by ring
        _ = 0 := by rw [hII, sub_self, zero_mul, mul_zero]
    rw [wirtingerDel_mul j (hgdR.fun_mul hgsd) hHd, wirtingerDel_mul j hgdR hgsd,
      wirtingerDel_holo j hgh.hasFDerivAt, hdel_star]
    have hsn : star (g w) ≠ 0 := star_ne_zero.mpr hgn
    field_simp
    ring
  change wirtingerDbar k (fun w => ((Matrix.of fun _ _ : Fin 1 => H' w)⁻¹ *
      matDel j (fun v => Matrix.of fun _ _ : Fin 1 => H' v) w) 0 0) z = _
  rw [wirtingerDbar_congr k hlog]
  have hder_holo : DifferentiableAt ℂ (fun w => fderiv ℂ g w (Pi.single j 1)) z := hg_der_holo j
  have hterm_holo : DifferentiableAt ℂ (fun w => (g w)⁻¹ * fderiv ℂ g w (Pi.single j 1)) z :=
    ((hg_holo.self_of_nhds).fun_inv (hg_ne.self_of_nhds)).fun_mul hder_holo
  have hlogH_diff : DifferentiableAt ℝ (fun w =>
      ((Matrix.of fun _ _ : Fin 1 => H w)⁻¹ *
        matDel j (fun v => Matrix.of fun _ _ : Fin 1 => H v) w) 0 0) z := by
    have heq : (fun w => ((Matrix.of fun _ _ : Fin 1 => H w)⁻¹ *
        matDel j (fun v => Matrix.of fun _ _ : Fin 1 => H v) w) 0 0) =
        fun w => (H w)⁻¹ * wirtingerDel j H w := by
      ext w; simp [Matrix.mul_apply, matDel]
    rw [heq]; exact hlog_diff j
  rw [wirtingerDbar_add k hlogH_diff (hterm_holo.restrictScalars ℝ),
    wirtingerDbar_holo k hterm_holo.hasFDerivAt, add_zero]
  rfl

lemma diffAt_log_del_model (p q : ℕ) (c : ℝ) (z : Fin 2 → ℂ) (j : Fin 2) :
    DifferentiableAt ℝ (fun w => ((modelMetricVal p q c w : ℂ))⁻¹ *
      wirtingerDel j (fun v => (modelMetricVal p q c v : ℂ)) w) z := by
  simp_rw [log_del_modelMetric]
  have hdu : ∀ w : Fin 2 → ℂ,
      wirtingerDel j (fun v => (u0 (v 0) : ℂ) * (u0 (v 1) : ℂ)) w =
        wirtingerDel j (fun v => (u0 (v 0) : ℂ)) w * (u0 (w 1) : ℂ) +
          (u0 (w 0) : ℂ) * wirtingerDel j (fun v => (u0 (v 1) : ℂ)) w :=
    fun w => wirtingerDel_mul j (diffAt_u0 0 w) (diffAt_u0 1 w)
  simp_rw [hdu, wirtingerDel_u0]
  have hd_del : ∀ l : Fin 2, DifferentiableAt ℝ
      (fun w : Fin 2 → ℂ => if l = j then -2 * star (w l) / (A0 (w l) : ℂ) ^ 2 else 0) z := by
    intro l; by_cases h : l = j
    · subst h; simp only [↓reduceIte]
      exact diffAt_fun_div ((differentiableAt_const (-2 : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0_pow 2 l z) (pow_ne_zero 2 (A0_coe_ne_zero _))
    · simp only [h, ↓reduceIte]; exact differentiableAt_const (0 : ℂ)
  have hd_t : ∀ (l : Fin 2) (r : ℕ), DifferentiableAt ℝ
      (fun w : Fin 2 → ℂ => if l = j then (r : ℂ) * star (w l) / (A0 (w l) : ℂ) else 0) z := by
    intro l r; by_cases h : l = j
    · subst h; simp only [↓reduceIte]
      exact diffAt_fun_div ((differentiableAt_const (r : ℂ)).fun_mul (diffAt_star_coord l z))
        (diffAt_A0 l z) (A0_coe_ne_zero _)
    · simp only [h, ↓reduceIte]; exact differentiableAt_const (0 : ℂ)
  exact (((differentiableAt_const (-(c : ℂ))).mul
    (((hd_del 0).fun_mul (diffAt_u0 1 z)).fun_add ((diffAt_u0 0 z).fun_mul (hd_del 1)))).fun_sub
    (hd_t 0 p)).fun_sub (hd_t 1 q)

/-! ## Section 3: The projective manifold `X = ℙ¹(ℂ) × ℙ¹(ℂ)` and its holomorphic atlas -/

abbrev CP1 : Type := OnePoint ℂ
abbrev XSurf : Type := CP1 × CP1

/-- Holomorphic involution `[z₀ : z₁] ↦ [z₁ : z₀]` of `ℙ¹(ℂ) = OnePoint ℂ`. -/
noncomputable def cp1Swap : CP1 → CP1
  | none => some (0 : ℂ)
  | some z => if z = 0 then none else some z⁻¹

@[simp] lemma cp1Swap_none : cp1Swap none = some (0 : ℂ) := rfl
@[simp] lemma cp1Swap_zero : cp1Swap (some (0 : ℂ)) = none := if_pos rfl
lemma cp1Swap_some_ne {z : ℂ} (hz : z ≠ 0) : cp1Swap (some z) = some z⁻¹ := if_neg hz

lemma cp1Swap_involutive : Function.Involutive cp1Swap := by
  intro p; cases p with
  | none => rw [cp1Swap_none, cp1Swap_zero]
  | some z =>
      by_cases hz : z = 0
      · subst hz; rw [cp1Swap_zero, cp1Swap_none]
      · rw [cp1Swap_some_ne hz, cp1Swap_some_ne (inv_ne_zero hz), inv_inv]

lemma continuous_cp1Swap : Continuous cp1Swap := by
  rw [continuous_iff_continuousAt]
  intro p; cases p with
  | none =>
      have hg : Filter.Tendsto cp1Swap (𝓝 (OnePoint.infty : CP1)) (𝓝 ((0 : ℂ) : CP1)) := by
        rw [OnePoint.nhds_coe_eq, Filter.tendsto_def]
        intro s hs
        rw [Filter.mem_map] at hs
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
        have hinf : (((↑) : ℂ → CP1) '' (Metric.closedBall (0 : ℂ) ε⁻¹)ᶜ) ∪
            {(OnePoint.infty : CP1)} ∈ 𝓝 (OnePoint.infty : CP1) := by
          rw [OnePoint.nhds_infty_eq, Filter.mem_sup]
          refine ⟨Filter.mem_map.mpr ?_, by simp⟩
          refine Filter.mem_of_superset (Filter.hasBasis_coclosedCompact.mem_iff.mpr ⟨Metric.closedBall (0 : ℂ) ε⁻¹, ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 ε⁻¹⟩, Set.Subset.rfl⟩) ?_
          intro z hz; exact Or.inl ⟨z, hz, rfl⟩
        refine Filter.mem_of_superset hinf ?_
        rintro _ (⟨z, hz, rfl⟩ | rfl)
        · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hε) hz)
          change cp1Swap (some z) ∈ s; rw [cp1Swap_some_ne hz0]
          exact hball (by rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_of_inv_lt₀ hε hz)
        · exact hball (Metric.mem_ball_self hε)
      exact hg
  | some z =>
      by_cases hz : z = 0
      · subst hz
        have hg : Filter.Tendsto cp1Swap (𝓝 ((0 : ℂ) : CP1)) (𝓝 (OnePoint.infty : CP1)) := by
          rw [OnePoint.nhds_infty_eq, Filter.tendsto_def]
          intro s hs
          rw [Filter.mem_sup, Filter.mem_map, Filter.hasBasis_coclosedCompact.mem_iff,
            Filter.mem_pure] at hs
          obtain ⟨⟨K, ⟨_, hKc⟩, hKs⟩, hnone⟩ := hs
          obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
          let M : ℝ := max R 1
          have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
          have hnhds : ((↑) : ℂ → CP1) '' Metric.ball (0 : ℂ) M⁻¹ ∈ 𝓝 ((0 : ℂ) : CP1) := by
            rw [OnePoint.nhds_coe_eq]
            exact Filter.image_mem_map (Metric.ball_mem_nhds 0 (inv_pos.mpr hM))
          refine Filter.mem_of_superset hnhds ?_
          rintro _ ⟨w, hw, rfl⟩
          by_cases hw0 : w = 0
          · subst hw0; change cp1Swap (some 0) ∈ s; rw [cp1Swap_zero]; exact hnone
          · change cp1Swap (some w) ∈ s; rw [cp1Swap_some_ne hw0]
            apply hKs; intro hwK
            have h1 : ‖w⁻¹‖ ≤ M :=
              le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwK)
                (le_max_left R 1)
            rw [norm_inv] at h1
            have h2 : ‖w‖ < M⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hw
            have h3 : M⁻¹ ≤ ‖w‖ := inv_le_of_inv_le₀ (norm_pos_iff.mpr hw0) h1
            linarith
        have h0e : (some (0 : ℂ) : CP1) = ((0 : ℂ) : CP1) := rfl; unfold ContinuousAt; rw [cp1Swap_zero, h0e]; exact hg
      · have hg : Filter.Tendsto cp1Swap (𝓝 ((z : ℂ) : CP1)) (𝓝 ((z⁻¹ : ℂ) : CP1)) := by
          rw [OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
          have hev : (cp1Swap ∘ ((↑) : ℂ → CP1)) =ᶠ[𝓝 z] fun w : ℂ => ((w⁻¹ : ℂ) : CP1) := by
            filter_upwards [isOpen_ne.mem_nhds hz] with w hw
            exact cp1Swap_some_ne hw
          exact Filter.Tendsto.congr' hev.symm
            (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz))
        have hze : (some z : CP1) = ((z : ℂ) : CP1) := rfl; have hzi : (some z⁻¹ : CP1) = ((z⁻¹ : ℂ) : CP1) := rfl; unfold ContinuousAt; rw [cp1Swap_some_ne hz, hze, hzi]; exact hg

/-- Standard affine chart `false` (`ℂ = ℙ¹ \ {∞}`) on `ℙ¹(ℂ)`. -/
noncomputable def cp1Chart0 : OpenPartialHomeomorph CP1 ℂ where
  toFun p := match p with | some z => z | none => 0
  invFun z := some z
  source := {(none : CP1)}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := OnePoint.coe_ne_infty z
  left_inv' p hp := by cases p with | none => exact (hp (Set.mem_singleton _)).elim | some z => rfl
  right_inv' _ _ := rfl
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp; cases p with
    | none => exact (hp (Set.mem_singleton _)).elim
    | some z =>
        refine ContinuousAt.continuousWithinAt ?_
        change Filter.Tendsto _ (𝓝 ((z : ℂ) : CP1)) (𝓝 z)
        rw [OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
        exact continuousAt_id
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

noncomputable def cp1SwapHomeo : CP1 ≃ₜ CP1 where
  toFun := cp1Swap
  invFun := cp1Swap
  left_inv := cp1Swap_involutive
  right_inv := cp1Swap_involutive
  continuous_toFun := continuous_cp1Swap
  continuous_invFun := continuous_cp1Swap

/-- Affine chart `a : Bool` on `ℙ¹(ℂ)`: `false` is `z`, `true` is `1/z`. -/
noncomputable def cp1Chart (a : Bool) : OpenPartialHomeomorph CP1 ℂ :=
  match a with
  | false => cp1Chart0
  | true => cp1SwapHomeo.toOpenPartialHomeomorph.trans cp1Chart0

@[simp] lemma cp1Chart_false_source : (cp1Chart false).source = {(none : CP1)}ᶜ := rfl
@[simp] lemma cp1Chart_true_source : (cp1Chart true).source = {(some (0 : ℂ) : CP1)}ᶜ := by
  ext p
  have h1 : p ∈ (cp1Chart true).source ↔ cp1Swap p ≠ none :=
    ⟨fun h h0 => h.2 h0, fun h => ⟨trivial, fun h0 => h h0⟩⟩
  have h2 : p ∈ ({(some (0 : ℂ) : CP1)}ᶜ : Set CP1) ↔ p ≠ some (0 : ℂ) :=
    ⟨fun h h0 => h h0, fun h h0 => h h0⟩
  rw [h1, h2]
  cases p with
  | none => rw [cp1Swap_none]; constructor <;> (intro _ h; cases h)
  | some z =>
      by_cases hz : z = 0
      · subst hz; rw [cp1Swap_zero]; exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩
      · rw [cp1Swap_some_ne hz]
        exact ⟨fun _ h => hz (Option.some.inj h), fun _ h => by nomatch h⟩

@[simp] lemma cp1Chart_false_symm (z : ℂ) : (cp1Chart false).symm z = some z := rfl
@[simp] lemma cp1Chart_true_symm (z : ℂ) : (cp1Chart true).symm z = cp1Swap (some z) := rfl
@[simp] lemma cp1Chart_false_apply_some (z : ℂ) : cp1Chart false (some z) = z := rfl
@[simp] lemma cp1Chart_true_apply_none : cp1Chart true none = 0 := rfl
lemma cp1Chart_true_apply_some {z : ℂ} (hz : z ≠ 0) : cp1Chart true (some z) = z⁻¹ := by
  change cp1Chart0 (cp1Swap (some z)) = z⁻¹; rw [cp1Swap_some_ne hz]; rfl

lemma mem_cp1Chart_false {p : CP1} : p ∈ (cp1Chart false).source ↔ p ≠ none := Iff.rfl
lemma mem_cp1Chart_true {p : CP1} : p ∈ (cp1Chart true).source ↔ p ≠ some (0 : ℂ) := by
  rw [cp1Chart_true_source]; rfl

/-- Product affine chart `(a, b) : Bool × Bool` on `X = ℙ¹(ℂ) × ℙ¹(ℂ)`. -/
noncomputable def xChart (ab : Bool × Bool) : OpenPartialHomeomorph XSurf (Fin 2 → ℂ) where
  toFun x := ![cp1Chart ab.1 x.1, cp1Chart ab.2 x.2]
  invFun w := ((cp1Chart ab.1).symm (w 0), (cp1Chart ab.2).symm (w 1))
  source := (cp1Chart ab.1).source ×ˢ (cp1Chart ab.2).source
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ :=
    ⟨(cp1Chart ab.1).map_target (by cases ab.1 <;> simp [cp1Chart, cp1Chart0]),
     (cp1Chart ab.2).map_target (by cases ab.2 <;> simp [cp1Chart, cp1Chart0])⟩
  left_inv' x hx :=
    Prod.ext ((cp1Chart ab.1).left_inv hx.1) ((cp1Chart ab.2).left_inv hx.2)
  right_inv' w _ := by
    ext l; fin_cases l
    · exact (cp1Chart ab.1).right_inv (by cases ab.1 <;> simp [cp1Chart, cp1Chart0])
    · exact (cp1Chart ab.2).right_inv (by cases ab.2 <;> simp [cp1Chart, cp1Chart0])
  open_source := (cp1Chart ab.1).open_source.prod (cp1Chart ab.2).open_source
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_pi.mpr fun l => ?_
    fin_cases l
    · exact ((cp1Chart ab.1).continuousOn.comp continuous_fst.continuousOn fun x hx => hx.1)
    · exact ((cp1Chart ab.2).continuousOn.comp continuous_snd.continuousOn fun x hx => hx.2)
  continuousOn_invFun :=
    (((cp1Chart ab.1).continuousOn_symm.comp (continuous_apply 0).continuousOn
        fun _ _ => by cases ab.1 <;> simp [cp1Chart, cp1Chart0]).prodMk
      ((cp1Chart ab.2).continuousOn_symm.comp (continuous_apply 1).continuousOn
        fun _ _ => by cases ab.2 <;> simp [cp1Chart, cp1Chart0]))

lemma cp1Chart_transition (a a' : Bool) (z : ℂ)
    (hz : (cp1Chart a).symm z ∈ (cp1Chart a').source) :
    (cp1Chart a' ((cp1Chart a).symm z) = if a = a' then z else z⁻¹) ∧ (a ≠ a' → z ≠ 0) := by
  cases a <;> cases a'
  · simp
  · have h0 : z ≠ 0 := fun h => by subst h; simp only [cp1Chart_false_symm, cp1Chart_true_source] at hz; exact hz rfl
    simp [cp1Chart_true_apply_some h0, h0]
  · have h0 : z ≠ 0 := fun h => by subst h; simp only [cp1Chart_true_symm, cp1Chart_false_source, cp1Swap_zero] at hz; exact hz rfl
    simp [cp1Swap_some_ne h0, h0]
  · by_cases h0 : z = 0
    · subst h0; simp
    · simp [cp1Swap_some_ne h0, cp1Chart_true_apply_some (inv_ne_zero h0)]

/-- The standard 4-chart holomorphic atlas on `X = ℙ¹(ℂ) × ℙ¹(ℂ)`. -/
noncomputable def xAtlas : ComplexAtlas 2 XSurf where
  Chart := Bool × Bool
  chart := xChart
  cover x := by
    have h1 : ∀ p : CP1, ∃ a : Bool, p ∈ (cp1Chart a).source := by
      intro p; cases p with
      | none => exact ⟨true, by rw [cp1Chart_true_source]; intro h; cases h⟩
      | some z => exact ⟨false, fun h => by cases h⟩
    obtain ⟨a, ha⟩ := h1 x.1
    obtain ⟨b, hb⟩ := h1 x.2
    exact ⟨(a, b), ha, hb⟩
  holomorphic_transition i j := by
    intro w hw
    have h1 := cp1Chart_transition i.1 j.1 (w 0) hw.2.1
    have h2 := cp1Chart_transition i.2 j.2 (w 1) hw.2.2
    have hdiff : DifferentiableAt ℂ
        (fun v : Fin 2 → ℂ =>
          ![if i.1 = j.1 then v 0 else (v 0)⁻¹, if i.2 = j.2 then v 1 else (v 1)⁻¹]) w := by
      rw [differentiableAt_pi]
      intro l; fin_cases l
      · simp only []
        by_cases h : i.1 = j.1
        · simp only [h, ↓reduceIte]; exact differentiableAt_apply 0 w
        · simp only [h, ↓reduceIte]; exact (differentiableAt_apply 0 w).fun_inv (h1.2 h)
      · simp only []
        by_cases h : i.2 = j.2
        · simp only [h, ↓reduceIte]; exact differentiableAt_apply 1 w
        · simp only [h, ↓reduceIte]; exact (differentiableAt_apply 1 w).fun_inv (h2.2 h)
    have hopen : IsOpen ((xChart i).target ∩ (xChart i).symm ⁻¹' (xChart j).source) :=
      ((xChart i).continuousOn_symm.isOpen_inter_preimage (xChart i).open_target
        (xChart j).open_source)
    have hev : (xChart j ∘ (xChart i).symm) =ᶠ[𝓝 w] fun v : Fin 2 → ℂ =>
        ![if i.1 = j.1 then v 0 else (v 0)⁻¹, if i.2 = j.2 then v 1 else (v 1)⁻¹] := by
      filter_upwards [hopen.mem_nhds hw] with v hv
      ext l; fin_cases l
      · exact (cp1Chart_transition i.1 j.1 (v 0) hv.2.1).1
      · exact (cp1Chart_transition i.2 j.2 (v 1) hv.2.2).1
    exact (hdiff.congr_of_eventuallyEq hev).differentiableWithinAt

/-! ## Section 4: Segre embedding `ℙ¹(ℂ) × ℙ¹(ℂ) ↪ ℙ³(ℂ)` and projectivity -/

def cp1Hom : CP1 → Fin 2 → ℂ
  | some z => ![1, z]
  | none => ![0, 1]

def chartHom (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  match a with
  | false => ![1, z]
  | true => ![z, 1]

def segrePair (u v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![u 0 * v 0, u 0 * v 1, u 1 * v 0, u 1 * v 1]

lemma cp1Hom_ne_zero (p : CP1) : cp1Hom p ≠ 0 := by
  cases p with
  | some z => intro h; have := congrFun h 0; norm_num [cp1Hom] at this
  | none => intro h; have := congrFun h 1; norm_num [cp1Hom] at this

lemma segrePair_ne_zero {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    segrePair u v ≠ 0 := by
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; exact hu (by ext l; fin_cases l <;> simp [h])
  have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h; push Not at h; exact hv (by ext l; fin_cases l <;> simp [h])
  intro hs
  rcases hu' with hu0 | hu1 <;> rcases hv' with hv0 | hv1
  · exact mul_ne_zero hu0 hv0 (by simpa [segrePair] using congrFun hs 0)
  · exact mul_ne_zero hu0 hv1 (by simpa [segrePair] using congrFun hs 1)
  · exact mul_ne_zero hu1 hv0 (by simpa [segrePair] using congrFun hs 2)
  · exact mul_ne_zero hu1 hv1 (by simpa [segrePair] using congrFun hs 3)

noncomputable def segreMap (x : XSurf) : Projectivization ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ (segrePair (cp1Hom x.1) (cp1Hom x.2))
    (segrePair_ne_zero (cp1Hom_ne_zero x.1) (cp1Hom_ne_zero x.2))

lemma cp1Hom_proportional {p q : CP1} {c : ℂ} (hc : c ≠ 0) (h : cp1Hom p = c • cp1Hom q) :
    p = q := by
  cases p <;> cases q
  · rfl
  · have h0 := congrFun h 0; simp [cp1Hom, hc.symm] at h0
  · have h0 := congrFun h 0; simp [cp1Hom] at h0
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [cp1Hom] at h0 h1
    rw [← h0, one_mul] at h1; exact congrArg OnePoint.some h1

lemma segreMap_injective : Function.Injective segreMap := by
  intro x y hxy
  rw [segreMap, segreMap, Projectivization.mk_eq_mk_iff] at hxy
  obtain ⟨u, hu⟩ := hxy
  have hc : (u : ℂ) ≠ 0 := Units.ne_zero u
  have h00 : cp1Hom x.1 0 * cp1Hom x.2 0 = (u : ℂ) * (cp1Hom y.1 0 * cp1Hom y.2 0) :=
    (congrFun hu 0).symm
  have h01 : cp1Hom x.1 0 * cp1Hom x.2 1 = (u : ℂ) * (cp1Hom y.1 0 * cp1Hom y.2 1) :=
    (congrFun hu 1).symm
  have h10 : cp1Hom x.1 1 * cp1Hom x.2 0 = (u : ℂ) * (cp1Hom y.1 1 * cp1Hom y.2 0) :=
    (congrFun hu 2).symm
  have h11 : cp1Hom x.1 1 * cp1Hom x.2 1 = (u : ℂ) * (cp1Hom y.1 1 * cp1Hom y.2 1) :=
    (congrFun hu 3).symm
  have hy2 : cp1Hom y.2 0 ≠ 0 ∨ cp1Hom y.2 1 ≠ 0 := by cases y.2 <;> simp [cp1Hom]
  have hp1 : x.1 = y.1 := by
    rcases hy2 with ha | ha
    · have hx2 : cp1Hom x.2 0 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h00 h10
        cases hy : y.1 with | none => rw [hy] at h10; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h10.symm) | some _ => rw [hy] at h00; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h00.symm)
      refine cp1Hom_proportional (mul_ne_zero hc (mul_ne_zero ha (inv_ne_zero hx2))) ?_
      ext l; fin_cases l <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp)
      · linear_combination h00
      · linear_combination h10
    · have hx2 : cp1Hom x.2 1 ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at h01 h11
        cases hy : y.1 with | none => rw [hy] at h11; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h11.symm) | some _ => rw [hy] at h01; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h01.symm)
      refine cp1Hom_proportional (mul_ne_zero hc (mul_ne_zero ha (inv_ne_zero hx2))) ?_
      ext l; fin_cases l <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp)
      · linear_combination h01
      · linear_combination h11
  have hy1 : cp1Hom y.1 0 ≠ 0 ∨ cp1Hom y.1 1 ≠ 0 := by cases y.1 <;> simp [cp1Hom]
  have hp2 : x.2 = y.2 := by
    rcases hy1 with ha | ha
    · have hx1 : cp1Hom x.1 0 ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at h00 h01
        cases hy : y.2 with | none => rw [hy] at h01; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h01.symm) | some _ => rw [hy] at h00; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h00.symm)
      refine cp1Hom_proportional (mul_ne_zero hc (mul_ne_zero ha (inv_ne_zero hx1))) ?_
      ext l; fin_cases l <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp)
      · linear_combination h00
      · linear_combination h01
    · have hx1 : cp1Hom x.1 1 ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at h10 h11
        cases hy : y.2 with | none => rw [hy] at h11; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h11.symm) | some _ => rw [hy] at h10; exact mul_ne_zero hc ha (by simpa [cp1Hom] using h10.symm)
      refine cp1Hom_proportional (mul_ne_zero hc (mul_ne_zero ha (inv_ne_zero hx1))) ?_
      ext l; fin_cases l <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]; field_simp)
      · linear_combination h10
      · linear_combination h11
  exact Prod.ext hp1 hp2

lemma cp1Hom_chart_symm (a : Bool) (z : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ cp1Hom ((cp1Chart a).symm z) = c • chartHom a z := by
  cases a with
  | false => exact ⟨1, one_ne_zero, by simp [cp1Hom, chartHom]⟩
  | true =>
      by_cases hz : z = 0
      · subst hz; exact ⟨1, one_ne_zero, by
          simp [cp1Hom, chartHom]⟩
      · refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
        ext l; fin_cases l <;> simp [cp1Swap_some_ne hz, cp1Hom, chartHom, inv_mul_cancel₀ hz]

lemma segre_rep_chart (i : Bool × Bool) (w : Fin 2 → ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ (segreMap ((xChart i).symm w)).rep =
      c • segrePair (chartHom i.1 (w 0)) (chartHom i.2 (w 1)) := by
  let p := segreMap ((xChart i).symm w)
  have hmk : Projectivization.mk ℂ p.rep p.rep_nonzero = p := Projectivization.mk_rep p
  obtain ⟨u, hu⟩ := Projectivization.mk_eq_mk_iff ℂ _ _ _ _ |>.mp hmk
  obtain ⟨c1, hc1, h1⟩ := cp1Hom_chart_symm i.1 (w 0)
  obtain ⟨c2, hc2, h2⟩ := cp1Hom_chart_symm i.2 (w 1)
  refine ⟨(u : ℂ) * c1 * c2, mul_ne_zero (mul_ne_zero (Units.ne_zero u) hc1) hc2, ?_⟩
  ext m
  have hpm : p.rep m = (u : ℂ) * segrePair (cp1Hom ((cp1Chart i.1).symm (w 0)))
      (cp1Hom ((cp1Chart i.2).symm (w 1))) m := (congrFun hu m).symm
  rw [hpm, h1, h2]
  fin_cases m <;> simp [segrePair] <;> ring

lemma ratio_chartHom_deriv_ne_zero (a : Bool) (r : Fin 2) {z : ℂ}
    (hz : chartHom a z r ≠ 0) :
    deriv (fun t : ℂ => chartHom a t (1 - r) / chartHom a t r) z ≠ 0 := by
  cases a <;> fin_cases r
  · simp [chartHom]
  · simp only [chartHom] at hz ⊢
    change deriv (fun t : ℂ => (1 : ℂ) / t) z ≠ 0
    have hd : HasDerivAt (fun t : ℂ => (1 : ℂ) / t) (-(z ^ 2)⁻¹) z := by
      simpa [one_div] using hasDerivAt_inv hz
    rw [hd.deriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz))
  · simp only [chartHom] at hz ⊢
    change deriv (fun t : ℂ => (1 : ℂ) / t) z ≠ 0
    have hd : HasDerivAt (fun t : ℂ => (1 : ℂ) / t) (-(z ^ 2)⁻¹) z := by
      simpa [one_div] using hasDerivAt_inv hz
    rw [hd.deriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz))
  · simp [chartHom]

lemma connectedSpace_cp1 : ConnectedSpace CP1 := by
  have hd : DenseRange ((↑) : ℂ → CP1) := OnePoint.denseRange_coe
  have hp : IsPreconnected (Set.range ((↑) : ℂ → CP1)) :=
    isPreconnected_range OnePoint.continuous_coe
  have hu : IsPreconnected (Set.univ : Set CP1) := by simpa [hd.closure_eq] using hp.closure
  exact { isPreconnected_univ := hu, toNonempty := ⟨some (0 : ℂ)⟩ }

lemma xAtlas_projective : IsProjectiveComplexManifold xAtlas := by
  let : ConnectedSpace CP1 := connectedSpace_cp1
  refine ⟨inferInstance, inferInstance, ⟨(some 0, some 0)⟩, @instConnectedSpaceProd CP1 CP1 _ _ connectedSpace_cp1 connectedSpace_cp1, 3, segreMap,
    segreMap_injective, fun i k => ?_⟩
  let S : (Fin 2 → ℂ) → Fin 4 → ℂ :=
    fun w => segrePair (chartHom i.1 (w 0)) (chartHom i.2 (w 1))
  have hU_eq : {z ∈ (xChart i).target | (segreMap ((xChart i).symm z)).rep k ≠ 0} =
      {z : Fin 2 → ℂ | S z k ≠ 0} := by
    ext z; obtain ⟨c, hc, hrep⟩ := segre_rep_chart i z
    have hmem : z ∈ (xChart i).target := Set.mem_univ z
    change (z ∈ (xChart i).target ∧ (segreMap ((xChart i).symm z)).rep k ≠ 0) ↔ S z k ≠ 0
    rw [hrep]; exact ⟨fun h => right_ne_zero_of_mul h.2, fun h => ⟨hmem, mul_ne_zero hc h⟩⟩
  have hg_eq : ∀ z : Fin 2 → ℂ, S z k ≠ 0 →
      projAffineCoord k (segreMap ((xChart i).symm z)) =
        fun j : Fin 3 => S z (k.succAbove j) / S z k := by
    intro z _; ext j
    obtain ⟨c, hc, hrep⟩ := segre_rep_chart i z
    simp only [projAffineCoord, hrep, Pi.smul_apply, smul_eq_mul, S]
    exact mul_div_mul_left _ _ hc
  have hS_diff : ∀ m : Fin 4, Differentiable ℂ (fun w : Fin 2 → ℂ => S w m) := by
    have hch : ∀ (a : Bool) (l r : Fin 2),
        Differentiable ℂ (fun w : Fin 2 → ℂ => chartHom a (w l) r) := by
      intro a l r; cases a <;> fin_cases r <;>
        simp [chartHom, differentiable_const, differentiable_apply]
    intro m; fin_cases m <;> simp only [S, segrePair
      ] <;> exact (hch _ _ _).mul (hch _ _ _)
  have hUo : IsOpen {z : Fin 2 → ℂ | S z k ≠ 0} :=
    isOpen_ne.preimage (hS_diff k).continuous
  let g0 : (Fin 2 → ℂ) → Fin 3 → ℂ := fun z j => S z (k.succAbove j) / S z k
  have hg0_diff : ∀ z : Fin 2 → ℂ, S z k ≠ 0 → DifferentiableAt ℂ g0 z := fun z hz =>
    differentiableAt_pi.mpr fun j =>
      (diffAt_fun_divC (hS_diff (k.succAbove j) z) (hS_diff k z) hz)
  dsimp only [xAtlas]; rw [hU_eq]
  refine ⟨hUo, ?_, ?_⟩
  · exact DifferentiableOn.congr (fun z hz => (hg0_diff z hz).differentiableWithinAt) (fun z hz => hg_eq z hz)
  · intro z hz v₁ v₂ hv12
    have hev : (fun w => projAffineCoord k (segreMap ((xChart i).symm w))) =ᶠ[𝓝 z] g0 := by
      filter_upwards [hUo.mem_nhds hz] with w hw using hg_eq w hw
    let v : Fin 2 → ℂ := v₁ - v₂
    have hv : fderiv ℂ g0 z v = 0 := by
      rw [map_sub, ← hev.fderiv_eq]; exact sub_eq_zero.mpr hv12
    refine sub_eq_zero.mp ?_
    -- Extract the two pure factor-ratio coordinates among the three components of g0
    have hcoord : ∀ (r1 r2 : Fin 2), S z k = chartHom i.1 (z 0) r1 * chartHom i.2 (z 1) r2 →
        (∃ j1 : Fin 3, ∀ w, S w k ≠ 0 →
          g0 w j1 = chartHom i.1 (w 0) (1 - r1) / chartHom i.1 (w 0) r1) →
        (∃ j2 : Fin 3, ∀ w, S w k ≠ 0 →
          g0 w j2 = chartHom i.2 (w 1) (1 - r2) / chartHom i.2 (w 1) r2) →
        v = 0 := by
      intro r1 r2 hSk ⟨j1, hj1⟩ ⟨j2, hj2⟩
      have hz' : S z k ≠ 0 := hz; rw [hSk] at hz'
      have hnz1 : chartHom i.1 (z 0) r1 ≠ 0 := left_ne_zero_of_mul hz'
      have hnz2 : chartHom i.2 (z 1) r2 ≠ 0 := right_ne_zero_of_mul hz'
      have hv0 : v 0 = 0 := by
        have h1 : fderiv ℂ (fun w => g0 w j1) z v = 0 := by
          have hcomp : HasFDerivAt ((fun y : Fin 3 → ℂ => y j1) ∘ g0)
              ((ContinuousLinearMap.proj (R := ℂ) j1).comp (fderiv ℂ g0 z)) z :=
            (hasFDerivAt_apply (𝕜 := ℂ) j1 (g0 z)).comp z (hg0_diff z hz).hasFDerivAt
          change fderiv ℂ ((fun y : Fin 3 → ℂ => y _) ∘ g0) z v = 0; rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hv]; rfl
        have hev1 : (fun w => g0 w j1) =ᶠ[𝓝 z]
            (fun t : ℂ => chartHom i.1 t (1 - r1) / chartHom i.1 t r1) ∘ (fun w => w 0) := by
          filter_upwards [hUo.mem_nhds hz] with w hw using hj1 w hw
        rw [hev1.fderiv_eq] at h1
        have hd1 : DifferentiableAt ℂ
            (fun t : ℂ => chartHom i.1 t (1 - r1) / chartHom i.1 t r1) (z 0) := by
          rcases hi1 : i.1 with _ | _ <;> fin_cases r1 <;>
            simp only [hi1, Fin.zero_eta, Fin.mk_one, Fin.isValue, chartHom, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero, div_one, one_div] at hnz1 ⊢ <;> first | exact differentiableAt_id | exact (differentiableAt_inv_iff.mpr hnz1)
        have hc1 := hd1.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) z)
        rw [hc1.fderiv, ContinuousLinearMap.comp_apply] at h1
        change v 0 * deriv (fun t => chartHom i.1 t (1 - r1) / chartHom i.1 t r1) (z 0) = 0 at h1
        exact (mul_eq_zero.mp h1).resolve_right (ratio_chartHom_deriv_ne_zero i.1 r1 hnz1)
      have hv1 : v 1 = 0 := by
        have h2 : fderiv ℂ (fun w => g0 w j2) z v = 0 := by
          have hcomp : HasFDerivAt ((fun y : Fin 3 → ℂ => y j2) ∘ g0)
              ((ContinuousLinearMap.proj (R := ℂ) j2).comp (fderiv ℂ g0 z)) z :=
            (hasFDerivAt_apply (𝕜 := ℂ) j2 (g0 z)).comp z (hg0_diff z hz).hasFDerivAt
          change fderiv ℂ ((fun y : Fin 3 → ℂ => y _) ∘ g0) z v = 0; rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hv]; rfl
        have hev2 : (fun w => g0 w j2) =ᶠ[𝓝 z]
            (fun t : ℂ => chartHom i.2 t (1 - r2) / chartHom i.2 t r2) ∘ (fun w => w 1) := by
          filter_upwards [hUo.mem_nhds hz] with w hw using hj2 w hw
        rw [hev2.fderiv_eq] at h2
        have hd2 : DifferentiableAt ℂ
            (fun t : ℂ => chartHom i.2 t (1 - r2) / chartHom i.2 t r2) (z 1) := by
          rcases hi2 : i.2 with _ | _ <;> fin_cases r2 <;>
            simp only [hi2, Fin.zero_eta, Fin.mk_one, Fin.isValue, chartHom, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, sub_zero, div_one, one_div] at hnz2 ⊢ <;> first | exact differentiableAt_id | exact (differentiableAt_inv_iff.mpr hnz2)
        have hc2 := hd2.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 2) z)
        rw [hc2.fderiv, ContinuousLinearMap.comp_apply] at h2
        change v 1 * deriv (fun t => chartHom i.2 t (1 - r2) / chartHom i.2 t r2) (z 1) = 0 at h2
        exact (mul_eq_zero.mp h2).resolve_right (ratio_chartHom_deriv_ne_zero i.2 r2 hnz2)
      ext l; fin_cases l <;> assumption
    fin_cases k
    · exact hcoord 0 0 rfl
        ⟨1, fun w hw => by
          change _ * chartHom i.2 (w 1) 0 / (_ * chartHom i.2 (w 1) 0) = _
          exact mul_div_mul_right _ _ (right_ne_zero_of_mul hw)⟩
        ⟨0, fun w hw => by
          change chartHom i.1 (w 0) 0 * _ / (chartHom i.1 (w 0) 0 * _) = _
          exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)⟩
    · exact hcoord 0 1 rfl
        ⟨2, fun w hw => by
          change _ * chartHom i.2 (w 1) 1 / (_ * chartHom i.2 (w 1) 1) = _
          exact mul_div_mul_right _ _ (right_ne_zero_of_mul hw)⟩
        ⟨0, fun w hw => by
          change chartHom i.1 (w 0) 0 * _ / (chartHom i.1 (w 0) 0 * _) = _
          exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)⟩
    · exact hcoord 1 0 rfl
        ⟨0, fun w hw => by
          change _ * chartHom i.2 (w 1) 0 / (_ * chartHom i.2 (w 1) 0) = _
          exact mul_div_mul_right _ _ (right_ne_zero_of_mul hw)⟩
        ⟨2, fun w hw => by
          change chartHom i.1 (w 0) 1 * _ / (chartHom i.1 (w 0) 1 * _) = _
          exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)⟩
    · exact hcoord 1 1 rfl
        ⟨1, fun w hw => by
          change _ * chartHom i.2 (w 1) 1 / (_ * chartHom i.2 (w 1) 1) = _
          exact mul_div_mul_right _ _ (right_ne_zero_of_mul hw)⟩
        ⟨2, fun w hw => by
          change chartHom i.1 (w 0) 1 * _ / (chartHom i.1 (w 0) 1 * _) = _
          exact mul_div_mul_left _ _ (left_ne_zero_of_mul hw)⟩

/-! ## Section 5: Line bundles `𝒪(1, 0)` and `𝒪(1, 1)`, metrics, and polarization `ω` -/

noncomputable def cp1U : CP1 → ℝ
  | some z => u0 z
  | none => -1

noncomputable def boolSign : Bool → ℝ
  | false => 1
  | true => -1

noncomputable def chartC (i : Bool × Bool) : ℝ :=
  (1 / 10 : ℝ) * boolSign i.1 * boolSign i.2

noncomputable def psi (x : XSurf) : ℝ :=
  (1 / 10 : ℝ) * cp1U x.1 * cp1U x.2

lemma cp1U_chart_symm (a : Bool) (z : ℂ) :
    cp1U ((cp1Chart a).symm z) = boolSign a * u0 z := by
  cases a with
  | false => simp [cp1U, boolSign]
  | true =>
      by_cases hz : z = 0
      · subst hz; simp [cp1U, boolSign, u0]
      · simp [cp1Swap_some_ne hz, cp1U, boolSign, u0_inv hz]

@[simp] lemma xChart_symm (i : Bool × Bool) (w : Fin 2 → ℂ) :
    (xChart i).symm w = ((cp1Chart i.1).symm (w 0), (cp1Chart i.2).symm (w 1)) := rfl

lemma psi_chart_symm (i : Bool × Bool) (w : Fin 2 → ℂ) :
    psi ((xChart i).symm w) = chartC i * u0 (w 0) * u0 (w 1) := by
  simp only [psi, xChart_symm, cp1U_chart_symm, chartC]; ring

/-- Transition ratio `Z_β / Z_α` of `𝒪_{ℙ¹}(1)` on `U_α ∩ U_β`. -/
noncomputable def o1Trans (α β : Bool) (p : CP1) : ℂ :=
  if α = β then 1
  else match α, p with
    | false, some z => z
    | true, some z => z⁻¹
    | _, none => 0

lemma o1Trans_cocycle (α β γ : Bool) (p : CP1)
    (hα : p ∈ (cp1Chart α).source) (hβ : p ∈ (cp1Chart β).source)
    (hγ : p ∈ (cp1Chart γ).source) :
    o1Trans α β p * o1Trans β γ p = o1Trans α γ p := by
  cases p with
  | none =>
      cases α <;> cases β <;> cases γ <;>
        simp only [o1Trans, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, one_mul] <;> first | rfl | exact (by simp only [cp1Chart_false_source, cp1Chart_true_source] at hα; exact (hα rfl).elim) | exact (by simp only [cp1Chart_false_source] at hβ; exact (hβ rfl).elim)
  | some z =>
      by_cases hz : z = 0
      · subst hz; cases α <;> cases β <;> cases γ <;>
          simp only [o1Trans, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, one_mul] <;> first | rfl | exact (by simp only [cp1Chart_false_source, cp1Chart_true_source] at hα; exact (hα rfl).elim) | exact (by simp only [cp1Chart_true_source] at hβ; exact (hβ rfl).elim)
      · cases α <;> cases β <;> cases γ <;> simp [o1Trans, mul_inv_cancel₀ hz, inv_mul_cancel₀ hz]

lemma o1Trans_chart (α β a : Bool) (z : ℂ)
    (hα : (cp1Chart a).symm z ∈ (cp1Chart α).source)
    (hβ : (cp1Chart a).symm z ∈ (cp1Chart β).source) :
    o1Trans α β ((cp1Chart a).symm z) =
      if α = β then 1 else if α = a then z else z⁻¹ := by
  cases α <;> cases β <;> cases a <;> simp only [o1Trans, ↓reduceIte,
    cp1Chart_false_symm, cp1Chart_true_symm, Bool.false_eq_true, Bool.true_eq_false]
  · have hz : z ≠ 0 := fun h => by subst h; simp only [cp1Chart_true_symm, cp1Chart_false_source, cp1Swap_zero] at hα; exact hα rfl
    simp [cp1Swap_some_ne hz]
  · have hz : z ≠ 0 := fun h => by subst h; simp only [cp1Chart_true_symm, cp1Chart_false_source, cp1Swap_zero] at hβ; exact hβ rfl
    simp [cp1Swap_some_ne hz, inv_inv]

/-- Fubini-Study metric factor on `𝒪_{ℙ¹}(1)` in trivialization `α`. -/
noncomputable def fsFactor (α : Bool) (p : CP1) : ℝ :=
  match α, p with
  | false, some z => (A0 z)⁻¹
  | false, none => 0
  | true, some z => ‖z‖ ^ 2 / A0 z
  | true, none => 1

lemma fsFactor_pos (α : Bool) (p : CP1) (hp : p ∈ (cp1Chart α).source) :
    0 < fsFactor α p := by
  cases α <;> cases p
  · exact (by simp only [cp1Chart_false_source] at hp; exact (hp rfl).elim)
  · exact inv_pos.mpr (A0_pos _)
  · simp [fsFactor]
  · rename_i z
    have hz : z ≠ 0 := by
      intro h; subst h; exact (by simp only [cp1Chart_true_source] at hp; exact (hp rfl).elim)
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) (A0_pos z)

lemma fsFactor_compat (α β : Bool) (p : CP1)
    (hα : p ∈ (cp1Chart α).source) (hβ : p ∈ (cp1Chart β).source) :
    (fsFactor β p : ℂ) = star (o1Trans α β p) * (fsFactor α p : ℂ) * o1Trans α β p := by
  cases α <;> cases β
  · simp [o1Trans]
  · cases p with
    | none => exact (by simp only [cp1Chart_false_source] at hα; exact (hα rfl).elim)
    | some z =>
        simp only [fsFactor, o1Trans]
        push_cast; rw [norm_sq_coe']; ring
  · cases p with
    | none => exact (by simp only [cp1Chart_false_source] at hβ; exact (hβ rfl).elim)
    | some z =>
        have hz : z ≠ 0 := by
          intro h; subst h; exact (by simp only [cp1Chart_true_source] at hα; exact (hα rfl).elim)
        have hsz : star z ≠ 0 := star_ne_zero.mpr hz
        have hA : (A0 z : ℂ) ≠ 0 := A0_coe_ne_zero z
        simp only [fsFactor, o1Trans, Bool.true_eq_false, ↓reduceIte]
        have hnz : (‖z‖ : ℂ) ^ 2 ≠ 0 := by rw [norm_sq_coe']; exact mul_ne_zero hz hsz
        push_cast; rw [norm_sq_coe', star_inv₀]; field_simp
  · simp [o1Trans]

lemma fsFactor_chart_eq (a : Bool) (z : ℂ) :
    fsFactor a ((cp1Chart a).symm z) = (A0 z)⁻¹ := by
  cases a with
  | false => rfl
  | true =>
      by_cases hz : z = 0
      · subst hz; simp [fsFactor, A0]
      · simp only [cp1Chart_true_symm, cp1Swap_some_ne hz, fsFactor, A0_inv hz, norm_inv, inv_pow]
        have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
        have hA : A0 z ≠ 0 := A0_ne_zero z
        field_simp

lemma fsFactor_chart_ne (α a : Bool) (h : α ≠ a) {z : ℂ}
    (hz : (cp1Chart a).symm z ∈ (cp1Chart α).source) :
    z ≠ 0 ∧ fsFactor α ((cp1Chart a).symm z) = ‖z‖ ^ 2 * (A0 z)⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 => by subst h0; cases α <;> cases a <;> first | exact h rfl | simp only [cp1Chart_false_symm, cp1Chart_true_symm, cp1Chart_false_source, cp1Chart_true_source, cp1Swap_zero] at hz; exact hz rfl
  refine ⟨hz0, ?_⟩
  cases α <;> cases a
  · exact (h rfl).elim
  · simp [cp1Swap_some_ne hz0, fsFactor, A0_inv hz0, div_eq_mul_inv]
  · simp [fsFactor, div_eq_mul_inv]
  · exact (h rfl).elim

lemma posDef_fin1 {r : ℝ} (hr : 0 < r) :
    (Matrix.of fun _ _ : Fin 1 => (r : ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext a b; fin_cases a; fin_cases b; simp
  · have hv0 : v 0 ≠ 0 := fun h => hv (by ext a; fin_cases a; exact h)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Pi.star_apply]
    have hmul : star (v 0) * ((r : ℂ) * v 0) = ((r * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [norm_sq_coe']; ring
    rw [hmul]; exact_mod_cast
    (mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hv0)))

/-- Holomorphic line bundle `E = 𝒪(1, 0) = pr₁* 𝒪_{ℙ¹}(1)` on `X = ℙ¹ × ℙ¹`. -/
noncomputable def bundleE : HolomorphicVectorBundle xAtlas 1 where
  Triv := Bool
  baseSet α := (cp1Chart α).source ×ˢ Set.univ
  isOpen_baseSet α := (cp1Chart α).open_source.prod isOpen_univ
  cover x := by
    obtain ⟨i, hi⟩ := xAtlas.cover x
    exact ⟨i.1, hi.1, Set.mem_univ _⟩
  trans α β x := Matrix.of fun _ _ => o1Trans α β x.1
  trans_self α x _ := by ext a b; fin_cases a; fin_cases b; simp [o1Trans]
  trans_cocycle α β γ x hα hβ hγ := by
    ext a b; fin_cases a; fin_cases b
    simp [Matrix.mul_apply, o1Trans_cocycle α β γ x.1 hα.1 hβ.1 hγ.1]
  trans_holomorphic α β i p q := by
    intro w hw
    have hopen : IsOpen ((xChart i).target ∩ (xChart i).symm ⁻¹'
        (((cp1Chart α).source ×ˢ Set.univ) ∩ ((cp1Chart β).source ×ˢ Set.univ))) :=
      (xChart i).continuousOn_symm.isOpen_inter_preimage (xChart i).open_target
        (((cp1Chart α).open_source.prod isOpen_univ).inter
          ((cp1Chart β).open_source.prod isOpen_univ))
    have hev : (fun v : Fin 2 → ℂ => o1Trans α β (((xChart i).symm v).1)) =ᶠ[𝓝 w]
        fun v => if α = β then 1 else if α = i.1 then v 0 else (v 0)⁻¹ := by
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact o1Trans_chart α β i.1 (v 0) hv.2.1.1 hv.2.2.1
    have hd : DifferentiableAt ℂ
        (fun v : Fin 2 → ℂ => if α = β then (1 : ℂ) else if α = i.1 then v 0 else (v 0)⁻¹) w := by
      by_cases h1 : α = β
      · simp_rw [if_pos h1]; exact differentiableAt_const (1 : ℂ)
      · by_cases h2 : α = i.1
        · simp_rw [if_neg h1, if_pos h2]; exact differentiableAt_apply _ w
        · simp only [h1, h2, ↓reduceIte]
          exact (differentiableAt_apply 0 w).fun_inv (fsFactor_chart_ne α i.1 h2 hw.2.1.1).1
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Smooth Hermitian metric `e^{-m ψ} pr₁* h_FS` on `E = 𝒪(1, 0)` (`m = 0` gives `h₀`, `m = 1`
gives `h`). -/
noncomputable def metricE (m : ℝ) : HermitianMetric bundleE where
  mat α x := Matrix.of fun _ _ => ((Real.exp (-m * psi x) * fsFactor α x.1 : ℝ) : ℂ)
  smooth α i p q := by
    have hpsi : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
        Real.exp (-m * (chartC i * u0 (w 0) * u0 (w 1)))) :=
      Real.contDiff_exp.comp
        (contDiff_const.mul ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
          (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))
    have hAinv : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ => (A0 (w 0))⁻¹) :=
      (contDiff_A0.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).inv fun w => A0_ne_zero (w 0)
    by_cases hα : α = i.1
    · subst hα
      have hc : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
          ((Real.exp (-m * (chartC i * u0 (w 0) * u0 (w 1))) * (A0 (w 0))⁻¹ : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hpsi.mul hAinv)
      refine hc.contDiffOn.congr fun w _ => ?_
      change ((Real.exp (-m * psi ((xChart i).symm w)) *
          fsFactor i.1 ((cp1Chart i.1).symm (w 0)) : ℝ) : ℂ) = _
      rw [psi_chart_symm i w, fsFactor_chart_eq]
    · have hc : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
          ((Real.exp (-m * (chartC i * u0 (w 0) * u0 (w 1))) *
            (‖w 0‖ ^ 2 * (A0 (w 0))⁻¹) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          (hpsi.mul ((contDiff_norm_sq.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).mul hAinv))
      refine hc.contDiffOn.congr fun w hw => ?_
      change ((Real.exp (-m * psi ((xChart i).symm w)) *
          fsFactor α ((cp1Chart i.1).symm (w 0)) : ℝ) : ℂ) = _
      rw [psi_chart_symm i w, (fsFactor_chart_ne α i.1 hα hw.2.1).2]
  posDef α x hx := posDef_fin1 (mul_pos (Real.exp_pos _) (fsFactor_pos α x.1 hx.1))
  compat α β x hα hβ := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, bundleE,
      Matrix.of_apply]
    push_cast
    rw [fsFactor_compat α β x.1 hα.1 hβ.1]; ring

/-- Holomorphic line bundle `L = 𝒪(1, 1)` on `X = ℙ¹ × ℙ¹`. -/
noncomputable def bundleL : HolomorphicVectorBundle xAtlas 1 where
  Triv := Bool × Bool
  baseSet α := (cp1Chart α.1).source ×ˢ (cp1Chart α.2).source
  isOpen_baseSet α := (cp1Chart α.1).open_source.prod (cp1Chart α.2).open_source
  cover x := xAtlas.cover x
  trans α β x := Matrix.of fun _ _ => o1Trans α.1 β.1 x.1 * o1Trans α.2 β.2 x.2
  trans_self α x _ := by ext a b; fin_cases a; fin_cases b; simp [o1Trans]
  trans_cocycle α β γ x hα hβ hγ := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    calc (o1Trans α.1 β.1 x.1 * o1Trans α.2 β.2 x.2) *
          (o1Trans β.1 γ.1 x.1 * o1Trans β.2 γ.2 x.2)
        = (o1Trans α.1 β.1 x.1 * o1Trans β.1 γ.1 x.1) *
          (o1Trans α.2 β.2 x.2 * o1Trans β.2 γ.2 x.2) := by ring
      _ = o1Trans α.1 γ.1 x.1 * o1Trans α.2 γ.2 x.2 := by
          rw [o1Trans_cocycle α.1 β.1 γ.1 x.1 hα.1 hβ.1 hγ.1,
            o1Trans_cocycle α.2 β.2 γ.2 x.2 hα.2 hβ.2 hγ.2]
  trans_holomorphic α β i p q := by
    intro w hw
    have hopen : IsOpen ((xChart i).target ∩ (xChart i).symm ⁻¹'
        (((cp1Chart α.1).source ×ˢ (cp1Chart α.2).source) ∩
         ((cp1Chart β.1).source ×ˢ (cp1Chart β.2).source))) :=
      (xChart i).continuousOn_symm.isOpen_inter_preimage (xChart i).open_target
        (((cp1Chart α.1).open_source.prod (cp1Chart α.2).open_source).inter
          ((cp1Chart β.1).open_source.prod (cp1Chart β.2).open_source))
    have hev : (fun v : Fin 2 → ℂ =>
        o1Trans α.1 β.1 (((xChart i).symm v).1) *
          o1Trans α.2 β.2 (((xChart i).symm v).2)) =ᶠ[𝓝 w]
        fun v => (if α.1 = β.1 then 1 else if α.1 = i.1 then v 0 else (v 0)⁻¹) *
          (if α.2 = β.2 then 1 else if α.2 = i.2 then v 1 else (v 1)⁻¹) := by
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact congrArg₂ (· * ·) (o1Trans_chart α.1 β.1 i.1 (v 0) hv.2.1.1 hv.2.2.1) (o1Trans_chart α.2 β.2 i.2 (v 1) hv.2.1.2 hv.2.2.2)
    have hd1 : DifferentiableAt ℂ
        (fun v : Fin 2 → ℂ => if α.1 = β.1 then (1 : ℂ) else if α.1 = i.1 then v 0 else (v 0)⁻¹) w := by
      by_cases h1 : α.1 = β.1
      · simp only [h1, ↓reduceIte]; exact differentiableAt_const (1 : ℂ)
      · by_cases h2 : α.1 = i.1
        · simp_rw [if_neg h1, if_pos h2]; exact differentiableAt_apply _ w
        · simp only [h1, h2, ↓reduceIte]
          exact (differentiableAt_apply 0 w).fun_inv (fsFactor_chart_ne α.1 i.1 h2 hw.2.1.1).1
    have hd2 : DifferentiableAt ℂ
        (fun v : Fin 2 → ℂ => if α.2 = β.2 then (1 : ℂ) else if α.2 = i.2 then v 1 else (v 1)⁻¹) w := by
      by_cases h1 : α.2 = β.2
      · simp only [h1, ↓reduceIte]; exact differentiableAt_const (1 : ℂ)
      · by_cases h2 : α.2 = i.2
        · simp_rw [if_neg h1, if_pos h2]; exact differentiableAt_apply _ w
        · simp only [h1, h2, ↓reduceIte]
          exact (differentiableAt_apply 1 w).fun_inv (fsFactor_chart_ne α.2 i.2 h2 hw.2.1.2).1
    exact ((hd1.fun_mul hd2).congr_of_eventuallyEq hev).differentiableWithinAt

/-- Smooth Hermitian metric `h_L = e^{-2 ψ} (h_FS ⊠ h_FS)` on `L = 𝒪(1, 1)`. -/
noncomputable def metricL : HermitianMetric bundleL where
  mat α x := Matrix.of fun _ _ =>
    ((Real.exp (-2 * psi x) * fsFactor α.1 x.1 * fsFactor α.2 x.2 : ℝ) : ℂ)
  smooth α i p q := by
    have hpsi : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
        Real.exp (-2 * (chartC i * u0 (w 0) * u0 (w 1)))) :=
      Real.contDiff_exp.comp
        (contDiff_const.mul ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
          (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))
    have hf : ∀ (γ b : Bool) (l : Fin 2),
        ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
          (if γ = b then (1 : ℝ) else ‖w l‖ ^ 2) * (A0 (w l))⁻¹) := by
      intro γ b l
      have hA : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ => (A0 (w l))⁻¹) :=
        (contDiff_A0.comp (contDiff_apply ℝ ℂ (l : Fin 2))).inv fun w => A0_ne_zero (w l)
      by_cases h : γ = b
      · simp only [h, ↓reduceIte, one_mul]; exact hA
      · simp only [h, ↓reduceIte]
        exact (contDiff_norm_sq.comp (contDiff_apply ℝ ℂ (l : Fin 2))).mul hA
    have hc : ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ =>
        ((Real.exp (-2 * (chartC i * u0 (w 0) * u0 (w 1))) *
          ((if α.1 = i.1 then 1 else ‖w 0‖ ^ 2) * (A0 (w 0))⁻¹) *
          ((if α.2 = i.2 then 1 else ‖w 1‖ ^ 2) * (A0 (w 1))⁻¹) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hpsi.mul (hf α.1 i.1 0)).mul (hf α.2 i.2 1))
    refine hc.contDiffOn.congr fun w hw => ?_
    have h1 : fsFactor α.1 ((cp1Chart i.1).symm (w 0)) =
        (if α.1 = i.1 then 1 else ‖w 0‖ ^ 2) * (A0 (w 0))⁻¹ := by
      by_cases h : α.1 = i.1
      · simp [h, fsFactor_chart_eq]
      · simp [h, (fsFactor_chart_ne α.1 i.1 h hw.2.1).2]
    have h2 : fsFactor α.2 ((cp1Chart i.2).symm (w 1)) =
        (if α.2 = i.2 then 1 else ‖w 1‖ ^ 2) * (A0 (w 1))⁻¹ := by
      by_cases h : α.2 = i.2
      · simp [h, fsFactor_chart_eq]
      · simp [h, (fsFactor_chart_ne α.2 i.2 h hw.2.2).2]
    change ((Real.exp (-2 * psi ((xChart i).symm w)) *
        fsFactor α.1 ((cp1Chart i.1).symm (w 0)) *
        fsFactor α.2 ((cp1Chart i.2).symm (w 1)) : ℝ) : ℂ) = _
    rw [psi_chart_symm i w, h1, h2]
  posDef α x hx := posDef_fin1
    (mul_pos (mul_pos (Real.exp_pos _) (fsFactor_pos α.1 x.1 hx.1)) (fsFactor_pos α.2 x.2 hx.2))
  compat α β x hα hβ := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, bundleL,
      Matrix.of_apply, star_mul]
    push_cast
    rw [fsFactor_compat α.1 β.1 x.1 hα.1 hβ.1, fsFactor_compat α.2 β.2 x.2 hα.2 hβ.2]
    ring

lemma chernCurvature_metricE (m : ℝ) (i : Bool × Bool) (α : Bool) (x : XSurf)
    (_hi : x ∈ (xChart i).source) (hα : x ∈ bundleE.baseSet α) (j k : Fin 2) :
    chernCurvature (metricE m) i α j k (xChart i x) 0 0 =
      modelCurv 1 0 (m * chartC i) (xChart i x) j k := by
  let z := xChart i x
  have heq : chernCurvatureFromMat (fun w => (metricE m).mat α ((xChart i).symm w)) j k z =
      chernCurvatureFromMat
        (fun w => Matrix.of fun _ _ : Fin 1 => (modelMetricVal 1 0 (m * chartC i) w : ℂ)) j k z := by
    let g : (Fin 2 → ℂ) → ℂ := fun w => if α = i.1 then 1 else w 0
    have hhz : z 0 ≠ 0 ∨ α = i.1 := by
      by_cases h : α = i.1
      · exact Or.inr h
      · refine Or.inl (fsFactor_chart_ne α i.1 h ?_).1
        simpa [z, xChart, (cp1Chart i.1).left_inv _hi.1] using hα.1
    have hgn : ∀ᶠ w in 𝓝 z, g w ≠ 0 := by
      by_cases h : α = i.1
      · exact Filter.Eventually.of_forall fun _ => by simp [g, h]
      · have hz0 : z 0 ≠ 0 := hhz.resolve_right h
        filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hz0] with w hw
        simpa [g, h] using hw
    have hgh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
      Filter.Eventually.of_forall fun w => by
        by_cases h : α = i.1 <;> simp [g, h, differentiableAt_apply]
    have hrel : ∀ᶠ w in 𝓝 z,
        ((metricE m).mat α ((xChart i).symm w) 0 0) =
          (g w * star (g w)) * (modelMetricVal 1 0 (m * chartC i) w : ℂ) := by
      by_cases h : α = i.1
      · refine Filter.Eventually.of_forall fun w => ?_
        subst h
        change ((Real.exp (-m * psi ((xChart i).symm w)) *
            fsFactor i.1 ((cp1Chart i.1).symm (w 0)) : ℝ) : ℂ) = _
        simp only [psi_chart_symm, fsFactor_chart_eq, g, ↓reduceIte, star_one, mul_one,
          one_mul, modelMetricVal, pow_one, pow_zero, div_eq_mul_inv]
        push_cast; ring
      · have hz0 : z 0 ≠ 0 := hhz.resolve_right h
        have hsrc : ∀ᶠ w in 𝓝 z, (cp1Chart i.1).symm (w 0) ∈ (cp1Chart α).source := by
          have ho : IsOpen ((fun w : Fin 2 → ℂ => (cp1Chart i.1).symm (w 0)) ⁻¹'
              (cp1Chart α).source) :=
            (cp1Chart α).open_source.preimage
              (((cp1Chart i.1).continuousOn_symm.comp_continuous (continuous_apply 0)
                fun _ => by cases i.1 <;> simp [cp1Chart, cp1Chart0]))
          refine ho.mem_nhds ?_
          simpa [z, xChart, (cp1Chart i.1).left_inv _hi.1] using hα.1
        filter_upwards [hsrc] with w hw
        change ((Real.exp (-m * psi ((xChart i).symm w)) *
            fsFactor α ((cp1Chart i.1).symm (w 0)) : ℝ) : ℂ) = _
        simp only [psi_chart_symm, (fsFactor_chart_ne α i.1 h hw).2, g, h, ↓reduceIte,
          modelMetricVal, pow_one, pow_zero, mul_one, div_eq_mul_inv]
        push_cast; rw [norm_sq_coe']; ring
    have hH_cd : ContDiff ℝ ⊤ (fun w => (modelMetricVal 1 0 (m * chartC i) w : ℂ)) := by
      unfold modelMetricVal; refine Complex.ofRealCLM.contDiff.comp ?_
      refine (Real.contDiff_exp.comp
        ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
          (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2))))).div ?_ (fun w => by
            simp [A0_ne_zero])
      exact ((contDiff_A0.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).pow 1).mul contDiff_const
    exact chernCurvature_rank1_holo_gauge
      (Filter.Eventually.of_forall fun w => (hH_cd.differentiable (by simp)) w)
      (Filter.Eventually.of_forall fun w =>
        Complex.ofReal_ne_zero.mpr (modelMetricVal_pos 1 0 (m * chartC i) w).ne')
      (diffAt_log_del_model 1 0 (m * chartC i) z)
      hgh (fun j0 => by
        by_cases h : α = i.1
        · have heq : (fun w => fderiv ℂ g w (Pi.single j0 1)) = fun _ => 0 := by
            ext w; simp [g, h]
          rw [heq]; exact differentiableAt_const 0
        · have heq : (fun w => fderiv ℂ g w (Pi.single j0 1)) =
              fun _ => (Pi.single j0 (1 : ℂ) : Fin 2 → ℂ) 0 := by
            ext w; have hf : g = fun v : Fin 2 → ℂ => v 0 := by ext v; simp [g, h]
            rw [hf, (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 2) w).fderiv]; rfl
          rw [heq]; exact differentiableAt_const _)
      hgn hrel j k
  exact (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) heq).trans (by rw [chernCurvature_model]; simp only [Nat.cast_one, Nat.cast_zero]; rfl)

lemma chernCurvature_metricL (i α : Bool × Bool) (x : XSurf)
    (hi : x ∈ (xChart i).source) (hα : x ∈ bundleL.baseSet α) (j k : Fin 2) :
    chernCurvature metricL i α j k (xChart i x) 0 0 =
      modelCurv 1 1 (2 * chartC i) (xChart i x) j k := by
  let z := xChart i x
  let g : (Fin 2 → ℂ) → ℂ := fun w =>
    (if α.1 = i.1 then 1 else w 0) * (if α.2 = i.2 then 1 else w 1)
  have hgn : ∀ᶠ w in 𝓝 z, g w ≠ 0 := by
    have h1 : ∀ᶠ w in 𝓝 z, (if α.1 = i.1 then (1 : ℂ) else w 0) ≠ 0 := by
      by_cases h : α.1 = i.1
      · exact Filter.Eventually.of_forall fun _ => by simp [h]
      · have hz0 : z 0 ≠ 0 := (fsFactor_chart_ne α.1 i.1 h
            (by simpa [z, xChart, (cp1Chart i.1).left_inv hi.1] using hα.1)).1
        filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hz0] with w hw
        simpa [h] using hw
    have h2 : ∀ᶠ w in 𝓝 z, (if α.2 = i.2 then (1 : ℂ) else w 1) ≠ 0 := by
      by_cases h : α.2 = i.2
      · exact Filter.Eventually.of_forall fun _ => by simp [h]
      · have hz1 : z 1 ≠ 0 := (fsFactor_chart_ne α.2 i.2 h
            (by simpa [z, xChart, (cp1Chart i.2).left_inv hi.2] using hα.2)).1
        filter_upwards [(isOpen_ne.preimage (continuous_apply 1)).mem_nhds hz1] with w hw
        simpa [h] using hw
    filter_upwards [h1, h2] with w hw1 hw2 using mul_ne_zero hw1 hw2
  have hgh : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
    Filter.Eventually.of_forall fun w => by
      refine DifferentiableAt.mul ?_ ?_
      · by_cases h : α.1 = i.1 <;> simp [h, differentiableAt_apply]
      · by_cases h : α.2 = i.2 <;> simp [h, differentiableAt_apply]
  have hrel : ∀ᶠ w in 𝓝 z,
      (metricL.mat α ((xChart i).symm w) 0 0) =
        (g w * star (g w)) * (modelMetricVal 1 1 (2 * chartC i) w : ℂ) := by
    have ho : IsOpen ((xChart i).symm ⁻¹' bundleL.baseSet α) :=
      (bundleL.isOpen_baseSet α).preimage
        ((xChart i).continuousOn_symm.comp_continuous continuous_id fun _ => Set.mem_univ _)
    have hzmem : z ∈ (xChart i).symm ⁻¹' bundleL.baseSet α := by
      simpa [z, (xChart i).left_inv hi] using hα
    filter_upwards [ho.mem_nhds hzmem] with w hw
    have hf1 : (fsFactor α.1 ((cp1Chart i.1).symm (w 0)) : ℂ) =
        ((if α.1 = i.1 then 1 else w 0) * star (if α.1 = i.1 then (1 : ℂ) else w 0)) *
          ((A0 (w 0) : ℂ))⁻¹ := by
      by_cases h : α.1 = i.1
      · simp [h, fsFactor_chart_eq]
      · simp [h, (fsFactor_chart_ne α.1 i.1 h hw.1).2, norm_sq_coe']
    have hf2 : (fsFactor α.2 ((cp1Chart i.2).symm (w 1)) : ℂ) =
        ((if α.2 = i.2 then 1 else w 1) * star (if α.2 = i.2 then (1 : ℂ) else w 1)) *
          ((A0 (w 1) : ℂ))⁻¹ := by
      by_cases h : α.2 = i.2
      · simp [h, fsFactor_chart_eq]
      · simp [h, (fsFactor_chart_ne α.2 i.2 h hw.2).2, norm_sq_coe']
    change ((Real.exp (-2 * psi ((xChart i).symm w)) *
        fsFactor α.1 ((cp1Chart i.1).symm (w 0)) *
        fsFactor α.2 ((cp1Chart i.2).symm (w 1)) : ℝ) : ℂ) =
      (g w * star (g w)) * (modelMetricVal 1 1 (2 * chartC i) w : ℂ)
    simp only [psi_chart_symm, modelMetricVal, pow_one, g, star_mul]
    push_cast; rw [hf1, hf2]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hH_cd : ContDiff ℝ ⊤ (fun w => (modelMetricVal 1 1 (2 * chartC i) w : ℂ)) := by
    unfold modelMetricVal; refine Complex.ofRealCLM.contDiff.comp ?_
    refine (Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
        (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2))))).div ?_ (fun w => by
          simp [A0_ne_zero])
    simpa using (contDiff_A0.comp (contDiff_apply ℝ ℂ (0 : Fin 2))).mul
      (contDiff_A0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))
  have heq := chernCurvature_rank1_holo_gauge
    (Filter.Eventually.of_forall fun w => (hH_cd.differentiable (by simp)) w)
    (Filter.Eventually.of_forall fun w =>
      Complex.ofReal_ne_zero.mpr (modelMetricVal_pos 1 1 (2 * chartC i) w).ne')
    (diffAt_log_del_model 1 1 (2 * chartC i) z)
    hgh (fun j0 => by
      let g1 : (Fin 2 → ℂ) → ℂ := fun w => if α.1 = i.1 then 1 else w 0
      let g2 : (Fin 2 → ℂ) → ℂ := fun w => if α.2 = i.2 then 1 else w 1
      have hd1 : ∀ w, HasFDerivAt g1
          (if α.1 = i.1 then 0 else ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) w := fun w => by
        by_cases h : α.1 = i.1
        · simp only [g1, h, ↓reduceIte]; exact hasFDerivAt_const (1 : ℂ) w
        · simp only [g1, h, ↓reduceIte]; exact hasFDerivAt_apply (0 : Fin 2) w
      have hd2 : ∀ w, HasFDerivAt g2
          (if α.2 = i.2 then 0 else ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) w := fun w => by
        by_cases h : α.2 = i.2
        · simp only [g2, h, ↓reduceIte]; exact hasFDerivAt_const (1 : ℂ) w
        · simp only [g2, h, ↓reduceIte]; exact hasFDerivAt_apply (1 : Fin 2) w
      have heq : (fun w => fderiv ℂ g w (Pi.single j0 1)) = fun w =>
          g1 w * ((if α.2 = i.2 then (0 : (Fin 2 → ℂ) →L[ℂ] ℂ)
            else ContinuousLinearMap.proj 1) (Pi.single j0 1)) +
          g2 w * ((if α.1 = i.1 then (0 : (Fin 2 → ℂ) →L[ℂ] ℂ)
            else ContinuousLinearMap.proj 0) (Pi.single j0 1)) := by
        ext w; change fderiv ℂ (fun v => g1 v * g2 v) w (Pi.single j0 1) = _; rw [((hd1 w).fun_mul (hd2 w)).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
      rw [heq]
      exact ((hd1 z).differentiableAt.fun_mul (differentiableAt_const _)).fun_add
        ((hd2 z).differentiableAt.fun_mul (differentiableAt_const _)))
    hgn hrel j k
  exact (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) heq).trans (by rw [chernCurvature_model]; simp only [Nat.cast_one]; rfl)

/-! ## Section 6: Kähler polarization `ω = (i / 2π) F(L, h_L)` -/

lemma abs_chartC (i : Bool × Bool) : |chartC i| = 1 / 10 := by
  rcases i with ⟨a, b⟩; cases a <;> cases b <;> norm_num [chartC, boolSign]

lemma chartC_sq (i : Bool × Bool) : (chartC i) ^ 2 = 1 / 100 := by
  rcases i with ⟨a, b⟩; cases a <;> cases b <;> norm_num [chartC, boolSign]

lemma omega_diag_bound (i : Bool × Bool) (z : Fin 2 → ℂ) :
    3 / 5 ≤ 1 - 4 * chartC i * u0 (z 0) * u0 (z 1) ∧
      1 - 4 * chartC i * u0 (z 0) * u0 (z 1) ≤ 7 / 5 := by
  have h1 : |chartC i * u0 (z 0) * u0 (z 1)| ≤ 1 / 10 := by
    rw [abs_mul, abs_mul, abs_chartC]
    calc (1 / 10 : ℝ) * |u0 (z 0)| * |u0 (z 1)|
        ≤ (1 / 10) * 1 * 1 := by
          gcongr; exact abs_u0_le_one (z 0); exact abs_u0_le_one (z 1)
      _ = 1 / 10 := by ring
  rw [abs_le] at h1
  constructor <;> linarith

lemma omega_norm_det_bound (i : Bool × Bool) (z : Fin 2 → ℂ) :
    8 / 25 ≤ (1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 -
        64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 / (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) ∧
      (1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 -
        64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 / (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) ≤ 2 := by
  have hd := omega_diag_bound i z
  have hsq : 9 / 25 ≤ (1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 := by nlinarith
  have hsq_u : (1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 ≤ 49 / 25 := by nlinarith
  have hoff_nn : 0 ≤ 64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
      (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) := by positivity
  have hoff_le : 64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
      (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) ≤ 1 / 25 := by
    have heq : 64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 / (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) =
        4 * (chartC i) ^ 2 * (4 * ‖z 0‖ ^ 2 / A0 (z 0) ^ 2) * (4 * ‖z 1‖ ^ 2 / A0 (z 1) ^ 2) := by
      ring
    rw [heq, chartC_sq, four_norm_sq_div_A0_sq, four_norm_sq_div_A0_sq]
    have hu0 : 0 ≤ 1 - u0 (z 0) ^ 2 ∧ 1 - u0 (z 0) ^ 2 ≤ 1 := by
      have := abs_u0_le_one (z 0); rw [abs_le] at this; constructor <;> nlinarith
    have hu1 : 0 ≤ 1 - u0 (z 1) ^ 2 ∧ 1 - u0 (z 1) ^ 2 ≤ 1 := by
      have := abs_u0_le_one (z 1); rw [abs_le] at this; constructor <;> nlinarith
    nlinarith
  constructor <;> linarith

lemma posDef_hermitian_two {d0 d1 : ℝ} {b : ℂ} (hd0 : 0 < d0) (hdet : 0 < d0 * d1 - ‖b‖ ^ 2) :
    (Matrix.of ![![(d0 : ℂ), b], ![star b, (d1 : ℂ)]]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext j k; fin_cases j <;> fin_cases k <;> simp
  · have hsum : star v ⬝ᵥ (Matrix.of ![![(d0 : ℂ), b], ![star b, (d1 : ℂ)]]).mulVec v =
        ((d0 * ‖v 0 + (b / (d0 : ℂ)) * v 1‖ ^ 2 +
          ((d0 * d1 - ‖b‖ ^ 2) / d0) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      have hd0c : (d0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
      push_cast
      simp only [norm_sq_coe', star_add, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
      field_simp; ring
    rw [hsum]; refine Complex.zero_lt_real.mpr ?_
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext l; fin_cases l <;> assumption)
      simp only [hv1, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact mul_pos hd0 (sq_pos_of_pos (norm_pos_iff.mpr hv0))
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (div_pos hdet hd0) (sq_pos_of_pos (norm_pos_iff.mpr hv1)))

noncomputable def omegaMat (i : Bool × Bool) (z : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j k => (Real.pi : ℂ)⁻¹ * modelCurv 1 1 (2 * chartC i) z j k

lemma omegaMat_posDef (i : Bool × Bool) (z : Fin 2 → ℂ) : (omegaMat i z).PosDef := by
  let s := 1 - 4 * chartC i * u0 (z 0) * u0 (z 1)
  let d0 : ℝ := Real.pi⁻¹ * (s / A0 (z 0) ^ 2)
  let d1 : ℝ := Real.pi⁻¹ * (s / A0 (z 1) ^ 2)
  let b : ℂ := (Real.pi : ℂ)⁻¹ *
    ((8 * (chartC i : ℂ) * star (z 0) * z 1) / ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2))
  have heq : omegaMat i z = Matrix.of ![![(d0 : ℂ), b], ![star b, (d1 : ℂ)]] := by
    ext j k; fin_cases j <;> fin_cases k <;>
      (dsimp only [Fin.zero_eta, Fin.mk_one, omegaMat, modelCurv, d0, d1, b, s];
       simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, star_inv₀,
         star_div₀, star_pow, star_star];
       push_cast; try simp only [Complex.star_def, Complex.conj_ofReal, map_ofNat]
       ring)
  rw [heq]
  have hd0 : 0 < d0 :=
    mul_pos (inv_pos.mpr Real.pi_pos)
      (div_pos (lt_of_lt_of_le (by norm_num) (omega_diag_bound i z).1) (sq_pos_of_pos (A0_pos _)))
  have hdet_eq : d0 * d1 - ‖b‖ ^ 2 =
      (Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ *
        (s ^ 2 - 64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
          (A0 (z 0) ^ 2 * A0 (z 1) ^ 2)) := by
    have hb_norm : ‖b‖ ^ 2 = (Real.pi ^ 2)⁻¹ *
        (64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
          (A0 (z 0) ^ 2 * A0 (z 1) ^ 2) ^ 2) := by
      simp only [b, norm_mul, norm_inv, norm_div, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_pow,
        Real.norm_of_nonneg (A0_pos _).le, Complex.norm_ofNat, Real.norm_eq_abs, norm_star]
      have hcs : |chartC i| ^ 2 = (chartC i) ^ 2 := sq_abs _
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hA0 : A0 (z 0) ≠ 0 := A0_ne_zero _
      have hA1 : A0 (z 1) ≠ 0 := A0_ne_zero _
      field_simp
      rw [← hcs]; ring
    rw [hb_norm]; simp only [d0, d1, s]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hA0 : A0 (z 0) ≠ 0 := A0_ne_zero _
    have hA1 : A0 (z 1) ≠ 0 := A0_ne_zero _
    field_simp
  refine posDef_hermitian_two hd0 ?_
  rw [hdet_eq]
  have hpi2 : 0 < Real.pi := Real.pi_pos; have ha0p := A0_pos (z 0); have ha1p := A0_pos (z 1)
  exact mul_pos (inv_pos.mpr (by positivity))
    (lt_of_lt_of_le (by norm_num) (omega_norm_det_bound i z).1)

lemma omegaMat_det_re (i : Bool × Bool) (z : Fin 2 → ℂ) :
    (omegaMat i z).det.re =
      (Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ *
        ((1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 -
          64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
            (A0 (z 0) ^ 2 * A0 (z 1) ^ 2)) := by
  have hdet : (omegaMat i z).det =
      (((Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ *
        ((1 - 4 * chartC i * u0 (z 0) * u0 (z 1)) ^ 2 -
          64 * (chartC i) ^ 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 /
            (A0 (z 0) ^ 2 * A0 (z 1) ^ 2)) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [omegaMat, modelCurv, Matrix.of_apply]
    push_cast
    simp only [norm_sq_coe']
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
    have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
    field_simp
    ring
  rw [hdet, Complex.ofReal_re]

/-- The polarizing Kähler form `ω = (i / 2π) F(L, h_L)` on `X = ℙ¹ × ℙ¹`. -/
noncomputable def omegaForm : KahlerForm xAtlas where
  mat := omegaMat
  smooth i j k := by
    have hu : ∀ l : Fin 2, ContDiff ℝ ⊤ (fun z : Fin 2 → ℂ => (u0 (z l) : ℂ)) :=
      fun l => Complex.ofRealCLM.contDiff.comp (contDiff_u0.comp (contDiff_apply ℝ ℂ (l : Fin 2)))
    have hA2 : ∀ l : Fin 2, ContDiff ℝ ⊤ (fun z : Fin 2 → ℂ => (A0 (z l) : ℂ) ^ 2) :=
      fun l => (Complex.ofRealCLM.contDiff.comp (contDiff_A0.comp (contDiff_apply ℝ ℂ (l : Fin 2)))).pow 2
    have hc : ContDiff ℝ ⊤ (fun z : Fin 2 → ℂ => omegaMat i z j k) := by
      simp only [omegaMat, Matrix.of_apply]; refine contDiff_const.mul ?_
      fin_cases j <;> fin_cases k <;> simp only [modelCurv, div_eq_mul_inv]
      · refine (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.sub ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
            (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))).mul ((hA2 0).inv fun z => pow_ne_zero 2 (A0_coe_ne_zero _))
      · refine (((contDiff_const.mul
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
          (contDiff_apply ℝ ℂ (1 : Fin 2)))).mul (((hA2 0).mul (hA2 1)).inv fun z => mul_ne_zero (pow_ne_zero 2 (A0_coe_ne_zero _))
            (pow_ne_zero 2 (A0_coe_ne_zero _)))
      · refine (((contDiff_const.mul (contDiff_apply ℝ ℂ (0 : Fin 2))).mul
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ ℂ (1 : Fin 2))))).mul
          (((hA2 0).mul (hA2 1)).inv fun z => mul_ne_zero (pow_ne_zero 2 (A0_coe_ne_zero _))
            (pow_ne_zero 2 (A0_coe_ne_zero _)))
      · refine (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.sub ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
            (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))).mul ((hA2 1).inv fun z => pow_ne_zero 2 (A0_coe_ne_zero _))
    exact hc.contDiffOn
  posDef i z _ := omegaMat_posDef i z
  compat i i' x hi hi' := by
    let z' := xChart i' x
    let z := xChart i x
    have hopen : IsOpen ((xChart i').symm ⁻¹' (xChart i).source) :=
      (xChart i).open_source.preimage
        ((xChart i').continuousOn_symm.comp_continuous continuous_id fun _ => Set.mem_univ _)
    have hsym : (xChart i').symm z' = x := (xChart i').left_inv hi'
    have hz'mem : z' ∈ (xChart i').symm ⁻¹' (xChart i).source := by
      change (xChart i').symm z' ∈ (xChart i).source; rwa [hsym]
    have h1 := cp1Chart_transition i'.1 i.1 (z' 0) hz'mem.1
    have h2 := cp1Chart_transition i'.2 i.2 (z' 1) hz'mem.2
    have hz0 : z 0 = if i'.1 = i.1 then z' 0 else (z' 0)⁻¹ := by
      have : (xChart i ((xChart i').symm z')) 0 = z 0 := by rw [hsym]
      exact this.symm.trans h1.1
    have hz1 : z 1 = if i'.2 = i.2 then z' 1 else (z' 1)⁻¹ := by
      have : (xChart i ((xChart i').symm z')) 1 = z 1 := by rw [hsym]
      exact this.symm.trans h2.1
    let j0 : ℂ := if i'.1 = i.1 then 1 else -((z' 0) ^ 2)⁻¹
    let j1 : ℂ := if i'.2 = i.2 then 1 else -((z' 1) ^ 2)⁻¹
    have hJ : complexJacobian (xChart i ∘ (xChart i').symm) z' =
        Matrix.of ![![j0, 0], ![0, j1]] := by
      have hev0 : (fun w : Fin 2 → ℂ => (xChart i ((xChart i').symm w)) 0) =ᶠ[𝓝 z']
          fun w => if i'.1 = i.1 then w 0 else (w 0)⁻¹ := by
        filter_upwards [hopen.mem_nhds hz'mem] with w hw
        exact (cp1Chart_transition i'.1 i.1 (w 0) hw.1).1
      have hev1 : (fun w : Fin 2 → ℂ => (xChart i ((xChart i').symm w)) 1) =ᶠ[𝓝 z']
          fun w => if i'.2 = i.2 then w 1 else (w 1)⁻¹ := by
        filter_upwards [hopen.mem_nhds hz'mem] with w hw
        exact (cp1Chart_transition i'.2 i.2 (w 1) hw.2).1
      ext r p; fin_cases r <;> fin_cases p <;>
        simp only [Fin.zero_eta, Fin.mk_one, complexJacobian, Function.comp_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [wirtingerDel_congr 0 hev0]
        by_cases h : i'.1 = i.1
        · simp [h, j0, wirtingerDel_coord]
        · simp only [h, ↓reduceIte, j0]
          rw [wirtingerDel_inv 0 (diffAt_coord 0 z') (h1.2 h), wirtingerDel_coord]
          simp [div_eq_mul_inv]
      · rw [wirtingerDel_congr 1 hev0]
        by_cases h : i'.1 = i.1
        · simp [h, wirtingerDel_coord]
        · simp only [h, ↓reduceIte]
          rw [wirtingerDel_inv 1 (diffAt_coord 0 z') (h1.2 h), wirtingerDel_coord]; simp
      · rw [wirtingerDel_congr 0 hev1]
        by_cases h : i'.2 = i.2
        · simp [h, wirtingerDel_coord]
        · simp only [h, ↓reduceIte]
          rw [wirtingerDel_inv 0 (diffAt_coord 1 z') (h2.2 h), wirtingerDel_coord]; simp
      · rw [wirtingerDel_congr 1 hev1]
        by_cases h : i'.2 = i.2
        · simp [h, j1, wirtingerDel_coord]
        · simp only [h, ↓reduceIte, j1]
          rw [wirtingerDel_inv 1 (diffAt_coord 1 z') (h2.2 h), wirtingerDel_coord]
          simp [div_eq_mul_inv]
    change omegaMat i' z' =
      (complexJacobian (xChart i ∘ (xChart i').symm) z').transpose * omegaMat i z *
        (complexJacobian (xChart i ∘ (xChart i').symm) z').map star
    rw [hJ]
    have hcu : chartC i * u0 (z 0) * u0 (z 1) = chartC i' * u0 (z' 0) * u0 (z' 1) := by
      have hu1 : boolSign i.1 * u0 (z 0) = boolSign i'.1 * u0 (z' 0) := by
        rw [hz0]; by_cases h : i'.1 = i.1
        · simp [h]
        · simp only [h, ↓reduceIte, u0_inv (h1.2 h)]
          cases h1b : i.1 <;> cases h2b : i'.1 <;> simp_all [boolSign]
      have hu2 : boolSign i.2 * u0 (z 1) = boolSign i'.2 * u0 (z' 1) := by
        rw [hz1]; by_cases h : i'.2 = i.2
        · simp [h]
        · simp only [h, ↓reduceIte, u0_inv (h2.2 h)]
          cases h1b : i.2 <;> cases h2b : i'.2 <;> simp_all [boolSign]
      calc chartC i * u0 (z 0) * u0 (z 1)
          = (1 / 10 : ℝ) * (boolSign i.1 * u0 (z 0)) * (boolSign i.2 * u0 (z 1)) := by
              simp only [chartC]; ring
        _ = (1 / 10 : ℝ) * (boolSign i'.1 * u0 (z' 0)) * (boolSign i'.2 * u0 (z' 1)) := by
              rw [hu1, hu2]
        _ = chartC i' * u0 (z' 0) * u0 (z' 1) := by simp only [chartC]; ring
    have hA_j0 : j0 * star j0 / (A0 (z 0) : ℂ) ^ 2 = 1 / (A0 (z' 0) : ℂ) ^ 2 := by
      by_cases h : i'.1 = i.1
      · simp [j0, hz0, h]
      · have hnz : z' 0 ≠ 0 := h1.2 h
        have hsnz : star (z' 0) ≠ 0 := star_ne_zero.mpr hnz
        have hAnz : (A0 (z' 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
        simp only [j0, hz0, h, ↓reduceIte, A0_inv hnz, star_neg, star_inv₀, star_pow]
        have h4 : (‖z' 0‖ : ℂ) ^ 4 = (z' 0 * star (z' 0)) ^ 2 := by rw [← norm_sq_coe']; ring
        have hnz' : (‖z' 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
        push_cast; field_simp; rw [h4]; ring
    have hA_j1 : j1 * star j1 / (A0 (z 1) : ℂ) ^ 2 = 1 / (A0 (z' 1) : ℂ) ^ 2 := by
      by_cases h : i'.2 = i.2
      · simp [j1, hz1, h]
      · have hnz : z' 1 ≠ 0 := h2.2 h
        have hsnz : star (z' 1) ≠ 0 := star_ne_zero.mpr hnz
        have hAnz : (A0 (z' 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
        simp only [j1, hz1, h, ↓reduceIte, A0_inv hnz, star_neg, star_inv₀, star_pow]
        have h4 : (‖z' 1‖ : ℂ) ^ 4 = (z' 1 * star (z' 1)) ^ 2 := by rw [← norm_sq_coe']; ring
        have hnz' : (‖z' 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
        push_cast; field_simp; rw [h4]; ring
    have hoff0 : (boolSign i.1 : ℂ) * j0 * star (z 0) / (A0 (z 0) : ℂ) ^ 2 =
        (boolSign i'.1 : ℂ) * star (z' 0) / (A0 (z' 0) : ℂ) ^ 2 := by
      by_cases h : i'.1 = i.1
      · simp [j0, hz0, h]
      · have hnz : z' 0 ≠ 0 := h1.2 h
        have hsnz : star (z' 0) ≠ 0 := star_ne_zero.mpr hnz
        have hAnz : (A0 (z' 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
        have hbs : (boolSign i.1 : ℂ) = -(boolSign i'.1 : ℂ) := by
          cases h1b : i.1 <;> cases h2b : i'.1 <;> simp_all [boolSign]
        simp only [j0, hz0, h, ↓reduceIte, A0_inv hnz, star_inv₀, hbs]
        have h4 : (‖z' 0‖ : ℂ) ^ 4 = (z' 0 * star (z' 0)) ^ 2 := by rw [← norm_sq_coe']; ring
        have hnz' : (‖z' 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
        push_cast; field_simp; rw [h4]; ring
    have hoff1 : (boolSign i.2 : ℂ) * star j1 * z 1 / (A0 (z 1) : ℂ) ^ 2 =
        (boolSign i'.2 : ℂ) * z' 1 / (A0 (z' 1) : ℂ) ^ 2 := by
      by_cases h : i'.2 = i.2
      · simp [j1, hz1, h]
      · have hnz : z' 1 ≠ 0 := h2.2 h
        have hsnz : star (z' 1) ≠ 0 := star_ne_zero.mpr hnz
        have hAnz : (A0 (z' 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
        have hbs : (boolSign i.2 : ℂ) = -(boolSign i'.2 : ℂ) := by
          cases h1b : i.2 <;> cases h2b : i'.2 <;> simp_all [boolSign]
        simp only [j1, hz1, h, ↓reduceIte, A0_inv hnz, star_neg, star_inv₀, star_pow, hbs]
        have h4 : (‖z' 1‖ : ℂ) ^ 4 = (z' 1 * star (z' 1)) ^ 2 := by rw [← norm_sq_coe']; ring
        have hnz' : (‖z' 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hnz)
        push_cast; field_simp; rw [h4]; ring
    ext p q; fin_cases p <;> fin_cases q
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat, modelCurv,
        mul_zero, zero_mul, add_zero, star_zero]
      have hs : 1 - 2 * (2 * chartC i) * u0 (z 0) * u0 (z 1) =
          1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) := by linarith [hcu]
      rw [hs]
      calc (Real.pi : ℂ)⁻¹ * (((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) /
              (A0 (z' 0) : ℂ) ^ 2)
          = (Real.pi : ℂ)⁻¹ * ((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) *
              (1 / (A0 (z' 0) : ℂ) ^ 2) := by ring
        _ = (Real.pi : ℂ)⁻¹ * ((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) *
              (j0 * star j0 / (A0 (z 0) : ℂ) ^ 2) := by rw [← hA_j0]
        _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat, modelCurv,
        mul_zero, zero_mul, add_zero, zero_add, star_zero]
      have hprod := congrArg₂ (· * ·) hoff0 hoff1
      simp only [chartC]; push_cast
      calc (Real.pi : ℂ)⁻¹ *
            (4 * (2 * ((1 / 10 : ℂ) * ↑(boolSign i'.1) * ↑(boolSign i'.2))) *
              star (z' 0) * z' 1 / ((A0 (z' 0) : ℂ) ^ 2 * (A0 (z' 1) : ℂ) ^ 2))
          = (Real.pi : ℂ)⁻¹ * (8 * (1 / 10 : ℂ)) *
              (((boolSign i'.1 : ℂ) * star (z' 0) / (A0 (z' 0) : ℂ) ^ 2) *
               ((boolSign i'.2 : ℂ) * z' 1 / (A0 (z' 1) : ℂ) ^ 2)) := by ring
        _ = (Real.pi : ℂ)⁻¹ * (8 * (1 / 10 : ℂ)) *
              (((boolSign i.1 : ℂ) * j0 * star (z 0) / (A0 (z 0) : ℂ) ^ 2) *
               ((boolSign i.2 : ℂ) * star j1 * z 1 / (A0 (z 1) : ℂ) ^ 2)) := by rw [← hprod]
        _ = _ := by simp only [Complex.star_def, div_eq_mul_inv, mul_inv]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat, modelCurv,
        mul_zero, zero_mul, add_zero, zero_add, star_zero]
      have hp0 : (boolSign i.1 : ℂ) * star j0 * z 0 / (A0 (z 0) : ℂ) ^ 2 =
          (boolSign i'.1 : ℂ) * z' 0 / (A0 (z' 0) : ℂ) ^ 2 := by
        have h := congrArg star hoff0
        simp only [star_div₀, star_mul, star_pow, star_star] at h
        simp only [Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h
      have hp1 : (boolSign i.2 : ℂ) * j1 * star (z 1) / (A0 (z 1) : ℂ) ^ 2 =
          (boolSign i'.2 : ℂ) * star (z' 1) / (A0 (z' 1) : ℂ) ^ 2 := by
        have h := congrArg star hoff1
        simp only [star_div₀, star_mul, star_pow, star_star] at h
        simp only [Complex.star_def, Complex.conj_ofReal] at h ⊢
        linear_combination h
      have hprod := congrArg₂ (· * ·) hp0 hp1
      simp only [chartC]; push_cast
      calc (Real.pi : ℂ)⁻¹ *
            (4 * (2 * ((1 / 10 : ℂ) * ↑(boolSign i'.1) * ↑(boolSign i'.2))) *
              z' 0 * star (z' 1) / ((A0 (z' 0) : ℂ) ^ 2 * (A0 (z' 1) : ℂ) ^ 2))
          = (Real.pi : ℂ)⁻¹ * (8 * (1 / 10 : ℂ)) *
              (((boolSign i'.1 : ℂ) * z' 0 / (A0 (z' 0) : ℂ) ^ 2) *
               ((boolSign i'.2 : ℂ) * star (z' 1) / (A0 (z' 1) : ℂ) ^ 2)) := by ring
        _ = (Real.pi : ℂ)⁻¹ * (8 * (1 / 10 : ℂ)) *
              (((boolSign i.1 : ℂ) * star j0 * z 0 / (A0 (z 0) : ℂ) ^ 2) *
               ((boolSign i.2 : ℂ) * j1 * star (z 1) / (A0 (z 1) : ℂ) ^ 2)) := by rw [← hprod]
        _ = _ := by simp only [Complex.star_def, div_eq_mul_inv, mul_inv]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, omegaMat, modelCurv,
        mul_zero, zero_mul, zero_add, star_zero]
      have hs : 1 - 2 * (2 * chartC i) * u0 (z 0) * u0 (z 1) =
          1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) := by linarith [hcu]
      rw [hs]
      calc (Real.pi : ℂ)⁻¹ * (((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) /
              (A0 (z' 1) : ℂ) ^ 2)
          = (Real.pi : ℂ)⁻¹ * ((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) *
              (1 / (A0 (z' 1) : ℂ) ^ 2) := by ring
        _ = (Real.pi : ℂ)⁻¹ * ((1 - 2 * (2 * chartC i') * u0 (z' 0) * u0 (z' 1) : ℝ) : ℂ) *
              (j1 * star j1 / (A0 (z 1) : ℂ) ^ 2) := by rw [← hA_j1]
        _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
  closed i j k l z _ := by
    have h00_1 : wirtingerDel 1 (fun w => modelCurv 1 1 (2 * chartC i) w 0 0) z =
        8 * (chartC i : ℂ) * (u0 (z 0) : ℂ) * star (z 1) /
          ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2) := by
      let k4 : ℂ := 4 * (chartC i : ℂ)
      let f0 : (Fin 2 → ℂ) → ℂ := fun w => k4 * (u0 (w 0) : ℂ)
      have hf0 : DifferentiableAt ℝ f0 z := (differentiableAt_const k4).fun_mul (diffAt_u0 0 z)
      have hf0_1 : wirtingerDel 1 f0 z = 0 := by
        dsimp [f0]; rw [wirtingerDel_const_mul 1 k4 (diffAt_u0 0 z), wirtingerDel_u0]; simp
      have hfn : (fun w => modelCurv 1 1 (2 * chartC i) w 0 0) =
          fun w => ((A0 (w 0) : ℂ) ^ 2)⁻¹ * ((1 : ℂ) - f0 w * (u0 (w 1) : ℂ)) := by
        ext w; simp only [modelCurv, div_eq_mul_inv, f0, k4]; push_cast; ring
      rw [hfn, wirtingerDel_mul 1 ((diffAt_A0_pow 2 0 z).fun_inv
            (pow_ne_zero 2 (A0_coe_ne_zero _)))
          ((differentiableAt_const (1 : ℂ)).fun_sub
            (hf0.fun_mul (diffAt_u0 1 z))),
        wirtingerDel_inv 1 (diffAt_A0_pow 2 0 z) (pow_ne_zero 2 (A0_coe_ne_zero _)),
        wirtingerDel_A0_sq,
        wirtingerDel_sub 1 (differentiableAt_const (1 : ℂ))
          (hf0.fun_mul (diffAt_u0 1 z)),
        wirtingerDel_const,
        wirtingerDel_mul 1 hf0 (diffAt_u0 1 z), hf0_1, wirtingerDel_u0]
      simp only [Fin.zero_ne_one, ↓reduceIte, neg_zero, zero_div, zero_mul,
        zero_add, zero_sub]
      have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have h01' : ¬((0 : Fin 2) = 1) := Fin.zero_ne_one; simp only [f0, k4, Fin.isValue]; field_simp [A0_coe_ne_zero (z 0), A0_coe_ne_zero (z 1)]; ring
    have h10_0 : wirtingerDel 0 (fun w => modelCurv 1 1 (2 * chartC i) w 1 0) z =
        8 * (chartC i : ℂ) * (u0 (z 0) : ℂ) * star (z 1) /
          ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2) := by
      have hfn : (fun w => modelCurv 1 1 (2 * chartC i) w 1 0) =
          fun w => (8 * (chartC i : ℂ) * star (w 1) * ((A0 (w 1) : ℂ) ^ 2)⁻¹) *
            (w 0 / (A0 (w 0) : ℂ) ^ 2) := by
        ext w; simp only [modelCurv, div_eq_mul_inv]; push_cast; ring
      have hdL : DifferentiableAt ℝ
          (fun w : Fin 2 → ℂ => 8 * (chartC i : ℂ) * star (w 1) * ((A0 (w 1) : ℂ) ^ 2)⁻¹) z :=
        ((differentiableAt_const _).fun_mul (diffAt_star_coord 1 z)).fun_mul
          ((diffAt_A0_pow 2 1 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _)))
      have hdR : DifferentiableAt ℝ (fun w : Fin 2 → ℂ => w 0 / (A0 (w 0) : ℂ) ^ 2) z := by
        simpa only [div_eq_mul_inv] using
          (diffAt_coord 0 z).fun_mul ((diffAt_A0_pow 2 0 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _)))
      have hL0 : wirtingerDel 0
          (fun w : Fin 2 → ℂ => 8 * (chartC i : ℂ) * star (w 1) * ((A0 (w 1) : ℂ) ^ 2)⁻¹) z = 0 := by
        rw [wirtingerDel_mul 0 ((differentiableAt_const _).fun_mul (diffAt_star_coord 1 z))
            ((diffAt_A0_pow 2 1 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _))),
          wirtingerDel_const_mul 0 _ (diffAt_star_coord 1 z), wirtingerDel_star_coord,
          wirtingerDel_inv 0 (diffAt_A0_pow 2 1 z) (pow_ne_zero 2 (A0_coe_ne_zero _)),
          wirtingerDel_A0_sq]
        simp
      rw [hfn, wirtingerDel_mul 0 hdL hdR, hL0, zero_mul, zero_add,
        wirtingerDel_div 0 (diffAt_coord 0 z) (diffAt_A0_pow 2 0 z)
          (pow_ne_zero 2 (A0_coe_ne_zero _)),
        wirtingerDel_coord, wirtingerDel_A0_sq]
      simp only [↓reduceIte, u0_coe]
      have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
      field_simp [hA0, hA1]; rw [A0_coe (z 0)]; ring
    have h11_0 : wirtingerDel 0 (fun w => modelCurv 1 1 (2 * chartC i) w 1 1) z =
        8 * (chartC i : ℂ) * star (z 0) * (u0 (z 1) : ℂ) /
          ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2) := by
      let k4 : ℂ := 4 * (chartC i : ℂ)
      let f1 : (Fin 2 → ℂ) → ℂ := fun w => k4 * (u0 (w 1) : ℂ)
      have hf1 : DifferentiableAt ℝ f1 z := (differentiableAt_const k4).fun_mul (diffAt_u0 1 z)
      have hf1_0 : wirtingerDel 0 f1 z = 0 := by
        dsimp [f1]; rw [wirtingerDel_const_mul 0 k4 (diffAt_u0 1 z), wirtingerDel_u0]; simp
      have hfn : (fun w => modelCurv 1 1 (2 * chartC i) w 1 1) =
          fun w => ((A0 (w 1) : ℂ) ^ 2)⁻¹ * ((1 : ℂ) - f1 w * (u0 (w 0) : ℂ)) := by
        ext w; simp only [modelCurv, div_eq_mul_inv, f1, k4]; push_cast; ring
      have hprod1 : DifferentiableAt ℝ (fun w => f1 w * (u0 (w 0) : ℂ)) z :=
        hf1.fun_mul (diffAt_u0 0 z)
      have hsub1 : DifferentiableAt ℝ (fun w => (1 : ℂ) - f1 w * (u0 (w 0) : ℂ)) z :=
        (differentiableAt_const (1 : ℂ)).fun_sub hprod1
      rw [hfn, wirtingerDel_mul 0 ((diffAt_A0_pow 2 1 z).fun_inv
            (pow_ne_zero 2 (A0_coe_ne_zero _))) hsub1,
        wirtingerDel_inv 0 (diffAt_A0_pow 2 1 z) (pow_ne_zero 2 (A0_coe_ne_zero _)),
        wirtingerDel_A0_sq,
        wirtingerDel_sub 0 (f := fun _ => (1 : ℂ)) (g := fun w => f1 w * (u0 (w 0) : ℂ)) (differentiableAt_const (1 : ℂ)) (hf1.fun_mul (diffAt_u0 0 z)),
        wirtingerDel_const, wirtingerDel_mul 0 (f := f1) (g := fun w => (u0 (w 0) : ℂ)) hf1 (diffAt_u0 0 z), hf1_0, wirtingerDel_u0]
      simp only [Fin.zero_ne_one.symm, ↓reduceIte, neg_zero, zero_div, zero_mul,
        zero_add, zero_sub]
      have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have h10' : ¬((1 : Fin 2) = 0) := Fin.zero_ne_one.symm; simp only [f1, k4, Fin.isValue]; field_simp [A0_coe_ne_zero (z 0), A0_coe_ne_zero (z 1)]; ring
    have h01_1 : wirtingerDel 1 (fun w => modelCurv 1 1 (2 * chartC i) w 0 1) z =
        8 * (chartC i : ℂ) * star (z 0) * (u0 (z 1) : ℂ) /
          ((A0 (z 0) : ℂ) ^ 2 * (A0 (z 1) : ℂ) ^ 2) := by
      have hfn : (fun w => modelCurv 1 1 (2 * chartC i) w 0 1) =
          fun w => (8 * (chartC i : ℂ) * star (w 0) * ((A0 (w 0) : ℂ) ^ 2)⁻¹) *
            (w 1 / (A0 (w 1) : ℂ) ^ 2) := by
        ext w; simp only [modelCurv, div_eq_mul_inv]; push_cast; ring
      have hdL : DifferentiableAt ℝ
          (fun w : Fin 2 → ℂ => 8 * (chartC i : ℂ) * star (w 0) * ((A0 (w 0) : ℂ) ^ 2)⁻¹) z :=
        ((differentiableAt_const _).fun_mul (diffAt_star_coord 0 z)).fun_mul
          ((diffAt_A0_pow 2 0 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _)))
      have hdR : DifferentiableAt ℝ (fun w : Fin 2 → ℂ => w 1 / (A0 (w 1) : ℂ) ^ 2) z := by
        simpa only [div_eq_mul_inv] using
          (diffAt_coord 1 z).fun_mul ((diffAt_A0_pow 2 1 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _)))
      have hL1 : wirtingerDel 1
          (fun w : Fin 2 → ℂ => 8 * (chartC i : ℂ) * star (w 0) * ((A0 (w 0) : ℂ) ^ 2)⁻¹) z = 0 := by
        rw [wirtingerDel_mul 1 ((differentiableAt_const _).fun_mul (diffAt_star_coord 0 z))
            ((diffAt_A0_pow 2 0 z).fun_inv (pow_ne_zero 2 (A0_coe_ne_zero _))),
          wirtingerDel_const_mul 1 _ (diffAt_star_coord 0 z), wirtingerDel_star_coord,
          wirtingerDel_inv 1 (diffAt_A0_pow 2 0 z) (pow_ne_zero 2 (A0_coe_ne_zero _)),
          wirtingerDel_A0_sq]
        simp
      rw [hfn, wirtingerDel_mul 1 hdL hdR, hL1, zero_mul, zero_add,
        wirtingerDel_div 1 (diffAt_coord 1 z) (diffAt_A0_pow 2 1 z)
          (pow_ne_zero 2 (A0_coe_ne_zero _)),
        wirtingerDel_coord, wirtingerDel_A0_sq]
      simp only [↓reduceIte, u0_coe]
      have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
      have h1z : 1 + z 1 * star (z 1) ≠ 0 := A0_coe (z 1) ▸ hA1
      field_simp [hA0, hA1]; try rw [A0_coe (z 0)]
      try rw [A0_coe (z 1)]
      ring
    have hmc : ∀ a b : Fin 2, DifferentiableAt ℝ
        (fun w => modelCurv 1 1 (2 * chartC i) w a b) z := by
      intro a b
      have hA2 : ∀ r : Fin 2, ContDiff ℝ ⊤ (fun w : Fin 2 → ℂ => ((A0 (w r) : ℂ) ^ 2)⁻¹) :=
        fun r => ((Complex.ofRealCLM.contDiff.comp
          (contDiff_A0.comp (contDiff_apply ℝ ℂ r))).pow 2).inv
          fun _ => pow_ne_zero 2 (A0_coe_ne_zero _)
      have hcd : ContDiff ℝ ⊤ (fun w => modelCurv 1 1 (2 * chartC i) w a b) := by
        fin_cases a <;> fin_cases b <;>
          simp only [modelCurv, div_eq_mul_inv]
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
            ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
              (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))).mul (hA2 0)
        · exact (((contDiff_const.mul
            (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
              (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
            (contDiff_apply ℝ ℂ (1 : Fin 2)))).mul (((Complex.ofRealCLM.contDiff.comp (contDiff_A0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).pow 2 |>.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_A0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))).pow 2)).inv fun _ => mul_ne_zero (pow_ne_zero 2 (A0_coe_ne_zero _)) (pow_ne_zero 2 (A0_coe_ne_zero _)))
        · exact (((contDiff_const.mul (contDiff_apply ℝ ℂ (0 : Fin 2))).mul
            (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
              (contDiff_apply ℝ ℂ (1 : Fin 2))))).mul (((Complex.ofRealCLM.contDiff.comp (contDiff_A0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).pow 2 |>.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_A0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))).pow 2)).inv fun _ => mul_ne_zero (pow_ne_zero 2 (A0_coe_ne_zero _)) (pow_ne_zero 2 (A0_coe_ne_zero _)))
        · exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
            ((contDiff_const.mul (contDiff_u0.comp (contDiff_apply ℝ ℂ (0 : Fin 2)))).mul
              (contDiff_u0.comp (contDiff_apply ℝ ℂ (1 : Fin 2)))))).mul (hA2 1)
      exact (hcd.differentiable (by simp)) z
    fin_cases l <;> fin_cases j <;> fin_cases k
    · rfl
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, omegaMat, Matrix.of_apply]
      rw [wirtingerDel_const_mul 0 _ (hmc 1 0), wirtingerDel_const_mul 1 _ (hmc 0 0), h10_0, h00_1]
    · simp only [Fin.zero_eta, Fin.mk_one, omegaMat, Matrix.of_apply]
      rw [wirtingerDel_const_mul 0 _ (hmc 1 1), wirtingerDel_const_mul 1 _ (hmc 0 1), h11_0, h01_1]
    · simp only [Fin.zero_eta, Fin.mk_one, omegaMat, Matrix.of_apply]
      rw [wirtingerDel_const_mul 1 _ (hmc 0 0), wirtingerDel_const_mul 0 _ (hmc 1 0), h00_1, h10_0]
    · simp only [Fin.zero_eta, Fin.mk_one, omegaMat, Matrix.of_apply]
      rw [wirtingerDel_const_mul 1 _ (hmc 0 1), wirtingerDel_const_mul 0 _ (hmc 1 1), h01_1, h11_0]
    · rfl
    · rfl

lemma omegaForm_isPolarization : IsPolarization omegaForm :=
  ⟨bundleL, metricL, fun i α x hi hα j k =>
    congrArg ((Real.pi : ℂ)⁻¹ * ·) (chernCurvature_metricL i α x hi hα j k).symm⟩

/-! ## Section 7: Stability, Griffiths non-negativity of `h₀`, HE equation for `h`, failure of
Griffiths non-negativity of `h` -/

lemma bundleE_stable [MeasurableSpace XSurf] : IsSlopeStable omegaForm bundleE := by
  intro _ s hs0 hs1; omega

lemma h0_griffithsNonneg : IsGriffithsNonneg (metricE 0) := by
  intro i α x hi hα v e
  have hcurv : ∀ j k : Fin 2, chernCurvature (metricE 0) i α j k (xChart i x) 0 0 =
      if j = 0 ∧ k = 0 then ((A0 (xChart i x 0) ^ 2 : ℝ) : ℂ)⁻¹ else 0 := by
    intro j k
    rw [chernCurvature_metricE 0 i α x hi hα j k]
    fin_cases j <;> fin_cases k <;> simp [modelCurv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
    Fin.sum_univ_two, Pi.star_apply]
  change 0 ≤ (star (e 0) * (((metricE 0).mat α x 0 0 * (v 0 * star (v 0) * chernCurvature (metricE 0) i α 0 0 (xChart i x) 0 0 + v 0 * star (v 1) * chernCurvature (metricE 0) i α 0 1 (xChart i x) 0 0 + (v 1 * star (v 0) * chernCurvature (metricE 0) i α 1 0 (xChart i x) 0 0 + v 1 * star (v 1) * chernCurvature (metricE 0) i α 1 1 (xChart i x) 0 0))) * e 0)).re
  rw [hcurv 0 0, hcurv 0 1, hcurv 1 0, hcurv 1 1]
  have hH : (metricE 0).mat α x 0 0 = ((fsFactor α x.1 : ℝ) : ℂ) := by simp [metricE]
  rw [hH]
  have hval : star (e 0) * ((fsFactor α x.1 : ℂ) *
      (v 0 * star (v 0) * ((A0 (xChart i x 0) ^ 2 : ℝ) : ℂ)⁻¹) * e 0) =
      ((fsFactor α x.1 * ‖e 0‖ ^ 2 * ‖v 0‖ ^ 2 * (A0 (xChart i x 0) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; simp only [norm_sq_coe']; ring
  have h10 : ¬((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  have h01 : ¬((0 : Fin 2) = 1) := Fin.zero_ne_one
  simp only [Fin.isValue, h10, and_self, and_false, false_and, ↓reduceIte,
    mul_zero, add_zero]
  rw [hval, Complex.ofReal_re]
  have hfp : 0 < fsFactor α x.1 := fsFactor_pos α x.1 hα.1
  positivity

/-- Exact pointwise Hermitian-Einstein identity `tr_ω((i / 2π) F(E, h)) = 1 · Id_E` everywhere on
`X = ℙ¹ × ℙ¹`. -/
lemma h_kahlerTrace_eq_one (i : Bool × Bool) (α : Bool) (x : XSurf)
    (hi : x ∈ (xChart i).source) (hα : x ∈ bundleE.baseSet α) :
    kahlerTrace omegaForm (metricE 1) i α x = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext a b; fin_cases a; fin_cases b
  let z := xChart i x
  simp only [kahlerTrace, kahlerTraceFromMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply_eq]
  have hcurv : ∀ j k : Fin 2,
      chernCurvatureFromMat (fun w => (metricE 1).mat α ((xChart i).symm w)) j k z 0 0 =
        modelCurv 1 0 (chartC i) z j k := by
    intro j k
    have h := chernCurvature_metricE 1 i α x hi hα j k; rw [one_mul] at h; exact h
  have hsum : (∑ j : Fin 2, ∑ k : Fin 2,
      ((omegaForm.mat i z)⁻¹ k j) *
        chernCurvatureFromMat (fun w => (metricE 1).mat α ((xAtlas.chart i).symm w)) j k z 0 0) =
      (omegaMat i z)⁻¹ 0 0 * modelCurv 1 0 (chartC i) z 0 0 +
        (omegaMat i z)⁻¹ 1 0 * modelCurv 1 0 (chartC i) z 0 1 +
        ((omegaMat i z)⁻¹ 0 1 * modelCurv 1 0 (chartC i) z 1 0 +
          (omegaMat i z)⁻¹ 1 1 * modelCurv 1 0 (chartC i) z 1 1) := by
    simp only [Fin.sum_univ_two, Fin.isValue, xAtlas]
    rw [hcurv 0 0, hcurv 0 1, hcurv 1 0, hcurv 1 1]; rfl
  change (Real.pi : ℂ)⁻¹ * (∑ j : Fin 2, ∑ k : Fin 2,
      ((omegaForm.mat i z)⁻¹ k j) *
        chernCurvatureFromMat (fun w => (metricE 1).mat α ((xAtlas.chart i).symm w)) j k z 0 0) = 1
  rw [hsum]
  have hdet_pos : 0 < (omegaMat i z).det.re := by
    rw [omegaMat_det_re]
    have hpi2 : 0 < Real.pi := Real.pi_pos; have ha0p := A0_pos (z 0); have ha1p := A0_pos (z 1)
    exact mul_pos (inv_pos.mpr (by positivity))
      (lt_of_lt_of_le (by norm_num) (omega_norm_det_bound i z).1)
  have hdet_ne : (omegaMat i z).det ≠ 0 := fun h0 => by simp [h0] at hdet_pos
  have hinv : (omegaMat i z)⁻¹ =
      (omegaMat i z).det⁻¹ •
        Matrix.of ![![omegaMat i z 1 1, -omegaMat i z 0 1],
          ![-omegaMat i z 1 0, omegaMat i z 0 0]] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  rw [hinv]
  simp only [Fin.isValue, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hkey : (Real.pi : ℂ)⁻¹ *
      (omegaMat i z 1 1 * modelCurv 1 0 (chartC i) z 0 0 +
        (-omegaMat i z 1 0) * modelCurv 1 0 (chartC i) z 0 1 +
        ((-omegaMat i z 0 1) * modelCurv 1 0 (chartC i) z 1 0 +
          omegaMat i z 0 0 * modelCurv 1 0 (chartC i) z 1 1)) =
      (omegaMat i z).det := by
    rw [Matrix.det_fin_two]
    simp only [omegaMat, modelCurv, Matrix.of_apply]
    push_cast
    have hA0 : (A0 (z 0) : ℂ) ≠ 0 := A0_coe_ne_zero _
    have hA1 : (A0 (z 1) : ℂ) ≠ 0 := A0_coe_ne_zero _
    field_simp
    ring
  calc (Real.pi : ℂ)⁻¹ * _
      = (omegaMat i z).det⁻¹ * ((Real.pi : ℂ)⁻¹ *
          (omegaMat i z 1 1 * modelCurv 1 0 (chartC i) z 0 0 +
            (-omegaMat i z 1 0) * modelCurv 1 0 (chartC i) z 0 1 +
            ((-omegaMat i z 0 1) * modelCurv 1 0 (chartC i) z 1 0 +
              omegaMat i z 0 0 * modelCurv 1 0 (chartC i) z 1 1))) := by ring
    _ = (omegaMat i z).det⁻¹ * (omegaMat i z).det := by rw [hkey]
    _ = 1 := inv_mul_cancel₀ hdet_ne

lemma integrable_A0_inv_sq : Integrable (fun z : ℂ => (A0 z ^ 2)⁻¹) volume := by
  have hdom : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
      (volume.prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have hmp : MeasurePreserving (⇑Complex.equivRealProdCLM) volume (volume.prod volume) :=
    Complex.volume_preserving_equiv_real_prod
  have hdomC : Integrable (fun z : ℂ => (1 + z.re ^ 2)⁻¹ * (1 + z.im ^ 2)⁻¹) volume :=
    hmp.integrable_comp_of_integrable hdom
  refine hdomC.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (contDiff_A0.continuous.pow 2).inv₀ (fun z => pow_ne_zero 2 (A0_ne_zero z))
      |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    unfold A0; rw [hns]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re ^ 2), sq_nonneg (z.im ^ 2)]

lemma kahlerVolume_pos_and_finite [MeasurableSpace XSurf] [BorelSpace XSurf] :
    0 < (kahlerVolumeMeasure omegaForm Set.univ).toReal := by
  let μ := kahlerVolumeMeasure omegaForm
  have hmeas_symm : ∀ i : Bool × Bool, Measurable (xChart i).symm := fun i =>
    ((xChart i).continuousOn_symm.comp_continuous continuous_id fun _ => Set.mem_univ _).measurable
  -- Positive lower bound from chart (false, false) on unit ball
  have hpos : 0 < μ Set.univ := by
    have hle : localKahlerMeasure omegaForm (false, false) Set.univ ≤ μ Set.univ :=
      le_iSup (fun i => localKahlerMeasure omegaForm i) (false, false) Set.univ
    refine lt_of_lt_of_le ?_ hle
    change 0 < (((volume.restrict (xChart (false, false)).target).withDensity
      (fun z => ENNReal.ofReal (omegaMat (false, false) z).det.re)).map
      (xChart (false, false)).symm) Set.univ
    rw [show (xChart (false, false)).target = Set.univ from rfl, Measure.restrict_univ,
      Measure.map_apply (hmeas_symm (false, false)) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    let B : Set (Fin 2 → ℂ) := Metric.ball 0 1
    have hB_le : ∫⁻ z in B, ENNReal.ofReal (omegaMat (false, false) z).det.re ∂volume ≤
        ∫⁻ z, ENNReal.ofReal (omegaMat (false, false) z).det.re ∂volume :=
      setLIntegral_le_lintegral B _
    refine lt_of_lt_of_le ?_ hB_le
    let c0 : ENNReal := ENNReal.ofReal ((Real.pi ^ 2 * 4 * 4)⁻¹ * (8 / 25))
    have hc0 : 0 < c0 := ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by have := Real.pi_pos; positivity)) (by norm_num))
    have hlow : ∀ z ∈ B, c0 ≤ ENNReal.ofReal (omegaMat (false, false) z).det.re := by
      intro z hz
      refine ENNReal.ofReal_le_ofReal ?_
      rw [omegaMat_det_re]
      have hz0 : ‖z 0‖ ≤ 1 := le_of_lt ((norm_le_pi_norm z 0).trans_lt (by simpa [B] using hz))
      have hz1 : ‖z 1‖ ≤ 1 := le_of_lt ((norm_le_pi_norm z 1).trans_lt (by simpa [B] using hz))
      have hA0 : A0 (z 0) ^ 2 ≤ 4 := by unfold A0; have hs : ‖z 0‖ ^ 2 ≤ 1 := by { rw [sq]; simpa using mul_le_mul hz0 hz0 (norm_nonneg (z 0)) zero_le_one }; nlinarith [sq_nonneg (‖z 0‖ ^ 2)]
      have hA1 : A0 (z 1) ^ 2 ≤ 4 := by unfold A0; have hs : ‖z 1‖ ^ 2 ≤ 1 := by { rw [sq]; simpa using mul_le_mul hz1 hz1 (norm_nonneg (z 1)) zero_le_one }; nlinarith [sq_nonneg (‖z 1‖ ^ 2)]
      have h1 : (Real.pi ^ 2 * 4 * 4)⁻¹ ≤
          (Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ :=
        inv_anti₀ (mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos (A0_pos _)))
          (sq_pos_of_pos (A0_pos _))) (by
            have hprod : A0 (z 0) ^ 2 * A0 (z 1) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (A0 (z 0)), sq_nonneg (A0 (z 1))]
            have hp : 0 ≤ Real.pi ^ 2 := sq_nonneg _
            nlinarith)
      exact mul_le_mul h1 (omega_norm_det_bound (false, false) z).1 (by norm_num) (by positivity)
    have hlint : c0 * volume B ≤
        ∫⁻ z in B, ENNReal.ofReal (omegaMat (false, false) z).det.re ∂volume := by
      calc c0 * volume B = ∫⁻ _ in B, c0 ∂volume := by simp
        _ ≤ _ := setLIntegral_mono' measurableSet_ball hlow
    exact lt_of_lt_of_le (ENNReal.mul_pos hc0.ne'
      (Metric.measure_ball_pos volume (0 : Fin 2 → ℂ) zero_lt_one).ne') hlint
  -- Finite upper bound by summing the 4 finite chart measures
  have hfin : μ Set.univ < ⊤ := by
    have hdom_i : ∀ i : Bool × Bool, localKahlerMeasure omegaForm i Set.univ < ⊤ := by
      intro i
      change (((volume.restrict (xChart i).target).withDensity
        (fun z => ENNReal.ofReal (omegaMat i z).det.re)).map (xChart i).symm) Set.univ < ⊤
      rw [show (xChart i).target = Set.univ from rfl, Measure.restrict_univ,
        Measure.map_apply (hmeas_symm i) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hprod : Integrable (fun p : ℂ × ℂ => (A0 p.1 ^ 2)⁻¹ * (A0 p.2 ^ 2)⁻¹)
          (volume.prod volume) :=
        integrable_A0_inv_sq.mul_prod integrable_A0_inv_sq
      have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℂ))
          (volume : Measure (Fin 2 → ℂ)) ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
        MeasureTheory.volume_preserving_finTwoArrow ℂ
      have hint2 : Integrable
          (fun z : Fin 2 → ℂ => 2 * ((A0 (z 0) ^ 2)⁻¹ * (A0 (z 1) ^ 2)⁻¹)) volume :=
        (hmp.integrable_comp_of_integrable hprod).const_mul 2
      have hle_fn : ∀ z : Fin 2 → ℂ,
          ENNReal.ofReal (omegaMat i z).det.re ≤
            ENNReal.ofReal (2 * ((A0 (z 0) ^ 2)⁻¹ * (A0 (z 1) ^ 2)⁻¹)) := by
        intro z; refine ENNReal.ofReal_le_ofReal ?_
        rw [omegaMat_det_re]
        have hpi1 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hinv : (Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ ≤
            (A0 (z 0) ^ 2)⁻¹ * (A0 (z 1) ^ 2)⁻¹ := by
          have ha0p := A0_pos (z 0); have ha1p := A0_pos (z 1)
          have hp : 0 < A0 (z 0) ^ 2 * A0 (z 1) ^ 2 := by positivity
          rw [← mul_inv]
          refine inv_anti₀ hp ?_
          nlinarith
        calc (Real.pi ^ 2 * A0 (z 0) ^ 2 * A0 (z 1) ^ 2)⁻¹ * _
            ≤ ((A0 (z 0) ^ 2)⁻¹ * (A0 (z 1) ^ 2)⁻¹) * 2 :=
              mul_le_mul hinv (omega_norm_det_bound i z).2
                (lt_of_lt_of_le (by norm_num) (omega_norm_det_bound i z).1).le (by positivity)
          _ = 2 * ((A0 (z 0) ^ 2)⁻¹ * (A0 (z 1) ^ 2)⁻¹) := by ring
      exact lt_of_le_of_lt (lintegral_mono hle_fn) (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) hint2.2)
    let s : Finset (Bool × Bool) := Finset.univ
    let ν : Measure XSurf := s.sum (fun i : Bool × Bool => localKahlerMeasure omegaForm i)
    have hμ_le : μ ≤ ν := iSup_le fun i : Bool × Bool =>
      Finset.single_le_sum (f := fun j : Bool × Bool => localKahlerMeasure omegaForm j)
        (fun j _ => bot_le) (Finset.mem_univ i)
    refine lt_of_le_of_lt (hμ_le Set.univ) ?_
    have hν : ν Set.univ = ∑ i ∈ s, localKahlerMeasure omegaForm i Set.univ := by
      dsimp only [ν]; exact Measure.coe_finsetSum s _ ▸ Finset.sum_apply Set.univ s _
    rw [hν]
    rw [ENNReal.sum_lt_top]; exact fun i _ => hdom_i i
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

lemma h_isHermitianEinstein [MeasurableSpace XSurf] [BorelSpace XSurf] :
    IsHermitianEinstein omegaForm (metricE 1) := by
  have hsc : ∀ x : XSurf, scalarKahlerTrace omegaForm (metricE 1) x = 1 := by
    intro x
    unfold scalarKahlerTrace
    rw [h_kahlerTrace_eq_one _ _ x (xAtlas.cover x).choose_spec (bundleE.cover x).choose_spec]
    simp
  have hV : 0 < (kahlerVolumeMeasure omegaForm Set.univ).toReal :=
    kahlerVolume_pos_and_finite
  have hfin : IsFiniteMeasure (kahlerVolumeMeasure omegaForm) :=
    ⟨lt_top_iff_ne_top.mpr fun ht => by simp [ht] at hV⟩
  have hconst : heConstant omegaForm (metricE 1) = 1 := by
    unfold heConstant chernOneDegree kahlerTopIntegral
    simp_rw [hsc]
    rw [MeasureTheory.integral_const, Measure.real_def, smul_eq_mul, mul_one]
    norm_num [Nat.factorial]
    field_simp [hV.ne']
  intro i α x hi hα
  rw [h_kahlerTrace_eq_one i α x hi hα, hconst, Complex.ofReal_one, one_smul]

lemma h_not_griffithsNonneg : ¬ IsGriffithsNonneg (metricE 1) := by
  intro hgr
  let x0 : XSurf := (some (0 : ℂ), some (0 : ℂ))
  have hne0 : (some (0 : ℂ) : CP1) ∈ (cp1Chart false).source := fun h => by cases h
  have hx_src : x0 ∈ (xChart (false, false)).source := ⟨hne0, hne0⟩
  have hx_base : x0 ∈ bundleE.baseSet false := ⟨hne0, Set.mem_univ _⟩
  have h0 := hgr (false, false) false x0 hx_src hx_base (![0, 1] : Fin 2 → ℂ) (![1] : Fin 1 → ℂ)
  have hzx : xChart (false, false) x0 = ![0, 0] := by
    ext l; fin_cases l <;> rfl
  have hF11 : chernCurvature (metricE 1) ((false, false) : xAtlas.Chart) (false : bundleE.Triv) 1 1 (xChart (false, false) x0) 0 0 =
      ((-1 / 5 : ℝ) : ℂ) := by
    rw [chernCurvature_metricE 1 (false, false) false x0 hx_src hx_base 1 1, hzx]
    simp [modelCurv, chartC, boolSign, u0, A0]
    norm_num
  have hH0 : (metricE 1).mat false x0 0 0 = ((Real.exp (-1 / 10) : ℝ) : ℂ) := by
    simp [metricE, x0, psi, cp1U, u0, fsFactor, A0]
    norm_num
  have h0' : 0 ≤ (((Real.exp (-1 / 10) : ℝ) : ℂ) * ((-1 / 5 : ℝ) : ℂ)).re := by
    have heq : (star (![(1 : ℂ)] : Fin 1 → ℂ) ⬝ᵥ
        ((metricE 1).mat false x0 *
          ∑ j : Fin 2, ∑ k : Fin 2,
            ((![(0 : ℂ), 1] : Fin 2 → ℂ) j * star ((![(0 : ℂ), 1] : Fin 2 → ℂ) k)) •
              chernCurvature (metricE 1) ((false, false) : xAtlas.Chart) (false : bundleE.Triv)
                j k (xAtlas.chart (false, false) x0)).mulVec (![(1 : ℂ)] : Fin 1 → ℂ)) =
        ((Real.exp (-1 / 10) : ℝ) : ℂ) * ((-1 / 5 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_one, star_zero, zero_mul,
        mul_zero, zero_add, add_zero, one_mul, mul_one]
      change (metricE 1).mat false x0 0 0 *
        chernCurvature (metricE 1) (false, false) false 1 1 (xChart (false, false) x0) 0 0 = _
      rw [hH0, hF11]
    rw [← heq]; exact h0
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at h0'
  have hneg : Real.exp (-1 / 10) * (-1 / 5) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by norm_num)
  linarith [h0']

theorem disproof : ¬ (∀ (n r : ℕ), 0 < n → 0 < r →
    ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      (A : ComplexAtlas n X), IsProjectiveComplexManifold A →
      ∀ (ω : KahlerForm A), IsPolarization ω →
        ∀ (E : HolomorphicVectorBundle A r), IsSlopeStable ω E →
          ∀ (h₀ : HermitianMetric E), IsGriffithsNonneg h₀ →
            ∀ (h : HermitianMetric E), IsHermitianEinstein ω h →
              IsGriffithsNonneg h) := by
  intro H
  let _ : MeasurableSpace XSurf := borel XSurf
  have _ : BorelSpace XSurf := ⟨rfl⟩
  exact h_not_griffithsNonneg
    (H 2 1 (by norm_num) (by norm_num) XSurf xAtlas xAtlas_projective
      omegaForm omegaForm_isPolarization bundleE bundleE_stable
      (metricE 0) h0_griffithsNonneg (metricE 1) h_isHermitianEinstein)

end Mo251411Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251411.main) :=
  Mo251411Disproof.disproof
