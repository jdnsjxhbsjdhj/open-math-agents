import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic

open MvPolynomial
open scoped ContDiff Classical

/-!
# K-stability on a Fano fibration

Source: https://mathoverflow.net/questions/245503
Credit: @592pmp4wyd-dot

Let `π : X → B` be a Fano fibration with `X` and `B` Fano projective
varieties.  Suppose `X` is K-stable and the central fibre `X₀` admits a
Kähler–Einstein metric, necessarily of positive Ricci curvature.  The
author conjectures that every fibre `X_t` admits such a metric.  That
conjectured implication is the theorem below.

Mathlib has no Fano varieties, K-stability, test configurations or
Kähler–Einstein metrics, so the notions are assembled from projective
presentations, with the missing theory recorded as explicit
characterizing data that the theorem quantifies over.

* A projective variety of dimension `n` is presented by a homogeneous
  prime ideal `I ⊆ ℂ[x₀,…,x_N]` with `ringKrullDim (ℂ[x] ⧸ I) = n + 1`.
  Points are worked with through representatives `x ≠ 0` on the affine
  cone; every condition imposed on a cone representative is invariant
  under rescaling.  A cone point is regular when the cone tangent space
  (cut out by the differentials of the equations in `I`) has dimension
  `n + 1`, the Jacobian criterion.
* The presentations of `X`, of `B` and of every fibre are anticanonical
  embeddings: for some `m > 0`, `𝒪(1) ≅ -mK`.  This is recorded by a
  linear form `ℓ` (a section of `-mK`, with anticanonical divisor
  `D = {ℓ = 0}`), a meromorphic volume form `Ω` on the regular locus —
  alternating, tangent, radial-vanishing, homogeneous of degree `-n`
  in the cone representative, and holomorphic in the sense that its
  evaluation on holomorphic tangent frames along holomorphic discs is
  holomorphic — and the smooth positive density `σ = e^{-h}`, where
  `h` is the Ricci potential of the reference form
  `ω₀ = (1/m) ω_FS ∈ c₁(-K)`.  They are tied by
  `σ = mⁿ |Ω|²/det(ω_FS) · (|ℓ|/‖x‖)^{2/m}` on frames of the tangent
  space: `Ω` has a pole of order exactly `1/m` along `D`, i.e.
  `(Ω) = K` as a ℚ-divisor and `-mK ~ D` is ample.  Fibres are taken
  irreducible (their ideals are prime) with the same `m` as `X`, as
  adjunction for a fibre of a morphism gives
  `K_{X_t} ≅ K_X|_{X_t}`; the densities satisfy the adjunction relation
  `σ_{X_t} = c · σ_X/σ_B` for a constant `c > 0` independent of `t`.
  No relative Picard-number-one (Mori fibre space) condition is imposed.
* The morphism `π` is given by homogeneous polynomials `Fⱼ` of one
  positive degree, defined at every cone point of `X`, landing in the
  cone of `B`, and surjective on rays.  The fibre over a cone point `t`
  of `B` is presented by `I_X` together with the `2 × 2` minors
  `Fⱼ tₖ - Fₖ tⱼ`, i.e. `π(x)` proportional to `t`.
* K-stability of `X` is via test configurations for the anticanonical
  polarization `𝒪(1) ≅ -mK_X`: an integral weight vector `w`, the
  central fibre presented by the initial ideal of `I_X` for `w`
  (lowest-weight parts), flatness recorded by equality of Hilbert
  functions `h(k) = dim H⁰(𝒪(k))` for large `k`, and the total weight
  `W(k)` of the induced `ℂ*`-action on `H⁰(X₀, 𝒪(k))`, recorded through
  an eigenbasis for the weight derivation `Σ wᵢ xᵢ ∂ᵢ` modulo the
  initial ideal.  With `h(k) = a₀kⁿ + a₁kⁿ⁻¹ + O(kⁿ⁻²)` and
  `W(k) = b₀kⁿ⁺¹ + b₁kⁿ + O(kⁿ⁻¹)`, the Donaldson–Futaki invariant is
  `(a₁b₀ - a₀b₁)/a₀²`.  A test configuration is a product configuration
  when every weight component of every equation in `I_X` again lies in
  `I_X` (the action preserves `X`); `X` is K-stable when the invariant
  is positive for every non-product test configuration.
* A fibre admits a Kähler–Einstein metric of positive Ricci curvature
  when there is a bounded, upper semicontinuous potential `φ` on its
  cone, smooth on the regular locus, such that
  `ω = ω₀ + i∂∂̄φ` is positive on tangent directions at regular points
  and satisfies the Monge–Ampère equation
  `det(ω) = e^{-φ}/σ · det(ω_FS)/mⁿ` on tangent frames there; i.e.
  `ωⁿ = e^{h-φ} ω₀ⁿ` with `σ = e^{-h}`, which is `Ric(ω) = ω` for
  `ω ∈ c₁(-K)`.  For a singular fibre this is a Kähler–Einstein
  current with bounded potential, smooth Kähler–Einstein metric on the
  regular locus; that is how singular fibres are treated.  Conventions
  suppress factors of `2π`: `ω_FS` represents `c₁(𝒪(1))`.
-/

namespace OMA.S_mo_245503

/-- A homogeneous ideal of `ℂ[x₀,…,x_N]`. -/
def IsHomogeneousIdeal {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, homogeneousComponent d f ∈ I

/-- The tangent space to the affine cone over `Proj (ℂ[x] ⧸ I)` at `x`. -/
def coneTangent {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    (x : Fin (N + 1) → ℂ) : Submodule ℂ (Fin (N + 1) → ℂ) where
  carrier := {v | ∀ f ∈ I, ∑ i, eval x (pderiv i f) * v i = 0}
  add_mem' := by
    intro v w hv hw f hf
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv f hf, hw f hf, add_zero]
  zero_mem' := by
    intro f _
    simp
  smul_mem' := by
    intro c v hv f hf
    calc ∑ i, eval x (pderiv i f) * (c • v) i
        = c * ∑ i, eval x (pderiv i f) * v i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hv f hf, mul_zero]

/-- `I` presents an irreducible projective variety of dimension `n`. -/
def IsProjectivePresentation {N : ℕ}
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ) : Prop :=
  I.IsPrime ∧ IsHomogeneousIdeal I ∧
    ringKrullDim (MvPolynomial (Fin (N + 1)) ℂ ⧸ I) = n + 1 ∧
    ∃ x : Fin (N + 1) → ℂ, x ≠ 0 ∧ ∀ f ∈ I, eval x f = 0

/-- A nonzero point of the affine cone over the variety presented by `I`. -/
def IsConePoint {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    (x : Fin (N + 1) → ℂ) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval x f = 0

/-- A regular cone point: the Jacobian criterion in dimension `n`. -/
def RegularAt {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ)
    (x : Fin (N + 1) → ℂ) : Prop :=
  IsConePoint I x ∧ Module.finrank ℂ (coneTangent I x) = n + 1

/-- Squared Euclidean norm on the ambient space. -/
def normSq {N : ℕ} (x : Fin (N + 1) → ℂ) : ℝ :=
  ∑ i, Complex.normSq (x i)

/-- The Hermitian inner product, linear in the first argument. -/
def inner {N : ℕ} (v w : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i, v i * starRingEnd ℂ (w i)

/-- The Fubini–Study quadratic form at a cone representative `x`,
evaluated on a tangent vector `v`; invariant under rescaling `x`. -/
noncomputable def fsQuad {N : ℕ} (x v : Fin (N + 1) → ℂ) : ℝ :=
  (normSq x * (inner v v).re - Complex.normSq (inner v x)) / (normSq x) ^ 2

/-- The complex Hessian quadratic form `i∂∂̄Φ(v, iv)` of a real
function `Φ`, in the convention `Φ = ‖z‖² ↦ ‖v‖²`. -/
noncomputable def hessianQuad {N : ℕ} (Φ : (Fin (N + 1) → ℂ) → ℝ)
    (x v : Fin (N + 1) → ℂ) : ℝ :=
  (iteratedFDeriv ℝ 2 Φ x (fun _ => v) +
    iteratedFDeriv ℝ 2 Φ x (fun _ => Complex.I • v)) / 4

/-- Polarization of a real quadratic form to a Hermitian form,
linear in the first argument. -/
noncomputable def gramQuad {N : ℕ} (Q : (Fin (N + 1) → ℂ) → ℝ)
    (v w : Fin (N + 1) → ℂ) : ℂ :=
  (((Q (v + w) - Q (v - w)) / 4 : ℝ) : ℂ) +
    Complex.I * (((Q (v + Complex.I • w) - Q (v - Complex.I • w)) / 4 : ℝ) : ℂ)

/-- The Gram matrix of a quadratic form on a frame. -/
noncomputable def gramMatrix {N n : ℕ} (Q : (Fin (N + 1) → ℂ) → ℝ)
    (v : Fin n → (Fin (N + 1) → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => gramQuad Q (v i) (v j)

/-- A frame of the tangent space at `x`: tangent vectors whose images
in the cone tangent space modulo the radial direction are linearly
independent (hence a basis at a regular point of dimension `n`). -/
def IsFrame {N n : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ))
    (x : Fin (N + 1) → ℂ) (v : Fin n → (Fin (N + 1) → ℂ)) : Prop :=
  ∃ hv : ∀ i, v i ∈ coneTangent I x,
    LinearIndependent ℂ
      (fun i => (Submodule.Quotient.mk ⟨v i, hv i⟩ :
        coneTangent I x ⧸ (Submodule.span ℂ {x}).comap (coneTangent I x).subtype))

/-- A linear form on the ambient space, from its coefficients. -/
def lin {N : ℕ} (ℓ : Fin (N + 1) → ℂ) (x : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i, ℓ i * x i

/-- Smoothness on the regular locus of the cone, through local smooth
homogeneous extensions to the ambient space. -/
def SmoothOnRegular {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ)
    (φ : (Fin (N + 1) → ℂ) → ℝ) : Prop :=
  ∀ x, RegularAt I n x →
    ∃ U : Set (Fin (N + 1) → ℂ), IsOpen U ∧ x ∈ U ∧ (0 : Fin (N + 1) → ℂ) ∉ U ∧
      ∃ Φ : (Fin (N + 1) → ℂ) → ℝ, ContDiffOn ℝ ∞ Φ U ∧
        (∀ y ∈ U, ∀ c : ℂ, c ≠ 0 → c • y ∈ U → Φ (c • y) = Φ y) ∧
        ∀ y ∈ U, IsConePoint I y → Φ y = φ y

/-- Anticanonical data for a Fano variety presented by `I`, embedded by
`|-mK|` so that `𝒪(1) ≅ -mK`: the linear form `ℓ` cutting out an
anticanonical divisor, the meromorphic volume form `Ω` with
`(Ω) = K`, and the Ricci-potential density `σ = e^{-h}` of the
reference form `(1/m) ω_FS`, tied by the density equation below. -/
structure FanoSystem {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ) where
  presentation : IsProjectivePresentation I n
  m : ℕ
  hm : 0 < m
  ell : Fin (N + 1) → ℂ
  ell_nonzero : ∃ x, IsConePoint I x ∧ lin ell x ≠ 0
  sigma : (Fin (N + 1) → ℂ) → ℝ
  sigma_pos : ∀ x, RegularAt I n x → 0 < sigma x
  sigma_homog : ∀ (c : ℂ), c ≠ 0 → ∀ x, RegularAt I n x → sigma (c • x) = sigma x
  sigma_smooth : SmoothOnRegular I n sigma
  Omega : (Fin (N + 1) → ℂ) → (Fin n → (Fin (N + 1) → ℂ)) → ℂ
  omega_alt : ∀ x v i j, i ≠ j → v i = v j → Omega x v = 0
  omega_add : ∀ x v i a b,
    Omega x (Function.update v i (a + b)) =
      Omega x (Function.update v i a) + Omega x (Function.update v i b)
  omega_smul : ∀ x v i (c : ℂ) a,
    Omega x (Function.update v i (c • a)) = c * Omega x (Function.update v i a)
  omega_tangent : ∀ x v i, v i ∉ coneTangent I x → Omega x v = 0
  omega_radial : ∀ x v i, v i = x → Omega x v = 0
  omega_homog : ∀ (c : ℂ), c ≠ 0 → ∀ x v,
    Omega (c • x) v = c ^ (-(n : ℤ)) * Omega x v
  omega_holomorphic :
    ∀ γ : ℂ → (Fin (N + 1) → ℂ), Differentiable ℂ γ →
      (∀ z, RegularAt I n (γ z) ∧ lin ell (γ z) ≠ 0) →
      ∀ v : Fin n → ℂ → (Fin (N + 1) → ℂ),
        (∀ i, Differentiable ℂ (v i)) →
        (∀ z i, v i z ∈ coneTangent I (γ z)) →
        Differentiable ℂ (fun z => Omega (γ z) (fun i => v i z))
  sigma_eq : ∀ x, RegularAt I n x → lin ell x ≠ 0 →
    ∀ v : Fin n → (Fin (N + 1) → ℂ), IsFrame I x v →
      sigma x = (m : ℝ) ^ n * Complex.normSq (Omega x v) /
          (Matrix.det (gramMatrix (fsQuad x) v)).re *
        Real.rpow (‖lin ell x‖ / Real.sqrt (normSq x)) (2 / (m : ℝ))

/-- A fibre admits a Kähler–Einstein metric of positive Ricci
curvature: a bounded potential, smooth on the regular locus, whose
`ω = (1/m) ω_FS + i∂∂̄φ` is positive and satisfies the Monge–Ampère
equation `ωⁿ = e^{h-φ} ω₀ⁿ` there.  For a singular fibre this is a
Kähler–Einstein current with bounded potential. -/
def AdmitsKE {N n : ℕ} {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)}
    (S : FanoSystem I n) : Prop :=
  ∃ φ : (Fin (N + 1) → ℂ) → ℝ,
    (∃ C : ℝ, ∀ x, IsConePoint I x → |φ x| ≤ C) ∧
    (∀ (c : ℂ), c ≠ 0 → ∀ x, IsConePoint I x → φ (c • x) = φ x) ∧
    SmoothOnRegular I n φ ∧
    (∀ x, IsConePoint I x → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ y, IsConePoint I y → dist y x < δ → φ y < φ x + ε) ∧
    ∀ x, RegularAt I n x →
      ∀ U : Set (Fin (N + 1) → ℂ), ∀ Φ : (Fin (N + 1) → ℂ) → ℝ,
        IsOpen U → x ∈ U → ContDiffOn ℝ ∞ Φ U →
        (∀ y ∈ U, IsConePoint I y → Φ y = φ y) →
        (∀ v ∈ coneTangent I x, v ∉ Submodule.span ℂ {x} →
          0 < fsQuad x v / (S.m : ℝ) + hessianQuad Φ x v) ∧
        ∀ v : Fin n → (Fin (N + 1) → ℂ), IsFrame I x v →
          Matrix.det (gramMatrix (fun w => fsQuad x w / (S.m : ℝ) + hessianQuad Φ x w) v) =
            ((Real.exp (-φ x) / S.sigma x / (S.m : ℝ) ^ n : ℝ) : ℂ) *
              Matrix.det (gramMatrix (fsQuad x) v)

/-- The weight of a monomial under integral weights `w`. -/
def monomialWeight {N : ℕ} (w : Fin (N + 1) → ℤ) (α : Fin (N + 1) →₀ ℕ) : ℤ :=
  ∑ i, w i * (α i : ℤ)

/-- The component of a polynomial of a given `w`-weight. -/
noncomputable def weightComponent {N : ℕ} (w : Fin (N + 1) → ℤ) (d : ℤ)
    (f : MvPolynomial (Fin (N + 1)) ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ α ∈ f.support.filter (fun α => monomialWeight w α = d),
    monomial α (coeff α f)

/-- The initial ideal of `I` for the weights `w`: generated by the
lowest-weight parts of elements of `I`.  This presents the central
fibre of the corresponding test configuration. -/
noncomputable def initialIdeal {N : ℕ} (w : Fin (N + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (N + 1)) ℂ) :=
  Ideal.span {g | ∃ f ∈ I, ∃ d : ℤ, g = weightComponent w d f ∧
    (∀ α ∈ f.support, d ≤ monomialWeight w α) ∧
    ∃ α ∈ f.support, monomialWeight w α = d}

/-- The weight derivation `Σ wᵢ xᵢ ∂ᵢ`, whose eigenvalues on sections
are the `ℂ*`-weights. -/
noncomputable def weightDerivation {N : ℕ} (w : Fin (N + 1) → ℤ)
    (f : MvPolynomial (Fin (N + 1)) ℂ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ i, (w i : ℂ) • (X i * pderiv i f)

/-- The space of global sections `H⁰(𝒪(k))` for the presentation `I`:
homogeneous degree-`k` polynomials modulo `I`. -/
noncomputable def homogPiece {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (k : ℕ) : Type :=
  (homogeneousSubmodule (Fin (N + 1)) ℂ k) ⧸
    ((I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (N + 1)) ℂ k).comap
      (homogeneousSubmodule (Fin (N + 1)) ℂ k).subtype)

noncomputable instance {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (k : ℕ) :
    AddCommGroup (homogPiece I k) :=
  inferInstanceAs (AddCommGroup
    ((homogeneousSubmodule (Fin (N + 1)) ℂ k) ⧸
      ((I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (N + 1)) ℂ k).comap
        (homogeneousSubmodule (Fin (N + 1)) ℂ k).subtype)))

noncomputable instance {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (k : ℕ) :
    Module ℂ (homogPiece I k) :=
  inferInstanceAs (Module ℂ
    ((homogeneousSubmodule (Fin (N + 1)) ℂ k) ⧸
      ((I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (N + 1)) ℂ k).comap
        (homogeneousSubmodule (Fin (N + 1)) ℂ k).subtype)))

/-- A test configuration for the anticanonical polarization, with its
Hilbert and total-weight asymptotics. -/
structure TestConfig {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ) where
  w : Fin (N + 1) → ℤ
  a0 : ℝ
  a1 : ℝ
  b0 : ℝ
  b1 : ℝ
  a0_pos : 0 < a0
  central_homogeneous : IsHomogeneousIdeal (initialIdeal w I)
  central_dim :
    ringKrullDim (MvPolynomial (Fin (N + 1)) ℂ ⧸ initialIdeal w I) = n + 1
  hilbert_eq : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    Module.finrank ℂ (homogPiece (initialIdeal w I) k) =
      Module.finrank ℂ (homogPiece I k)
  W : ℕ → ℝ
  weight_spec : ∀ k : ℕ,
    ∃ r : ℕ, ∃ b : Module.Basis (Fin r) ℂ (homogPiece (initialIdeal w I) k),
      ∃ μ : Fin r → ℤ, W k = ∑ i, (μ i : ℝ) ∧
        ∀ i, ∃ f : MvPolynomial (Fin (N + 1)) ℂ, ∃ hf : f.IsHomogeneous k,
          (Submodule.Quotient.mk
              ⟨f, (mem_homogeneousSubmodule k f).mpr hf⟩ :
            homogPiece (initialIdeal w I) k) = b i ∧
          weightDerivation w f - (μ i : ℂ) • f ∈ initialIdeal w I
  hilbert_asymp : ∃ C : ℝ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    |(Module.finrank ℂ (homogPiece I k) : ℝ) -
        (a0 * (k : ℝ) ^ n + a1 * (k : ℝ) ^ (n - 1))| ≤
      C * ((k : ℝ) + 1) ^ ((n : ℤ) - 2)
  weight_asymp : ∃ C : ℝ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    |W k - (b0 * (k : ℝ) ^ (n + 1) + b1 * (k : ℝ) ^ n)| ≤
      C * ((k : ℝ) + 1) ^ ((n : ℤ) - 1)

/-- The Donaldson–Futaki invariant of a test configuration. -/
noncomputable def TestConfig.DF {N n : ℕ} {I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)}
    (T : TestConfig I n) : ℝ :=
  (T.a1 * T.b0 - T.a0 * T.b1) / T.a0 ^ 2

/-- A product test configuration: the weight action preserves `I`. -/
def IsProductConfig {N : ℕ} (w : Fin (N + 1) → ℤ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) : Prop :=
  ∀ f ∈ I, ∀ d : ℤ, weightComponent w d f ∈ I

/-- K-stability: positive Donaldson–Futaki invariant for every
non-product test configuration. -/
def KStable {N : ℕ} (I : Ideal (MvPolynomial (Fin (N + 1)) ℂ)) (n : ℕ) : Prop :=
  ∀ T : TestConfig I n, ¬ IsProductConfig T.w I → 0 < T.DF

/-- The ideal presenting the fibre over a cone point `t` of the base,
for a morphism given by homogeneous polynomials `F`. -/
noncomputable def fibreIdeal {NX NB : ℕ} (IX : Ideal (MvPolynomial (Fin (NX + 1)) ℂ))
    (F : Fin (NB + 1) → MvPolynomial (Fin (NX + 1)) ℂ)
    (t : Fin (NB + 1) → ℂ) : Ideal (MvPolynomial (Fin (NX + 1)) ℂ) :=
  IX ⊔ Ideal.span (Set.range fun p : Fin (NB + 1) × Fin (NB + 1) =>
    F p.1 * C (t p.2) - F p.2 * C (t p.1))

/-- A Fano fibration `π : X → B` with Fano total space, base and
fibres, all in anticanonical presentations, together with a chosen
central fibre over `t0`. -/
structure FibrationSystem where
  NX : ℕ
  NB : ℕ
  nX : ℕ
  nB : ℕ
  dim_pos : 0 < nX
  dim_le : nB ≤ nX
  IX : Ideal (MvPolynomial (Fin (NX + 1)) ℂ)
  IB : Ideal (MvPolynomial (Fin (NB + 1)) ℂ)
  fanoX : FanoSystem IX nX
  fanoB : FanoSystem IB nB
  F : Fin (NB + 1) → MvPolynomial (Fin (NX + 1)) ℂ
  d : ℕ
  hd : 0 < d
  F_homogeneous : ∀ j, (F j).IsHomogeneous d
  F_lands : ∀ x, IsConePoint IX x →
    IsConePoint IB (fun j => eval x (F j))
  F_surjective : ∀ t, IsConePoint IB t →
    ∃ x, IsConePoint IX x ∧ ∃ c : ℂ, c ≠ 0 ∧ (fun j => eval x (F j)) = c • t
  fibreSystem : ∀ t, IsConePoint IB t →
    FanoSystem (fibreIdeal IX F t) (nX - nB)
  fibre_m : ∀ t (ht : IsConePoint IB t), (fibreSystem t ht).m = fanoX.m
  adjunction : ∃ c : ℝ, 0 < c ∧
    ∀ t (ht : IsConePoint IB t), ∀ x,
      RegularAt (fibreIdeal IX F t) (nX - nB) x →
      (fibreSystem t ht).sigma x = c * fanoX.sigma x / fanoB.sigma t
  t0 : Fin (NB + 1) → ℂ
  ht0 : IsConePoint IB t0

/-- The author's conjecture: for a Fano fibration with K-stable total
space, if the central fibre admits a Kähler–Einstein metric of
positive Ricci curvature, then so does every fibre. -/
theorem main : ∀ S : FibrationSystem, KStable S.IX S.nX →
    AdmitsKE (S.fibreSystem S.t0 S.ht0) →
    ∀ t, ∀ ht : IsConePoint S.IB t, AdmitsKE (S.fibreSystem t ht) := by
  sorry

end OMA.S_mo_245503
