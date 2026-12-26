import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.UnitInterval

/-!
# MathOverflow 421639: Moving Subvarieties to Avoid a Certain Point

Reference: https://mathoverflow.net/questions/421639

Given a complex projective variety `X`, a subvariety `Y ⊂ X`, and a closed point `p ∈ Y`, is it
always possible to move `Y` continuously inside `X` through algebraic morphisms so that it no
longer contains `p` (even under arbitrarily strong positivity assumptions on `Y`, such as `Y`
being ample or a complete intersection)?

More precisely, a moving of `Y` inside `X` avoiding `p` is a continuous map
`F : Y(ℂ) × [0, 1] → X(ℂ)` (in the Euclidean topology) such that `F(-, 0)` is the inclusion
`Y ↪ X`, `p ∉ range (F(-, 1))`, and `F(-, t) : Y → X` is a regular (algebraic) morphism of
complex projective varieties for every `t ∈ [0, 1]`.

We formalize the main question under maximal regularity and positivity: `X ⊂ ℙⁿ_ℂ` is a smooth,
connected, Zariski-irreducible complex projective variety of dimension `d ≥ 2`, and
`Y = X ∩ {h = 0}` is a smooth, connected, Zariski-irreducible hyperplane section of `X` of
dimension `d - 1` (hence a very ample codimension-1 complete intersection in `X`). The question
asks whether every such `(X, Y, p)` admits a continuous algebraic moving avoiding `p`.
-/

namespace OMA.S_mo_421639

/-- Complex projective space `ℙⁿ(ℂ)` equipped with the quotient Euclidean topology. -/
abbrev CP (n : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin (n + 1) → ℂ))

/-- Quotient projection `ℂ^{n+1} \ {0} → ℙⁿ(ℂ)`. -/
noncomputable def cpMk {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) : CP n :=
  Quotient.mk'' ⟨v, hv⟩

/-- Projective zero locus of a finite family of homogeneous polynomials in `ℙⁿ(ℂ)`. -/
def homogZeroLocus {n : ℕ} (P : Finset (MvPolynomial (Fin (n + 1)) ℂ)) : Set (CP n) :=
  {x | ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv = x →
    ∀ f ∈ P, MvPolynomial.eval v f = 0}

/-- Complex Jacobian linear map `ℂ^{n+1} → ℂ^P` of a finite family `P` at `v ∈ ℂ^{n+1}`. -/
noncomputable def jacobianMap {n : ℕ} (P : Finset (MvPolynomial (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (P → ℂ) :=
  Matrix.mulVecLin (fun (f : P) (j : Fin (n + 1)) =>
    MvPolynomial.eval v (MvPolynomial.pderiv j f.1))

/-- `homogZeroLocus P ⊂ ℙⁿ(ℂ)` is a smooth, connected, Zariski-irreducible complex projective
variety of dimension `dim`. By Euler's relation, smoothness of dimension `dim` means the kernel of
the Jacobian matrix at every nonzero homogeneous representative has complex dimension `dim + 1`. -/
def IsSmoothProjVariety {n : ℕ} (P : Finset (MvPolynomial (Fin (n + 1)) ℂ)) (dim : ℕ) : Prop :=
  (∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d) ∧
  (homogZeroLocus P).Nonempty ∧
  IsConnected (homogZeroLocus P) ∧
  (∀ Q₁ Q₂ : Finset (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ Q₁, ∃ d : ℕ, f.IsHomogeneous d) →
    (∀ f ∈ Q₂, ∃ d : ℕ, f.IsHomogeneous d) →
    homogZeroLocus P ⊆ homogZeroLocus Q₁ ∪ homogZeroLocus Q₂ →
    homogZeroLocus P ⊆ homogZeroLocus Q₁ ∨ homogZeroLocus P ⊆ homogZeroLocus Q₂) ∧
  (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv ∈ homogZeroLocus P →
    Module.finrank ℂ (LinearMap.ker (jacobianMap P v)) = dim + 1)

/-- A map `g : Y → X` between subsets of complex projective spaces is a regular (algebraic)
morphism if around every `y ∈ Y` there is a Zariski-open neighborhood `D(s)` on which `g` is given
by a tuple of homogeneous polynomials of equal degree not all vanishing on `D(s) ∩ Y`. -/
def IsRegularProjMap {n m : ℕ} {Y : Set (CP n)} {X : Set (CP m)} (g : Y → X) : Prop :=
  ∀ y : Y, ∃ (ds d : ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ)
    (q : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ),
    s.IsHomogeneous ds ∧
    (∀ j : Fin (m + 1), (q j).IsHomogeneous d) ∧
    (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv = y.1 → MvPolynomial.eval v s ≠ 0) ∧
    (∀ (y' : Y) (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), cpMk v hv = y'.1 →
      MvPolynomial.eval v s ≠ 0 →
      ∃ hq : (fun j => MvPolynomial.eval v (q j)) ≠ 0,
        (g y').1 = cpMk (fun j => MvPolynomial.eval v (q j)) hq)

/-- Main question of MathOverflow 421639: given a smooth projective variety `X ⊂ ℙⁿ(ℂ)` of
dimension `d ≥ 2`, a smooth very ample hyperplane section (codimension-1 complete intersection)
`Y = X ∩ {h = 0}` of dimension `d - 1`, and a point `p ∈ Y`, can `Y` always be moved continuously
through regular algebraic maps `Y → X` so that its image at `t = 1` avoids `p`? -/
theorem main :
    ∀ (n d : ℕ) (P : Finset (MvPolynomial (Fin (n + 1)) ℂ))
      (h : MvPolynomial (Fin (n + 1)) ℂ),
      2 ≤ d →
      IsSmoothProjVariety P d →
      h.IsHomogeneous 1 → h ≠ 0 →
      IsSmoothProjVariety (insert h P) (d - 1) →
      ∀ p : homogZeroLocus (insert h P),
        ∃ F : homogZeroLocus (insert h P) × unitInterval → homogZeroLocus P,
          Continuous F ∧
          (∀ y, (F (y, 0)).1 = y.1) ∧
          (∀ y, (F (y, 1)).1 ≠ p.1) ∧
          (∀ t : unitInterval, IsRegularProjMap (fun y => F (y, t))) := by
  sorry

end OMA.S_mo_421639
