import Mathlib

/-!
# Scaling and the allowed powers of the fields in a Lagrangian

Source: https://mathoverflow.net/questions/415180

The question asks for the natural geometric setting for Lagrangians given by polynomials in fields, which can be scalars,
spinors, etc., and in particular whether there are natural geometric reasons which limit the powers of the fields.

The geometric structure used here is the action of dilations of `ℝ^d` on fields. A component of weight `w` is rescaled by
`φ(x) ↦ r^w φ(r x)`. The limit `r → ∞` concentrates the field at short distances.

`main` states: the kinetic term of a scalar is invariant exactly for the weight `(d-2)/2`, and a first order (Dirac) kinetic
term exactly for `(d-1)/2`. Given weights `w i` of the components, the potential term of a polynomial `P` stays bounded at short
distances, for every choice of the fields, if and only if each monomial of `P` has weight at most `d`; it is invariant if and
only if all these weights are equal to `d`. For positive weights this leaves finitely many monomials. For scalar fields the
condition on the action is `deg P * (d-2) ≤ 2 d`, that is, degree at most 6, 4, 3, 3 for `d = 3, 4, 5, 6` and degree at most 2 for
`d ≥ 7`. For scalars and spinors together, a monomial with `a` scalar and `b` spinor factors is allowed if and only if
`a (d-2) + b (d-1) ≤ 2 d`.
-/

namespace OMA.S_mo_415180

open MeasureTheory

/-- Euclidean space-time of dimension `d`. -/
abbrev Sp (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- Smooth compactly supported fields with components indexed by `ι`. -/
def IsTest (φ : ι → Sp d → ℝ) : Prop := ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i) ∧ HasCompactSupport (φ i)

/-- The action of dilations on fields whose component `i` has weight `w i`. -/
noncomputable def dil (w : ι → ℝ) (r : ℝ) (φ : ι → Sp d → ℝ) : ι → Sp d → ℝ := fun i x => r ^ w i * φ i (r • x)

/-- The kinetic term of scalar fields. -/
noncomputable def kin (φ : ι → Sp d → ℝ) : ℝ := ∑ i, ∫ x, ‖fderiv ℝ (φ i) x‖ ^ 2

/-- A first order kinetic term with constant coefficients, such as the Dirac term, written in components. -/
noncomputable def kin₁ (G : ι → ι → Fin d → ℝ) (ψ : ι → Sp d → ℝ) : ℝ :=
  ∫ x, ∑ i, ∑ j, ∑ μ, G i j μ * (ψ i x * fderiv ℝ (ψ j) x (EuclideanSpace.single μ 1))

/-- The potential term given by a polynomial in the components of the fields. -/
noncomputable def pot (P : MvPolynomial ι ℝ) (φ : ι → Sp d → ℝ) : ℝ := ∫ x, MvPolynomial.eval (fun i => φ i x) P

/-- The functional `S` stays bounded along dilations towards short distances, for all fields. -/
def UVBounded (d : ℕ) (w : ι → ℝ) (S : (ι → Sp d → ℝ) → ℝ) : Prop :=
  ∀ φ : ι → Sp d → ℝ, IsTest φ → ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → |S (dil w r φ)| ≤ B

/-- The functional `S` is invariant under dilations. -/
def ScaleInv (d : ℕ) (w : ι → ℝ) (S : (ι → Sp d → ℝ) → ℝ) : Prop :=
  ∀ φ : ι → Sp d → ℝ, IsTest φ → ∀ r : ℝ, 0 < r → S (dil w r φ) = S φ

/-- The weight of a monomial. -/
def wt (w : ι → ℝ) (m : ι →₀ ℕ) : ℝ := ∑ i, m i * w i

theorem main : ∀ d : ℕ, 1 ≤ d →
    -- the weights are determined by the kinetic terms
    (∀ s : ℝ, ScaleInv d (fun _ : Unit => s) kin ↔ s = ((d : ℝ) - 2) / 2) ∧
    (∀ (ι : Type) [Fintype ι] (G : ι → ι → Fin d → ℝ), (∃ ψ : ι → Sp d → ℝ, IsTest ψ ∧ kin₁ G ψ ≠ 0) →
      ∀ s : ℝ, ScaleInv d (fun _ : ι => s) (kin₁ G) ↔ s = ((d : ℝ) - 1) / 2) ∧
    -- the allowed potentials for given weights
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (P : MvPolynomial ι ℝ), P.coeff 0 = 0 →
      (UVBounded d w (pot P) ↔ ∀ m ∈ P.support, wt w m ≤ d) ∧
      (ScaleInv d w (pot P) ↔ ∀ m ∈ P.support, wt w m = d)) ∧
    (∀ (ι : Type) [Fintype ι] (w : ι → ℝ), (∀ i, 0 < w i) → {m : ι →₀ ℕ | wt w m ≤ d}.Finite) ∧
    -- scalar fields: the action with kinetic term
    (∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι ℝ), P.coeff 0 = 0 →
      (UVBounded d (fun _ : ι => ((d : ℝ) - 2) / 2) (fun φ => 1 / 2 * kin φ + pot P φ) ↔
        (P.totalDegree : ℝ) * ((d : ℝ) - 2) ≤ 2 * d)) ∧
    -- scalar and spinor components
    (∀ (α β : Type) [Fintype α] [Fintype β] (P : MvPolynomial (α ⊕ β) ℝ), P.coeff 0 = 0 →
      (UVBounded d (Sum.elim (fun _ : α => ((d : ℝ) - 2) / 2) (fun _ : β => ((d : ℝ) - 1) / 2)) (pot P) ↔
        ∀ m ∈ P.support, ((∑ i, m (Sum.inl i) : ℕ) : ℝ) * ((d : ℝ) - 2) + ((∑ j, m (Sum.inr j) : ℕ) : ℝ) * ((d : ℝ) - 1)
          ≤ 2 * d)) := by
  sorry

end OMA.S_mo_415180
