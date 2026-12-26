import Mathlib

namespace OMA.S_mo_495035

open scoped LinearAlgebra.Projectivization

/-- Points of the complex projective space `ℙⁿ`. -/
abbrev Pt (n : ℕ) : Type := ℙ ℂ (Fin (n + 1) → ℂ)

/-- The common zeros in `ℙⁿ` of a set of (homogeneous) polynomials in `x₀, …, xₙ`. -/
def zeroSet {n : ℕ} (S : Set (MvPolynomial (Fin (n + 1)) ℂ)) : Set (Pt n) :=
  {p | ∀ f ∈ S, MvPolynomial.eval p.rep f = 0}

/-- Zariski closed subsets of `ℙⁿ`. -/
def IsProjectiveVariety {n : ℕ} (W : Set (Pt n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ), (∀ f ∈ S, ∃ d, f.IsHomogeneous d) ∧ W = zeroSet S

/-- Irreducible Zariski closed subsets of `ℙⁿ`. -/
def IsIrreducibleVariety {n : ℕ} (W : Set (Pt n)) : Prop :=
  IsProjectiveVariety W ∧ W.Nonempty ∧ ∀ A B : Set (Pt n), IsProjectiveVariety A →
    IsProjectiveVariety B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

/-- The linear subspace of `ℙⁿ` given by `m` linear equations. -/
def linearSpace {n m : ℕ} (ℓ : Fin m → Fin (n + 1) → ℂ) : Set (Pt n) :=
  {p | ∀ i, ∑ j, ℓ i j * p.rep j = 0}

/-- `W` has dimension `m` and degree `δ`: it meets every linear space given by `m` equations, and
`δ` is the largest number of points in a finite intersection of `W` with such a linear space. -/
structure HasDimensionAndDegree {n : ℕ} (W : Set (Pt n)) (m δ : ℕ) : Prop where
  meets : ∀ ℓ : Fin m → Fin (n + 1) → ℂ, (W ∩ linearSpace ℓ).Nonempty
  le : ∀ ℓ : Fin m → Fin (n + 1) → ℂ, (W ∩ linearSpace ℓ).Finite → (W ∩ linearSpace ℓ).ncard ≤ δ
  attained : ∃ ℓ : Fin m → Fin (n + 1) → ℂ, (W ∩ linearSpace ℓ).Finite ∧
    (W ∩ linearSpace ℓ).ncard = δ

/-- There are homogeneous polynomials `f₁, …, f_r` in `x₀, …, xₙ` of degrees `d₁, …, d_r` whose
common zero set in `ℙⁿ` has exactly `k` irreducible components `W₁, …, W_k`, all of dimension `m`
and of degrees `δ₁, …, δ_k`. -/
def Realizable (n r m : ℕ) (d : Fin r → ℕ) {k : ℕ} (δ : Fin k → ℕ) : Prop :=
  ∃ f : Fin r → MvPolynomial (Fin (n + 1)) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
    ∃ W : Fin k → Set (Pt n), (∀ j, IsIrreducibleVariety (W j)) ∧ (∀ i j, W i ⊆ W j → i = j) ∧
      zeroSet (Set.range f) = ⋃ j, W j ∧ ∀ j, HasDimensionAndDegree (W j) m (δ j)

/-- **Complete intersections of a quadric and a hypersurface of degree `e`.** Let `n ≥ 3`, `r = 2`,
`m = n - 2 = n - r > 0` and `(d₁, d₂) = (2, e)`. Then there are no restrictions on the degrees of
the irreducible components: every `δ₁, …, δ_k ≥ 1` with `δ₁ + ⋯ + δ_k = d₁ d₂ = 2 e` occurs. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ (e k : ℕ) (δ : Fin k → ℕ), (∀ j, 1 ≤ δ j) →
    ∑ j, δ j = 2 * e → Realizable n 2 (n - 2) ![2, e] δ := by
  sorry

end OMA.S_mo_495035
