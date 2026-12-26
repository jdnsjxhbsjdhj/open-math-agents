import Mathlib

/-!
# Wu classes and Stiefel-Whitney classes of projectivized vector bundles

Source: https://mathoverflow.net/questions/407936

The question is about a proof of Stong in which the Stiefel-Whitney numbers of a fibering are matched
with those of the projectivization `P(E)` of a vector bundle `E → B`. It asks how the Wu class is used
to obtain the Stiefel-Whitney class of the total space, and whether the Wu class of a fibering can be
found in terms of base and fiber.

`main` answers this for `P(E) → B` on the level of mod 2 cohomology. The input is the cohomology ring
`A` of a closed manifold `B` (graded, finite, with Poincare duality and total Steenrod square) and the
Stiefel-Whitney polynomial `p = t^k + w₁ t^(k-1) + ⋯ + w_k` of `E`, so that `H^*(P(E)) = A[t]/(p)`.
With `W = p(1 + t) = ∑ wᵢ (1 + t)^(k-i)`, the total class of the tangent bundle along the fibers:

* integration along the fiber satisfies the Riemann-Roch formula `Sq (∫ y) = ∫ (Sq y · W⁻¹)`;
* `P(E)` has Poincare duality, and its Wu class is `v(P(E)) = v(B) · Sq⁻¹(W)`;
* its Stiefel-Whitney class, defined by Wu's formula `w = Sq v`, is `w(P(E)) = w(B) · W`.

The compatibility of `w(E)` with the Steenrod squares (Wu's formula for `Sq^i w_j`) is used in the
form of the polynomial identity `(Sq p)(t + t²) = p(t) p(t + 1)`. The last part of `main` checks this
identity for sums of line bundles, from which the general case follows by the splitting principle.
-/

namespace OMA.S_mo_407936

open Polynomial

/-- The mod 2 cohomology ring of a closed `n`-manifold: a graded ring with a total Steenrod square
`Sq = 1 + (terms raising the degree)`, a fundamental class `μ`, and Poincare duality. -/
structure ManifoldCohomology (A : Type) [CommRing A] [Algebra (ZMod 2) A]
    (𝒜 : ℕ → Submodule (ZMod 2) A) [GradedAlgebra 𝒜] (n : ℕ) where
  /-- the total Steenrod square -/
  Sq : A →+* A
  Sq_leading : ∀ i, ∀ x ∈ 𝒜 i, Sq x - x ∈ ⨆ j : ℕ, ⨆ _ : i < j, 𝒜 j
  above : ∀ i, n < i → 𝒜 i = ⊥
  /-- evaluation on the fundamental class -/
  μ : A →ₗ[ZMod 2] ZMod 2
  μ_degree : ∀ i, i ≠ n → ∀ x ∈ 𝒜 i, μ x = 0
  duality : ∀ a, (∀ b, μ (a * b) = 0) → a = 0

/-- `v` is the Wu class: `⟨Sq x, μ⟩ = ⟨v x, μ⟩` for all `x`. -/
def IsWuClass {H : Type} [CommRing H] (Sq : H → H) (μ : H → ZMod 2) (v : H) : Prop :=
  ∀ x, μ (Sq x) = μ (v * x)

/-- `p = t^k + w₁ t^(k-1) + ⋯ + w_k` is the Stiefel-Whitney polynomial of a bundle of rank `k`:
`wᵢ` has degree `i`, and Wu's formula for the Steenrod squares of the `wᵢ` holds. -/
structure IsSWPolynomial {A : Type} [CommRing A] [Algebra (ZMod 2) A]
    (𝒜 : ℕ → Submodule (ZMod 2) A) (Sq : A →+* A) (k : ℕ) (p : A[X]) : Prop where
  monic : p.Monic
  natDegree : p.natDegree = k
  degree_coeff : ∀ i ≤ k, p.coeff (k - i) ∈ 𝒜 i
  wu : (p.map Sq).comp (X + X ^ 2) = p * p.comp (X + 1)

/-- The class `W = p(1 + t)` of the tangent bundle along the fibers of `P(E) → B`. -/
noncomputable def fiberClass {A : Type} [CommRing A] (p : A[X]) : AdjoinRoot p :=
  AdjoinRoot.mk p (p.comp (X + 1))

theorem main :
    (∀ (A : Type) [CommRing A] [Algebra (ZMod 2) A] [Module.Finite (ZMod 2) A]
      (𝒜 : ℕ → Submodule (ZMod 2) A) [GradedAlgebra 𝒜] (n : ℕ) (B : ManifoldCohomology A 𝒜 n)
      (k : ℕ) (p : A[X]), 0 < k → IsSWPolynomial 𝒜 B.Sq k p →
      ∃ (Sq : AdjoinRoot p →+* AdjoinRoot p) (I : AdjoinRoot p →ₗ[A] A),
        -- the Steenrod square of `P(E)`
        (∀ a, Sq (AdjoinRoot.of p a) = AdjoinRoot.of p (B.Sq a)) ∧
        Sq (AdjoinRoot.root p) = AdjoinRoot.root p + AdjoinRoot.root p ^ 2 ∧
        -- integration along the fiber
        (∀ j < k, I (AdjoinRoot.root p ^ j) = if j + 1 = k then 1 else 0) ∧
        (∀ y z, Sq y = fiberClass p * z → B.Sq (I y) = I z) ∧
        IsUnit (fiberClass p) ∧
        -- Poincare duality for `P(E)`
        (∀ y, (∀ z, B.μ (I (y * z)) = 0) → y = 0) ∧
        -- the Wu classes of base and total space, and Wu's formula
        ∃ (vB : A) (v : AdjoinRoot p),
          (∀ v', IsWuClass B.Sq B.μ v' ↔ v' = vB) ∧
          (∀ v', IsWuClass Sq (fun y => B.μ (I y)) v' ↔ v' = v) ∧
          (∃! u, Sq u = fiberClass p) ∧
          (∀ u, Sq u = fiberClass p → v = AdjoinRoot.of p vB * u) ∧
          Sq v = AdjoinRoot.of p (B.Sq vB) * fiberClass p) ∧
    (∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra (ZMod 2) A] (𝒜 : ℕ → Submodule (ZMod 2) A)
      [GradedAlgebra 𝒜] (Sq : A →+* A) (k : ℕ) (x : Fin k → A),
      (∀ i, x i ∈ 𝒜 1 ∧ Sq (x i) = x i + x i ^ 2) →
      IsSWPolynomial 𝒜 Sq k (∏ i, (X + C (x i)))) := by
  sorry

end OMA.S_mo_407936
