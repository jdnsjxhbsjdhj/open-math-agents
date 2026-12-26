import Mathlib

/-!
# Which manifolds decompose into pants?

Source: https://mathoverflow.net/questions/113875

The k-dimensional pair of pants is the complement of k + 2 generic hyperplanes in complex
projective k-space. The post asks which closed manifolds of real dimension 2k, in particular
4-manifolds, decompose into such pieces.

Three facts are proved.
1. The model is well defined: for any k + 2 linear forms on complex (k+1)-space, any k + 1 of which
are independent, the common complement of their kernels is homeomorphic to the product of the
punctured line of scalars with the standard pants, the set of z in complex k-space with all z_i
nonzero and 1 + z_1 + ... + z_k nonzero.
2. Every Euler characteristic with compact supports takes the value (-1)^k on the k-dimensional pants.
3. If a locally compact Hausdorff space M is stratified as in a decomposition of a closed manifold into N pants, the codimension j
stratum being a finite union of copies of (k-j)-dimensional pants times a j-torus, then the
Euler characteristic of M is (-1)^k N. So N is determined by M, the sign of the Euler characteristic is
forced, and a product of a circle with anything, in particular a torus, has no such decomposition.

Mathlib has no compactly supported cohomology, so the Euler characteristic enters as a structure listing
its standard properties. They hold for locally compact Hausdorff spaces with finite dimensional
total compactly supported rational cohomology.
-/

namespace OMA.S_mo_113875

/-- The open k-dimensional pair of pants in affine coordinates. -/
def Pants (k : ℕ) : Type := {z : Fin k → ℂ // (∀ i, z i ≠ 0) ∧ 1 + ∑ i, z i ≠ 0}

instance (k : ℕ) : TopologicalSpace (Pants k) :=
  inferInstanceAs (TopologicalSpace {z : Fin k → ℂ // (∀ i, z i ≠ 0) ∧ 1 + ∑ i, z i ≠ 0})

/-- An additive and multiplicative Euler characteristic on a class of tame spaces. -/
structure EulerChar where
  tame : ∀ (X : Type) [TopologicalSpace X], Prop
  e : ∀ (X : Type) [TopologicalSpace X], ℤ
  homeo : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → tame X →
    tame Y ∧ e Y = e X
  prod : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], tame X → tame Y →
    tame (X × Y) ∧ e (X × Y) = e X * e Y
  glue : ∀ (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (Z : Set X),
    IsClosed Z → tame Z → tame ↥(Zᶜ) →
    tame X ∧ e X = e Z + e ↥(Zᶜ)
  cut : ∀ (X : Type) [TopologicalSpace X] (Z : Set X), IsClosed Z → tame X → tame Z → tame ↥(Zᶜ)
  point : tame Unit ∧ e Unit = 1
  line : tame ℝ ∧ e ℝ = -1

/-- The stratification of a closed 2k-manifold decomposed into N pants. The closed set F j is the
union of the strata of codimension at least j. -/
structure PantsDecomposition (k : ℕ) (M : Type) [TopologicalSpace M] (N : ℕ) where
  F : ℕ → Set M
  closed : ∀ j, IsClosed (F j)
  anti : ∀ j, F (j + 1) ⊆ F j
  top : F 0 = Set.univ
  bot : F (k + 1) = ∅
  count : ℕ → ℕ
  count_zero : count 0 = N
  pos : 0 < N
  strata : ∀ j ≤ k, Nonempty (↥(F j \ F (j + 1)) ≃ₜ
    Fin (count j) × Pants (k - j) × (Fin j → Circle))

theorem main :
    (∀ (k : ℕ) (l : Fin (k + 2) → ((Fin (k + 1) → ℂ) →ₗ[ℂ] ℂ)),
      (∀ i : Fin (k + 2), LinearIndependent ℂ fun j : {j // j ≠ i} => l j) →
      Nonempty ({x : Fin (k + 1) → ℂ // ∀ i, l i x ≠ 0} ≃ₜ {c : ℂ // c ≠ 0} × Pants k)) ∧
    (∀ (E : EulerChar) (k : ℕ), E.tame (Pants k) ∧ E.e (Pants k) = (-1) ^ k) ∧
    (∀ (E : EulerChar) (k N : ℕ) (M : Type) [TopologicalSpace M] [LocallyCompactSpace M] [T2Space M],
      Nonempty (PantsDecomposition k M N) →
        E.tame M ∧ E.e M = (-1) ^ k * N ∧ 0 < (-1) ^ k * E.e M) ∧
    (∀ (E : EulerChar) (k N : ℕ) (Y : Type) [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y],
      E.tame Y →
      IsEmpty (PantsDecomposition k (Circle × Y) N)) ∧
    (∀ (_ : EulerChar) (k N d : ℕ), 0 < d →
      IsEmpty (PantsDecomposition k (Fin d → Circle) N)) := by
  sorry

end OMA.S_mo_113875
