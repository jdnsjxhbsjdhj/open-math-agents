import Mathlib

/-!
# Holomorphic structures on rank two bundles over the projective plane

Source: https://mathoverflow.net/questions/320271

The question asks for a construction, in terms accessible to a differential geometer, of holomorphic
structures (that is, of operators `∂̄`) on every topological complex rank two bundle over `ℂℙ²`.
Topological rank two bundles on `ℂℙ²` are classified by their Chern numbers `(c₁, c₂) ∈ ℤ²`, and every
pair occurs. So one has to produce, for every pair of integers, a holomorphic rank two bundle with
these Chern numbers. `main` does this, and describes the operator `∂̄`.

Conventions. Everything is written in homogeneous coordinates `p : Fin 3 → ℂ`. The chart domain
`W i` is `{p | p i ≠ 0}`. A bundle of rank `r` is a cocycle of invertible matrices `g i j` on
`W i ∩ W j`, invariant under rescaling `p`. A section is a family `s i` with `s i = g i j * s j`.
The line bundle `O(n)` has the cocycle `(p j / p i) ^ n`.
Chern numbers are read off from a short exact sequence of holomorphic bundles
`0 → ⊕ O(d k) → ⊕ O(e l) → E → 0` through the Whitney formula in `ℤ[X]/(X³)`.
The classification of topological bundles by `(c₁, c₂)` is quoted, not formalized.
-/

namespace OMA.S_mo_320271

open Matrix Polynomial

/-- The cone over the standard chart of the projective plane. -/
def W (i : Fin 3) : Set (Fin 3 → ℂ) := {p | p i ≠ 0}

/-- Transition matrices for the standard cover, as functions of homogeneous coordinates. -/
abbrev Cocycle (r : ℕ) := Fin 3 → Fin 3 → (Fin 3 → ℂ) → Matrix (Fin r) (Fin r) ℂ

/-- The transition matrices define a holomorphic vector bundle of rank `r` on the projective plane. -/
def IsHolomorphicBundle {r : ℕ} (g : Cocycle r) : Prop :=
  (∀ i j a b, DifferentiableOn ℂ (fun p => g i j p a b) (W i ∩ W j)) ∧
  (∀ i j p (c : ℂ), c ≠ 0 → g i j (c • p) = g i j p) ∧
  (∀ i, ∀ p ∈ W i, g i i p = 1) ∧
  (∀ i j k p, p ∈ W i → p ∈ W j → p ∈ W k → g i j p * g j k p = g i k p)

/-- The cocycle of `O(e 0) ⊕ ... ⊕ O(e (r-1))`. -/
noncomputable def splitBundle {r : ℕ} (e : Fin r → ℤ) : Cocycle r :=
  fun i j p => Matrix.diagonal fun l => (p j / p i) ^ e l

/-- A holomorphic map between two bundles, given by its local matrices. -/
def IsHolomorphicMap {r s : ℕ} (g : Cocycle r) (h : Cocycle s)
    (φ : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin s) (Fin r) ℂ) : Prop :=
  (∀ i a b, DifferentiableOn ℂ (fun p => φ i p a b) (W i)) ∧
  (∀ i p (c : ℂ), c ≠ 0 → φ i (c • p) = φ i p) ∧
  (∀ i j p, p ∈ W i → p ∈ W j → φ i p * g i j p = h i j p * φ j p)

/-- `0 → E' → E → E'' → 0` is exact at every point of the projective plane. -/
def IsShortExact {r s t : ℕ} (φ : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin s) (Fin r) ℂ)
    (ψ : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin t) (Fin s) ℂ) : Prop :=
  ∀ i, ∀ p ∈ W i, Function.Injective (φ i p).mulVec ∧
    Function.Exact (φ i p).mulVec (ψ i p).mulVec ∧ Function.Surjective (ψ i p).mulVec

/-- The bundle `g` of rank two has Chern numbers `c₁` and `c₂`: it is the quotient of a sum of line
bundles by a sum of line bundles, and `(1 + c₁ X + c₂ X²) ∏ (1 + d k X) = ∏ (1 + e l X)` modulo
`X³`. -/
def HasChernNumbers (g : Cocycle 2) (c₁ c₂ : ℤ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℤ) (e : Fin (m + 2) → ℤ)
    (φ : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin (m + 2)) (Fin m) ℂ)
    (ψ : Fin 3 → (Fin 3 → ℂ) → Matrix (Fin 2) (Fin (m + 2)) ℂ),
    IsHolomorphicMap (splitBundle d) (splitBundle e) φ ∧
    IsHolomorphicMap (splitBundle e) g ψ ∧ IsShortExact φ ψ ∧
    (X : ℤ[X]) ^ 3 ∣ (1 + C c₁ * X + C c₂ * X ^ 2) * ∏ k, (1 + C (d k) * X)
      - ∏ l, (1 + C (e l) * X)

/-- The antilinear part of the real derivative of `f` at `p` in the direction `v`. -/
noncomputable def dbar {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : (Fin 3 → ℂ) → E) (p v : Fin 3 → ℂ) : E :=
  (1 / 2 : ℂ) • (fderiv ℝ f p v + Complex.I • fderiv ℝ f p (Complex.I • v))

/-- A smooth section of the bundle `g`. -/
def IsSmoothSection {r : ℕ} (g : Cocycle r) (s : Fin 3 → (Fin 3 → ℂ) → Fin r → ℂ) : Prop :=
  (∀ i, ContDiffOn ℝ ⊤ (s i) (W i)) ∧
  (∀ i p (c : ℂ), c ≠ 0 → s i (c • p) = s i p) ∧
  (∀ i j p, p ∈ W i → p ∈ W j → s i p = g i j p *ᵥ s j p)

/-- First part: every pair of Chern numbers is realized by a holomorphic bundle of rank two.
Second part: on every holomorphic bundle the local operators `dbar` glue to an operator on smooth
sections, this operator satisfies the Leibniz rule, and its kernel consists of the holomorphic
sections. -/
theorem main :
    (∀ c₁ c₂ : ℤ, ∃ g : Cocycle 2, IsHolomorphicBundle g ∧ HasChernNumbers g c₁ c₂) ∧
    (∀ (r : ℕ) (g : Cocycle r), IsHolomorphicBundle g →
      ∀ s : Fin 3 → (Fin 3 → ℂ) → Fin r → ℂ, IsSmoothSection g s →
        (∀ i j p v, p ∈ W i → p ∈ W j → dbar (s i) p v = g i j p *ᵥ dbar (s j) p v) ∧
        (∀ f : (Fin 3 → ℂ) → ℂ, ContDiffOn ℝ ⊤ f {p | p ≠ 0} → ∀ i, ∀ p ∈ W i, ∀ v,
          dbar (fun q => f q • s i q) p v = dbar f p v • s i p + f p • dbar (s i) p v) ∧
        ((∀ i, ∀ p ∈ W i, ∀ v, dbar (s i) p v = 0) ↔ ∀ i, DifferentiableOn ℂ (s i) (W i))) := by
  sorry

end OMA.S_mo_320271
