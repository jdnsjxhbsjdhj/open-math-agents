import Mathlib

/-!
# Smooth isotopy of homotopic open embeddings and submersions of Hilbert manifolds

Source: https://mathoverflow.net/questions/153046 (Haggai Tene, 2013-12-29)

A theorem of T. A. Chapman (*Homotopic homeomorphisms of infinite-dimensional manifolds*,
Compositio Math. 27 (1973), 135-140) states that every two homotopic open embeddings
`f, g : M → N` of separable Hilbert manifolds are isotopic through open embeddings.
MathOverflow 153046 asks two questions:
1. Is this also true in the smooth category?
2. Is it true if we replace open embedding with submersion?

Conventions:
- Separable infinite-dimensional real Hilbert manifolds are modeled on the standard
  separable real Hilbert space `HilbertModel := lp (fun _ : ℕ => ℝ) 2`, and are assumed
  Hausdorff (`T2Space`) and second-countable (`SecondCountableTopology`), with `C^∞`
  smoothness (`∞ : WithTop ℕ∞` from `open scoped ContDiff`).
- A smooth open embedding is a `C^∞` map that is a topological open embedding with
  bijective differential at every point (by the Banach inverse function theorem, a smooth
  diffeomorphism onto an open subset).
- A smooth submersion is a `C^∞` map whose differential `mfderiv` at every point is
  surjective (on a Hilbert space every closed linear subspace is orthogonally complemented,
  so surjectivity of the differential is equivalent to split surjectivity).
- Smooth homotopy is formalized via a globally `C^∞` map `H : ℝ × M → N` with
  `H (0, ·) = f` and `H (1, ·) = g`; smooth isotopy through a class `P` allows any `C^∞`
  family on `U × M` for an open neighborhood `U` of `[0, 1]` in `ℝ` whose slice at every
  `t ∈ [0, 1]` satisfies `P`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_153046

/-- The standard separable infinite-dimensional real Hilbert space `ℓ²(ℕ, ℝ)`. -/
abbrev HilbertModel : Type := lp (fun _ : ℕ => ℝ) 2

/-- A smooth (`C^∞`) open embedding between smooth Hilbert manifolds modeled on `ℓ²(ℕ, ℝ)`. -/
def IsSmoothOpenEmbedding
    {M N : Type} [TopologicalSpace M] [ChartedSpace HilbertModel M]
    [TopologicalSpace N] [ChartedSpace HilbertModel N]
    (f : M → N) : Prop :=
  ContMDiff 𝓘(ℝ, HilbertModel) 𝓘(ℝ, HilbertModel) ∞ f ∧
    Topology.IsOpenEmbedding f ∧
    ∀ x : M, Function.Bijective (mfderiv 𝓘(ℝ, HilbertModel) 𝓘(ℝ, HilbertModel) f x)

/-- A smooth (`C^∞`) submersion between smooth Hilbert manifolds modeled on `ℓ²(ℕ, ℝ)`:
a smooth map with surjective differential at every point. -/
def IsSmoothSubmersion
    {M N : Type} [TopologicalSpace M] [ChartedSpace HilbertModel M]
    [TopologicalSpace N] [ChartedSpace HilbertModel N]
    (f : M → N) : Prop :=
  ContMDiff 𝓘(ℝ, HilbertModel) 𝓘(ℝ, HilbertModel) ∞ f ∧
    ∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, HilbertModel) 𝓘(ℝ, HilbertModel) f x)

/-- Two maps `f, g : M → N` are smoothly homotopic via a `C^∞` map `H : ℝ × M → N`. -/
def SmoothlyHomotopic
    {M N : Type} [TopologicalSpace M] [ChartedSpace HilbertModel M]
    [TopologicalSpace N] [ChartedSpace HilbertModel N]
    (f g : M → N) : Prop :=
  ∃ H : ℝ × M → N,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, HilbertModel)) 𝓘(ℝ, HilbertModel) ∞ H ∧
      (∀ x : M, H (0, x) = f x) ∧ (∀ x : M, H (1, x) = g x)

/-- Two maps `f, g : M → N` are smoothly isotopic through maps satisfying `P`. -/
def SmoothlyIsotopicThrough
    {M N : Type} [TopologicalSpace M] [ChartedSpace HilbertModel M]
    [TopologicalSpace N] [ChartedSpace HilbertModel N]
    (P : (M → N) → Prop) (f g : M → N) : Prop :=
  ∃ (U : Set ℝ) (H : ℝ × M → N),
    IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, HilbertModel)) 𝓘(ℝ, HilbertModel) ∞ H (U ×ˢ Set.univ) ∧
      (∀ x : M, H (0, x) = f x) ∧ (∀ x : M, H (1, x) = g x) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, P (fun x => H (t, x))

/-- Question 1 of MO 153046: every two smoothly homotopic smooth open embeddings of
separable smooth Hilbert manifolds are smoothly isotopic through smooth open embeddings. -/
def Question1 : Prop :=
  ∀ (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace HilbertModel M] [IsManifold 𝓘(ℝ, HilbertModel) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace HilbertModel N] [IsManifold 𝓘(ℝ, HilbertModel) ∞ N]
    (f g : M → N),
    IsSmoothOpenEmbedding f → IsSmoothOpenEmbedding g →
    SmoothlyHomotopic f g →
    SmoothlyIsotopicThrough IsSmoothOpenEmbedding f g

/-- Question 2 of MO 153046: every two smoothly homotopic smooth submersions of
separable smooth Hilbert manifolds are smoothly isotopic through smooth submersions. -/
def Question2 : Prop :=
  ∀ (M N : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace HilbertModel M] [IsManifold 𝓘(ℝ, HilbertModel) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace HilbertModel N] [IsManifold 𝓘(ℝ, HilbertModel) ∞ N]
    (f g : M → N),
    IsSmoothSubmersion f → IsSmoothSubmersion g →
    SmoothlyHomotopic f g →
    SmoothlyIsotopicThrough IsSmoothSubmersion f g

/-- Both questions of MathOverflow 153046 hold. -/
theorem main : Question1 ∧ Question2 := by
  sorry

end OMA.S_mo_153046
