import Mathlib

/-!
# Why the spectral decomposition is discrete for a compact quotient: a family of compact operators

Source: https://mathoverflow.net/questions/272800

The post considers L^2(G(ℚ)\G(𝔸)) for an anisotropic group G, where the quotient is compact, says that it should be a
discrete direct sum of irreducible unitary representations, and asks how the general spectral expansion of Arthur
simplifies to this in the anisotropic case.

The reason for the discreteness is the theorem of Gelfand, Graev and Piatetski-Shapiro. In abstract form: let 𝒜 be a
set of compact operators on a Hilbert space H that is closed under adjoints and products and such that no nonzero
vector is killed by all of 𝒜 (for the post: the operators R(f) of right convolution with f in C_c(G(𝔸)), which are
compact because the quotient is compact). `Inv 𝒜 K` says that K is a closed subspace that is invariant under 𝒜, and
`Irred 𝒜 K` that it is nonzero and has no closed invariant subspaces other than 0 and K.

`main` states: every nonzero closed invariant subspace contains an irreducible one, and H is the Hilbert direct sum of
a family of pairwise orthogonal irreducible closed invariant subspaces (the only vector orthogonal to all of them is 0).
-/

namespace OMA.S_mo_272800

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A closed subspace that is invariant under all operators of `𝒜`. -/
def Inv (𝒜 : Set (H →L[ℂ] H)) (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧ ∀ T ∈ 𝒜, ∀ x ∈ K, T x ∈ K

/-- A nonzero closed invariant subspace without proper closed invariant subspaces. -/
def Irred (𝒜 : Set (H →L[ℂ] H)) (K : Submodule ℂ H) : Prop :=
  Inv 𝒜 K ∧ K ≠ ⊥ ∧ ∀ K', Inv 𝒜 K' → K' ≤ K → K' = ⊥ ∨ K' = K

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (𝒜 : Set (H →L[ℂ] H)),
      (∀ T ∈ 𝒜, IsCompactOperator T) → (∀ T ∈ 𝒜, ContinuousLinearMap.adjoint T ∈ 𝒜) →
      (∀ T ∈ 𝒜, ∀ T' ∈ 𝒜, T * T' ∈ 𝒜) → (∀ x : H, x ≠ 0 → ∃ T ∈ 𝒜, T x ≠ 0) →
      (∀ W : Submodule ℂ H, Inv 𝒜 W → W ≠ ⊥ → ∃ K, Irred 𝒜 K ∧ K ≤ W) ∧
      (∃ F : Set (Submodule ℂ H), (∀ K ∈ F, Irred 𝒜 K) ∧
        (∀ K ∈ F, ∀ K' ∈ F, K ≠ K' → ∀ x ∈ K, ∀ y ∈ K', inner ℂ x y = 0) ∧
        (∀ v : H, (∀ K ∈ F, ∀ x ∈ K, inner ℂ x v = 0) → v = 0)) := by
  sorry

end OMA.S_mo_272800
