import Mathlib

/-!
# Stellar moves on pairs: a bistellar flip relative to a subcomplex is two stellar moves

Source: https://mathoverflow.net/questions/251085

The post asks whether two triangulations (M, N) and (M', N) of a pair of polyhedra, agreeing on
the subcomplex N, can be joined by stellar subdivisions and inverse stellar subdivisions along
simplices not in N, possibly after first subdividing N; it compares this with the relative Pachner
(bistellar) theorems and doubts that N has to be subdivided first.

Here abstract simplicial complexes are families of finite vertex sets closed under subsets, in any
dimension. main proves: if K' is obtained from K by a bistellar flip (the simplex sigma of K, whose
link is the boundary of a simplex tau not in K, is replaced by tau), and N is a subcomplex of both K
and K', then the stellar subdivision of K along sigma and the stellar subdivision of K' along tau,
at the same new vertex v, are the same complex T; neither sigma nor tau lies in N, and N is a
subcomplex of T. So every relative bistellar flip is one stellar subdivision followed by one inverse
stellar subdivision, both along simplices outside N, and N itself is never subdivided.
-/

namespace OMA.S_mo_251085

/-- An abstract simplicial complex on the vertex type V: a family of finite sets of vertices
closed under passing to subsets. -/
def IsComplex {V : Type} (K : Set (Finset V)) : Prop :=
  ∀ ρ ∈ K, ∀ ρ' : Finset V, ρ' ⊆ ρ → ρ' ∈ K

/-- The stellar subdivision of K along the simplex σ with new vertex v: the simplices of K not
containing σ, together with the joins of v with the simplices ρ₀ of K that do not contain σ and
span a simplex of K together with σ (the join of v, the boundary of σ and the link of σ). -/
def stellar {V : Type} [DecidableEq V] (K : Set (Finset V)) (σ : Finset V) (v : V) :
    Set (Finset V) :=
  {ρ | (ρ ∈ K ∧ ¬ σ ⊆ ρ) ∨
    (v ∈ ρ ∧ ρ.erase v ∈ K ∧ ¬ σ ⊆ ρ.erase v ∧ ρ.erase v ∪ σ ∈ K)}

/-- K' is obtained from K by the bistellar flip replacing σ by τ: σ is a nonempty simplex of K,
τ is disjoint from σ and is not a simplex of K, the link of σ in K is the boundary of τ (all proper
subsets of τ), and K' consists of the simplices of K not containing σ together with the faces of
the join of the boundary of σ with τ. -/
def IsFlip {V : Type} [DecidableEq V] (K K' : Set (Finset V)) (σ τ : Finset V) : Prop :=
  σ.Nonempty ∧ Disjoint σ τ ∧ σ ∈ K ∧ τ ∉ K ∧
  (∀ β : Finset V, (Disjoint β σ ∧ β ∪ σ ∈ K) ↔ β ⊂ τ) ∧
  K' = {ρ | (ρ ∈ K ∧ ¬ σ ⊆ ρ) ∨ ∃ α β : Finset V, α ⊂ σ ∧ β ⊆ τ ∧ ρ = α ∪ β}

/-- T is obtained from K by one stellar subdivision along a nonempty simplex of K that is not a
simplex of N, the new vertex being a vertex of no simplex of K. -/
def StellarMove {V : Type} [DecidableEq V] (N K T : Set (Finset V)) : Prop :=
  ∃ (σ : Finset V) (v : V), σ ∈ K ∧ σ.Nonempty ∧ σ ∉ N ∧ (∀ ρ ∈ K, v ∉ ρ) ∧ T = stellar K σ v

theorem main : ∀ (V : Type) [DecidableEq V] (N K K' : Set (Finset V)) (σ τ : Finset V) (v : V),
    IsComplex N → IsComplex K → N ⊆ K → N ⊆ K' → IsFlip K K' σ τ →
    (∀ ρ ∈ K, v ∉ ρ) → v ∉ τ →
    IsComplex K' ∧
    stellar K σ v = stellar K' τ v ∧
    IsComplex (stellar K σ v) ∧
    N ⊆ stellar K σ v ∧
    StellarMove N K (stellar K σ v) ∧
    StellarMove N K' (stellar K σ v) := by
  sorry

end OMA.S_mo_251085
