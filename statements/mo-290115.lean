import Mathlib

/-!
# Levitt's Local Formula for the Euler Characteristic of Finite Simplicial Complexes

Source: https://mathoverflow.net/questions/290115

MathOverflow question 290115 cites Levitt's paper on locally determined
invariants of finite simplicial complexes (in particular the Euler
characteristic formula `χ(M) = ∑_{v ∈ M⁰} d(link(v))`) and asks for an
explicit local function `d` for the signature of compact PL `4k`-manifolds.

This statement formalizes the exact local formula for the Euler characteristic
over any finite abstract simplicial complex `K` (a `Finset (Finset V)` of
nonempty finite sets closed under nonempty subsets):
1. Levitt's exact local formula:
   `eulerChar K = ∑ v ∈ vertices K, localEuler (link K v)`,
   where `localEuler L = 1 + ∑ τ ∈ L, (-1 : ℚ)^|τ| / (|τ| + 1)`.
2. Closed triangulated 2-manifolds (every edge lies in exactly 2 triangles and
   every nonempty simplex has cardinality at most 3): `eulerChar K` satisfies
   the combinatorial Gauss-Bonnet local formula
   `eulerChar K = ∑ v ∈ vertices K, (1 - deg(v) / 6)`,
   where `deg(v)` is the number of vertices in `link K v`.
3. Disjoint-union additivity: if `K` and `L` have disjoint vertex sets, then
   `eulerChar (K ∪ L) = eulerChar K + eulerChar L`.
4. Exact simplex values: the standard `n`-simplex `stdSimplex n` has
   `eulerChar (stdSimplex n) = 1`, and the boundary of the `(n + 1)`-simplex
   (`n ≥ 0`) has `eulerChar = 1 + (-1)^n` (so `0` for odd `n` and `2` for even
   `n`).

What is not stated: the signature `σ(M)` of compact PL `4k`-manifolds, an
explicit local function `d` on triangulated `(4k - 1)`-spheres, or the
uniqueness half of Levitt's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_290115

universe u

/-- A finite abstract simplicial complex of nonempty faces on vertex type `V`. -/
structure FinSimpCx (V : Type u) [DecidableEq V] where
  faces : Finset (Finset V)
  nonempty_mem : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces

/-- Vertex set of a finite simplicial complex. -/
def vertices {V : Type u} [DecidableEq V] (K : FinSimpCx V) : Finset V :=
  K.faces.biUnion id

/-- Link of a vertex `v` in `K`. -/
def link {V : Type u} [DecidableEq V] (K : FinSimpCx V) (v : V) : Finset (Finset V) :=
  K.faces.filter (fun τ => v ∉ τ ∧ insert v τ ∈ K.faces)

/-- Rational Euler characteristic `∑_{σ ∈ K} (-1)^(|σ| - 1)`. -/
def eulerChar {V : Type u} [DecidableEq V] (K : FinSimpCx V) : ℚ :=
  ∑ σ ∈ K.faces, (-1 : ℚ) ^ (σ.card - 1)

/-- Levitt's local vertex weight `1 + ∑_{τ ∈ L} (-1)^|τ| / (|τ| + 1)`. -/
def localEuler {V : Type u} [DecidableEq V] (L : Finset (Finset V)) : ℚ :=
  1 + ∑ τ ∈ L, (-1 : ℚ) ^ τ.card / ((τ.card : ℚ) + 1)

/-- Vertex degree in `K` (number of edges containing `v`, equivalently 0-simplices of `link K v`). -/
def vertDeg {V : Type u} [DecidableEq V] (K : FinSimpCx V) (v : V) : ℕ :=
  ((link K v).filter (fun τ => τ.card = 1)).card

/-- Combinatorial condition for a pure-dimension-at-most-2 closed pseudomanifold (3F = 2E). -/
def IsClosed2Cx {V : Type u} [DecidableEq V] (K : FinSimpCx V) : Prop :=
  (∀ σ ∈ K.faces, σ.card ≤ 3) ∧
    (∀ e ∈ K.faces, e.card = 2 → (K.faces.filter (fun f => f.card = 3 ∧ e ⊆ f)).card = 2)

/-- The standard `n`-simplex on `Fin (n + 1)`. -/
def stdSimplex (n : ℕ) : FinSimpCx (Fin (n + 1)) where
  faces := Finset.univ.powerset.filter Finset.Nonempty
  nonempty_mem := fun _ h => (Finset.mem_filter.mp h).2
  down_closed := fun _ _ τ _ hne => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ τ), hne⟩

/-- The boundary sphere `∂Δ^{n+1}` on `Fin (n + 2)`. -/
def bdrySimplex (n : ℕ) : FinSimpCx (Fin (n + 2)) where
  faces := Finset.univ.powerset.filter (fun σ => σ.Nonempty ∧ σ.card < n + 2)
  nonempty_mem := fun _ h => (Finset.mem_filter.mp h).2.1
  down_closed := fun σ hσ τ hsub hne => by
    have hlt := (Finset.mem_filter.mp hσ).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ τ), hne, lt_of_le_of_lt (Finset.card_le_card hsub) hlt⟩

theorem main : (∀ {V : Type u} [DecidableEq V] (K : FinSimpCx V), eulerChar K = ∑ v ∈ vertices K, localEuler (link K v)) ∧ (∀ {V : Type u} [DecidableEq V] (K : FinSimpCx V), IsClosed2Cx K → eulerChar K = ∑ v ∈ vertices K, (1 - (vertDeg K v : ℚ) / 6)) ∧ (∀ {V : Type u} [DecidableEq V] (K L : FinSimpCx V), Disjoint (vertices K) (vertices L) → eulerChar ⟨K.faces ∪ L.faces, fun σ h => (Finset.mem_union.mp h).elim (K.nonempty_mem σ) (L.nonempty_mem σ), fun σ h τ hsub hne => (Finset.mem_union.mp h).elim (fun hk => Finset.mem_union_left _ (K.down_closed σ hk τ hsub hne)) (fun hl => Finset.mem_union_right _ (L.down_closed σ hl τ hsub hne))⟩ = eulerChar K + eulerChar L) ∧ (∀ n : ℕ, eulerChar (stdSimplex n) = 1 ∧ eulerChar (bdrySimplex n) = 1 + (-1 : ℚ) ^ n) := by sorry

end OMA.S_mo_290115
