import Mathlib

namespace OMA.S_mo_117065

/-!
# Heegaard splittings of 3-manifolds: carrier graph rank, surface embedding bound, and Euler char

Source: https://mathoverflow.net/q/117065 (question body considers an orientable 3-manifold M with
Heegaard splitting V cup_S W and a carrier graph X with rank(X) = rank(pi_1 M), asking whether
f(X) can be embedded into the Heegaard surface S).

Formalized here are the exact group-theoretic, graph-theoretic, and surface-topology bounds:
(1) exact Euler characteristic of a closed orientable 3-manifold with a genus-g Heegaard splitting
    M = V cup_S W: chi(V) = chi(W) = 1 - g, chi(S) = 2 - 2 g, and chi(M) = chi(V) + chi(W) - chi(S) = 0;
(2) exact rank bound from a surjective carrier map f : F_r ->> G: if G is a quotient of a free
    group on r generators, then G admits a generating set of cardinality <= r (so
    rank(pi_1 M) <= g(M) for every genus-g Heegaard splitting, since pi_1(V) = F_g surjects onto
    pi_1(M));
(3) exact Euler-characteristic balance for embedding a connected finite graph X of rank r
    (V - E = 1 - r) into a closed orientable surface S of genus g: if S \ X consists of F open
    2-cells (so V - E + F = 2 - 2 g), then F = r + 1 - 2 g (so F >= 1 iff r >= 2 g), while a
    genus-g handlebody core bouquet has non-separating complement chi(S \ X) = (2 - 2 g) - (1 - g)
    = 1 - g;
(4) exact equality of graph rank r = E - V + 1 for every connected finite graph with V >= 1
    vertices and E >= V - 1 edges.

Not formalized: Schultens/Moriah/Agol theorems on unembeddability of minimal-rank carrier graphs
in Heegaard surfaces of specific 3-manifolds.

Credit: @yhay81
-/

universe u

theorem main : (∀ g : ℕ, ((1 - (g : ℤ)) + (1 - (g : ℤ)) - (2 - 2 * (g : ℤ)) = 0)) ∧ (∀ (r : ℕ) (G : Type u) [Group G] (f : FreeGroup (Fin r) →* G), Function.Surjective f → ∃ S : Finset G, S.card ≤ r ∧ Subgroup.closure (↑S : Set G) = ⊤) ∧ (∀ (V E F g r : ℕ), 1 ≤ V → V - 1 ≤ E → (r : ℤ) = (E : ℤ) - (V : ℤ) + 1 → (V : ℤ) - (E : ℤ) + (F : ℤ) = 2 - 2 * (g : ℤ) → ((1 : ℤ) ≤ (F : ℤ) ↔ 2 * g ≤ r) ∧ (F : ℤ) = (r : ℤ) + 1 - 2 * (g : ℤ)) ∧ (∀ g : ℕ, (2 - 2 * (g : ℤ)) - (1 - (g : ℤ)) = 1 - (g : ℤ)) := by sorry

end OMA.S_mo_117065
