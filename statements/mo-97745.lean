import Mathlib

namespace OMA.S_mo_97745

/-!
# Diagonal Hodge numbers of the 2-plane Grassmannian Gr(2, k+2) and shifted sequence

Source: https://mathoverflow.net/q/97745 (question body asks for an n-dimensional compact
Kahler manifold with h^{1,1} = h^{2,2} < h^{3,3} = h^{4,4} < ..., noting that the 2-plane
complex Grassmannian satisfies h^{0,0} = h^{1,1} < h^{2,2} = h^{3,3} < h^{4,4} = h^{5,5} < ...;
comments [C0]-[C2] clarify both formulas).

Formalized here are the exact Schubert-cell Hodge-number theorems for Gr(2, k + 2)
(of complex dimension 2 k) and the target sequence arithmetic:
(1) exact closed form for the diagonal Hodge number h^{p, p}(Gr(2, k + 2)), counted by
    partitions (a, b) with 0 <= b <= a <= k and a + b = p:
    for all p <= k, h^{p, p}(Gr(2, k + 2)) = p / 2 + 1;
(2) exact equality-and-strict-increase pattern noted in comments [C0]-[C2]:
    for all j with 2 j + 2 <= k, h^{2j, 2j} = h^{2j+1, 2j+1} < h^{2j+2, 2j+2};
(3) exact Poincare duality h^{2k - p, 2k - p}(Gr(2, k + 2)) = h^{p, p}(Gr(2, k + 2))
    for all p <= 2 k, and exact total Euler characteristic
    sum_{p=0}^{2k} h^{p, p}(Gr(2, k + 2)) = (k + 2).choose 2;
(4) exact shifted sequence s(p) = (p + 1) / 2 satisfying the question's target pattern
    s(2j + 1) = s(2j + 2) < s(2j + 3) for all j : N.

Not formalized: construction of a compact Kahler manifold realizing the target Hodge sequence
h^{1,1} = h^{2,2} < h^{3,3} = h^{4,4} < ...

Credit: @yhay81
-/

def gr2Hodge (k p : ℕ) : ℕ :=
  (Finset.filter (fun q : Fin (k + 1) × Fin (k + 1) => q.2.1 ≤ q.1.1 ∧ q.1.1 + q.2.1 = p)
    Finset.univ).card

theorem main : (∀ k p : ℕ, p ≤ k → gr2Hodge k p = p / 2 + 1) ∧ (∀ k j : ℕ, 2 * j + 2 ≤ k → gr2Hodge k (2 * j) = gr2Hodge k (2 * j + 1) ∧ gr2Hodge k (2 * j + 1) < gr2Hodge k (2 * j + 2)) ∧ (∀ k p : ℕ, p ≤ 2 * k → gr2Hodge k (2 * k - p) = gr2Hodge k p) ∧ (∀ k : ℕ, ∑ p ∈ Finset.range (2 * k + 1), gr2Hodge k p = (k + 2).choose 2) ∧ (∀ j : ℕ, (2 * j + 1 + 1) / 2 = (2 * j + 2 + 1) / 2 ∧ (2 * j + 2 + 1) / 2 < (2 * j + 3 + 1) / 2) := by sorry

end OMA.S_mo_97745
