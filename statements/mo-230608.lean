import Mathlib

/- Folding a weighted symmetric adjacency matrix across two finite equitable blocks gives a symmetrizable valuation. The symmetrizers are sums of vertex weights. This proves pairwise balance only, without Lie algebra embeddings or a literature survey. -/
namespace OMA.S_mo_230608

theorem main : ∀ (V : Type) (S T : Finset V) (w : V → ℕ) (a : V → V → ℕ) (b c : ℕ),
    (∀ i ∈ S, ∀ j ∈ T, w i * a i j = w j * a j i) →
    (∀ i ∈ S, ∑ j ∈ T, a i j = b) →
    (∀ j ∈ T, ∑ i ∈ S, a j i = c) →
    (∑ i ∈ S, w i) * b = (∑ j ∈ T, w j) * c := by sorry

end OMA.S_mo_230608
