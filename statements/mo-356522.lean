import Mathlib

/-!
# Relative Weil Group Short Exact Sequence and Derived Subgroup Normality

Source: https://mathoverflow.net/questions/356522 (question body recalling
Langlands' exact sequence `1 → Kˣ → W_{K/F} → Gal(K/F) → 1` with
`W_{K/F} = W_F / W_K^c`).

Model `W_K ◁ W_F` as a normal subgroup `WK : Subgroup WF` (`[WK.Normal]`):
1. For any normal subgroup `C : Subgroup WF` with `C ≤ WK` (modeling `W_K^c`),
   the induced sequence `1 → (WK ⧸ C.subgroupOf WK) → (WF ⧸ C) → (WF ⧸ WK) → 1`
   is **short exact**: the left map is injective, the right map is surjective,
   and `left.range = right.ker`.
2. In any commutative group `A` (modeling `W_K^ab`), inverting the reciprocity
   map (`φ ↦ (fun x ↦ (φ x)⁻¹)`, switching arithmetic and geometric Frobenius)
   yields another group homomorphism `G →* A`.

What is not formalized: which sign convention (arithmetic vs. geometric
Frobenius) Langlands uses in each specific paper.

Credit: @yhay81
-/

namespace OMA.S_mo_356522

theorem main : (∀ (WF : Type) [Group WF] (WK C : Subgroup WF) [WK.Normal] [C.Normal], C ≤ WK → ∃ (i : (↥WK ⧸ C.subgroupOf WK) →* (WF ⧸ C)) (p : (WF ⧸ C) →* (WF ⧸ WK)), Function.Injective i ∧ Function.Surjective p ∧ i.range = p.ker) ∧ (∀ (G A : Type) [Group G] [CommGroup A] (φ : G →* A), ∃ ψ : G →* A, ∀ g : G, ψ g = (φ g)⁻¹) := by sorry

end OMA.S_mo_356522
