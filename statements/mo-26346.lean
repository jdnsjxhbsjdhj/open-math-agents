import Mathlib

/- Finite duality model. Duality centers beta at one half and bounds the fraction outside any fixed radius by the centered vertex second moment divided by the squared edge scale and radius. This gives a concentration criterion, without estimating the actual graph counts. -/
namespace OMA.S_mo_26346

theorem main : ∀ (G : Type) [Fintype G] (D : G ≃ G) (v : G → ℝ) (k ε : ℝ),
    0 < k + 2 → 0 < ε → (∀ g, v (D g) + v g = k + 2) →
    ∀ A : Finset G, (∀ g ∈ A, ε ≤ |v g / (k+2) - 1/2|) →
    (∑ g, v g / (k+2)) = (Fintype.card G : ℝ) / 2 ∧
    (A.card : ℝ) * (ε * (k+2))^2 ≤ ∑ g, (v g - (k+2)/2)^2 := by sorry

end OMA.S_mo_26346
