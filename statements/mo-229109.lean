import Mathlib

/- Rank two model for the SL₂ component argument. Each involution negates a contracted axis and fixes its quotient. They commute exactly when both off-diagonal corrections vanish. No identification of geometric actions. -/
namespace OMA.S_mo_229109

theorem main : ∀ (a b : ℚ),
    let s : ℚ × ℚ → ℚ × ℚ := fun v => (-v.1 + a * v.2, v.2)
    let t : ℚ × ℚ → ℚ × ℚ := fun v => (v.1, -v.2 + b * v.1)
    Function.Involutive s ∧ Function.Involutive t ∧
      (Function.Commute s t ↔ a = 0 ∧ b = 0) := by sorry

end OMA.S_mo_229109
