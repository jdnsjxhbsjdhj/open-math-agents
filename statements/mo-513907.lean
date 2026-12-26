import Mathlib

namespace OMA.S_mo_513907

/- Genus ten theta parity model for smooth plane sextics. Enumerate Arf bits of symplectic basis assignments, with multiplicity, and derive both fiber sizes by induction. The geometric identification with spin structures is assumed informally. Rationality is not decided. -/
def arf : ℕ → List Bool
  | 0 => [false]
  | g + 1 => arf g ++ arf g ++ arf g ++ (arf g).map Bool.not

theorem main :
    ∀ g : ℕ, (arf g).count false + (arf g).count true = 4 ^ g ∧
      (arf g).count false = (arf g).count true + 2 ^ g ∧
      (g = 10 → (arf g).count false = 524800 ∧ (arf g).count true = 523776) := by
  sorry

end OMA.S_mo_513907
