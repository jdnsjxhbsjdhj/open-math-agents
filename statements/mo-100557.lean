import Mathlib

/- Classical rank two wall crossing for pairing one. On positive rational coordinates the two ordered products agree after inserting the charge sum factor, and reversing order alone fails. This is the commutative pentagon example, without motivic integration or a categorical construction. -/
namespace OMA.S_mo_100557

def X (p : ℚ × ℚ) := (p.1, p.2 / (1 + p.1))
def Y (p : ℚ × ℚ) := (p.1 * (1 + p.2), p.2)
def Z (p : ℚ × ℚ) := (p.1 * (1 + p.1 * p.2), p.2 / (1 + p.1 * p.2))

theorem main : ∀ (x y : ℚ), 0 < x → 0 < y →
    X (Y (x,y)) = Y (Z (X (x,y))) ∧ X (Y (x,y)) ≠ Y (X (x,y)) := by
  sorry

end OMA.S_mo_100557
