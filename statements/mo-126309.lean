import Mathlib

/-!
# The multiplication H^1 x H^1 to H^2 mod 2 over Q_p and the congruence class of p

Source: https://mathoverflow.net/questions/126309
Credit: @Kay0k1

H a b says that the conic z^2 = a x^2 + b y^2 has a nontrivial Q_p-point, that is, the Hilbert
symbol (a, b) equals 1. By the standard dictionary this means that the cup product of the Kummer
classes of a and b vanishes in H^2(Q_p, Z/2). The theorem computes the whole table for odd p:
units pair trivially, a nonsquare unit u pairs nontrivially with p, and the square of the class
of p vanishes exactly when p = 1 mod 4. So every degree one class squares to zero exactly when
p = 1 mod 4.
-/

namespace OMA.S_mo_126309

def H (p : ℕ) [Fact p.Prime] (a b : ℚ_[p]) : Prop :=
  ∃ x y z : ℚ_[p], ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∀ u v : ℤ, ¬ (p : ℤ) ∣ u → ¬ (p : ℤ) ∣ v → H p u v) ∧
      (∀ u : ℤ, ¬ IsSquare (u : ZMod p) → ¬ H p u p) ∧
      (H p p p ↔ p % 4 = 1) ∧
      ((∀ a : ℚ_[p], a ≠ 0 → H p a a) ↔ p % 4 = 1) := by
  sorry

end OMA.S_mo_126309
