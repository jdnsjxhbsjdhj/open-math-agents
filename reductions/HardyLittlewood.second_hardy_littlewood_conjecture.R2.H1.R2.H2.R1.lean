import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2

/-!
Split H2 at x = 300.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 300 → 69 ≤ y → y % 2 = 1 → x % 2 = 0 →
    y + 1 ≤ x → x ≤ 2 * y - 1 → 19 ≤ Nat.primeCounting y →
    (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → 69 ≤ y → y % 2 = 1 → x % 2 = 0 →
    y + 1 ≤ x → x ≤ 2 * y - 1 → 19 ≤ Nat.primeCounting y →
    (x + y).Prime → ((x + y) % 6 = 1 ∨ (x + y) % 6 = 5) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2.H2 := by
  intro h1 h2 x y
  by_cases hle : x ≤ 300
  · exact h1 x y hle
  · exact h2 x y (by omega)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R2_H2_R1
