import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1

/-!
Split H2 at x = 300.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1_H2_R1

open scoped Nat.Prime

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 300 → 70 ≤ y → 2 * y < x → (x + 1).Prime → (x + y).Prime →
    π (x + y) ≤ π x + π y

def H2 : Prop :=
  ∀ x y : ℕ, 300 < x → 70 ≤ y → 2 * y < x → (x + 1).Prime → (x + y).Prime →
    π (x + y) ≤ π x + π y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 x y
  by_cases hle : x ≤ 300
  · exact h1 x y hle
  · exact h2 x y (by omega)

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1_H2_R1
