import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 2 ≤ r at r = 302.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 302 → (2 * r + 3).Prime →
    ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) →
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → (2 * r + 3).Prime →
    ((2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) - 1 ∨ (2 * r + 3) ^ 2 ∣ 2 ^ (r + 1) + 1) →
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ r.fib + (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 2).fib ∧
    ¬ (2 * r + 3) ^ 2 ∣ (r + 1).fib + (r + 3).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H2_R1_H2_R1
