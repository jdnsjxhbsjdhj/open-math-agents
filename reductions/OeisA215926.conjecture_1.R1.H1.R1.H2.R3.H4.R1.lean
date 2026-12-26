import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3

/-!
Split H4 at b = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → 1 < b → 8 ≤ b.primeFactors.card → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → 1 < b → 8 ≤ b.primeFactors.card → 1 + σ 1 (b ^ 2) ≠ 2 * b ^ 2

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3.H4 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R3_H4_R1
