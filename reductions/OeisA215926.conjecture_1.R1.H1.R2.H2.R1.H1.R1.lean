import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1
