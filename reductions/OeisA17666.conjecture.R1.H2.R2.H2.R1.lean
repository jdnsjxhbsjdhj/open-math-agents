import OMAReductions.R_OeisA17666_conjecture_R1_H2_R2

/-!
Split H2 at b = 300.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b k : ℕ, b ≤ 300 → 1 < b → Odd b → 3 ≤ k →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ k * b

def H2 : Prop :=
  ∀ b k : ℕ, 300 < b → 1 < b → Odd b → 3 ≤ k →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ σ 1 (b / p ^ b.factorization p)) → σ 1 b ≠ k * b

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 b k
  by_cases hle : b ≤ 300
  · exact h1 b k hle
  · exact h2 b k (by omega)

end OMA.R_OeisA17666_conjecture_R1_H2_R2_H2_R1
