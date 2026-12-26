import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2

/-!
Split H2 at b = 300.
-/

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    (∀ r : ℕ, r.Prime → r ∣ b → r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1) →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → 257 ≤ b → (∀ p e : ℕ, p.Prime → 0 < e → b ≠ p^e) →
    (∀ r : ℕ, r.Prime → r ∣ b → r ∣ σ 1 (b^2 / r ^ (b^2).factorization r) + 1) →
    σ 1 (b^2)+1 = 2*b^2 → ∀ q : ℕ, q.Prime → 2^((b^2).log2+1) < q → 2*b^2 ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1
