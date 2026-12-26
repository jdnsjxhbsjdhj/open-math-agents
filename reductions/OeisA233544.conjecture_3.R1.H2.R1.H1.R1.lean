import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1

/-!
Split H1 interval 401 < n at n = 701.
-/

namespace OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 401 < n → n ≤ 701 → Even n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

def H2 : Prop :=
  ∀ n : ℕ, 701 < n → Even n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 701
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H1_R1
