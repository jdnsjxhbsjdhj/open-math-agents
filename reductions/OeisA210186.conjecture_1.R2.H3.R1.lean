import OMAReductions.R_OeisA210186_conjecture_1_R2

/-!
Split H3 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_OeisA210186_conjecture_1_R2_H3_R1

open Finset UniqueFactorizationMonoid OeisA210186

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_1_R2.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA210186_conjecture_1_R2_H3_R1
