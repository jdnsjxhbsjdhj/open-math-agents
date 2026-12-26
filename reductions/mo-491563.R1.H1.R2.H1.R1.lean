import OMAReductions.R_mo_491563_R1_H1_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_491563_R1_H1_R2_H1_R1

open OMA.S_mo_491563 Polynomial Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n b : ℕ, n ≤ 300 → 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^2

def H2 : Prop :=
  ∀ n b : ℕ, 300 < n → 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^2

theorem main : H1 → H2 → OMA.R_mo_491563_R1_H1_R2.H1 := by
  intro h1 h2 n b
  by_cases hle : n ≤ 300
  · exact h1 n b hle
  · exact h2 n b (by omega)

end OMA.R_mo_491563_R1_H1_R2_H1_R1
