import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3

/-!
Split H4 interval 1 < n at n = 301.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H4_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n → 27 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n → 27 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R3.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H4_R1
