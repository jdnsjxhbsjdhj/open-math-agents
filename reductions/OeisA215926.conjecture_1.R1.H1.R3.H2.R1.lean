import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → ¬ 3 ∣ n → 5 ∣ n → 7 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ¬ 3 ∣ n → 5 ∣ n → 7 ≤ n.primeFactors.card →
    1 + sigma 1 n ≠ 2 * n

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R3.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H2_R1
