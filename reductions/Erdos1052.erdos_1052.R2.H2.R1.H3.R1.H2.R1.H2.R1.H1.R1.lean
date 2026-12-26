import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open ArithmeticFunction

def H1 : Prop :=
  ∀ d k : ℕ, d ≤ 300 → Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      max 5 k ≤ a → a % 6 ≠ 3 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

def H2 : Prop :=
  ∀ d k : ℕ, 300 < d → Odd d → 1 < d → ¬ 3 ∣ d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      max 5 k ≤ a → a % 6 ≠ 3 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d k
  by_cases hle : d ≤ 300
  · exact h1 d k hle
  · exact h2 d k (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
