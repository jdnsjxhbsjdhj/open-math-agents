import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2

/-!
Split H2 at d = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ d k : ℕ, d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      5 ≤ a → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      2 ^ k * (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * d * (∏ p ∈ T, p) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = 2 * a)).card ≤ M

def H2 : Prop :=
  ∀ d k : ℕ, 300 < d → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      5 ≤ a → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      2 ^ k * (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) =
        2 ^ (a + 1) * d * (∏ p ∈ T, p) →
      ((2 ^ a + 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = 2 * a)).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 d k
  by_cases hle : d ≤ 300
  · exact h1 d k hle
  · exact h2 d k (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R2_H2_R1
