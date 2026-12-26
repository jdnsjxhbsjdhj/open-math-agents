import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ q k₀ j : ℕ, q ≤ 300 → q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    (q - 1) ^ j < 2 ^ (k₀ + 1) →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k₀) ∧
        ∀ p ∈ S', ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ q ^ j ∨ r ∈ S'}.Finite

def H2 : Prop :=
  ∀ q k₀ j : ℕ, 300 < q → q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    (q - 1) ^ j < 2 ^ (k₀ + 1) →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card *
          ((S'.filter (fun t => ordCompl[2] (1 + t) = 1)).card + 3) ≤ 2 * (a + 1 - k₀) ∧
        ∀ p ∈ S', ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ q ^ j ∨ r ∈ S'}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1.H2 := by
  intro h1 h2 q k₀ j
  by_cases h : q ≤ 300
  · exact h1 q k₀ j h
  · exact h2 q k₀ j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1
