import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1

/-!
Split H2 at c = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ c B : ℕ, c ≤ 300 → 0 < c → ∃ j : ℕ, B < 2 ^ j ∧
    ∀ S : Finset ℕ,
      (∀ m ∈ S, m < 2 ^ j ∧ (m % 6 = 1 ∨ m % 6 = 5) ∧
        ¬ ∃ d N₀ : ℕ, 0 < d ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ T : Finset ℕ, (∀ n ∈ T, n < N ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m) ∧
            N ≤ d * T.card) →
      c * S.card ^ 2 < 2 ^ j

def H2 : Prop :=
  ∀ c B : ℕ, 300 < c → 0 < c → ∃ j : ℕ, B < 2 ^ j ∧
    ∀ S : Finset ℕ,
      (∀ m ∈ S, m < 2 ^ j ∧ (m % 6 = 1 ∨ m % 6 = 5) ∧
        ¬ ∃ d N₀ : ℕ, 0 < d ∧ ∀ N : ℕ, N₀ ≤ N →
          ∃ T : Finset ℕ, (∀ n ∈ T, n < N ∧ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = m) ∧
            N ≤ d * T.card) →
      c * S.card ^ 2 < 2 ^ j

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 c B
  by_cases hle : c ≤ 300
  · exact h1 c B hle
  · exact h2 c B (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R2_H2_R1_H2_R1
