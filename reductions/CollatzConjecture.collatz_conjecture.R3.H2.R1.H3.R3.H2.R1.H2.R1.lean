import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1

/-!
Split H2 at c = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ c B : ℕ, c ≤ 300 → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

def H2 : Prop :=
  ∀ c B : ℕ, 300 < c → 0 < c → ∃ X : ℕ, B < X ∧
    ∀ r : ℕ, (r = 1 ∨ r = 5) →
      ∀ S : Finset ℕ,
        (∀ m ∈ S, m < X ∧ m % 6 = r ∧
          ¬ ∃ d k0 : ℕ, 0 < d ∧ ∀ k : ℕ, k0 ≤ k →
            ∃ T : Finset ℕ, (∀ n ∈ T, n < 2 ^ k ∧ ∃ t : ℕ, collatzStep^[t] n = m) ∧
              2 ^ k ≤ d * T.card) →
        32 * c * S.card ^ 5 < X ^ 3

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1.H2 := by
  intro h1 h2 c B
  by_cases hle : c ≤ 300
  · exact h1 c B hle
  · exact h2 c B (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1_H2_R1
