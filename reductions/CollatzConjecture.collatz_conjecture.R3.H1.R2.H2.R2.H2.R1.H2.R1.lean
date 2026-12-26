import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1

/-!
Split tail 0 < d at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        (∃ i : ℕ, (CollatzConjecture.collatzStep^[i] n) ^ 5 < n ^ 4) ∧
        ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < 2 ^ k

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) ∧
        (∃ i : ℕ, (CollatzConjecture.collatzStep^[i] n) ^ 5 < n ^ 4) ∧
        ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < 2 ^ k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 300
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R2_H2_R1_H2_R1
