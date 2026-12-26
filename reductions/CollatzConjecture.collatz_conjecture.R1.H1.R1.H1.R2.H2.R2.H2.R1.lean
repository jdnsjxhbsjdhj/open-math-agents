import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2

/-!
Split H2 at N = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2_H2_R1
