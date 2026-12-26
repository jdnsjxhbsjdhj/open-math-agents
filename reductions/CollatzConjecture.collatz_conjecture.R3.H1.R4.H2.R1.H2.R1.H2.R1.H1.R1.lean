import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1

/-!
Split H1 interval 0 < d at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

open CollatzConjecture Classical Finset

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (d : ℚ) * ∑ j ∈ range k, (((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n)).card : ℚ) / 2^j ≤ k

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (d : ℚ) * ∑ j ∈ range k, (((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n)).card : ℚ) / 2^j ≤ k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 300
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1
