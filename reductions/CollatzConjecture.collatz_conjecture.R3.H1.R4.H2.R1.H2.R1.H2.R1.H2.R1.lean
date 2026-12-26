import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1

open CollatzConjecture Classical Finset

def H1 : Prop :=
  ∀ d M : ℕ, d ≤ 300 → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j ≤ k

def H2 : Prop :=
  ∀ d M : ℕ, 300 < d → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j ≤ k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d M
  by_cases hle : d ≤ 300
  · exact h1 d M hle
  · exact h2 d M (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1
