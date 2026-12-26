import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ d M : ℕ, d ≤ 300 → 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
        (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

def H2 : Prop :=
  ∀ d M : ℕ, 300 < d → 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun m => Odd m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = a)
        (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1.H2 := by
  intro h1 h2 d M
  by_cases hle : d ≤ 300
  · exact h1 d M hle
  · exact h2 d M (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1_H2_R1
