import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2

/-!
Split H2 at j = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R2.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1
