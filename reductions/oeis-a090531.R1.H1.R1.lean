import OMAReductions.R_oeis_a090531_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a090531_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → ¬ d ∣ (8 : ℕ).factorial →
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Squarefree d → ¬ d ∣ (8 : ℕ).factorial →
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a090531_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a090531_R1_H1_R1
