import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1

/-!
Split H2 at d = 0.
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H2_R1

open Pell

def H1 : Prop :=
  ∀ d : ℤ, d ≤ 0 → 1 < d → ¬ (2:ℤ) ∣ d → ¬ (3:ℤ) ∣ d →
    ∀ u : Pell.Solution₁ d, 1 < u.x → 0 < u.y →
      ∀ q : ℕ, q.Prime → 5 ≤ q →
        ∃ r : ℤ, Prime r ∧ r ∣ (u^q).x - 1 ∧ ¬ r ∣ d

def H2 : Prop :=
  ∀ d : ℤ, 0 < d → 1 < d → ¬ (2:ℤ) ∣ d → ¬ (3:ℤ) ∣ d →
    ∀ u : Pell.Solution₁ d, 1 < u.x → 0 < u.y →
      ∀ q : ℕ, q.Prime → 5 ≤ q →
        ∃ r : ℤ, Prime r ∧ r ∣ (u^q).x - 1 ∧ ¬ r ∣ d

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 0
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1_H2_R1_H2_R1
