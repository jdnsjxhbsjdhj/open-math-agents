import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2

/-!
Split H2 at r = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → ∀ p : ℕ, p.Prime →
      (a + j + 1).factorization p ≤ (d * (a + j + 1).centralBinom).factorization p

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ a d : ℕ, 0 < d ∧
    ∀ j : ℕ, j < r * d → ∀ p : ℕ, p.Prime →
      (a + j + 1).factorization p ≤ (d * (a + j + 1).centralBinom).factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
