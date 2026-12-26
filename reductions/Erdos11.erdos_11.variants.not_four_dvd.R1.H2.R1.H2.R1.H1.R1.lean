import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1

/-!
Split H1 interval 500 < m at m = 800.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 800 → m % 2 = 1 → 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

def H2 : Prop :=
  ∀ m : ℕ, 800 < m → m % 2 = 1 → 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 800
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H1_R1
