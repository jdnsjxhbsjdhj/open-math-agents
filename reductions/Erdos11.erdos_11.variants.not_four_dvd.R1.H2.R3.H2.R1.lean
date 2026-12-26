import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 4 = 2 → ¬ Squarefree (n - 1) → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 4 = 2 → ¬ Squarefree (n - 1) → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1
