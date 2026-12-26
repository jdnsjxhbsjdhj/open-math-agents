import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1

/-!
Split H2 at K = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ n : ℕ, K ≤ n ∧ (2 * K).factorial ^ 2 ∣ n + 1 ∧
    n.choose K ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1.H2 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R1_H2_R1
