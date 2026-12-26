import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≥ n + 8 → Finset.lcmInterval m 8 ≠ Finset.lcmInterval n 8

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1.H1 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H1_R1
