import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → n + 5 ≤ m →
    ¬ (Finset.lcmInterval 0 4 ∣ (m - n)) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → n + 5 ≤ m →
    ¬ (Finset.lcmInterval 0 4 ∣ (m - n)) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1
