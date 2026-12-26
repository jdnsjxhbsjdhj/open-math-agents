import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → n + 6 ≤ m →
    ¬ (Finset.lcmInterval 0 5 ∣ (m - n)) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → n + 6 ≤ m →
    ¬ (Finset.lcmInterval 0 5 ∣ (m - n)) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H2_R1
