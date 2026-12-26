import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1_H2_R1

/-!
Split tail 2 ≤ d at d = 10.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 10 → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d+1), (x + i)) + 1 = z^2}.Finite

def H2 : Prop :=
  ∀ d : ℕ, 10 < d → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d+1), (x + i)) + 1 = z^2}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 d hd
  by_cases hle : d ≤ 10
  · exact h1 d hd hle
  · exact h2 d (by omega)

end OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1
