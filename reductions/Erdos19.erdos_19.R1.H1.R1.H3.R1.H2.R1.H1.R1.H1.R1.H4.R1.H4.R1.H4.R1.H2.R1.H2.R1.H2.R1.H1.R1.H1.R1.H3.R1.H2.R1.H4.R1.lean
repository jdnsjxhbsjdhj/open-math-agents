import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

private noncomputable def NeedLow : List Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec


private def group1 : List (List Nat) := [[42, 148, 592], [42, 84, 2184], [42, 82, 140], [42, 208, 770], [42, 176, 584], [42, 84, 642], [168, 336, 560]]
theorem group1_eq : group1 = [[42, 148, 592], [42, 84, 2184], [42, 82, 140], [42, 208, 770], [42, 176, 584], [42, 84, 642], [168, 336, 560]] := rfl
def H1 : Prop := ∀ key ∈ group1, NeedLow key

private def group2 : List (List Nat) := [[42, 140, 592], [42, 146, 704], [42, 148, 2624], [42, 140, 548], [42, 146, 324], [42, 648, 1312], [42, 140, 2208]]
theorem group2_eq : group2 = [[42, 140, 592], [42, 146, 704], [42, 148, 2624], [42, 140, 548], [42, 146, 324], [42, 648, 1312], [42, 140, 2208]] := rfl
def H2 : Prop := ∀ key ∈ group2, NeedLow key

private def group3 : List (List Nat) := [[42, 140, 578], [42, 176, 776], [42, 52, 2184], [42, 140, 2576], [42, 52, 704], [42, 140, 2568]]
theorem group3_eq : group3 = [[42, 140, 578], [42, 176, 776], [42, 52, 2184], [42, 140, 2576], [42, 52, 704], [42, 140, 2568]] := rfl
def H3 : Prop := ∀ key ∈ group3, NeedLow key

private def group4 : List (List Nat) := [[42, 140, 530], [42, 176, 704], [42, 140, 208], [42, 52, 642], [42, 146, 578], [42, 82, 176], [42, 146, 322]]
theorem group4_eq : group4 = [[42, 140, 530], [42, 176, 704], [42, 140, 208], [42, 52, 642], [42, 146, 578], [42, 82, 176], [42, 146, 322]] := rfl
def H4 : Prop := ∀ key ∈ group4, NeedLow key

set_option maxRecDepth 24000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec key).mp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 [42, 148, 592] (by decide)
  · exact h2 [42, 140, 592] (by decide)
  · exact h3 [42, 140, 578] (by decide)
  · exact h4 [42, 140, 530] (by decide)
  · exact h4 [42, 176, 704] (by decide)
  · exact h3 [42, 176, 776] (by decide)
  · exact h2 [42, 146, 704] (by decide)
  · exact h1 [42, 84, 2184] (by decide)
  · exact h4 [42, 140, 208] (by decide)
  · exact h3 [42, 52, 2184] (by decide)
  · exact h1 [42, 82, 140] (by decide)
  · exact h2 [42, 148, 2624] (by decide)
  · exact h3 [42, 140, 2576] (by decide)
  · exact h4 [42, 52, 642] (by decide)
  · exact h2 [42, 140, 548] (by decide)
  · exact h1 [42, 208, 770] (by decide)
  · exact h1 [42, 176, 584] (by decide)
  · exact h2 [42, 146, 324] (by decide)
  · exact h4 [42, 146, 578] (by decide)
  · exact h3 [42, 52, 704] (by decide)
  · exact h1 [42, 84, 642] (by decide)
  · exact h3 [42, 140, 2568] (by decide)
  · exact h4 [42, 82, 176] (by decide)
  · exact h2 [42, 648, 1312] (by decide)
  · exact h1 [168, 336, 560] (by decide)
  · exact h2 [42, 140, 2208] (by decide)
  · exact h4 [42, 146, 322] (by decide)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

/-! Erdős 19 degree-five star branch. -/
