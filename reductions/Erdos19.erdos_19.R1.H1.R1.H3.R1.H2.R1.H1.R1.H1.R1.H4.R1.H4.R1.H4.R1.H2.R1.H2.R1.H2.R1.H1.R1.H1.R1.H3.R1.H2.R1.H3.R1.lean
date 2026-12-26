import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

private noncomputable def NeedLow : List Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec


private def group1 : List (List Nat) := [[42, 148, 584], [42, 146, 584], [42, 148, 832], [42, 648, 1344], [42, 208, 642], [42, 140, 194], [168, 208, 560]]
theorem group1_eq : group1 = [[42, 148, 584], [42, 146, 584], [42, 148, 832], [42, 648, 1344], [42, 208, 642], [42, 140, 194], [168, 208, 560]] := rfl
def H1 : Prop := ∀ key ∈ group1, NeedLow key

private def group2 : List (List Nat) := [[42, 140, 2624], [42, 176, 592], [42, 52, 194], [42, 140, 672], [42, 146, 672], [42, 176, 328], [168, 560, 1312]]
theorem group2_eq : group2 = [[42, 140, 2624], [42, 176, 592], [42, 52, 194], [42, 140, 672], [42, 146, 672], [42, 176, 328], [168, 560, 1312]] := rfl
def H2 : Prop := ∀ key ∈ group2, NeedLow key

private def group3 : List (List Nat) := [[42, 140, 560], [42, 176, 784], [42, 176, 642], [42, 52, 648], [42, 140, 328], [42, 82, 644], [42, 52, 2120]]
theorem group3_eq : group3 = [[42, 140, 560], [42, 176, 784], [42, 176, 642], [42, 52, 648], [42, 140, 328], [42, 82, 644], [42, 52, 2120]] := rfl
def H3 : Prop := ∀ key ∈ group3, NeedLow key

private def group4 : List (List Nat) := [[42, 176, 832], [42, 208, 784], [42, 148, 200], [42, 208, 644], [42, 146, 832], [42, 140, 2368], [168, 208, 776]]
theorem group4_eq : group4 = [[42, 176, 832], [42, 208, 784], [42, 148, 200], [42, 208, 644], [42, 146, 832], [42, 140, 2368], [168, 208, 776]] := rfl
def H4 : Prop := ∀ key ∈ group4, NeedLow key

set_option maxRecDepth 24000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec key).mp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 [42, 148, 584] (by decide)
  · exact h2 [42, 140, 2624] (by decide)
  · exact h3 [42, 140, 560] (by decide)
  · exact h4 [42, 176, 832] (by decide)
  · exact h4 [42, 208, 784] (by decide)
  · exact h3 [42, 176, 784] (by decide)
  · exact h2 [42, 176, 592] (by decide)
  · exact h1 [42, 146, 584] (by decide)
  · exact h4 [42, 148, 200] (by decide)
  · exact h3 [42, 176, 642] (by decide)
  · exact h2 [42, 52, 194] (by decide)
  · exact h1 [42, 148, 832] (by decide)
  · exact h4 [42, 208, 644] (by decide)
  · exact h3 [42, 52, 648] (by decide)
  · exact h2 [42, 140, 672] (by decide)
  · exact h1 [42, 648, 1344] (by decide)
  · exact h4 [42, 146, 832] (by decide)
  · exact h1 [42, 208, 642] (by decide)
  · exact h4 [42, 140, 2368] (by decide)
  · exact h2 [42, 146, 672] (by decide)
  · exact h3 [42, 140, 328] (by decide)
  · exact h1 [42, 140, 194] (by decide)
  · exact h4 [168, 208, 776] (by decide)
  · exact h2 [42, 176, 328] (by decide)
  · exact h3 [42, 82, 644] (by decide)
  · exact h1 [168, 208, 560] (by decide)
  · exact h3 [42, 52, 2120] (by decide)
  · exact h2 [168, 560, 1312] (by decide)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-! Erdős 19 degree-five star branch. -/
