import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

private noncomputable def NeedLow : List Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec


private def group1 : List (List Nat) := [[42, 148, 704], [42, 176, 648], [42, 208, 772], [42, 146, 328], [42, 82, 648], [42, 52, 672], [168, 560, 1344]]
theorem group1_eq : group1 = [[42, 148, 704], [42, 176, 648], [42, 208, 772], [42, 146, 328], [42, 82, 648], [42, 52, 672], [168, 560, 1344]] := rfl
def H1 : Prop := ∀ key ∈ group1, NeedLow key

private def group2 : List (List Nat) := [[42, 146, 580], [42, 176, 770], [42, 84, 648], [42, 52, 140], [42, 140, 2240], [42, 648, 1288], [42, 52, 76]]
theorem group2_eq : group2 = [[42, 146, 580], [42, 176, 770], [42, 84, 648], [42, 52, 140], [42, 140, 2240], [42, 648, 1288], [42, 52, 76]] := rfl
def H2 : Prop := ∀ key ∈ group2, NeedLow key

private def group3 : List (List Nat) := [[42, 148, 560], [42, 208, 648], [42, 146, 560], [42, 656, 832], [42, 140, 336], [42, 52, 2208], [168, 560, 704]]
theorem group3_eq : group3 = [[42, 148, 560], [42, 208, 648], [42, 146, 560], [42, 656, 832], [42, 140, 336], [42, 52, 2208], [168, 560, 704]] := rfl
def H3 : Prop := ∀ key ∈ group3, NeedLow key

private def group4 : List (List Nat) := [[42, 140, 584], [42, 208, 776], [42, 176, 800], [42, 140, 2592], [42, 648, 800], [42, 176, 200]]
theorem group4_eq : group4 = [[42, 140, 584], [42, 208, 776], [42, 176, 800], [42, 140, 2592], [42, 648, 800], [42, 176, 200]] := rfl
def H4 : Prop := ∀ key ∈ group4, NeedLow key

set_option maxRecDepth 24000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.degree_spec key).mp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 [42, 148, 704] (by decide)
  · exact h2 [42, 146, 580] (by decide)
  · exact h3 [42, 148, 560] (by decide)
  · exact h4 [42, 140, 584] (by decide)
  · exact h4 [42, 208, 776] (by decide)
  · exact h3 [42, 208, 648] (by decide)
  · exact h2 [42, 176, 770] (by decide)
  · exact h1 [42, 176, 648] (by decide)
  · exact h4 [42, 176, 800] (by decide)
  · exact h3 [42, 146, 560] (by decide)
  · exact h1 [42, 208, 772] (by decide)
  · exact h2 [42, 84, 648] (by decide)
  · exact h2 [42, 52, 140] (by decide)
  · exact h4 [42, 140, 2592] (by decide)
  · exact h1 [42, 146, 328] (by decide)
  · exact h3 [42, 656, 832] (by decide)
  · exact h3 [42, 140, 336] (by decide)
  · exact h1 [42, 82, 648] (by decide)
  · exact h4 [42, 648, 800] (by decide)
  · exact h2 [42, 140, 2240] (by decide)
  · exact h3 [42, 52, 2208] (by decide)
  · exact h1 [42, 52, 672] (by decide)
  · exact h4 [42, 176, 200] (by decide)
  · exact h2 [42, 648, 1288] (by decide)
  · exact h1 [168, 560, 1344] (by decide)
  · exact h3 [168, 560, 704] (by decide)
  · exact h2 [42, 52, 76] (by decide)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-! Erdős 19 degree-five star branch. -/
