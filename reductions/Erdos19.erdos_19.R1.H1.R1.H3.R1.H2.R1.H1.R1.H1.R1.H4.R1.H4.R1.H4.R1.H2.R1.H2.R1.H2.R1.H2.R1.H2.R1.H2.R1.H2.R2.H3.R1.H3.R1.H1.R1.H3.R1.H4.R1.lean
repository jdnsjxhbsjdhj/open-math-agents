import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1

/-! Split the outside-star certificates by their next block. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop := Classical.choose (branch_form_goal 1 4 [84, 140, 146])
def H2 : Prop := Classical.choose (branch_form_goal 1 4 [84, 140, 274])
def H3 : Prop := Classical.choose (branch_form_goal 1 4 [84, 140, 4162])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3
  apply (Classical.choose_spec (cover_form_goal 1 4 [84, 140] [146, 274, 4162])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [84, 140, 146])).mp h1 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [84, 140, 274])).mp h2 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [84, 140, 4162])).mp h3 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
