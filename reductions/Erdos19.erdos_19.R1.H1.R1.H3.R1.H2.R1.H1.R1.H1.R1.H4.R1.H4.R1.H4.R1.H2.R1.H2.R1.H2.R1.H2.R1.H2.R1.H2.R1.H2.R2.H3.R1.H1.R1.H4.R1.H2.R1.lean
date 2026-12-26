import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 644] [800, 2128, 2368, 4108, 4232, 4288, 4354, 4360, 6148, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 644] [832, 1296, 1344, 2116, 4164, 4176, 4384, 5376, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 644] [784, 1284, 1312, 2308, 4168, 4226, 4240, 4356, 4416, 4864])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 644] [2192, 2240, 2320, 2816, 3328, 4114, 4162, 4256, 4368, 6208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [644])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 644] ([800, 2128, 2368, 4108, 4232, 4288, 4354, 4360, 6148, 6272] ++ [832, 1296, 1344, 2116, 4164, 4176, 4384, 5376, 6160, 6400] ++ [784, 1284, 1312, 2308, 4168, 4226, 4240, 4356, 4416, 4864] ++ [2192, 2240, 2320, 2816, 3328, 4114, 4162, 4256, 4368, 6208])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 644] ([800, 2128, 2368, 4108, 4232, 4288, 4354, 4360, 6148, 6272] ++ [832, 1296, 1344, 2116, 4164, 4176, 4384, 5376, 6160, 6400] ++ [784, 1284, 1312, 2308, 4168, 4226, 4240, 4356, 4416, 4864] ++ [2192, 2240, 2320, 2816, 3328, 4114, 4162, 4256, 4368, 6208]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 644] [800, 2128, 2368, 4108, 4232, 4288, 4354, 4360, 6148, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 644] [832, 1296, 1344, 2116, 4164, 4176, 4384, 5376, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 644] [784, 1284, 1312, 2308, 4168, 4226, 4240, 4356, 4416, 4864])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 644] [2192, 2240, 2320, 2816, 3328, 4114, 4162, 4256, 4368, 6208])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 644] ([800, 2128, 2368, 4108, 4232, 4288, 4354, 4360, 6148, 6272] ++ [832, 1296, 1344, 2116, 4164, 4176, 4384, 5376, 6160, 6400] ++ [784, 1284, 1312, 2308, 4168, 4226, 4240, 4356, 4416, 4864] ++ [2192, 2240, 2320, 2816, 3328, 4114, 4162, 4256, 4368, 6208])
    [1, 17, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 3, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 644])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1_H2_R1
