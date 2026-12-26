import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 5 [642] [784, 1282, 4114, 4144, 4176])
def H2 : Prop := Classical.choose (cover_form_goal 1 5 [642] [772, 1288, 2308, 3328, 4108, 4228, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 5 [642] [776, 1284, 2128, 2180, 4116, 4240])
def H4 : Prop := Classical.choose (cover_form_goal 1 5 [642] [1296, 2068, 2192, 2320, 2816, 4232])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 6 [] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 5 [642] ([784, 1282, 4114, 4144, 4176] ++ [772, 1288, 2308, 3328, 4108, 4228, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400] ++ [776, 1284, 2128, 2180, 4116, 4240] ++ [1296, 2068, 2192, 2320, 2816, 4232])) := by
    apply (Classical.choose_spec (cover_form_goal 1 5 [642] ([784, 1282, 4114, 4144, 4176] ++ [772, 1288, 2308, 3328, 4108, 4228, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400] ++ [776, 1284, 2128, 2180, 4116, 4240] ++ [1296, 2068, 2192, 2320, 2816, 4232]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 5 [642] [784, 1282, 4114, 4144, 4176])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [642] [772, 1288, 2308, 3328, 4108, 4228, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [642] [776, 1284, 2128, 2180, 4116, 4240])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 5 [642] [1296, 2068, 2192, 2320, 2816, 4232])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 5 [642] ([784, 1282, 4114, 4144, 4176] ++ [772, 1288, 2308, 3328, 4108, 4228, 4354, 4356, 4360, 4368, 4864, 5376, 6148, 6160, 6272, 6400] ++ [776, 1284, 2128, 2180, 4116, 4240] ++ [1296, 2068, 2192, 2320, 2816, 4232])
    [0, 0, 0, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 8, 8, 0, 8, 0, 0, 0, 8, 0, 0, 8, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 8, 0, 0, 4, 4] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 6 [642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1
