import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [84, 642] [784, 2816, 4108, 4228, 4360, 5376, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [84, 642] [772, 2308, 2320, 3328, 4114, 4354, 4864, 6148, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [84, 642] [776, 1284, 2180, 4232, 4240, 4356, 4368])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [84, 642] [1282, 1288, 1296, 2192, 4144, 6160])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [84] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [84, 642] ([784, 2816, 4108, 4228, 4360, 5376, 6272] ++ [772, 2308, 2320, 3328, 4114, 4354, 4864, 6148, 6400] ++ [776, 1284, 2180, 4232, 4240, 4356, 4368] ++ [1282, 1288, 1296, 2192, 4144, 6160])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [84, 642] ([784, 2816, 4108, 4228, 4360, 5376, 6272] ++ [772, 2308, 2320, 3328, 4114, 4354, 4864, 6148, 6400] ++ [776, 1284, 2180, 4232, 4240, 4356, 4368] ++ [1282, 1288, 1296, 2192, 4144, 6160]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 642] [784, 2816, 4108, 4228, 4360, 5376, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 642] [772, 2308, 2320, 3328, 4114, 4354, 4864, 6148, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 642] [776, 1284, 2180, 4232, 4240, 4356, 4368])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 642] [1282, 1288, 1296, 2192, 4144, 6160])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [84, 642] ([784, 2816, 4108, 4228, 4360, 5376, 6272] ++ [772, 2308, 2320, 3328, 4114, 4354, 4864, 6148, 6400] ++ [776, 1284, 2180, 4232, 4240, 4356, 4368] ++ [1282, 1288, 1296, 2192, 4144, 6160])
    [0, 0, 0, 8, 8, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 4, 0, 0, 0, 0, 8, 8, 0, 0, 8, 0, 0, 8, 4, 4, 4, 0, 4, 4, 4, 4, 0, 0, 0, 8, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 8, 0, 0, 4, 4] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [84, 642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H2_R1
