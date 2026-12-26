import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [642, 772] [1160, 2128, 2576, 4108, 4116, 4228, 5128, 5248, 6148, 6272, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [642, 772] [1168, 1282, 2320, 3076, 4144, 4360, 4368, 5122, 5124, 5136, 5376, 6160, 6400, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [642, 772] [1288, 2180, 2192, 3200, 3328, 4232, 4354, 4616])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [642, 772] [1156, 1296, 2068, 3088, 4114, 4176, 4240, 4624])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [642] [772])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [642, 772] ([1160, 2128, 2576, 4108, 4116, 4228, 5128, 5248, 6148, 6272, 6656] ++ [1168, 1282, 2320, 3076, 4144, 4360, 4368, 5122, 5124, 5136, 5376, 6160, 6400, 7168] ++ [1288, 2180, 2192, 3200, 3328, 4232, 4354, 4616] ++ [1156, 1296, 2068, 3088, 4114, 4176, 4240, 4624])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [642, 772] ([1160, 2128, 2576, 4108, 4116, 4228, 5128, 5248, 6148, 6272, 6656] ++ [1168, 1282, 2320, 3076, 4144, 4360, 4368, 5122, 5124, 5136, 5376, 6160, 6400, 7168] ++ [1288, 2180, 2192, 3200, 3328, 4232, 4354, 4616] ++ [1156, 1296, 2068, 3088, 4114, 4176, 4240, 4624]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 772] [1160, 2128, 2576, 4108, 4116, 4228, 5128, 5248, 6148, 6272, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 772] [1168, 1282, 2320, 3076, 4144, 4360, 4368, 5122, 5124, 5136, 5376, 6160, 6400, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 772] [1288, 2180, 2192, 3200, 3328, 4232, 4354, 4616])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 772] [1156, 1296, 2068, 3088, 4114, 4176, 4240, 4624])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [642, 772] ([1160, 2128, 2576, 4108, 4116, 4228, 5128, 5248, 6148, 6272, 6656] ++ [1168, 1282, 2320, 3076, 4144, 4360, 4368, 5122, 5124, 5136, 5376, 6160, 6400, 7168] ++ [1288, 2180, 2192, 3200, 3328, 4232, 4354, 4616] ++ [1156, 1296, 2068, 3088, 4114, 4176, 4240, 4624])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 8, 0, 0, 0, 8, 0, 8, 0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 8, 0, 8, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 8, 8, 0, 0, 8, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [642, 772])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
