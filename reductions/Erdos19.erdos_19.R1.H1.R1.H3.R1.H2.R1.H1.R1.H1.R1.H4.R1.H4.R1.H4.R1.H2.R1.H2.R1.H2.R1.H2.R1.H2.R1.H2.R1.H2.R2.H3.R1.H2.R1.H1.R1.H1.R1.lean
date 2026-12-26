import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [642, 784] [1312, 1344, 2180, 2308, 3088, 4132, 4232, 4256, 4288, 4356, 5122, 5128, 5152, 5248, 6148, 6208, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [642, 784] [1284, 2068, 2116, 2624, 3200, 4116, 4144, 4228, 4360, 4416, 5124, 5136, 5184, 5376, 6160, 6272, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [642, 784] [1168, 1216, 2128, 2368, 3328, 4108, 4114, 4162, 4168, 4354, 4640, 4672])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [642, 784] [1282, 2192, 2240, 2564, 3076, 3136, 4164, 4176, 4240, 4384, 4612, 4616, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [642] [784])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [642, 784] ([1312, 1344, 2180, 2308, 3088, 4132, 4232, 4256, 4288, 4356, 5122, 5128, 5152, 5248, 6148, 6208, 6656] ++ [1284, 2068, 2116, 2624, 3200, 4116, 4144, 4228, 4360, 4416, 5124, 5136, 5184, 5376, 6160, 6272, 7168] ++ [1168, 1216, 2128, 2368, 3328, 4108, 4114, 4162, 4168, 4354, 4640, 4672] ++ [1282, 2192, 2240, 2564, 3076, 3136, 4164, 4176, 4240, 4384, 4612, 4616, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [642, 784] ([1312, 1344, 2180, 2308, 3088, 4132, 4232, 4256, 4288, 4356, 5122, 5128, 5152, 5248, 6148, 6208, 6656] ++ [1284, 2068, 2116, 2624, 3200, 4116, 4144, 4228, 4360, 4416, 5124, 5136, 5184, 5376, 6160, 6272, 7168] ++ [1168, 1216, 2128, 2368, 3328, 4108, 4114, 4162, 4168, 4354, 4640, 4672] ++ [1282, 2192, 2240, 2564, 3076, 3136, 4164, 4176, 4240, 4384, 4612, 4616, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 784] [1312, 1344, 2180, 2308, 3088, 4132, 4232, 4256, 4288, 4356, 5122, 5128, 5152, 5248, 6148, 6208, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 784] [1284, 2068, 2116, 2624, 3200, 4116, 4144, 4228, 4360, 4416, 5124, 5136, 5184, 5376, 6160, 6272, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 784] [1168, 1216, 2128, 2368, 3328, 4108, 4114, 4162, 4168, 4354, 4640, 4672])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [642, 784] [1282, 2192, 2240, 2564, 3076, 3136, 4164, 4176, 4240, 4384, 4612, 4616, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [642, 784] ([1312, 1344, 2180, 2308, 3088, 4132, 4232, 4256, 4288, 4356, 5122, 5128, 5152, 5248, 6148, 6208, 6656] ++ [1284, 2068, 2116, 2624, 3200, 4116, 4144, 4228, 4360, 4416, 5124, 5136, 5184, 5376, 6160, 6272, 7168] ++ [1168, 1216, 2128, 2368, 3328, 4108, 4114, 4162, 4168, 4354, 4640, 4672] ++ [1282, 2192, 2240, 2564, 3076, 3136, 4164, 4176, 4240, 4384, 4612, 4616, 6400])
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4, 0, 12, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [642, 784])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1
