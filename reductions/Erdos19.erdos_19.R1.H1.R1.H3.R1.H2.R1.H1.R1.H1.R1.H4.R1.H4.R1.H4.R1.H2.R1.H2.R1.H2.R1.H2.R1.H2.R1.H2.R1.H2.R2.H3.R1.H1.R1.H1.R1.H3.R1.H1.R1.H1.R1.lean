import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 3 [52, 140, 580] [642, 784, 1104, 1288, 1296, 2308, 2576, 3088, 4168, 4256, 4354, 4384, 4616, 4864, 5376])
def H2 : Prop := Classical.choose (cover_form_goal 1 3 [52, 140, 580] [672, 1096, 1154, 1216, 2128, 2240, 2320, 3076, 3328, 4288, 4360, 4610, 4736, 5152, 5184, 6208, 6400, 7168])
def H3 : Prop := Classical.choose (cover_form_goal 1 3 [52, 140, 580] [656, 800, 1168, 1282, 1284, 2192, 2688, 3136, 4114, 4176, 4356, 4416, 4640, 5122, 5124, 5248])
def H4 : Prop := Classical.choose (cover_form_goal 1 3 [52, 140, 580] [770, 776, 1184, 1312, 1344, 2368, 2816, 3200, 4162, 4226, 4240, 4368, 4624, 5128, 5136, 6148, 6160, 6272, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [580])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 3 [52, 140, 580] ([642, 784, 1104, 1288, 1296, 2308, 2576, 3088, 4168, 4256, 4354, 4384, 4616, 4864, 5376] ++ [672, 1096, 1154, 1216, 2128, 2240, 2320, 3076, 3328, 4288, 4360, 4610, 4736, 5152, 5184, 6208, 6400, 7168] ++ [656, 800, 1168, 1282, 1284, 2192, 2688, 3136, 4114, 4176, 4356, 4416, 4640, 5122, 5124, 5248] ++ [770, 776, 1184, 1312, 1344, 2368, 2816, 3200, 4162, 4226, 4240, 4368, 4624, 5128, 5136, 6148, 6160, 6272, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 580] ([642, 784, 1104, 1288, 1296, 2308, 2576, 3088, 4168, 4256, 4354, 4384, 4616, 4864, 5376] ++ [672, 1096, 1154, 1216, 2128, 2240, 2320, 3076, 3328, 4288, 4360, 4610, 4736, 5152, 5184, 6208, 6400, 7168] ++ [656, 800, 1168, 1282, 1284, 2192, 2688, 3136, 4114, 4176, 4356, 4416, 4640, 5122, 5124, 5248] ++ [770, 776, 1184, 1312, 1344, 2368, 2816, 3200, 4162, 4226, 4240, 4368, 4624, 5128, 5136, 6148, 6160, 6272, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 580] [642, 784, 1104, 1288, 1296, 2308, 2576, 3088, 4168, 4256, 4354, 4384, 4616, 4864, 5376])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 580] [672, 1096, 1154, 1216, 2128, 2240, 2320, 3076, 3328, 4288, 4360, 4610, 4736, 5152, 5184, 6208, 6400, 7168])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 580] [656, 800, 1168, 1282, 1284, 2192, 2688, 3136, 4114, 4176, 4356, 4416, 4640, 5122, 5124, 5248])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 3 [52, 140, 580] [770, 776, 1184, 1312, 1344, 2368, 2816, 3200, 4162, 4226, 4240, 4368, 4624, 5128, 5136, 6148, 6160, 6272, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 3 [52, 140, 580] ([642, 784, 1104, 1288, 1296, 2308, 2576, 3088, 4168, 4256, 4354, 4384, 4616, 4864, 5376] ++ [672, 1096, 1154, 1216, 2128, 2240, 2320, 3076, 3328, 4288, 4360, 4610, 4736, 5152, 5184, 6208, 6400, 7168] ++ [656, 800, 1168, 1282, 1284, 2192, 2688, 3136, 4114, 4176, 4356, 4416, 4640, 5122, 5124, 5248] ++ [770, 776, 1184, 1312, 1344, 2368, 2816, 3200, 4162, 4226, 4240, 4368, 4624, 5128, 5136, 6148, 6160, 6272, 6656])
    [0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 580])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
