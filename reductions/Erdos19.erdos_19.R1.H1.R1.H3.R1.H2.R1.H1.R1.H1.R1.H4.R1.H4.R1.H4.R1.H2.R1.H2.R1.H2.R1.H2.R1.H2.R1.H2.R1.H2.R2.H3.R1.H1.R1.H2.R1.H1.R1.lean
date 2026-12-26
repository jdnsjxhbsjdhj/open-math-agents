import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 194] [580, 584, 772, 776, 2180, 2368, 2576, 4176, 4228, 4360, 4416, 4672, 4864, 6208, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 194] [324, 592, 770, 784, 2128, 2320, 2624, 4164, 4256, 4356, 4610, 4640])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 194] [648, 656, 800, 832, 2116, 2308, 2688, 4168, 4240, 4384, 4616, 4624, 4736, 6148, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 194] [328, 336, 644, 672, 2192, 2564, 2816, 4108, 4114, 4232, 4354, 4368, 4612, 6160, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [194])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 194] ([580, 584, 772, 776, 2180, 2368, 2576, 4176, 4228, 4360, 4416, 4672, 4864, 6208, 6656] ++ [324, 592, 770, 784, 2128, 2320, 2624, 4164, 4256, 4356, 4610, 4640] ++ [648, 656, 800, 832, 2116, 2308, 2688, 4168, 4240, 4384, 4616, 4624, 4736, 6148, 6272] ++ [328, 336, 644, 672, 2192, 2564, 2816, 4108, 4114, 4232, 4354, 4368, 4612, 6160, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 194] ([580, 584, 772, 776, 2180, 2368, 2576, 4176, 4228, 4360, 4416, 4672, 4864, 6208, 6656] ++ [324, 592, 770, 784, 2128, 2320, 2624, 4164, 4256, 4356, 4610, 4640] ++ [648, 656, 800, 832, 2116, 2308, 2688, 4168, 4240, 4384, 4616, 4624, 4736, 6148, 6272] ++ [328, 336, 644, 672, 2192, 2564, 2816, 4108, 4114, 4232, 4354, 4368, 4612, 6160, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 194] [580, 584, 772, 776, 2180, 2368, 2576, 4176, 4228, 4360, 4416, 4672, 4864, 6208, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 194] [324, 592, 770, 784, 2128, 2320, 2624, 4164, 4256, 4356, 4610, 4640])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 194] [648, 656, 800, 832, 2116, 2308, 2688, 4168, 4240, 4384, 4616, 4624, 4736, 6148, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 194] [328, 336, 644, 672, 2192, 2564, 2816, 4108, 4114, 4232, 4354, 4368, 4612, 6160, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 194] ([580, 584, 772, 776, 2180, 2368, 2576, 4176, 4228, 4360, 4416, 4672, 4864, 6208, 6656] ++ [324, 592, 770, 784, 2128, 2320, 2624, 4164, 4256, 4356, 4610, 4640] ++ [648, 656, 800, 832, 2116, 2308, 2688, 4168, 4240, 4384, 4616, 4624, 4736, 6148, 6272] ++ [328, 336, 644, 672, 2192, 2564, 2816, 4108, 4114, 4232, 4354, 4368, 4612, 6160, 6400])
    [1, 1, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 194])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
