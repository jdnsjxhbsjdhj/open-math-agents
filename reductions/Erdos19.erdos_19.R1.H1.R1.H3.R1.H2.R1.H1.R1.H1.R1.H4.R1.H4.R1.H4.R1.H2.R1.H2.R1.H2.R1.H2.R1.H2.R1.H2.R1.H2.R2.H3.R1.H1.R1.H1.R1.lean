import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [208, 274, 324, 578, 704, 800, 2116, 2320, 2624, 4176, 4256, 4356, 4610, 4672, 6160, 6272])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [328, 336, 584, 656, 772, 2240, 2368, 2564, 2576, 4162, 4226, 4354, 4360, 4416, 4736, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [146, 322, 580, 672, 770, 784, 2192, 2308, 2688, 4288, 4368, 4612, 4640])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [140])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 140] ([208, 274, 324, 578, 704, 800, 2116, 2320, 2624, 4176, 4256, 4356, 4610, 4672, 6160, 6272] ++ [328, 336, 584, 656, 772, 2240, 2368, 2564, 2576, 4162, 4226, 4354, 4360, 4416, 4736, 6400] ++ [146, 322, 580, 672, 770, 784, 2192, 2308, 2688, 4288, 4368, 4612, 4640] ++ [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] ([208, 274, 324, 578, 704, 800, 2116, 2320, 2624, 4176, 4256, 4356, 4610, 4672, 6160, 6272] ++ [328, 336, 584, 656, 772, 2240, 2368, 2564, 2576, 4162, 4226, 4354, 4360, 4416, 4736, 6400] ++ [146, 322, 580, 672, 770, 784, 2192, 2308, 2688, 4288, 4368, 4612, 4640] ++ [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [208, 274, 324, 578, 704, 800, 2116, 2320, 2624, 4176, 4256, 4356, 4610, 4672, 6160, 6272])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [328, 336, 584, 656, 772, 2240, 2368, 2564, 2576, 4162, 4226, 4354, 4360, 4416, 4736, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [146, 322, 580, 672, 770, 784, 2192, 2308, 2688, 4288, 4368, 4612, 4640])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 140] ([208, 274, 324, 578, 704, 800, 2116, 2320, 2624, 4176, 4256, 4356, 4610, 4672, 6160, 6272] ++ [328, 336, 584, 656, 772, 2240, 2368, 2564, 2576, 4162, 4226, 4354, 4360, 4416, 4736, 6400] ++ [146, 322, 580, 672, 770, 784, 2192, 2308, 2688, 4288, 4368, 4612, 4640] ++ [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656])
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 140])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1
