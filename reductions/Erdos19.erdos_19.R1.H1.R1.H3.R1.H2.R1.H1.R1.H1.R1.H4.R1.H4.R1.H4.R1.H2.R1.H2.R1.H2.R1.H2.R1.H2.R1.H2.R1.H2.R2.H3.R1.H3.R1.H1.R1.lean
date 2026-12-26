import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [84, 140] [328, 560, 770, 772, 800, 2564, 2624, 2816, 4240, 4384, 4616, 4624, 6148, 6400])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [84, 140] [304, 548, 642, 784, 832, 2308, 2576, 2688, 4256, 4356, 4610, 4672, 6160, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [84, 140] [146, 176, 274, 584, 656, 2240, 2368, 4144, 4162, 4168, 4354, 4360, 4416, 4736, 6208])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [84, 140] [292, 530, 672, 704, 776, 2192, 2320, 4114, 4132, 4226, 4288, 4368, 4612, 4640, 4864, 6272])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [84] [140])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [84, 140] ([328, 560, 770, 772, 800, 2564, 2624, 2816, 4240, 4384, 4616, 4624, 6148, 6400] ++ [304, 548, 642, 784, 832, 2308, 2576, 2688, 4256, 4356, 4610, 4672, 6160, 6656] ++ [146, 176, 274, 584, 656, 2240, 2368, 4144, 4162, 4168, 4354, 4360, 4416, 4736, 6208] ++ [292, 530, 672, 704, 776, 2192, 2320, 4114, 4132, 4226, 4288, 4368, 4612, 4640, 4864, 6272])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [84, 140] ([328, 560, 770, 772, 800, 2564, 2624, 2816, 4240, 4384, 4616, 4624, 6148, 6400] ++ [304, 548, 642, 784, 832, 2308, 2576, 2688, 4256, 4356, 4610, 4672, 6160, 6656] ++ [146, 176, 274, 584, 656, 2240, 2368, 4144, 4162, 4168, 4354, 4360, 4416, 4736, 6208] ++ [292, 530, 672, 704, 776, 2192, 2320, 4114, 4132, 4226, 4288, 4368, 4612, 4640, 4864, 6272]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 140] [328, 560, 770, 772, 800, 2564, 2624, 2816, 4240, 4384, 4616, 4624, 6148, 6400])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 140] [304, 548, 642, 784, 832, 2308, 2576, 2688, 4256, 4356, 4610, 4672, 6160, 6656])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 140] [146, 176, 274, 584, 656, 2240, 2368, 4144, 4162, 4168, 4354, 4360, 4416, 4736, 6208])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [84, 140] [292, 530, 672, 704, 776, 2192, 2320, 4114, 4132, 4226, 4288, 4368, 4612, 4640, 4864, 6272])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [84, 140] ([328, 560, 770, 772, 800, 2564, 2624, 2816, 4240, 4384, 4616, 4624, 6148, 6400] ++ [304, 548, 642, 784, 832, 2308, 2576, 2688, 4256, 4356, 4610, 4672, 6160, 6656] ++ [146, 176, 274, 584, 656, 2240, 2368, 4144, 4162, 4168, 4354, 4360, 4416, 4736, 6208] ++ [292, 530, 672, 704, 776, 2192, 2320, 4114, 4132, 4226, 4288, 4368, 4612, 4640, 4864, 6272])
    [0, 0, 24, 0, 0, 0, 25, 0, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [84, 140])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1
