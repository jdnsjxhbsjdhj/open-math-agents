import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [336, 648, 772, 832, 2192, 4114, 4162, 4226, 4240, 4610, 4624, 4736, 6208])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [672, 776, 784, 2128, 2688, 4108, 4176, 4232, 4354, 4356, 4616, 4672, 6148, 6272])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [592, 656, 770, 2308, 2320, 2624, 4384, 4416, 4640, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [196])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 196] ([642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656] ++ [336, 648, 772, 832, 2192, 4114, 4162, 4226, 4240, 4610, 4624, 4736, 6208] ++ [672, 776, 784, 2128, 2688, 4108, 4176, 4232, 4354, 4356, 4616, 4672, 6148, 6272] ++ [592, 656, 770, 2308, 2320, 2624, 4384, 4416, 4640, 6400])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 196] ([642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656] ++ [336, 648, 772, 832, 2192, 4114, 4162, 4226, 4240, 4610, 4624, 4736, 6208] ++ [672, 776, 784, 2128, 2688, 4108, 4176, 4232, 4354, 4356, 4616, 4672, 6148, 6272] ++ [592, 656, 770, 2308, 2320, 2624, 4384, 4416, 4640, 6400]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [336, 648, 772, 832, 2192, 4114, 4162, 4226, 4240, 4610, 4624, 4736, 6208])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [672, 776, 784, 2128, 2688, 4108, 4176, 4232, 4354, 4356, 4616, 4672, 6148, 6272])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [592, 656, 770, 2308, 2320, 2624, 4384, 4416, 4640, 6400])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 196] ([642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656] ++ [336, 648, 772, 832, 2192, 4114, 4162, 4226, 4240, 4610, 4624, 4736, 6208] ++ [672, 776, 784, 2128, 2688, 4108, 4176, 4232, 4354, 4356, 4616, 4672, 6148, 6272] ++ [592, 656, 770, 2308, 2320, 2624, 4384, 4416, 4640, 6400])
    [1, 1, 1, 17, 0, 4, 4, 4, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 196])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1
