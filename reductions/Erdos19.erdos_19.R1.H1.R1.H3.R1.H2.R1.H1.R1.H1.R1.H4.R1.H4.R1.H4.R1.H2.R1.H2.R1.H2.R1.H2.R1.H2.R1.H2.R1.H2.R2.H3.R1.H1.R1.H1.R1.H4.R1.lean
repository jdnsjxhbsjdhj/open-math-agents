import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [592, 2128, 4168, 4384, 6208])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [642, 2816, 4164, 4616, 4624, 4864, 6148, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [194, 832])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 140] [530, 776, 4114, 4240])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656])).mpr
  intro m hm ht
  have hparts : ([194, 530, 592, 642, 776, 832, 2128, 2816, 4114, 4164, 4168, 4240, 4384, 4616, 4624, 4864, 6148, 6208, 6656] : List Nat).all (fun m => ([592, 2128, 4168, 4384, 6208] ++ [642, 2816, 4164, 4616, 4624, 4864, 6148, 6656] ++ [194, 832] ++ [530, 776, 4114, 4240]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [592, 2128, 4168, 4384, 6208])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [642, 2816, 4164, 4616, 4624, 4864, 6148, 6656])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [194, 832])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [530, 776, 4114, 4240])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1
