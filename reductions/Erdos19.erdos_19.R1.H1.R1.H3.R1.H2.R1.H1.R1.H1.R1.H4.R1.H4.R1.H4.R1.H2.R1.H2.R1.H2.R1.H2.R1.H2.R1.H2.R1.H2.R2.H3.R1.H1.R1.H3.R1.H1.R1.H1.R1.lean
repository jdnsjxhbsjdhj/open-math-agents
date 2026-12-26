import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [642])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [800, 4360, 4864, 6160, 6656])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [2368, 2564, 4168, 4368])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 196] [2576, 2816, 4256, 4612])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656])).mpr
  intro m hm ht
  have hparts : ([642, 800, 2368, 2564, 2576, 2816, 4168, 4256, 4360, 4368, 4612, 4864, 6160, 6656] : List Nat).all (fun m => ([642] ++ [800, 4360, 4864, 6160, 6656] ++ [2368, 2564, 4168, 4368] ++ [2576, 2816, 4256, 4612]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [642])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [800, 4360, 4864, 6160, 6656])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [2368, 2564, 4168, 4368])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 196] [2576, 2816, 4256, 4612])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
