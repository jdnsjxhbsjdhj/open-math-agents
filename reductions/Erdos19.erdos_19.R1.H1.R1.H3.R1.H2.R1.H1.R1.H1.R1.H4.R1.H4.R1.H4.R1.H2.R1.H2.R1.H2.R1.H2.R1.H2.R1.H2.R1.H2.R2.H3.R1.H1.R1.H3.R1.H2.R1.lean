import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 1 4 [52, 76] [146])
def H2 : Prop := Classical.choose (cover_form_goal 1 4 [52, 76] [648, 2180, 2192, 4228, 4736, 6148, 6160, 6272])
def H3 : Prop := Classical.choose (cover_form_goal 1 4 [52, 76] [208, 644, 2688, 4226, 4232, 4240])
def H4 : Prop := Classical.choose (cover_form_goal 1 4 [52, 76] [82, 642, 656, 2128, 4114, 4176])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 1 5 [52] [76])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 1 4 [52, 76] ([146] ++ [648, 2180, 2192, 4228, 4736, 6148, 6160, 6272] ++ [208, 644, 2688, 4226, 4232, 4240] ++ [82, 642, 656, 2128, 4114, 4176])) := by
    apply (Classical.choose_spec (cover_form_goal 1 4 [52, 76] ([146] ++ [648, 2180, 2192, 4228, 4736, 6148, 6160, 6272] ++ [208, 644, 2688, 4226, 4232, 4240] ++ [82, 642, 656, 2128, 4114, 4176]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 76] [146])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 76] [648, 2180, 2192, 4228, 4736, 6148, 6160, 6272])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 76] [208, 644, 2688, 4226, 4232, 4240])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 1 4 [52, 76] [82, 642, 656, 2128, 4114, 4176])).mp h4 m h4m ht
  have certified := from_cover_form_goal 1 4 [52, 76] ([146] ++ [648, 2180, 2192, 4228, 4736, 6148, 6160, 6272] ++ [208, 644, 2688, 4226, 4232, 4240] ++ [82, 642, 656, 2128, 4114, 4176])
    [0, 0, 8, 0, 1, 1, 1, 4, 4, 4, 0, 0, 0, 0, 8, 8, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 8, 1, 1, 1, 4, 4, 4, 0, 1, 2, 2, 2, 2, 1, 0, 8, 0, 0, 0, 0, 0, 8, 8, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 8, 0, 1, 4, 2] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 1 5 [52, 76])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R1
