import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H4_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H4_R1_H3_R1

def H1 : Prop := Classical.choose (cover_goal 4 [44, 84] [146, 644, 704, 2240])
def H2 : Prop := Classical.choose (cover_goal 4 [44, 84] [162, 648, 672, 2096])
def H3 : Prop := Classical.choose (cover_goal 4 [44, 84] [176, 642, 656, 2192])
def H4 : Prop := Classical.choose (cover_goal 4 [44, 84] [194, 200, 2180, 2208, 2688])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [44] [84])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [44, 84] ([146, 644, 704, 2240] ++ [162, 648, 672, 2096] ++ [176, 642, 656, 2192] ++ [194, 200, 2180, 2208, 2688])) := by
    apply (Classical.choose_spec (cover_goal 4 [44, 84] ([146, 644, 704, 2240] ++ [162, 648, 672, 2096] ++ [176, 642, 656, 2192] ++ [194, 200, 2180, 2208, 2688]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [44, 84] [146, 644, 704, 2240])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 84] [162, 648, 672, 2096])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 84] [176, 642, 656, 2192])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 84] [194, 200, 2180, 2208, 2688])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [44, 84] ([146, 644, 704, 2240] ++ [162, 648, 672, 2096] ++ [176, 642, 656, 2192] ++ [194, 200, 2180, 2208, 2688])
    [0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 0, 4, 8, 8, 8, 8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [44, 84])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H4_R1_H3_R1
