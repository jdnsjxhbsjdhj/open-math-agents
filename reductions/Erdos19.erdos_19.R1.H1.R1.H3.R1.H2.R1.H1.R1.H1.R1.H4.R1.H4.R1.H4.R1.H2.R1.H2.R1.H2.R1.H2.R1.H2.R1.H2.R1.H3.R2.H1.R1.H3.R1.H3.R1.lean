import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H3_R1

def H1 : Prop := Classical.choose (cover_goal 4 [44, 642] [776, 1296, 2068, 2116, 2240, 2368, 2816, 3328])
def H2 : Prop := Classical.choose (cover_goal 4 [44, 642] [772, 1312, 2096, 2128, 2192])
def H3 : Prop := Classical.choose (cover_goal 4 [44, 642] [784, 1282, 1284, 1288, 2180, 2320])
def H4 : Prop := Classical.choose (cover_goal 4 [44, 642] [800, 832, 1344, 2208, 2308, 2336])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [44] [642])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [44, 642] ([776, 1296, 2068, 2116, 2240, 2368, 2816, 3328] ++ [772, 1312, 2096, 2128, 2192] ++ [784, 1282, 1284, 1288, 2180, 2320] ++ [800, 832, 1344, 2208, 2308, 2336])) := by
    apply (Classical.choose_spec (cover_goal 4 [44, 642] ([776, 1296, 2068, 2116, 2240, 2368, 2816, 3328] ++ [772, 1312, 2096, 2128, 2192] ++ [784, 1282, 1284, 1288, 2180, 2320] ++ [800, 832, 1344, 2208, 2308, 2336]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [44, 642] [776, 1296, 2068, 2116, 2240, 2368, 2816, 3328])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 642] [772, 1312, 2096, 2128, 2192])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 642] [784, 1282, 1284, 1288, 2180, 2320])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 642] [800, 832, 1344, 2208, 2308, 2336])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [44, 642] ([776, 1296, 2068, 2116, 2240, 2368, 2816, 3328] ++ [772, 1312, 2096, 2128, 2192] ++ [784, 1282, 1284, 1288, 2180, 2320] ++ [800, 832, 1344, 2208, 2308, 2336])
    [0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [44, 642])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H3_R1
