import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H1_R1

def H1 : Prop := Classical.choose (cover_goal 4 [44, 176] [196, 200, 578, 770, 800, 832, 2320, 2564, 2816])
def H2 : Prop := Classical.choose (cover_goal 4 [44, 176] [194, 322, 584, 704, 784, 2068, 2240, 2576, 2592])
def H3 : Prop := Classical.choose (cover_goal 4 [44, 176] [336, 580, 644, 648, 772, 2128, 2180, 2368, 2688])
def H4 : Prop := Classical.choose (cover_goal 4 [44, 176] [324, 328, 592, 642, 776, 2116, 2308, 2336, 2624])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 5 [44] [176])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_goal 4 [44, 176] ([196, 200, 578, 770, 800, 832, 2320, 2564, 2816] ++ [194, 322, 584, 704, 784, 2068, 2240, 2576, 2592] ++ [336, 580, 644, 648, 772, 2128, 2180, 2368, 2688] ++ [324, 328, 592, 642, 776, 2116, 2308, 2336, 2624])) := by
    apply (Classical.choose_spec (cover_goal 4 [44, 176] ([196, 200, 578, 770, 800, 832, 2320, 2564, 2816] ++ [194, 322, 584, 704, 784, 2068, 2240, 2576, 2592] ++ [336, 580, 644, 648, 772, 2128, 2180, 2368, 2688] ++ [324, 328, 592, 642, 776, 2116, 2308, 2336, 2624]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_goal 4 [44, 176] [196, 200, 578, 770, 800, 832, 2320, 2564, 2816])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 176] [194, 322, 584, 704, 784, 2068, 2240, 2576, 2592])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 176] [336, 580, 644, 648, 772, 2128, 2180, 2368, 2688])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_goal 4 [44, 176] [324, 328, 592, 642, 776, 2116, 2308, 2336, 2624])).mp h4 m h4m ht
  have certified := from_cover_goal 4 [44, 176] ([196, 200, 578, 770, 800, 832, 2320, 2564, 2816] ++ [194, 322, 584, 704, 784, 2068, 2240, 2576, 2592] ++ [336, 580, 644, 648, 772, 2128, 2180, 2368, 2688] ++ [324, 328, 592, 642, 776, 2116, 2308, 2336, 2624])
    [0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_goal 5 [44, 176])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H3_R1_H1_R1
