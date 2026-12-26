import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 4738], [10, 20, 160, 576, 7424], [10, 20, 160, 2560, 4642], [10, 20, 160, 2560, 5192], [10, 20, 160, 2560, 7232], [10, 36, 80, 2176, 4392], [10, 36, 144, 320, 6192], [10, 36, 144, 576, 4420], [10, 36, 144, 768, 4178], [10, 36, 640, 1280, 4242], [10, 36, 640, 1280, 4304], [10, 36, 640, 1280, 6184], [10, 48, 192, 768, 5154], [10, 48, 640, 1280, 4260], [10, 160, 576, 1280, 4146]]
private def range2 : List (List Nat) := [[10, 20, 160, 320, 6688], [10, 36, 80, 640, 6408], [10, 36, 80, 2176, 4364], [10, 36, 80, 2176, 4872], [10, 36, 144, 320, 6280], [10, 36, 144, 768, 4172], [10, 36, 144, 768, 4290], [10, 36, 144, 768, 4800], [10, 36, 144, 768, 5280], [10, 36, 144, 2560, 4642], [10, 48, 192, 768, 4768], [10, 48, 192, 768, 5250], [10, 48, 640, 1280, 4172], [10, 160, 576, 1280, 4148]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H4 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H4
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 320, 6688], [10, 20, 160, 576, 4738], [10, 20, 160, 576, 7424], [10, 20, 160, 2560, 4642], [10, 20, 160, 2560, 5192], [10, 20, 160, 2560, 7232], [10, 36, 80, 640, 6408], [10, 36, 80, 2176, 4364], [10, 36, 80, 2176, 4392], [10, 36, 80, 2176, 4872], [10, 36, 144, 320, 6192], [10, 36, 144, 320, 6280], [10, 36, 144, 576, 4420], [10, 36, 144, 768, 4172], [10, 36, 144, 768, 4178], [10, 36, 144, 768, 4290], [10, 36, 144, 768, 4800], [10, 36, 144, 768, 5280], [10, 36, 144, 2560, 4642], [10, 36, 640, 1280, 4242], [10, 36, 640, 1280, 4304], [10, 36, 640, 1280, 6184], [10, 48, 192, 768, 4768], [10, 48, 192, 768, 5154], [10, 48, 192, 768, 5250], [10, 48, 640, 1280, 4172], [10, 48, 640, 1280, 4260], [10, 160, 576, 1280, 4146], [10, 160, 576, 1280, 4148]] : List (List Nat)).all
      (fun key => (range1 ++ range2).contains key) = true := by
    decide +kernel
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp h xs hxs)
  simp only [List.mem_append,or_assoc] at hc
  rcases hc with h1m | h2m
  · unfold H1 at h1
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h1
    exact h1 xs h1m
  · unfold H2 at h2
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h2
    exact h2 xs h2m

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H4_R1
