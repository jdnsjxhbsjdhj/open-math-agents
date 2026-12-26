import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1

private def range1 : List (List Nat) := [[10, 36, 80, 640, 6184], [10, 36, 144, 320, 4292], [10, 36, 144, 320, 4656], [10, 36, 144, 320, 4768], [10, 36, 144, 576, 4178], [10, 36, 144, 768, 7424], [10, 36, 144, 2560, 5188]]
private def range2 : List (List Nat) := [[10, 20, 160, 2560, 4172], [10, 20, 160, 2560, 5186], [10, 36, 80, 640, 5378], [10, 36, 144, 576, 6192], [10, 36, 144, 768, 4740], [10, 36, 144, 768, 5138], [10, 36, 144, 768, 7184], [10, 36, 144, 2560, 4392]]
private def range3 : List (List Nat) := [[10, 20, 160, 576, 6912], [10, 36, 80, 640, 4264], [10, 36, 144, 576, 4290], [10, 36, 144, 768, 4628], [10, 36, 144, 2560, 4674], [10, 36, 144, 2560, 4768], [10, 48, 192, 768, 5408], [10, 160, 576, 1280, 4432]]
private def range4 : List (List Nat) := [[10, 20, 160, 2560, 6336], [10, 36, 144, 320, 4146], [10, 36, 144, 320, 4178], [10, 36, 144, 320, 4738], [10, 36, 144, 768, 4676], [10, 48, 192, 768, 4738]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2
def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range3
def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 6912], [10, 20, 160, 2560, 4172], [10, 20, 160, 2560, 5186], [10, 20, 160, 2560, 6336], [10, 36, 80, 640, 4264], [10, 36, 80, 640, 5378], [10, 36, 80, 640, 6184], [10, 36, 144, 320, 4146], [10, 36, 144, 320, 4178], [10, 36, 144, 320, 4292], [10, 36, 144, 320, 4656], [10, 36, 144, 320, 4738], [10, 36, 144, 320, 4768], [10, 36, 144, 576, 4178], [10, 36, 144, 576, 4290], [10, 36, 144, 576, 6192], [10, 36, 144, 768, 4628], [10, 36, 144, 768, 4676], [10, 36, 144, 768, 4740], [10, 36, 144, 768, 5138], [10, 36, 144, 768, 7184], [10, 36, 144, 768, 7424], [10, 36, 144, 2560, 4392], [10, 36, 144, 2560, 4674], [10, 36, 144, 2560, 4768], [10, 36, 144, 2560, 5188], [10, 48, 192, 768, 4738], [10, 48, 192, 768, 5408], [10, 160, 576, 1280, 4432]] : List (List Nat)).all
      (fun key => (range1 ++ range2 ++ range3 ++ range4).contains key) = true := by
    decide +kernel
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp h xs hxs)
  simp only [List.mem_append,or_assoc] at hc
  rcases hc with h1m | h2m | h3m | h4m
  · unfold H1 at h1
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h1
    exact h1 xs h1m
  · unfold H2 at h2
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h2
    exact h2 xs h2m
  · unfold H3 at h3
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h3
    exact h3 xs h3m
  · unfold H4 at h4
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec] at h4
    exact h4 xs h4m

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H2_R1
