import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H1_R1

private def range1 : List (List Nat) := [[10, 20, 160, 320, 4296], [10, 20, 160, 2560, 4296], [10, 20, 160, 2560, 5132], [10, 36, 144, 576, 6184], [10, 36, 144, 576, 6784], [10, 36, 144, 768, 5440], [10, 36, 144, 2560, 4180], [10, 36, 144, 2560, 4370], [10, 36, 144, 2560, 4740], [10, 36, 640, 1280, 4178], [10, 36, 640, 1280, 6224], [10, 48, 192, 768, 4258], [10, 48, 192, 768, 5256], [10, 48, 640, 1280, 4264]]
private def range2 : List (List Nat) := [[10, 20, 160, 576, 4418], [10, 20, 160, 576, 5408], [10, 20, 160, 576, 6464], [10, 20, 160, 2112, 6664], [10, 36, 80, 640, 4242], [10, 36, 80, 640, 4392], [10, 36, 144, 320, 4744], [10, 36, 144, 576, 4292], [10, 36, 144, 768, 6216], [10, 36, 144, 2560, 4420], [10, 48, 192, 768, 4386], [10, 48, 192, 768, 4388], [10, 48, 640, 1280, 4290], [40, 80, 640, 1280, 4272]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 320, 4296], [10, 20, 160, 576, 4418], [10, 20, 160, 576, 5408], [10, 20, 160, 576, 6464], [10, 20, 160, 2112, 6664], [10, 20, 160, 2560, 4296], [10, 20, 160, 2560, 5132], [10, 36, 80, 640, 4242], [10, 36, 80, 640, 4392], [10, 36, 144, 320, 4744], [10, 36, 144, 576, 4292], [10, 36, 144, 576, 6184], [10, 36, 144, 576, 6784], [10, 36, 144, 768, 5440], [10, 36, 144, 768, 6216], [10, 36, 144, 2560, 4180], [10, 36, 144, 2560, 4370], [10, 36, 144, 2560, 4420], [10, 36, 144, 2560, 4740], [10, 36, 640, 1280, 4178], [10, 36, 640, 1280, 6224], [10, 48, 192, 768, 4258], [10, 48, 192, 768, 4386], [10, 48, 192, 768, 4388], [10, 48, 192, 768, 5256], [10, 48, 640, 1280, 4264], [10, 48, 640, 1280, 4290], [40, 80, 640, 1280, 4272]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H1_R1
