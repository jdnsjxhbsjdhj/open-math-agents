import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 4364], [10, 20, 160, 2112, 4738], [10, 20, 160, 2112, 6184], [10, 36, 80, 640, 4370], [10, 36, 80, 640, 4880], [10, 36, 80, 640, 5384], [10, 36, 80, 2176, 4236], [10, 36, 80, 2176, 6192], [10, 36, 144, 768, 4656], [10, 36, 144, 2560, 4178], [10, 36, 144, 2560, 5252], [10, 36, 640, 1280, 4866], [10, 48, 192, 768, 4644]]
private def range2 : List (List Nat) := [[10, 20, 160, 320, 4642], [10, 20, 160, 576, 5378], [10, 20, 160, 576, 6280], [10, 20, 160, 2560, 4674], [10, 20, 160, 2560, 5440], [10, 36, 80, 640, 4146], [10, 36, 80, 2176, 6664], [10, 36, 144, 320, 4290], [10, 36, 144, 768, 4370], [10, 36, 144, 2560, 4656], [10, 36, 640, 1280, 6912], [10, 48, 192, 768, 4674], [10, 48, 192, 768, 4752], [10, 48, 192, 768, 5160], [10, 48, 640, 1280, 4236]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 320, 4642], [10, 20, 160, 576, 4364], [10, 20, 160, 576, 5378], [10, 20, 160, 576, 6280], [10, 20, 160, 2112, 4738], [10, 20, 160, 2112, 6184], [10, 20, 160, 2560, 4674], [10, 20, 160, 2560, 5440], [10, 36, 80, 640, 4146], [10, 36, 80, 640, 4370], [10, 36, 80, 640, 4880], [10, 36, 80, 640, 5384], [10, 36, 80, 2176, 4236], [10, 36, 80, 2176, 6192], [10, 36, 80, 2176, 6664], [10, 36, 144, 320, 4290], [10, 36, 144, 768, 4370], [10, 36, 144, 768, 4656], [10, 36, 144, 2560, 4178], [10, 36, 144, 2560, 4656], [10, 36, 144, 2560, 5252], [10, 36, 640, 1280, 4866], [10, 36, 640, 1280, 6912], [10, 48, 192, 768, 4644], [10, 48, 192, 768, 4674], [10, 48, 192, 768, 4752], [10, 48, 192, 768, 5160], [10, 48, 640, 1280, 4236]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H1_R1_H1_R1
