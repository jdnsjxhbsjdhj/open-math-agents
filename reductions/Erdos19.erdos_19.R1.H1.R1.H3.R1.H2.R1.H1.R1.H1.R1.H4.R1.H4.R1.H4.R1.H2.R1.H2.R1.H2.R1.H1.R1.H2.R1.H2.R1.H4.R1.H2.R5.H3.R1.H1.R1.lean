import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H1_R1

private def range1 : List (List Nat) := [[10, 20, 160, 576, 4296], [10, 20, 160, 2112, 4928], [10, 36, 144, 320, 4258], [10, 36, 144, 576, 4432], [10, 36, 144, 576, 6912], [10, 36, 144, 768, 4648], [10, 36, 144, 2560, 4146], [10, 36, 144, 2560, 4628], [10, 36, 144, 2560, 4928], [10, 36, 640, 1280, 6192], [10, 48, 192, 768, 4432], [10, 48, 192, 768, 5186], [10, 48, 192, 768, 5392], [40, 144, 576, 1280, 4290]]
private def range2 : List (List Nat) := [[10, 20, 160, 2560, 4648], [10, 20, 160, 2560, 6464], [10, 36, 80, 2176, 4744], [10, 36, 80, 2176, 6184], [10, 36, 144, 320, 4626], [10, 36, 144, 320, 4740], [10, 36, 144, 576, 4872], [10, 36, 144, 768, 4372], [10, 36, 144, 2560, 4620], [10, 36, 144, 2560, 5312], [10, 48, 192, 768, 4244], [10, 48, 192, 768, 5140], [10, 48, 192, 768, 5380], [10, 48, 640, 1280, 4242]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H1
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 4296], [10, 20, 160, 2112, 4928], [10, 20, 160, 2560, 4648], [10, 20, 160, 2560, 6464], [10, 36, 80, 2176, 4744], [10, 36, 80, 2176, 6184], [10, 36, 144, 320, 4258], [10, 36, 144, 320, 4626], [10, 36, 144, 320, 4740], [10, 36, 144, 576, 4432], [10, 36, 144, 576, 4872], [10, 36, 144, 576, 6912], [10, 36, 144, 768, 4372], [10, 36, 144, 768, 4648], [10, 36, 144, 2560, 4146], [10, 36, 144, 2560, 4620], [10, 36, 144, 2560, 4628], [10, 36, 144, 2560, 4928], [10, 36, 144, 2560, 5312], [10, 36, 640, 1280, 6192], [10, 48, 192, 768, 4244], [10, 48, 192, 768, 4432], [10, 48, 192, 768, 5140], [10, 48, 192, 768, 5186], [10, 48, 192, 768, 5380], [10, 48, 192, 768, 5392], [10, 48, 640, 1280, 4242], [40, 144, 576, 1280, 4290]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H1_R1
