import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1

private def range1 : List (List Nat) := [[10, 36, 80, 640, 6416], [10, 36, 80, 640, 6912], [10, 36, 144, 576, 4866], [10, 36, 144, 768, 5186], [10, 36, 144, 768, 5384], [10, 36, 144, 2560, 4424], [10, 36, 144, 2560, 4648], [10, 36, 144, 2560, 5200], [10, 36, 144, 2560, 5380], [10, 48, 192, 768, 4172], [10, 48, 192, 768, 4242], [10, 48, 192, 768, 4392], [10, 48, 640, 1280, 4244], [10, 160, 576, 1280, 4292]]
private def range2 : List (List Nat) := [[10, 20, 160, 2560, 4418], [10, 20, 160, 2560, 7200], [10, 36, 80, 640, 5392], [10, 36, 144, 320, 4620], [10, 36, 144, 320, 6224], [10, 36, 144, 768, 4738], [10, 36, 144, 768, 7232], [10, 36, 144, 2560, 4292], [10, 36, 144, 2560, 4400], [10, 36, 640, 1280, 4272], [10, 36, 640, 1280, 4872], [10, 48, 192, 768, 4236], [10, 48, 192, 768, 5378], [10, 160, 576, 1280, 4304], [10, 160, 576, 1280, 4418]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H3 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H3
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 2560, 4418], [10, 20, 160, 2560, 7200], [10, 36, 80, 640, 5392], [10, 36, 80, 640, 6416], [10, 36, 80, 640, 6912], [10, 36, 144, 320, 4620], [10, 36, 144, 320, 6224], [10, 36, 144, 576, 4866], [10, 36, 144, 768, 4738], [10, 36, 144, 768, 5186], [10, 36, 144, 768, 5384], [10, 36, 144, 768, 7232], [10, 36, 144, 2560, 4292], [10, 36, 144, 2560, 4400], [10, 36, 144, 2560, 4424], [10, 36, 144, 2560, 4648], [10, 36, 144, 2560, 5200], [10, 36, 144, 2560, 5380], [10, 36, 640, 1280, 4272], [10, 36, 640, 1280, 4872], [10, 48, 192, 768, 4172], [10, 48, 192, 768, 4236], [10, 48, 192, 768, 4242], [10, 48, 192, 768, 4392], [10, 48, 192, 768, 5378], [10, 48, 640, 1280, 4244], [10, 160, 576, 1280, 4292], [10, 160, 576, 1280, 4304], [10, 160, 576, 1280, 4418]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H3_R1
