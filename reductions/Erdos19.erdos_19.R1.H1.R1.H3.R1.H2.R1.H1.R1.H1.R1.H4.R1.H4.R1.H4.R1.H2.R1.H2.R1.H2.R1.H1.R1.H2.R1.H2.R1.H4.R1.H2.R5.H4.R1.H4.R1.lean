import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H4_R1

private def range1 : List (List Nat) := [[10, 20, 160, 320, 4140], [10, 20, 160, 320, 4290], [10, 20, 160, 576, 5384], [10, 20, 160, 2560, 5160], [10, 36, 80, 2176, 4656], [10, 36, 80, 2176, 6672], [10, 36, 144, 576, 6432], [10, 36, 144, 768, 4626], [10, 36, 144, 768, 4674], [10, 36, 144, 2560, 4676], [10, 36, 144, 2560, 5440], [10, 48, 192, 768, 4180], [10, 48, 192, 768, 4372], [10, 48, 192, 768, 5132]]
private def range2 : List (List Nat) := [[10, 20, 160, 576, 4386], [10, 20, 160, 576, 4872], [10, 36, 80, 640, 4872], [10, 36, 144, 320, 6664], [10, 36, 144, 576, 5392], [10, 36, 144, 576, 6224], [10, 36, 144, 768, 4292], [10, 36, 144, 2560, 4264], [10, 36, 640, 1280, 4146], [10, 36, 640, 1280, 6288], [10, 48, 192, 768, 4264], [10, 48, 192, 768, 5264], [40, 80, 640, 1280, 4146], [40, 80, 640, 1280, 4234]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1.H4 := by
  intro h1 h2
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1.H4
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 320, 4140], [10, 20, 160, 320, 4290], [10, 20, 160, 576, 4386], [10, 20, 160, 576, 4872], [10, 20, 160, 576, 5384], [10, 20, 160, 2560, 5160], [10, 36, 80, 640, 4872], [10, 36, 80, 2176, 4656], [10, 36, 80, 2176, 6672], [10, 36, 144, 320, 6664], [10, 36, 144, 576, 5392], [10, 36, 144, 576, 6224], [10, 36, 144, 576, 6432], [10, 36, 144, 768, 4292], [10, 36, 144, 768, 4626], [10, 36, 144, 768, 4674], [10, 36, 144, 2560, 4264], [10, 36, 144, 2560, 4676], [10, 36, 144, 2560, 5440], [10, 36, 640, 1280, 4146], [10, 36, 640, 1280, 6288], [10, 48, 192, 768, 4180], [10, 48, 192, 768, 4264], [10, 48, 192, 768, 4372], [10, 48, 192, 768, 5132], [10, 48, 192, 768, 5264], [40, 80, 640, 1280, 4146], [40, 80, 640, 1280, 4234]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H4_R1_H4_R1
