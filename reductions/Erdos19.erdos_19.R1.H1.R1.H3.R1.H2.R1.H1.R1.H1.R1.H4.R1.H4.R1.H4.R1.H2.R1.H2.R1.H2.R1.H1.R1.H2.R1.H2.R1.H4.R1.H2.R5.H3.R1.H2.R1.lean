import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H2_R1

private def range1 : List (List Nat) := [[10, 20, 160, 2560, 4140], [10, 20, 160, 2560, 6184], [10, 36, 144, 768, 7200], [10, 36, 144, 2560, 4418], [10, 48, 640, 1280, 4292], [10, 160, 576, 1280, 4896], [40, 144, 576, 1280, 4178]]
private def range2 : List (List Nat) := [[10, 20, 160, 576, 4866], [10, 20, 160, 2112, 4800], [10, 20, 160, 2560, 6216], [10, 36, 80, 2176, 4264], [10, 36, 144, 576, 4370], [10, 36, 144, 2560, 4290], [10, 36, 144, 2560, 5140]]
private def range3 : List (List Nat) := [[10, 36, 144, 576, 4364], [10, 36, 144, 576, 4400], [10, 36, 144, 576, 6280], [10, 36, 144, 768, 4364], [10, 36, 144, 768, 6184], [10, 36, 144, 768, 6784], [10, 36, 640, 1280, 4264], [10, 48, 192, 768, 5138]]
private def range4 : List (List Nat) := [[10, 20, 160, 2560, 7176], [10, 36, 80, 2176, 4244], [10, 36, 144, 576, 4392], [10, 36, 144, 768, 5250], [10, 36, 144, 768, 5392], [10, 36, 144, 2560, 4364], [10, 48, 192, 768, 4688]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2
def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range3
def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 576, 4866], [10, 20, 160, 2112, 4800], [10, 20, 160, 2560, 4140], [10, 20, 160, 2560, 6184], [10, 20, 160, 2560, 6216], [10, 20, 160, 2560, 7176], [10, 36, 80, 2176, 4244], [10, 36, 80, 2176, 4264], [10, 36, 144, 576, 4364], [10, 36, 144, 576, 4370], [10, 36, 144, 576, 4392], [10, 36, 144, 576, 4400], [10, 36, 144, 576, 6280], [10, 36, 144, 768, 4364], [10, 36, 144, 768, 5250], [10, 36, 144, 768, 5392], [10, 36, 144, 768, 6184], [10, 36, 144, 768, 6784], [10, 36, 144, 768, 7200], [10, 36, 144, 2560, 4290], [10, 36, 144, 2560, 4364], [10, 36, 144, 2560, 4418], [10, 36, 144, 2560, 5140], [10, 36, 640, 1280, 4264], [10, 48, 192, 768, 4688], [10, 48, 192, 768, 5138], [10, 48, 640, 1280, 4292], [10, 160, 576, 1280, 4896], [40, 144, 576, 1280, 4178]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H3_R1_H2_R1
