import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1

/-! Split the normalized inside-star prefixes into smaller checked ranges. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H2_R1

private def range1 : List (List Nat) := [[10, 20, 160, 2112, 4642], [10, 36, 144, 320, 6672], [10, 36, 144, 576, 4868], [10, 36, 144, 768, 4146], [10, 36, 144, 768, 4744], [10, 48, 192, 768, 5192], [10, 160, 576, 1280, 4424]]
private def range2 : List (List Nat) := [[10, 36, 80, 640, 4372], [10, 36, 80, 640, 4866], [10, 36, 144, 576, 4236], [10, 36, 144, 576, 4372], [10, 36, 144, 2560, 5192], [10, 48, 192, 768, 5440], [10, 160, 576, 1280, 4420]]
private def range3 : List (List Nat) := [[10, 20, 160, 320, 6336], [10, 20, 160, 576, 6184], [10, 36, 80, 2176, 4272], [10, 36, 144, 576, 4264], [10, 36, 144, 576, 4744], [10, 36, 144, 768, 5312], [10, 36, 144, 2560, 4432]]
private def range4 : List (List Nat) := [[10, 20, 160, 2112, 4172], [10, 20, 160, 2112, 6688], [10, 36, 80, 2176, 4626], [10, 36, 144, 576, 4896], [10, 36, 144, 576, 6464], [10, 48, 192, 768, 4178], [10, 48, 192, 768, 4680]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range2
def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range3
def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec range4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1.H2
  try rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5.range_spec]
  intro xs hxs
  have h : ([[10, 20, 160, 320, 6336], [10, 20, 160, 576, 6184], [10, 20, 160, 2112, 4172], [10, 20, 160, 2112, 4642], [10, 20, 160, 2112, 6688], [10, 36, 80, 640, 4372], [10, 36, 80, 640, 4866], [10, 36, 80, 2176, 4272], [10, 36, 80, 2176, 4626], [10, 36, 144, 320, 6672], [10, 36, 144, 576, 4236], [10, 36, 144, 576, 4264], [10, 36, 144, 576, 4372], [10, 36, 144, 576, 4744], [10, 36, 144, 576, 4868], [10, 36, 144, 576, 4896], [10, 36, 144, 576, 6464], [10, 36, 144, 768, 4146], [10, 36, 144, 768, 4744], [10, 36, 144, 768, 5312], [10, 36, 144, 2560, 4432], [10, 36, 144, 2560, 5192], [10, 48, 192, 768, 4178], [10, 48, 192, 768, 4680], [10, 48, 192, 768, 5192], [10, 48, 192, 768, 5440], [10, 160, 576, 1280, 4420], [10, 160, 576, 1280, 4424]] : List (List Nat)).all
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

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R5_H2_R1_H2_R1
