import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa2976328375641a80384a202684a55a972856745637451941019320 (packedPaletteRows 1 0xf480),
    share 0x29a7824756a031698635a48652097465478a589734a491321012360 (packedPaletteRows 2 0x2b8013420),
    share 0x269a8124623a3487097435739853865945768a947267510120a1430 (packedPaletteRows 1 0xd420),
    share 0x5292836475836194045681652979a375487a674938a731023012450 (packedPaletteRows 3 0x56202a8105402),
    share 0x32682839140751359a466407589175a6539a7a69582894021172340 (packedPaletteRows 3 0x56202b0215402),
    share 0x1297a523a06438163a985408697a8645870986915a2754321102340 (packedPaletteRows 1 0x5c00),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x49062545a1338719293a86057862871a5a90768a954871642204310 (packedPaletteRows 0 0x0),
    share 0x3927428a3890576856379a73608761a48a0961a9532061521412570 (packedPaletteRows 0 0x0),
    share 0x7aa828667673190942a5462958a3957491458531427241023038160 (packedPaletteRows 0 0x0),
    share 0x426387456631a585a27935792a0a87427649893a274981031014650 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 4 [52, 140, 4356]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4356] tree4356 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x7968245835310389a464570985a179036a979783562a11421062340 (packedPaletteRows 1 0x5900),
    share 0x251344865932a5a7837406598a4867368a75873a261671012201340 (packedPaletteRows 0 0x0),
    share 0x98375a1a26461404756907483596279856078392756591232083140 (packedPaletteRows 0 0x0),
    share 0x724874a9613539038165560876a51809675a5983764a81242024310 (packedPaletteRows 0 0x0),
    share 0x28a9218574936375645302a878a941a9467576153a4471021302680 (packedPaletteRows 0 0x0),
    share 0x3255853966741643a794a27837893aa7046586a2495481021102630 (packedPaletteRows 0 0x0),
    share 0x342a974585486a3561860253956a7337961a2843917981024702150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 4 [52, 140, 4672]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4672] tree4672 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 1 4 [52, 140, 6160]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6160] tree6160 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 4 [52, 140, 6272]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6272] tree6272 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4356, 4672, 6160, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6272])).mp certify6272 ht
