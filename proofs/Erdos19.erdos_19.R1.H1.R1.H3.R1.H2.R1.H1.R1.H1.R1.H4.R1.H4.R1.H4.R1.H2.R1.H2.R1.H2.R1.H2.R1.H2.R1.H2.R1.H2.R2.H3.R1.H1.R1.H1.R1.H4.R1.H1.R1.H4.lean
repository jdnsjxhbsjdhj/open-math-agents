import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x304915a7a9858279474667158304863a826043a7264961219301250 (packedPaletteRows 2 0x2b100b840),
    share 0x83976597261638a404650a247899a8255107473a915a42143032680 (packedPaletteRows 1 0x7408),
    share 0x351978a743802946576a684039164a8603974a75682951225203710 (packedPaletteRows 3 0x56042b0095402),
    share 0xa35627394177801a24561865929a8587a9565689a43690132203710 (packedPaletteRows 2 0xf8009880),
    share 0x71915492453268a7495307689936a7468a758a52641680312201430 (packedPaletteRows 3 0x3e202b0215402),
    share 0x6831563212498a745678a6950974264907853597814570132243160 (packedPaletteRows 3 0x56012a8211408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x493432896358a506467a08a942168a930657572a896a72113102540 (packedPaletteRows 0 0x0),
    share 0x6534716a9788a32404568704949a8506a197729516a921223031640 (packedPaletteRows 0 0x0),
    share 0x0a9874679326098546a397854385178673a242a3156641241103290 (packedPaletteRows 0 0x0),
    share 0x92043418386375a5a737a5690a78916509725128694791241604230 (packedPaletteRows 0 0x0),
    share 0x5a56469150286a3938780934543a878470913481a92931226204150 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4384 : Classical.choose (branch_form_goal 1 4 [52, 140, 4384]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4384] tree4384 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 1 4 [52, 140, 6208]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6208] tree6208 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4384, 6208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4384])).mp certify4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6208])).mp certify6208 ht
