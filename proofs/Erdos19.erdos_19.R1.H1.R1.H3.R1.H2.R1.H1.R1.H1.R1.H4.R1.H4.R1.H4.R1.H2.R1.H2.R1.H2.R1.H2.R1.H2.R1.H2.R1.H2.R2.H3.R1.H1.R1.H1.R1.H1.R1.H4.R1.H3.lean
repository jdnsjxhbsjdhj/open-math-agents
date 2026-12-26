import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x315679258a9823a5672843a4871202748963a7537464a0115601320 (packedPaletteRows 1 0x13810),
    share 0x317097262845498a74a6857a49506541856a3056a32982191012370 (packedPaletteRows 2 0xf1015810),
    share 0x41958a23270835a096287a6418224796a58647635479a0113361520 (packedPaletteRows 1 0x9880),
    share 0x382519379140438a5a6867094324a7868a407172a98962125507130 (packedPaletteRows 2 0x172015804),
    share 0xa36421575499a72923682190836362a567849353647580115701420 (packedPaletteRows 4 0x4c8056202b0215804),
    share 0x35452906a7128656a2789847320215a949768a647358a0131314620 (packedPaletteRows 1 0xf840),
    share 0x21a6387396542a098542a9702584279173a48957436580161617320 (packedPaletteRows 1 0x7804),
    share 0x31765740452a825395692879861309a3849806496754621140a1230 (packedPaletteRows 0 0x0),
    share 0x3139476865a458702798246539a5298107a4594a768682131013420 (packedPaletteRows 0 0x0),
    share 0x9435276365a64307a594a527098681a507384a18794481221012350 (packedPaletteRows 0 0x0),
    share 0x6130537955428969a6483682a0774a21875960784a9482131013520 (packedPaletteRows 0 0x0),
    share 0xa2350740596843a398460a46981579828537606a375681212125340 (packedPaletteRows 0 0x0),
    share 0x3a8410a263594274593876850316387a54a7907648a821212056430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 4 [52, 140, 4610]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4610] tree4610 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4610])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4610])).mp certify4610 ht
