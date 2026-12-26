import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa215953435286723a69872810496987a967a8343756871015061320, (packedPaletteRows 5 0x158104c0215080a810b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8230219376467943486564057984a78598a0756a832955121102340, (packedPaletteRows 2 0x2b0215408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa78962539141a8029a4857219044560437854627a98851326067310 (packedPaletteRows 5 0xda00ac0856011a8053204),
    shareMany (0x5024314598a739a9a6348973037865645078862974a762121102430, (packedPaletteRows 2 0x2b0095420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a215637892187456537401979a8586579492645a8a81032023610, (packedPaletteRows 4 0x6c021d008a410d202)) [(0x429325368471a87546a36109571a8686759468945279a1032023410, (packedPaletteRows 3 0x1502164087202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x568692744239185259a883a7062a3287379a64437657a1051013420 (packedPaletteRows 2 0x1a840d408),
    share 0x2638412368a549a3976474065985a497a5739758362890121102340 (packedPaletteRows 2 0x1f020d408),
    share 0xa379418362846026a79472065985a7054a7989467a3982131103420 (packedPaletteRows 3 0x1f002b020b804),
    share 0x5498928635a73048a376a7389369a5640758a241765762121102430 (packedPaletteRows 2 0x128401404),
    share 0x785463189a72694456983504147a985693a7326785aa11012023640 (packedPaletteRows 3 0x3e04228085402),
    share 0x16a854389730139a7609238759563a540768874916a762421102430 (packedPaletteRows 2 0x2b800d410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x85379231419a90446a7809a4875745a606575786a13a81232203140 (packedPaletteRows 0 0x0),
    share 0x548a976431753013798606587791a60685396a32984a81242204310 (packedPaletteRows 0 0x0),
    share 0x32238464a4a92a58694517986576a8876503691725a981012051340 (packedPaletteRows 0 0x0),
    share 0x83524665959a336792a4750822a8719723a84128769781041014350 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4288 : Classical.choose (branch_form_goal 1 4 [52, 140, 4288]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4288] tree4288 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4288])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4288])).mp certify4288 ht
