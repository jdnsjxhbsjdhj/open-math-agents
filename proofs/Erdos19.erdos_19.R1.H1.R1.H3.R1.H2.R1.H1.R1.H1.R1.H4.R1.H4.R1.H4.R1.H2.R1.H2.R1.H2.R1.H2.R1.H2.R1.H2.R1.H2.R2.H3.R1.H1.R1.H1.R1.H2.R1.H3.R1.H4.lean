import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x49a725486422583017193a632180aa7869869736547395134076520 (packedPaletteRows 2 0x269013410),
    share 0x306a7897823594631498a6623045776a85a42057489942191102830 (packedPaletteRows 1 0x15404),
    share 0x9a247592a78460521582a98643a73a8965970846537830141167520 (packedPaletteRows 2 0xe8115404),
    share 0x352549661730869a4178764a8024a83789340187a539a2125053160 (packedPaletteRows 2 0x1f020b408),
    share 0x6425379976aa5237a6828402519293a759876134567380143104620 (packedPaletteRows 1 0x15420),
    share 0x76a230869218465a239884397209752a4857a946735390131147620 (packedPaletteRows 2 0x1a840b404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x314678978a2a50123823a60a483595976870566a947942141507230 (packedPaletteRows 0 0x0),
    share 0xa29536436725480194387a0384784692679a53578a6781212106540 (packedPaletteRows 0 0x0),
    share 0x8752354490a4605a978604296876189a956073a1793761221312540 (packedPaletteRows 0 0x0),
    share 0x07523419668145a45398952a6303a78984607339478a61221802450 (packedPaletteRows 0 0x0),
    share 0x423a5863204197539814950467a78a9257608353981a81212706340 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4354 : Classical.choose (branch_form_goal 1 4 [52, 140, 4354]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4354] tree4354 (by decide +kernel)

private def tree4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x30541a36a8752467343a65791584078986904a69283981212201650 (packedPaletteRows 3 0x56201f0207804),
    share 0x2347365768a9803756a9845198a02564914647123a68a0127291350 (packedPaletteRows 2 0x170207420),
    share 0x2319a68437a970326a54984971a4657581346a74582560126201390 (packedPaletteRows 3 0x1d08228087402),
    share 0x3526a73648901a58239a78921044a7896403417639a971215056320 (packedPaletteRows 3 0x2f002a880b402),
    share 0x35842094618a34596387297160845661a739a9653247501252a1380 (packedPaletteRows 1 0x11c00),
    share 0x67398a27451036a8649395280675643a9748285319aa40121152360 (packedPaletteRows 2 0x1e840f402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x85696434a71a83012364a804a8759954075671a8653931232207140 (packedPaletteRows 0 0x0),
    share 0x063459a42388970167594aa78544659a257368237a9a71216102340 (packedPaletteRows 0 0x0),
    share 0x0953a46671234854895a782a930a8785603a3517496941291706520 (packedPaletteRows 0 0x0),
    share 0xa895a985687031434a59563047964509716a417382a741232206150 (packedPaletteRows 0 0x0),
    share 0x043157659527684a347895a863087987904346392a1381212201450 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4360 : Classical.choose (branch_form_goal 1 4 [52, 140, 4360]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4360] tree4360 (by decide +kernel)

private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 1 4 [52, 140, 6400]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6400] tree6400 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4354, 4360, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4354])).mp certify4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4360])).mp certify4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6400])).mp certify6400 ht
