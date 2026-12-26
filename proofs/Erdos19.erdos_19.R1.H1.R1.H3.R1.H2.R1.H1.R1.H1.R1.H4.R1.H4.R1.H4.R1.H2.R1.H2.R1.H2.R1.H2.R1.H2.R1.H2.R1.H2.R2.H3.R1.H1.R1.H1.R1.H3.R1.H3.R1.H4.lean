import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x58369279875425a6026934193286a2817418a9456373a1035017420 (packedPaletteRows 3 0x3e01228415408),
    share 0x68152a12943a43987398453578697a3286507269a515a4012061430 (packedPaletteRows 3 0xf00228111402),
    share 0x45932a77a3031084997a858246746567895a2153869851021612340 (packedPaletteRows 2 0x13100d804),
    share 0x2671a9553a8084237862520699572a84067531a4967764113301420 (packedPaletteRows 2 0x2a900d408),
    share 0x64153983984234a9a3768697585a27740658271659a570112201430 (packedPaletteRows 3 0x5601128409402),
    share 0x531a3766a02459869783860739532774085628149a5874112201430 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x79283243a4684109745a197a985587a3057696185a2a51623302140 (packedPaletteRows 0 0x0),
    share 0x8a727346549056749a1882039356a40973282689a31941516102750 (packedPaletteRows 0 0x0),
    share 0x840893265930a4765784a24864a3183796a52796315561721102980 (packedPaletteRows 0 0x0),
    share 0x32492a568531067475836a3987893a870654657a492981021412530 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4368 : Classical.choose (branch_form_goal 1 4 [52, 140, 4368]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4368] tree4368 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x548736597a1860423a9385215798a64593a737a14964a1024201350 (packedPaletteRows 2 0x1b0805810),
    share 0x51a92a12743642839a3586365873926a65707694a51890412701430 (packedPaletteRows 1 0xb880),
    share 0x7945a31a25841a627546836a9403497857892876951961012203540 (packedPaletteRows 1 0xf810),
    share 0x2633752510986139874a64750898a497938a198a752754021162340 (packedPaletteRows 1 0x15810),
    share 0x6317513a2290a43854a754870969752876953a68571a84012961340 (packedPaletteRows 1 0x5840),
    share 0x591277a342340a647695046859795a4870656a53291a61312201340 (packedPaletteRows 1 0x11880),
    share 0x24693a40931a5921771a85570866752886505897234821342064310 (packedPaletteRows 0 0x0),
    share 0x32aa875594657087a46325039a68913476494192738931021812750 (packedPaletteRows 0 0x0),
    share 0x2a4a958677809358756495432863961a6374682431a531021102790 (packedPaletteRows 0 0x0),
    share 0x634a6467502875175a4895283068197a79043418a97581231023460 (packedPaletteRows 0 0x0),
    share 0x6724864a9430752384a7856391aa9516753927163849810822017a0 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 4 [52, 140, 4612]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4612] tree4612 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5211a830748425a743635709826a79a895608a49571793912021430 (packedPaletteRows 1 0xd810),
    share 0x67a58601342a9155468915370327989386a7a927864750142423610 (packedPaletteRows 1 0x5840),
    share 0x3925351792a178056464301899a846486a758259647760132423510 (packedPaletteRows 1 0x15840),
    share 0x4a8092a945637921884a861570473986675057362a9612113035240 (packedPaletteRows 0 0x0),
    share 0x8587a16432762093a456a0487374950695289618542541213301670 (packedPaletteRows 0 0x0),
    share 0x0a56927a8398a474567250346368a557938097415288412211039a0 (packedPaletteRows 0 0x0),
    share 0x45332847554a60239806291a8a18576791a386a7394981245061320 (packedPaletteRows 0 0x0),
    share 0x0482573645a9138a9565308924597689134038a6174921227704150 (packedPaletteRows 0 0x0),
    share 0x3825197853a249076375360a84a9370897a6a487251591214041230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 4 [52, 140, 4640]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4640] tree4640 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4368, 4612, 4640])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4368])).mp certify4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4640])).mp certify4640 ht
