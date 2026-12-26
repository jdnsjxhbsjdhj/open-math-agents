import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x871039231a654a69424a783405678248a559a786597593112201340, (packedPaletteRows 5 0xfc006c403d02262413108)) [(0x93a418217254970346a9638460578658a938a675932765112201340, (packedPaletteRows 4 0x8c8024881241150a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5633982714a187a095a85378065945460647a39a438711221206350, (packedPaletteRows 5 0x13a004c4035202220890a0)) [(0x348927924a138570646a38946a57956a56073a95163871221102340, (packedPaletteRows 5 0x158804a10050126408f120)), (0x6710532a14a39948659537686a47084983065797823572112201340, (packedPaletteRows 3 0x26202aa0090a0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5613a078165443729046529568a7a8259427a839476a92113031450, (packedPaletteRows 5 0x115006a0435010e4101104)) [(0x53a819712645432980645257086683a7087a659647aa92113031420, (packedPaletteRows 5 0xf9004c203d01262113104)), (0xa31798621896538a076542549066a2540578a943752972113031860, (packedPaletteRows 3 0x26010e810f208))] [exclude, exclude, color 0x97a21817456283045636a089698a70734962937aa643112021480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa510642717a434988935640568768795956a3038a56782112201340, (packedPaletteRows 5 0x1380439102448122107104)) [(0x63a21951337428548496545608742a8659687a97a63a80112021340, (packedPaletteRows 4 0x3a101d0126210f104)), (0x8a1047241a635893938643065876579a479a8075a94562112201430, (packedPaletteRows 2 0xe840f120))] [exclude, exclude, exclude, color 0xa515984193a6843369a4406587497253a797365a6702112201340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x631983717a450286494a396450687a948590a36723a855112201340 (packedPaletteRows 2 0x1f1005840),
    shareMany (0x3075256896a48137a5649188907265647483902a379492115102360, (packedPaletteRows 3 0x1e202b0095480)) [(0x4015359779a08246a398a25759610645a63807713696a1224241350, (packedPaletteRows 3 0x1e80230807404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a1397628421937850546645a914368a0297468a9746a1253032710, (packedPaletteRows 5 0x11880aa403d102a808f204)) [(0x5963a25784214379604568a40956384a0782a116978791253032140, (packedPaletteRows 3 0x5680268113404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x601349a1428659839374584a5707698483506775396572112201340, (packedPaletteRows 2 0x2b1015804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x68184231a964354072795a34075862a68935687395a5a9112201340 (packedPaletteRows 1 0x11420),
    share 0x573a689334858247a6458299145a0645a10973a6179961226201380 (packedPaletteRows 4 0x7e002e011e8401404),
    share 0x49623726751a6307a85468a0145a45810a845978934891223302760 (packedPaletteRows 3 0x2e20269013408),
    share 0x781a6491053896344a3563560783298798457074a95a62112021430 (packedPaletteRows 2 0x171011420),
    share 0xa414628197853092795a43065872a7360859746845a963112201430 (packedPaletteRows 3 0x2e102b008b404),
    share 0x7341912a74529346485636a8790659288306576735a950112281340 (packedPaletteRows 2 0x2b1011804),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x72983a92643a0316455a4176475084536965078179aa51223082140 (packedPaletteRows 0 0x0),
    share 0x5a6208237394456837a954897034315989674018a67971221012650 (packedPaletteRows 0 0x0),
    share 0x4a023627535839a47854a368570896179704867a981651221102430 (packedPaletteRows 0 0x0),
    share 0x46822a7a34350961a56393805676739a07a58497458981221102430 (packedPaletteRows 0 0x0),
    share 0x635913742805728a4a975895034356298247a38a4969a1216061750 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4114 : Classical.choose (branch_form_goal 1 4 [52, 140, 4114]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4114] tree4114 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4114])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4114])).mp certify4114 ht
