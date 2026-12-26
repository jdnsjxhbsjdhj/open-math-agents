import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x621824931789476509a375059486a4767365085a2975831210a2340, (packedPaletteRows 5 0x15804aa101504224409120)) [(0x39a82017945651738a2487673a5044564861a083492791239026150, (packedPaletteRows 3 0x360422420b110))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3714a0528837483955967a952a045687694a2a13967a66121012350, (packedPaletteRows 6 0xf009342049104c81124041104)) [(0x431270873a56689a4a945352867654834a906a12834799121012350, (packedPaletteRows 2 0xb400b120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a93148325462650857a83296078a906745961879455a2131013420, (packedPaletteRows 7 0x4f00132015410aa025500a64207202)) [(0x3419269a387a62459987a73685087284650775146895a2131013420, (packedPaletteRows 2 0x264081104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3510642a79628753a487536a0178994885a96048563921212301570, (packedPaletteRows 4 0x7c4056040f0095404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238719286793362a05a93894765a8456a54781a7492a50121014360, (packedPaletteRows 4 0x6c4026040e804f220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a2714388594783a646957952a445638769091a23575a0121012340, (packedPaletteRows 4 0x2e001e012a8415404)) [(0xa263173893844975a659479a25845685769051a2637780121012340, (packedPaletteRows 5 0x5c00ac0224a00e4407204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa065748972311a67854695136409a36370a93482957491252203810, (packedPaletteRows 4 0xac405604230091202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x3515093a72644a6784872a682950398487436078394961251015720 (packedPaletteRows 2 0x2b0215804),
    share 0x34827634a1934065785a96697524868a5a89927153a5a0121102340 (packedPaletteRows 3 0x3e40128405402),
    share 0x98672a315314275097a398198765643409786485a32a50125264310 (packedPaletteRows 3 0x4700130089402),
    share 0x38196a2895732650a456a637908964045a795a13872782121013560 (packedPaletteRows 2 0xf0091404),
    share 0x1a8223697354179675a859238609757456089184567864321012430 (packedPaletteRows 4 0xae0055042a8095402),
    share 0xa6132357984079627a83798560a46585a9733514a82980121215360 (packedPaletteRows 2 0x1b800d420),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3aa143890624472687562a584379095a6705618579a872131013240 (packedPaletteRows 0 0x0),
    share 0xa23a48725368740598953a0694a5460987a36391285951212106340 (packedPaletteRows 0 0x0),
    share 0x57394a31863956061a8906a274864592470a7289513a81235027160 (packedPaletteRows 0 0x0),
    share 0x54090875346839a4a568679240576582673032a7148981291127350 (packedPaletteRows 0 0x0),
    share 0x4279683a153590659437a506487375967018682a941871242a21950 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4168 : Classical.choose (branch_form_goal 1 4 [52, 140, 4168]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4168] tree4168 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4168])).mp certify4168 ht
