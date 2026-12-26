import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2955342787a79160446892681a28a2636a49383465731101505a420, (packedPaletteRows 4 0x7c20560126810b208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa5942123648938a428369a571602a9864657617a958780312051430 (packedPaletteRows 5 0xb4205a040d00924409202),
    shareMany (0x358a574319629a168829a3a12976456437804782a36721025054310, (packedPaletteRows 5 0x138406c022d00a64415204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x528924639a7719405456a369861a7247518637851a4a61032023590, (packedPaletteRows 4 0x8e001500a64111202)) [(0x781395268979358044564a2874617a5a749123a4169a61023032580, (packedPaletteRows 2 0x1a8107208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x249085321693a74954a8a76807839564057882a4795571321102430, (packedPaletteRows 2 0x1b0095202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa62357a893771920835a92685242164a48796343657951051016320 (packedPaletteRows 1 0x9804),
    share 0x21969731a45830a297a948187a5a538646575786249650312201430 (packedPaletteRows 2 0x230803402),
    share 0x4932862784651a309674a376598546a589373185742791021012360 (packedPaletteRows 4 0x4c021540268413402),
    share 0x2873961792aa13805546869a45a4867a42593952871451013032760 (packedPaletteRows 2 0x1b2011404),
    share 0x2965a324147931648a65872058a3977406581587a46570321182430 (packedPaletteRows 5 0xdc00ac804d08268093402),
    share 0x2463855860734a96974a1a0659783284057651a27897a1312201430 (packedPaletteRows 1 0x9402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9a38723468729105a54a1937986856a40567a619285651432203140 (packedPaletteRows 0 0x0),
    share 0x4aa7862938556096943a86247931745973a82185439341021012560 (packedPaletteRows 0 0x0),
    share 0xa4238452662953475a6871928968a786379037159a6481014071320 (packedPaletteRows 0 0x0),
    share 0x4234967a483150257a29587a46598a260857a627893981031316240 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4240 : Classical.choose (branch_form_goal 1 4 [52, 140, 4240]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4240] tree4240 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4240])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4240])).mp certify4240 ht
