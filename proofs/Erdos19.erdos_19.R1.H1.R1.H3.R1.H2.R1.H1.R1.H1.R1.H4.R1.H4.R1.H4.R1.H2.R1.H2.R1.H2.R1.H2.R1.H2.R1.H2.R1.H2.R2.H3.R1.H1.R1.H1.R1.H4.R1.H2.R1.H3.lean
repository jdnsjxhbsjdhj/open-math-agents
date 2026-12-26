import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x946b742aa8981297a7831730584a5462a6b917365112039304280 (packedPaletteRows 5 0xdc00bd001e04224417210),
    share 0x743b295358a178643a486806736971a46572945a5621021102430 (packedPaletteRows 5 0x17a00aa104d022e4417208),
    color 0x364579728511294a9347a3809641a58284aa68548512075037210,
    color 0xa425586217898735394767309a415464a611a946871203830a250,
    color 0x72344192859948368a563207a5986a157a8675a85631021102430,
    color 0x3624583a5787429a8797193046457619a621548a8a12035013270,
    color 0x372973854198436438784056974a61556798a5629621021102340,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x7207854135690237365949a7846a428439a136a54a12512801370,
    color 0x6547a9345a012753a480413568a98359706867498612312209750,
    color 0xa6874335820697915a47a301655792389768451969124122084a0,
    reject 1],
    shareMany (0x12aa8431756365284394a77390a7856347656419a75598012021430, (packedPaletteRows 6 0xb80134202a041500aa4113102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x36257892914431684a57a864024537a179aa87598612063039120,
    share 0x87b47342651268b78a765098439b492653156897b112031305240 (packedPaletteRows 7 0x570013400b810aa085500a6420b202),
    color 0x835426133a6497586547890a74193978a92a85166121023072540,
    color 0x3579623859614a7367a78a504941358a24984a268412071015230,
    color 0x3417723647892a85a456582097596869a89546135612031013420,
    color 0xa4133790906539a7645276a898a2445786a813247812013241590,
    color 0xa137942718945aa8184056977598656a7986a5135634032203140,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x6a544821759932a14877608431a572879a9364857612063035210,
    color 0x596327548639a114878620944a59827a53816a258a12063037140,
    color 0x6354a985321a74948758609347538a472328679a8712061016250,
    reject 1],
    shareMany (0x25781365042684a294a793a91208369385589434567961716071420, (packedPaletteRows 5 0x158105a102d04224407208)) [(0x562968727a94351404a8520915a3228a97437043567871a16069420, (packedPaletteRows 1 0xd408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x26396a27a193712483a857497180a456854378a9432841026069310 (packedPaletteRows 3 0x2e2017020d402),
    shareMany (0x8a217a147965432904835a3568739a78549827864a1560612021430, (packedPaletteRows 3 0xe80271013408)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a8746378919827445691760a565a916145a298564451032023870, (packedPaletteRows 4 0x3e001d04168107402)) [(0xa238296398714975a546758640151a82645a4a97583671032023910, (packedPaletteRows 3 0x1f002b0205402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x4a82579495161386227318890a2343298a367a437567a1045509120 (packedPaletteRows 2 0x2a9015420),
    share 0x5363621a8194a487327536a9068525468a954879a51941024201360 (packedPaletteRows 4 0x7c403e041e8407402),
    share 0x24191a73936a508246a487456877854989655379261860312201340 (packedPaletteRows 2 0x2b2015420),
    share 0x69273918543a58469456416507a8a672853a27948137a1012023960 (packedPaletteRows 2 0xf2015408),
    share 0x7316a34928a712629a6764570989a58492851627593584031013240 (packedPaletteRows 0 0x0),
    share 0xa4183829652345a67a435407689756a859373a92761861012201340 (packedPaletteRows 4 0x9c405604129009408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x4aa736946813209159357a6057825186386a57829a4891742204310 (packedPaletteRows 0 0x0),
    share 0x9728742556630a7563846a0438934a653a79a891342491821102750 (packedPaletteRows 0 0x0),
    share 0xa243853458536928492a5617a0469a78762427139a8981013061250 (packedPaletteRows 0 0x0),
    share 0x73329524585237968a4786071349a268749a5148a69a81012601530 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 4 [52, 140, 4164]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4164] tree4164 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4164])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4164])).mp certify4164 ht
