import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    share 0xa9692a834177349084357a8415264561803a273596a870129261340 (packedPaletteRows 1 0xb804),
    share 0x3a55461683a02798169771980438a489473642379a5971252025610 (packedPaletteRows 1 0xd880),
    share 0x689a3758514a3862579a519027464547a81934a6928940126201350 (packedPaletteRows 1 0xf804),
    share 0xa621928370531496547857963081a774850687961a2984321052430 (packedPaletteRows 3 0xe402b0215804),
    share 0x3756a8a34219386a869762a975065459483745729a8740121215360 (packedPaletteRows 2 0x231013804),
    share 0x4a558379184a61240698270473a5969856073291a56892131063240 (packedPaletteRows 0 0x0),
    share 0x46a57a48315a2913073869560787160583973298654981242024310 (packedPaletteRows 0 0x0),
    share 0x09554707a1326a84a9866734109463865a303679458931292827510 (packedPaletteRows 0 0x0),
    share 0x893561a67a234904a1350a497855469825073768a12651236028140 (packedPaletteRows 0 0x0),
    share 0x5688772450a23964a96369302a47a887063539a5817931291107520 (packedPaletteRows 0 0x0),
    share 0x3872402766841954a963a9350825a356973036859a7941241017620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4616 : Classical.choose (branch_form_goal 1 4 [52, 140, 4616]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4616] tree4616 (by decide +kernel)

private def tree4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x5a2a17643987601355469657868a2924579a3298a41971013302460 (packedPaletteRows 1 0x11804),
    share 0x83a3158a7249520987a35679a6a3975476082194568724112061430 (packedPaletteRows 1 0x11880),
    share 0xa52261783932480389a6935a68763a54680779a4258674112091430 (packedPaletteRows 1 0x15804),
    share 0x28a14a5497928034a678395069736a0467858129647673112021430 (packedPaletteRows 1 0xb880),
    share 0xa9584126a74538061468a9827543479a06572513896761923302140 (packedPaletteRows 0 0x0),
    share 0x76248a735800657a53149302869a240724392489a31831516162750 (packedPaletteRows 0 0x0),
    share 0x4796a01832834798153a2584a3674556a89079a2613931027256140 (packedPaletteRows 0 0x0),
    share 0x93547546a3204694a238789258265aa65328278a316681071107340 (packedPaletteRows 0 0x0),
    share 0x57281a4738307625493673954458a926945a36a4852981018201670 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4624 : Classical.choose (branch_form_goal 1 4 [52, 140, 4624]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4624] tree4624 (by decide +kernel)

private def tree4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0xa568927486214a55891a893746047a59056776129859a1332203140 (packedPaletteRows 0 0x0),
    share 0x6472839a1831052a5976056872961a087a96738a594961442204310 (packedPaletteRows 0 0x0),
    share 0x85671482a0785941a702794367629424a069a9826316a1518302570 (packedPaletteRows 0 0x0),
    share 0x43921a32807a6a71356a8590335674879a659645712761024249130 (packedPaletteRows 0 0x0),
    share 0x65464a7a26539394a8532870447198975260789251a281031317640 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4864 : Classical.choose (branch_form_goal 1 4 [52, 140, 4864]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 4864] tree4864 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 4 [52, 140, 6148]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6148] tree6148 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 4 [52, 140, 6656]) :=
  from_hybrid_multiple_tree 1 4 [52, 140, 6656] tree6656 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 4 [52, 140] [4616, 4624, 4864, 6148, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4616])).mp certify4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4624])).mp certify4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 4864])).mp certify4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 4 [52, 140, 6656])).mp certify6656 ht
