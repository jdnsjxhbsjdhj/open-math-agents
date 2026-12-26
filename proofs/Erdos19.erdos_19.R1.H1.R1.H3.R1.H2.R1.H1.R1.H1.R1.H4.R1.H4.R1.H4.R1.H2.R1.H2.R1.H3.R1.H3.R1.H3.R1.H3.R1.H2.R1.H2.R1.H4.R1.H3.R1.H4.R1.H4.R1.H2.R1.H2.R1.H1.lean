import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1

namespace E19Case5OtherTwoSecondPart0

private noncomputable def C : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec

private def H1 : Prop := ∀ l ∈ [9, 33], C (25,3,6,l)

private def H2 : Prop := ∀ l ∈ [6, 18, 36, 40, 3, 5, 48], C (25,3,6,l)

private def H3 : Prop := ∀ l ∈ [12, 20, 34], C (25,3,6,l)

private def H4 : Prop := ∀ l ∈ [10, 17, 24], C (25,3,6,l)

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25,3,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.cover_third 25 3 6 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,3)).mp (h2 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,5)).mp (h2 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,6)).mp (h2 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,9)).mp (h1 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,10)).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,18)).mp (h2 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,33)).mp (h1 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,34)).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,36)).mp (h2 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,40)).mp (h2 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,48)).mp (h2 48 (by decide))

end E19Case5OtherTwoSecondPart0

namespace E19Case5OtherTwoSecondPart1

/-! Check one third-mask group of Case 5 profiles. -/

private def codes9 : List (Nat × Nat) := [
  (64,0x2f65ecbe97b2f65ecbd8350680d4170030060b80183100600c170030620c40580b0680d41a03006000c0182e05c00c0180300600c198030060b41702d00600c170030640c4018030600c00180305a0b40182f05e0b81682c),
  (64,0x44c899132262f65ecbd97e2f65ecbd97b2fc5ecbd9823045f8bf17e304608be98c3205ecbd97b2fc5ecbd97c2f6890bf97e2fc5f8be17c2f8890be17c3145f0be1992fe5fccc97b2f65ecbd97e2f65ecbd97b2f65ecbd97e),
  (64,0x2f65ecbd97b2f6890bfa2444c8991222644c8991317b2f65ecbf17b2f65ecbd97e2f65ecc11822fc5f8bf1823045f4c61902f65ecbd97e2f65ecbe17b4485fcbf17e2fc5f0be17c4485f0be18a2f85f11217f44889913224),
  (64,0x2f65ecbd97b2f65ecbd97b2f65ecbd97b4485fd1322444c8991317b2f65ecbf17b2f65ecc11822fc5f8c117d318640bd97b2fc5ecbe17b448974bf17e2fc5f0be17c4485f0be18a2f85f11222644c5ecbd97b2f65ecbd97b),
  (64,0x5debb976aec4c698d4aa734e69cd39a734e69cd39a734e69cd39a7f4f698d31a634faa4539a734e696d39a734e69612c25b4b69614027c4c09cd39a5b4e69e939a5d4ba96d2da5d4ba9e93d25d4f49e948a7a4f489113226),
  (64,0x600c1700306200c0182e0060c418af75eebcd772ea5d4bd5752fc5d4ba979aea5e0bcd7c2f35eebdd7baf65dcba9752ee5dcba9752ea5e8bd578af55e8bb5772ed5d4ba9762ea5debcd792f25e2bc578af05dabb576af0),
  (64,0x2f65ecbd97b2f65ecbda242fe891132264488991322644c5ecbd97b2fc5ecbd97b2f65f8bd97b304608bf17e2fc608c117d318640bd97b2f65f8bd97b2f85ed1217f2fc5f8bf17c2f85f11217c2f8628be17c06a0d01a82e),
  (64,0x680d4170030060b80183100600c170030620c57baf75e6bb9752ea5eaba97e2ea5d4bcd752f05e698d31a954e69cd39a734e69cd39a734e69cd39a732f65ecbd97b2f65ecbd97b2f65ecbd97b4488991317b2f65ecbd97b),
  (64,0x2f65ecbd97b2f65ecbd97b2f65ed1217f4488991322444c899132262f65ecbd97e2f65ecbd97b2fc5ecbd9823045f8bf17e304608be98c3205ecbd97b2fc5ecbd97c2f6890bf97e2fc5f8be17c2f8890be17c3145f0be035),
  (64,0x2fc640bea243185f8be17c2f80d01700300600c0180305ebdd7baf35dcba9752f55d4bf1752ea5e6ba9782f34c698d4aa734e69cd39a734e69cd39a734488991317b2f65ecbd97b2f65ecbd97b2f65ecbda2444c898bd97b),
  (28,0x5ecbc57aaf45e4bc9782f04f696d3e25d4ba9753d17e3186411225d2f85f11222644c5fa1c18c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,9)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 9 codes9 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [
  (61,0x302604c0531a6352a66ccb99b33665ccd9973368b0cb99746a8d42282b08ac0981301604c0980a634c6a55492924c666ccb99b33665ccd9973368b0cb99746a8d4cd99733665d1619733665c2282b08a0ac15834)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,33)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 33 codes33 (by decide +kernel))

private theorem checked : E19Case5OtherTwoSecondPart0.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact checked9
  · exact checked33

end E19Case5OtherTwoSecondPart1

namespace E19Case5OtherTwoSecondPart2

/-! Check one third-mask group of Case 5 profiles. -/

private def codes6 : List (Nat × Nat) := [
  (64,0x448890bf2242f65ecbd99a30a5ecbd97c3365ecbe1852fe5ecbd97e2f65ecbf17d2f65ecbd8110224f80b01001e03c9e80f01e4f00802d01e03c9d00f01e4f00793a0200b49d13a2764e81580f01e00c0182a01e03c1480f),
  (64,0x2f65f8bf17b2f65ecbf17e3068a0bf17e2fc5ecbd97b33460cbd97b32060cbd97e448890bf2242f65ecbd99a30a5ecbd97c3365ecbe185302604c097f448604c297b2f65ecbf17e2f65f91417e2f65ecbd99a3065ecbd97e),
  (64,0x4bc96539a734b497939a5d4e69cd3d25e302604bd97b2f65ecbf17b2f65ecbd97b2fc5ecbda5e2f65ecbd9812f65ecbe17b2f65f0c29813025ecbd97b2f65f8bd97b2f65f91217b2f65ed12181302604c2981322604bd97b),
  (64,0x3025fc0881127c0580800f01e4f40780f2780401680f01e4e80780f27803c9d01005a4e89d13b274c09e32f15d4ba9e2aea5e2f11752ea5d4bc5e23c45d4ba9752eb5d49792d25a4b496539a734b29652ca734e69cd2ca59),
  (64,0x2f65f8bd97b2f65ecbd97e2f65ed1217b2f65ecc0a24302614bd97b2f65f8bf17b2f65f8bda282fc89cbd97b2f6668c197b2f6640c197b2fc5ecbd97c448890bf17c2f85f11217b2f65eccd1852f65ecbe19b2f65f0c297c),
  (64,0x1e03c9e00f2740401693a2744ec9d2f15d4ba9752f1788ba9752ea7f6ba978bc47889692d2594e696539a594e69cd39a594b29cd39a5e4e696539a734b45ecbd97e2f65ecbd97b2fc5ecbda5e2f65ecbd9813025ecbd97b),
  (64,0x2fe604c2981322604bd97b2f65f8bf17b2fc8a0bf17b2f65eccd1832f65ecbd97b2fc5f9122242fe5f8bf17e4485ecbd97b334614bd97b2f866cbd97c30a5fcc097f0220449f01602003c0793d01e03c9e01005a03c0793a),
  (64,0x5d4f19752ea5e2f11e225a4b496539a594b29cd39a594b29792ca734e6614c097b2f65f8bd97b2f65ecbd97b2fc5ecbda5e2f65ecbd97b2f8604c29813025ecbd97b2f65f8bd97b2f65ecbd97e4485ecbd97b302890c2985),
  (27,0x8acc097e4505f8c8183306890c617e2fc5f0be2242f8668be17c2f8c09e32f15d4ba978aea)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,6)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 6 codes6 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [
  (64,0x44e604c198030a604c29813028acc0991302614c0991302650ca19a334668c1994306668c198345060d15183300614c2a2b302614c0991302650ca19a334668ca18345060c1a8370620480901102203c0781001e03c0d81b),
  (64,0x3060d41b98130660cc018530a8acc0985302644c0994328668cd19a328650c199445060d1383506e0c579af55fcbcd802f35fabf57fafd5ea9692ca5e4bc9692d2894b29654118130660d2f1854b4614ca1944b2964ca228),
  (18,0xc0983300614c2a2b302614c0991302650cd19a334650c1a28)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,18)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 18 codes18 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [
  (10,0x1582b0560accd82b0560ac1582b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,36)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [
  (1,0x1f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,40)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 40 codes40 (by decide +kernel))

private def codes3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,3)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,5)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 5 codes5 (by decide +kernel))

private def codes48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,48)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 48 codes48 (by decide +kernel))

private theorem checked : E19Case5OtherTwoSecondPart0.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked6
  · exact checked18
  · exact checked36
  · exact checked40
  · exact checked3
  · exact checked5
  · exact checked48

end E19Case5OtherTwoSecondPart2

namespace E19Case5OtherTwoSecondPart3

/-! Check one third-mask group of Case 5 profiles. -/

private def codes12 : List (Nat × Nat) := [
  (64,0x2fc5ecbd97b3065ecbd9832f65f8be8120240440894002c0440881601e03c0800f01e03c0782e05c03c078320200b40780f02003c1680f01e0b81700f01e0c81900f27e0480901102203c0781001e03c0180301e03c0780f),
  (64,0x2f65f912181302898c0a262fc5f8bf17e306608bf17e2fc5ecbd97b3085ecbd9902fc890c098144c6051317e2fc5f8bf1833045f8bf17e2f65ecbd9842f65ecc817e44863cc098131e604c097b2f65ecbf17b2f65ecbf17e),
  (64,0x5d4bdd772ea5e8ba97525a4c69692d2594b29652c2734e696539a734b29652ea5a4b49652ca584e69ccc0a263025f8bf17e2fc60cbd97b2f65ecbd97e2f88911317e2fc608c117b2f6605131812fc5f8bf17e2f65ecbd97b),
  (64,0x30460cbe97b2f65ecc217b2f6640bf17c448048090110225000b0110220580780f02003c0780f01e0b81700f01e0c80802d01e03c0800f05a03c0782e05c03c0783206403c9faf75eebb9752ec5d4bc5752ea5dcba976aea),
  (64,0x5d4bbd7525a4c69692d2594b29652c2584e69cd2ca734e69652ca7a4ba5f8bf17e2fc60cbd97b2f65ecbd97e2f8890c0a263025f8bf17e2fc60cbd97b2f65ecbd97e2f8890c098144c6051317e2fc5f8bf1833045f8bf17e),
  (64,0x2fc5f8bf17b2f65ecc217b2f6640bf17e448048090110225000b0110220580780f02003c0780f01e0b81700f01e0c80802d01e03c0800f05a03c0782e05c03c0783206403c9faf75eebb9752ec5d4bc576aea5d4bb9752ed),
  (64,0x5d8ba97525a4c69692d2594b29652c2734b29652ca5d302605131812fc5f8bf17e3065ecbd97b2f65ecbf17e2f8890c098144c604bf17e2fc5f8bd97b2f65ecbd97e2fc890c0a26302898c0a26302898bf17e2fc5f8c1982),
  (52,0x5ecbc57a2f44b49654117e450640c098144c604bf17e2fc5f8c198345060cc81832fc5f8be22401602c088030060400181b03600c01bc75eebdd772ea5d8ba978aea5d4bb9752ed)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,12)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 12 codes12 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [
  (64,0x306604c0a26302668cd183302898c0a26302898c0a26334668cd18344c6051318144c668cd183300614c298130a604c0994328668cd182306048090110225000b0110220580780f02003c0780f01e0b81700f01e0480780f),
  (64,0x5dcbb12f25a4b49652ca59306604c0a26302668cd18344c6051318144c668cd183024048088112800580881102c03c0781001e03c0780f05c0b80780f78ebdd7baee5dcbb17625a4bc9692d2594b2964c098144c6052ca59),
  (53,0x18144c604cd1830530517baf75dcbb97625a4b4605131814b260cc098144c604cd19a306898c0a26302898cd19a306048090110225000b0110220580781001e03c1702e01ebdd7baee)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,20)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 20 codes20 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [
  (19,0x614cd98530a8b422b02518a494928c33666d1719b08a0ac15834)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,34)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 34 codes34 (by decide +kernel))

private theorem checked : E19Case5OtherTwoSecondPart0.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked12
  · exact checked20
  · exact checked34

end E19Case5OtherTwoSecondPart3

namespace E19Case5OtherTwoSecondPart4

/-! Check one third-mask group of Case 5 profiles. -/

private def codes10 : List (Nat × Nat) := [
  (64,0x3065ecbf2244485f91217b06a0dc188370620c4090120220d40881606a0440b03501e03c0801001e03c0780f00600c080100060b40780f02003c0782d01e03c0783701e03c1b00f06200c018100200400182d05a00c1782f),
  (64,0x302644c097b2f65ecbf17e2f65ecbd97e2fc60d1417e2fc5f8bd97b2f6610c197b2f6640c197b2fc8911217e448890c098130263cc09913025ecbd97b2fc5f8bd97b2f65f8bf1834505f8bf17e2f65ecbd9843065ecbd990),
  (64,0x4e69652ca734c098139a734b29652ea5d4ba9ed3ea5d4ba5ecbd97b448604c0a5a322604bd97b2f65f8bf17b2f65ecc1a582fc5f92c17d2f65ed2c9832f6640c197b2fc5ecbe2244485f8be17c2f8890bda24302604c098f),
  (64,0x2f85f0be22406a0dc188370620c57aaf85f6be179afa5e6ba9752f15e2ba9752f45eabc57aaea5d4bc5752ea5f2ba9752ea5d4bc978af04b49652ca7f4f696942a5a4fa9fd2d2844b49cd39a594b296539a584b0a0d41273),
  (64,0x6e0c418af55f2bc12d2594e696539a732f65ecbd97b2f65ed12181302604c7981322604bd97b2f65f8bf17b2f65ecbd97e2fc5ecbd9834505f8bf17e44e60cbe97b2f65ecc21832f65ecc81832f65f8bd97b2f88911217e),
  (64,0x4b2964c097b2f65ecbd97b3025ecbda242fe604bf9813025fcc099130263cc09913025ecbd97b2fc5f8bd97b2f65f8bf1834505f8bf17e2f65ecbd9843065ecbd9903065ecbd97b2fc5f9122242fe5f8bf17e4480d41b831),
  (14,0x17827a2f8604bf1832fc5f0be02f5e6bd579a5a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,10)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 10 codes10 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [
  (64,0x30464cc99823048cccd19c300600cca2644c6651322644c898ca194334668ca182304608cd182304608c1193326608cd199300664cc99a304608c119a3046081a83a06a0b81c02c05c0c41883b0760e81c82c05c0c41c038),
  (64,0x5eabf12f25e52296d44a5b4bc979312894b6a212f22644c668c1182304608c125e4bc898ca194334650c11823328991319a304608c1182304600c019944c898cca2644c89913194328668cd194304608c119a304608c1182),
  (64,0x44c898cd182304608c1182300600cca2644c6651322644c898ca194334668ca182304608cd182304608c118232664cc1182466668ce0350740d4170380580b8188315eebdd79aee5fabd57aafd5f8bf979af75fabb1772fd),
  (64,0x5ea97948a5e44c898cd18230466513226334608c1180300665132263328991322644c650cd19a304608cd18230464cc999a06a0e81a82e0580b97baf75e6bb97eaf55eabf57e25e4bca452da894b6668c1182304608c1199),
  (11,0x8a5132263350e8cd2f75eebcd772f5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,17)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 17 codes17 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [
  (64,0x5dc9693125a5169892d2914b2964c098144c898c0a2644c9652c981302898c0a26302898c0a26308610c0a26302898c0a26302898c2184302628c09813080d40883506a040090120220d40881606a0440b00f01e0400800f),
  (48,0x302044082ee4b4604c098144c6051318144c605131843080d40883506a0417725a3026051318144c6051318144c610c20350220d41a8105dcbdd7baf65eebdd772ee)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,6,24)).mpr
    (E19Case5Ordered.W025.verifyThird 3 6 24 codes24 (by decide +kernel))

private theorem checked : E19Case5OtherTwoSecondPart0.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked10
  · exact checked17
  · exact checked24

end E19Case5OtherTwoSecondPart4

private theorem E19Case5OtherTwoSecondPart0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := E19Case5OtherTwoSecondPart0.main E19Case5OtherTwoSecondPart1.checked E19Case5OtherTwoSecondPart2.checked E19Case5OtherTwoSecondPart3.checked E19Case5OtherTwoSecondPart4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := E19Case5OtherTwoSecondPart0.checked
