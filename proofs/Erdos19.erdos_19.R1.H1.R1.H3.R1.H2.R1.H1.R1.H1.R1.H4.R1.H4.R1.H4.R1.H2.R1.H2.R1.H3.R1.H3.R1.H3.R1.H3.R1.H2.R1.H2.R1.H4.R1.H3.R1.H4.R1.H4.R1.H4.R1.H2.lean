import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1

namespace E19Case5SevenGroup0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(3, 5)], C k

private def H2 : Prop := ∀ k ∈ [(6, 9)], C k

private def H3 : Prop := ∀ k ∈ [(3, 9)], C k

private def H4 : Prop := ∀ k ∈ [(9, 9), (6, 18), (3, 18), (9, 20), (3, 20)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,5)).mp (h1 (3,5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,9)).mp (h3 (3,9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,18)).mp (h4 (3,18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,20)).mp (h4 (3,20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,9)).mp (h2 (6,9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,18)).mp (h4 (6,18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,9)).mp (h4 (9,9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,20)).mp (h4 (9,20) (by decide))

end E19Case5SevenGroup0

namespace E19Case5SevenGroup1

/-! Check every third-mask certificate of this seven-outside subgroup. -/


private def data6 : List (Nat × Nat) := [
  (64,0x50140201019840a052d180be030280000010080c060305028000029814000000000005300000ba052f00000050017800002994c00002e974004629974a65d008140013000000000),
  (64,0x28040a010080c0661028140a593299024613014cc659310040600000140000028bc02030180cac0300000a605000000000298005e05028145e5e17800000000000000d068340603),
  (64,0x348bc0a69028bc0000000380a6902838bc0e000381c0d069a0240f078201c0e33970241208040205c2d8346a1f2e07c060500814540e070387a010080c06030780c060f33014a605),
  (64,0x348005e05348145e5e2f000000001848a6000014c00692f00000000984cd0120903c00002980000002994c005e299bc00002994c005e2f03cba0e0180c0600001a40000005680a00),
  (64,0x180eb6030183c06030783cc205348140a6102d680a050180c2412299bc0a5302994c865090481e610814cc66f0814ca6622980406030180c1e0f00000d20500000015a028000000),
  (64,0x500c060a0281406032b14cde0529968de03018280a0500000d2002e814bc03018c8a6000014c005e00000a6002f0201c0e070381c0e070040203018481e030183ccc05298140201),
  (64,0x70387a03018481e530080406032b03c0603079840a69029840a5902814245332848245337964a6623780406030183c0000348000000ad014006917814d22f2f0000000298c81a32),
  (64,0x2e158e21f358386432068c806030783c0a030183c1e0f0281402010180c24120180c24610294c0a6f0294c0a05299a0240f2994cde6029988de03078140a00001a4d200029781c0e),
  (64,0x190c81e0e070c81c32190c81a32340481e0f081a06a0f0783c200e070381c4d070387a68090481e7432970ca5c2b03cca5c07840d81008164201009164640d19028e0350507c3e70),
  (64,0xa60000178d25e00000005e0004c266809000005300000005329800bc5337800005329800bc5ec803cbb90070000000000005e0517800005e2f000ba0e02838bc0ec7014640e),
  (64,0x2814b40502968065302814b4653219424610814cc66f0814ca6622980406030180c000034814000000002b40500000bc00001a400002e8bc0a69028bcbc5e00000005e2f0000653),
  (64,0x29978bc0a0180c14050280c0656299bc0a532d1bc0603050140a00001a4005d0297806031914c000029800bc000014c005ec880402030180c06660294c0a010080c0603019840a69),
  (64,0x794c02010180cac0f0180c1e61029a40a5a30814b205029682453379942412299bcb253311bc02030180c1e00001a4000000002b40500000bc692e8bc0a6917978000000178bc00),
  (64,0x3580c060f0781406030783c1e0502804020301848240301848c20529814b46f0294c0a052d1bca66f340481e53299bcc053311bc060f028140000349a400002e9740a5e2f00c0612),
  (64,0x2f17b200f2ee401c0e0180c0600001a40000005680a00348380a690283b1c05079a0240f078406a0f081a02412079d0ca5c2e194b80f081b0201008028e0350507c3e702e158e21f),
  (64,0x183c1e00001a40a0000002b405000000069000bc0a69028bc0000ad01400000180c2412298000053001a40000298000013099a0241207800005300000005329800a6000014ca600),
  (64,0xa6002f00000530017b2208070381c0e070381c0e0080406030903c060307814a6050080406030180c1e0f029a40a0501848a66532194241207840a6010080c075b0180c1e03),
  (64,0x80406031e83c060307800006900000015a02800d22f029a45e5e00000ac05000002453298c81a320500c060a0281406032b14c0a530180c1405028000069001740a5e0180c6453),
  (64,0x294c0a05299a0240f2994cc0530180c1e0f078140a00001a4d200029780a0e070381c4d070387a03018481e530080406032b03c060307814d205029640a050914cca120914cb253),
  (64,0x7038640d190481e0f1a83c1c0e070381c3d090481e5c2e1701e32068c8143505170ac0e070c81c32190c81a320180c1e0f0280c060f0783c0a0500804060309048060309014a605),
  (43,0xc0a640280ca6640284c260300000000002f000000c800c0a000000ca600000000000c8efc0a1300000640e190c81e0e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,6)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 6 data6 (by decide +kernel))


private def data5 : List (Nat × Nat) := [
  (64,0x1700c060f028040203120140a5a2c96006050000002010180c06572b000005302800000000000a600001540a24000000a001200000532980000552a80014532a14c4201000000000),
  (64,0x2995400002981401591214caa0e0700c0603018000069028000000ad0140000001a4000002800015a02802b22400000d20000154000512000000034828e00d0783824102e16c1c0e),
  (64,0x29802b20e070381c030183c0a030183c1e050280402030184824240294cb4240294c0a5a2980c060f078140a00001a4d2002a9540a24008040603090480000298000000298140054),
  (64,0x9048d8592c8a41a290783c0603090140a6a3014cb054079a4aa0e070a41e030183c0a050180c245312014a65a2a00c060f02814000034800aa051200c0612298000053001500000),
  (64,0x29800000029814005429954000029814015912640a655c80381c000000000000000000000000001591263c000000154018e12014e060148a41a290783c1c0e1483cd049078402065),
  (64,0x2814000034800aa051200c061229800005300150000029802b3900180c0a03018140a010080c06240294cb4240294c0a5a2980c060502800006934800aa550289002010180c0000),
  (64,0x15a028031e00001a40000c70140a0a3003c1e0f341241e1008194241236164b20f0780c061202814d46029960a80f349541e030183c0a050180c245312014a65a2a00c060f),
  (64,0x280c060f0781402010180c24120294c06030783c0a0500000d2690001448010080c061209000005300000005302800a6000014c0a00ac89320532ae401c0e0180c060300000d205),
  (64,0x14834520f0780c061202814c053079a4aa0e070a41e030183c0a050180c24530294c0603078140a00001a400550289006030914c000029800a8000014c0159c80381c0e0700c060f),
  (29,0x3028000003298000000000032013000005229068a41e0f07038520f2483c2412)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,5)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 5 data5 (by decide +kernel))


private def data10 : List (Nat × Nat) := [
  (64,0x299bcb253311bcb2532994cde610080c06030183c1e00001a40a00000000a0000000d269000bc0a69028bcbc5e00000000301848a60000000a6050014c002f029a40a052f0000000),
  (64,0x348000a5e070381c0e070e47a03018481e030183c1e530280402030180c1e030183cc205348140a050180c240301848ca0329814de0502814a65332990ca12340481e0f07984c053),
  (64,0x2207ce05c2e1c0e40a0507ce21f0f9acd671381ac1c32190348c030183c1e0f0280c0a010080c06030500c060a30814a60502814de602994cd0120794cde6029988c403078140000),
  (64,0xc81c321903464460783c1c0e06834d0120783c200e070381c0e070e47a6e371a0240f340481e0f3a040ca5c22110201008048ca1232848d86c2c8341a0d190348c7322110141f),
  (64,0x80c8881f2b1ac64320780c060f078140a0301848245337814a6050794ca66f0183c0a0500000d200029781c3d0900c0656079a4c2052c81424533780c1e6900002b400349780000),
  (64,0x78140a00001a400002e814bc5e0900c0656079a4c2052c814c412299bc060f34800015a00000bc692f00000002f0006432070c8640f341101e0f080381c3d091948844079b02059),
  (64,0x34814b2050914c06031e83cd2000056800692f0000056000001e682203c1e10091948844079b02059081103e563583c06030783c0a050180c2412299bc0a530297cde0f2994cde03),
  (64,0x6446432070c8640f2203c1e0e070f424442203c64442b0c81c321903c06030783c0a050180c241229814a6050794ca6030183c1e0502800006900014bc05070387a120180cac0f),
  (38,0x1e030280ca6050180c1e05000000000029780a5e0900cd2050180c1e69000000000349780000ad000005e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,10)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 10 data10 (by decide +kernel))


private def data9 : List (Nat × Nat) := [
  (64,0x28900a052c1a8b2532994ca80f2980c060f078140a00001a4d2002a9540a240080c061201848000029814000029814005400000a653001540a000014c0a001f89000531f828a653),
  (64,0x70a45c6e340481e0f0810020652e048da122b994b66c36164146b148341e03018280a6a3014cb00f349541c0e070a452030183c1e050180c1e050080406030180c2464328900a53),
  (64,0x294ca80f349541e050914ca80f029a4aa0512048a654298fc7e29078a41e1009164520f09014a654079a4aa290781424532a03c0a692a814481229950a63f14834520f0683c1c0e),
  (52,0x79a7820f029a782051f848a7c1298fc7e29078a41e121483c24052983cd2551483c0a122983c0a692a814481229950a63f1f83c1e10091641e12)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,9)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 9 data9 (by decide +kernel))

private def data12 : List (Nat × Nat) := [
  (64,0x783c201032848241236164b25919028141f358c88c0f0780c0612050140a6f3014ca60f29988d232069181e0e070b87a680903c1e103297024122d9b0d80d051c83e6b0780c0a60),
  (64,0x50140a602994c1e53079a41e0f079a2b80f07840206509048246c2c964b20a0507cd60f0780c0612050140a6f3014ca6583783ca662349546432068c88c0f078381c291483cd15c),
  (34,0x1e03029806432068c88c0f078381c291483eb80f078482412190281432068c88c0f0780c0612)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,12)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 12 data12 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (43,0xc89e321e8f488441a9108844190c89e321911088441a8e47a3d221108844268c88c46290d49e44269389a3d22110ea4c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,18)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 18 data18 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (20,0x148a49240200a4922920100522e24894902e201248e40)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,17)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 17 data17 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (12,0x190b88c35190c85c32230d45c35)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,20)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 20 data20 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (2,0x6446)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,24)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 24 data24 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,3)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 3 data3 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,33)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,34)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,36)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,40)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,48)).mpr
    (E19Case5Ordered.W027.verifyThird 3 5 48 data48 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem checked : E19Case5SevenGroup0.H1 := by
  intro key hk
  have hkey : key = (3,5) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,5)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 3 5 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,3)).mp verified3
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,5)).mp verified5
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,6)).mp verified6
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,9)).mp verified9
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,10)).mp verified10
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,12)).mp verified12
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,17)).mp verified17
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,18)).mp verified18
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,20)).mp verified20
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,24)).mp verified24
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,33)).mp verified33
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,34)).mp verified34
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,36)).mp verified36
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,40)).mp verified40
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,5,48)).mp verified48

end E19Case5SevenGroup1

namespace E19Case5SevenGroup2

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec

private def H1 : Prop := ∀ l ∈ [9], C (6,9,l)

private def H2 : Prop := ∀ l ∈ [10], C (6,9,l)

private def H3 : Prop := ∀ l ∈ [12], C (6,9,l)

private def H4 : Prop := ∀ l ∈ [17, 18, 20, 24, 3, 5, 6, 33, 34, 36, 40, 48], C (6,9,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5SevenGroup0.H2 := by
  intro h1 h2 h3 h4 key hk
  have hkey : key = (6,9) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,9)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 6 9 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,6)).mp (h4 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,9)).mp (h1 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,10)).mp (h2 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,48)).mp (h4 48 (by decide))

end E19Case5SevenGroup2

namespace E19Case5SevenGroup3

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data9 : List (Nat × Nat) := [
  (64,0x9148a4296933f1f8fc80c963d1e8f47e411e8f47a3f208fc823f1f9047a3d1f4b47a489681c0a030c7e43203018f47a3f2391c823f099148607018f47a3f208fc823f1e4b259f696),
  (64,0x95c26132a94ca251279148a1d0e7e3f202fc7e40602fc7e406032a94c7a3d1e8fc823d1e8f47e411f9047df8fc80c063d2293c8a4f2293c9a150a84c96512893c8a4f2293c8a4f22),
  (64,0x97cbe472397442070381bf1f8fb7dc3a190c873f1f90c7dc32192a94c7a3d1f9047a3f208fc823f0c914865b279144a1512894b2150a7e3f202fc7e40603018f47a1d0e95c265709),
  (64,0x81c0603109a40a050398465f6fb8644a25124d26a149a8526a570980cae130180c06673399456130984cbe672f97cca2b148a4ca290180cbe632f97cbe5f038140a030c984320301),
  (64,0x81c0a05027de3619878642a2f0195c26572b99cbf192f80cc606fb874330f0c7e3ee3d1f9047a3d1f96c9e450a80cae132b95ca24f2293c8a031e8549e4f2293c7a07028140e0502),
  (64,0x7dc325d0184cce5efb874330f0c94489f8fb8f47e411e8f6b23f1f8fcb6512293c8b572790c06570995cae51279149e45ac80c7a3f0a9449e4527916ae4f2793a592c968f47d2d02),
  (64,0xe9c0a04fb8626a030981c0a05027dc3a1987863f1f9307dc7a411e8f47e5b2dc3e1e4f2293c8a149a8bc06570995cae512293c8a031e85426150a9449e45279149d2c964b4063d1e),
  (51,0x3ee19287e47a412d96eef7728916ae4528916afadd64b25a03099448a5b09ec60a51ab9175e45ab924a3ac96eaa592dd44b25ba7018f4923c96)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,9)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 9 data9 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified9

end E19Case5SevenGroup3

namespace E19Case5SevenGroup4

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data10 : List (Nat × Nat) := [
  (64,0x914aa5b278942a150a853f1f8fc95c25f90e95cae570995c2612fc7e3f26b327e439f8fc7e3f25709954a63d1e8f49e451e9148a4f2293c8a45279147a45278542a4f2293bf23f1e),
  (64,0x863ee1932863ee192f9b4be5f2397c8e47239748e570c7dc325f2f91c8e5d10884d220fc7e3f1f6fb8743a190c873f1f8fc863ee190c873f1f90c954a63d1e93c8a45279149e4522),
  (64,0x4cc2a710a4cc29372b84cae572b84cae1309994de130995c2613099acca6b35994d62110884d21502813d6570995cae12fb7dbee673399432132b86432192f9b4be4732864ca6b30),
  (64,0x95cda472397cd647107dc3a1d0cc3c31f8fb7e47a4f228f48a4f2d93cae571e8842a05028540a04f5883edf6fb8844137029a409eb10984e5f6fb984e5f6fb86432251289429330a),
  (64,0x7dc7a3f208f479f91e93c8a3d22d6c9e4f2796ca245279149f5727924ae572893c8a4f228f49e4f2293c0a21108140a04fb7de361987c6c330f0c8542a572b84cae570a95cae132b),
  (64,0x7dc7a451e9149e5b2d96e1f0f279149e450a854ae570995cae571e8542a4efb7dc331b0cc3c325d2e95c26573397cbe572b84cae573691c8e5f3591bee1d0e8661e19289448a44fc),
  (64,0x9448a45358f4b70528d5c8baf22944912dc59240a05028840a05027dbee190cc3c31330a95c26570a4cc0a570995cae6b108840a05027dbee1d0cc3c3a1987863f1f9307dbf1f930),
  (49,0xfb864d612fb7dc321d0c864a250fc7dc7a411e7e3f1f71e9148a512d96cb777bb944a24522d5c8a5122d5c8a5122d5c9249d7924d61382)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,10)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 10 data10 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified10

end E19Case5SevenGroup4

namespace E19Case5SevenGroup5

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data12 : List (Nat × Nat) := [
  (64,0x4cc0e03014d3edf71289461329a4d4ae130180cae130180c2613329bcd66b329ac06031281c0e570980c061932864d6610c80c065f3697c8e472e91c065d037dbf1f90c7e4864522),
  (64,0x914864528916b35d2190a6607034d3d606fb7dc32191289266030195c26572b84cae13329ac06030380cae192b864ca6b0180cda472397c8e06fb863f1f90c7e48645289140e0699),
  (64,0x7e431f6fc863ee18fc863ee19229448b76fb7dc32030184cae132b84cbe5f2f9ac06632f97c06570c95c325f2f994d603019b48e472f91bee18fc7e4323d1e8f47b6120d7c81f91e),
  (64,0x7dbee18fc864323d1e90481f90c8647a4522ddc8a4522eb265329a81a69eb037dbee189989265329980c06130995c266b0181a65329980c32570c9ac06030381a69eb037dbee190c),
  (6,0x1f70184c061935)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,12)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 12 data12 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified12

end E19Case5SevenGroup5

namespace E19Case5SevenGroup6

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data17 : List (Nat × Nat) := [
  (63,0x40a049a9ec6603198140e0502814f6333d8cc29351780c66291480c0e05038140a070180c4143028cc66311c9d471349a8526935198cc0603018ac662b148a4520303814062901)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,17)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 17 data17 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (55,0x40a053d9f40a05028840a05029ecf67d3e9ecf5330a8ec763b028540a1502813d6213d9ecf537104dc0a7d3e9ea6e749b4ca6614994dc763b1d9e476771d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,18)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 18 data18 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (18,0x1329a8da65329a81a69eb038dc6d33034cc0e0301)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,20)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 20 data20 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (3,0x40a0503)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,24)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 24 data24 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,3)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 3 data3 (by decide +kernel))

private def data5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,5)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 5 data5 (by decide +kernel))

private def data6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,6)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 6 data6 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,33)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,34)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,36)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,40)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,9,48)).mpr
    (E19Case5Ordered.W027.verifyThird 6 9 48 data48 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified17
  · exact verified18
  · exact verified20
  · exact verified24
  · exact verified3
  · exact verified5
  · exact verified6
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5SevenGroup6

private theorem E19Case5SevenGroup2.checked : E19Case5SevenGroup0.H2 := E19Case5SevenGroup2.main E19Case5SevenGroup3.checked E19Case5SevenGroup4.checked E19Case5SevenGroup5.checked E19Case5SevenGroup6.checked

namespace E19Case5SevenGroup7

/-! Check one small group of seven-outside Case 5 profiles. -/

private def data3_9 : List (Nat × Nat) := [
  (64,0x9048ae652c8582c0a148a41e0f0180c240a0b0582a600a94c2a0f031541c290183c060f0b058ca030184806120a9642a160a80c1e06030543a15030540c96018482a150aa58a696),
  (64,0x2c8582c6f4c00c060307a5c0c06030546815030542a340a8182a151a054d2154b018bc030a8552c291483c52290783c1c0e070a45229088481e0f089001e0f0b058041e01048246d),
  (64,0xb1bcc053299bc060f030182a340a8182a692f0381c0e0726406030903c060f3280c06110183c060f1b9802c160b054b2150b05406030904806120a9642a160a9942212090441e6f),
  (64,0xf0083c0238068140a051148a6b380386432190c806030783c1e530180c1e0f078582c650c00c06120180c240a0180c240a1b9802c160b054c0150b0542a600a94c2a110903c1e16),
  (64,0x4c8381c0e4c8e53211090481e110903c1e020f04488112203c1e112203c1e2c0b0582c590b05804120904804120919424590b0582c0d190346432190f08844051c08844051c4d602),
  (64,0x5028e01a05028e26b22914d6322303c1e0301848140a0b0582a600a94c2a0f299880c32070c864321903c1e0e190386432190c822120783c1e71089101e0f0b0381c0e070381c99),
  (64,0x4d0a48040249009247201008032068c88c0f190348c0f070381c0e14a6452294c8a534110903c1e0f3a044400f07858041e01048da120915c04120919458160b058b2160b0c81a32),
  (64,0xa8c88c324c8c88c354d0d46499190c8649919118a4352826d369c191188c44220d46a442726d32992726c72994ca6488442211088752611088443a8a53429248a5344912920529a),
  (64,0xa8182215088540c0f078582416078482c150a818aa0f220581e16090542a060a854bc110a8542a5e190c888441903c520f0b0482c0f090582a061903c8816078582415030542215),
  (47,0x3c24160a83c0c5d078582415078182a150317b7c15df0542a062f714640f1483c2432078482c1507818640f220c81e16090541e06)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,9)).mpr
    (E19Case5Ordered.W027.verify (3,9) data3_9 (by decide +kernel))

private theorem checked : E19Case5SevenGroup0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified3_9

end E19Case5SevenGroup7

namespace E19Case5SevenGroup8

/-! Check one small group of seven-outside Case 5 profiles. -/

private def data9_9 : List (Nat × Nat) := [
  (64,0x885568be5f2f822110899423450884422370b0582a590a859d745a2d15d7450a9642a160a8442216088442a155a0542ab40aad1d6150a8a452eba2bac8040a285a8cb475d142cb4),
  (64,0x2204488446130858160b3002c16015140545015140545600582c16190c984c275d168b45602fc6432088468c11a4044d065a351a9146a35186e160b0568e150b0568e155a0568cbc),
  (64,0x8d2422eb08d14234501009d745a2d168a2c0b05980160b5158032a35182ab419264643208afc649b190c864112211184112211184be5f2f932994c8e532112211088c2011302244),
  (64,0x88468c150aaf822110a85464324c8c934324c8c864bf73afd369b4e2fc8844611117c991ca6532bd2211088c22611088c214a6852e07010080e01926464324d0c97c2914a64529a),
  (64,0xb05a8c160ad1c2b680a84568150a84422110b0542b68088542a15190c864321926c6444221117c44220c86432148442345088098016195182a32190c88811222f82244223002c32),
  (64,0x19044234808d1a9146a385422110a8557c9908d1422590a84422150ab80884422110d068088468a110b05804166005a8c68a30582c15b40548811220588811221102cc00b0442211),
  (64,0xaf742bdc0af6bb346f0d168a16a3857bfe0eff782bdd0af702bdbed764649a1926d32321926864294c8a4234508d1404324d0ca8d48a351c2a321926c6444221117c9922110649c),
  (37,0x1e3f1d168b46a451a91460b05a8e15efad169e3a478e8b46f0d23c4160b51a91460b51c2bdff077fbcb4)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,9)).mpr
    (E19Case5Ordered.W027.verify (9,9) data9_9 (by decide +kernel))

private def data6_18 : List (Nat × Nat) := [
  (18,0x2a1504fa7ea09f4f2793c9e4f27d3e9f4f279ec9d)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,18)).mpr
    (E19Case5Ordered.W027.verify (6,18) data6_18 (by decide +kernel))

private def data3_18 : List (Nat × Nat) := [
  (14,0x2a09e4f27d3e9f4fa793c9e4f2753c9e)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,18)).mpr
    (E19Case5Ordered.W027.verify (3,18) data3_18 (by decide +kernel))

private def data9_20 : List (Nat × Nat) := [
  (3,0x28140a0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,20)).mpr
    (E19Case5Ordered.W027.verify (9,20) data9_20 (by decide +kernel))

private def data3_20 : List (Nat × Nat) := [
  (1,0xa0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,20)).mpr
    (E19Case5Ordered.W027.verify (3,20) data3_20 (by decide +kernel))

private theorem checked : E19Case5SevenGroup0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact verified9_9
  · exact verified6_18
  · exact verified3_18
  · exact verified9_20
  · exact verified3_20

end E19Case5SevenGroup8

private theorem E19Case5SevenGroup0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := E19Case5SevenGroup0.main E19Case5SevenGroup1.checked E19Case5SevenGroup2.checked E19Case5SevenGroup7.checked E19Case5SevenGroup8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := E19Case5SevenGroup0.checked
