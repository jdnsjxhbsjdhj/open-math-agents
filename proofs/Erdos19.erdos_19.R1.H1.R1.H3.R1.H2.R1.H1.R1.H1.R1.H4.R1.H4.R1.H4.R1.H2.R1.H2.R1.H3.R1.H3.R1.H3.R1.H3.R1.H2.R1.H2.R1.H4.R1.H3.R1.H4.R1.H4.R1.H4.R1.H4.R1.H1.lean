import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6], C (3,6,l)

private def H2 : Prop := ∀ l ∈ [9], C (3,6,l)

private def H3 : Prop := ∀ l ∈ [10], C (3,6,l)

private def H4 : Prop := ∀ l ∈ [12, 17, 18, 20, 24, 3, 5, 33, 34, 36, 40, 48], C (3,6,l)

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  have hkey : key = (3,6) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 3 6 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,9)).mp (h2 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,10)).mp (h3 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,48)).mp (h4 48 (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data6 : List (Nat × Nat) := [
  (64,0xf8050000000003c8005e05028145e7b1780000000000000130991864463d1e800003b9dc000000000007900000ec793b0000078001e000003b9dc00003b1d800773b000202f),
  (64,0x40200fc7e3f80c062f028bc540d068341a010080c06030500c060a3e014ee05028040a010080c067c028140a7e41a086a7c40a00fe7e3e8040600000140000028bc02030180c1403),
  (64,0x28bc260f3b800007e001dcf800000001e7c070381c0d071e8240f3d0481e0f040390c8509049040806a190a351a87c3e1f4107d048401a041c0e0080c06030780c020341848f881),
  (64,0x41a00f87e3c9fcf8010180c060a00000ee0000002ba05001dc5e053b8bcec0000000f232230c8ee00001e4007c00000f8003e038060f0080c060f01a501e773e040fc103b80c062f),
  (64,0x780c06124a1e8f412079f102773b9f0fc793c9e4f27c3f1e4fe7c0180c5e051780c1e8006834640d1900c0688051dc02010180d060a0180c147802a000a7802a000a05419e4f435),
  (64,0x70c81e7a0903c1e353d0d41e0f078f42482078341a32068c8f435440292283411e86a83051e86a0a0fa01001f4020100833c9e86a834023cf20e190c81c320180c1e030180c060f),
  (64,0x3c000f27c3e0c88c323b8000079001f000003e000f9913b80c0a053b840207f3b80c0000000bc0a2fc90bcee0000000ee7c00000007c0003cf992190386432078381c32070c86432),
  (64,0x400140a803e00001920180d100a3b80402030180c147802a000a7f02814fe7a1aa0d007c3f1e4fe7c0080c0603050000077000000000ae8140000c99dcec2f029dc5e76000000193),
  (64,0x402003e803d0d50680479e406030780c0a030183c1e03028140a123e0140a943d1e8240f3e204ee773f9f0fc793c9e4fe7c3c9f4f87e3c9fcf803018000000000bc0a2f3b1d85e0f),
  (64,0xf2003e000007c001f3220e0183c0203018481e770080c060f018bc0a77028481e7700000ee00001f00000079f3240f3d0481e0f080d41e103d0d5100a48a0d04353d0d4141f),
  (64,0x6834640d1900c0688051dc02010180c060a02a000a05029e86a83401f8f2010080c063d0500c060a00000ee0000002ba05001dc5e053b8bcec00006440a00000c8f27c191186477),
  (64,0x418381c32070c86432070c81e030183c06030180c1e0f0180c24944a1e82412079e8240f409dcee7e3c9e4f2793f1e406030183c1e0317814ee05028bc7a120183c24800183cee0d),
  (58,0x605e1a040677df814261301800000000017840000644267700000000000644640e190c81e0e07038640e190481e0f1a83c1a0d068c81a321aa2014821a8d41435)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,6)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 6 data6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified6

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data9 : List (Nat × Nat) := [
  (64,0x2a000a240281514873f1e4f279439e8f2030182814050280000773b801127602890020301a20060a00000440500000f2050021c00003c9e40087028000041028007e24000287e79),
  (64,0x12014ee0545a2448000000002030180c2400000880a0000000fc0500000007e1100048053f0140a87000000000068341a0d2080c060a0501406030501402010180c0603050281424),
  (64,0x180c2427018900a80028144805028150e7e3f088fc834120c248e0903c1e0f46a050080449f9008c449f8ee773ba2500010180c06030783c00003b8140000000140000001dcee00),
  (64,0x3f1e5188c0183c0a00001dc0005120a81c0e070a41c0e070a452010080c06120180c1e0f0180c1e0f12014ee050280402030180c1e030183c4805400140a050080406030180c2428),
  (64,0x68341a413d100800a0f9010083411012040050283e804007d1e793c9e8f20e148a41a410180c1e0f078140605008040603018280603050900a22028140a873f1e4f27a0903cee89),
  (64,0x783c1e0e070341a7a0903c1e10128381c0e070385c0e07038522e371210c85470491c120783d1c120783c20910804106822010020804020d04120920c2427092110080402101a0d),
  (64,0x2800007700014480e1484806034183d002402a000a1240224060f3b8000089001dd120000000820a02a0cf28705014ee89028911079439047e0e070381c29068a4520d14904f412),
  (64,0x29dd120512220f287208fc7e29070385229079e8800f078401c0e1484906402003d001040200824040100f20e1483c06030783c0a050180c2412110900a790283cf2794480c1e05),
  (64,0x180c2412110900a7902a290e0f3c9e51203078140a00001dc00004481448240900c068307a00480540015181240224060f3b80000890000112774480000001f8001405419e50e0a),
  (64,0x180d060f4001500050920006034703cee000022400774480001b300000820a02a0cf20a029dd120512220f287208fc7e0f2003c20122003d00104010100403c83c06030783c0a05),
  (64,0x29dd16051feccf28bd98fc7e29070a41e400783852122003c8240200381c291483c06030783c0a050180c241211014f205079e4f2030183c1e05028000077000144805070385212),
  (41,0xf0181406220280c060f0280000000001788051f84806800280c060f3b8000000001dd1600006cc00001f8007e0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,9)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 9 data9 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified9

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data10 : List (Nat × Nat) := [
  (64,0x180c5e05178381c39070f406030183c1e030080c06030780c0603018484e0341a0d1c830903c1e0f46a05008040224fc8040224fc773b9dd127e4020100890180c5e051780c5e05),
  (64,0x41a08140a0fa0100800fa3cf27941a08887a221e8f484402011e8f3c9e41c32190388c030180c1e0f0180c02030180c14034a1e8f41207a3502773b9dcfc893f1e4f2893f1e52692),
  (64,0x70e47a6e07038dc8e0903d1c120783c1e83411108812418484e12040341a32068341a32069188c86429e8887a22110147a22110141f4887c3e8341110881f40201068241241100a),
  (64,0x2211088800fa0100443c8c8640f0180c1e033d03cee893f1e4f2794480c062f028bc640e070c81c32068c88c32070c88c0f3d0481e0f078381c0e06838f412079e8240f078381c0e),
  (64,0x4183cf4440783c20443d11088444007d0080221e41e030183c060502814f27a079dd127e3c9e526893ca240603000005e0517a245e80190c81c321903c1e7a2203c1e44068c8887a),
  (63,0x3c0605091dcfc030180c01c202815168b000006432070c8640f2203c1e0d068c88844221108832070c8640f0780c060f01848f4120903cee7e3c9e4f2030183c062f029dc0a2f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,10)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 10 data10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified10

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data12 : List (Nat × Nat) := [
  (64,0x3c8c88c0f0780c0612019e81e773ca1cfc793c9e51832190348c460783c1c0e070f41c8e0903d1c120783d0682090481a0d3d220140a0fa0d04884107d008047a21008f0780cee7e),
  (64,0x3c9e41e0f0180c2403028140a793d03cee79439f8f2794621cf28c000906432068c88c0f0783c1c0e148a41e0f41a081e0f090c8640a3d578140a40201068241829001f3c9e51079),
  (64,0x4103c1e32068c8640aaf0281482418291032068c88c0f0783c240301848067a0903c1e773c9f8f2793c83c0a0f0783d06820783d0080051eabc0a0520100834120c14800f9e4f288),
  (18,0x1e0302848ee7e190c81a322303c1e0e070a4520f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,12)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 12 data12 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (64,0x249008040201005229170a45240201009225240a480402010082402012c902e148b8522e20924944924920802524094902e259205c472010092402491c8e40200952a95201288e40),
  (8,0x148b85248149048040)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,17)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 17 data17 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (44,0x191186444221106432230c8644422110884d271348c32231186446231486a521a8d49e4f221109a4e268f47a44221d4884c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,18)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 18 data18 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (14,0x6446230d46432230c88c35171186a35)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,20)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 20 data20 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (6,0x6432230c88c46)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,24)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 24 data24 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,3)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 3 data3 (by decide +kernel))

private def data5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,5)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 5 data5 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,33)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,34)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,36)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,40)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,6,48)).mpr
    (E19Case5Ordered.W027.verifyThird 3 6 48 data48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified12
  · exact verified17
  · exact verified18
  · exact verified20
  · exact verified24
  · exact verified3
  · exact verified5
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5GeometryWhole4

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := E19Case5GeometryWhole0.checked
