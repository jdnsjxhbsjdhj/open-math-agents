import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(26, 3, 6)], C k

private def H2 : Prop := ∀ k ∈ [(26, 5, 5), (26, 3, 12), (116, 3, 10), (26, 6, 20), (26, 3, 20), (116, 3, 18)], C k

private def H3 : Prop := ∀ k ∈ [(26, 5, 10), (116, 10, 0), (116, 5, 9), (116, 3, 12), (26, 9, 20), (26, 5, 24), (116, 20, 0)], C k

private def H4 : Prop := ∀ k ∈ [(26, 3, 10), (116, 6, 6), (26, 9, 12), (26, 3, 17), (26, 3, 18), (26, 3, 24)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 6)).mp (h1 (26, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 10)).mp (h4 (26, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 12)).mp (h2 (26, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 17)).mp (h4 (26, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 18)).mp (h4 (26, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 20)).mp (h2 (26, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 24)).mp (h4 (26, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 5)).mp (h2 (26, 5, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 10)).mp (h3 (26, 5, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 24)).mp (h3 (26, 5, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 20)).mp (h2 (26, 6, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 12)).mp (h4 (26, 9, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 20)).mp (h3 (26, 9, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 10)).mp (h2 (116, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 12)).mp (h3 (116, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 18)).mp (h2 (116, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 9)).mp (h3 (116, 5, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 6)).mp (h4 (116, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 10, 0)).mp (h3 (116, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 20, 0)).mp (h3 (116, 20, 0) (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

/-! Check one small group of Case 5 profiles. -/

private def codes26_3_6 : List (Nat × Nat) := [
  (64,0x8fc7e45220543e090487412140402814090401886430082412010082802010582c0201008381c1d0e804021b008040201210f80201008043401008fc0241209007a1a1f0fc7c3d),
  (64,0x5028020100804100100804020a05004024e2682c160a0502c8c46008042c08008048c4600930020105028020122910024522128964a2491c90010091c8e011f8fc2c46008042c16),
  (64,0x21820140a0510c160b0582c140a058189616239088447210fc12090492430180c004020a050040201008041401008fc143f008041001231301209048249418250601209250600201),
  (64,0x804360100804140a0082c160a0502816462302c02010080402011206432190c864941925064920904824120f0c12c30180a020140a048243043040288609048240c180c0241218),
  (64,0xe874341d0e868864f0d86c36432790c844224108843f2193c36431f8243a0904868120100828140100804020a0082c160a0502c7e0b0080402090483c12090f0441201008281401),
  (64,0x582c481f0f88c3e1f0f8883c260f87c4c0904824121d0e86834090486834090a020140a05024121d0490c100a05024120903018220904844124304028140a0582c160a050180c1d),
  (64,0xd85432190c864322a1506056180c0607a29148a89e2a15060304f1493ca04b239403e1f0f8643a1d0d024121a0502812090c02486080502816060307486430d90c8442048280201),
  (64,0x1f0040201050f87c1f0f87c94190f87c3e4a0c924921d0e868341d0e868341f0f8743a1b0d8543e1f0f8783e1f0f07c542a0e8743a1a0e874341a1e86c361b1513c542a160a89e1b),
  (64,0xd90ed21b1f824120904868120100828020100da010010502c160a0502c7e0b00804021b0e8743c1a0d804021b008047c1b1f804021b008047c011f0687e3e04844140100da0020a),
  (64,0x50040201260200246050fc020126020024623130944c230588c4c0f87c3e1f0f078120916068140904824136b0d024121a0490c100a0502c176a0402c581b0e874581a0d90c861b),
  (64,0x8043e1e25824124b0d028160b2782c961bb6024340a008049801050fc02010086432190c928120925828120904824964b2182014430582c9e08058589e4e0482412092592c0201),
  (64,0x2506812090d0283a1d0d024121a0d028140805824121608828160b0d82c0c060e8742c1a2190c36432190c361b219388e3f0e824121a0d028020800804020a0082c160a0502c7e3f),
  (64,0xd1283e4a0f87c941f25128341d0e868361d0e8683a1d0d06852290f87c3c4b0e874961a2793c9e4f0c8643219250a8304b148a8542a0c12c964f2793c9e3d0b13c941f0f9283e4a),
  (64,0x4004023e050fc160b05028163f0580402011f674021b1f0f83a1d0f06836010086c02011f06c7e010086c02011f0047c1a1f8f8140100804143e00804023e008287c3e251283e4a),
  (64,0x230287e0100930100123118984a261182c4626024122c0d028120904824121a0490c100a0510c160b058743a2c0d06c86430d86c87690d8fc1209048243409008041401008040368),
  (64,0x25868140b0593c160b2586ed8090d0280201260040246050fc02010091802090492c140904824124b2590c100a2182c164f0402c2c4f2702412090492c9601008280201009301001),
  (64,0x4868340a05020160904858220a0582c360b059380c060e8742c1a2190c36432190c361b219388e3f0e824121a0d028020800804020a008047e0b05828140b1f8fc02440092c1209),
  (64,0x8f8343f1f024220a00804140100da00201050f87c1a0d0743a1a0d8743a1d0d068522925874344f2793c5418258a4542a15060964b2793c9e4f1e8589e1a04824340a0e8743409),
  (64,0xe874581a0d90c361b0d824120904dac340904868120100828020100da010010502c160a0502c7e0b00806d008008043c1b0d8743a1e0d06c02010d804023e0d8fc02010d804023e),
  (64,0x25820140b278202c4f0482412092592c0201050040201260200246050fc020126020024623130944c230588c4c0f87c3e1f0f8783c09048b0340a04824120904868120805028160b),
  (64,0xd068140104004020105004160b05028163f1f82002010f87c3c4b04824961a0502c9e0b2586c120925868140100930020a1f804024c0080432190c86494090492c140904824124b),
  (64,0xe86832190c8649418258a8304b25858941f2507c3e4a0f928941a04824340a0e874340904868340a05020160904858220a0586c1606030743a160d10c36430d86c8e1d0e8681209),
  (64,0x582c1e0a008040201008040245078601406030201c0e0c004020a008040201008200246228588c45070040201008f8944a0f928341f0f87c941f25128341d0d0743a1a0d07c3c4b),
  (16,0xd06031b3078601406036c83018050040201)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 6)).mpr
    (E19Case5Ordered.W026.verify 3 6 codes26_3_6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact checked26_3_6

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Check one small group of Case 5 profiles. -/

private def codes26_5_5 : List (Nat × Nat) := [
  (64,0x391c0e06f381c4e272379a4d273399c8e472359acd269379bcd271389a4d269381a4d26f349b8dc6f371b4d869349acd26b349b4d26d361a4d669349a4d269351a4d269349a4d269),
  (64,0x369b6dc6934a28d26a349b4d26ab71a4de69349c8e48a451c8e46d369cadd6d391b4e871399a4d269349a4e869349a4d269451b6da6d3b1d4ee6a3c9a8f0773b9d8e4723a9bce874),
  (64,0x451c0d26d379a6db6d379beda6d36db8d269491a8d26d355b8ea69349a4d269351a8e472461c8e5703a1d0d269379bcd36fb79bcdf6f369a4d28a349c0d26d349bcd36db69bcdf6d),
  (64,0x391c91872395c4e870381bcde70389c4de6f38a3ce271481c0e28f3a9c4e272391d4ea6f379a4d28a349a4da69379b4d46a391c91872392491869349bcde69389c4de6f389b4d269),
  (64,0x47a411e72391d4ea6f379a4d28a349a4da69379b4e472461acde71389bcde7136a28da6e371bcde6e369b4d86b369b0ee773b1dae4763b2492472391d4ea6f391c8ea75379bcd46a),
  (64,0x3b248ea753b1dae4923a9a8d4753a9e4f287435ccd679499e4f2763b248ea75391cae274379bce271481c4e28f3a9a4d2763b5c92475391c8ea75379bce472461acde71389bcde71),
  (64,0xb7dbcde6fb79b4d269451a4e069369a4de69b6db4de6fb69b4db6e349a51469351a4da69355b8d26f349a4e472391b4da72b75b4e474389ccd269349a4d269349a4d26936db52476),
  (64,0x349bcda6a351c8e48c391c9248c349a4de6f349c4e26f379c4da6934a28e069369bcd36db69bcdf6d369b6dc6934a48d469369aadc75349a4d269349a8d472391c8e469349bcde69),
  (64,0x369b8dc6f379b8da6d361acda6c391c8ea75379c8e4753a9bcde6a351c8e48c391cae274381c0de6f381c4e26f379c51e7138a40e071479d4e271391c8ea75379bcd269451a4d26d),
  (64,0x3a9d4e472b89d0de6f389c5207138a3cea69349d4e4723a9d4de6f391c9186b379c4e26f379c51e90479c8e4753a9bcde6934a28d269369a4de6d391c9186b379c4e26f379c4da8a),
  (64,0x37db6da6f37db4da6db71a4d28a349a8d26d349aadc69379a4d272392291472395bada723a1c4e669349a4d2693a1a4d26934a2ada753a9d4d46a3a9d4f27943a1ae66b3ca4cf279),
  (64,0x379a4e271379bce26d349a51470349b4de69b6db4de6fb69b4db6e349a5246a349b4d56e3a9a4d269349a4d46a391c91872395c0e874349a4de6f34dbede6f37dbcd269451a4e069),
  (64,0x3b5c8ec7649248e4723a9d4de72391d4ea6f379a8d47239230e472b89d0e06f379c4de6f38a40e075389c8e4753a9bcde6934a28d269369a4de6d351a8e472461c8e492461a4d26f),
  (64,0x349a4ec76b9248ea72391d4ea6f379c8e48c359bce26f37a40e4723a9d4de6f349a51469349b4d26f369c8e48c359bce271379bce26d451b4dc6e379bcdc6d369b0d66d361dcee76),
  (56,0x431bcd269431bf6bb4371b8de6e369b0d66d361ccd269349a4d269491d8ec923a9d4ec76b9248ea6a3a9d50d73359d8ec923a9d4e472b89d0de6f38a40e275)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 5)).mpr
    (E19Case5Ordered.W026.verify 5 5 codes26_5_5 (by decide +kernel))

private def codes26_3_12 : List (Nat × Nat) := [
  (64,0xd86c9e190c8649419248ac304b0c0a43029150a8302b0c060304f278a49e50148a42c472512832490d0680c181a824123505028160b050283a1d0d06c6432238c87e1a050281433),
  (64,0xd06c36321911c643f0d028140a19928324a2506494490d06832190d0683e1f0f8d83c1f0f87c6c1e1d0e83a1d0d0683a1d0d068361b0e874a84f150a85455160d4542a1a8d49e1b),
  (64,0x190c88e321f868140a1f828664a25128324a0d06834360f87c6c1a0d0743a1a279509e350d928324a258ac304b1495054180b13c9e4f25064941a0d0686a09048d4141b058283a1d),
  (64,0xd0d412091a828360b050743a1a0d86c64470d068140a050cc341a0d068341d0e8689e54278d4364b1586096292a0a830162793c9e1a0d0686a09048d4141b058285e1d0e868361b),
  (50,0x341a2c85830180d06014060d920341a050287e0a1f928944a0c928341a0d0d83e1f1b068341d0d0d494192512c304b0c058944a0c928341a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 12)).mpr
    (E19Case5Ordered.W026.verify 3 12 codes26_3_12 (by decide +kernel))

private def codes116_3_10 : List (Nat × Nat) := [
  (64,0x1140b02c3a1244a0e83a0e84e140501384611c451284a11c5011c471184c1144a0e83a0e80f0ec0f03c461303903c420ec3a0e8460e439108390e03b03c0f1180c0e4460e4391183902c0c0d80f1140c),
  (64,0x10de77a44903c4d03de513443109e503def03c0f0300c0300c0d8360dc367b80c0303603c0c0304e1444611c471184c1383b0ec460ec3b118390e4390ec3b1384603839119920e4391183902c0a02c0b),
  (5,0x491244379de8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 10)).mpr
    (E19Case5Ordered.W116.verify 3 10 codes116_3_10 (by decide +kernel))

private def codes26_6_20 : List (Nat × Nat) := [
  (25,0xaf69b415ed0653ada6d057b4da0ca57b415eaf68341d6eb57abd94ca)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 20)).mpr
    (E19Case5Ordered.W026.verify 6 20 codes26_6_20 (by decide +kernel))

private def codes26_3_20 : List (Nat × Nat) := [
  (17,0x4a1d128bc4a25128744a2f128be4a1d124bc5e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 20)).mpr
    (E19Case5Ordered.W026.verify 3 20 codes26_3_20 (by decide +kernel))

private def codes116_3_18 : List (Nat × Nat) := [
  (7,0x59100401645816058)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 18)).mpr
    (E19Case5Ordered.W116.verify 3 18 codes116_3_18 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_5_5
  · exact checked26_3_12
  · exact checked116_3_10
  · exact checked26_6_20
  · exact checked26_3_20
  · exact checked116_3_18

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Check one small group of Case 5 profiles. -/

private def codes26_5_10 : List (Nat × Nat) := [
  (64,0x4c2552a954b9c8e472391d4ea944a1bcde6f4aa38de6f4aa392c954aa551c6f37a38f495441bcf472391c8d66b391bcde7b3d9bcde6f401ecf67b379bcde7b3d1e8f688379e8d694),
  (64,0x39230ea72391d4ea6f379d0e872391c8ea72391d4fe81379bcde81391c8d672391ace872379bcf67b379bd007b3a1d10e993a1d0ea753a9fd0280401fd2a7b4a9ed2a7b402552a7b),
  (64,0x4e210ee763b1d93672391d4ea75379c8de743a1c8e4723a1c8e4743f9fcde6f379ecf67b401ece8743aa012a7b4a9ed2a723a9bd2a8e4aa54de953f1d8fc773b1d8ec763e268fc72),
  (64,0x3a9d5087e3b9d8fc773b1d8ec9a3f21d0c75351a8ea753c9e4d46a351a902793ca18d46a359a8f279409f8fa7c4f9f1366a351acd679351e4d46a431a8d46b35a04f27940a753c9d),
  (64,0x3e230ea7239230ea72391d4de6f4aa04de6f37a30de874ca6500953da74f698391c8e475379bd2a8e379bcde964aa38de8e3d220de7a379d8ec7c3b1d8f89b3a9d4ee773b1d8d46a),
  (64,0x359a8d46b3c9e704864c9e502793b1d8ec9b3a9d4e4723a9d4ea6f379c8e48cb89c8e48c379bcf67b379bcde803a1d0ea804aa54f6803de04e475379bd2a8e4b2552a6f4a9f8ec76),
  (64,0x379bcde8e3d25b0095471bd1c7a441bd107a3d1e8de7a3d1f0f8763b5c936763b26cea75351a8ea753aa10fc7d3e1d8ec7c4c9d70486c19d4d46a3a9e4f2813c9e4f2993c9f8f87c),
  (64,0x40604e8743aa012a953da00f781391d4de6f4aa392c954aa3b409537a54f48c3a9c8e48c3a9c8e475379bd2a81379bcdf9e461bd30874ca6500953da74f698391c8e475379bd2a8e),
  (64,0x379bcea75351a8ea753aa113275c121b0675351a8ea793ca04f2793ca64f26b351a8d6793ce090c993ca04f2753a9c8e4753a9d4de6f391c91971391c9186f379ecf66f379bcf77b),
  (64,0x4aa392c954a9bd2a6f3f1f4f8763b1f11875391c91875391c8ea6f37a04de6f37a30de874ca65007b4e9c8e48c3a9c8e475379bd2a8e379bcde964aa38de8e3d221106f379bcf47c),
  (64,0x3e1d8ec7c4c9d50d833a9a8ea993f1f0f86b351ad0c993b1dae49b3b1d936753a9c8e4753a9d4de6f391c91971391c9186f379ecde6f37a00e8743aa012a7b401c8e4753a9d4de6f),
  (64,0x3d230ea863a1bcdf7ddca02fbbb431d776863a9bcde95471bcde8e4b6812a8e37a38f488441bcde6f441e8f47a44a30de7a379e9127c3e1d8ed724d9d8ec9b3a9d4d4753a9d4fc7d),
  (34,0xea75431ad0c863a9d4e86fdc9d0e86f37ef0e874406e377bb3a9d4de95472552a8e4a9bd2a6f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 10)).mpr
    (E19Case5Ordered.W026.verify 5 10 codes26_5_10 (by decide +kernel))

private def codes116_10_0 : List (Nat × Nat) := [
  (64,0x5755d55d57569645695a55d5758d615816258561585605715d5715c5715a56d5756d5b55d5f5755c5695756d5b56d59579595655a5655d5715a55d5b56d5755d5a5655656156559565595755d5655956),
  (64,0x5715c5b55b56d5b571695715c5716d56d5b5b56c59d675ad66599665715b56d675756a5a55d55d5755d6959d6759d5f5995f59966599665a167569575996655d635955a5995a56963595615855a58561),
  (64,0x58d615856155d5758d615816558561745d058560581605695b5655a56d595795a55d5b56d57565595595955d5a5655657956559cf559565595755dce55956559cd55956559675a56a5a56a5ad5c5b95c),
  (64,0x9495d5715c5724d9364d94a4d93652936529364d94558561585615d9424d5764e93e4e93a4e935d55b55b5b55b7516655d5f57d66599d3569575995758d5a5995a58d655855a5856155d57569d25695a),
  (57,0x1675a95c5715c5716759d5d5a95d95a5a59d67966589616859d67959645916495a565756a5a15d959645925695d649596495d64959649556258a5558962576545715c94e5257253)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 10, 0)).mpr
    (E19Case5Ordered.W116.verify 10 0 codes116_10_0 (by decide +kernel))

private def codes116_5_9 : List (Nat × Nat) := [
  (64,0x1e86b1ac6e19064180641c47117c5f17c7117c6c190671946b1ac6e1c45d190701d07c180601ec7117c5f1e85f1b0791907019c671946519c65198671e06b1ac6e19c5f17c6717c6c1e07819c781b061),
  (64,0x1d05f17c5f65467659a468da31d0601807217c5f17da2655a019c676699a19d9a6846718860181a019c5f17c6717c6c6659919c621b1981b86b1ac6e190641ac6b1b87b200642ec741f07e1f47b1e87c),
  (64,0x1ba061f606826081f607818701745d816051c1f319a07818701745d816041f603808791e4707cdf27c9f27cdf2198781e0791e46e7cdf27ca017ca001e0781b87880061691a46a07469da66946018060)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 9)).mpr
    (E19Case5Ordered.W116.verify 5 9 codes116_5_9 (by decide +kernel))

private def codes116_3_12 : List (Nat × Nat) := [
  (64,0xac3a0e8290a4290a02b0e83a0e8470c02911c45114450a02d1284a124471404711c461145010c4313c4c13c2b0e83a0a4290a428068280a01f07c1f05c3b0e83a118420e439118390e0291181507c1e),
  (48,0x12449095e0095df1244379c431242510c4210c427982509422054370782911c291144711c461444f130290681f0a4460e4390a4461199307c440e828)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 12)).mpr
    (E19Case5Ordered.W116.verify 3 12 codes116_3_12 (by decide +kernel))

private def codes26_9_20 : List (Nat × Nat) := [
  (17,0x4a829263e4a2541494498f92a344a24ca60b1f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 20)).mpr
    (E19Case5Ordered.W026.verify 9 20 codes26_9_20 (by decide +kernel))

private def codes26_5_24 : List (Nat × Nat) := [
  (2,0xf892)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 24)).mpr
    (E19Case5Ordered.W026.verify 5 24 codes26_5_24 (by decide +kernel))

private def codes116_20_0 : List (Nat × Nat) := [
  (1,0x6b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 20, 0)).mpr
    (E19Case5Ordered.W116.verify 20 0 codes116_20_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_5_10
  · exact checked116_10_0
  · exact checked116_5_9
  · exact checked116_3_12
  · exact checked26_9_20
  · exact checked26_5_24
  · exact checked116_20_0

end E19Case5GeometryWhole3

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5GeometryWhole4

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(26, 3, 10)], Need key

private def H2 : Prop := ∀ key ∈ [(116, 6, 6)], Need key

private def H3 : Prop := ∀ key ∈ [(26, 9, 12)], Need key

private def H4 : Prop := ∀ key ∈ [(26, 3, 17), (26, 3, 18), (26, 3, 24)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19Case5GeometryWhole0.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (26, 3, 10) (by decide)
  · exact h2 (116, 6, 6) (by decide)
  · exact h3 (26, 9, 12) (by decide)
  · exact h4 (26, 3, 17) (by decide)
  · exact h4 (26, 3, 18) (by decide)
  · exact h4 (26, 3, 24) (by decide)

end E19Case5GeometryWhole4

namespace E19Case5GeometryWhole5

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_10 : List (Nat × Nat) := [
  (64,0x381c7e130986c3613048243a0904868340902010140a0502c16040382c160b05028140b05828140a058107e0b04824120904830140a0582c361b05828140b05828140a020241209),
  (64,0xe874341a04824341a0484c260a05028160b0382c120906030120906044120a0502c161b0d82c140a030183a1d258743a1a0d0743a1a0d04c261b0d86c26130d86c3613098482407),
  (64,0x984c261b0984824070381c243f1f86c7e1d04824341a050280e0b0582c140a0502c160a0502c083f048243e1f0f87c3e1f0f0883c1f0f024120c0d024121a0d024140a048241209),
  (64,0xf928324a249243a1d0d06812090d068140a0e874340904868140a0482412090306018180482418180484c260a05028160b0d82c160b050281406030743a1d0e868341a0984c361b),
  (64,0x25124542a15060962b0c12c3018140a4522a1506056180c0609e4f1493c542a1506056180b06054182c0609e4f1493c9e5727940522914958964b0b11c7a502391c3e4a2507c3e4a),
  (64,0xf87c3e1f110783c260f87c3c260e874961a0e874341a0d06c362a150743a1d0d0743a1a0d13c9e3d2793c542a160a8542c2c8a8361b2786c36150c86432190c928324a0c9289419),
  (64,0x382c140b058281604048241813021283e4a2507c3e4a0f928941925124921a0e874341a0f87c3e4a0c87c3e1f2506492490e874341a0e874341a0d86c3a1d148a43e1f0f87c3e1e),
  (64,0x5828040b05828160404808120c09810080425128941f25068341d0e868524b27864324b15060964f2793c941f25068340904868140705830361d0e85836130986c261304824340a),
  (64,0xd84c361a04824340a0382c140b05828160403824120c0983008040d0683a1d0d0a4964f258a8304b2793c9e1a0d024121a0501c160c0d84c3a1d0b06c26130d84c2609048681407),
  (64,0xd03c300a0301836480d03c301a0501c160a0102c160a058fc0e070100818070101c044525128941f25068341d0d12c321925860964a2507c941a0d024121a0501c160c0d8743a16),
  (4,0xd0602c18)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 10)).mpr
    (E19Case5Ordered.W026.verify 3 10 codes26_3_10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole4.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked26_3_10

end E19Case5GeometryWhole5

namespace E19Case5GeometryWhole6

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes116_6_6 : List (Nat × Nat) := [
  (64,0x340cf324c9324ce324c9324c9324c9338c9330c8334c8320c8330c8334c8328c9324cc318cc324c9324c6324cc320c6320c8320cc320c6320ca31cca32cc8328c9320c6320c931cc9318c8318c631cc6),
  (64,0x364e0380d6358d735cd7358d635cd735cde378df378d6358d735cd6348dd358d7358dc36cd1358d6368d6344d2358d6358d9364d8360d7358d635cd7358d5344d2358d635cd7358d5328d434cd2344d0),
  (64,0x3a8d9364d835ce3320d735cd73a4d9364d635cd63a0e739cd8360d9364d8360d835ce6398d9364d9364e0380e5390d735cd7390d7370db344e4390d9364d8360d738cc835cd7328d5344e2384d9364d9),
  (64,0x3c0ef39ce739ce734cd3370dc370d334cdc398e6380e0398e6370dc3b8dc398dc370dc370d334ce5320d1320c83b4c8368c8320e5344d1344e5320d1320ca354ca3b0e0378de378e8360d9360eb364d9),
  (64,0x360d8360ef3bce739ce739cd334cdc370dc34cd3370e6398d8360d9360f2364d93a0e739cd8360d9364d8360d835ce6398d9364d9364ea3a8e435cd735ce435cdc36cf1390e4364d9360d835ce435cd7),
  (64,0x33ccf844cf840cf370c8321b0320ca35cdf358d7358d935ce637cdd3b0d9358d635cd7358df348d6358d6368d6358d6358d6358d935cd6358d6358d7358ca6bcdf348d2320c8328c8328c839ce7360d8),
  (48,0x33e1533e1833cd133e17384e184ce833cd185616384e1854e1378de84cde378de378e139cd1850e1384e1384e734613848e1384cf38610350d1350d1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 6)).mpr
    (E19Case5Ordered.W116.verify 6 6 codes116_6_6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole4.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked116_6_6

end E19Case5GeometryWhole6

namespace E19Case5GeometryWhole7

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_9_12 : List (Nat × Nat) := [
  (64,0x8147c6a351ac95fb0179bce2d049240a0302808d46b02808d46b068b45a2d068b458951a253cde723853cde7168b41a391c251246b01814046a351a8cc67138a472391c1aa552a95),
  (64,0x1ac046d1a1b0d86afd80bcde7168b40a02351ac5a0d168b129e6f38b47094491ac0605011a8d4663389c52391c1aa552a952546894491a92a0a491a9fa4e368d0da34361b4686d05),
  (64,0x2541494491ac0605011a8d466338a47238354a9252a35808d5fb0179bce2d16814046a358b41a2d1679bce2d1c1ac0605011a8d4663389c52391c8044c6a954aa552a4a254149449),
  (45,0x1ce79c05e70179bcde7cc80f32039a80f3e2914e7c520295e62552a4a2541494491ac046d1a1b0d86b0179bce02351a929e6f3)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 12)).mpr
    (E19Case5Ordered.W026.verify 9 12 codes26_9_12 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole4.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked26_9_12

end E19Case5GeometryWhole7

namespace E19Case5GeometryWhole8

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_17 : List (Nat × Nat) := [
  (61,0x36108d8745c2f16ece5eb38d86c211b170bc5b308eace5eb39844236108d842361d178b85e30884425e2f188c26030980c05f1d174bc5e2e178bc5d2f174b85c2e084b65a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 17)).mpr
    (E19Case5Ordered.W026.verify 3 17 codes26_3_17 (by decide +kernel))

private def codes26_3_18 : List (Nat × Nat) := [
  (59,0x128424a3319ccc4a25128424a33198ce6625928424a3288494212508494492492c964b331a042213408442673319ccc6530180ca6030190c04b2592c966325960964b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 18)).mpr
    (E19Case5Ordered.W026.verify 3 18 codes26_3_18 (by decide +kernel))

private def codes26_3_24 : List (Nat × Nat) := [
  (5,0x4a250849449)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 24)).mpr
    (E19Case5Ordered.W026.verify 3 24 codes26_3_24 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole4.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked26_3_17
  · exact checked26_3_18
  · exact checked26_3_24

end E19Case5GeometryWhole8

private theorem E19Case5GeometryWhole4.checked : E19Case5GeometryWhole0.H4 := E19Case5GeometryWhole4.main E19Case5GeometryWhole5.checked E19Case5GeometryWhole6.checked E19Case5GeometryWhole7.checked E19Case5GeometryWhole8.checked

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := E19Case5GeometryWhole0.checked
