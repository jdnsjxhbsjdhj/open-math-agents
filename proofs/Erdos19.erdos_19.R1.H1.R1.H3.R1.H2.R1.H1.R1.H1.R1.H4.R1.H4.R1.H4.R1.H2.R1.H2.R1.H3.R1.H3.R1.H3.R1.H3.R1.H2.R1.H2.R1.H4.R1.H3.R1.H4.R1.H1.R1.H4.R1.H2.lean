import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(34, 3, 5), (44, 3, 10), (44, 18, 0)], C k

private def H2 : Prop := ∀ k ∈ [(34, 3, 9), (34, 3, 17), (34, 10, 10), (34, 3, 20), (34, 3, 34), (44, 3, 36), (34, 9, 40)], C k

private def H3 : Prop := ∀ k ∈ [(34, 3, 10), (34, 9, 12), (44, 3, 9), (34, 10, 33), (34, 24, 0)], C k

private def H4 : Prop := ∀ k ∈ [(34, 6, 6), (34, 3, 12), (34, 3, 18), (34, 10, 20), (44, 20, 0), (34, 3, 36)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 5)).mp (h1 (34, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 9)).mp (h2 (34, 3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 10)).mp (h3 (34, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 12)).mp (h4 (34, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 17)).mp (h2 (34, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 18)).mp (h4 (34, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 20)).mp (h2 (34, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 34)).mp (h2 (34, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 36)).mp (h4 (34, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 6)).mp (h4 (34, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 12)).mp (h3 (34, 9, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 40)).mp (h2 (34, 9, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 10)).mp (h2 (34, 10, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 20)).mp (h4 (34, 10, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 33)).mp (h3 (34, 10, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 24, 0)).mp (h3 (34, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 9)).mp (h3 (44, 3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 10)).mp (h1 (44, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 36)).mp (h2 (44, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 18, 0)).mp (h1 (44, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 20, 0)).mp (h4 (44, 20, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes34_3_5 : List (Nat × Nat) := [
  (64,0x3a8eb3b4ec3aceb3a0ea3a0e93a0982348d25c9525408254972540825896010040208d23495020942508d254082348d25408250942349525004010040200802008008070100401804010050100300801),
  (64,0x4e5374dd364d9364dd374dd364d9364dd374dd3d4f53d4dd304c1304d9364c1304bd354c1304c1304d9364c1304bd354c12f4c1304c1344c5304c12f4f1304bd314c1304c1304bd324c1304c1304bd31),
  (64,0x4f53d4dd374f1304c1304d9364c1304bd354c1304c1304c1304c1314c1304f1304c5304c1304d9304c1354c1324d9304c1304f53d4c1304bd3c4c12f4c53d4f53a4d13e4f93e4f93e4f9394c5364d936),
  (64,0x4bd304bd363ad3e3ad463c1363ad373ad364dceb3a9364bceb4c0eb4d9303ad2f4c12f4c1304c1364c1304bd304bd364e9344f93e4f53e4f93e4f53d4e5314d9364e5374dd364d9364dd374d9374dd37),
  (64,0x4c0eb4bd304bd304c1304d9304c12f4c12f4d9a368d3e4e5314d939689a24c1304c1304c1314c13c4c1313ad3e3ad463c1363ad373ad364dceb3a9364bceb4c0eb4d9303ad2f4c12f4c1304c1364c130),
  (64,0x689b0689a2691b06e1b86e9b06c1b8691b86e9b8689a2689b0689a26e1a26e1b068da368dbf6d5b06fda2689a368dbe68da36f5a36f1a36eceb4f8eb518f04d8eb688eb4d9a23acea4d92f3ad303ad36),
  (64,0x2508d256507da4b92e4c931f77ddf6931f793e4f92e4e7ddf792e4b7de4e939f6931f77de4b92df793a4e9364c92df47d9f47ddf77ddf77c9f87ddf77d9f47d1f57d1f37c9f1709ba6e9e06c1b0689a2),
  (64,0x3c13c4c1304c14c3a1304c13c4f1303aceb4c0f04c0f04c5303c13c4c1314c1304c1303a5303a1304c1304c0ea4f1303dd312349525c960100423494234082348d020942349423495254080208d25408),
  (64,0x4c1304c1364c1304bd304bd363ad3e3c1363ad373ad364dceb3a9364bceb4c0eb4d9303ad2f4c12f4c1304c1304bd304bceb3d93e4f8f04f8eb3a0eb3ad394dd374f53d4f5374dceb3acf04dcf04f537),
  (64,0x3aceb4d92f3aceb4c1304c1304c1304c1363c1a2688eb4c1364c12f4c12f3ad363aceb4d92f3aceb4c1304c1304c1304c1363ad3e3ad463c1363ad373ad364dceb3a9364bceb4c0eb4d9303ad2f4c12f),
  (64,0x254080208d254082508d2564b931f693e4b93a4b939f67ddf792df793a4d92df6931f77ddf77de4b7de4e7da4c6e9b0689a26c1b86c1a46e9a2689a2689a2689b06e9b0689a26e1ba6c1b86e1ba6e136),
  (64,0x4f5373acf04dcf04f5374c1304c14c3a1304c13c4f1303aceb4c0f04c0f04c5303c13c4c1314c1304c0e84c1303a1304c1304f53d4c1303dd312349525c960100423494234082348d020942349423495),
  (64,0x4d9303ad2f4c12f4c1304c1364c1304bd304bd363ad3e3ad463c1363ad373ad364dd364bceb4c0eb4d9303ad2f4c12f4c1304c1364c1304bceb3d93e4f93d3acf04f8f04f4eb3a0eb3ad394dd374f53d),
  (64,0x6e1ba6e0eb4d8eb3ad364bceb3ad304c1304c1304c1304d93e3c1a2688eb4c1364c12f4c12f3ad363aceb4d92f3aceb4c1304c1304c1304c1363ad3e3ad463c1363ad373ad364dceb3a9364bceb4c0eb),
  (64,0x25497258952508d2508d2608d234982508d2524b931f693e4b93a4b939f67ddf792df793a4d92df6931f77ddf77de4b7de4e7da4c6e9b0689b06e1b0691ba689a2689a2689a26c1ba6c1a26e1ba6c1b8),
  (64,0x3ad364bceb3ad2f3a9b84d92f4bd2f4d8eb4d8eb3ad364bceb3ad2f3a8e84d92f4bd2f4d8eb3d8eb3dcf04d8eb3a0eb4d8e93acea4d92f3ace83ad364bceb4bd2f4bcea3a1364d92f4bd2f4bd2f4d88d),
  (33,0x24b932ac93e4b93a4b93a4d9424c92e4d93a4d92dba6c1b06c1b86c1a46e9b86e1b06e1a46f9b04d8eb)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 5)).mpr
    (E19Case5Ordered.W034.verify 3 5 codes34_3_5 (by decide +kernel))

private def codes44_3_10 : List (Nat × Nat) := [
  (64,0x4d614d4d0a0a4d0d60604c084c600a0ab6614d614d4d4d0a0a4d4d5f600d604c024c0860600a0a0a0ab6614d4d4db6614d4d0a0a4d4d5f60604c08024d040000),
  (35,0xc8cfc80a0a0a046162610261610a0a02025f040400b76262020202c860600a0a0ab661)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 10)).mpr
    (E19Case5Ordered.W044.verify 3 10 codes44_3_10 (by decide +kernel))

private def codes44_18_0 : List (Nat × Nat) := [
  (45,0x52570a0a0a0e0a8a0a0a0a030a8a035252aa570a60600a0a52525252598a8a598a0e0e0e0c0c0a0a08010c0303)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 18, 0)).mpr
    (E19Case5Ordered.W044.verify 18 0 codes44_18_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked34_3_5
  · exact checked44_3_10
  · exact checked44_18_0

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes34_3_9 : List (Nat × Nat) := [
  (64,0x4d9304c1354d530509304c130509434c1304f13c4c142504130340d034952540b02c0b2540b02c8e0100400000000950000023800254040100d0300b02c0802c0b02c000000002000000080000000000),
  (64,0x4c1354c1304c1304e93a4e9464f53b519465193a5193d4f53d511454d9364d9444dd374d9364d9374dd374dd364d9364dd374d5374dd3d4f53d4dd374f13c4c1304c1364d9304c1354d5304c1304c136),
  (64,0x4c130691304c1304c0eb3acf04d8eb4dceb4d8eb4d9353aceb3ad303ad463ad463c1363ad373ad364dceb3a9364d4eb4c0eb4d9303ad354c0ed4e9464f53d4d9374dd364d9374dd3d4dd304c1304d930),
  (64,0x6c1a26c1b86e1ba6c1b0691ba68da368db0689a26c1a2689a268da36c1b068da3691a368da368ceb3acf04d8eb688eb4d9a23acea4d9b83aceb4c0eb6e13068da34f536689a24d9a24f5a24c1304c136),
  (64,0x2540b02c0b2540b02c8e0100400000000950000023800255fe7f9fc7f1f77ddfc7f1f07f24e7ddfc7c1f07f9fe7f9fc7ddf77f1f77f5fd7ddf77f1fc7ddf07ddf07edfa7e9c26e9ba781b06c1a2689a2),
  (64,0x4dceb3a9364d4eb3ad303ad354c0eb3d8eb518f04d8eb4dceb4d9373acea4d9353ad303ad364c0eb4d5303b53a3dd3d3c0eb4dd374f53d4dd373c0f04c1304c1454c1304f1303c0f04c0130340d03495),
  (64,0x7ddf77f1fc7ddf093dfc939f77f1f77c24e7c1c26e9ba781b06c1a2689a26c1a2689a46c1b86e1ba6c1b06e1a46e1ba6e0f04d8eb688eb4d9a23acea4d9b83aceb4c0eb6e1303aceb3c1363ad373ad36),
  (64,0x3a9364d4eb4c0eb4d9303ad354c0ed4e8f74f4f03ad374dd3d4f5374dcf03c1304c130515304c13c4c0f03c13004c0d0340d2549502c0b02c9502c0b238040100000000254000008e000957f9fe7f1fc),
  (64,0x6c1b06e1b86e9b06c1a46e8eb6e8eb518f04d8eb688eb4d9a23acea4d9b83ad303ad364c0eb6e1306e0eb518eb518f04d8eb4dceb4d8eb4d9353ad303ad363ad303acf63ad463c1363ad373ad364dceb),
  (51,0xeb3d8eb3dcf04d8eb3d8eb4da9e3acea4d9353acf63ad36a74eb4d4f63b5fe7f9fe92dfc7f1f77ddfc7f1f07f24e7ddf77f1fc7c1f0709ba6e9e06c1b0689a2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 9)).mpr
    (E19Case5Ordered.W034.verify 3 9 codes34_3_9 (by decide +kernel))

private def codes34_3_17 : List (Nat × Nat) := [
  (64,0x4c5394c53d4f5394e53d4e54d4d13e4f93d4f93e4f9464f93e4f53d4f5394c531531314e5394c53d4f53d4e54a5154552d45529394c53d4f53d4e41304c1329812048110441104811044a504c1204411),
  (64,0x7f6567f6027edfd7f5c2709c2781e1785b56d5e1709b56d53e4f93e5194c4f4ea3a0ea3a8e93a8ea4f9314c5394f93e4f9465313d3a8e83a8ea3a93e4f93e5194c4f4ea3a0ea3a8e93a8ea4f93e4f53d),
  (64,0x7f5fd709e16d54c3a0e94f93e4f9465313d3a8e83a8ea3a4ea3a93e4f93e5194c4f4ea3a0ea3a8e93a8ea4f93e4f53d3a0ea3a13d4f5393a93d3a81304ca60481104412044a580a0280a577edfb7f5fd),
  (48,0x3dcf752cea3a0ea809fb7f5c24f94c3a13e4f93e5194c4f4e83a8ea4f93e4f9465313d3a0ea3a93e4f93d4f4e83a13d4f53d04c132981204412809fb)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 17)).mpr
    (E19Case5Ordered.W034.verify 3 17 codes34_3_17 (by decide +kernel))

private def codes34_10_10 : List (Nat × Nat) := [
  (64,0x3846b3806b1ac6b9ac6b9a86b37cdf37e3f68dad689b23c512689b24490b44947449475014051d4751cf11d8761e076388761ac6b1ac781ace21ace338c6b1e06b3886b3846b3806b1ac6b1acdf37c6b),
  (64,0x9f86b1acdf37cdf8fe3f9e27868dad6c1a26c9a26c9b0690f1449a26c8f14494751d0b448f13c4f151d12435474ad471ac6b1ac761d8781d8e21d86b1ac6b1e06b3886b3846b38ce338c6b1e06b3886b),
  (64,0x8fe3f8fda36b5a26c912448f144912689b23c4f1449124491242d0b4491244947435124491251c761ac6b1d8781da801d8781d8e21d86b1ac6b1e06b3886b38ce31ac781ace21ace11ace01ac6b9fc6b),
  (16,0x44912449124494751ea5a94e2388e337cdf9ae3f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 10)).mpr
    (E19Case5Ordered.W034.verify 10 10 codes34_10_10 (by decide +kernel))

private def codes34_3_20 : List (Nat × Nat) := [
  (64,0x2780f9720381203781db709b55193d4f9315193d5193d4f93e4f93d4f5314f53d4f93e4f93d4f53d531314f4fa3e4f83b8ee3b8f13a0f13a4f13a0f13a8e90409e278150540f27414050100280a0280a),
  (27,0xf72789d5193d4f53e4f93d4f4f14f49e2749e03d464f53d4f93e4f53d3c53d2789d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 20)).mpr
    (E19Case5Ordered.W034.verify 3 20 codes34_3_20 (by decide +kernel))

private def codes34_3_34 : List (Nat × Nat) := [
  (19,0xee3b88d24c8d23492235e53d15024c8d24c8d234922348d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 34)).mpr
    (E19Case5Ordered.W034.verify 3 34 codes34_3_34 (by decide +kernel))

private def codes44_3_36 : List (Nat × Nat) := [
  (2,0xe0e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 36)).mpr
    (E19Case5Ordered.W044.verify 3 36 codes44_3_36 (by decide +kernel))

private def codes34_9_40 : List (Nat × Nat) := [
  (1,0x41)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 40)).mpr
    (E19Case5Ordered.W034.verify 9 40 codes34_9_40 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked34_3_9
  · exact checked34_3_17
  · exact checked34_10_10
  · exact checked34_3_20
  · exact checked34_3_34
  · exact checked44_3_36
  · exact checked34_9_40

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes34_3_10 : List (Nat × Nat) := [
  (64,0x278100340d0409e2780d0409e2780d0280a03c0f0280a0280a02c0c0280a02c0b02c0f03c0f02c0b27c0a0280f03c0a02c9f0280a0000c0280a0008e028000009e2780f278000009f27c9e0240000000),
  (64,0x4d8eb4dceb4d8eb3c1373c0f04dcf03c1363c4eb3aceb4d93a501405013a5014950144511364d9364dd374d9364d9374dd364d9364dd374dd3f51d374dd4851d304d9354c1364d4f43c4f13c4f13cc14),
  (64,0x6e9a36ddb76ddb06c1b0689b0689a2689b7689b06c1a46c1b06c0f03c0eb4d9363aceb3acf0688f03c1a23c0f04d9a43c4eb3ad303c0f03ad364d8eb3acf04dcf03c0f04d8f13acf04e8f03c0f03ad36),
  (64,0x2789e0340a0280f03c0a0280a0280c0280a02c0b03c0f03c0b02c9f0280a03c0f0280b27c0a028000300a028002380a000002789e03c9e0000027c9f278097f9fe7f1fc7f1fc7f1ff7fe00802527f1ff),
  (64,0x3acf04dcf03c1373c0f04d9353c4eb3aceb3c0ef3c0f03c0eb4d9363ad373ad363ad373ad353c1373c0f04dcf03c1364d4f13aceb4c0eb4d4eb3c4f14c00d02c0b000000001427810034102789e03410),
  (64,0x7fdff802007fe52949fc7e9ff7c1f06e9a36ddb76ddb06c1b0689b0689a2689a26dda2689c06c1b0691a46c1b0691a46e8eb4d9363aceb3acf0688f03c1a23c0f04d9a43c4eb3acf03c0eb4d9363aceb),
  (64,0x34102789e034102789e0340a0280f03c0a0280a0280c0280a02c0b03c0f03c0b02c9f0280a03c0f0280b27c0a028000300a028002380a000002789e03c9e0000027c9f278097f9fe7f1fc7f1fc7f1f0),
  (64,0x3c13a3c0f03ad364d8eb3acf04dcf03c0f04d9363c4eb3aceb3d8eb524f03bcf03c0f03ad364d8eb4dceb4d8eb3c1373c0f04dcf03c1364d8f13ad303ad363aceb3d0f14c00d02c0b000000001427810),
  (64,0x7f9fe801fc7f1fc7f1fc7fdff80200949fc7f1ff7f1fc6e9a36ddb76ddb06c1b0689b0689a26ddb06c1a46c1b03acf06dcf03c0eb4d9363aceb3acf0688f03c1a23c0f04d936690f13aceb3aceb4c0eb),
  (35,0xeb3c0ef3c0f03ad364d8eb3aceb3c0ef3c0f0a70f03c1364d9354d4eb3aceb3acf62a40c2380c2380c7f9fe)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 10)).mpr
    (E19Case5Ordered.W034.verify 3 10 codes34_3_10 (by decide +kernel))

private def codes34_9_12 : List (Nat × Nat) := [
  (64,0x48045138da3685415059138da368d9164501505411458114581144e1385d1604e160581505c16454150561505c1505415859138591644716454138591505415859150541505815c54150561185415044),
  (64,0x68956559a2689a26895655956689a26c547691a455956501405597e5f93d4f5475dd56559475e956559565e540501565f97e4f53d51d7755956559475e956559565e4f23dd06494ea3c5233c5223c4ec),
  (64,0x15059138da368d916450150548922f8be2f89224892248922b8ae248a62b8ae298a62972db0709c272da368da372dcb6c1b06c1b0689a2689b0689a2689b16e5b16c1b0558ea501a3559b06c13d4f5a2),
  (64,0x3685415059138da368d916450150548922472db0691563a9563a9563a8f23c9565f8f14f53d3c57755956488f13a97a55956559223a8ea601763c445138da150541644e368d91645415045138da36854),
  (64,0x418ea374dc3685c17290124da364db170d58be2472db0559563a95655956558f23dd563c8f7559565597e3c53d4f4f15dd56558ea5e956559563a97e3c445138da150541644e368d91645415045138da),
  (1,0x106)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 12)).mpr
    (E19Case5Ordered.W034.verify 9 12 codes34_9_12 (by decide +kernel))

private def codes44_3_9 : List (Nat × Nat) := [
  (64,0x5155514d4d4c4c4c554c4c064c4c4c4c5252b8b8b8514d4db8b84d4d0651514c4c4cb84c4c064c06525252525951514d55514d4d4d4c4c4c554c4c554c4c4c4c),
  (64,0x5252b8b8b8514d4db8b84d51514c4c4cb84c4c0c0c59b8515155514d4d4c4c4c554c4c064c4c4c4c52b8b8514d4db8b84d4d0651514c4c4c4c064c0c0c59b851),
  (24,0xc0cb8b8b8070909b8b8065b060706ceceb8b8065b06cd06)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 9)).mpr
    (E19Case5Ordered.W044.verify 3 9 codes44_3_9 (by decide +kernel))

private def codes34_10_33 : List (Nat × Nat) := [
  (61,0x23e8e5c374d3e4553e4f93e455154f93e4f93e33cce338731d4cf338cf338c5314c58e63f70dd370dc370d3e4553e4f9504f93e4f93e4f99245915454731d4cf338ce33cce314c5314731e078)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 33)).mpr
    (E19Case5Ordered.W034.verify 10 33 codes34_10_33 (by decide +kernel))

private def codes34_24_0 : List (Nat × Nat) := [
  (54,0x5793e4f86318c6318c63138da36a42909a66995e4f93e4f93e4f95e4f93e4f95e559563c8ee3b9154186318c6318c4e3686318c410fc6318c6318c6318c6f1c86f1bc6f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 24, 0)).mpr
    (E19Case5Ordered.W034.verify 24 0 codes34_24_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked34_3_10
  · exact checked34_9_12
  · exact checked44_3_9
  · exact checked34_10_33
  · exact checked34_24_0

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes34_6_6 : List (Nat × Nat) := [
  (64,0x430f0430ef4310b0bc2f3042f0bcc02fc2f2e0b82e4302e0be2e4b90c0b92e0b82f4bc2e0b82e0b90c0b82e0bb2e8b80bc2f0bcb82e0b82e0b82e4302e0b82d8ba2e0b90c0b82dcb72d8b60c02f0bc2f),
  (64,0x3c0f05a0f05a1683c0f05a1685a1683c1723c1685a0f05a1685a0f042cf05a1683c1685a1685c9725a1685a1685a1685a1685a1685a0eb3c10b3acf63aceb4350d3c0ef3c10d4350c4310c3c10c3c10c),
  (64,0x2d8ba0bcb62e0b82e4b82e0b62e0b92e0b72dcb62d8b62d8b82e0b82e0b80c0b885e1798e6398e1785e1785e176b9b76ddb76b9b26ddb76ddb26c9b26ddb76ddb26c9b26c9b23c1723ad683acf05a168),
  (64,0x3c10b3ad683acf05a1683c0f05a0f05a1683c0f05a1683ad685a1685a1685a1683ad685a1685a1685a1680bc2f0bc2f3002f2e0b82e4b82e0be2e4b90c0b92ecbb2f66c2e0b82e4b82e0bb2e02f0bc2f),
  (64,0x2e0b92e0b82ecb80bc2f2e4300bc2f300b82e0b92e0b82d8b82e4b82dcb7a04b72d8b60bcb82e0b82e0302e2639ee7b85e176ddb26de726c9b26de726de719c6716ddb26ddb25a0f03c1685a1683c0f0),
  (64,0x4310c5a1686dd683c0f03c0f042cf03c10b3c1683c0f05a1683c1683c0f05a1685a10b42d685a1685a1685a10b42d685a1685a1685a02f0bc2f0be823002f0bcc00bcb82e0b92e0be2e4b90c0b92f4b8),
  (64,0x304b82e0b92e0b82e4b92ecb82e0b92e0b82ecb82dcb92e4302e4b62d8ba2d8b9300b62d8b82e0b92e0b82d8b82e4b82dcb72d8b62d8b6a1a86a1a1785db76ddb76ddb23c1683c0f05a1683c0f06dd0c),
  (45,0x2b1ac2af9c6716dd0c431b73c1133c0f04310c3c0f0aa10c4310c3bea23acef44d1344d0c430eb3ad0c4310c430ef3bd0c304c12fcc1304c0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 6)).mpr
    (E19Case5Ordered.W034.verify 6 6 codes34_6_6 (by decide +kernel))

private def codes34_3_12 : List (Nat × Nat) := [
  (64,0x3d8eb3ccf13d4f13a8f33c4eb3acf13b4f13b4f33c4ec3b4102789e0540403c950209503c0f03c0827c9f03c9f010040100401004010100280a03c0a0280a0280a0280a0280a0280a0100a028040280e),
  (64,0x51d36691a43c1363acf03c0f04d8eb3c0f0501464f53d4d9364d9364dd374f53d4dd3751d364d540501464f53d4f5364d9364d9374dd364d9364dd374f53d4f5374dd3c51d364d4eb3d8f23dcf73aceb),
  (64,0x1010278150100f0209503c0f0209f03c9f010048024c7de0094a01806007ddff7fdff7fdff7ddf7781b76c1b06ddc068da3705b0689a26e5a2701b06c1a43c1363acea3c0f068da34f536689a24f5a2),
  (64,0x209503c0f0209f03c9f010048024c7de5280252781b76c1b0691b7701363acea3c0f03c1363acea3c0f03c1363acea3c0f03c0ef3c13d3ad3d4f4eb3acf04dcf04f5373c13c3c53c3c49e2540f27c04),
  (64,0x3c9f2549492e00931f780252781b76c1b06dd463c1363acea3c0f0518f04d8eb3c0f0518f04d8eb3c0f03acf03bcf04f4eb4f53d3acf04dcf04f5373c13c3b4f13c49e2540f27c0401010278150100f),
  (9,0xf73c1363acea3c0f027895)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 12)).mpr
    (E19Case5Ordered.W034.verify 3 12 codes34_3_12 (by decide +kernel))

private def codes34_3_18 : List (Nat × Nat) := [
  (64,0x4fcf14fcf13c4e83c5823c5404c54d4d1344c9404d1404d1404e5314c53f4c5314c54e51cee3c41427810040a90409e278150409e278150280a03c0f0280a0280a2a09d0280a29ca328c0f03c0f28ca7),
  (64,0x278150280a03c0f0280a0280a28ca303c0f28e5b8120496a5a9665996658961dc78ddb76ddb6e5b96e5e2788ee500ee3b9343c5b93c4f13c4f13b9403b8ee4d0f14fcf13c4f1500ee3b949500ee3b934),
  (64,0x3b8ee4d13f3c4f13a0f12a4a80509e04010278150409e0540a03c0f0280a28c0f03e04965db6e4f13b9403b8ee4d0f14fcf13c4f13c4ee500ee3b9344fcf13c4e83c4e92a4a829c14278100409e05410),
  (23,0x124490e83a0a92a204965db3b8f13b9403b8ee4d0f14fcf13c4f13b940)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 18)).mpr
    (E19Case5Ordered.W034.verify 3 18 codes34_3_18 (by decide +kernel))

private def codes34_10_20 : List (Nat × Nat) := [
  (64,0x8f63e8e1ab709c26ad3d4f93e4f5ab4f53d4f93e4f53d4f93e4f53d4f5184690b3b8ee4610b3b8ee3c51a3c4f13c51b3c4ea3c4721bc6f348721bc6f3486c1b06c1b0721d4751c86f1bc6c1dc6d1b070),
  (58,0x3dcd2a669834a95a56958e1ab4f53d4f53e4f93d4f46f1c86f1bc6c1b06c1c86f348721bcd21b06c8e1ab4f53d4f93e4f53d3c53d1bc721bc6f1b06c1b0721bcd21c86f3486c1b238)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 20)).mpr
    (E19Case5Ordered.W034.verify 10 20 codes34_10_20 (by decide +kernel))

private def codes44_20_0 : List (Nat × Nat) := [
  (25,0x7610106e8a6e8a7676b07676b0766e8a6e8a10101024244922)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 20, 0)).mpr
    (E19Case5Ordered.W044.verify 20 0 codes44_20_0 (by decide +kernel))

private def codes34_3_36 : List (Nat × Nat) := [
  (6,0x3f0fb3c8ee01004)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 36)).mpr
    (E19Case5Ordered.W034.verify 3 36 codes34_3_36 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked34_6_6
  · exact checked34_3_12
  · exact checked34_3_18
  · exact checked34_10_20
  · exact checked44_20_0
  · exact checked34_3_36

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := E19Case5Combined0.checked
