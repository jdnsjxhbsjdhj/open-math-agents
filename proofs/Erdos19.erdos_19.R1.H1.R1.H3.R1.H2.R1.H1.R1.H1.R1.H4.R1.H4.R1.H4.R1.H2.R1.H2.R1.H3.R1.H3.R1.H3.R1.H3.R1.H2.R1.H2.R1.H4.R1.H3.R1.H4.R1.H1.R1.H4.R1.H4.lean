import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(34, 3, 3), (44, 3, 3), (34, 3, 24), (34, 9, 34)], C k

private def H2 : Prop := ∀ k ∈ [(34, 6, 9), (34, 9, 17), (34, 6, 20), (44, 3, 33)], C k

private def H3 : Prop := ∀ k ∈ [(44, 6, 0), (34, 10, 12), (34, 6, 12), (34, 10, 18), (34, 9, 24), (34, 6, 34), (44, 3, 34), (34, 6, 3), (34, 9, 48), (34, 10, 48), (44, 3, 40), (44, 48, 0)], C k

private def H4 : Prop := ∀ k ∈ [(44, 9, 0), (34, 17, 0), (34, 5, 12), (34, 6, 24), (44, 3, 18), (34, 9, 36), (34, 6, 36), (34, 9, 3), (34, 10, 6), (34, 36, 0), (44, 34, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 3)).mp (h1 (34, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 24)).mp (h1 (34, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 12)).mp (h4 (34, 5, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 3)).mp (h3 (34, 6, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 9)).mp (h2 (34, 6, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 12)).mp (h3 (34, 6, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 20)).mp (h2 (34, 6, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 24)).mp (h4 (34, 6, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 34)).mp (h3 (34, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 36)).mp (h4 (34, 6, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 3)).mp (h4 (34, 9, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 17)).mp (h2 (34, 9, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 24)).mp (h3 (34, 9, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 34)).mp (h1 (34, 9, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 36)).mp (h4 (34, 9, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 48)).mp (h3 (34, 9, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 6)).mp (h4 (34, 10, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 12)).mp (h3 (34, 10, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 18)).mp (h3 (34, 10, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 48)).mp (h3 (34, 10, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 17, 0)).mp (h4 (34, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 36, 0)).mp (h4 (34, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 3)).mp (h1 (44, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 18)).mp (h4 (44, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 33)).mp (h2 (44, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 34)).mp (h3 (44, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 40)).mp (h3 (44, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 6, 0)).mp (h3 (44, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 9, 0)).mp (h4 (44, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 34, 0)).mp (h4 (44, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 48, 0)).mp (h3 (44, 48, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes34_3_3 : List (Nat × Nat) := [
  (64,0x300b02c0b02c0b2409002c0b2380c230002348d030000008e234002348d2408d000002388e2348f0308c030002348d0348d000002388e2340d2340d0348c0340d000000000d0000022c000340d22800),
  (64,0x4c1304c1304d9364c1304bd354c12f4c1304c1344c5304c12f4cd304bd314c1304c1304bd324c1304c1304bd314c1304c1304bd2e3a0e83a4e824c8d24c8d234922348d0340d2440c0300c2300b02c0b),
  (64,0x4bd2f4c1304c19f4c1304bd304bd2f4b9344d9374c1304c1304c1304c53a4d13a4d13b4c93a4d1394c5364d9364e5374dd364d9364dd374dd364d9364dd374dd374e1314dd304c1304d9364c1304bd35),
  (64,0x4c12f4d5304bce84d9344bd2f4bd304c1304c12f3ad323ada03c0f04d8eb4dceb4d8eb4dceb4d4f03c1364bceb4c0eb4d8eb4c0eb4bceb4c12f3c0f04bd304c1304d9364c1304bd354c12f3a1364d12f),
  (64,0x3ada23ada43c0f04d92f3aceb4c0eb4bceb4c0f04c1304c1364d9304c12f691304bce84d9344bd2f4bd304c1304c12f4c12f4c0eb3acf04d8eb4dceb4d8eb3acf04d92f3aceb3ad304c1304c1364d930),
  (64,0x7e9fe7f9fe7fa467c1df6e9ba779b76c1b0689a2689b06c1a26ddb0691dd6e9b06c1b0691ba6dda2689a26c1b0689a2691a4689be771b076dbe6f9be689a2689da689a26f9a33aceb3c1363ada23ad36),
  (64,0x30002388d0008d23490234000008e2388d23c0c2300c234000348d034000000d0008b0000d229fe7f9fc7f24a929fc7f1fc7c2497f1fa921fc7c1f07f9fe7f1fc7f1fe7fa477c1fe919f07f2467e9fa),
  (64,0x4c0eb4bceb4c12f3c0f04bd304c1304c12f4d5304bce84bd2f4c1304c1304bd304bd374dd304c1304c1302340b02c8d0008d24c8d234922340d034910300c0308c02c0b02c0b2409002c8e0308c0008d),
  (64,0x4dceb4d8eb4dceb4d4f03c1364bceb3ad303ad2f3ad303c1304c1304d9364c1304bd354c12f3a1364d12f4bd2f4c1304c1304bd304bceb3d8f04d8eb4dceb4d8eb4dceb4d4f03c1364bceb4c0eb4d8eb),
  (64,0x7c1f07e9fe7fa467c1fa7f9fe6e9b0689a26c1a4775ba6c1b06c1be691a4691ba6f9b76f9b7689a26f9dc6f9a2689a26f8f0689a24d92f3aceb4c0eb4bceb4c0f04c1304bce84bd304c0eb3acf04d8eb),
  (64,0x2348d2488d0340d2440c0300c2300b02c0b02c902400b2380c230002340c0008e234002348d2408d000002388e2348f0308c0308d0000d2340d000000340022c000348a7f24a7c1fc7ea487f1f07c247),
  (64,0x4c12f3acf63ada03c0f04d8eb4dceb4d8eb4dcf04d92f3ad303ad363ad303ad2f3ad304bcf03c12f4c1304c1364d9304c12f3a1344bd304c13067d304c12f4e9374c1304c1304c08d02c0b2340023493),
  (64,0x4c0eb4bceb4c12f3c0f04bd304c12f3a12f4c1304c12f3ad323ada03c0f04d8eb4dceb4d8eb3acf04d92f3ad303ad363aceb4c0f04c1304c1364d9304c12f4d5304bce84d9344bd2f4bd304c13067d30),
  (64,0x67d9f4bd2f4bd2f4bc8d0308e2348e235fe7f24a7f1fa922487f1fc7f1f07c2497f9fe919f07e9fe7f9ba6c1a26c1a4775ba6c1b06c1a46e9b7689a26f9dc6f9a2689ba3c1a2689364bceb4c0eb4d8eb),
  (41,0xf63acf04d8e83ace93ad364bceb3a0eb4d8eb4bceb4bceb4bd2f3c0f04be9b3a1364d9364bd2f4bd354bd2f3a13667d2f4bd2f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 3)).mpr
    (E19Case5Ordered.W034.verify 3 3 codes34_3_3 (by decide +kernel))

private def codes44_3_3 : List (Nat × Nat) := [
  (64,0xb5b5b6b54cb54cb54cb64c0e014e57570303b60303b7b600b5b503034cb503034cb5034cb5b5b5b50303b503b5b5b5b5b5b54cb54b4e4d4d4c4c4c4c4c4c4b00),
  (64,0xb503034cb503034cb5034cb503b6b5b5b5b6b5b54cb54c4cb64c0e0157b603034db603034db7b600b5b5034c034cb5034cb503034cb503034cb5034cb503b6b5),
  (52,0x1c10303b5b5030301b50303b7b50301b5b5b5b50303b503b5b5b5ccb50e01014e5757b603034db6034db6b5b503034cb5034c4c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 3)).mpr
    (E19Case5Ordered.W044.verify 3 3 codes44_3_3 (by decide +kernel))

private def codes34_3_24 : List (Nat × Nat) := [
  (61,0xf7969c14f53d5193d4f4102789e0541503e5a7053d5193d4f4102789e0541503e5a809c17093d4f53d5193d4f54051940519405193d4f53d4fd3f3d0f73d0f10409e278150540f040100540f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 24)).mpr
    (E19Case5Ordered.W034.verify 3 24 codes34_3_24 (by decide +kernel))

private def codes34_9_34 : List (Nat × Nat) := [
  (31,0xee3b8ee18c6318cde19c6318c6318c63739ce3c95755cf23b8ee3786718c6318c6318c6318c63)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 34)).mpr
    (E19Case5Ordered.W034.verify 9 34 codes34_9_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked34_3_3
  · exact checked44_3_3
  · exact checked34_3_24
  · exact checked34_9_34

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes34_6_9 : List (Nat × Nat) := [
  (64,0xcc33314330c431308c20c4c3310c32e0b80c83b2e0b80cc332e0320ecc20cc3b0c4310c4310c4310dc370e0370dc370dc370dc370dc370c4310d8310c4350c4340c8330c8310c4320c4310cc310c831),
  (64,0x5a1685ad6b5a16a5a5683acf645915448eb3ad0f3ad1444d0f44912445113aceb4310f4410f4310e4390e3aceb3d8310c4310c4c63043b314c5314b82e0c2308b80dc37308c20dcc32e0b8314c52e0b8),
  (64,0x5b1685a16c5a1685a16a64968675685a16c5a1685ad685a1685a1685a16c5a1685ad685a9685bd705bd6c5b16c5a1685b16c5a1685a16e5b9685a16c5b1685a16b5ad685a1685a16d5b56b5a1685b16c),
  (64,0x6ad685a1685a1685a1685a1685a1685a1ac5a16b5a1686ad685a16b5a16a5a0eb3c0f0448eb43ceb43ceb3c0f03aceb3acf03c10e3acf03c1123ad0f3ad0f3acf03c0eb3aceb3c0f04396f5c1705bd6c),
  (64,0x6ddb86ddae6b9ad6b9ad6adb26c9ab6adb26c9b26adb26c9b26c9af6c9b274db26c9ab6adb26cdb2749b23acf03c1123adba3ad0f3ad6e3ad6b3c0f06e0eb3adb83adb83acf03c1b76b9706b5ab5a168),
  (64,0x8621b86e1d87a1e9926487a1b86a188621886e1a876188621886e1f8761b86e1e87a1e86e1e87a1c8761c8621886e1b8621a86219861d56e9ba74db76ddaf6d1ba6e9eb6e9b76cdb86e1ba6e9b86e9b3),
  (64,0x318c5308370dcc23083730cc50cc310c4c23083130cc430c320cc320c4310c4c10ecc5314b82e0c2308b80dc372e0b8314b82e033314330c43130831310342e0b80c83b2e0b80cc332e0320ecc20cc3b),
  (64,0x3aceb430eb5aceb3c0f0438f03c10f3ad6e3c0f0438eb3ad0c3ad6b3acf03c0ef3acf0454f0448eb5a0eb3ad685a1125a0f05a0f0449683c1685a1685a10e439683acf05a0f05a1683c1683bd680c431),
  (64,0x6ddb76e9ba6d1b76cdb86e1b86e9ba6e1ba6e1b36e1b36e9b86ddb86dd123aceb6e0eb3c1ba3ad6e3c0f06e0eb3adb83adb83acf03c1b7448eb3ad0e3aceb3c0f0448eb43ceb43ceb5b8eb5acf03c10e),
  (64,0x308b80dc372e0b8314b82e033314330c43130831310342e0b80c83b2e0b80cc332e0320ecc20cc3b8766486a7486a1b86e1e87a1e86e1a9d2188621886a1a8621b86a1d6e9af6e9b36e1b86e9b36e9ba),
  (64,0x448eb5a0eb3ad68448f05a0f0449683c1685a1685a90f5a1683acf05a0f05a1683c1683bd680c431318c5308370dcc23083730cc50cc310c4c23083130cc430c320cc320c4310c4c10ecc5314b82e0c2),
  (64,0x3adb83adb83adb83adba6e0f03c1b73ad123ad0f3aceb454eb454f03c1123ad0f3ad0f3acf03c10f3ad0f3ad0f3aceb3c0f0439153c0f043ceb3c0f043ceb43ceb43ceb3acf03c0ef3acf6454f0454f0),
  (64,0x8661d9921d9921886e1b87a1e86e1a8761886264992188621b86a1d6e9af6e9b86e9ba6ddb76e9ba6ddb86e1ba6e9b86e9b36ddb86dceb448eb3adb86e0eb3adba6e8f03c1ba3ad6e3c0f06e1b83adba),
  (64,0x6cdba6e1b83aceb6e8eb448eb3ad10a8ceb3aea93d8f03c0f63ad113c0f0442a33acf63ad1d3ad0c3ad6b3acf6a8cf03c0efa368d318c5308d031cc2308c330cc50ce8c31cc2308c330cc430c380ccc9),
  (8,0x99a749921aac9b86e1ba)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 9)).mpr
    (E19Case5Ordered.W034.verify 6 9 codes34_6_9 (by decide +kernel))

private def codes34_9_17 : List (Nat × Nat) := [
  (64,0x4f53e4f9565593e4f95655956619855314c531796153d4f53d5e58555956559845e5795e583559565597911450140451906318c6318c6318c6214061184501805e178501405e1785e1785e1785f1785e),
  (64,0x8ca328ca328c6308c2318c6318c230699b1709a6699a66d5aa6c5aa6d5c6559563a93e4f9565594c6a9aa4f53d6a9565e5565e55655956558ea4f93e4f5565594c5e5854f53d4f5565e556621874f93e),
  (60,0x3dcea8d6316995655956559565593e4f93d55956531854f53d4f55655845142358c677699b1558ea559563a956558ea4f93e4f5565594c3a9854f53d4f5843a9563a9563a845140508d631)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 17)).mpr
    (E19Case5Ordered.W034.verify 9 17 codes34_9_17 (by decide +kernel))

private def codes34_6_20 : List (Nat × Nat) := [
  (64,0xecc731cc731e656ad6c5b10b42d180f03b3483c0ecd20ecc731cc731e656adab5b16c5c9725b16c5b1725b1184690b42d0b42d1c4711843d1843d1843d0f0f03b3483b0f03b3483b31cc731cc70ec39),
  (22,0x4703ba383b3483b31cc731e656adab5b16c42d0b0f03b3483c0ecd2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 20)).mpr
    (E19Case5Ordered.W034.verify 6 20 codes34_6_20 (by decide +kernel))

private def codes44_3_33 : List (Nat × Nat) := [
  (12,0x525252540e52525452525252)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 33)).mpr
    (E19Case5Ordered.W044.verify 3 33 codes44_3_33 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked34_6_9
  · exact checked34_9_17
  · exact checked34_6_20
  · exact checked44_3_33

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes44_6_0 : List (Nat × Nat) := [
  (64,0x8989888888888888880d2928261b24261b262223261b1b2525202227261b261b26261c1b1c23220d220d2525242022231d222120222221201f1e1d1d1b1b1c1b),
  (64,0x8a8f8a908a8a8f8a888b8b8b92928e8e8e8b888b8b8b888c8a8a9191918a908a8a8f8a8d8b8b8b8d8d8e8e8d8b8d8b8b8b8d8c8d8d8d8d8a8a8b8a8a8c8a8b8a),
  (64,0x221d22218d223f1d1d20222120201d8a8a238a8a1d8a1d8a1c1b261b228b26262626268a3f22208b3f3f3f218a8a8a2221221b89958989948a8a8f8a8a8a9393),
  (64,0x268a3f2222208b3f3f3f1d1d203f21208a8a8a1d208a222122262626c688262688c52626262688c526261b268a26268a8a202222272242261c8a8a8a3f202223),
  (64,0x3f20222322228d223f1d1d2022222220948a8a238a8a1d8a1d8a1b1b2626261b8f262626228b8a3f2222208b3f3f3f428c203f8c3f26262626228b26261d1d26),
  (64,0x2626268a8a3f3f3f2222208b3f3f3f3f21228a8a8b208a8a222122261bca2626261bcb262626261bca2626261b898943268a268a8a8a2222228a1b8a8a248a8a),
  (64,0x8b1d243f228b3f1d3f212221d28b8bd18b1d1d8c1d8bd12221228888c68843439494942626261b8f26268a8a3f3f3f22228b3f3f3f3f2626261b8f262626228b),
  (58,0x3f8f223f223f3f3f3fda8f228b1d22213f223f1d22218b1d8bcac6cbc5d9d9cac5cad9d9d93f242224228b24242323228b922222221d211d2221)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 6, 0)).mpr
    (E19Case5Ordered.W044.verify 6 0 codes44_6_0 (by decide +kernel))

private def codes34_10_12 : List (Nat × Nat) := [
  (64,0x3c4f13c50d3c4ea3c4f13a90d3a90d3a8f13c4f11c8721bcc53146c1b06c1b06d1bcc5314c51b06f314c53206d1b06c1b0721cc721bc6f1bc6c1c46d1b06c1c06c1b06f1b06f1bc6c1b86d1b06c1b06c),
  (64,0x1b06c1b46f314c5314c81b4c81b06f314c53206d1b06c1b06c8e6388de388ddab6ada368da36ada2689a26adb23c4ea68d3d6c13d6893d689a26c9404f5474f5475013d51d3d51d2942d0b42cf73c51b),
  (64,0x3146c1b06c1b06d1bcc5314c51b06f314c53206d1b06c1b06c8de376adb06adb33c4ea3c4ea3c4ea42d3d3c53d3a93d434ea434721bcc51b06c1b0c51b46c1bcc53206d1b06c1b0721c86f314c51b06c),
  (64,0x3a8ea31699a60c5a5695a54c5a5a971c4c532296a5695a52948e2386adab4f4f14f4ea4f53d4f53d42d0b4f53d3a90d4f53d434c51c86f3146c1b06c3146c1bcc53206d1b06c1b0721bcc5314721bcc5),
  (2,0x3dd47)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 12)).mpr
    (E19Case5Ordered.W034.verify 10 12 codes34_10_12 (by decide +kernel))

private def codes34_6_12 : List (Nat × Nat) := [
  (64,0x5a0eb42ceb3c10b3c0f03ad0f3acf03ad0d43d1743d0f3ad0f3aceb3c0ef3c0f0434f03c10c43d0c304c10ecc5314c72e0c731cb82e0c5314b82e0b8314c52e0c9320c73103c0ec390e43a0e4390e439),
  (64,0x3acf03acf03c10b3ad683acf05a1683c0f05a0c13043b314c531cb831cc72e0b8314b82e0c92e0b8314c52e0c9320c7310c40ec3a2e0b82e0b82e1b76ddae6c8eb3c1685a16f5b1685a1685bd6c5a168),
  (64,0x6dcf03acf03c0f03c0f03c0f03c0f042cf03c10b3c1683c0f05a1683043b314c10ecc5314c72e0c731cb82e0c52e0b82e0c5314b8324c831cc73103b0ec3a2e0b82e0b89f67c6ddba6ddb33acf03acf0),
  (49,0x2b39f67d9f1b76e9b73acf03c0f03acf03c0f03acf03c0c10ecc53043b314c531cb831cc72e0b8314b82e0c92e0b8314c52e0c9320c731cc431265995b7)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 12)).mpr
    (E19Case5Ordered.W034.verify 6 12 codes34_6_12 (by decide +kernel))

private def codes34_10_18 : List (Nat × Nat) := [
  (64,0x448f13c4f13386b1accf338ce33cce338e63386b1ac6b390e41ac74334cd1d2699a5ad6b512448f14491242cee44912449406314052540448f133cce338ce33cce338e63386b1ac6b3906b3906b334cd),
  (50,0x44912448cea6a699a5ad6b512448f14491242cee44912448ce1accf338ce33cce338e63386b1ace43906b334cd9a6698edad6b5b93c512448f142cee44912)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 18)).mpr
    (E19Case5Ordered.W034.verify 10 18 codes34_10_18 (by decide +kernel))

private def codes34_9_24 : List (Nat × Nat) := [
  (59,0xda55956558da114dc368da151565595636845370da368548da36699a655956559565595e595565595e59556559565f97e41845370da3685411458114581a469174581a4581505c1a054)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 24)).mpr
    (E19Case5Ordered.W034.verify 9 24 codes34_9_24 (by decide +kernel))

private def codes34_6_34 : List (Nat × Nat) := [
  (9,0x2f338ce0bc2f3382f0bccf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 34)).mpr
    (E19Case5Ordered.W034.verify 6 34 codes34_6_34 (by decide +kernel))

private def codes44_3_34 : List (Nat × Nat) := [
  (2,0x5a0e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 34)).mpr
    (E19Case5Ordered.W044.verify 3 34 codes44_3_34 (by decide +kernel))

private def codes34_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 3)).mpr
    (E19Case5Ordered.W034.verify 6 3 codes34_6_3 (by decide +kernel))

private def codes34_9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 48)).mpr
    (E19Case5Ordered.W034.verify 9 48 codes34_9_48 (by decide +kernel))

private def codes34_10_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 48)).mpr
    (E19Case5Ordered.W034.verify 10 48 codes34_10_48 (by decide +kernel))

private def codes44_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 40)).mpr
    (E19Case5Ordered.W044.verify 3 40 codes44_3_40 (by decide +kernel))

private def codes44_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 48, 0)).mpr
    (E19Case5Ordered.W044.verify 48 0 codes44_48_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked44_6_0
  · exact checked34_10_12
  · exact checked34_6_12
  · exact checked34_10_18
  · exact checked34_9_24
  · exact checked34_6_34
  · exact checked44_3_34
  · exact checked34_6_3
  · exact checked34_9_48
  · exact checked34_10_48
  · exact checked44_3_40
  · exact checked44_48_0

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes44_9_0 : List (Nat × Nat) := [
  (64,0x9e999c9d9d9c9c9c9b9b97989a9998989797979898989797963b3a322f3a382f3a393338372f34362e2e332e3631352e2f2f34322d332e3231302f2e2d2c2b2a),
  (64,0x97979aa2a2a2a4a49fa5a49fa5a49f9fa1a1a1a1a2a2a2a2a3a0a0a0a3a2a2a2a2a2a1a0a0a0a1a1a0a0a09f9f9f979c9c9c979a979d979e97979c979b9b9d9c),
  (64,0x2c2b9c9b3297989a323232be30329797979898bd2b989897972a97a2993236a2a2323236a332a0a03232323232ba979b369c329d2e3232329c9c9d9d9d323297),
  (64,0xa59fa53636a1a1a2a2a3a032a0a2a232a2a1a0a03232a032a0a0a09f9f36979c9c9c972e97363197979e97979cbf97979c9c9c9b369d9c2e32323130369d9c9c),
  (64,0x32369d9c2e3232369d9c2e2d9c9c9b9b32329b97989a323232329797989a2d98989897972a97363236323232a03232ba97973232329d9c9c9c9d9d3297973236),
  (64,0x32329c9c9d9d323297a2a2a2a2a23236a59fa53636a1a1a2a2a3a032a2a232a2a1a0323232a09fa5369fa5363636979c9c9c972e9736979e97979c979c9c9b9b),
  (43,0x3632323236363332363232323036332d2b2d2d2b2b2a3232302d2b2aa29936323632323232323697323632)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 9, 0)).mpr
    (E19Case5Ordered.W044.verify 9 0 codes44_9_0 (by decide +kernel))

private def codes34_17_0 : List (Nat × Nat) := [
  (64,0x1505d2786318c6318c9e278da3680a03c540285e1502b03c0f03c17060040100418c040106318c6305c17040100981705c260400a03c0a05c1705c17028540286303c0a05c1718c1705c250601e1405e),
  (64,0x4d13456d595f9595655956561585584d13e4f93e559564f9564c531531315453d54556559563d0ee3b906408ee418fe3f8f43b8ee3a0e83a01c234632348d18c8d2340d05c9e27817150172789e05c54),
  (64,0x5593e4f9564f93e55956559595653d4f55b56d344d17e5657e5653e4f93d559564c5514f53d4f55655d5753d3e4f93e4f95e4f95e56d5b5595656d5b55956559595653e4f956565595613456d5b56d5b),
  (64,0x739ef699ce699a6699d775dce69956419065650641956559565593e4f9595655b5f9594f9315455e559064195941906559563d15e5595656d5b4190641959564e84190641956559574f93e4f93e4f956),
  (64,0x3a1514f556278172789e1505418c6318c0f0285e05c9e278171509e1505d2786318c9e368da0280f1500a0ac0f03c170624b83a3296a1081e1283a317fa0280a0e83a318c63281e108ca077f5ce699d7),
  (64,0x4f9565593e4f95656d064f95618c8d2349e2789e18c630708d234632340d2789e05c9e27863278da36817559064195941906559565595b419593a10655956559564f93e559595655b418e8565594f956),
  (19,0x9e2789e040a93b95e55906419563b95e5595b419563b93e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 17, 0)).mpr
    (E19Case5Ordered.W034.verify 17 0 codes34_17_0 (by decide +kernel))

private def codes34_5_12 : List (Nat × Nat) := [
  (64,0x5455b56d5656552565525495255956559515655655956544eb3d8eb418f03f4eb3f4eb3f4fd3acfd3f4fd05c172bc172b0aa2b0ac2a8ac2b0ae2b0aa2b81705c1705c180601806c180ac2b0ac2b06419),
  (64,0x3c0f0584fd5481705caf05cac2a8ac2b0aa2b0ac2b8ac2a8ae05cac2b0ac8160581a05815cb6c5ca729a5695b16c5563f5595495254959545565595b56d5656552565525495255956559515655655956),
  (64,0x3c0f0558f03acfd548eb3f4eb558eb3c1593c0f0558f03f55205c172bc172b0aa2b0ac2a8ac2b0ae2b0aa2b8172b0ac2b1563f5563f4eb3c0f03c0eb3f5523acfd3ad563acfd3acfd3c1593c0f055951),
  (28,0x41906a84ab2acaf2acac2a8ac2b0aa2b0ac2b8ac2a8ae55956559563ad5b3ad563c15b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 12)).mpr
    (E19Case5Ordered.W034.verify 5 12 codes34_5_12 (by decide +kernel))

private def codes34_6_24 : List (Nat × Nat) := [
  (64,0xeccc0c431330c230a1b8621886dab751ad6ad125c1ad6adab449125c1735b16c5c1735b16c5b0f43e50b42d124550b42d123e90f4750f0f03b330cc0c431330cc308c20c4310c4310c4310dc370e037),
  (34,0x448cc3321b6ad124491242d0b44912330cc0f03b330310c4cc308c286dab4491242d0b4491243ccc3303c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 24)).mpr
    (E19Case5Ordered.W034.verify 6 24 codes34_6_24 (by decide +kernel))

private def codes44_3_18 : List (Nat × Nat) := [
  (37,0xc8030160600a0a03040301030160600a0a0304030103c208014e60600a0a03030362034e66)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 18)).mpr
    (E19Case5Ordered.W044.verify 3 18 codes44_3_18 (by decide +kernel))

private def codes34_9_36 : List (Nat × Nat) := [
  (3,0x410fc6a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 36)).mpr
    (E19Case5Ordered.W034.verify 9 36 codes34_9_36 (by decide +kernel))

private def codes34_6_36 : List (Nat × Nat) := [
  (1,0x11f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 36)).mpr
    (E19Case5Ordered.W034.verify 6 36 codes34_6_36 (by decide +kernel))

private def codes34_9_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 3)).mpr
    (E19Case5Ordered.W034.verify 9 3 codes34_9_3 (by decide +kernel))

private def codes34_10_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 6)).mpr
    (E19Case5Ordered.W034.verify 10 6 codes34_10_6 (by decide +kernel))

private def codes34_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 36, 0)).mpr
    (E19Case5Ordered.W034.verify 36 0 codes34_36_0 (by decide +kernel))

private def codes44_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 34, 0)).mpr
    (E19Case5Ordered.W044.verify 34 0 codes44_34_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked44_9_0
  · exact checked34_17_0
  · exact checked34_5_12
  · exact checked34_6_24
  · exact checked44_3_18
  · exact checked34_9_36
  · exact checked34_6_36
  · exact checked34_9_3
  · exact checked34_10_6
  · exact checked34_36_0
  · exact checked44_34_0

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := E19Case5Combined0.checked
