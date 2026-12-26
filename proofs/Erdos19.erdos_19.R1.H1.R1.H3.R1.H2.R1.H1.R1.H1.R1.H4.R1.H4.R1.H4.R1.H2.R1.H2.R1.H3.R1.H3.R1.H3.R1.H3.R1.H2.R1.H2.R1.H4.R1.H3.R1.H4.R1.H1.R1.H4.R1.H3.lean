import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(34, 3, 6), (44, 12, 0), (34, 5, 34), (44, 3, 20)], C k

private def H2 : Prop := ∀ k ∈ [(44, 5, 0), (34, 9, 18), (34, 6, 18), (34, 5, 20)], C k

private def H3 : Prop := ∀ k ∈ [(34, 9, 10), (34, 9, 9), (34, 5, 18), (44, 3, 12), (34, 10, 24), (34, 5, 40), (34, 3, 48), (34, 5, 48), (34, 9, 6), (34, 10, 40), (34, 48, 0), (44, 40, 0)], C k

private def H4 : Prop := ∀ k ∈ [(34, 5, 5), (34, 6, 10), (34, 5, 17), (44, 17, 0), (34, 3, 33), (34, 10, 34), (34, 6, 40), (34, 6, 48), (34, 10, 5), (34, 34, 0), (44, 33, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 6)).mp (h1 (34, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 33)).mp (h4 (34, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 48)).mp (h3 (34, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 5)).mp (h4 (34, 5, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 17)).mp (h4 (34, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 18)).mp (h3 (34, 5, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 20)).mp (h2 (34, 5, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 34)).mp (h1 (34, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 40)).mp (h3 (34, 5, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 48)).mp (h3 (34, 5, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 10)).mp (h4 (34, 6, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 18)).mp (h2 (34, 6, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 40)).mp (h4 (34, 6, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 48)).mp (h4 (34, 6, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 6)).mp (h3 (34, 9, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 9)).mp (h3 (34, 9, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 10)).mp (h3 (34, 9, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 18)).mp (h2 (34, 9, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 5)).mp (h4 (34, 10, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 24)).mp (h3 (34, 10, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 34)).mp (h4 (34, 10, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 40)).mp (h3 (34, 10, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 34, 0)).mp (h4 (34, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 48, 0)).mp (h3 (34, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 12)).mp (h3 (44, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 20)).mp (h1 (44, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 5, 0)).mp (h2 (44, 5, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 12, 0)).mp (h1 (44, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 17, 0)).mp (h4 (44, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 33, 0)).mp (h4 (44, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 40, 0)).mp (h3 (44, 40, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes34_3_6 : List (Nat × Nat) := [
  (64,0x280a288a328c0f03c0f28c9f27c0a0280f03c0a27c9f0288d2349d2340a288a10288d2808d2340f234a027c9f27c8d0240a0289e03c0a27c9f2789d0408d2349a234102709b0408d2688d2640a02809),
  (64,0x4dd304d9354c1364d5304c1304d1314c1304bd334c12f4c5323c8ee3acf13a0f13c4e93c0f13a0f13c4e93c4f13a0f03c0ef3b814234102348d0408d234150409e278150280a03c0f0280a0280a2909d),
  (64,0x4d9363ad373ad363acf04dcf03c1373c0f04d8f13aceb3acf04c0f03c1303c0f04c12f4c1363c4ee501404d9374dd364d9374dd304d9354c1304c13a501344e5314d9364d9374d9374d9374dd374fd31),
  (64,0x3c1303c0f04c0f03c1304bd304d9304c12f3c4ee4c1303acf03b8f03c0f03ad364d8eb4dceb4d8eb3c1373c0f04dcf03c1363c4eb3aceb3c1303c0f04c0f03c1304bd304d8f13b8eb3c0ee3c0f03c0eb),
  (64,0x6dda2689c06c1b0691dd6e9b06c1b0691a36ddb76dda368dbe6ddb7689a2689b06c1a4771a368ceb3c1b73c0f03c0eb4d9363ada23ad363ada23ada43c1a23c0f0688f03c1364bcf13aceb4c0eb4bceb),
  (64,0x289f2789d8060180600802007fe517fe557e5f9951f97fdff802007fe52949ff7fe537e6527fdff802007fe52949f99460180601805f977dba6e9de68db76ddb76c1b06c1b0689a2689b06c1a2689a2),
  (64,0x3c0f04c0f14c1303c4f03c1300408d2349e03c0a028a40280a2880f27c0a2348d2340a2880a2349e27c9e2349c234142348d2780a0280f0280a28ca30280a2340a2808d03c8d2809f27c8d0240a0280f),
  (64,0x4bcf13aceb4c0eb4bceb3c1303c0f04c0f03c1304bd304d9304c12f3c4ee3c0ee3c0eb4d9373ad373c1373c0f04dcf03c1364bcf13aceb4c0eb4bceb3c1303c0f04c0f03c1304bd303c4ee3ad373c537),
  (64,0x6ddb74d8f03c1363c4f03c1304c0f03ada2689a2688eb3ad304bceb3c1303c1303c1304bcf04d8f03c1363c4f03c1304c0eb3c0ee3c0f03c0eb4d9363ad373ad363ad373ad353c1373c0f04dcf03c136),
  (64,0x276007fe00949ff7fe00949f99e601801ff7e6557fdff94df994e52949ff7fe007fe527e6516ddb0689a26c1a46dda36dda2689a26e9b76c1b0689a2689a2775ba6c1b06f9a4691ba6f9a36ddb768dbe),
  (64,0x4c1303c4f13c0f04c0102348d2780f0280a2900a028a203c9f0288d2348d028a20288d2789f2788d2708d0508d2349e0280a03c0a028a328c0a0288d028a02340f234a027c9f234090280a03c0a27c9e),
  (64,0x4c0eb4d8eb3acf04c0f03c1303c0f04c12f4c1304c1364d8f13b8ee3c0ee3c0f03c0eb4d9373acf04dcf03c1374d9363c4eb4c0eb4d8eb3acf04c0f03c1303c0f04c12f4c1363b8ee3c0eb4dcf13c130),
  (64,0x4c1306e9b73c0eb689a2689a23ad304d8eb4c12f3ad304bcf04c0f04c0f04c12f3c1363c0f04d8f13c0f04c1303acee3ad493c0ee3c0f03c0eb4d9363ad373ad363acf04dcf03c1373c0f04d9363c4eb),
  (64,0x802527fdff802527e68480601801ff7e5ff7fe537e6547e6527fdff801ff949f9945b76c1a26c1a46dda36dda26e9b76c1b0689a2775ba6c1b0691a36ddb768dbe6ddb73c1363c0f04d8f13c0f04c130),
  (64,0x3c29c3c0f04d9364bd353ace83ad363ad2f3ad2f3ad2f4bcf03bcf03c12f3c0f04bd2f3a1364bd354bd2f3a0102348d2780f28ca3290a328ca203c9f2808d2348d288a22888d2789f2788d2708d801ff),
  (54,0x802518025294e53802527e6846ddb06ddb0691b76f9b76f9363c0f04d9a43c0f04bd2f3c1363c0f04d9353c0f04bd364bd2f3d8f03bcf03c0f03ad363a0eb3a4f03bcf0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 6)).mpr
    (E19Case5Ordered.W034.verify 3 6 codes34_3_6 (by decide +kernel))

private def codes44_12_0 : List (Nat × Nat) := [
  (64,0xb0b0b4b4b3b3b2b3b3b3b3b0b0b0b2b1afafafb1b0b0afb1b0b0b0afae29434348473f26264626261b43261b261b2326424343202042424526261c1c3f3f2626),
  (64,0x3f43434343b02626261b26434343433f3f2020423f423f3f2626262626423f202626261b26264343433f3f202020423f4242423f3f42af3f262626263fb3b3b0),
  (7,0x23423f3fb0263f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 12, 0)).mpr
    (E19Case5Ordered.W044.verify 12 0 codes44_12_0 (by decide +kernel))

private def codes34_5_34 : List (Nat × Nat) := [
  (28,0x3d1655942c2c0b00981c09826738f455d573d10a3d109070260b0b02c01c0982607026)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 34)).mpr
    (E19Case5Ordered.W034.verify 5 34 codes34_5_34 (by decide +kernel))

private def codes44_3_20 : List (Nat × Nat) := [
  (21,0xb80a6003b80a600368606059605967610801030303)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 20)).mpr
    (E19Case5Ordered.W044.verify 3 20 codes44_3_20 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked34_3_6
  · exact checked44_12_0
  · exact checked34_5_34
  · exact checked44_3_20

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes44_5_0 : List (Nat × Nat) := [
  (64,0x6d6f6e6e6e6e6e6a6a6b6a6b6a6d6a6d696a6c6b6a6a6a6a690d101a1a130d1a0f0f0f1a1616180d1a191816131816170d160d150d14131211100f0f0f0f0f0f),
  (64,0x787775757575756f7675756f76756f7675747474746e736e6e706e6e6e6f6f7070706a6a6b6a6b6a6a706a706a6f6a6a6a6f6a726a7171716e6e706e706e6f6e),
  (64,0x6a6a6b6a6b6a6a70706a7e6a6a7c6a7d6a7171716e6e70706e6d6d7c6e6e6e6e76747474747b767475756f78757a7a78787875756f7575756f7875756f797577),
  (64,0x817070816f81816f817d816e6e6e70756a787575706a757575786a756a7474748074787581817881787e75757875757e757778776e806e6e706e6e7f7c707070),
  (64,0x76807676706e6e7b6e74706e6e706e6e6e7b6e747070878774747b8674747b746f8581817e81856f6e6e7373846e6e706e6e836e836f6f70707081817e818281),
  (64,0x6abb71717171bc6e6e70706e12127c6e6e6ebb6ebb6e75757575750f750f0f6e6e6e6e6e6e740f0f740d137575817581817575756e6a6a6e6e6e0f6e80768076),
  (64,0x6e747074136e6e6e6e0f0f0f700f0f0f0f0f7075757575757474741375167a75757575750d0d770d0d126e6e6e6e6e7f7c7070707f6a6a6a6a706a6a6a6a7d6a),
  (64,0xf0f6a6a0d8113751281810d7512756e6a6a6e6e6e74760f7875756f0f75756f0f0f0fc37575756f0f750f0f0f747474c4c374746e6a6a6e6e6e6a6a6a6b6e6e),
  (64,0x736e6e6e6e6ec77f7c7070706a6a6a706a6a6a6a7d6a71717182716e6e70706e12127c6e6e7c6e7d6e6e10757575750f756e0f6e6e6e6e6e6e130d816f136f6e),
  (64,0xf7474c9c37474746e6a6a6e6e6e6a6a6a6b101010106e6e6e747074136e6e6e6e0f0f700f0f6e6e707575757474747413751675757575750d160d0d0d136e6e),
  (64,0x111381811312110f0f0f0f0f80766e130d816f136e0f6e6a130d81137581810d1375756e6a6a6e6e6e74744976760f7875756f0f750f0f7875756f0f75750f0f),
  (45,0x4949d7d8d7d80f0fc3c34949c4c4d80f0f0fc3c3c9c3d7c3c4c3c4d6c3d7c4c3c3c3d649138181d01513131212)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_5_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 5, 0)).mpr
    (E19Case5Ordered.W044.verify 5 0 codes44_5_0 (by decide +kernel))

private def codes34_9_18 : List (Nat × Nat) := [
  (64,0x5f98861d65595405954052540619855f97e5f9855f98551cf83b8ee3c4f149cf1498f11745818c6318c6318c63368da1506519454198541785e1505e1785e178da368da1785e18c6318c651505e1505e),
  (64,0x1785e368da3685e17a329a2338c2348ca328d2308cdcb72db9731aa739cb6e5aa6a906419b93c4f13c5655017e6a97e6a906419053c4f1500ee419064197e5f8f1614f1418f150165501405f9476157e),
  (64,0x18c6318cda3685c1945417854178da368da9a23472daa3c5064197e3c4f13c4ee4197e614f1498ee418f1614f14986318c63194541785e1785e1745818c6318c6318cda3685417065150661505e1505e),
  (38,0x41906374dca4e92172929a23472d063c5064197e3c4f13b9065f9853c4ee418f1614f118c6318c651785e1745818c63)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 18)).mpr
    (E19Case5Ordered.W034.verify 9 18 codes34_9_18 (by decide +kernel))

private def codes34_6_18 : List (Nat × Nat) := [
  (64,0x8721b86e1b6d9ad6b5ee6b5726b5124491246112461725c9124491242d0b449124499e5c97242d124611b448310c4310c4ce33cce338d10c431338c60c4370dcc2308c20dc37308c2308d0334cd0e0cd),
  (64,0x42d120c431338ce30837308c20c431338310dcc2308cd86e1e8721b6b5ec6b5d2449184491242d0b44912449184491842d12460310c4ce338c20dc37308c20dcc30c431338310dc37308c20dccd3421c),
  (24,0x44912a9112440ce338c2390c286e1c6b5ad4491242d184490b42d1244912)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 18)).mpr
    (E19Case5Ordered.W034.verify 6 18 codes34_6_18 (by decide +kernel))

private def codes34_5_20 : List (Nat × Nat) := [
  (64,0xa2cb55595b56d565655905c172bc17060b55595b56d565655905c172bc17060b5839cb559565595b56d565595b56d5655956565595655956d5b559595650240906418fe3f81705caf05c182d41706018),
  (4,0x2d0b42bcaf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 20)).mpr
    (E19Case5Ordered.W034.verify 5 20 codes34_5_20 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked44_5_0
  · exact checked34_9_18
  · exact checked34_6_18
  · exact checked34_5_20

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes34_9_10 : List (Nat × Nat) := [
  (64,0x368da3685436059150561506a16c54158db164d8368da368d9164d9150541505835c54158d5150d4164d8164d7164d6164d5164d43505d1605b16c591505c16c541585a164591505815c541585515053),
  (64,0x51d785f9785e1405014059540525405f5775f97e5f9475dd7e5f97e51d775dd825dd476057e5f97e601475fd475e17e5e1785dd783c9243c8f13c5233c5223c4f1484f1480f14805d1605d1605b374dc),
  (64,0x68db0689a2689b0689a268da36c1b0691b03c4f13c5066a1a43c4f168da36c1a2689a26c1a2689a2689a36c1a368da4414f13c506501065f97e3c5773c5063c506488f13c4f1501405f9475dd7e5f97e),
  (64,0x158541705b1505636c59360da368da364593645415054160d71505635454350593605935c593585935459350d48a62b8ae298ba2b8b2298b62c8a62b8aa298a62972dcb6c1a26c1b96c1b06c1a368da3),
  (64,0x5f97e3c5773c5063c5223c52241922480f13c5203c5203c4f2418f13c5773c4f1488f1419223c4f1480f13c45d1605b164541a85b158db1505835c56354d4174581745816cdd370da368da1505c16454),
  (64,0x15054160d71505635454350593605935c593585935459350d48a62b8ae2a8a6298a6769d9cb72db0689b0689b96a1b0691b06c1a46926f6c0f13c4f1419a8690f13c57e3c4f13c506489203c4f150106),
  (64,0x484f13c4f259565418f13c5773c4f1419223c5773c4f13c45d1605b164541a85b158db1505835c56354d4174581745816cdd370da368da1505c16454158541705b1505636c59360da368da3645936454),
  (64,0x35cd6354d48ae2e8a62b8ae298a6769d9cb72db0689b06e5b06c1b0419066c0f13c4f1419a86c1a43c4f13c4f15dd064197e3c4f14197e3c4f150165419064197e5f8f15dcf1418f1419225f8f15dcf1),
  (26,0x419065f90641947419225f9205dd77482a55dcdd3729115e9017057364dba3c5c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 10)).mpr
    (E19Case5Ordered.W034.verify 9 10 codes34_9_10 (by decide +kernel))

private def codes34_9_9 : List (Nat × Nat) := [
  (64,0x5d5765d9765d445138501144534c450fc4514851138411384e134501244b1404714049144501404713c4e12c4b1384e1344c12c4a11449120451144711845114440fc410fc410fc3f10c42104400fc3e),
  (64,0x5d975579565dd795dd3d4f53d55979559765d9765dd765dd785795e57d565595e5597d5dd775f1775e5774f53d4f5795dd56559565ed795e5795e956559565e5765d9765d9775dd765dd755d9765e177),
  (64,0x8922488e22885a66c1b068da368da668db0689a2689b06c1a2689a268da36c1b06c1a46c1a46d5a3558ea6915e559b0689a24f53d4f5a26895668956689a36c1a368da4691b06917768d56559563a976),
  (64,0x89224891a66c1a46c1a4711563a9a4558ea5d956558ea5d9765d55e559773a9774f53d4f57b3a9563a9563a9765d9755d9765e1775d9775d84513850114450fe248a22588e2489e23892248962689624),
  (57,0xf73a8ea3b1755d62589224699b06c156558ea6c1a47115655976559563a9765d975578f74f556559773a9774f53d4f5563a9565d9775dd765dd765dd765dd761144e140451143f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 9)).mpr
    (E19Case5Ordered.W034.verify 9 9 codes34_9_9 (by decide +kernel))

private def codes34_5_18 : List (Nat × Nat) := [
  (64,0x56d6559d5b59959589595655956561584f43e4f4408f4418fa3f8fa41d073f9053f907418b4098b22c8b32c826098af2bc1b06cb12c41b0ac2b2c4b10ac290ac2b2c4b10ac2b09c2d0982606c1b06c1b),
  (64,0x2c41b0ac2b856628420784a15841cb72dea731aa739aa4190656506418fa56d5941906565064195b56d064190656559584fe419064195b56d655955b56d6556d6256561565625655958d585615b56d5b),
  (64,0x56d5b56d064196256559564b22c8b3098b10acb12c4b12d0260981b2c42b4190656506418fa56d06564fe4196156d5b56d064196256559565612c8b22cc262c42b0acb12c42b0a4b109cb40982606c1b),
  (21,0x106418b22c8b32bcb12d4b12c4b141906565064195b419593f906)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 18)).mpr
    (E19Case5Ordered.W034.verify 5 18 codes34_5_18 (by decide +kernel))

private def codes44_3_12 : List (Nat × Nat) := [
  (64,0xa51510a51025160600ab8b8060a5160600a0a51510a51026051600ab8b80a51525252605951616251515961515f61606008080c0b0b0a020906080807060605),
  (16,0xb80ab8b8060a5fb80ab8b80a5160600a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 12)).mpr
    (E19Case5Ordered.W044.verify 3 12 codes44_3_12 (by decide +kernel))

private def codes34_10_24 : List (Nat × Nat) := [
  (45,0xcc4f53d330cc1c86f330cc1b13d4f4cc330721bccc3306c8e1ab4f53d4f5405cd3d4f53d42d0b449123c4cc1c86f330cc1b0761c0761bc6b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 24)).mpr
    (E19Case5Ordered.W034.verify 10 24 codes34_10_24 (by decide +kernel))

private def codes34_5_40 : List (Nat × Nat) := [
  (1,0x1c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 40)).mpr
    (E19Case5Ordered.W034.verify 5 40 codes34_5_40 (by decide +kernel))

private def codes34_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 48)).mpr
    (E19Case5Ordered.W034.verify 3 48 codes34_3_48 (by decide +kernel))

private def codes34_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 48)).mpr
    (E19Case5Ordered.W034.verify 5 48 codes34_5_48 (by decide +kernel))

private def codes34_9_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 6)).mpr
    (E19Case5Ordered.W034.verify 9 6 codes34_9_6 (by decide +kernel))

private def codes34_10_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 40)).mpr
    (E19Case5Ordered.W034.verify 10 40 codes34_10_40 (by decide +kernel))

private def codes34_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 48, 0)).mpr
    (E19Case5Ordered.W034.verify 48 0 codes34_48_0 (by decide +kernel))

private def codes44_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 40, 0)).mpr
    (E19Case5Ordered.W044.verify 40 0 codes44_40_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked34_9_10
  · exact checked34_9_9
  · exact checked34_5_18
  · exact checked44_3_12
  · exact checked34_10_24
  · exact checked34_5_40
  · exact checked34_3_48
  · exact checked34_5_48
  · exact checked34_9_6
  · exact checked34_10_40
  · exact checked34_48_0
  · exact checked44_40_0

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes34_5_5 : List (Nat × Nat) := [
  (64,0x5495555d525495154952559565595254556549545515254955551525495555152555545515455154549525495354552544fd3f4fd3f4fd05cac2b0ac2b0ac2a8ab2acaa05c180601705c1705c1705c16),
  (64,0x54952555575495254998545525495255956559525555154551559565595154954551525495555152549555515255554551545515454952661515495266551549535455254d5154551545985615856152),
  (64,0x81605729b16c5b86e1b86e1b86e1e6695aa6a9aa711c471156558fd3f4fd3f4fd3f4fd3fd52549525495455154559563f4fd3f4fd3f4fd3f4ff559563f4fd3f4fd3f4fd3f4ff56158561585595666956),
  (64,0x544f0544f03f4fd3f5003f5523acfd3acfd3acfd3acfd3acf63f4f03c1543c0f0571543f4fd3f5003f5523fcfd549515455105cac2b0ac2b0ac2a8ab2acaa2b20e81605816058165f97a5e9760581605),
  (64,0x2b0ac2b0aa2acab2a8ac97e5e97a5d815b86e1b8799b83f4fd3f4ff3f4fd3f4fd3fd56558fd3f4fd3f4fd3f4fd3fd563f4fd3f4fd3f4fd3aceb3d8eb3f4eb3c0eb3f4fd3f4fd3acfd3ad563acfd3acfd),
  (64,0x3f4eb3d9583acf63ad563bcf03acfd3acf03acfd3f4eb3f4eb558eb3f5513c0fd3f6833f5523f4eb3f4eb3f4eb3f4eb3f4eb3d8fd3c1543c0f0590f0550fd3f6833f5523f4ff3f55254551544172b0ac),
  (64,0x799b86e1b83fcfea7cfe3fea03fa9f3fa9f3f8fea7cfe3fcab2b0ac2b0ac2b0aa2acab2aa5f97a5e976056e1b86e1e66e0fd3f4fd3fcfd3f4fd3f4ff559563f4fd3f4fd3f4fd3f4ff559563f4fd3f4fd),
  (7,0x25f97a5e975b86e1b8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 5)).mpr
    (E19Case5Ordered.W034.verify 5 5 codes34_5_5 (by decide +kernel))

private def codes34_6_10 : List (Nat × Nat) := [
  (64,0x448f0449685bd6f5a1685a10b3c0eb4350d449123c0f04310c430310c4c10c4310c8c60c4b82e0c2308b80dc37308c2308b82e0380e0b82e0b8308c22e0b80cc332e0310c4312e0b82e0380dc310c431),
  (64,0x2e0c2308b82e0370dcb82e0382e0b80ccb82e0c22e0b80ccb80c4310c4350c4b82e0b80cc332e21c86e1e86e1e6b9b76ddb76b5b26ddb76ddb26c8f0448eb448eb3c1125a0f03c1683c1123c1125a0f0),
  (64,0x6b1b26c9b26ea6e448f03aceb3c1125a0f05a1123c0f0448eb448eb3c1125a0f03c1683c1123ad123acf0449683c0f05a1123c0310c8c20dc37308c20dcc3308330c4310c4c30c431304310c4c60c4b8),
  (64,0xc4c10c8d10c431318312e0b8308c22e0372e0b80e0b82e0b8308b82e0332e0310c4c20c4312e0b80c8382e0b887a758721b86e1e87a1b87a75879b76c9b76b1b26c9ae6ddb76b5ba6e9b26ddb76c9b2),
  (64,0x3c1685a0f06dcf0448eb3acf05a0f0449683c1685a1683aceb3c0f03c10b3c0f0448f05a0f03c1125a0f042cf03c1123c1683c0f0449683c0f00c43131832308370dcc2308c20cc310c4c20c4310c431),
  (64,0x3bcf03c1123ad123acf03bcf03c11244cf03c1134310c3aceba368d318c6308d0340c2308c330cc20ce8ca30c2308c330cc330e1b86e1c8721b86e1e87a1b86e1e6ddb76b9b76ddad6ddb76c8f0448f0),
  (23,0x21b87a1b9d6669d1b77b1b7aadac448f03c10c430f0448f03c10c430f0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 10)).mpr
    (E19Case5Ordered.W034.verify 6 10 codes34_6_10 (by decide +kernel))

private def codes34_5_17 : List (Nat × Nat) := [
  (64,0x55956599665755d575515455d5455d54551559565459c545515595655951561585615e561565595f559665995d5755d545515455155956559515455605c180601705c1705c1806018078180601806018),
  (64,0x5459c545565455183a0a8260e83a0e83a0781e0a82a0781e07699b1741d0699a66a9c66a9aa6c5565595156158699a66a9aa575aa6a95154551545565595155956545585615e5615e579585595e57d56),
  (52,0x414fe5595655956561585615e5615657d563f95d3f8fe5455154556559515595655951559565455856158579585595f559663f95d3f8fe59951545515455155956)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 17)).mpr
    (E19Case5Ordered.W034.verify 5 17 codes34_5_17 (by decide +kernel))

private def codes44_17_0 : List (Nat × Nat) := [
  (64,0xa03a2b803a2766ea2a2320a0a0332036e32a2525252525270596e6e706e6e596e747070a161a2a2a2a26f81a061a2a2a2a2a27081a081a1700e32010a080a03),
  (29,0xa2766e320a6ea2a2320a6e6ea2a26e320a3232036e32320a6e6e0a03a2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 17, 0)).mpr
    (E19Case5Ordered.W044.verify 17 0 codes44_17_0 (by decide +kernel))

private def codes34_3_33 : List (Nat × Nat) := [
  (48,0x7f9c34f93e4f9a14f93e4f9a14f93e4f93e04c8d035fe7f9fe70dc370de470d3e4f93e4f93e6853e4f93e4f95053d3e4f93e4f93e4f8132348d03404)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 33)).mpr
    (E19Case5Ordered.W034.verify 3 33 codes34_3_33 (by decide +kernel))

private def codes34_10_34 : List (Nat × Nat) := [
  (5,0xce33cce338cf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 34)).mpr
    (E19Case5Ordered.W034.verify 10 34 codes34_10_34 (by decide +kernel))

private def codes34_6_40 : List (Nat × Nat) := [
  (2,0x3d03d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 40)).mpr
    (E19Case5Ordered.W034.verify 6 40 codes34_6_40 (by decide +kernel))

private def codes34_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 48)).mpr
    (E19Case5Ordered.W034.verify 6 48 codes34_6_48 (by decide +kernel))

private def codes34_10_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 5)).mpr
    (E19Case5Ordered.W034.verify 10 5 codes34_10_5 (by decide +kernel))

private def codes34_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 34, 0)).mpr
    (E19Case5Ordered.W034.verify 34 0 codes34_34_0 (by decide +kernel))

private def codes44_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 33, 0)).mpr
    (E19Case5Ordered.W044.verify 33 0 codes44_33_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked34_5_5
  · exact checked34_6_10
  · exact checked34_5_17
  · exact checked44_17_0
  · exact checked34_3_33
  · exact checked34_10_34
  · exact checked34_6_40
  · exact checked34_6_48
  · exact checked34_10_5
  · exact checked34_34_0
  · exact checked44_33_0

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := E19Case5Combined0.checked
