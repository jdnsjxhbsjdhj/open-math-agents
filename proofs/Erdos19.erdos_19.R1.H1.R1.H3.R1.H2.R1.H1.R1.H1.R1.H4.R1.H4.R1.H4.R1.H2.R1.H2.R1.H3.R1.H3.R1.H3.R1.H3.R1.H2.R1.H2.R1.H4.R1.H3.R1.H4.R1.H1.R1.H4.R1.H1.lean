import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(34, 5, 6), (34, 5, 24), (34, 5, 33)], C k

private def H2 : Prop := ∀ k ∈ [(34, 5, 10), (34, 18, 0), (44, 10, 0), (34, 9, 20), (34, 9, 33)], C k

private def H3 : Prop := ∀ k ∈ [(34, 12, 0), (34, 10, 17), (44, 3, 6), (34, 6, 33), (44, 3, 17)], C k

private def H4 : Prop := ∀ k ∈ [(34, 5, 9), (34, 6, 17), (44, 3, 5), (34, 20, 0), (44, 3, 24), (44, 24, 0), (34, 10, 36), (34, 5, 36), (34, 3, 40), (34, 5, 3), (34, 6, 5), (34, 9, 5), (34, 10, 3), (34, 10, 9), (34, 33, 0), (34, 40, 0), (44, 3, 48), (44, 36, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 40)).mp (h4 (34, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 3)).mp (h4 (34, 5, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 6)).mp (h1 (34, 5, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 9)).mp (h4 (34, 5, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 10)).mp (h2 (34, 5, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 24)).mp (h1 (34, 5, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 33)).mp (h1 (34, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 36)).mp (h4 (34, 5, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 5)).mp (h4 (34, 6, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 17)).mp (h4 (34, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 33)).mp (h3 (34, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 5)).mp (h4 (34, 9, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 20)).mp (h2 (34, 9, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 33)).mp (h2 (34, 9, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 3)).mp (h4 (34, 10, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 9)).mp (h4 (34, 10, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 17)).mp (h3 (34, 10, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 36)).mp (h4 (34, 10, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 12, 0)).mp (h3 (34, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 18, 0)).mp (h2 (34, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 20, 0)).mp (h4 (34, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 33, 0)).mp (h4 (34, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 40, 0)).mp (h4 (34, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 5)).mp (h4 (44, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 6)).mp (h3 (44, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 17)).mp (h3 (44, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 24)).mp (h4 (44, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 48)).mp (h4 (44, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 10, 0)).mp (h2 (44, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 24, 0)).mp (h4 (44, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 36, 0)).mp (h4 (44, 36, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes34_5_6 : List (Nat × Nat) := [
  (64,0x2b0aa2b0ac0ac2b2a8aa0acae2b0ac2a8ac2a8ac2b8ac2b0ac064192a8aa064ae2b8ad2b0ac2a8ac2a8ac2b8ac2b8ad2b0ac2b0ac2acab2a8aa2a8ab2b8ab2b8ad2ac2b2a81c06c1b064190641906819),
  (64,0x5695a55559565523acf6409023acf63acfd3acf03f4fd3f5013f4fd3acfd3aceb3f4f03f4fd404fd3f5003f4ff3acfd3aceb3f4eb3acf63c0f03bcfd3f4fd3fcfd3f81c070ab2acb02acab2bcab2acac),
  (64,0x555525555955559565555555a585525495254952549555655556559555555695a5555956552549525495856d5b5495255559549525495254955565555655955552549525495254955565555655955555),
  (64,0x565593acf03c0fd3acfd3acfd3acf03c0eb3aceb3c0f0564fd54952548eb3c0f03f4eb3f4eb3f4eb3c0f03aceb3acf03c1593f552549525615b56d5b56d645915b5495255559549525499b5655254952),
  (64,0x7a5ba6dda8695aa6e9ba72dba6a9b76a1b76a9aa7a1e76a9aa6a9a56a9aa715a96a5a93acf03c0fd3acfd3acfd3acfd3acfd3c0f03f4eb3acfd3acfd3acf03c1b73f5523f5003f552549525495256555),
  (64,0x2a8ac2b8ae2b4ac2b0ac2acab2a8aa2a8ab2b8ab2b8ad2ac2b2a81c2b0ac2b0ac2b0ac8521381a6181e0681e0681a069820781a5e81a6081a1484e5e97a0681a0781a0669dba6e9cb6ddb7695aa6e9ba),
  (64,0x548fd400fd548eb3acfd3aceb3c1593c0f0565553c0f056955565593f5525481c070ab2acb02acab2bcab2b0ac2a8ac2b02b0acaa2a82b2b8ac2b0aa2a8ac2b8ac2b019064aa2a8192b8ae2b4ac2b0aa),
  (64,0x3f4f03c0fd3aceb3f4eb3f4eb3c0f0564fd548fd9b4fd549523c0fd3acfd3c0f03f4eb3acfd3acfd3acf03c1593f552548eb3c15b3acfd3acf03acfd3f5523f4fd3acfd3c1593c0f0419553c0f0584fd),
  (64,0x79daa799e76a9e66e9aa79db73f4eb3aceb3c0f03f4eb3aceb3c0f06dcfd548fd400fd549523f5b73c0fd3aceb3acf03c0fd3aceb3acf03c1593f5523f5003f552548eb3c0f03f4eb3f4eb3f4eb3f4eb),
  (64,0x2a8ab2b8ab2b8ad2ac2b2a81c2b0ac2b0ac2b0ac84e6181e0681e069825e81a0797a06982068521397a7a97a5e97a5e819ba6dda56e9ba6a1b76a1a579dba6e9a86a9ba6dda86ddaa6a9e879daa6aa70),
  (64,0x3c0f0565553c0f056955565593f5525481c070ab2acb02acab2bcab2b0ac2a8ac2b02b0acaa2a82b2b8ac2b0aa2a8ac2b8ac2b019064aa2a8192b8ae2b4ac2b0aa2a8ac2b8ae2b4ac2b0ac2acab2a8aa),
  (64,0x564fd3f59b3f5525495256cf03c0fd3acf03f4eb3f4eb3f4eb3acf03c1593f552548eb3d95b56cf056cf03c1063acfd3acf03acfd548fd3acf0564f03c106554fd3f5013f552548eb3f4eb3aceb3c159),
  (64,0x3c0f06dcfd3f59b3f5523f5003f5523fcfd548ff3f4fd3f5b73acf03f4eb3acf03c0fd3aceb3acf03c1593f4fd66cfd54952548eb56ceb418f03c0fd3acfd3acfd3acf03c0fd3acfd3acfd3aceb3c0f0),
  (64,0x2b4ab2b4aaa16139860781a069825f81e0697a069820685213a161384e5e97a06819ba6dda56e9ba6dda56e9ba6a9b76a1b76a9aa7a1e76a9aa6a9ba6dceb3c0fd3aceb3acf03c0fd3f4eb3aceb3adba),
  (64,0x3bcfe3fa9fa7cff3f8fe2d0b42acaba24ab2acaf2acac2b0aa2b0aca20b52a8aaa20ae2b0ac2a8aa2b0ae2b0aca1e872a8aaa1cae2b8ad2b0ac2a8aa2b0ae2b8ad2b0ac2b0ab2acaa2a8aa2acae2acae),
  (64,0x3c0f06dcfe3fa9fa7cff3f8fe3acf03f8eb3aceb3c0f03fa9f3aceb3aceb3fcf03c2a7a80fea98fe3fa9f9b69fa7cff3f8fe3fcf63c0f03d8eba7cf03c0fea7ceb3d8eb3f8eba7ceba7ceb3d8fe3c0f0),
  (51,0x21381a069825f97aae81aad97a5d81a6081a1384e5e97a5d97a5e6ddba6dde779dba6e9a86a1ba6dda86dde77a1e7aa9e679de63acf03c0fea7ceb3aceb3adba)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 6)).mpr
    (E19Case5Ordered.W034.verify 5 6 codes34_5_6 (by decide +kernel))

private def codes34_5_24 : List (Nat × Nat) := [
  (64,0x559590981705c170620e83a0e8560a729a6699cb7195b56d56559595595656d5b559565595956d5b5595656d5b5595655959564f4409064201705c2605c1805c170841705c1705c17098180601e0601b),
  (20,0x2bd565595b56d56559565642605c1705c185595656d5b55956)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 24)).mpr
    (E19Case5Ordered.W034.verify 5 24 codes34_5_24 (by decide +kernel))

private def codes34_5_33 : List (Nat × Nat) := [
  (35,0x15e579574295f5795f5795f57a5f85a16699d1745a66995e579575795e57d5e5795e55d5e57c210b8210842e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 33)).mpr
    (E19Case5Ordered.W034.verify 5 33 codes34_5_33 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked34_5_6
  · exact checked34_5_24
  · exact checked34_5_33

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes34_5_10 : List (Nat × Nat) := [
  (64,0xac2b2a8aa0acae2b0ac2a8ac2a8ac2b8ac2b0ac064192a8aa064ae2b8ad2b0ac2a8ac2a8ac2b8ac2b8262b01c0982c070260981b06c2a06c1b0ac2b0ac2b0ac2b0ac190642a064190a4190a02609c26),
  (64,0x5495258d635496156562565595855a569615495254952549523acf63d1023d0eb3acfd3acfd3f4fd414fd3f5043aceb3f4fd3d0fd3f4f43f5033aceb3d81c098ab2acb02acab098ab2acac2b0aa2b0ac),
  (64,0x6a0f03f4eb3acf03c0eb3aceb3c0f03f4eb3f4eb3f4eb3c0f03aceb3ad5b56d5b5955b5895254952589595499b58559589595855a58552549525815b56d5b56d655915b5495258959549525496256552),
  (64,0x81a068361183e1083dba6dda56e9ba6dda8695ba6e9a8695cf739cb725a5695cd731cc6a5a869da5695a56a5cb3c0fd3aceb3acf03c0fd3aceb3ad5b56d5b5895254952585595656158552549526a552),
  (64,0x64aa2a8192b8ae2b4aa2b826070262acab2acab2acac2b0aa2b0ac0ac2b2b0ac2b0aa2b0ac2b0ac064192a8192b8ad2b0ac2a8ac2a8ac2b8ac2b8262b2138421281a06982069821484e1384a068420d),
  (64,0x3c0f03f4eb3f4eb3f4eb3f4eb3f4f03c0fd3aceb3f4eb3f4eb56cf056cf0418eb3acfd3f5623f5523f5043aceb3c1593c106584f0584fd548fd3d0fd548eb2acab2c0262a82b0acaa2a82b2b8aa2b819),
  (64,0xacac2b0ac2a8ac2b0ac2b019064aa064ae2b4ac2b0aa2b0aa2b0ae2b0ae098ac84e0681a609ce06826606ddba6dda8695a96e9ba6a1a86e8eb3c0f03f4eb3aceb3c0fd3aceb3acf03c0fd3aceb3aceb),
  (64,0x3acf056cf0418eb3acfd3f5623f5523acf0564f0419613c1613f4fd3d0fd549523acab2acb0098aa0ac2b2a8aa0acae2a8ae064192a8aa064ae2b8ad2a8ae0981c098ab2acab2acab2b0ac2a8ac2b02b),
  (64,0x2a8ae2b61381a069821084a06981b76e9b7695ba6e9a83c0eb3c0f03f4fd3aceb3aceb6e8eb3c0fd3aceb3c0f03f4eb3aceb3ad5b3ad063c0f03f4eb3f4eb3f4eb3c0f03f4eb3f4eb3f4eb3ad5b56cf4),
  (36,0x3acf0414eb3aceb3c0f0421043aceb3aceb3d8ab2acb32bcaaa20b52a8aaa20ae2a8aea2a8a2a8aaa28ae2b8ad)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 10)).mpr
    (E19Case5Ordered.W034.verify 5 10 codes34_5_10 (by decide +kernel))

private def codes34_18_0 : List (Nat × Nat) := [
  (64,0x3a0e83a0e83a02f2348d23404234042348d04c8d2340d0109e0c4312783b028102789e0ec102789e0ec0f0286c028310c476278310c49e054313080a028c23080a01004010310c46f03c720ec6f0280a),
  (64,0x4493d4f9314f9164f5124493e4f93e455154f53d5c8ee449124493e4f93e4f93d4f93e4f53d5414f4f93e4f93e4f9925c1464f53d4f53e4f5345c91f478ee45915454f445512449104b52d3b92c3b8ee),
  (64,0x278310c4150c53d449124493d3b9123a13d4f93d3a09e278102789e0286c028763089e0c4312783b0289e2780f028310c431054313080a029fe7d23886e1b7fa1b861c374dd9761d870dd97613d44912),
  (40,0x2789e2793e4553d449124f9154f4ee4493e4f93d4f93d234042348d2789e2789e1d88d0108d234132340d0109e0c49e0ec9e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 18, 0)).mpr
    (E19Case5Ordered.W034.verify 18 0 codes34_18_0 (by decide +kernel))

private def codes44_10_0 : List (Nat × Nat) := [
  (64,0xacaaaaabaaa9a6a9a9a6a9a8a7a7a6a6a62943433d403c3f23261b40261b261b442640434323204242263d261b3f261b3e2641403c3c3f261b3f1c3e3d3d3d3c),
  (64,0x203f3fa83fa63f263c263e263f261b2626433f23204220423fa82626263c26261c3e2643aa2626261b3c2626433f202020423f3f3f3fa62626262626adaaa7a7),
  (64,0x3f3fa63f3f3f3f3f3fa62323442323d4d444d3aaaa263c263f3f203f3f3f26263c263c264343aa3f261b2643433f2342203f261b3f26261b3f2626263c26423f),
  (4,0x3f232342)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 10, 0)).mpr
    (E19Case5Ordered.W044.verify 10 0 codes44_10_0 (by decide +kernel))

private def codes34_9_20 : List (Nat × Nat) := [
  (64,0x709cb72db96a9564f93e4f9565597e5f9565593e4f9564f93e559565597e5f93d4f53e4f93e559565597e5f93d3e0ee419283a845370da3685415045160581146717458160581505c194541506617066),
  (54,0x374dc3685c171564f93e4f956559565f8f14f445370da15054114dc368545593e4f93e559565597e3c53d114dc3685415045370da1522f8d62f8d62f8be318c5cb709c2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 20)).mpr
    (E19Case5Ordered.W034.verify 9 20 codes34_9_20 (by decide +kernel))

private def codes34_9_33 : List (Nat × Nat) := [
  (37,0x2356995e5793e4f93e4f93e13a328c9a670da6699a65793e4f9574f93e4f93e5793e5784e1043f18c6318c6318c63)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 33)).mpr
    (E19Case5Ordered.W034.verify 9 33 codes34_9_33 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked34_5_10
  · exact checked34_18_0
  · exact checked44_10_0
  · exact checked34_9_20
  · exact checked34_9_33

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes34_12_0 : List (Nat × Nat) := [
  (64,0x1e87a218861e87a21483208822088221081200801f87d20c8220882208821f4821e8812007a1e87f1f87e1e87e1e87e1e87e1e87a1f87a1f47d1f07d1f47a1e87a1f07a1e87a1f07a1e87b1e87a1e479),
  (64,0x419064accf33cce314c5330cc348d233cce338e733cce33883390e4390e41f8cd33480334cf338ce330e43907a334cc3307e1fc7a314c5314c51e889224832088220882208831f48821c7d220871f47d),
  (64,0x5595655993651565595664d5647d2c459154550b42d064491d4610b419064191d46d184690b42d124190b42d124611a461184ad1b4491244906461154611d44918469184451842d064751b4350d41906),
  (64,0x559566c5b244956449565795e579565595655997595655955e5795f55956559956559364d936515655993651565595664d565795e57956559565599759565659655795e57d56559566559564d9364d94),
  (64,0x9064390a4290640699cb699b1755a6755a6699ab6adb66b5ad729a6729a66adab6adab6a9aa6c5ab6adab6adab6ad12419566c556559b66b5ad6a95e579a6559566adab6a9aa559aa6c5b1559566c5b1),
  (64,0x338e43907a334cc1f87f314c53147a3147a330cc33cce39ccf33883390e41f8cd200cd1f8cf338cc3907a334cc1f87a314c53147a3147a912429164590a4290a4591645916459164290a449124190e42),
  (64,0x6c506559b144906559934490655993559565595642d0b44912461125795e455565595647518449124611a559564451864d945595655911445935595664d0d330d2348ce33cce338e4390e43347f33cce),
  (64,0x33cce314cc348d2338cf338ce390e4390cd33cce338e4390cd330c5314c5314c51e8cf338cf338c5330cc33cce39ccf33883390e433480334cf338cc390cd330c5314c5314c51ea4490e42905cb6a9a6),
  (64,0x314c5314c8314c890a4490a42699cb69912419565595e449565595e449565595e4555e579155795e559565595642d0b44912579155595e455565595647518449124695655994559565595655956558ce),
  (23,0x11241905474cc348d2338cf338ce390e4390cd33cce338e4390cd330c5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 12, 0)).mpr
    (E19Case5Ordered.W034.verify 12 0 codes34_12_0 (by decide +kernel))

private def codes34_10_17 : List (Nat × Nat) := [
  (64,0x4f58a6398a6358a6298c4f53d4f58b6298945915449183a92a449113a8721d4cf338ce33cce338cc3306c3906b1b0e51b0e41ac6c1d06b1b46f330cc330741b4ca1b06c1d8751bc6b1b0701b0741ac6b),
  (64,0x6b5ab6adb56d5ab4f53d3a9183a93d3a93e4f5ab629b54f5b44f5b34f53d3a9184f53e4f54c4f4ea468ea3a9184f4ea4f93d5318a6313d4f53d629914f93e4f93e4f53d4f59063d4c5314c6298c4f53d),
  (64,0x6313d4f5113a93d3a8cf338ce1ac6c3906b1d06b1c87533cce33cce338cc3306c3906b1b0e51b0e41b0741b46f330cc330741b4ca1b06c8e2388f2378e23d8e23c8de3b8e2388e9ad6adaf6d5b56adc2),
  (64,0x1ac721d4cf338cf338ce330cc3906b1b0e41b06f330cc3306c8e2388f2378ea388ddad6adaf6d5b56ad3d3a9183a93d3a93d4f4ea460ea4f4ea4f93d5313d3a91a3a8ea461113a8ea4f4ea4f93d460ea),
  (58,0x3dd12448ea4751233cce338cd392958fa388e23c8de386b5ab4f93d4f4ea4613d4f93d4f4ea4613d4f93e4f9154f54c4f51a3a8ea4613d4f93e4f53d4618c4f53d4f4cf338ce1ace4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 17)).mpr
    (E19Case5Ordered.W034.verify 10 17 codes34_10_17 (by decide +kernel))

private def codes44_3_6 : List (Nat × Nat) := [
  (64,0x2025f03b50303030302b503b5b50ab5b502b502b5030303c0b503030302600a03036102030303b5b5b5b5b502b560575761615c61575f606060575f57030302),
  (64,0xa03c103030301620361610a0a02025fb50303030301b50303b5b50ab5b502b502b50303c8b503030303020e60600a0a0a03c103030301620303025f61610a0a),
  (44,0xa030a0203030a0202c8c0c801c80a03030361020303b50303b50301b5b5b5b5b5b502b50e01016860600a0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 6)).mpr
    (E19Case5Ordered.W044.verify 3 6 codes44_3_6 (by decide +kernel))

private def codes34_6_33 : List (Nat × Nat) := [
  (64,0x74dd55c17045515455154551547d1e45570455150bcce338c50bc2f33a6799a1785dd5755d374dd3759d67557045970455745c1705cd705d1705cd1f479164542f0bc2f338ce33cce314c53142f0bc2f),
  (2,0x86619)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 33)).mpr
    (E19Case5Ordered.W034.verify 6 33 codes34_6_33 (by decide +kernel))

private def codes44_3_17 : List (Nat × Nat) := [
  (54,0x1b8030c01b8b8b86403b8b80cb8030c01b8b8b8640303b8b80363b90cb803030c01b8b80303b803b965654e59596363636463635963)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 17)).mpr
    (E19Case5Ordered.W044.verify 3 17 codes44_3_17 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked34_12_0
  · exact checked34_10_17
  · exact checked44_3_6
  · exact checked34_6_33
  · exact checked44_3_17

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes34_5_9 : List (Nat × Nat) := [
  (64,0x5515405cac2b0ac2b0ac05c170841705c1705c17094180601e0601e0602407c180601e06018060180781806023088210842107c1f07c2005c170781e05c1d07c1d05c170781707817074170581d05c16),
  (64,0x545525515454952575525495c5495355154551545815e5795f5595657956549525755d549525495d545525495255956559525715154551559565595154954551525495d551525495c5515254d5455154),
  (64,0x559515455c5495454954549525495d549525715254d54551545715457154559563f4fd3f4fd559563f4fd3f4fd5815e5795f5595e559525495d575525495257551549525495655952571515455655956),
  (64,0x699a6725c8695c6695a56c5b16c5c66c5b16c5b1719b1711a5695a5711c4711c6719c471da771dc4711c6711c6711c4559563f4fd3f4fd69d5e6995e559525495d695525495254952549565495154556),
  (64,0x550f03c15c550172b0ac2b0ac2b20e81605816058160e83a0e83a0e8160582a0582a0d8160582a05816058160c8160b82a0b8160582a0a81609826088160581605699b16c5b86e1b869da5699ca699ca),
  (64,0x3f556558fd3f4fd3f556558fd3f4fd3f4eb578eb3d8eb3c0f03acfd3acf03acfd3f4fd574fd548fd410eb3f4eb3acfd3acf0544f03c156544f03c15c3f4fd3f5043f5523acfd3aceb3f4eb3acf63c0f0),
  (64,0x3f4eb3c0eb3f4fd574fd548eb3f4eb3acfd3acf0544f03c1563c0fd3f55d3f5523f4eb3f4eb3acfd3aceb3d8f0550f03c1643c15405cac2b0ac2b0ac83a058160581605699b16c5b86e1b8558fd3f4fd),
  (49,0x105415044210440e0e8160581605815a66c5b86e1b8559563f4fd3f4fd559563f4fd3f4fd559563f4fd3f4fd3acf65795f578eb3d8eb3c0ef3c0f0558eb)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 9)).mpr
    (E19Case5Ordered.W034.verify 5 9 codes34_5_9 (by decide +kernel))

private def codes34_6_17 : List (Nat × Nat) := [
  (64,0x5b96e5b96e5b16c5b16e4611a45915449184610f461194650f44912445180c4310c431338cf338ce330cc0dc37308c20dc370dcc23083730c39334cc330cc0e4cb328c2328310c4310dc370dc370dc37),
  (64,0x6b5716bdab5c56e5b9184490f4491843d1843d184496b4611243d124610f4610f461125ad725c9725c96c5b1715a96c5b16e5b96a6496e6756e5b96c5b16e5ad725c9725b16c5b1715a96c5b16c5b96e),
  (64,0xdcc3330cb0c431338370dcc20dccd0e61886e1b8761e87a649921e86e1a862188821d86e1e879d46b5ad7b5ab6adaf7b1ec7adec6adb66d9ad6bdab6bd184490f4491843d1843d185b9185ad125ad72),
  (64,0x6b5af7b1ad6adec449184610f43d6e44918461184490f4491843d1843d185b9185ad125ad1243d0f4616e4496b46172455124491843d184617143d125b96e5b9124496e444310c4ce338c20dc37308c2),
  (64,0x6b518449184550f43d184491846115461154490f4490f4610f461124551243d0f461124617245572455124490f4611843d125b912448310c4ce338c20dcc2308cc0c43133837308cd8766486a1b87a1e),
  (25,0x11c4491ca91124759d4751233cce338ce308e4308c233219876648621b879ad)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 17)).mpr
    (E19Case5Ordered.W034.verify 6 17 codes34_6_17 (by decide +kernel))

private def codes44_3_5 : List (Nat × Nat) := [
  (64,0x5151514f5155515d5a5b515159595158585151545155515d51555c545b5a51515959515858575652525255525255525554525252514f525251535251504f4f01),
  (64,0xb50303b8b5035bb501b5030352b50352b552b5070e010c030303035151030301b5b559b558565652b803030303b503b501b55e57525252525252525951515959),
  (64,0xb8b8510303b8b8035b06b5b50303b8b5035bb501b5030352b50352b552b5070e010c030303035151030301b5b559b55856565252b8b8b8510303b8b8035b06b5),
  (30,0xb807b85bb5b5b85b0103030703d5d50701b803030303b503b501b55252b8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 5)).mpr
    (E19Case5Ordered.W044.verify 3 5 codes44_3_5 (by decide +kernel))

private def codes34_20_0 : List (Nat × Nat) := [
  (64,0x699a6699a6739565595e5795e57d5e5795f5795e559565595657d5f57956558f44792c45915454f4455064490f4090643c1c09826208320c82105c1705c170bc2f0bc2f0c82f05c170c43105c3106037),
  (31,0x3b0ed5e455155795655826208320c81705c170983205c175595605c1705c1705e429161786e1b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 20, 0)).mpr
    (E19Case5Ordered.W034.verify 20 0 codes34_20_0 (by decide +kernel))

private def codes44_3_24 : List (Nat × Nat) := [
  (11,0xa0a0a0a0ab80a590d0c0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 24)).mpr
    (E19Case5Ordered.W044.verify 3 24 codes44_3_24 (by decide +kernel))

private def codes44_24_0 : List (Nat × Nat) := [
  (9,0xa2a2b0a2a24a3a4a32)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 24, 0)).mpr
    (E19Case5Ordered.W044.verify 24 0 codes44_24_0 (by decide +kernel))

private def codes34_10_36 : List (Nat × Nat) := [
  (3,0x11f3c873)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 36)).mpr
    (E19Case5Ordered.W034.verify 10 36 codes34_10_36 (by decide +kernel))

private def codes34_5_36 : List (Nat × Nat) := [
  (1,0x1c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 36)).mpr
    (E19Case5Ordered.W034.verify 5 36 codes34_5_36 (by decide +kernel))

private def codes34_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 3, 40)).mpr
    (E19Case5Ordered.W034.verify 3 40 codes34_3_40 (by decide +kernel))

private def codes34_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 5, 3)).mpr
    (E19Case5Ordered.W034.verify 5 3 codes34_5_3 (by decide +kernel))

private def codes34_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 6, 5)).mpr
    (E19Case5Ordered.W034.verify 6 5 codes34_6_5 (by decide +kernel))

private def codes34_9_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_9_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 9, 5)).mpr
    (E19Case5Ordered.W034.verify 9 5 codes34_9_5 (by decide +kernel))

private def codes34_10_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 3)).mpr
    (E19Case5Ordered.W034.verify 10 3 codes34_10_3 (by decide +kernel))

private def codes34_10_9 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_10_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 10, 9)).mpr
    (E19Case5Ordered.W034.verify 10 9 codes34_10_9 (by decide +kernel))

private def codes34_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 33, 0)).mpr
    (E19Case5Ordered.W034.verify 33 0 codes34_33_0 (by decide +kernel))

private def codes34_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked34_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (34, 40, 0)).mpr
    (E19Case5Ordered.W034.verify 40 0 codes34_40_0 (by decide +kernel))

private def codes44_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 3, 48)).mpr
    (E19Case5Ordered.W044.verify 3 48 codes44_3_48 (by decide +kernel))

private def codes44_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked44_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.certificate_spec (44, 36, 0)).mpr
    (E19Case5Ordered.W044.verify 36 0 codes44_36_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked34_5_9
  · exact checked34_6_17
  · exact checked44_3_5
  · exact checked34_20_0
  · exact checked44_3_24
  · exact checked44_24_0
  · exact checked34_10_36
  · exact checked34_5_36
  · exact checked34_3_40
  · exact checked34_5_3
  · exact checked34_6_5
  · exact checked34_9_5
  · exact checked34_10_3
  · exact checked34_10_9
  · exact checked34_33_0
  · exact checked34_40_0
  · exact checked44_3_48
  · exact checked44_36_0

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := E19Case5Combined0.checked
