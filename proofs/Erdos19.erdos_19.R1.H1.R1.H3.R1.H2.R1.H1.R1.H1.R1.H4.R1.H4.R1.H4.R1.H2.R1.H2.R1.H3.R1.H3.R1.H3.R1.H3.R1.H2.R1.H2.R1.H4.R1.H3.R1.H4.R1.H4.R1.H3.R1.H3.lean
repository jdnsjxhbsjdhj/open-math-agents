import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1

namespace E19GeometryCompactOther3Group30

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(26, 6, 6), (26, 5, 17), (116, 3, 17), (116, 6, 20)], C k

private def H2 : Prop := ∀ k ∈ [(26, 3, 3), (116, 3, 9), (26, 9, 17), (26, 18, 0), (116, 3, 20)], C k

private def H3 : Prop := ∀ k ∈ [(116, 5, 6), (26, 6, 12), (206, 5, 0), (116, 12, 0)], C k

private def H4 : Prop := ∀ k ∈ [(116, 6, 9), (116, 3, 5), (206, 6, 0), (206, 9, 0), (26, 6, 18), (26, 9, 24), (26, 3, 33), (26, 3, 34), (26, 3, 36), (26, 3, 40), (26, 3, 48), (26, 5, 3), (26, 5, 33), (26, 5, 34), (26, 5, 36), (26, 5, 40), (26, 5, 48), (26, 6, 3), (26, 6, 5), (26, 6, 33), (26, 6, 34), (26, 6, 36), (26, 6, 40), (26, 6, 48), (26, 9, 3), (26, 9, 5), (26, 9, 6), (26, 9, 33), (26, 9, 34), (26, 9, 36), (26, 9, 40), (26, 9, 48), (26, 24, 0), (26, 33, 0), (26, 34, 0), (26, 36, 0), (26, 40, 0), (26, 48, 0), (116, 3, 24), (116, 3, 33), (116, 3, 34), (116, 3, 36), (116, 3, 40), (116, 3, 48), (116, 5, 3), (116, 5, 24), (116, 5, 33), (116, 5, 34), (116, 5, 36), (116, 5, 40), (116, 5, 48), (116, 6, 3), (116, 6, 5), (116, 6, 33), (116, 6, 34), (116, 6, 36), (116, 6, 40), (116, 6, 48), (116, 24, 0), (116, 33, 0), (116, 34, 0), (116, 36, 0), (116, 40, 0), (116, 48, 0), (206, 17, 0), (206, 18, 0), (206, 20, 0), (206, 24, 0), (206, 33, 0), (206, 34, 0), (206, 36, 0), (206, 40, 0), (206, 48, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 3)).mp (h2 (26, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 33)).mp (h4 (26, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 34)).mp (h4 (26, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 36)).mp (h4 (26, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 40)).mp (h4 (26, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 48)).mp (h4 (26, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 3)).mp (h4 (26, 5, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 17)).mp (h1 (26, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 33)).mp (h4 (26, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 34)).mp (h4 (26, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 36)).mp (h4 (26, 5, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 40)).mp (h4 (26, 5, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 48)).mp (h4 (26, 5, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 3)).mp (h4 (26, 6, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 5)).mp (h4 (26, 6, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 6)).mp (h1 (26, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 12)).mp (h3 (26, 6, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 18)).mp (h4 (26, 6, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 33)).mp (h4 (26, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 34)).mp (h4 (26, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 36)).mp (h4 (26, 6, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 40)).mp (h4 (26, 6, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 48)).mp (h4 (26, 6, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 3)).mp (h4 (26, 9, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 5)).mp (h4 (26, 9, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 6)).mp (h4 (26, 9, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 17)).mp (h2 (26, 9, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 24)).mp (h4 (26, 9, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 33)).mp (h4 (26, 9, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 34)).mp (h4 (26, 9, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 36)).mp (h4 (26, 9, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 40)).mp (h4 (26, 9, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 48)).mp (h4 (26, 9, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 18, 0)).mp (h2 (26, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 24, 0)).mp (h4 (26, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 33, 0)).mp (h4 (26, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 34, 0)).mp (h4 (26, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 36, 0)).mp (h4 (26, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 40, 0)).mp (h4 (26, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 48, 0)).mp (h4 (26, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 5)).mp (h4 (116, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 9)).mp (h2 (116, 3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 17)).mp (h1 (116, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 20)).mp (h2 (116, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 24)).mp (h4 (116, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 33)).mp (h4 (116, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 34)).mp (h4 (116, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 36)).mp (h4 (116, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 40)).mp (h4 (116, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 48)).mp (h4 (116, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 3)).mp (h4 (116, 5, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 6)).mp (h3 (116, 5, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 24)).mp (h4 (116, 5, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 33)).mp (h4 (116, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 34)).mp (h4 (116, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 36)).mp (h4 (116, 5, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 40)).mp (h4 (116, 5, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 48)).mp (h4 (116, 5, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 3)).mp (h4 (116, 6, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 5)).mp (h4 (116, 6, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 9)).mp (h4 (116, 6, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 20)).mp (h1 (116, 6, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 33)).mp (h4 (116, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 34)).mp (h4 (116, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 36)).mp (h4 (116, 6, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 40)).mp (h4 (116, 6, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 48)).mp (h4 (116, 6, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 12, 0)).mp (h3 (116, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 24, 0)).mp (h4 (116, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 33, 0)).mp (h4 (116, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 34, 0)).mp (h4 (116, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 36, 0)).mp (h4 (116, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 40, 0)).mp (h4 (116, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 48, 0)).mp (h4 (116, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 5, 0)).mp (h3 (206, 5, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 6, 0)).mp (h4 (206, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 9, 0)).mp (h4 (206, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 17, 0)).mp (h4 (206, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 18, 0)).mp (h4 (206, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 20, 0)).mp (h4 (206, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 24, 0)).mp (h4 (206, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 33, 0)).mp (h4 (206, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 34, 0)).mp (h4 (206, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 36, 0)).mp (h4 (206, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 40, 0)).mp (h4 (206, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 48, 0)).mp (h4 (206, 48, 0) (by decide))

end E19GeometryCompactOther3Group30

namespace E19GeometryCompactOther3Group31

/-! Check one small group of Case 5 profiles. -/

private def codes26_6_6 : List (Nat × Nat) := [
  (64,0x55aad68ab55aad68ab55ab156b359acd56ab55aa552b554aa562b155aad5aad55acd66ab55ad156ab572b558b359ab566ac592a552b158aa552b0572a55eae56ab154ab54aa554a9),
  (64,0x592ad56ab5f2f57abd5e2a552b554aa562a954ac566b356ab55aa9552ed76b65b2cd66b45a2e952a954acd66ad59ae572a954aad56ad56aad56ab5c2d96cb65bad956ab5a2d156b3),
  (64,0x54b59acab55aad56ab55aad7abd5eaf17ab55aac56ab558ac584bd60b056ab55db097ac160ad56ac056ab576c05db0152b35eaf552a954aa57ea95daed52a959acd5aad5cacd66b8),
  (64,0xc6aa564a9c62a552b254acd678a59acd678a552cd74b359e2966b3c4aa552ab55aad538c54aa564a955aaf14ab59acf14aa59e2d56abc52ad578955acd66b354aa564a954e2552b2),
  (64,0x55e2d56ab55ab55aab582b320ad562d964b459acf14b35a62566b359ad56abf58ab566b356ab567895a2c166b356ab56789562c962b057b097cc26163d538c54aa564a954aa5538e),
  (64,0x58ab552a95aad57ea954ac552a958ac572aa56ab55ae0552b55aad5b2d964b25a2cd678a59ad56abf58ab566b356ab567895a64552b554aa552b158aad56ad56ab720aa56ab55aab),
  (64,0x54ac562b359ad168b459acf14aa59ae572b45a2cd66b45a2cf12ae54aa556ab55af5d8b55faa56aa954afd52b55fab566b356ab55b8954aa556ad55af57abd5eaf5d8af5aad57eb1),
  (64,0x5aad57eb55aac56ab558ac726ad56ab726ad56ab56cb65badd68c0603016ab55fac55ac056ab568bc5f2f178bc57e4952a954ac562a954aa552b158aa5acb65b2d964b654ad952a9),
  (64,0x5ebb15eaf58ac578bc5e65725945e2f15ebc5e2bf24b65b2c56cb658ac562c160b0562b158af57abd763b16ab55fafd76bb5aad56abf5aaf57abd5eaf5d8af5aad57eb158ab576bb),
  (64,0xc52cd678954aa556ab552ad56ab55ac344ab59e2552a954ac952ab55e2956ab59acd66ab55e2956abc4aad66b359e2742b3582a552b254aa712a9592a556ab55aad56ab55aad7abd),
  (64,0x59e2966b3c4ad312b359acf12b35aad57eb156acd66ad56acf12b4582cd66ad56acf12ac592c560af54aa552b254acd678a59aa552aa552a552a9592a566b3c52cd66b359acd66b3),
  (64,0x56b816cb25a2cd66b35aad57eb156acd66ad56acf12b4c8aa56aa954aa562b155aad5aad56aaf20aa56ab55aacd1aad578b55aad60ab55ab55aab582b320ad5668d58ac5b2c968b3),
  (64,0x55aad56ab582b956b55fab552a954afd52b9552b55aaa56ad57ead59acd5aad59e255b8954aa556adc82b556ad55ac156b55aafd62b156aa552b554aa552b158ae554ad56ab572aa),
  (64,0x54aa562b154ad168a954ac562a9552a954d65b2d964b659acd68b459acd52b654aa552b158acd66b45a2d166b359e2954b359e2572b95a2d1739159acd68b459e255ca954aad54ab),
  (64,0x6b35956ab55aad56ab58ac56cb65b2c562b15a2d182b1d22d57ead5dad56b9356ad56abf58ac55abb5dad56ab55aac5639356ab55b9356ad96eb4603016ab55fac55ac056ab568a9),
  (64,0x54ac952a9592a5678a59acd66b3c52cd52a954e3b1aa955aaf16aa55aad658a54aa564a954ac952ab55e2956b359aad578a55aaf12ab59acd64aa59acf16a954ac952a9c4aa564a9),
  (64,0xc82a95aad56ab16cb6592c968b359e2966b4c4acd66b259acd6ab55fac55ab359ab55ab3c4ad160b359ab55ab3c4ab164b1582bd84c2612f984c2c7aa552b254aa564a954aa552a9),
  (64,0x58ac55aa954ad552a954ac562aa56ab55aaa56ad964b459acd6ab55fac55ab356ab568a954ad56abf54aa562a954ac562ab55ab55aadc82a95aad56aad578b55aad56ad56aad60ac),
  (64,0x5a2d166b45a2a552a958ac552ab55e2d54ab55af57abd763b16ab55fafd52a95aaa552bf54ad56abf5fab566ad56ab552b554aa57ea955aad5aad55af57abd5eaf57aec57ad56abf),
  (64,0x5aad562b15b2dd6abf58af178bc5f64b1ebc5e2bd78bc57e4952a958aa552b158aa552a954ac562a96b2c96cb65b2c96ca954ad96cb254aa562a954ac562b35a2d168b3c52a966b9),
  (64,0xc4ef564adc4ab164b1582c164aa592ad56ab55aad7abd5ebb15eaf58ac578bc5e64978bc5e2bf24b65b2c562b160ac57abd762d57ebb5aad57abd5eaf57abd762bd6abf58ac576b5),
  (51,0x63164b45a2cb14b2552c95ad6552e170ab55ab556ab592b5acaa5c2e170b855aad5aad55aad56ab55aa958b25a62b13bd592cb1389592c95aaa)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 6)).mpr
    (E19Case5Ordered.W026.verify 6 6 codes26_6_6 (by decide +kernel))

private def codes26_5_17 : List (Nat × Nat) := [
  (36,0x4928d24a3c228944a250a8941834929546925128b0aa3c228942a25060d4aa35129548a35028942a0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 17)).mpr
    (E19Case5Ordered.W026.verify 5 17 codes26_5_17 (by decide +kernel))

private def codes116_3_17 : List (Nat × Nat) := [
  (12,0x158571585615455154571585515455)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 17)).mpr
    (E19Case5Ordered.W116.verify 3 17 codes116_3_17 (by decide +kernel))

private def codes116_6_20 : List (Nat × Nat) := [
  (10,0x8bd0e3bcef49525438ef4950e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 20)).mpr
    (E19Case5Ordered.W116.verify 6 20 codes116_6_20 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group30.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked26_6_6
  · exact checked26_5_17
  · exact checked116_3_17
  · exact checked116_6_20

end E19GeometryCompactOther3Group31

namespace E19GeometryCompactOther3Group32

/-! Check one small group of Case 5 profiles. -/

private def codes26_3_3 : List (Nat × Nat) := [
  (64,0x602402010500402010082c160100804020a008040401000001209050240004040180e01008040207008080000030180201020140201008040205008080801018080001008000200),
  (64,0x820020202024120907830120c00804140a0080402080080402010502802020582c140a02004020404004020401004080105008000e0681c0e010081c0e02038080207010001209),
  (64,0xa8542a150a82412090483c180c0884428080502812090604c100a09824120906024260805028140b0582c0c0709024120907830221100804140a008040201008280201010282001),
  (64,0xc04c100a0982c1618050040209048241e180c060020105028020100804020a00804040a0b8040208008080801008281401008080401000002c070101c0400048040201008001000),
  (64,0x800000e070743a1d0d06802010d86c020100804020700804041b0e004021b0080808010086834010080804010000034000002402010080400090482012190c8641e180c0281209),
  (64,0x904812090e82402010500402010082c16010082412090783022090484412010082814010080402010082802010102c160a0502c380b00804360100808020400804140a008040402),
  (64,0x2004020a05004040a008040808008100404008280403038543e1f0f8783e1f0f02412090e87434090486828080502814090404c120906024260805028260b058180c1d0984c3613),
  (64,0x7860181805018301805024120904818300c0c060260805028160b0402c160b0502814200b01c1e1806060140800804140a0080804080102412090603c1801008281401008101001),
  (64,0x581038010081010010081004010202412090603c180906004020a0500402010d86c020102004020a05004040b05828140a02004021b0d80402040100408010500806190c8643221),
  (64,0x5828140a100180c1d0e8743a1a0d06826130d86c26130d84c24120381c0e120d8241209048743a1a0d024121a0d004020a05004020100820020100804140a0080404020582c140a),
  (64,0xf87c3e220f0241209048303a1d0d06812090d0682808050281409048243a1d0d024121a09820140a0504c160b0482412090303018110482418110484c100a05028160b0d82c160b),
  (64,0x130743a1a0d068141d0502412090306030090486026080502814130582c160b05028161d0e86836120901c24250e874341a05004020a00804040a0e02004240f87c3e1f0f87c461e),
  (64,0xf87c3e1e150a83a1d0e874341a0e874341a1406c361b150a83a1d140b4502a150a8582a1406c361b1406432190c8ac30160c0a43029150a83018140a452281387c3e1f0c8643219),
  (64,0x2010080402024120c0500402040081002010200408040600818020604c18040201008040f87c3e1f0c8643c190c8784c1d0e868341a0f87c32190e874341a0d8543e1f0f87c3e1e),
  (64,0x207c3e1e06024120c0d028160b0982c162c0d84c120906068140100810020102028080100810020102004081e0d810360402030080402010082106020181309830100a01020040c),
  (64,0x6020181309830100a01020040c02010080402024120a00804080102004020400810080206030260c02010080402078340d1407834080606c261a04028040801030260c020100804),
  (64,0x403036130d020140204008181306010080402010180904830340a0582c260b058b0361304824181a05004020400804080a0200402040080408010207836040d8100804020100804),
  (64,0x80408010081002040f06c081b02010180402010082106020181306020140204008180402010080404824180a00804080100804080102010180c0604c18040201008040d034501a),
  (59,0x200407016b8020100000001e0d0343c1a04030361a04028040801030260c0201008040207c3e1e06024120c0d0281613058b0360904830340a008040801008101404)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 3)).mpr
    (E19Case5Ordered.W026.verify 3 3 codes26_3_3 (by decide +kernel))

private def codes116_3_9 : List (Nat × Nat) := [
  (64,0xac280c029154270b42d0ac280a0280682903c1f07c1a0a02807c541501f1501b0682903c1f07c150540c0542407c1e0ac2b0a01a0a40f07c541501f1501a0a40f07c150541f0541e0541507c150781d),
  (64,0x541e075890a4276442909c2e63c1a0a41f0681a07c54150540682963c1f07c54150271519007c0b63c1a0a41f150541501a0a58f07c541501f1500b6380a07d8e02c0a0a02b0a0280a0300a42509c2b),
  (48,0x45e0095df781ed77dec7800f7740f771dd03c26771dd03c0f0300c05415030150900c079ec7800f7740f7addc7740f03c0c0541503015078150540c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 9)).mpr
    (E19Case5Ordered.W116.verify 3 9 codes116_3_9 (by decide +kernel))

private def codes26_9_17 : List (Nat × Nat) := [
  (37,0x361b42a51281b4286d28940da0a36940da0b0a30c2c6d051b4146d05854a2150a85426150a9442a150a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 17)).mpr
    (E19Case5Ordered.W026.verify 9 17 codes26_9_17 (by decide +kernel))

private def codes26_18_0 : List (Nat × Nat) := [
  (21,0xaf57abe9cd168b45a2d1a72be9d4e68b45a2d1772bda2d1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 18, 0)).mpr
    (E19Case5Ordered.W026.verify 18 0 codes26_18_0 (by decide +kernel))

private def codes116_3_20 : List (Nat × Nat) := [
  (5,0x5b1004016c5a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 20)).mpr
    (E19Case5Ordered.W116.verify 3 20 codes116_3_20 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group30.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked26_3_3
  · exact checked116_3_9
  · exact checked26_9_17
  · exact checked26_18_0
  · exact checked116_3_20

end E19GeometryCompactOther3Group32

namespace E19GeometryCompactOther3Group33

/-! Check one small group of Case 5 profiles. -/

private def codes116_5_6 : List (Nat × Nat) := [
  (64,0x20882228822088922889204812348d2048c2308b2088222882208892088b228892208721c87208822148520886214822088220885214822088120481208822088220885214822088420c822108320881),
  (64,0x21494250822088a22882208822288a20889224812048124890240902449020882234822388e2348d2389320882234822088c20881234812489224090244902408f23c822088a228822388e2348d2388c),
  (64,0x21c8721c8f23c962588a2288a2509421c872409024091240962588d2588e2388721c90240912409023c8f258962288a2588e2388d2348e2388e2288e2388a24895248922488f23c822088a2288221894),
  (64,0x2a08229ca7288a62489224090294a520882288822388e288a22389f2909f284a3288a22849f27c9e2809f2789d2709c2709c26c9b26c9b2688824090244902408f2409023c8f264982288a2288721c97),
  (64,0x208a22888222489204a220490294a22388e288a22888c204a22049c270ab2a8a028090240a52888721ca92a4a22888721c90240a529496258a22588e238a22888e27ca427c92248a92a4a228882208a8),
  (64,0x23c8721c8f23c96258a2288a22b094288a228890240a5294a22388e288a221c8724090294a525896228962388e2348d2388c228ae248ad248922488f23c82208a2288a22b0a3288a2288822088a20882),
  (64,0x244962588d234962388e2348d2388e238a4238902408f23c8a2348e2388a2288e27c9f2488f22894208822288a2088a2249c2ac9b2709c26c9b2c4b024090294a524090294a22888721cad2b4af21c87),
  (64,0x294a5288b72889d2a8ab2a8a0280ad294a5288ad220a9220a2288b62d8ad294a5294b5288b4288a22cc9c26c9b26c9b280a02409023c8f23c8a21c8723c8f23c8a2508721c9024091240902c89024091),
  (64,0x20882208822209b26ca02809b26ca0294a92749d26c9b26c9b280a02e8882c888220b3220882d49d2a8aa26cb92a89b26cb12c0ad294a5294ad294a5288a22e0882b4882b4882a4882dca2288a22dca2),
  (64,0x288a221c962588721c96258966759d20882288a22088220882208a12888e238a1288a12859e294a221c87258962599d288822099d674a520882288822388e284a1288a127d9c2c89f6708866c8220888),
  (64,0x7d0a3241fb28df728ca37dc9c27090240a87e9fa7e49228df47d092248907d0a3291f428df87dca328df77d89e281f6279f5260927d0927d1f424892260b2294a2294a267cb56788a21c96258a5678a5),
  (35,0x1ff2a4aa7f8aa7f9fd27090291fa7f09c2709c24090240a82a1fa7e5fa7e9f924892248927d0a328ca37d0a3)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 6)).mpr
    (E19Case5Ordered.W116.verify 5 6 codes116_5_6 (by decide +kernel))

private def codes26_6_12 : List (Nat × Nat) := [
  (64,0x58ac56cb65b349a4b654ac568db6236d68b45a2d188d0682f1a0d058ac57abd5eb097ab55ab296ab5652d576bb6ab557abc5aad562b156aed76b65b37168b46dad55adb58ad968db),
  (64,0x69af57ad3652d56aca5aad56b975aad57ed55aaedaaca652f57ad05e34d6ab558ac55ab55aac562b156ab576bb5b2d994ca5b2d994dc5a2d1b6c86432168b55aac55aad6dad1a0d0),
  (64,0x6432190b45aad562ad56b6d68b158ad96cb6693496cb45a36db6cd6dad168a958ad1b6c46dad168b466b3188b4622ad88d05e34da0b16834179986834162b158ac57abd5eaf57ad3),
  (64,0x5b2a552b158ac568db6dad168b45a2c588b158ac562ca5aad594b556ad56ab55fb556aad56ab5aaca6437190b55aac562ad5aad562b158ab55abb5dad96cca652d96cca6e2d168db),
  (64,0x58ac57abd5eaf57ad369af57ad3652d594b55aad57ed55ab5594bd5eaf57ad369b4178d35aac562b558ac562bb5b32994b6652d562d0682f330d0682c562b158ad96cd25b2d9a4d2),
  (31,0x2c782cae0ac78ad56aac562d66b2d169c66b2d38cd3682f1a6d058af1a0bccc341a0b1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 12)).mpr
    (E19Case5Ordered.W026.verify 6 12 codes26_6_12 (by decide +kernel))

private def codes206_5_0 : List (Nat × Nat) := [
  (64,0x4539393e49444847463942424245444342423e4241403f3f3f3f3f3c3e3d3c393b3b393b3a393939383131313834373635353535353234333230313131313130),
  (64,0x313431595558383855345737563633353555353332514b514b5453443e4447394e4b3b52514b39393b4e395039394e3b4f39394e3a4e4e4d4d3a3b4c4a4b4a45),
  (64,0x4b3b4d6665393962544e4c4d4d4d544e4d543a64636261605f5a5d5a5e5d345d343730303838385c575c363831315b5a55383834383834573736383855315731),
  (63,0x51514b4b34434444474739384a3b6d514b686c6754436a44476b3e4752516a39394e4b494b3b3b6939394e4e3b4f39394e4e424e4e4e4e6862626739544e4d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_5_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 5, 0)).mpr
    (E19Case5Ordered.W206.verify 5 0 codes206_5_0 (by decide +kernel))

private def codes116_12_0 : List (Nat × Nat) := [
  (64,0x5f1766017f5f9795e5795f57a5e97a5e5785d57c5d5735ed785e5795e5735c57a5c5715e9735e5715cd785d5785d5775d5735c5715cd745c5735c5765d5735c5745c5735c5705c9725c1705c5705bd6f),
  (43,0x1775e5815e5795d5795dd7597a5d5d65e9765c9725c9725b6017d5e9735cd715c5735c5705cd715c1725bd6f5bd6f759785d5795d981)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 12, 0)).mpr
    (E19Case5Ordered.W116.verify 12 0 codes116_12_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group30.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked116_5_6
  · exact checked26_6_12
  · exact checked206_5_0
  · exact checked116_12_0

end E19GeometryCompactOther3Group33

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19GeometryCompactOther3Group34

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(116, 6, 9)], Need key

private def H2 : Prop := ∀ key ∈ [(116, 3, 5)], Need key

private def H3 : Prop := ∀ key ∈ [(206, 6, 0)], Need key

private def H4 : Prop := ∀ key ∈ [(206, 9, 0), (26, 6, 18), (26, 9, 24), (26, 3, 33), (26, 3, 34), (26, 3, 36), (26, 3, 40), (26, 3, 48), (26, 5, 3), (26, 5, 33), (26, 5, 34), (26, 5, 36), (26, 5, 40), (26, 5, 48), (26, 6, 3), (26, 6, 5), (26, 6, 33), (26, 6, 34), (26, 6, 36), (26, 6, 40), (26, 6, 48), (26, 9, 3), (26, 9, 5), (26, 9, 6), (26, 9, 33), (26, 9, 34), (26, 9, 36), (26, 9, 40), (26, 9, 48), (26, 24, 0), (26, 33, 0), (26, 34, 0), (26, 36, 0), (26, 40, 0), (26, 48, 0), (116, 3, 24), (116, 3, 33), (116, 3, 34), (116, 3, 36), (116, 3, 40), (116, 3, 48), (116, 5, 3), (116, 5, 24), (116, 5, 33), (116, 5, 34), (116, 5, 36), (116, 5, 40), (116, 5, 48), (116, 6, 3), (116, 6, 5), (116, 6, 33), (116, 6, 34), (116, 6, 36), (116, 6, 40), (116, 6, 48), (116, 24, 0), (116, 33, 0), (116, 34, 0), (116, 36, 0), (116, 40, 0), (116, 48, 0), (206, 17, 0), (206, 18, 0), (206, 20, 0), (206, 24, 0), (206, 33, 0), (206, 34, 0), (206, 36, 0), (206, 40, 0), (206, 48, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group30.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (116, 6, 9) (by decide)
  · exact h2 (116, 3, 5) (by decide)
  · exact h3 (206, 6, 0) (by decide)
  · exact h4 (206, 9, 0) (by decide)
  · exact h4 (26, 6, 18) (by decide)
  · exact h4 (26, 9, 24) (by decide)
  · exact h4 (26, 3, 33) (by decide)
  · exact h4 (26, 3, 34) (by decide)
  · exact h4 (26, 3, 36) (by decide)
  · exact h4 (26, 3, 40) (by decide)
  · exact h4 (26, 3, 48) (by decide)
  · exact h4 (26, 5, 3) (by decide)
  · exact h4 (26, 5, 33) (by decide)
  · exact h4 (26, 5, 34) (by decide)
  · exact h4 (26, 5, 36) (by decide)
  · exact h4 (26, 5, 40) (by decide)
  · exact h4 (26, 5, 48) (by decide)
  · exact h4 (26, 6, 3) (by decide)
  · exact h4 (26, 6, 5) (by decide)
  · exact h4 (26, 6, 33) (by decide)
  · exact h4 (26, 6, 34) (by decide)
  · exact h4 (26, 6, 36) (by decide)
  · exact h4 (26, 6, 40) (by decide)
  · exact h4 (26, 6, 48) (by decide)
  · exact h4 (26, 9, 3) (by decide)
  · exact h4 (26, 9, 5) (by decide)
  · exact h4 (26, 9, 6) (by decide)
  · exact h4 (26, 9, 33) (by decide)
  · exact h4 (26, 9, 34) (by decide)
  · exact h4 (26, 9, 36) (by decide)
  · exact h4 (26, 9, 40) (by decide)
  · exact h4 (26, 9, 48) (by decide)
  · exact h4 (26, 24, 0) (by decide)
  · exact h4 (26, 33, 0) (by decide)
  · exact h4 (26, 34, 0) (by decide)
  · exact h4 (26, 36, 0) (by decide)
  · exact h4 (26, 40, 0) (by decide)
  · exact h4 (26, 48, 0) (by decide)
  · exact h4 (116, 3, 24) (by decide)
  · exact h4 (116, 3, 33) (by decide)
  · exact h4 (116, 3, 34) (by decide)
  · exact h4 (116, 3, 36) (by decide)
  · exact h4 (116, 3, 40) (by decide)
  · exact h4 (116, 3, 48) (by decide)
  · exact h4 (116, 5, 3) (by decide)
  · exact h4 (116, 5, 24) (by decide)
  · exact h4 (116, 5, 33) (by decide)
  · exact h4 (116, 5, 34) (by decide)
  · exact h4 (116, 5, 36) (by decide)
  · exact h4 (116, 5, 40) (by decide)
  · exact h4 (116, 5, 48) (by decide)
  · exact h4 (116, 6, 3) (by decide)
  · exact h4 (116, 6, 5) (by decide)
  · exact h4 (116, 6, 33) (by decide)
  · exact h4 (116, 6, 34) (by decide)
  · exact h4 (116, 6, 36) (by decide)
  · exact h4 (116, 6, 40) (by decide)
  · exact h4 (116, 6, 48) (by decide)
  · exact h4 (116, 24, 0) (by decide)
  · exact h4 (116, 33, 0) (by decide)
  · exact h4 (116, 34, 0) (by decide)
  · exact h4 (116, 36, 0) (by decide)
  · exact h4 (116, 40, 0) (by decide)
  · exact h4 (116, 48, 0) (by decide)
  · exact h4 (206, 17, 0) (by decide)
  · exact h4 (206, 18, 0) (by decide)
  · exact h4 (206, 20, 0) (by decide)
  · exact h4 (206, 24, 0) (by decide)
  · exact h4 (206, 33, 0) (by decide)
  · exact h4 (206, 34, 0) (by decide)
  · exact h4 (206, 36, 0) (by decide)
  · exact h4 (206, 40, 0) (by decide)
  · exact h4 (206, 48, 0) (by decide)

end E19GeometryCompactOther3Group34

namespace E19GeometryCompactOther3Group35

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes116_6_9 : List (Nat × Nat) := [
  (64,0x410f73f4fd3f0fc3e4f73f0fd3f0fc3f4fc3d0f53dcf43e4e739d033f8d9364fe40902370dc3d8fa40102405003fcd9364fe3f4f73f0fc3f4fc3ecf73d0dc370f63e8f83dcf93e0f43d4f73d8f53d0f3),
  (64,0x370fe409023f0fc3f4fc3fd0d3f8fd3dcfc3f0fd3f4fc3f4fb3a0e83a0e8430d9364f6414fd42d0b364d942905364d941500400fd3f4fc3f109420fc3d901364d93d8fd3f0fc404fc41d06364d936505),
  (64,0x4491444cd9364d941508449084210839ce740cfe364d93f902408dc371113e9024410f39ce739d0c370dc3f8fe3f50d434fe3f8fe40902398e6370dc3d90e370dc3d900408fa4090040901409023e8dc),
  (64,0x3d0fe36502370fa40900364d93f8fd3e4fc3f0fd3f0fb3e4f4370dc6c8fa4691a3e51a3d0f53d4f93d4f46c4e739d0c430fe43d1639ce739d0c370dc3f8fe3e8e63f9023a0e83a0e83a10c364d945505),
  (64,0x3f8fd3f0fc3f4fc3f0fb3f4fb6d8d9365b26c8fd6d513364d936500400fd3f5003f0fc364d93f4fc3f0fc418d9364d96d104410fd3f5043f0fc3e4fc3f0fd6ccfc3f0fd3f0f43d4f93d4f43d0f43e4f4),
  (64,0x3e1173e21e3de1d39ce73da1c3e0f786cf88661a3dcf686a193ccfe370fe3e8d96d11244cd9421083f8d9408dc3e902370dc3f8fe3f4e6408e6398dc370dc401023e90240102400dc371023f0fc3f106),
  (64,0x3a0e84350d3d9058890b42d0d4350d8962288a254350d88a25892244350d4150d43505884f7888f788cf73dcf788a213de2288620868f7428f73de1a3da1b3d8e74150d45d1b8721f4350d414f73dcf8),
  (57,0xe749505458e746d1b3a0e88ad058aa2a39d058991b8a51639ce739d0d4362846d174351742d0b46d0b46e1f8721f87d0d4351789d0d43626898f73e0f845cf83de1e3dce83a0e8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 9)).mpr
    (E19Case5Ordered.W116.verify 6 9 codes116_6_9 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group34.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked116_6_9

end E19GeometryCompactOther3Group35

namespace E19GeometryCompactOther3Group36

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes116_3_5 : List (Nat × Nat) := [
  (64,0xc1f00c0300c1f07c0300c1e07803074220842000c0307c030781d054150541c0541705c1905c1705c1805c1905c1b0641b05c1b0501a06817064150541705419060150541705416050150541505014),
  (64,0x5427054150901f0780300c1f07c030781e07404010280a01f00c0307c0300c1e07c1e00c0307c0300c1e00c1d0942609c240981e0942408c0401004010040100300c1f00c0300c0307c1f00c0308803),
  (64,0xac2801004010040a02800c0307c04010040102a068290942900c0307c1f00c0300c1f07c03010040a02807c0300c1f00c030942609c04010040102a068290942900c0307c1f00c0300c1f07c0307815),
  (64,0xac2b0ac2b0a0040102807c04010040102a0940300c1f00c0300c1f07c030a01f0b004010040102a0940300c1f00c0300c1f07c03078270900300c1f07c030781e0742807c1e07c1e074100ac2b0ac2b),
  (64,0xa0270c4310c0290bc250b4270b42d0b8280b42b0ac2b0a0280a01a0a02807c1a0a4250a41f07c0401004010280a00300c1f00c0300c1f07c0306c1706c1a0a4250a41f07c150542709c150902407c1e),
  (64,0x1501a0a41f6158500c0300d856142900c0307c0300c0300c0307c0361d8607c2308d856140300d8500c0300c0308d840ac280a0280ac2b0ac280a0280c0280a0270c0290942909c2b0ac2b0ac280c028),
  (64,0x7742601004771dd08815054100400401026010047700401004054150881505415010040a8040781d0981e074100100406404054150100476c146242909c2909d880b81a0a41f6158500c0300c2907c54),
  (10,0x78025781df781df77810041dd)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 5)).mpr
    (E19Case5Ordered.W116.verify 3 5 codes116_3_5 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group34.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked116_3_5

end E19GeometryCompactOther3Group36

namespace E19GeometryCompactOther3Group37

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes206_6_0 : List (Nat × Nat) := [
  (64,0x828285807e7e7e807e848183828281807e7e7f7e7d7c7c7c7c7c7c7b78737673787a73797878787878777675727272737675747273727072707170706f6e6e6e),
  (64,0x6e9a8f8f7e8f8f8f8f6e9998829393938d97968282828f958d8f8e94938d928e916e826e6e818f8c8d8f908e8e8e8d8f8e8d8c8b7c818a898885828082808786),
  (64,0xa37978a278a17978747a7a79787998a093986e939a9f6e9893938d9696958d88859a809e80879d6e6e8293939a8f828f9c9a938293929b89929b97938f8f8e91),
  (64,0x93966e6e987a6e6e6ea773739da67a9a7a80729a9aa5807b76757a828f7899a671a46e6e6e7aa37a9da672a3a4767a73a3a5a5a376756e6e6e7aa3a47aa37a7a),
  (12,0x71a6aaa6a4a9a398939893a8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 6, 0)).mpr
    (E19Case5Ordered.W206.verify 6 0 codes206_6_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group34.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked206_6_0

end E19GeometryCompactOther3Group37

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19GeometryCompactOther3Group38

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(206, 9, 0)], Need key

private def H2 : Prop := ∀ key ∈ [(26, 6, 18)], Need key

private def H3 : Prop := ∀ key ∈ [(26, 9, 24)], Need key

private def H4 : Prop := ∀ key ∈ [(26, 3, 33), (26, 3, 34), (26, 3, 36), (26, 3, 40), (26, 3, 48), (26, 5, 3), (26, 5, 33), (26, 5, 34), (26, 5, 36), (26, 5, 40), (26, 5, 48), (26, 6, 3), (26, 6, 5), (26, 6, 33), (26, 6, 34), (26, 6, 36), (26, 6, 40), (26, 6, 48), (26, 9, 3), (26, 9, 5), (26, 9, 6), (26, 9, 33), (26, 9, 34), (26, 9, 36), (26, 9, 40), (26, 9, 48), (26, 24, 0), (26, 33, 0), (26, 34, 0), (26, 36, 0), (26, 40, 0), (26, 48, 0), (116, 3, 24), (116, 3, 33), (116, 3, 34), (116, 3, 36), (116, 3, 40), (116, 3, 48), (116, 5, 3), (116, 5, 24), (116, 5, 33), (116, 5, 34), (116, 5, 36), (116, 5, 40), (116, 5, 48), (116, 6, 3), (116, 6, 5), (116, 6, 33), (116, 6, 34), (116, 6, 36), (116, 6, 40), (116, 6, 48), (116, 24, 0), (116, 33, 0), (116, 34, 0), (116, 36, 0), (116, 40, 0), (116, 48, 0), (206, 17, 0), (206, 18, 0), (206, 20, 0), (206, 24, 0), (206, 33, 0), (206, 34, 0), (206, 36, 0), (206, 40, 0), (206, 48, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group34.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (206, 9, 0) (by decide)
  · exact h2 (26, 6, 18) (by decide)
  · exact h3 (26, 9, 24) (by decide)
  · exact h4 (26, 3, 33) (by decide)
  · exact h4 (26, 3, 34) (by decide)
  · exact h4 (26, 3, 36) (by decide)
  · exact h4 (26, 3, 40) (by decide)
  · exact h4 (26, 3, 48) (by decide)
  · exact h4 (26, 5, 3) (by decide)
  · exact h4 (26, 5, 33) (by decide)
  · exact h4 (26, 5, 34) (by decide)
  · exact h4 (26, 5, 36) (by decide)
  · exact h4 (26, 5, 40) (by decide)
  · exact h4 (26, 5, 48) (by decide)
  · exact h4 (26, 6, 3) (by decide)
  · exact h4 (26, 6, 5) (by decide)
  · exact h4 (26, 6, 33) (by decide)
  · exact h4 (26, 6, 34) (by decide)
  · exact h4 (26, 6, 36) (by decide)
  · exact h4 (26, 6, 40) (by decide)
  · exact h4 (26, 6, 48) (by decide)
  · exact h4 (26, 9, 3) (by decide)
  · exact h4 (26, 9, 5) (by decide)
  · exact h4 (26, 9, 6) (by decide)
  · exact h4 (26, 9, 33) (by decide)
  · exact h4 (26, 9, 34) (by decide)
  · exact h4 (26, 9, 36) (by decide)
  · exact h4 (26, 9, 40) (by decide)
  · exact h4 (26, 9, 48) (by decide)
  · exact h4 (26, 24, 0) (by decide)
  · exact h4 (26, 33, 0) (by decide)
  · exact h4 (26, 34, 0) (by decide)
  · exact h4 (26, 36, 0) (by decide)
  · exact h4 (26, 40, 0) (by decide)
  · exact h4 (26, 48, 0) (by decide)
  · exact h4 (116, 3, 24) (by decide)
  · exact h4 (116, 3, 33) (by decide)
  · exact h4 (116, 3, 34) (by decide)
  · exact h4 (116, 3, 36) (by decide)
  · exact h4 (116, 3, 40) (by decide)
  · exact h4 (116, 3, 48) (by decide)
  · exact h4 (116, 5, 3) (by decide)
  · exact h4 (116, 5, 24) (by decide)
  · exact h4 (116, 5, 33) (by decide)
  · exact h4 (116, 5, 34) (by decide)
  · exact h4 (116, 5, 36) (by decide)
  · exact h4 (116, 5, 40) (by decide)
  · exact h4 (116, 5, 48) (by decide)
  · exact h4 (116, 6, 3) (by decide)
  · exact h4 (116, 6, 5) (by decide)
  · exact h4 (116, 6, 33) (by decide)
  · exact h4 (116, 6, 34) (by decide)
  · exact h4 (116, 6, 36) (by decide)
  · exact h4 (116, 6, 40) (by decide)
  · exact h4 (116, 6, 48) (by decide)
  · exact h4 (116, 24, 0) (by decide)
  · exact h4 (116, 33, 0) (by decide)
  · exact h4 (116, 34, 0) (by decide)
  · exact h4 (116, 36, 0) (by decide)
  · exact h4 (116, 40, 0) (by decide)
  · exact h4 (116, 48, 0) (by decide)
  · exact h4 (206, 17, 0) (by decide)
  · exact h4 (206, 18, 0) (by decide)
  · exact h4 (206, 20, 0) (by decide)
  · exact h4 (206, 24, 0) (by decide)
  · exact h4 (206, 33, 0) (by decide)
  · exact h4 (206, 34, 0) (by decide)
  · exact h4 (206, 36, 0) (by decide)
  · exact h4 (206, 40, 0) (by decide)
  · exact h4 (206, 48, 0) (by decide)

end E19GeometryCompactOther3Group38

namespace E19GeometryCompactOther3Group39

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes206_9_0 : List (Nat × Nat) := [
  (64,0xb9b220204eb8254e2020b3b7b2b6b5b2b254204db120b2b42cb3b254204db12054b0202020afadad0b1429ad5757afad0bad0e29ad0b34ae0b0bad0e290eacab),
  (64,0xbbbb471dbfbeb2b2b9bcadad0b0b57b4b457b24e4e4eb7b7b7b2b5b225beb7b2b5b2544d4dbdbb47bb1db3b7b2b9b5b2b22020b6bcbbbbba4ab4b4b4b220252c),
  (16,0xb7b7beb2b7b7b2b5b20ebcad0e370ebd)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 9, 0)).mpr
    (E19Case5Ordered.W206.verify 9 0 codes206_9_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group38.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked206_9_0

end E19GeometryCompactOther3Group39

namespace E19GeometryCompactOther3Group310

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_6_18 : List (Nat × Nat) := [
  (64,0x75665d4ea75345c2d168b45d0d172abdcad168b45cad168e65d599753a9d599753a9dce1743a1d0d172abda2e168bc5c2d172ba1d4e8753a95eaf753a9dced763c1d8e8743bdd0e9),
  (8,0x68b45a2af68b45a2e8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 18)).mpr
    (E19Case5Ordered.W026.verify 6 18 codes26_6_18 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group38.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked26_6_18

end E19GeometryCompactOther3Group310

namespace E19GeometryCompactOther3Group311

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_9_24 : List (Nat × Nat) := [
  (2,0x9449)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 24)).mpr
    (E19Case5Ordered.W026.verify 9 24 codes26_9_24 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group38.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked26_9_24

end E19GeometryCompactOther3Group311

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19GeometryCompactOther3Group312

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(26, 3, 33), (26, 3, 48), (26, 5, 36), (26, 6, 5), (26, 6, 40), (26, 9, 6), (26, 9, 40), (26, 34, 0), (116, 3, 24), (116, 3, 40), (116, 5, 33), (116, 5, 48), (116, 6, 34), (116, 24, 0), (116, 40, 0), (206, 20, 0), (206, 36, 0)], Need key

private def H2 : Prop := ∀ key ∈ [(26, 3, 34), (26, 5, 3), (26, 5, 40), (26, 6, 33), (26, 6, 48), (26, 9, 33), (26, 9, 48), (26, 36, 0), (116, 3, 33), (116, 3, 48), (116, 5, 34), (116, 6, 3), (116, 6, 36), (116, 33, 0), (116, 48, 0), (206, 24, 0), (206, 40, 0)], Need key

private def H3 : Prop := ∀ key ∈ [(26, 3, 36), (26, 5, 33), (26, 5, 48), (26, 6, 34), (26, 9, 3), (26, 9, 34), (26, 24, 0), (26, 40, 0), (116, 3, 34), (116, 5, 3), (116, 5, 36), (116, 6, 5), (116, 6, 40), (116, 34, 0), (206, 17, 0), (206, 33, 0), (206, 48, 0)], Need key

private def H4 : Prop := ∀ key ∈ [(26, 3, 40), (26, 5, 34), (26, 6, 3), (26, 6, 36), (26, 9, 5), (26, 9, 36), (26, 33, 0), (26, 48, 0), (116, 3, 36), (116, 5, 24), (116, 5, 40), (116, 6, 33), (116, 6, 48), (116, 36, 0), (206, 18, 0), (206, 34, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group38.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (26, 3, 33) (by decide)
  · exact h2 (26, 3, 34) (by decide)
  · exact h3 (26, 3, 36) (by decide)
  · exact h4 (26, 3, 40) (by decide)
  · exact h1 (26, 3, 48) (by decide)
  · exact h2 (26, 5, 3) (by decide)
  · exact h3 (26, 5, 33) (by decide)
  · exact h4 (26, 5, 34) (by decide)
  · exact h1 (26, 5, 36) (by decide)
  · exact h2 (26, 5, 40) (by decide)
  · exact h3 (26, 5, 48) (by decide)
  · exact h4 (26, 6, 3) (by decide)
  · exact h1 (26, 6, 5) (by decide)
  · exact h2 (26, 6, 33) (by decide)
  · exact h3 (26, 6, 34) (by decide)
  · exact h4 (26, 6, 36) (by decide)
  · exact h1 (26, 6, 40) (by decide)
  · exact h2 (26, 6, 48) (by decide)
  · exact h3 (26, 9, 3) (by decide)
  · exact h4 (26, 9, 5) (by decide)
  · exact h1 (26, 9, 6) (by decide)
  · exact h2 (26, 9, 33) (by decide)
  · exact h3 (26, 9, 34) (by decide)
  · exact h4 (26, 9, 36) (by decide)
  · exact h1 (26, 9, 40) (by decide)
  · exact h2 (26, 9, 48) (by decide)
  · exact h3 (26, 24, 0) (by decide)
  · exact h4 (26, 33, 0) (by decide)
  · exact h1 (26, 34, 0) (by decide)
  · exact h2 (26, 36, 0) (by decide)
  · exact h3 (26, 40, 0) (by decide)
  · exact h4 (26, 48, 0) (by decide)
  · exact h1 (116, 3, 24) (by decide)
  · exact h2 (116, 3, 33) (by decide)
  · exact h3 (116, 3, 34) (by decide)
  · exact h4 (116, 3, 36) (by decide)
  · exact h1 (116, 3, 40) (by decide)
  · exact h2 (116, 3, 48) (by decide)
  · exact h3 (116, 5, 3) (by decide)
  · exact h4 (116, 5, 24) (by decide)
  · exact h1 (116, 5, 33) (by decide)
  · exact h2 (116, 5, 34) (by decide)
  · exact h3 (116, 5, 36) (by decide)
  · exact h4 (116, 5, 40) (by decide)
  · exact h1 (116, 5, 48) (by decide)
  · exact h2 (116, 6, 3) (by decide)
  · exact h3 (116, 6, 5) (by decide)
  · exact h4 (116, 6, 33) (by decide)
  · exact h1 (116, 6, 34) (by decide)
  · exact h2 (116, 6, 36) (by decide)
  · exact h3 (116, 6, 40) (by decide)
  · exact h4 (116, 6, 48) (by decide)
  · exact h1 (116, 24, 0) (by decide)
  · exact h2 (116, 33, 0) (by decide)
  · exact h3 (116, 34, 0) (by decide)
  · exact h4 (116, 36, 0) (by decide)
  · exact h1 (116, 40, 0) (by decide)
  · exact h2 (116, 48, 0) (by decide)
  · exact h3 (206, 17, 0) (by decide)
  · exact h4 (206, 18, 0) (by decide)
  · exact h1 (206, 20, 0) (by decide)
  · exact h2 (206, 24, 0) (by decide)
  · exact h3 (206, 33, 0) (by decide)
  · exact h4 (206, 34, 0) (by decide)
  · exact h1 (206, 36, 0) (by decide)
  · exact h2 (206, 40, 0) (by decide)
  · exact h3 (206, 48, 0) (by decide)

end E19GeometryCompactOther3Group312

namespace E19GeometryCompactOther3Group313

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 33)).mpr
    (E19Case5Ordered.W026.verify 3 33 codes26_3_33 (by decide +kernel))

private def codes26_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 48)).mpr
    (E19Case5Ordered.W026.verify 3 48 codes26_3_48 (by decide +kernel))

private def codes26_5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 36)).mpr
    (E19Case5Ordered.W026.verify 5 36 codes26_5_36 (by decide +kernel))

private def codes26_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 5)).mpr
    (E19Case5Ordered.W026.verify 6 5 codes26_6_5 (by decide +kernel))

private def codes26_6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 40)).mpr
    (E19Case5Ordered.W026.verify 6 40 codes26_6_40 (by decide +kernel))

private def codes26_9_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 6)).mpr
    (E19Case5Ordered.W026.verify 9 6 codes26_9_6 (by decide +kernel))

private def codes26_9_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 40)).mpr
    (E19Case5Ordered.W026.verify 9 40 codes26_9_40 (by decide +kernel))

private def codes26_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 34, 0)).mpr
    (E19Case5Ordered.W026.verify 34 0 codes26_34_0 (by decide +kernel))

private def codes116_3_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 24)).mpr
    (E19Case5Ordered.W116.verify 3 24 codes116_3_24 (by decide +kernel))

private def codes116_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 40)).mpr
    (E19Case5Ordered.W116.verify 3 40 codes116_3_40 (by decide +kernel))

private def codes116_5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 33)).mpr
    (E19Case5Ordered.W116.verify 5 33 codes116_5_33 (by decide +kernel))

private def codes116_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 48)).mpr
    (E19Case5Ordered.W116.verify 5 48 codes116_5_48 (by decide +kernel))

private def codes116_6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 34)).mpr
    (E19Case5Ordered.W116.verify 6 34 codes116_6_34 (by decide +kernel))

private def codes116_24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 24, 0)).mpr
    (E19Case5Ordered.W116.verify 24 0 codes116_24_0 (by decide +kernel))

private def codes116_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 40, 0)).mpr
    (E19Case5Ordered.W116.verify 40 0 codes116_40_0 (by decide +kernel))

private def codes206_20_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 20, 0)).mpr
    (E19Case5Ordered.W206.verify 20 0 codes206_20_0 (by decide +kernel))

private def codes206_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 36, 0)).mpr
    (E19Case5Ordered.W206.verify 36 0 codes206_36_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group312.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_3_33
  · exact checked26_3_48
  · exact checked26_5_36
  · exact checked26_6_5
  · exact checked26_6_40
  · exact checked26_9_6
  · exact checked26_9_40
  · exact checked26_34_0
  · exact checked116_3_24
  · exact checked116_3_40
  · exact checked116_5_33
  · exact checked116_5_48
  · exact checked116_6_34
  · exact checked116_24_0
  · exact checked116_40_0
  · exact checked206_20_0
  · exact checked206_36_0

end E19GeometryCompactOther3Group313

namespace E19GeometryCompactOther3Group314

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 34)).mpr
    (E19Case5Ordered.W026.verify 3 34 codes26_3_34 (by decide +kernel))

private def codes26_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 3)).mpr
    (E19Case5Ordered.W026.verify 5 3 codes26_5_3 (by decide +kernel))

private def codes26_5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 40)).mpr
    (E19Case5Ordered.W026.verify 5 40 codes26_5_40 (by decide +kernel))

private def codes26_6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 33)).mpr
    (E19Case5Ordered.W026.verify 6 33 codes26_6_33 (by decide +kernel))

private def codes26_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 48)).mpr
    (E19Case5Ordered.W026.verify 6 48 codes26_6_48 (by decide +kernel))

private def codes26_9_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 33)).mpr
    (E19Case5Ordered.W026.verify 9 33 codes26_9_33 (by decide +kernel))

private def codes26_9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 48)).mpr
    (E19Case5Ordered.W026.verify 9 48 codes26_9_48 (by decide +kernel))

private def codes26_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 36, 0)).mpr
    (E19Case5Ordered.W026.verify 36 0 codes26_36_0 (by decide +kernel))

private def codes116_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 33)).mpr
    (E19Case5Ordered.W116.verify 3 33 codes116_3_33 (by decide +kernel))

private def codes116_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 48)).mpr
    (E19Case5Ordered.W116.verify 3 48 codes116_3_48 (by decide +kernel))

private def codes116_5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 34)).mpr
    (E19Case5Ordered.W116.verify 5 34 codes116_5_34 (by decide +kernel))

private def codes116_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 3)).mpr
    (E19Case5Ordered.W116.verify 6 3 codes116_6_3 (by decide +kernel))

private def codes116_6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 36)).mpr
    (E19Case5Ordered.W116.verify 6 36 codes116_6_36 (by decide +kernel))

private def codes116_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 33, 0)).mpr
    (E19Case5Ordered.W116.verify 33 0 codes116_33_0 (by decide +kernel))

private def codes116_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 48, 0)).mpr
    (E19Case5Ordered.W116.verify 48 0 codes116_48_0 (by decide +kernel))

private def codes206_24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 24, 0)).mpr
    (E19Case5Ordered.W206.verify 24 0 codes206_24_0 (by decide +kernel))

private def codes206_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 40, 0)).mpr
    (E19Case5Ordered.W206.verify 40 0 codes206_40_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group312.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_3_34
  · exact checked26_5_3
  · exact checked26_5_40
  · exact checked26_6_33
  · exact checked26_6_48
  · exact checked26_9_33
  · exact checked26_9_48
  · exact checked26_36_0
  · exact checked116_3_33
  · exact checked116_3_48
  · exact checked116_5_34
  · exact checked116_6_3
  · exact checked116_6_36
  · exact checked116_33_0
  · exact checked116_48_0
  · exact checked206_24_0
  · exact checked206_40_0

end E19GeometryCompactOther3Group314

namespace E19GeometryCompactOther3Group315

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 36)).mpr
    (E19Case5Ordered.W026.verify 3 36 codes26_3_36 (by decide +kernel))

private def codes26_5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 33)).mpr
    (E19Case5Ordered.W026.verify 5 33 codes26_5_33 (by decide +kernel))

private def codes26_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 48)).mpr
    (E19Case5Ordered.W026.verify 5 48 codes26_5_48 (by decide +kernel))

private def codes26_6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 34)).mpr
    (E19Case5Ordered.W026.verify 6 34 codes26_6_34 (by decide +kernel))

private def codes26_9_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 3)).mpr
    (E19Case5Ordered.W026.verify 9 3 codes26_9_3 (by decide +kernel))

private def codes26_9_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 34)).mpr
    (E19Case5Ordered.W026.verify 9 34 codes26_9_34 (by decide +kernel))

private def codes26_24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 24, 0)).mpr
    (E19Case5Ordered.W026.verify 24 0 codes26_24_0 (by decide +kernel))

private def codes26_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 40, 0)).mpr
    (E19Case5Ordered.W026.verify 40 0 codes26_40_0 (by decide +kernel))

private def codes116_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 34)).mpr
    (E19Case5Ordered.W116.verify 3 34 codes116_3_34 (by decide +kernel))

private def codes116_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 3)).mpr
    (E19Case5Ordered.W116.verify 5 3 codes116_5_3 (by decide +kernel))

private def codes116_5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 36)).mpr
    (E19Case5Ordered.W116.verify 5 36 codes116_5_36 (by decide +kernel))

private def codes116_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 5)).mpr
    (E19Case5Ordered.W116.verify 6 5 codes116_6_5 (by decide +kernel))

private def codes116_6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 40)).mpr
    (E19Case5Ordered.W116.verify 6 40 codes116_6_40 (by decide +kernel))

private def codes116_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 34, 0)).mpr
    (E19Case5Ordered.W116.verify 34 0 codes116_34_0 (by decide +kernel))

private def codes206_17_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 17, 0)).mpr
    (E19Case5Ordered.W206.verify 17 0 codes206_17_0 (by decide +kernel))

private def codes206_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 33, 0)).mpr
    (E19Case5Ordered.W206.verify 33 0 codes206_33_0 (by decide +kernel))

private def codes206_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 48, 0)).mpr
    (E19Case5Ordered.W206.verify 48 0 codes206_48_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group312.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_3_36
  · exact checked26_5_33
  · exact checked26_5_48
  · exact checked26_6_34
  · exact checked26_9_3
  · exact checked26_9_34
  · exact checked26_24_0
  · exact checked26_40_0
  · exact checked116_3_34
  · exact checked116_5_3
  · exact checked116_5_36
  · exact checked116_6_5
  · exact checked116_6_40
  · exact checked116_34_0
  · exact checked206_17_0
  · exact checked206_33_0
  · exact checked206_48_0

end E19GeometryCompactOther3Group315

namespace E19GeometryCompactOther3Group316

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 3, 40)).mpr
    (E19Case5Ordered.W026.verify 3 40 codes26_3_40 (by decide +kernel))

private def codes26_5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 34)).mpr
    (E19Case5Ordered.W026.verify 5 34 codes26_5_34 (by decide +kernel))

private def codes26_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 3)).mpr
    (E19Case5Ordered.W026.verify 6 3 codes26_6_3 (by decide +kernel))

private def codes26_6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 36)).mpr
    (E19Case5Ordered.W026.verify 6 36 codes26_6_36 (by decide +kernel))

private def codes26_9_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 5)).mpr
    (E19Case5Ordered.W026.verify 9 5 codes26_9_5 (by decide +kernel))

private def codes26_9_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_9_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 9, 36)).mpr
    (E19Case5Ordered.W026.verify 9 36 codes26_9_36 (by decide +kernel))

private def codes26_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 33, 0)).mpr
    (E19Case5Ordered.W026.verify 33 0 codes26_33_0 (by decide +kernel))

private def codes26_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 48, 0)).mpr
    (E19Case5Ordered.W026.verify 48 0 codes26_48_0 (by decide +kernel))

private def codes116_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 36)).mpr
    (E19Case5Ordered.W116.verify 3 36 codes116_3_36 (by decide +kernel))

private def codes116_5_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 24)).mpr
    (E19Case5Ordered.W116.verify 5 24 codes116_5_24 (by decide +kernel))

private def codes116_5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 40)).mpr
    (E19Case5Ordered.W116.verify 5 40 codes116_5_40 (by decide +kernel))

private def codes116_6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 33)).mpr
    (E19Case5Ordered.W116.verify 6 33 codes116_6_33 (by decide +kernel))

private def codes116_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 48)).mpr
    (E19Case5Ordered.W116.verify 6 48 codes116_6_48 (by decide +kernel))

private def codes116_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 36, 0)).mpr
    (E19Case5Ordered.W116.verify 36 0 codes116_36_0 (by decide +kernel))

private def codes206_18_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 18, 0)).mpr
    (E19Case5Ordered.W206.verify 18 0 codes206_18_0 (by decide +kernel))

private def codes206_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 34, 0)).mpr
    (E19Case5Ordered.W206.verify 34 0 codes206_34_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group312.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_3_40
  · exact checked26_5_34
  · exact checked26_6_3
  · exact checked26_6_36
  · exact checked26_9_5
  · exact checked26_9_36
  · exact checked26_33_0
  · exact checked26_48_0
  · exact checked116_3_36
  · exact checked116_5_24
  · exact checked116_5_40
  · exact checked116_6_33
  · exact checked116_6_48
  · exact checked116_36_0
  · exact checked206_18_0
  · exact checked206_34_0

end E19GeometryCompactOther3Group316

private theorem E19GeometryCompactOther3Group312.checked : E19GeometryCompactOther3Group38.H4 := E19GeometryCompactOther3Group312.main E19GeometryCompactOther3Group313.checked E19GeometryCompactOther3Group314.checked E19GeometryCompactOther3Group315.checked E19GeometryCompactOther3Group316.checked

private theorem E19GeometryCompactOther3Group38.checked : E19GeometryCompactOther3Group34.H4 := E19GeometryCompactOther3Group38.main E19GeometryCompactOther3Group39.checked E19GeometryCompactOther3Group310.checked E19GeometryCompactOther3Group311.checked E19GeometryCompactOther3Group312.checked

private theorem E19GeometryCompactOther3Group34.checked : E19GeometryCompactOther3Group30.H4 := E19GeometryCompactOther3Group34.main E19GeometryCompactOther3Group35.checked E19GeometryCompactOther3Group36.checked E19GeometryCompactOther3Group37.checked E19GeometryCompactOther3Group38.checked

private theorem E19GeometryCompactOther3Group30.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := E19GeometryCompactOther3Group30.main E19GeometryCompactOther3Group31.checked E19GeometryCompactOther3Group32.checked E19GeometryCompactOther3Group33.checked E19GeometryCompactOther3Group34.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := E19GeometryCompactOther3Group30.checked
