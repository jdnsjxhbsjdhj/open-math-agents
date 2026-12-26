import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(125, 6, 0), (205, 10, 0), (115, 3, 24)], C k

private def H2 : Prop := ∀ k ∈ [(115, 6, 9), (115, 6, 17), (215, 10, 0)], C k

private def H3 : Prop := ∀ k ∈ [(115, 6, 6), (205, 6, 0), (205, 12, 0), (115, 5, 17), (125, 18, 0), (205, 20, 0), (115, 3, 33), (115, 3, 34), (115, 3, 36), (115, 3, 40), (115, 3, 48), (115, 5, 3), (115, 5, 33), (115, 5, 34), (115, 5, 36), (115, 5, 40), (115, 5, 48), (115, 6, 3), (115, 6, 5), (115, 6, 33), (115, 6, 34), (115, 6, 36), (115, 6, 40), (115, 6, 48), (115, 33, 0), (115, 34, 0), (115, 36, 0), (115, 40, 0), (115, 48, 0), (125, 3, 33), (125, 3, 34), (125, 3, 36), (125, 3, 40), (125, 3, 48), (125, 24, 0), (125, 33, 0), (125, 34, 0), (125, 36, 0), (125, 40, 0), (125, 48, 0), (205, 33, 0), (205, 34, 0), (205, 36, 0), (205, 40, 0), (205, 48, 0), (215, 17, 0), (215, 18, 0), (215, 20, 0), (215, 24, 0), (215, 33, 0), (215, 34, 0), (215, 36, 0), (215, 40, 0), (215, 48, 0)], C k

private def H4 : Prop := ∀ k ∈ [(125, 3, 6), (215, 3, 0), (215, 6, 0), (125, 12, 0), (125, 3, 18)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 24)).mp (h1 (115, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 33)).mp (h3 (115, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 34)).mp (h3 (115, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 36)).mp (h3 (115, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 40)).mp (h3 (115, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 48)).mp (h3 (115, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 3)).mp (h3 (115, 5, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 17)).mp (h3 (115, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 33)).mp (h3 (115, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 34)).mp (h3 (115, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 36)).mp (h3 (115, 5, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 40)).mp (h3 (115, 5, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 48)).mp (h3 (115, 5, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 3)).mp (h3 (115, 6, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 5)).mp (h3 (115, 6, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 6)).mp (h3 (115, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 9)).mp (h2 (115, 6, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 17)).mp (h2 (115, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 33)).mp (h3 (115, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 34)).mp (h3 (115, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 36)).mp (h3 (115, 6, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 40)).mp (h3 (115, 6, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 48)).mp (h3 (115, 6, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 33, 0)).mp (h3 (115, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 34, 0)).mp (h3 (115, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 36, 0)).mp (h3 (115, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 40, 0)).mp (h3 (115, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 48, 0)).mp (h3 (115, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 6)).mp (h4 (125, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 18)).mp (h4 (125, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 33)).mp (h3 (125, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 34)).mp (h3 (125, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 36)).mp (h3 (125, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 40)).mp (h3 (125, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 48)).mp (h3 (125, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 6, 0)).mp (h1 (125, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 12, 0)).mp (h4 (125, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 18, 0)).mp (h3 (125, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 24, 0)).mp (h3 (125, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 33, 0)).mp (h3 (125, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 34, 0)).mp (h3 (125, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 36, 0)).mp (h3 (125, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 40, 0)).mp (h3 (125, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 48, 0)).mp (h3 (125, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 6, 0)).mp (h3 (205, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 10, 0)).mp (h1 (205, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 12, 0)).mp (h3 (205, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 20, 0)).mp (h3 (205, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 33, 0)).mp (h3 (205, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 34, 0)).mp (h3 (205, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 36, 0)).mp (h3 (205, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 40, 0)).mp (h3 (205, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 48, 0)).mp (h3 (205, 48, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 3, 0)).mp (h4 (215, 3, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 6, 0)).mp (h4 (215, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 10, 0)).mp (h2 (215, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 17, 0)).mp (h3 (215, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 18, 0)).mp (h3 (215, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 20, 0)).mp (h3 (215, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 24, 0)).mp (h3 (215, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 33, 0)).mp (h3 (215, 33, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 34, 0)).mp (h3 (215, 34, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 36, 0)).mp (h3 (215, 36, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 40, 0)).mp (h3 (215, 40, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 48, 0)).mp (h3 (215, 48, 0) (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

/-! Check one small group of Case 5 profiles. -/

private def codes125_6_0 : List (Nat × Nat) := [
  (64,0x43a1d0e844221d0e87422110e8542a0d0c8341a11068b4522912884321d0e844221d04824321506834221106824120502803c9f4f47f3d1e4f47e3d1f0fa7d3e9f4f4793e1ecf479),
  (64,0x4c21d0e874ba5d148945a2914894422116884b2592090482411c8d4621108844aa55088b4522510944a211288245a21108743a4d0e88492452090482411e8e46a3108844221d0e86),
  (64,0x5025d149f4522510884b2591e8f4f2190c9d452213a89482112a7d3e9f5149c45a2910884422d349a4da69348b45a2910994ca2110884a25128934a25128884a1ed168843a210e98),
  (64,0x4c27100a14020234808ca69007e8c1e62c793c9f8fc7b3e9ea2e7a3e260f47a3f9e62c793c9f8f47c3f9e4fe7a3e1ea287a8a9e8f9143d1f0f47d4522512883e9f5148a50a291088),
  (64,0x4a2522c94441ed168843a210f1d45229168b8e221111b482411e8f422552a86432290c844122d10888da1d0e9343a21249047a110e874321d088541a19068a43211048642a110481),
  (64,0x451f4fa8944a26432045229148850c7d10888ea2914964b25910884f27d1e8f47a193a86432290c9d3ea25131e482411c9048225088c4aa55088442209308a4422d16884422d1088),
  (64,0x42d5d0d5742a1512864ea090c8544a0aac8040202aa803f552a94f3f53aa6808bd4a2f178b9f0f9513e1fcf8803f1fcfe7f3f1f0fe7f3fd429e7fa7200f87ca6d34f87ca69f0f87c),
  (64,0x44576ba8844221295d442212894b0251295f4457eba884425128884a5792889aea21108f47a192a864aa250c9d415751088ae251295b4a252b488acd66b08f432552a86432550a86),
  (64,0x4c1e8f4793c9eb45a33ce90f279d1a70f5a23d1e8f47a3d1e8f5143d2251166442211365442211e8f432750c89432751364ac5611c8e47256b0894758d2a95b12552a824720ab761),
  (64,0x46211168b8e471271b43a1d268749a4a3e90486b75a8443a1f5887426ad0683d520d068a46211248cd4a1124814c271391a8d6a139a73c9e74fa63d1ea347ad29e8f51a3d688f47a),
  (64,0xd6eb514984c271389c8f24121b148241209c4e21119b042211091ed8261148a45229168b8e22d168a45229271bd7c6d268b45c71168743a4d0e87d7229148b8e24d21ad42231188a),
  (64,0x49f7d271beef76389343a1d0e8743a0d07dd8e24d0e8743a4d25ded4f77628443a1d0e84d5a0d07aa41a0fb88340eab528449207b7dad168915b3d9ecd148a4547e3fae4522b651f),
  (8,0xf0f8509e14278239df)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 6, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 6 0 codes125_6_0 (by decide +kernel))

private def codes205_10_0 : List (Nat × Nat) := [
  (64,0x90818c84858f8f7b82898d7b827b8e898d8c808b7d7d7b7b7b7b878a89897b7e7d7b88877b7b7b80867d85847d837b827b7d7d81807d7f7b7e7d7b7d7c7b7b7b),
  (59,0x928092928f92809d928f918f8f898b8b89899d9c9b9a99989797919596949195959394938680848092928f918f8f7b8c8b918b7d7b7b918f8f8181)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 10, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 10 0 codes205_10_0 (by decide +kernel))

private def codes115_3_24 : List (Nat × Nat) := [
  (7,0x15755d5755d635843d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 24)).mpr
    (E19Case5Ordered.W115.verifyStream 3 24 codes115_3_24 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked125_6_0
  · exact checked205_10_0
  · exact checked115_3_24

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Check one small group of Case 5 profiles. -/

private def codes115_6_9 : List (Nat × Nat) := [
  (64,0x2909d2a8a4290aa274a1284a227ca1284a12889f284a929ca82a4a829ca627c9c284a12889d284a5270a5290a428ca3288a1284a2284a1278a2278a1284a2284a1268a1268a027c9b2789d2709b2689a),
  (64,0x6e9af6e1b86f1bb6e5b96e9ba6e5b86e1b76d8b22c0b12c0ae2bcae280a4280a0280a22b49d2909d2a8a4290aa274ac27ca227cac2b09f2889f2b0a4290a328ca22b0ac288a22b09e2809f26c9e2ac9d),
  (64,0x6f1bc6bdaf6e9ba6bdb86e1b06f5ba715af6bdba6e9af6e9b8711c370dc370dc2709b96e5bc6f1bc6e5c06f1bc6f1b9701c0705c06fdc06f1bc6fdbb6edb96f1bb6e5b96e5b06f9be6f5bc6f1af6bdba),
  (64,0x6e9c56bdaf6e9af6e9b870dc26f1b9701bc6f1bc6edb96f1bb6f9bc6e9b86f1bb6e9b86ddc96c1b0721c76d1be6f9bd709bc6f9bd6e9a769da770da769dc2709c6719bc6f1bc701bc701c06d1be6f9bd),
  (64,0x6e9b86c1bd6e9c56bdaf6e9af6bdb86e9b86edc3709bc6e5c06f1bc6e5bb6f1bb6e5bc6e5bb6edbe6f1ba6e1bc6edba6e22f725c86f9b46f9be6f5ba715a769dc2709bc719c06f1bc6f9bc6e9b86c1bd),
  (64,0x9fe7e8e2389f2368c6319da7d9da389da369d2388e27c8da7b8d6358da358da309ee7a8c6318c6769de779da769da799e2789da768be389da369de768c2368be2f6f9be6f5ba69dc26f1c06f1c66f9bc),
  (64,0x26eaa276aa2b09f27cac28ea62b0ac2ac9d276a9aa49da949faa09fa949fa94a729ca729c9f272a52749da949ca9cab28ca3a9aa5a96a5a96a627aa5a96a6a96a526aa5268a327c9b2789d2709b2689a),
  (64,0x6f2786edbb6f1bb6e9b8bc9bd6d1bd6eae0b81bc73dbcb89bd6f1ba6e1b46f5ba889af6bdba6bdaf6e1ba6e1bbb86e06f1bf73dbc6f1bf6edbc6eedf6f2df6edbb6f5bc6e9b86f1bb6e9b86daa9274a3),
  (64,0x2ff35284a1cd0a12873528734280bdcd8a62c335cd0a6cd2389f236c1236c12369e67b9e6318c701c0f01c0b019e6789e3019e2789e678bca7b9e636bcaf26e9af6bdaf6e9b86edbc73dbc6fdbc6ee78),
  (64,0x70392e4db7709c2e49be715c0e45c2e49b7e45b72c8b02bf37280a02fcad2b4ad2a0a8cdcbf2f73c2c0b0cf33c2c0a12873b2a0a1284a1ce8a82a33a2a0a6284a12c0a1ce738cdcaf2fcbf284a1284a1),
  (64,0x8d6358d5c58c1c58c39670a76701c0e51c0e4ba76ddc270a2f8be2f8bdc28c1b78be2fe59c86f9bee65c569dc2e55c0701be715c06c1be6fb99715c5e3f8fe638f7179171797e59c270b95e51c0701c0),
  (26,0x9d281ee6358d7b9ee7b8ee276ede769dba7e9e769da2f9da30eda2f8bdbee65c5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 9)).mpr
    (E19Case5Ordered.W115.verifyStream 6 9 codes115_6_9 (by decide +kernel))

private def codes115_6_17 : List (Nat × Nat) := [
  (64,0x741d070dc370dc3709c2745bc6f1bc73dbc73dcf741be6f9bd6f1bc73dba6e8c72c0c62c0ae2bcae280a4280a0280a23149d2909d2a8a4290aa2749f2889f27ca227ca4290a328ca2310a2288a027c9b),
  (64,0x6f1cf6f1bd6f1ba2749b2749f9fe7e8e2389f2318c6386f9be6f5ba8c5c26f1cf6f1be6f1ba725c86f9c36f9be6f5ba889c370dc2709bc73dbc6f1be6f1ba725c9721c871dc36f9be6f5c26f1be6f5ba),
  (17,0x396721be6fb99e6dc26f8b0283416f6de6f5bab82e0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 17)).mpr
    (E19Case5Ordered.W115.verifyStream 6 17 codes115_6_17 (by decide +kernel))

private def codes215_10_0 : List (Nat × Nat) := [
  (34,0x74cecfce675f74cdcccb7372a19fa0549f9e9d9c747171717361726171724e147114)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 10, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 10 0 codes215_10_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked115_6_9
  · exact checked115_6_17
  · exact checked215_10_0

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Check one small group of Case 5 profiles. -/

private def codes115_6_6 : List (Nat × Nat) := [
  (64,0x22888220862148b224862208721885218882288822086214852188a2108921086220872188521080200802048020c832048320c8320c832048320c8220c8020080200802048020082200812007f1fc7f),
  (64,0x218852388c2308c2308721c8c24c8821c8822096220952208824c9322c9324c8821c88220932509424c922209224490228862188a2188a23c86218862388e2308c234842308c21c86220872208621888),
  (64,0x200802108e2388c2308d2108c2308723086220872208e2388c2308c2308721c8c24c8821c88220882209924090218862388e2308c234842308c21c862208722086218882608822086214972248622087),
  (64,0x6bdaf6bdac6b1af6c1ac6bdaf6bdb16c9a86a1a86c5b06c1ac6b1a86a1ac6b1ac6bdaf6bdaf6bdaf6b1ac6bdaa6ada86a1a86b9ad6a9a86a1ac6b1a86a9ab6a9a96a1a769da724480200802008023484),
  (64,0x6bdaf885a96bdcd6b1aa6c1ac6bdaf6bdb06b1ac6bdaf881a96bdcd6b1aa6a1a86a1ac6a9aa69da76a1a86a1a769da769db56c1b06d1b46b1ac6b1a769da769da769da76b1ac6cda96b1ac6b1af6bdaf),
  (64,0x9ae6b9adac69da76b1ac6b1af6bdaf6b1aa6c1ac6b1af6bdaf6bdaf6aa2e6bda88b5ac6b1af6bdaf6b1aa6a1a86a1ab6ada86a9ac6a9aa6a1a86a1a869da769da76c1ad6b1a769dac6b1a772da76b1ac),
  (64,0x24ea3a8c84210932208824c8824c88a8c8424c8824c849ca728d26b8d2728d2349d6758d2749d2348d2348d6358d2348d2359be739ca348d2358d6349c6709b66d9be6d9ba6d8d26e9b66b9ae6c9b26b),
  (64,0x9ba6e9b9a86aade6d1b4736de735af6bdaf735aa6d1b46a1af6bdaf6bdaf6aa2e6bda8b76de735af6bdaf735aa6a1a86a2dd8b9a86a9cd6a9aa6a1a86a1a86a1a86a1a8a908421093220882108824c88),
  (64,0x6b5b0e3da96c9a96a78f6c9b26c1ad6c9a96a5b28b5b16a6206a5a96c5ad6b62d6c9a769db26c9a769da769c912448e2388eccf3323b3323b322448e2388eccb32ccb32ccb3224491cc48e2388ecc700),
  (20,0x9b66d6a5b19b5b26c1ad72da769da772f906a5a9e41b06c1ad)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 6)).mpr
    (E19Case5Ordered.W115.verifyStream 6 6 codes115_6_6 (by decide +kernel))

private def codes205_6_0 : List (Nat × Nat) := [
  (64,0x3b43414042424041403f42453b444343413b3b40424042404041403f3e3b3b3d3c3b3b3b39393a3a3a3838383a3838383a3a3a38383838383839393738383837),
  (64,0x4e37503a3a3a3838384e504f513a3a3a3a383850384f38383838384d4e4d4c3d4b4a42454947424746434346424943484742424747423b3b3b433b43413b3b46),
  (55,0x57574545575755555454564e504e4f3d42494243393939373a3a3a3a5554384747474646463a3a3a3838543838383a5438383838533952)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 6, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 6 0 codes205_6_0 (by decide +kernel))

private def codes205_12_0 : List (Nat × Nat) := [
  (64,0xb49f9fb3a6b4b3b0a2b0b0b1b2b2b1b1b0afaea7adad9facaba9aaa89faaaaa8a9a8a7a6a3a69f9f9fa39fa39fa5a1a4a1a1a2a3a29e9ea19ea09e9f9e9e9e9e),
  (6,0xb3a6b3b39fb4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 12, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 12 0 codes205_12_0 (by decide +kernel))

private def codes115_5_17 : List (Nat × Nat) := [
  (38,0x67385e159f67d7a67a5c8ae2b8ae2b5e99e6719f67d7a679856159c67d9f681a067d9f6797a5e99e5e8751b86e1d074)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 17)).mpr
    (E19Case5Ordered.W115.verifyStream 5 17 codes115_5_17 (by decide +kernel))

private def codes125_18_0 : List (Nat × Nat) := [
  (13,0x892aa29108a449f5128a4522110dc)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 18, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 18 0 codes125_18_0 (by decide +kernel))

private def codes205_20_0 : List (Nat × Nat) := [
  (3,0xa6b32c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 20, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 20 0 codes205_20_0 (by decide +kernel))

private def codes115_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 33)).mpr
    (E19Case5Ordered.W115.verifyStream 3 33 codes115_3_33 (by decide +kernel))

private def codes115_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 34)).mpr
    (E19Case5Ordered.W115.verifyStream 3 34 codes115_3_34 (by decide +kernel))

private def codes115_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 36)).mpr
    (E19Case5Ordered.W115.verifyStream 3 36 codes115_3_36 (by decide +kernel))

private def codes115_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 40)).mpr
    (E19Case5Ordered.W115.verifyStream 3 40 codes115_3_40 (by decide +kernel))

private def codes115_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 48)).mpr
    (E19Case5Ordered.W115.verifyStream 3 48 codes115_3_48 (by decide +kernel))

private def codes115_5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 3)).mpr
    (E19Case5Ordered.W115.verifyStream 5 3 codes115_5_3 (by decide +kernel))

private def codes115_5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 33)).mpr
    (E19Case5Ordered.W115.verifyStream 5 33 codes115_5_33 (by decide +kernel))

private def codes115_5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 34)).mpr
    (E19Case5Ordered.W115.verifyStream 5 34 codes115_5_34 (by decide +kernel))

private def codes115_5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 36)).mpr
    (E19Case5Ordered.W115.verifyStream 5 36 codes115_5_36 (by decide +kernel))

private def codes115_5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 40)).mpr
    (E19Case5Ordered.W115.verifyStream 5 40 codes115_5_40 (by decide +kernel))

private def codes115_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 48)).mpr
    (E19Case5Ordered.W115.verifyStream 5 48 codes115_5_48 (by decide +kernel))

private def codes115_6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 3)).mpr
    (E19Case5Ordered.W115.verifyStream 6 3 codes115_6_3 (by decide +kernel))

private def codes115_6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 5)).mpr
    (E19Case5Ordered.W115.verifyStream 6 5 codes115_6_5 (by decide +kernel))

private def codes115_6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 33)).mpr
    (E19Case5Ordered.W115.verifyStream 6 33 codes115_6_33 (by decide +kernel))

private def codes115_6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 34)).mpr
    (E19Case5Ordered.W115.verifyStream 6 34 codes115_6_34 (by decide +kernel))

private def codes115_6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 36)).mpr
    (E19Case5Ordered.W115.verifyStream 6 36 codes115_6_36 (by decide +kernel))

private def codes115_6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 40)).mpr
    (E19Case5Ordered.W115.verifyStream 6 40 codes115_6_40 (by decide +kernel))

private def codes115_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 48)).mpr
    (E19Case5Ordered.W115.verifyStream 6 48 codes115_6_48 (by decide +kernel))

private def codes115_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 33, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 33 0 codes115_33_0 (by decide +kernel))

private def codes115_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 34, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 34 0 codes115_34_0 (by decide +kernel))

private def codes115_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 36, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 36 0 codes115_36_0 (by decide +kernel))

private def codes115_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 40, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 40 0 codes115_40_0 (by decide +kernel))

private def codes115_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 48, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 48 0 codes115_48_0 (by decide +kernel))

private def codes125_3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 33)).mpr
    (E19Case5Ordered.W125.verifyStream 3 33 codes125_3_33 (by decide +kernel))

private def codes125_3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 34)).mpr
    (E19Case5Ordered.W125.verifyStream 3 34 codes125_3_34 (by decide +kernel))

private def codes125_3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 36)).mpr
    (E19Case5Ordered.W125.verifyStream 3 36 codes125_3_36 (by decide +kernel))

private def codes125_3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 40)).mpr
    (E19Case5Ordered.W125.verifyStream 3 40 codes125_3_40 (by decide +kernel))

private def codes125_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 48)).mpr
    (E19Case5Ordered.W125.verifyStream 3 48 codes125_3_48 (by decide +kernel))

private def codes125_24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 24, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 24 0 codes125_24_0 (by decide +kernel))

private def codes125_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 33, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 33 0 codes125_33_0 (by decide +kernel))

private def codes125_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 34, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 34 0 codes125_34_0 (by decide +kernel))

private def codes125_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 36, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 36 0 codes125_36_0 (by decide +kernel))

private def codes125_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 40, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 40 0 codes125_40_0 (by decide +kernel))

private def codes125_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 48, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 48 0 codes125_48_0 (by decide +kernel))

private def codes205_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 33, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 33 0 codes205_33_0 (by decide +kernel))

private def codes205_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 34, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 34 0 codes205_34_0 (by decide +kernel))

private def codes205_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 36, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 36 0 codes205_36_0 (by decide +kernel))

private def codes205_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 40, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 40 0 codes205_40_0 (by decide +kernel))

private def codes205_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 48, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 48 0 codes205_48_0 (by decide +kernel))

private def codes215_17_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 17, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 17 0 codes215_17_0 (by decide +kernel))

private def codes215_18_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 18, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 18 0 codes215_18_0 (by decide +kernel))

private def codes215_20_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 20, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 20 0 codes215_20_0 (by decide +kernel))

private def codes215_24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 24, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 24 0 codes215_24_0 (by decide +kernel))

private def codes215_33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 33, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 33 0 codes215_33_0 (by decide +kernel))

private def codes215_34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 34, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 34 0 codes215_34_0 (by decide +kernel))

private def codes215_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 36, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 36 0 codes215_36_0 (by decide +kernel))

private def codes215_40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 40, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 40 0 codes215_40_0 (by decide +kernel))

private def codes215_48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 48, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 48 0 codes215_48_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked115_6_6
  · exact checked205_6_0
  · exact checked205_12_0
  · exact checked115_5_17
  · exact checked125_18_0
  · exact checked205_20_0
  · exact checked115_3_33
  · exact checked115_3_34
  · exact checked115_3_36
  · exact checked115_3_40
  · exact checked115_3_48
  · exact checked115_5_3
  · exact checked115_5_33
  · exact checked115_5_34
  · exact checked115_5_36
  · exact checked115_5_40
  · exact checked115_5_48
  · exact checked115_6_3
  · exact checked115_6_5
  · exact checked115_6_33
  · exact checked115_6_34
  · exact checked115_6_36
  · exact checked115_6_40
  · exact checked115_6_48
  · exact checked115_33_0
  · exact checked115_34_0
  · exact checked115_36_0
  · exact checked115_40_0
  · exact checked115_48_0
  · exact checked125_3_33
  · exact checked125_3_34
  · exact checked125_3_36
  · exact checked125_3_40
  · exact checked125_3_48
  · exact checked125_24_0
  · exact checked125_33_0
  · exact checked125_34_0
  · exact checked125_36_0
  · exact checked125_40_0
  · exact checked125_48_0
  · exact checked205_33_0
  · exact checked205_34_0
  · exact checked205_36_0
  · exact checked205_40_0
  · exact checked205_48_0
  · exact checked215_17_0
  · exact checked215_18_0
  · exact checked215_20_0
  · exact checked215_24_0
  · exact checked215_33_0
  · exact checked215_34_0
  · exact checked215_36_0
  · exact checked215_40_0
  · exact checked215_48_0

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Check one small group of Case 5 profiles. -/

private def codes125_3_6 : List (Nat × Nat) := [
  (64,0x1d0e87a3a1d0d478351d0ec742b1a8ac562b158e472381c0e06837190b86a2e190b86432190d86432198b85e32170b864331a8c864341a0c86433198c86230170bc5c2d158ac582b),
  (64,0x1a8fc783c1d0e85a3a1e3e8562b158f1f42d2190c86381c0e068381c0dc5c2e1f8fc843f1f0d482351d0e47238190b85c32190c87e2e170c85c3a1f9007e3f1e0f07c351a8f06a35),
  (64,0x1d0e8742d7d4b45b2d974b45afa168e070381c3ec7e3f1b8b85c2e210d470381c0d4642e1a8c8663f1f8dc5c2e17128742e1b8e85e2e190d470381c0d4642e1a8c86632170d46433),
  (64,0x218f0797ebf0f0562bbf0ac563cbfdf86f33998dc6e3a99cce643798cc46d3119cce66371bcd87535188e874371d0c65b34969065f2f99cce643798cc46d3119cc26036978ce5e2d),
  (62,0x39c4ae6f3397ce25737982b158af9643218d1f781c0bec5c2ec0e046835170d5f781c08f05c2e1712b002e1e6005e2e170ac84351ae0702341ae005c35c00bc562e1a8ac5e35)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 6)).mpr
    (E19Case5Ordered.W125.verifyStream 3 6 codes125_3_6 (by decide +kernel))

private def codes215_3_0 : List (Nat × Nat) := [
  (64,0xc05050b08080904040906080705050a040904040907050404050704050505050904040909040408090405040408050707040406040504050404030101020100),
  (64,0x161d1313161417161c12121b1616161a1910161511161510181313161417161514141316151413101010101210121011100f0a0b05050b080805050a080e0d08),
  (64,0x7a7a0b0d06131b131b200a0b1f0a1e131b0b08131614141b041607131b161316141b16161116150a0b080a080e0b08040608070a040704070418131b12121b16),
  (64,0xabaeadacabaaaaaaa9a3a804a7a60404a5a404a404a304a21b16168316150b087e06080782080708077a81161715811617158017157f0b087e067d080d7c7b0d),
  (21,0xb31010b210aaa3a804a7a803b104b004af04ae1010)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_3_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 3, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 3 0 codes215_3_0 (by decide +kernel))

private def codes215_6_0 : List (Nat × Nat) := [
  (64,0x56605f545e5d55555c53535355555b5a535757595753585757575655535455555354534d514d4d4d524e4d514d504d504d4d4f4e4d4c4e4e4e4d4c4b4a4a4a4a),
  (64,0x5d5d5656645d616c5a616b61566a6a66694d4d68635a5a514d4d4e4c675f5f4d4e664b4d515d4d4d514d4d4e60654e4d4c5b4d574d575656645d61635a616261),
  (64,0x5b595b5b55555fbebd4fbc5a6c62629594935d60926091905d57575757575d6053538f608e8e5a53575757535857575758575d585354538d8d5669695a664b4b),
  (35,0x696363c65f67c5c4c3c3c2655b5b5b554f5555696955c1c15555555bbd59c05959bf5b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked215_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (215, 6, 0)).mpr
    (E19Case5Ordered.W215.verifyStream 6 0 codes215_6_0 (by decide +kernel))

private def codes125_12_0 : List (Nat × Nat) := [
  (57,0xefe2f0f88efe1f0b83c1e0f01d2f2763a6eaec7439dcee7ba3bde2e978ba9d4ec7539dcef47a3c5e8f474bcde2f278bc1deea773b5d4ea763add4ea74ba1cee7)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 12, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 12 0 codes125_12_0 (by decide +kernel))

private def codes125_3_18 : List (Nat × Nat) := [
  (27,0x61b0a5124150a2482a150a85429944a451289249051289209051289209050)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 18)).mpr
    (E19Case5Ordered.W125.verifyStream 3 18 codes125_3_18 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked125_3_6
  · exact checked215_3_0
  · exact checked215_6_0
  · exact checked125_12_0
  · exact checked125_3_18

end E19Case5GeometryWhole4

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := E19Case5GeometryWhole0.checked
