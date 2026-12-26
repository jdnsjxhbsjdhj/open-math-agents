import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(24, 5, 6)], C k

private def H2 : Prop := ∀ k ∈ [(24, 3, 10), (24, 12, 18), (24, 5, 17), (24, 12, 24), (24, 3, 40), (24, 3, 48), (24, 5, 48), (24, 6, 48), (24, 9, 48), (24, 10, 9), (24, 12, 6), (24, 12, 40), (24, 36, 0)], C k

private def H3 : Prop := ∀ k ∈ [(24, 5, 5), (24, 18, 0), (24, 9, 17), (24, 3, 20), (24, 12, 34), (24, 10, 34)], C k

private def H4 : Prop := ∀ k ∈ [(24, 6, 17), (24, 3, 12), (24, 9, 9), (24, 24, 0), (24, 3, 34)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 10)).mp (h2 (24, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 12)).mp (h4 (24, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 20)).mp (h3 (24, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 34)).mp (h4 (24, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 40)).mp (h2 (24, 3, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 48)).mp (h2 (24, 3, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 5)).mp (h3 (24, 5, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 6)).mp (h1 (24, 5, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 17)).mp (h2 (24, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 48)).mp (h2 (24, 5, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 6, 17)).mp (h4 (24, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 6, 48)).mp (h2 (24, 6, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 9)).mp (h4 (24, 9, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 17)).mp (h3 (24, 9, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 48)).mp (h2 (24, 9, 48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 10, 9)).mp (h2 (24, 10, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 10, 34)).mp (h3 (24, 10, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 6)).mp (h2 (24, 12, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 18)).mp (h2 (24, 12, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 24)).mp (h2 (24, 12, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 34)).mp (h3 (24, 12, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 40)).mp (h2 (24, 12, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 18, 0)).mp (h3 (24, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 24, 0)).mp (h4 (24, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 36, 0)).mp (h2 (24, 36, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

private noncomputable def C : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6, 33], C (24,5,6,l)

private def H2 : Prop := ∀ l ∈ [10, 20, 36], C (24,5,6,l)

private def H3 : Prop := ∀ l ∈ [18, 24, 17, 40], C (24,5,6,l)

private def H4 : Prop := ∀ l ∈ [9, 12, 34, 3, 5, 48], C (24,5,6,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5Combined0.H1 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24,5,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.cover_third 24 5 6 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,9)).mp (h4 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,10)).mp (h2 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,20)).mp (h2 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,24)).mp (h3 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,33)).mp (h1 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,36)).mp (h2 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,40)).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,48)).mp (h4 48 (by decide))

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one third-mask group of Case 5 profiles. -/

private def codes6 : List (Nat × Nat) := [
  (64,0x3d581604f53d580600f5609823d5803d4f5605813d4f5601803d582608f5600f53d581604f53d580600f5609823d5803d4f540d023d4f5415043d503408f5404300c0b12c0300c0b32c8302c4b00c0af),
  (64,0x9625499e58952a77a5e99aa6a7a5e99cde97a66a9a9e97a6739a9e99ce6a6ba73952546058195254601809518296254601e97a5e988a4588a1f889ae6b9ae6cdae6b9ae6cdae6b9ae6cdae6b9ae6ccf5),
  (64,0x2c4b00c0302ccb20c0b12c0302beffbff03c0affbff6ddb2ffc0f02bff6b9aa6a9aa6b9ae6a9aa719b26a9c6739ae6a9aa6a9ae6b9b2739aa6a9aa6b9ae6c9ce6a9ae739aa6b9ce549526796254952a8),
  (64,0x7a673952546058195254601809518296254601e97a5e7919e97a6226b9ae6adae6b5ae6cdae6b9ab6b9ad6b9b33d4f5605813d4f5601803d582608f5600f53d581604f53d580600f5609823d5800c030),
  (64,0x2c0302beffbff03c0affbff6ddb2ffc0f02bff6b9aa6b9aa6c9aa719ce6a9aa6a9ae6b9aa6a9c66c9aa719ce6b9aa6b9aa6c9aa719ce549526796254952a89625499e58952a77a5e99aa6a7a5e99ce6a),
  (64,0x601809518296254601e979e217a5e97a6226b9ab6b9da6b9ae6cdae6adae769ae6b9b33d4f5605813d4f5601803d582608f5600f53d581604f53d580600f5609823d5800c0302c4b00c0302ccb20c0b1),
  (64,0xbff6ddb2ffc0f02bff6b9aa6b9aa6c9aa719ce6a9aa6a9ae6b9b2739aa6b9ce549526796254952a89625499e58952a77a66a9a9e97a66a9a9e97a66a9c6739ae6a7a66a7a66a9c673952546058195254),
  (45,0x2c69ae71b06719c7be769e99c5e99c6717b7b2769da769dcec5db76ddb769da78ddae97a560581607a5601806018260982602ffbff03c0aff)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,6)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 6 codes6 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [
  (64,0x42702b26c6b1a56791e4425e46e9ba425090bf02b1ac6959e46e9ba425090bf02b26c6b1ac6ae2739ce759ce56791e486219425e48621986618865ba6e9ba709b86e9ba6e909425094390e425094242f),
  (2,0xb19dd)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,33)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 33 codes33 (by decide +kernel))

private theorem checked : E19Case5Combined1.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact checked6
  · exact checked33

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one third-mask group of Case 5 profiles. -/

private def codes10 : List (Nat × Nat) := [
  (64,0x89de479de46b9ae6b9ae6b9ae6b9ae6b9ae6b8f53d5093d4f5600f5608f53d509424f53d580600f5609823d4f5425093d4f5601803d582608f53d5093d4f541cf541c260982709c260a82909c2609826),
  (64,0x9aa6a9aa6b9ae6c9aa6a9aa6b9ae6c9aa6a9aa6b9b2589625394e58a368ea3658962587a66a7a5e97a66a9a9e97a5e97a66a9a9e97a66a9ae6a9a9ae3d4f594e533d5803d5823d4f5961e97a5e989e22),
  (64,0x7a5e77a1e97a5e76b9ae6b9ae6b9ad6b9ad6b8f53d5093d4f5600f5608f53d509424f53d580600f5609820982609c270982a0a427bdef7beef7bdefcbdefbbdef7bda6a9ae6a9b26a9aa6a9c66a9ae6c),
  (64,0x608260982709c260a82909ef7bdefbbdef7bf2f7bee6a9ae6a9b26a9aa6b9aa6c9aa6a9aa6a9ae6b9aa6a9c66c9aa719625894e539628da3a8d7a66a7a5e97a66a9a9e97a4f53d65394cf5600f5609e9),
  (64,0x94e539628da3a8d9a9e99a9e99a9e99aa6a7a5e99aa6a7a5e99a9e43d4f594e533d5803d5827a5e47a1e97a5e9791ae6b9ae6b9da6b9da6b9ae3d4f5424f53d5803d5823d4f5425093d4f5601803d582),
  (58,0xbeefc9ae6b9c6c19c6589626b7a5e87a5e496258791ec791da771db76dda693a642509e99806018209826bdef7beef7bdefcbdefb9aa6b9aa6c9aa6a9ae6c9aa6a9aa6b9ae6c96258)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,10)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 10 codes10 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [
  (64,0x9be6b95254aaa63952a97a5e99be6b9bd089518142254601e986a2291e1a869ac6b1ac6b9ab6b9ac6b9083d581420f5601083d581420f5601083d581420f5601083d50d421083d50b0b82e0b42d0b82c),
  (64,0x3d580420f5605083d5800b82e0b42d0b82cbfeffdbef5bff6e9ae54952aa98e54aa5e94225460508951807a5ac6b1083d581420f5601083d581420f56002e0b82d0b42e0b2ffbff6fbd6ffdba6b9ae6b),
  (31,0x1dce950660581e9580bfeffdbef5bff6e9ae54aaa637a5089518142254601e96b1ac420f560508)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,20)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 20 codes20 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [
  (63,0x1a4ea7aadc703c0e55956679565599d0e4390c4390e430300c0b1dc703c0e55956674390e4310e4390c0c0302c771c0f039ce55956679565599e186bd0e4390c4390e4310e4390c4390e430300c0b1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,36)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 36 codes36 (by decide +kernel))

private theorem checked : E19Case5Combined1.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked10
  · exact checked20
  · exact checked36

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one third-mask group of Case 5 profiles. -/

private def codes18 : List (Nat × Nat) := [
  (64,0x94e54951807a6197a1e97a6488661988a196b9ae6b9ab6b9dc6b9ae6adae771ae6b9ab6b9ae3d4f5604f53d5803d4f5605813d4f5601803d4f5605813d4f5601803d4f540cf53d507098262d02e0982a),
  (64,0x3d5813d4f5600f53d581604f53d58060026098b40b8260aaffbfefbbfeffbf26b9ae6f9ae6b9be6f9ae6b9ae6f9ae6f9ae549525395254a366b7a5e87a6199ade97a66f7a1e9865e99be199ae6f95254),
  (64,0x3d581604f53d58060026098b40b8260aaffbfefbbfeffbf26b9ae6b9be6f9ae6f9525494e549528d9ade97a2197a66f9525494e54951807a6197a1e97a5e77a1e96b9ae6b9ae6adae771ae6adae76cf5),
  (56,0x9ade9771dc76fa5e9581607a5602ffbfefbbfeffbf26b9ae6b9be6b952539526b7a5e8865e99be549525395254601e9865e87a5e96b9ae6b9ab6b9dc6b8f53d5813d4f5600f5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,18)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 18 codes18 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [
  (64,0x94e53a3663a35e97a5ae9ca6b9ae6b881083d653420f53d4f57a61a88a4786a1a889e779dac6b1ae6d5ae6b1ae420f5605083d5083d581420f5420f5605083d5083d50d421083d4260982d0982609826),
  (64,0x420f5420f5605083d4260982d09826c06f5beef5be26ba4a6394e53a35e9420f594d083d5e979de76b1083d581420f5420f5605083d4260982d09826c06f5beef5be2f5be26b9aeb29ca6b9ae6ba4a63),
  (33,0x2f5be3b641ba7ea10660581e9c2609b01bd6fbbd6f89ae6394e537a5083d653420f57a5e76b1083d581)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,24)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 24 codes24 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [
  (64,0x9ba6f94e8f7a1e87a1e87a1e86b219865ac8666f6b1ac86908421e87a21a8661986a198822086a1a6b1ac6b1ac6b1ac6b1ab6b1ac6e9ab6b1ac6f5084210842108421084190d4210841d074210809826),
  (64,0xbe26e9ba6e94de87a1e87a108421e87a1ac6b1ac6b108421084202609af5be26eb1e6eb1e6eb1e53a3de87a1e87a108421e87a1ac6b1ac6b108421084202609af5be26eb1e6eb1e6eb1e6e9be6f9be6e),
  (8,0xef5e87a3b3ec506e96f5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,17)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 17 codes17 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [
  (54,0xbda93693ab09ef7bde8ea3900401e440100401000d027bdef7a3a8e40100401000d027bdef7bdeb59c28ea3a8e8610040100861e46bd004010040100401004003409c27)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,40)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 40 codes40 (by decide +kernel))

private theorem checked : E19Case5Combined1.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact checked18
  · exact checked24
  · exact checked17
  · exact checked40

end E19Case5Combined4

namespace E19Case5Combined5

/-! Check one third-mask group of Case 5 profiles. -/

private def codes9 : List (Nat × Nat) := [
  (64,0x79218886218621888220862188822087e218822087de46b1ac769ac6b1da6b1ac769ac6d1ac6b1b16b5ac6b1aa6b5ad6c1084218242108609084218242106425084210741d0842107419060982609826),
  (64,0x982609af5be2f5bd66e9c6719c66e9c6719ba719c66e9c6719aa6a9aa6e9ba6a9aa719b26a9c66c94e58962587a1e8791e87a1e47a1e87926a9aa6a6b2189aa6a6b2189aa719b10842258961e87a1e4),
  (64,0x7a1e4791ec7921f6b1ac769ac6b1da4210860908421820982609af5be2f59ba719c66e9c6719ba719c653962587a1e8791e87a1e442108961e87a1e4791ec7921f6b1ac769ac6b1da421086090842182),
  (43,0x2f59c7bb9c671961e87a1e4961e476bb276909e998209af5be2f59ba719c66e9c6719ba719c653962587a1e8791e87a1e442108961e8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,9)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 9 codes9 (by decide +kernel))

private def codes12 : List (Nat × Nat) := [
  (64,0x7a5e99aa6b9aa6a6b1ae420f5605083d5804218286218861ae6b9ae420f5605083d58042182420f5605083d58042182420f5605083d58042182420f543108420f542d084210a0a4290b42d0a42c0b02b),
  (64,0x7a5083d581420f560108609e96b1ac420f5605083d58042182420f5605083d580421820a4290b42d0a42c0b02bdc2f5dbef5be36ebe2fd9ae719ae6b9ae6a9aa6a9ae6b9b258962aa96258aa658a45e9),
  (64,0x962917a5e97a5e9420f5605083d580421827a5ac6b1083d581420f560108609083d581420f560108608290a42d0b4290b02c0af70bd76fbd6f8dbaf8bf66b9c66b9c66b9c658962aa96258aa658a45e9),
  (32,0x9ae717a5e9769db6910660581e998060182dc2f5dbef5be36ebe2fd9ae719ae6b96258aaa58962a9)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,12)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 12 codes12 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [
  (64,0x424300c027bdef7c0e739ce55956567b9af4390e4250e43909424300c027bdef7c0e739ceb89ce73b1a739ce55956566be55955097ba276bdaf6bd0e439094390e425094390e425094390e424300c027),
  (32,0x775a4ea509bdef7c0e739ce55956568661995655425ee86619791af6bdb36bddd4390e4250e43909)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,34)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 34 codes34 (by decide +kernel))

private def codes3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,3)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,5)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 5 codes5 (by decide +kernel))

private def codes48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.third_spec (24,5,6,48)).mpr
    (E19Case5Ordered.W024.verifyThird 5 6 48 codes48 (by decide +kernel))

private theorem checked : E19Case5Combined1.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked9
  · exact checked12
  · exact checked34
  · exact checked3
  · exact checked5
  · exact checked48

end E19Case5Combined5

private theorem E19Case5Combined1.checked : E19Case5Combined0.H1 := E19Case5Combined1.main E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked E19Case5Combined5.checked

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5Combined6

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(24, 3, 10)], Need key

private def H2 : Prop := ∀ key ∈ [(24, 12, 18)], Need key

private def H3 : Prop := ∀ key ∈ [(24, 5, 17)], Need key

private def H4 : Prop := ∀ key ∈ [(24, 12, 24), (24, 3, 40), (24, 3, 48), (24, 5, 48), (24, 6, 48), (24, 9, 48), (24, 10, 9), (24, 12, 6), (24, 12, 40), (24, 36, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19Case5Combined0.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (24, 3, 10) (by decide)
  · exact h2 (24, 12, 18) (by decide)
  · exact h3 (24, 5, 17) (by decide)
  · exact h4 (24, 12, 24) (by decide)
  · exact h4 (24, 3, 40) (by decide)
  · exact h4 (24, 3, 48) (by decide)
  · exact h4 (24, 5, 48) (by decide)
  · exact h4 (24, 6, 48) (by decide)
  · exact h4 (24, 9, 48) (by decide)
  · exact h4 (24, 10, 9) (by decide)
  · exact h4 (24, 12, 6) (by decide)
  · exact h4 (24, 12, 40) (by decide)
  · exact h4 (24, 36, 0) (by decide)

end E19Case5Combined6

namespace E19Case5Combined7

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes24_3_10 : List (Nat × Nat) := [
  (64,0x280a0480a0481405014050030040100414050120040401017044040100401011010040100405c1701004020080281105c110280a04c0401012044040100a02004048040101705c04010080200401c07),
  (64,0x399773994839977399483a4e9370dc370e9394e7394dc394e7394e539ce5370e539ce536ce539ce53b0e739574368da368dc370da368db36cda368da368dc370da368db36cda5d8e6394e5368da36812),
  (64,0x5dce6399773994839977399483a4e9370dc370e9394e7394dc394e7394e539ce5370e539ce536ce539ce53b0e739574368da368dc370da368db36cda368da368dc370da368db36cda5d8ea3a8e65dce6),
  (64,0x7a5e77ade97a5e77ade97a5ef7a5e87a1e4709ba771ac6e9ab771ac6adac6b1ac6bdaf6bdc2775ba6e9ac771ac6e9ab6adab771dc6b1ab6b1ac6adac6b1af6bdaf6bdaf6b0e6394e5368da368ea3a8e6),
  (64,0x86a0c8321a86a198661a8661986a1983e1886218862188660f86a1a8321a86a198661a8661986a1983e18862187adeb795eb791f0791e979de87a5e97a5e77a5e979de979de87a5e97a1e87b5e87a1e8),
  (64,0x368dc370da368db36cda368da36a5394cda368db36cda5da18865e97a5e97a1e97a2197a1e87a1e97a5eb86219865e47a5e97a5e97a6197a1e97a5e8865e87a1ec7a1e87a5e97a5e97a6188621983e1a),
  (64,0x865e87a26f7a1e87a5e97a5e97a66a9a9e97a66b6b26a398e5394da368da3aa5739a5539a5539a5639a5539a563a4e994e5394ce939654370e5950e5950e594ce5950e536ce5950e594e5439574368da),
  (64,0x94e539527ba126198661982609866197e5f986619865394e539866197e5f98683862197a5e97a66b7a5e87a2197a1e89bde87a1e97a5e99a9e96be1886619791e97a5e97a5e98666b7a5e99bde87a5e8),
  (64,0x9ae6f9be6b9ae6b9be6f9be6e9be6fb1e6b9ae6c9aa6a9aa6b9ae6c9ce6b9aa579825f986619868695e55956559565695a559565695a85a165394e53a165495260952549525494e539525497e5f95254),
  (64,0xb9ed4b52d4b46d39cecb9ce73b266b9ae6b9ae6b9be6f9be6f9ba6f9bec79ae6b9c66c9aa6b9aa6c9aa73ae2739cec69ae6b9ae6b9ae6f9be6f9ba6f9ae6b9b26a9aeb89ce73b1ab89ce73b1a6b9ae6b),
  (64,0x280a0480a04ad1b3aceb46e3b46d7b46ebb46ebb46d1bbaebbaeeebbae4b92e5b96e4b92e4b92d0b92e4b3aceb96e5b96ceb3ad4b92e4b96e5b92ceb4ae4b46d1b42d1b92e3b52e4b46d5b46d1b96d1),
  (64,0x368ea3a8e65dce6399773994839977399483a4e9370dc370e9394e7394dc394e7394e539ce5370e539ce536ce539ce53b0e739574368da368dc370da368db36cda368da368dc370da368db36cda5d812),
  (64,0x7a1ec7a1e87a5e97a5e87a618862197a1e97a5e77a5e979de87a5e87a2197a1e8865ec7a1e8869e97a5e7829e97a5e87a5c26e9dc6b1ba6addc6adac6adac6b1ab6b1ac6bdac6bdaf6bce6394e5368da),
  (64,0x9cec69ae6b9ae6b9ae6f9be6f9be6e9be6fb1e6b9ae719b26a9ae6a9b26a95e6097e61986617a5e97a66b7a5e87a2197a1e89bde87a1e97a5e99a9e9394e5368da36a18865e97a5e97a1e97a1e8865e8),
  (64,0x3a4e9370dc370e9394e7394dc394e7394e539ce5370e539ce536ce539ce53b0e739574368da368dc370da368db36cda368da368dc370da368db36cda5d8120280a0480a04ad1b3aceb46e3b4673ae273),
  (64,0x865e4865e87a5e979de97a5e87a5e8865e87a2197a1e979e0a7a5e97a5e87a5af709dd6e9ba771ac6e9ab771ac6adac6b1ac6b1af6bdaf6bce6394e5368da368ea3a8e65dce639977399483997739948),
  (64,0x9ae5798261986618661886619791e97a5e99ade97a1e8865e87a26f7a1e87a5e97a5e99a9e99a9e99a8e6394e5368da36a1986219865e47a5e97a5e87a5e8865e87a1e87a5e97a5e87a6187961986219),
  (64,0x97e83370db5d9e47c1e4791e47a5e97a5e87a5e87a1ed7a1e87b1e87a1e97a5e97a5e87a5e87a5e4398e5394dc36d760481804ad1b3aceb46e3b4673ae2739cec69ae6b9ae6b9ae6f9be6e9ae6b9b26a),
  (4,0xb46e3b4660)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 10)).mpr
    (E19Case5Ordered.W024.verify 3 10 codes24_3_10 (by decide +kernel))

private theorem checked : E19Case5Combined6.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked24_3_10

end E19Case5Combined7

namespace E19Case5Combined8

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes24_12_18 : List (Nat × Nat) := [
  (64,0x46929469294a529469294a508419694210841928421084a03f2844c130d62844c130a127c4e2784e2749b1389e1384e26cd52709d0fca11304c130a01304c0fc9f1389e1384e2744e26c9b26c9c26c9b),
  (64,0x795e57f5e5795f47f9f47d1fe7b5f47b5f47b5ba6e9c2719ba6e9294a5874a508421084a129621296912961d2961d0842108421286212868d284a5884a5a44a5874a58742108421084a1884a1a34a114),
  (64,0x9565694e65952539565595a559565694e5395253952186ba186ba1886619865ae6b929956554a5084210894d289565595a5595656421089525494e549521886218866198621986219862197adea795eb),
  (64,0x42108421084a1884a1a34a3884a03f2844c130d62844c130a127c4e2784e2749b1389e1384e26cd52709dd875fd7f1fc7f82d7b60d7f5fd875fd7f1fc7f1fd7b5ed835eb26729d675ae2739ce7395a55),
  (64,0x2844c130a11389e1384e2784e1389cd875fd7f1fc7f82d7b60e06759ca569565595a539965494dae42108422534a21886618866188661a865ba6b9294a5874a508421084a1284a5884a5a44a5874a587),
  (64,0x1304c1304e2784e13b61d7f5fc7f1fe0b5ed827595a5595a186b929956554a5084210894e1886219862196e9294a5874a508421084a129621296912961d2961d0842108421884a1a34a03f2844c130d6),
  (16,0xf3f1f95653795ed4a52961d29419874a1280fc93)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_12_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 18)).mpr
    (E19Case5Ordered.W024.verify 12 18 codes24_12_18 (by decide +kernel))

private theorem checked : E19Case5Combined6.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked24_12_18

end E19Case5Combined8

namespace E19Case5Combined9

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes24_5_17 : List (Nat × Nat) := [
  (64,0x6b9ae6cdae6f9ae6b9b36b9ae6d9ae6f9b86f9be711be3d9833c4f660cf1460f63fcf643cff3d90f3fd0f43d0f3f916458fa3e91645916459173c51645915459163e916459153c4f13e8fa3e8f1454f1),
  (64,0x85a1685a258522286e148521488a28852148521685a168522486e1486e1685a1684e1b8762a85a1685222852148a61689216891b26f9be6c9be6f9c76e5b26cdb26c9b36c9b2719b26c9b76b9c56b9c1),
  (64,0xad66dad66d9b66d9b6729cabc9ca72ade729ca72adeb785a168521685a148762a9b5b285a1685a166ba726ba146b9b69ca14891ae85a166ba246ba1685a246fa1685a148762a8762689a1d85a1685a32),
  (49,0x26d85a1685a167ae2a85a1688a1485216859b26f8f660e6dade168521685a147ae2a85a1685222852147be1689216891b26f9be3d9833c66dade6dadeb5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 17)).mpr
    (E19Case5Ordered.W024.verify 5 17 codes24_5_17 (by decide +kernel))

private theorem checked : E19Case5Combined6.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked24_5_17

end E19Case5Combined9

namespace E19Case5Combined10

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes24_12_24 : List (Nat × Nat) := [
  (64,0x85a1962d8b62c3a2888f0e89fc8721c866d9ce5695a5685a1962d8b62e168661885a1685a197ade5795e5795f46c9ba62d8b62d8b62d295ad294a5134a5144a5084203a2888f0e89f0e8a223c3a0e89f),
  (23,0x3219598b0e8a223c3ae8f219598b85a1962d8b62c3a2888f0e89fc8656)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_12_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 24)).mpr
    (E19Case5Ordered.W024.verify 12 24 codes24_12_24 (by decide +kernel))

private def codes24_3_40 : List (Nat × Nat) := [
  (2,0x7b819)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 40)).mpr
    (E19Case5Ordered.W024.verify 3 40 codes24_3_40 (by decide +kernel))

private def codes24_3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 48)).mpr
    (E19Case5Ordered.W024.verify 3 48 codes24_3_48 (by decide +kernel))

private def codes24_5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 48)).mpr
    (E19Case5Ordered.W024.verify 5 48 codes24_5_48 (by decide +kernel))

private def codes24_6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 6, 48)).mpr
    (E19Case5Ordered.W024.verify 6 48 codes24_6_48 (by decide +kernel))

private def codes24_9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 48)).mpr
    (E19Case5Ordered.W024.verify 9 48 codes24_9_48 (by decide +kernel))

private def codes24_10_9 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_10_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 10, 9)).mpr
    (E19Case5Ordered.W024.verify 10 9 codes24_10_9 (by decide +kernel))

private def codes24_12_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_12_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 6)).mpr
    (E19Case5Ordered.W024.verify 12 6 codes24_12_6 (by decide +kernel))

private def codes24_12_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_12_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 40)).mpr
    (E19Case5Ordered.W024.verify 12 40 codes24_12_40 (by decide +kernel))

private def codes24_36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 36, 0)).mpr
    (E19Case5Ordered.W024.verify 36 0 codes24_36_0 (by decide +kernel))

private theorem checked : E19Case5Combined6.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked24_12_24
  · exact checked24_3_40
  · exact checked24_3_48
  · exact checked24_5_48
  · exact checked24_6_48
  · exact checked24_9_48
  · exact checked24_10_9
  · exact checked24_12_6
  · exact checked24_12_40
  · exact checked24_36_0

end E19Case5Combined10

private theorem E19Case5Combined6.checked : E19Case5Combined0.H2 := E19Case5Combined6.main E19Case5Combined7.checked E19Case5Combined8.checked E19Case5Combined9.checked E19Case5Combined10.checked

namespace E19Case5Combined11

/-! Check one small group of Case 5 profiles. -/

private def codes24_5_5 : List (Nat × Nat) := [
  (64,0x3d0f53f0f53d4fa3d8f53d4f83e0f53e0f63ecfb3e8fa3e8f83e0f83e4f83e0f73d4f53bcf63d4f53d0f13d4ef3d8f53d0f13c4ef3c4f03c4f33c4f23bcf13c0ef3b8340982609826098282b8282b426),
  (64,0x600f6600f660580605803d981600f66010040100400fd401003f8f63fcff3f8ff3f8f53d4fa3e8f53d4f53d4ef3c4f53d4f43d4f53e8fa3d4f53e0f13c4f13e8fa3e8f13e0f13e4f53d4fd3d8f53d4f4),
  (64,0x6f9ae6adae6f9ac6adac6b1b16b1ae6b1ac6b9b56b9c16b9ad6b9ad6b9ad6b5ac6b1ac6b5ae6adae6c9ae6adae6c9ae6adad6cdb26b1ac6b1ad6b0f660580605803d981600f6600f660580605803d981),
  (64,0x88a22886458861f8862185e228822288222886208821f791b26c9da6c9b26f9be769ad769b26c9da6c9b26f9be769ad769b26c9da6c9af6c9b26cdb26c9b26c9ae6d5ae6b1ae6b9ab6b9ac6b9ae6adae),
  (64,0x7a5e7885e484a1d84a1685a1684a168522286e148521488a47852148521685a168522086e1486e1685a1684e1b852148521488a128521488212852148822284a1284a2085222886148521f91a1485221),
  (64,0x85a169ae6f6ba1485a169bdac9aa6b9aa6a6b1ae9aa6a9aa6b9ae6a9aa146ba6a9c66a6b26a9a9ac9b2719aa6a9aa6a851ae9aa6d9b26a6b26d3d98160181602586058096180962167a5e97a5e9791e9),
  (64,0x9aa6a9ba6e9c6719aa6a9aa6b9ae6a9aa6d9b26a9b66da428fa3e58962589625896290961e97a66d9ae167a5e97a5e9791e97a66d9ade97a5e97a5e47a66d849b2859ae9ca6b9ae6b8826f9ae6f6ba16),
  (64,0x9c66b9c66d9ae6d9aec79ae719c66b9c66d9ae6d9ae6b9c6719ae6dad6709b6b49b66d9b66d9b6b29ca6b9ae6b9be6b9be6f9ae6b9ae6f9be6e9aa6a9aa6b9ae719aa6a9aa6b9ae6a9aa719b26a9c66a),
  (64,0x791e7791ec791b26c9da6c9b26f9be769ad769b26c9da6c8f660580605803d981600f6600f660580605803d981600f6600340982609826098282b8282b6f4bd2f9bd2f9bd369dab6ada6f49ae719b66b),
  (64,0xda76adab699ae719b66b9ae719b66b9b66bb1e6b9c6719ae719b66ba428fa3e589625896258962907a5e99b66b7a5e97a5e9791e99b58160181602586058096180859e97a5e97a5e47a5e979e2179de7),
  (64,0x7a5e9791e97a5e7885e479de479de4791e46c9b2769b26c9be6f9da6b5da6c9b2769b23d98160181600f6605803d9803d98160181600f6605803d9800d02609826098260a0ae0a0adbd2f4be6f4be6f4),
  (64,0xe958009af4bd2f9bd2f9bd369dab6ada66b9c66d9ae6b9c66d9ae6d9ae6b9c6719ae6da428f962589625896258a41e97a66d9ae167a5e97a5e9791e97a66d9acf660580605809618160258602167a5e9),
  (24,0xdaa6b9c6719ae587a5e99c66b961e4769db769da6918160181603a660580)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_5_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 5, 5)).mpr
    (E19Case5Ordered.W024.verify 5 5 codes24_5_5 (by decide +kernel))

private def codes24_18_0 : List (Nat × Nat) := [
  (64,0x503c0444110411104411043e1e48c0e0380e0380e003004380e03806401004010503e0503e2903c0f0810503e0f8881004110441050140f01404441104140f83e02c0b204140f8810f8401e41110040),
  (64,0x3752d3b0ec3b0dd374dd614dd374dd6358538ce33b0ec38cec48ce238923388e2384e83a0e8490ec374dd374dd374dd490e338cec38cec0e0380e038048380e0010503e0f83e1041405014050d00f014),
  (64,0x388e23852d490e849124634ec3a1244917a374dd3752d3b0ec3b0ec374dd37585374dd3758d614e33b0e338cec3b123388e23892338923388e25f8e2388e14b4e8491245e8e849124634ec3b124374dd),
  (64,0x80df57f5f87c9f27d5f57d5f27ca037d5f5735cd72dcb72dd975dcd735cd735cb789e172dcb72dd975dcd735cd761d772dcb38923388e249124374dd374ec3b0ec374e348ce2388e248ce248ce23897e),
  (64,0x998ec490dd3b0ec374dd37666614e33b0e381e077c9f28b5ff81e0781e2d8b5f28b62d8d23b9423a8d22f8ea2f8ea2d93e2f93a2f8be4d8b63b8be3a8b62f819f87e1ff81e0881df97c9f27f5f27c9f2),
  (64,0xafac5b02c4afabeb16c0afac4b12b0a5695ac266a929ca9266a5695a5695a96a5a6298a929c99a66a729ca7a9e99a667c9f28b60d8b5f28b60d7362f72e0d49124374dd374ec3b0ec374e3490e849124),
  (64,0xf84105014050143403c050140f0111044104441104410f879b4722b46d1c370dbaf0dc36e4d36e4d5b12b4722b46d1b7ad1b76cdc3713c370dbbb12c370dd36e4c4f13c4eeec4f12c4b12b02c0b12be),
  (64,0xf0140f03ec36ebc370db92e499a9ca90ec3b1f27ca2d835f28b5f2835cb72dcb71524490dd374dd3b0ec3b0dd38d243a1244918d3b124374dd3752d3b0ec3b0dd374dd3758d614e33b0e33b0140f83e),
  (64,0x374dd81e077c9f28b63b81df28b5f2735cd72dcb72ce248ce238924490dd374dd3892338923388e25f8e2388e14b5244912463524374dd4b4dd374dd635850e0380e038048380e0010f83e0f814050d0),
  (18,0xc370d5dd856143e0f83c0f322b46d1c370dc3695ac124)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 18, 0)).mpr
    (E19Case5Ordered.W024.verify 18 0 codes24_18_0 (by decide +kernel))

private def codes24_9_17 : List (Nat × Nat) := [
  (64,0x85a1684e1b795f46c9be6c9be6f9b26cdb26c9b26b9ae6cdae6f9ae6b9ae6f94e4f53d5393d4f5515414f5394e5394f5394e5094d5314c5314b4f54c4f53d5314b4f53d4f53d5293d4fd494f46819c66),
  (64,0x6f94e4f53d85a1685a168521d89a268761685a1685a16836148520d836148521485a1685a1486e1685a1d8aa1d89a1d85a1685a3285a1685a258520d836148521483614852158521685a168521b86e16),
  (64,0x8561485a1685a148561b8521685a1b86db26f9be5393d4f73bceb399b6b79b6b79b6b7ad66d9b66d9b6729ca72ade729cab7a4e8785a168521685a146ca6d9b616859ae6ba0d6ba146ba156ba166ba16),
  (51,0x1e57ce6d85a1685a167ade57ae1685a1685a1683614836148521685a1685216859b26f94e4f66dade168521685a147ade57ae1685a1685a16836148520d85214)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_9_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 17)).mpr
    (E19Case5Ordered.W024.verify 9 17 codes24_9_17 (by decide +kernel))

private def codes24_3_20 : List (Nat × Nat) := [
  (64,0x6c9ba6b9be6b8e63b0e63a0e6521483b0ec398e839948520ec3b0dd374e6374e6398e6374e6398e338ce33b0e3394e3394ec394e305014050142b01a0881105c22088112ac11088140500b0881104422),
  (64,0xb966d9b66dae26d9b6739ca7295a879565385a16859b285a16865ae6b8e63b25594e1685a1d85a1685a1885a1685a1985214852148621785a168520d852147e5f87c9f77d5f57d9b26c9b26c9b26c9b8),
  (64,0x851b26c8e63b0e63a0e6521483b0ec05014050142b01a04417044ab046eeda26d95a873b21685a1685a14851b26c8e63b0e63a0e6521483b0ec05014050142b01a0881105c22088112ac1108aeeda2eb),
  (17,0xe63b00b02c11bbb689b656858e63b21685a1685a14)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 20)).mpr
    (E19Case5Ordered.W024.verify 3 20 codes24_3_20 (by decide +kernel))

private def codes24_12_34 : List (Nat × Nat) := [
  (33,0x36199d324cb8f4c8a32844c130d62875f99e8ea39ee7b9324c91c4c8a32844c130d6284a32844c1304c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_12_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 12, 34)).mpr
    (E19Case5Ordered.W024.verify 12 34 codes24_12_34 (by decide +kernel))

private def codes24_10_34 : List (Nat × Nat) := [
  (26,0xd5a784c932689324c878d3278a56959e1ee4c95c4c9321e0951e04c1304c13083)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_10_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 10, 34)).mpr
    (E19Case5Ordered.W024.verify 10 34 codes24_10_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked24_5_5
  · exact checked24_18_0
  · exact checked24_9_17
  · exact checked24_3_20
  · exact checked24_12_34
  · exact checked24_10_34

end E19Case5Combined11

namespace E19Case5Combined12

/-! Check one small group of Case 5 profiles. -/

private def codes24_6_17 : List (Nat × Nat) := [
  (64,0x62d8b6412863d8b4992a491294b5294a529491294a5264952549927499254a126499274a1284a12649528499274a03a0f84c0f83e0f040100411004010041104403248f1103a0f84c100401044012c4a),
  (64,0x4952661d28499274a18b4a1894912961d294a52462d8b62d264952549927499874a12649d284a18862d8b62d904a18f62d26625244a5874a5294918b62d8b499254952649d2661d28499274a1286218b),
  (64,0x8521485a168b9eb7a9e57d1fe7d1ef7cdef6f9ae6c9b2779be6b9b36b9be6b9be6f9b26c9de6f9ae6cdae6f9ae6f9be71db26c9b86c9cb6b9c56b9ae6b9b36b9be6b9ae6f9b86f9c4739be4a5874a58b),
  (64,0x61d2849a5e4a18b4a1894912449925499276225e7ae16852148521685a168521686e1485a2d8b61d8b61685a168b61485e1b8521485217926148521485a1685a1486e1685a1684e2e86e1b8b61685217),
  (64,0xa729ba6e9b9965e99665a669e96a9b9726597a14859ae6ca16852146ba1685a166b9ef6ba14859be85a14859ae7be166fa2d6ca1685a2d6ba726b9ae6da726b9b66fa1685a139d1be4a5874a58b99526),
  (64,0xc4f13df70dc4b17c4b12c2b17dff21c3f13c370dc5f12c2b17c77169b6b79ca6daf2729b6b79cab59b66d9b66daf2b79ca72ade72ade6d9b6bc9ca72adeb5ad66dafe6d9b6be9ca729ca729cab7ade74),
  (64,0x6f9be4a5874a58b4952661d28499274a18b4a1894912961d294a52462d8b62d264952549927499874a12649d284a18862d8b62d904a18f62d260e83e1303e0f83c10040104401004010441100c923c44),
  (64,0xa6e6597a6599699852166ba14859ae7be166fa65499874a1269792862d287ae16852148521685a16851ef86e1485a1b7ae1685217852147be167be16811be6b9ae6c9b2779be6b9b36b9be6b9b66b9be),
  (64,0x62d2561d284998b625244a5874a5294918b62d8b49525499874a1266218b62d8b62c3a0f84c0f83e0f040104401044123f13c4f7dc3712c5f12c4b0ac5f7fc870f9b6b79ca6d9b6bc9ca72ade9ca6e9b),
  (64,0xc866d9b66da6e9ba6e168521685a16852166ba164a5874a58b995874a12662deb85a1685a168521485a1685a14859eb7aa1685a178521485a166c9be6b9b26cdb26c9b2779be6cdae6f9ae6f92961d29),
  (26,0x797b57cfb4779de4a5874a58b631874a18762c3a0f84ec4f13df70dc4b12c4b0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 6, 17)).mpr
    (E19Case5Ordered.W024.verify 6 17 codes24_6_17 (by decide +kernel))

private def codes24_3_12 : List (Nat × Nat) := [
  (64,0x368da368dc370da368db36cda05014050140480d0100405c04010042a8110101805c0e01004048110101804c1205014050190341a068040101704404010040100405c040100e04413010040440404c12),
  (64,0x370dc394e7394dc394e7394db3b174370db398e839948520dc370e539ce5370e539ce536cec5d0dc36cea3a8e63a0e6398e63a0e6398e93a4dc370e9394e7394dc394e7394e5394e539ce5394e7394e5),
  (64,0x7c9ee791e4791e979de87a5e779de77a5e77a5e979de97a1e87a5e77a5e77a5f16c9be771ac6b1b26f9dc6b1ac6c9bc6c9ba6d5ac6e9be6b1ab6b1ba6adac6f5af6bce6370e5394dc36ce63a0e652148),
  (64,0x859e97a6167a2167a5e9859e884a1885a1685a1985214852148521685a168661a85a1685a198561b86a1a85214862128621685a198521c86e148520c8521685a1986a1685a198561a86a14852147b9e4),
  (64,0x95a539525494e549525f94e849825f859e97a5e9859e8859e97a5e9859e86ca1685a199ae6b9ae169bdac85a168666f6b21a9adac850e6370e5394dc36ce69565695a533965494ce5950db94d74370db),
  (64,0xb76efbaeebb76eeb96eabaae5b96e7b72e5ba2ddbbe6d9b66b9aec79bac79b66d9ae6b9bac79b66d9ae6b9bac79b6b49b66d9ce6b9ae6b9ae6f9be6f9ba6f9beb69ae6b9b2569825397e6097e5595656),
  (64,0x7a5e97a5b26f9dc6f9ac6b0e6370e5394dc36ce63a0e652148370dc394e7394dc394e7394db3b174370db05014050140480d0100405c04010042a8110101805c0e01004048110101804c12b76e1b96e7),
  (64,0x380401012044040601304addb86e5b9eddbbe6d9b66b9aec79bac795a6094e5f9825f7a5e97a6167a0dc394e5370db859e97a5e9859e884a1885a16865e97a5e9859e97a5e77a5e885a16865ec7a21a),
  (64,0x7a5e97a6167a5e97a21685a197b1e8869e97a5e96c9b26f9dc6b1ac398dc394e5370db398e839948520dc370e539ce5370e539ce536cec5d0dc36c140501405012034040101701004010aa0440406017),
  (64,0x7a0e6370e5394dc36f91048120100405c0401004010040440404c12b76e1b96e7b76ef9b66d9ae6b9ba56982539825f85a167a5e97a6167a0e6370e5394dc36e16859e97a6167a21285a168621685a19),
  (12,0xb76e29825f370db791e47a5e97a5e8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 12)).mpr
    (E19Case5Ordered.W024.verify 3 12 codes24_3_12 (by decide +kernel))

private def codes24_9_9 : List (Nat × Nat) := [
  (64,0x4f53d4dd9264946515435154350d4351143509414e93a4e93b4f53a4e93d4e93b4ed3a4ed3d5013d4fd3e4f53c4dd3a4e9374e93b4ed374ed3a4e93b4e9374d5374e5384dd364d53414c531485114450),
  (64,0x856158521685a168521b86e1685a1684e1b8523183e148523083e14852308521284a3084a1284a307a5be6c9be6f9d1741cf6c9b2745be749be6f9d16f9be6f9d0745d0745d073d434f53d4dd9264943),
  (64,0x9aa6a852149aa6a9aa6a50e6097e58962587a6167a5e97a5e992a1d84a1686e148520c832148521485a1685a1486e1685a14852148521284a4a84a1d8320c84a1684a168523186e14852148320c85214),
  (64,0x9b66b9ae6d9aec79aec1b2ab49b66d9b66d9ae6f9be6b9ae6b9ae6f9be6a9aa6a9ae6bb066a9aa6a9aa909825f96258961e97a5e9859e97a5e97a5f16ca169ae149be6b9ae6b9be6f85a6f85a6f9aa6b),
  (64,0x7a5e97a5e97ae12859e87a5e9831f47a5e9855f47a616859e97a6157a1e985a167a1e87a5e98c1eb7a5e97a5e88c1e87a5e97c5e87a1be6f9d050d3d4f53764992c9b26c9724c93239b66bb1e6bb06ca),
  (64,0x7a5e97a5e97c6167a5e97ade57961285a1685a16859e87a5e9831f47a5e97a616859e97a5e885a167a5f17ade97a5e97a5f17a1e97a5e87c5e87a1b26f9d150d3d4f537649929b66bb1e6bb06ca7a5e9),
  (10,0x795e97a5e97a6309b66b9ae16)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_9_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 9, 9)).mpr
    (E19Case5Ordered.W024.verify 9 9 codes24_9_9 (by decide +kernel))

private def codes24_24_0 : List (Nat × Nat) := [
  (64,0x81dff81e0781df27c9c6719c654d5354d4e54d4e451536895354d4e54d4e53d1454d1a54d534b5534b55354d434b54e51d1451d4751c6d1b46d1b45c28ca11b46d1b46d1b46d1b46d14c642285c1705c),
  (53,0x5cd02988aa2a8a95354d5353953539141b46d1b46d1711417340d0340d0340c9b30b0ac2b0a98a9a8ea3a98a62664522a8aa2a8aa338e22a8d22a8aa2a89a2d7fdf8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 24, 0)).mpr
    (E19Case5Ordered.W024.verify 24 0 codes24_24_0 (by decide +kernel))

private def codes24_3_34 : List (Nat × Nat) := [
  (58,0xb46787a9ea724e23b4e23b4e23897f388e204ad1b5ed1b46d9b46709c278a32789e28b9e1ee911ee7a9c9388ed388ed388e25fce2388ed388ed388e25fce2388e2048250481200c01)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked24_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.certificate_spec (24, 3, 34)).mpr
    (E19Case5Ordered.W024.verify 3 34 codes24_3_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked24_6_17
  · exact checked24_3_12
  · exact checked24_9_9
  · exact checked24_24_0
  · exact checked24_3_34

end E19Case5Combined12

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined6.checked E19Case5Combined11.checked E19Case5Combined12.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := E19Case5Combined0.checked
