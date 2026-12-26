import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1

namespace E19Case5SevenGroup0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(3, 3)], C k

private def H2 : Prop := ∀ k ∈ [(6, 6)], C k

private def H3 : Prop := ∀ k ∈ [(9, 10)], C k

private def H4 : Prop := ∀ k ∈ [(6, 10), (3, 17), (5, 17), (5, 20), (3, 24), (3, 33), (3, 34), (3, 36), (3, 48), (5, 24), (5, 34), (5, 40), (6, 3), (6, 24), (6, 34), (6, 40), (9, 3), (9, 6), (9, 33), (9, 36), (9, 48), (18, 0), (24, 0), (34, 0), (40, 0)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,3)).mp (h1 (3,3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,17)).mp (h4 (3,17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,24)).mp (h4 (3,24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,33)).mp (h4 (3,33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,34)).mp (h4 (3,34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,36)).mp (h4 (3,36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,48)).mp (h4 (3,48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,17)).mp (h4 (5,17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,20)).mp (h4 (5,20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,24)).mp (h4 (5,24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,34)).mp (h4 (5,34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,40)).mp (h4 (5,40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,3)).mp (h4 (6,3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,6)).mp (h2 (6,6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,10)).mp (h4 (6,10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,24)).mp (h4 (6,24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,34)).mp (h4 (6,34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,40)).mp (h4 (6,40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,3)).mp (h4 (9,3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,6)).mp (h4 (9,6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,10)).mp (h3 (9,10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,33)).mp (h4 (9,33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,36)).mp (h4 (9,36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,48)).mp (h4 (9,48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (18,0)).mp (h4 (18,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (24,0)).mp (h4 (24,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (34,0)).mp (h4 (34,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (40,0)).mp (h4 (40,0) (by decide))

end E19Case5SevenGroup0

namespace E19Case5SevenGroup1

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6], C (3,3,l)

private def H2 : Prop := ∀ l ∈ [5], C (3,3,l)

private def H3 : Prop := ∀ l ∈ [3, 12, 18, 17, 20, 33, 34, 36, 40, 48], C (3,3,l)

private def H4 : Prop := ∀ l ∈ [10, 9, 24], C (3,3,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5SevenGroup0.H1 := by
  intro h1 h2 h3 h4 key hk
  have hkey : key = (3,3) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,3)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 3 3 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,5)).mp (h2 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,9)).mp (h4 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,10)).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,33)).mp (h3 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,34)).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,36)).mp (h3 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,40)).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,48)).mp (h3 48 (by decide))

end E19Case5SevenGroup1

namespace E19Case5SevenGroup2

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data6 : List (Nat × Nat) := [
  (64,0x180c09030100006048201c010080c0607028140a01028602031000040600000140000028bc00000004c2612090000006000000000080bc0000000001e00000c0002f0803c5e04),
  (64,0x180a0000000000003000001c0281000000280008010180c0632018c80000038140000000140000000002a0c000542a050a8142a000001c0a00000246600000281232190180c00),
  (64,0x540d068341a321900402030180c060a050280e05030140201018dc0a050c80402030180c1403018286e051b8140a050c8543a0c0a8d86a350305c6806008040603018281400),
  (64,0xb0582c341c05c6806030dc68160080c06030780c0000030140000000000c000a8140a05178102a000000002030180c24000001c0a00000000a00000002a000a8142a05028540000),
  (64,0x178a81c0e1d0381c390700402030180c060f0780c060f0780c0e05030140a010080c0637028140a010080c06030180c4e031b8142c05028142a1d0a8603012088481e110903c6e1b),
  (64,0xb058100d068341a0d010786a3c1a828141f1d87c3c1f01078341e0f87c3e351d8381c0e0680c060f0180c1e05028040203018dc0a05028743018090dc3616188d07003028000005),
  (64,0xa8000000090181206048541c0e070c81a0e07038640d088481e0f088481e0f07038241208040100e070387c0e070f41c020f048221207844240f078405a100807820020f048242c),
  (64,0x1b80c060f0001400150a8142a2f0a80000110a8541a0d0d00c061a030540a150c80c063d03000001500054000003000120e0900c0611078582a050a81424160183c0c00000540015),
  (64,0x181800000a80000150a8540000000080006048181209010c86432070c81e0f088d41e16088581a0d010086a022287c8a32070c81e0f0180c1e050281424150884824161b8d02c38),
  (64,0x28482a150884824161b8d02c381b80c060f0001400150a8540a15178540004000442a150a8243403018680c15028543203018f40c00000540015000000c00048240616028143216),
  (64,0x30142a03018f40c00000540015000000c00048241c120183c2c120180c220f0300000150005400000300000120301812090b03c22350785804021a8088a1f2283c1e030183c0a05),
  (64,0x48c8640e1903c6a0f068340435010c8640e1903c1e030183c0a05028482a11090482c340b03c0603078000a000a8540a15178540a00000442a110a8181a0d0d00c061a),
  (8,0x18000bbd0480c0c00)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,6)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 6 data6 (by decide +kernel))

private theorem checked : E19Case5SevenGroup1.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified6

end E19Case5SevenGroup2

namespace E19Case5SevenGroup3

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data5 : List (Nat × Nat) := [
  (64,0x2a220a8144800050244a0e0080406240281402050c8040000008040603000000a00000000005118000000000880000108002406000000000078004203028000000000280021),
  (64,0x1301448000001400240080c06030900c24000001c0a00000000a00000000015110002a15028540a15000000e05000001224000004409068280603050142a1d110280c26018280a05),
  (64,0x180c06030783c1e24028180a010080c48050286402010180c06280180c4e24028580a05028642a1d110542212078584c1b0300402030180c1e0f000000c05000000000000180000),
  (64,0x903c1e0e090404a0e070385c2e0107824110903c1e10168403c10010782412160582c0d050683e0e070340603078140201018900a050c874560302800002a070381c0e148a40201),
  (64,0xa8040203018441e00000180000000540a000a8542a00000180a000109024150a80804030185800000a8000015000002c00000080016010142a05120281200000001c0e070a41a11),
  (64,0xa8642a030183c0a05000002a000a814480e070480603088582a050a86406030881800000a8002a00000180009070381c0e0180c24060080406030883c48050b0642a050a8143212),
  (64,0x542a15000000c0500008481e0a85404020f000000000000000200078041e12024122907038520f089241e160703824110f0442c100b0381c290780c060f028140603090582a05),
  (64,0x183c0a05000002a000a81448120180c22160a8142a190180c2206000002a000a80000060002412030181802010180c48050b0642a050a8143215008040603000000c00000002a05),
  (64,0x180000000540a000a80000060280004240f0482a020107806030b0000016000003c160f014140907844920f0b048221e0885820160780c060f028140603090582a050a8642a03),
  (64,0x90580a150180c1e05028000015000540a24070382403018442c050a80c0611030000015000540000030001209070381c0e0180c24060080406030883c0a16090040203018441e00),
  (38,0x605000000606000000000000242600000a41c0e1483c920f07038241e088381c290780c060f028140603)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,5)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 5 data5 (by decide +kernel))

private theorem checked : E19Case5SevenGroup1.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified5

end E19Case5SevenGroup3

namespace E19Case5SevenGroup4

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data3 : List (Nat × Nat) := [
  (64,0x80c06000001c0a0000000000c000140000028001600050240c010000000000400406030081c0a05018040600000180a00000000000028000803000000402008000000000000200),
  (64,0x28000000000000015028140a000001400000580000140484c2411000000c060000000000300020000001800040003c120e000000000028381a030181402010181c0a05018140000),
  (64,0x200c34000a8540007048201c0e0700402030180c0603038140c05028040a19008040603038140a050c06024170805802010180c0000028000000000140800000040603018000007),
  (64,0x183c060f000000c050000000050000000000a81800150a8142a050a8000006028000009020000612000542a00038241a030500c0a010180c141502814060a0281400000a8182a05),
  (64,0x2814321d0905836030183c1e05000000c00000700a04028101c0e07038020301848060f0183c02030180c0e050b0140a050c8040603090482a050281430110903c2e1b0b0040603),
  (64,0x10081c0e07044240f0783c1c110903c1e10040381c0e070083c11090481e12078083c200f0402c160f0481a1a050683e1e0f0381c030183c1e0f0280c0a010080c0603038142c05),
  (24,0x88442a0601078041e0a8542a0601078041e0885422150a8180415)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,3)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 3 data3 (by decide +kernel))

private def data12 : List (Nat × Nat) := [
  (64,0xb058041e09048242c0b0582c2c068341a0d1e068140a0f8683e020f078341f2287c3e45190c81a460783c06030500c060a028142a1d110542212078584c34030e04c0f030000a24),
  (64,0x283c2c061c03c0005120c81e2907858640a0f8088a32078480a0f0b018700f000144832068c8640d191181e0f068341e0f070381c2e070381c3d088481e0f088481e0f08040401e),
  (27,0xc81e29078c814021903c2405078580c0f00014480f07858141f011141e12)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,12)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 12 data12 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (39,0xc88832220c89a32271346446230c8a435290d4a04f289409e46220d48835271349a4d1e9108844221308844)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,18)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 18 data18 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (33,0x292010052402012c9029170b85249251244a4817100922512920902e239008040239008e40)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,17)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 17 data17 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (9,0x32190c85c32231186a35)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,20)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 20 data20 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,33)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,34)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,36)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,40)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,48)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 48 data48 (by decide +kernel))

private theorem checked : E19Case5SevenGroup1.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified3
  · exact verified12
  · exact verified18
  · exact verified17
  · exact verified20
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5SevenGroup4

namespace E19Case5SevenGroup5

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data10 : List (Nat × Nat) := [
  (64,0x28142a050281406030904806120a8142a05028602212090441e11078dc68160b0586e010180c060f000000c050000000150280000000a8180015028540a050a8000000018002a00),
  (64,0x88481e0f078dc86160b0dc68161c10868060301870160180c060f078140005000000015030002a050a8145e1519800000e070381c3d0180c240f0183c02030180c1e03078dc0a16),
  (64,0x507c3e1f22110760e190c81c32070c864030183c1e030183c1e050280c060f0180c1e050280402030180c06120500c06120500c6e050b0140a15028140a150e85418150c0602212),
  (64,0x903c1e0f0107888112203c22440783c20160b0582002090482412160582c08068341a0d190346432010780444220f0884405028041e220f0880a0507c8a1f0f8083c020f068141e),
  (64,0x228c81e05090586e0f000542a00000c81c3219038640e190c8640f088481e0f07038640e070c822120783c22120783c2010221102c16070381c0e070f81c0e070f47a11090481e11),
  (37,0xf000542a00000c81e441903c0a120b03c00150a800000f221141e05090586e0f000542a00000c81e44)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,10)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 10 data10 (by decide +kernel))

private def data9 : List (Nat × Nat) := [
  (64,0x28540a051580406030900c2403090540a15028142a1107858020301844060f000000c05000002a050005400000a8180015028000006028007e240184800150a8004e3f018280a06),
  (64,0x280c060f0280402030180c06120502848050b0142a05028ac2a1d0a8882a150781806030783c0a05000002a06000544c05120381c0e070a4020301848060f0080c0603078900a16),
  (64,0x14844240f078408016128381c0e070381c29148083c110904822120783c1e020f10022400783c20160b040041e0104824120904858160b104140a201003e0e0703852290180c1e0f),
  (64,0xa8442a15030fc7e0f088581e05090542a0f028542a05120442a110a8540c3f1f8a41e110b0a41e05090542a0f028542a05120442a110a8540c3f070381c29148a422120783c1c0e),
  (27,0x3c0a150a8147fbe0a8540c3f1f8a41e111483c0a120a83c0a150a8144811)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,9)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 9 data9 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (5,0x32191186446)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (3,3,24)).mpr
    (E19Case5Ordered.W027.verifyThird 3 3 24 data24 (by decide +kernel))

private theorem checked : E19Case5SevenGroup1.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact verified10
  · exact verified9
  · exact verified24

end E19Case5SevenGroup5

private theorem E19Case5SevenGroup1.checked : E19Case5SevenGroup0.H1 := E19Case5SevenGroup1.main E19Case5SevenGroup2.checked E19Case5SevenGroup3.checked E19Case5SevenGroup4.checked E19Case5SevenGroup5.checked

namespace E19Case5SevenGroup6

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec

private def H1 : Prop := ∀ l ∈ [9], C (6,6,l)

private def H2 : Prop := ∀ l ∈ [6], C (6,6,l)

private def H3 : Prop := ∀ l ∈ [12, 18, 20, 24, 3, 5, 33, 34, 36, 40, 48], C (6,6,l)

private def H4 : Prop := ∀ l ∈ [10, 17], C (6,6,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5SevenGroup0.H2 := by
  intro h1 h2 h3 h4 key hk
  have hkey : key = (6,6) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 6 6 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,5)).mp (h3 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,6)).mp (h2 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,9)).mp (h1 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,10)).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,12)).mp (h3 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,24)).mp (h3 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,33)).mp (h3 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,34)).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,36)).mp (h3 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,40)).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,48)).mp (h3 48 (by decide))

end E19Case5SevenGroup6

namespace E19Case5SevenGroup7

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data9 : List (Nat × Nat) := [
  (64,0x823e1f0ff7c3e610f783c0e07038140602f87d401f4fa823e9f4fa7c3e201067c3e1f5007d3e1fd05823ea08f87dbe2070280c05f2f97c3e200ff7c3f9fef97bbe1f0fb7dbe1fcfd),
  (64,0x7cc2e110a853e1f2f87e405f0fa7c44221038140df8fc7e3f2030180be5f2f786432110f7cc3a18fc863f2190186bea00fa7d3ea01007e43202f97fc01ff0b7fbde15097c3e1f2f9),
  (64,0x7cbe6190f83c32190c87c3e1f13863e627107e3f1f8fb874321d087d3ea01128542a25117bbf1f8fc7e40603017bc261cfc7e40602f77e3f1f901843e9f2f97cbe9ff007fc0210fa),
  (64,0x7c615f0f9843de070180411f5137d401fd047d41202f9803f9f2f77dbfa210281c0a07037ec26030180c0635198cc6225128bc49ef1684c25ef0980c062b158a44205097ec260301),
  (64,0x853f202f77bbde131484bf202f9843e9f2f97cc2e150a7c3e5f10a81c0a03017bc26290e8645218f97cc221ef97cbf1f90180c021afa89bea02f98042e150a84be5f308823e5f2f8),
  (64,0x84c2a070280c05ef098a3f61914863e5f30f7cbe60f1480c07110f89c3e02f989c0e07037e3edf70e874330f0c873f1f90c7dc31f8fc86401f5087d619f4ff8040200fa843f5f10a),
  (64,0xd23de070180411f5137d41349007f411f504d241202f9803f9f2f77dbfa01038140a031081c0a05038140a06fd8cbedf6fb863f619878644a151285429ef0980c05ef1584bde1314),
  (64,0xd3be5f9017cc21f4f97cc2e16f985c2a14f87cc21f2f87cbe348f880c06130c863e5f30fd33f203007d3eb4b017cc02170a85425f2f984411f2f982691f0f8c2be1f0fe7cc21ef04),
  (64,0x7cc4df8fb7dbea1d0cc3c32110884439f90c7dc321afa803e9f4fa7e3f219007d421f5867d42e16ff80402010b85bea10fd7c421f0f87c3e1fd087e405f2f77bc26290984615f2f9),
  (64,0x7c3e30af87cc21ef047cbe6070280c0601047d44df5007f411f5b87d41202f9803f9f2f77dbfa01018cbedf7a9866a613017cc561309d43e6030184c3218f97cc3e2901c443e1f01),
  (64,0x853f1f90180bde1d097bc2629097e3f203017cbe9f2f97cbde150a84c2a14f87c3e5f2f88940a050180c26190c7cbe61efc80c01f4fa80be6010a84c2a150985425f2f984411f2f9),
  (64,0x8140a030184c32191480c0621038140a07028140df8fc7dbedf70c874330f0c87431f8fc863ee18fc7e6e9f90c7dc3200fa7d619f50080401f4fd7eee70f877c3e30b088942a250a),
  (64,0x7c741f30584c2612f97cf460af87c3e1f305e86e1f30582ee1f901803e9f505803fba0fadc3ea0baa82ee1f3057dbfa01028140a031a8140a07197dbee19128942a13018ac261312),
  (39,0x3f1f6fa86431f4fa863ea01b9e8be1f0f87c3f202f987427a4f97e3e5f5b9dcc2612f87c3e5f3d17c3e1f2f8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,9)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 9 data9 (by decide +kernel))

private theorem checked : E19Case5SevenGroup6.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified9

end E19Case5SevenGroup7

namespace E19Case5SevenGroup8

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data6 : List (Nat × Nat) := [
  (64,0x7dbe6fefa7cbe5f3007ce05ef097c3e5f0fc7dbe608fa7cbe5f3007cbf9eef97bbe5fd807e3f2fefa7e3f1f0fa7c3e1f4f87bbf1f4f77e3e1f4f97cbe1f4f87c3edf0f87d3e5f0f7),
  (64,0x7cc1342f77bbf9f2fe803e9f57f7d3e9f0f87d3e1f0fa8946a69348d46b098389469eefb7bbde198286431f6f77dbe61ef97cbe627347e432fefa89469f8fb7bbde198286431f6fc),
  (64,0x7dbedf30c8643df2fb7cc3df2fc7e43218fc865fdf4fa805fdf57fc0e8e12f9c0bedf30c8643df2fb7cbe9f37f7ce05ef097c3e5f2f87c3e5f0fed13e1f4fe7dbe5f4f9823e5fcf7),
  (64,0x7d401f4fac1cd5f3128d3f1f70c86431f8fb7cbe9f2f97bbde138284c25f0f87cbe5f2f87dc01f8fb7cbe9f2f97f3ddf4f97cbe5eefb7cbfa01117e3f1f8fc7d3e9f4fa7c3e9f739),
  (29,0xf87d73e01008946a351a8946a12fb8643219097dcd2691a8d4461cfc863ee190c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,6)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 6 data6 (by decide +kernel))

private theorem checked : E19Case5SevenGroup6.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified6

end E19Case5SevenGroup8

namespace E19Case5SevenGroup9

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data12 : List (Nat × Nat) := [
  (64,0x7cc4e27137e431f90c7e3e9f4ff803ff4baa7fc0e2f0381c0e351a81c4a25128945e070381bf603017ebde19828641e0f078640602f77ec05f2f987be5f31389c4e06fc7fc4a130f),
  (64,0x8660a190c9ac32030184c06190180c0e071a8d40df8fc863ee18fa803ea02fb7dc31ef0980c0613097ec0602f97bc33050c7cbe5f30783c32030187e221f0f87bddfb017cbe61ef9),
  (33,0x10184c2619038bc5e2f038d40e351a81c4a25128944a2f1281c4a2f038bc5e070980c06030c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,12)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 12 data12 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (22,0x20502c4c0a7b3e9ec2a05028144313028840a05108e40a051c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,18)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 18 data18 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (16,0x8bc5e078b80c6e07178bc5e078b81e2f1503)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,20)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 20 data20 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (6,0x2050281c0a0703)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,24)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 24 data24 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,3)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 3 data3 (by decide +kernel))

private def data5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,5)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 5 data5 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,33)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,34)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,36)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,40)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,48)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 48 data48 (by decide +kernel))

private theorem checked : E19Case5SevenGroup6.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified12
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

end E19Case5SevenGroup9

namespace E19Case5SevenGroup10

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data10 : List (Nat × Nat) := [
  (64,0x843ea10fa843ea170b8540a21108840a050a813ddf6f77bbde1987863ddf6f987be5f3107e43210fa8842a15028844a2510813ddfaf784bedf707863de190f7cbe6270a7e3f210f9),
  (64,0x8140a210a8140a05099abee19098661e19099abee21108840a050e7e3f218fb863ea00fa7dbf672fb7dc3218f77dbe5eef78661e190f7cbe61ef97bbedf30f7cbe5f8fc87431f90c),
  (20,0x7dce6130c7e3f1f90e863e9f4fa8540a05028846a0510)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,10)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 10 data10 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (64,0x8cc66331480c0e050280c4207028140e050281c667b3d8cc66333d8cc6215178542a330180c5633198a46615038140603198a46629198a40603108147603018c47237198cc563315),
  (25,0x1028140b17028140e391785472050280c667b198cc6603158cc660301)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (6,6,17)).mpr
    (E19Case5Ordered.W027.verifyThird 6 6 17 data17 (by decide +kernel))

private theorem checked : E19Case5SevenGroup6.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact verified10
  · exact verified17

end E19Case5SevenGroup10

private theorem E19Case5SevenGroup6.checked : E19Case5SevenGroup0.H2 := E19Case5SevenGroup6.main E19Case5SevenGroup7.checked E19Case5SevenGroup8.checked E19Case5SevenGroup9.checked E19Case5SevenGroup10.checked

namespace E19Case5SevenGroup11

/-! Check one small group of seven-outside Case 5 profiles. -/

private def data9_10 : List (Nat × Nat) := [
  (64,0x66515ae793c9e59844221e8f2bf190c822113d0442348089ea8d46a451a8d481b044227a1b8582ccba38582ccba39e4f2790b0442abe6604422116633198cc65d1c2c160b0442a15),
  (64,0x221e82244221e82244221e97cbe4ea7472be4e91088440891088440891088c22233198cc5faf86432193308844221e8044c3d110887a22110f47a6ba0100d7402019945663319945),
  (64,0xa2b328acc5f8c864bf6652d987a3d5168a7a015299945663328acca2d15ae804035cf279229e4f2793d1e4647a3d51a8d4608a1e8e793c8c93c321933064bf192786432191102244),
  (64,0x2010080e07010080407038080402010080e06da793ce07010080e01927c64bf3d0c8649f192fcf47a3d1e852be148a69829a62f998cca5b31b411a28468a11a28468acca2b3198cc),
  (64,0x5fa74649e1927864bf5f91088446111088c24eaf93a9d1caf93a9d5f11088442211088c2220a53c2914a7dc4254e8a53c294f0a53e402038080e012a744a9d14a74522914d30534c),
  (64,0x14b302211a28459832661ea8b456651598d73c8c8f54608a1cf232190c888440891088be3d11088d7400c8221108b2c2c32190c93e325f8d53e324fafdc0e0190c93c32192fdce9e),
  (64,0x22044881622058887a2211100d74004422110b0582a150885997470b0e196110a8542a15190c86432700c864324f0c8884422110882914a785240201004a9d201006432191e8f47a),
  (64,0x8d18234808d1c2c11088542a1170110884420100804020100f47a3d3302211a28442c160b3302ccc3d5168a80403328acc4035cf27a3d5182c160a85422160b21e8e791c21c4c44),
  (64,0x14a7464321927c647a3d1e85229a60a59811a284598324f8c99945a2d1598324f8c8f47a3d51a8d48a30469011a39e4f432190c93c32221108844222f93c44220c93c32088442348),
  (64,0xa35228c160b0542b46a45182c16a39e7bfe80afa3d1e3a47aa8b46f178691e20b0582b460ad1a91460b51c2ddff4f7fcbe80a8542be70af982be5f25142a151927c64324f0c8529e),
  (14,0x3c748f1d168beaa2d168b45a35229146)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,10)).mpr
    (E19Case5Ordered.W027.verify (9,10) data9_10 (by decide +kernel))

private theorem checked : E19Case5SevenGroup0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl
  · exact verified9_10

end E19Case5SevenGroup11

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5SevenGroup12

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(6, 10)], Need key

private def H2 : Prop := ∀ key ∈ [(3, 17)], Need key

private def H3 : Prop := ∀ key ∈ [(5, 17)], Need key

private def H4 : Prop := ∀ key ∈ [(5, 20), (3, 24), (3, 33), (3, 34), (3, 36), (3, 48), (5, 24), (5, 34), (5, 40), (6, 3), (6, 24), (6, 34), (6, 40), (9, 3), (9, 6), (9, 33), (9, 36), (9, 48), (18, 0), (24, 0), (34, 0), (40, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19Case5SevenGroup0.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (6, 10) (by decide)
  · exact h2 (3, 17) (by decide)
  · exact h3 (5, 17) (by decide)
  · exact h4 (5, 20) (by decide)
  · exact h4 (3, 24) (by decide)
  · exact h4 (3, 33) (by decide)
  · exact h4 (3, 34) (by decide)
  · exact h4 (3, 36) (by decide)
  · exact h4 (3, 48) (by decide)
  · exact h4 (5, 24) (by decide)
  · exact h4 (5, 34) (by decide)
  · exact h4 (5, 40) (by decide)
  · exact h4 (6, 3) (by decide)
  · exact h4 (6, 24) (by decide)
  · exact h4 (6, 34) (by decide)
  · exact h4 (6, 40) (by decide)
  · exact h4 (9, 3) (by decide)
  · exact h4 (9, 6) (by decide)
  · exact h4 (9, 33) (by decide)
  · exact h4 (9, 36) (by decide)
  · exact h4 (9, 48) (by decide)
  · exact h4 (18, 0) (by decide)
  · exact h4 (24, 0) (by decide)
  · exact h4 (34, 0) (by decide)
  · exact h4 (40, 0) (by decide)

end E19Case5SevenGroup12

namespace E19Case5SevenGroup13

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data6_10 : List (Nat × Nat) := [
  (64,0x88442691081442150a8942a85108542a150281442572b84bedf6fba0cae570c864326130863ee190ca0cae572b863ee19409b4da6d239b48e47239fc8e20fc8649e450a7e3f24f22),
  (64,0x80c06211081c0e05038cc66030180c5633158a452031480c0e069f8bc0d3f128c44a25188940e072b95c26030186506613086406034195c0681369b48e473f91c0df9218542a0502),
  (64,0x8140a07034fc0e069f81c2a05028540a05108827605024ec293b4281c0e05038140a070380c0603108827605198cc6633188c2753b0a8bc62149d8c466031980c0603158cc662914),
  (64,0x4fd4207028840a05028140e07028140a7b3d8ccf6333d8cc2a15018cc52290a80c66291480c5e07034fd4207128bc0e032b95c32570c98406573691c8e6d2381bf24310814ae5723),
  (64,0x86406570995c26032b95c32570c9b4da6d23984066d2391c8e573691c8e6d237e431f90c7e47a45219148763ae90bee830cc3c32572b9b48e472391c3a19279149e2f1781a7ea103),
  (64,0x8bc06030c95c32570c9ac06030980c0607034fd4206fc7e431f70c9147a45028840a05028540a570995cae5710813f1f71e8dc6e7b3e9ecf67b198cc6603198a406331480bedf70c),
  (64,0x864323d1e9148a452296c8b56fb864d612fb8743218fc7dc7a45228f4b65bab916ae2f174fa7e07028140a05028140a049d8527a05178bc0d3f5081a7ea1038944a2f1781c0d3f17),
  (17,0xfb7dc06130180c32193584bedf8fc86431f8fc)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,10)).mpr
    (E19Case5Ordered.W027.verify (6,10) data6_10 (by decide +kernel))

private theorem checked : E19Case5SevenGroup12.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified6_10

end E19Case5SevenGroup13

namespace E19Case5SevenGroup14

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data3_17 : List (Nat × Nat) := [
  (22,0x1eaf54ca69329a4ca6532994da71389b4ca6d329a51269429a)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,17)).mpr
    (E19Case5Ordered.W027.verify (3,17) data3_17 (by decide +kernel))

private theorem checked : E19Case5SevenGroup12.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified3_17

end E19Case5SevenGroup14

namespace E19Case5SevenGroup15

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data5_17 : List (Nat × Nat) := [
  (17,0x994d3d5329b7abd532994ca6532f54da6d329a)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,17)).mpr
    (E19Case5Ordered.W027.verify (5,17) data5_17 (by decide +kernel))

private theorem checked : E19Case5SevenGroup12.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified5_17

end E19Case5SevenGroup15

namespace E19Case5SevenGroup16

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data5_20 : List (Nat × Nat) := [
  (2,0x140a0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,20)).mpr
    (E19Case5Ordered.W027.verify (5,20) data5_20 (by decide +kernel))

private def data3_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,24)).mpr
    (E19Case5Ordered.W027.verify (3,24) data3_24 (by decide +kernel))

private def data3_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,33)).mpr
    (E19Case5Ordered.W027.verify (3,33) data3_33 (by decide +kernel))

private def data3_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,34)).mpr
    (E19Case5Ordered.W027.verify (3,34) data3_34 (by decide +kernel))

private def data3_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,36)).mpr
    (E19Case5Ordered.W027.verify (3,36) data3_36 (by decide +kernel))

private def data3_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,48)).mpr
    (E19Case5Ordered.W027.verify (3,48) data3_48 (by decide +kernel))

private def data5_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,24)).mpr
    (E19Case5Ordered.W027.verify (5,24) data5_24 (by decide +kernel))

private def data5_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,34)).mpr
    (E19Case5Ordered.W027.verify (5,34) data5_34 (by decide +kernel))

private def data5_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,40)).mpr
    (E19Case5Ordered.W027.verify (5,40) data5_40 (by decide +kernel))

private def data6_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,3)).mpr
    (E19Case5Ordered.W027.verify (6,3) data6_3 (by decide +kernel))

private def data6_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,24)).mpr
    (E19Case5Ordered.W027.verify (6,24) data6_24 (by decide +kernel))

private def data6_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,34)).mpr
    (E19Case5Ordered.W027.verify (6,34) data6_34 (by decide +kernel))

private def data6_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,40)).mpr
    (E19Case5Ordered.W027.verify (6,40) data6_40 (by decide +kernel))

private def data9_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,3)).mpr
    (E19Case5Ordered.W027.verify (9,3) data9_3 (by decide +kernel))

private def data9_6 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,6)).mpr
    (E19Case5Ordered.W027.verify (9,6) data9_6 (by decide +kernel))

private def data9_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,33)).mpr
    (E19Case5Ordered.W027.verify (9,33) data9_33 (by decide +kernel))

private def data9_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,36)).mpr
    (E19Case5Ordered.W027.verify (9,36) data9_36 (by decide +kernel))

private def data9_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,48)).mpr
    (E19Case5Ordered.W027.verify (9,48) data9_48 (by decide +kernel))

private def data18_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (18,0)).mpr
    (E19Case5Ordered.W027.verify (18,0) data18_0 (by decide +kernel))

private def data24_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (24,0)).mpr
    (E19Case5Ordered.W027.verify (24,0) data24_0 (by decide +kernel))

private def data34_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified34_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (34,0)).mpr
    (E19Case5Ordered.W027.verify (34,0) data34_0 (by decide +kernel))

private def data40_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified40_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (40,0)).mpr
    (E19Case5Ordered.W027.verify (40,0) data40_0 (by decide +kernel))

private theorem checked : E19Case5SevenGroup12.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified5_20
  · exact verified3_24
  · exact verified3_33
  · exact verified3_34
  · exact verified3_36
  · exact verified3_48
  · exact verified5_24
  · exact verified5_34
  · exact verified5_40
  · exact verified6_3
  · exact verified6_24
  · exact verified6_34
  · exact verified6_40
  · exact verified9_3
  · exact verified9_6
  · exact verified9_33
  · exact verified9_36
  · exact verified9_48
  · exact verified18_0
  · exact verified24_0
  · exact verified34_0
  · exact verified40_0

end E19Case5SevenGroup16

private theorem E19Case5SevenGroup12.checked : E19Case5SevenGroup0.H4 := E19Case5SevenGroup12.main E19Case5SevenGroup13.checked E19Case5SevenGroup14.checked E19Case5SevenGroup15.checked E19Case5SevenGroup16.checked

private theorem E19Case5SevenGroup0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := E19Case5SevenGroup0.main E19Case5SevenGroup1.checked E19Case5SevenGroup6.checked E19Case5SevenGroup11.checked E19Case5SevenGroup12.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := E19Case5SevenGroup0.checked
