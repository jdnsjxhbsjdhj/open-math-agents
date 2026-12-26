import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1

namespace E19GeometryCompactOther3Group10

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(26, 5, 6)], C k

private def H2 : Prop := ∀ k ∈ [(26, 10, 0), (116, 6, 10), (26, 5, 18), (116, 5, 18), (26, 6, 24), (26, 20, 0)], C k

private def H3 : Prop := ∀ k ∈ [(26, 6, 10), (116, 5, 10), (116, 6, 12), (26, 6, 17), (206, 12, 0), (116, 18, 0)], C k

private def H4 : Prop := ∀ k ∈ [(116, 9, 0), (116, 3, 6), (26, 12, 0), (206, 10, 0), (116, 5, 17)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 6)).mp (h1 (26, 5, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 18)).mp (h2 (26, 5, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 10)).mp (h3 (26, 6, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 17)).mp (h3 (26, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 24)).mp (h2 (26, 6, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 10, 0)).mp (h2 (26, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 12, 0)).mp (h4 (26, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 20, 0)).mp (h2 (26, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 6)).mp (h4 (116, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 10)).mp (h3 (116, 5, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 17)).mp (h4 (116, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 18)).mp (h2 (116, 5, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 10)).mp (h2 (116, 6, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 12)).mp (h3 (116, 6, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 9, 0)).mp (h4 (116, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 18, 0)).mp (h3 (116, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 10, 0)).mp (h4 (206, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 12, 0)).mp (h3 (206, 12, 0) (by decide))

end E19GeometryCompactOther3Group10

namespace E19GeometryCompactOther3Group11

/-! Verify the whole Case 5 group from its smaller certificates. -/

namespace E19Case5CombinedSixOutThirdKey

private noncomputable def C : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6], C (26,5,6,l)

private def H2 : Prop := ∀ l ∈ [10], C (26,5,6,l)

private def H3 : Prop := ∀ l ∈ [9, 17, 3, 5, 33, 34, 36, 40, 48], C (26,5,6,l)

private def H4 : Prop := ∀ l ∈ [12, 18, 20, 24], C (26,5,6,l)

theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group10.H1 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,5,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.cover_third 26 5 6 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,5)).mp (h3 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,9)).mp (h3 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,10)).mp (h2 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,33)).mp (h3 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,34)).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,36)).mp (h3 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,40)).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,48)).mp (h3 48 (by decide))

end E19Case5CombinedSixOutThirdKey

section

/-! Check one third-mask group of Case 5 profiles. -/

private def codes6 : List (Nat × Nat) := [
  (64,0x349a8e472391c91874391a4d26f379beef77379bcde6934dd8e069349bcde6f349e8d27aba9bcf469351a8d269379bcde693d1a4d574349a8e472391c8d470349ccd269349a4d269),
  (64,0x379bcf67b379bcde80349a4de6f349e8f775379e8e6733b1dae4763b1d4ea6934a00d2694a9eef2953d9e8d26940254d374349a6eb75b95caea7a3d5e0d2693a9d4d374badd0d269),
  (64,0xbe1d0e8753a9fcfe80401fd2a7bbca54f77b4a9ed00953dde92a95351c8e472391d4ea69349bcde6f4addcde6f379a4d29634a54d269379bcd27a34dd4de7a351c8e472461c8d269),
  (64,0x351a8e472461c8e475391c8ea75381c0de6f379a8d47239230e4723a9d4e4723a9d4e070379bcde95be9bcde6f351a8e472465c4e472461c8e070379bcf67b379bcde803a1d10e87),
  (64,0x351c8e469349bcde6f34ddcdf77349c0d269349bcde6f349e8d27aba9beea7a3d1e8d26a34dd0d469349bcde6f349e8d26aba1a4d472391c90a77bf9dcec773b9d8ed723b1dafd72),
  (64,0x3d202e869349bcde693d1eeea6fba9e8f47aba1cce6763b5c8ec763a9d4d269401a4d2953dde52a7b3d1a4d2804a9a6e86934dd6eb72b95d4f47abc1a4d2753a9a6e975ba1a4d269),
  (64,0x40254f77a4aa54d472391c8e4753a9a4d26f379bcd295bb9bcde6fbb9e8d2694b1a52a69ba1a4d269379bcd27a34dd4df753d1e8f46a391c8e48c391a4d26f379a4f67b379bcde7b),
  (64,0x3a9c8e4753a9c0e06f379bcd46a391c8e4723a9d4e070379bcde70be9bf3c6a351c8e472461c8e070379bce07b379ece87443a1ef8743a1d4ea7f3fa01007f4a9eef2953dded2a7b),
  (64,0x34dd2eb74349a4d26a351c8e47239230e872349a4de6f37ddcde69381a4d26f379bcd375ba9bcde6f3d1a4d378351a8d269379bcde693d1a4d574349a8e472391a8d47239230e472),
  (64,0x349a4de6f3d9ecde6f37a00d269379bcd27a3ddd6ea6f379bcf480399ccec76b91d8ec753a9a4d280349a52a7bbca54f67a349a5009534dd0d269badd6e572ba9e8f578349a4ea75),
  (64,0x3a1d4ea7f40200f7794a9ed00954a9a8d47239230e4723a9d4e4723a9d4d269379bcde95bb9bcde6f349a52c694a9a4d26f379a4f469badd4de6f379e8d46a391c91971391c91872),
  (64,0x429dcef7f3b9dcec773b9d8ed723b1dafd72351a8e472461c8e475391c8ea75381bcde6f351a8e472391c8ea75381bcde6fbe9bcd46a391c8e48c391c0de6f3d9bce87443a1ef874),
  (11,0x6df6c73349a4e669349a4d269)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,6)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 6 codes6 (by decide +kernel))

private theorem passes1 : E19Case5CombinedSixOutThirdKey.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact checked6

end

section

/-! Check one third-mask group of Case 5 profiles. -/

private def codes10 : List (Nat × Nat) := [
  (64,0x3a9c0e06f379bce8703a1d0e472381c0de6f3d9d0e8743fa05007f3d9ece672349a4de6f349a4d273391c8e46b391a4d26f379bcf669349a4f669349bcde69349ecdc6f3d1a4d670),
  (64,0x4a9ed3a953da610098399c8e472391d4ea69349bcde6f4addcde6f379a4d2964a9a4d26f379a4f469371bcf472359bcf67b379bcde7a371bcf4833f1f8ee7641208e472391d4e472),
  (64,0x371bcdc7a3d1f8fc763f1dcec763e1f0e472461d4e4723a9bcde743a1c8e48c391c8ea72391d4ea70381bcde6f4aa04de6f379c8e48c359bcf67b379bce87443a6532753fa05007f),
  (64,0x4c9d4fe81401fd2a7b4ea54f69840260e672391c8e4753a9a4d26f379bcd295bb9bcde6fbb9e8d2694b254d380349a4de6f349e8d26e379b8f47a3d1c8d66f3d9ecde6f3d9e8de7a),
  (64,0x391c8f86b379ecf66f379bcf46e371bcde7a391c91875391c8ea6f379d0e87239230e4723a9c8e4753a9c0e06f379bce095409bcde6fcf1c8e48c359bcf67b379bcf6983a1d10e99),
  (64,0x37a04de6f379c8e48c359bcf66f379d0e8874ca64ea81401ed3a95401cce67239230e4723a9c8e4753a9a4d26f379bd2b77379bcde6934a592a69349bcde693d1a4dc6e379bcde7a),
  (64,0x3a6e0e67343218d269379bcd269349a4d26e37218dfb5da1b8dc6f371e8d87e3b9f8fa763b1f0fc773b1d8f87c391c91875391c8ea6f379d0e87239230e4723a9c8e4753a9c0de6f),
  (8,0x436e50c6f379d37074)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,10)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 10 codes10 (by decide +kernel))

private theorem passes2 : E19Case5CombinedSixOutThirdKey.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact checked10

end

section

/-! Check one third-mask group of Case 5 profiles. -/

private def codes9 : List (Nat × Nat) := [
  (64,0x3e9f0e472359bce874391c0e06f381ecf672379a4d273399c8e472359acd269379bcd27b3d9a4d2693d9a4d26f349b8dc6f371e8d869349acd26b349b0d270361a4e669349a4d269),
  (64,0x379d0e87239230d670381bce07b3d9bcde7b4c2013072391acd66f379a4d296349a70069379e8e673391c8f86b349a4de693d9ecde6f3d9e90098371b8de6f371e8f46c359b0d87e),
  (64,0x379ed30804c1c8e46b359bcde6934a58d269c01a4de7a399cce4723e1acd269379a4f67b379bcf67a40260dc6e379bcdc7a3d1b0d66c361f8fa7e3e1f0f872391acde72391ace86f),
  (64,0x359bcde6934a58d269c01a4de7a399cce4723e1acd269379a4f67b379bcf67a40260dc6e379bcdc7a3d1b0d66c361c8e46b379c8e46b3a1bcde743a1c8e48c359c0e06f381ecf66f),
  (59,0x6e50c6f3a1d37086379a4d27339a18d269379a76bb4371b8de6e3d1b0d66c361f8fa7e3e1f0f872391acde72391ace86f379d0e87239230d670379ecde6f401c8e46b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,9)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 9 codes9 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [
  (64,0x351acd46b359a90c99359a8d46b3c9a8d46b359e4f26a356090c9935a04f2813c9e53a7e3e9f8f87c3e1a8d46b3c9a8d46b359e4f26a356090c9935a04f2813c9e53a7d351e4d481),
  (8,0x436e8fc7d3f1f0f87c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,17)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 17 codes17 (by decide +kernel))

private def codes3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,3)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,5)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 5 codes5 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,33)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,34)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 34 codes34 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,36)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,40)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,48)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 48 codes48 (by decide +kernel))

private theorem passes3 : E19Case5CombinedSixOutThirdKey.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked9
  · exact checked17
  · exact checked3
  · exact checked5
  · exact checked33
  · exact checked34
  · exact checked36
  · exact checked40
  · exact checked48

end

section

/-! Check one third-mask group of Case 5 profiles. -/

private def codes12 : List (Nat × Nat) := [
  (64,0x3a9d4de72391d4ea75379bce874391c91872395c4e472461d0e070379bcde7b3d9bcde6f3d9ed007b3a1d0ea75402552a7b40254f7814a9c8ea6f379a4d29634a54de69391bce870),
  (64,0x391cae27239230e870381bcde6f381ecf66f379bcf77b3d9ed007b3de04e8743a9d500954a9ed00953de052a723a9bcde6934a58d29534e7cd26f349e8ee763b1d8ec9b4d9c8e475),
  (64,0x3a1c8e48c391cae27239230e870379bcde7b379bcde7b401ece8743a9d500953da012a72391d4ea75379bcd2694b1a52a6f349bce4723a9d4ea6f391c8ea753a9bcde743a1c8e48c),
  (30,0x3726f3a6e0ee773b1dae4763b26cec764da6ce4723a9d4ea6f391c8ea753a9bcde74)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,12)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 12 codes12 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [
  (64,0x409e4fc773f1f4ec763e1f8ee763b1f0f88743264ea6a351d4f279351ab0486b99a8d475351a8ea75409e4f279409e4f27943a19326b3ca04f279429dcee6a351a8d4843c9e4d481),
  (50,0x10c7e3b9f4ec7e3b9d8ec7c3e2193275351d4d486351a8ea75431ad0e864c9d4d46a3a9e4f26a35218d46a351d4ea813c9e4f2813ca18d679)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,18)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 18 codes18 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [
  (47,0x1dcee763b1d8ec9b4d9a8ea753a9a8ea6a351d4ea75421a8ea843b9dcec76b91d8ec9b3b1d9369b351a8ea753aa10d46a3a9d4ea84)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,20)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 20 codes20 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [
  (29,0x753b1d8f87c3b1d8f8753a9d4ea763b1f0f8763b1f0ea753f1dcec7643a18ea75)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.third_spec (26,5,6,24)).mpr
    (E19Case5Ordered.W026.verifyThird 5 6 24 codes24 (by decide +kernel))

private theorem passes4 : E19Case5CombinedSixOutThirdKey.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact checked12
  · exact checked18
  · exact checked20
  · exact checked24

end

private theorem checked : E19GeometryCompactOther3Group10.H1 :=
  E19Case5CombinedSixOutThirdKey.main passes1 passes2 passes3 passes4

end E19GeometryCompactOther3Group11

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19GeometryCompactOther3Group12

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(26, 10, 0)], Need key

private def H2 : Prop := ∀ key ∈ [(116, 6, 10)], Need key

private def H3 : Prop := ∀ key ∈ [(26, 5, 18)], Need key

private def H4 : Prop := ∀ key ∈ [(116, 5, 18), (26, 6, 24), (26, 20, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group10.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (26, 10, 0) (by decide)
  · exact h2 (116, 6, 10) (by decide)
  · exact h3 (26, 5, 18) (by decide)
  · exact h4 (116, 5, 18) (by decide)
  · exact h4 (26, 6, 24) (by decide)
  · exact h4 (26, 20, 0) (by decide)

end E19GeometryCompactOther3Group12

/-! Split the six-outside certificate with first mask 10 by its second mask. -/

namespace E19GeometryCompactOther3Group13

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec

private def H1 : Prop := ∀ b ∈ [10], Need (26,10,b)

private def H2 : Prop := ∀ b ∈ [12], Need (26,10,b)

private def H3 : Prop := ∀ b ∈ [17], Need (26,10,b)

private def H4 : Prop := ∀ b ∈ [18, 20, 24, 3, 5, 6, 9, 33, 34, 36, 40, 48], Need (26,10,b)

private theorem main : H1 → H2 → H3 → H4 → E19GeometryCompactOther3Group12.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (26,10,0) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,0)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.cover_first26Ten
  intro b hb
  change b ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,6)).mp (h4 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,9)).mp (h4 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,10)).mp (h1 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,12)).mp (h2 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,48)).mp (h4 48 (by decide))

end E19GeometryCompactOther3Group13

namespace E19GeometryCompactOther3Group14

/-! Check ordinary six-outside profiles with a fixed second mask. -/

private def codes10 : List (Nat × Nat) := [(64,0x9b4da592d96cda5b2c9bcb25d2c964b65b369acb2693399cb2592c70b85c332994c6632d96cc25b2d96cc6632d96cc25b2f97cb25b2d974b6592c964b65b2e96cb1c2e1964b2592b), (64,0x9dcc66d369bcda6d369bcde634199d028133a050267339fcda6d379b4da6f379f4ddca4a2512a7a4a24cce793299cce673396cb66733994ca5b2d9dcb6753399cce5b2d99ce67136), (64,0xa2d02814098d028131a0502614098cc662e524929cb4425510944a9e928924999d02814099d028133a1d0e634199d026740a04ce6740a04ce7f369b4da6f369b4c67731a14c67731), (64,0x254ca672d96cce672d9b4b25b2d96cb6593399cb2592c254f4944a254f49449984cc94e5a212a884a9e928924aa2128934099d028133a04ce813399d02674070b8688e170b8688e1), (64,0xa05026d379b4da8136994ce5b2d99cda6d2d96cce5b36964b65b2d9acb25b2c99ccf532c964b3512c964b4944aa21289540a04ce8140a0500924aa04ce8140a04da6f369b5026c4a), (64,0x974b8944a25510944aa05028140a05009344255028140a0500953d2512a65ad99cb65b3396cce5b2d96cda5b2d96cb667acd6cce59ac964b2592da05026740a05026d409fd026740), (42,0x2853b984ee65ade9cef5b3b97cba5d3297cca7732994bfa92e974bba7d2d6eb7532e974ba57d1974bb512b95ea7a130)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,10)).mpr
    (E19Case5Ordered.W026.verify 10 10 codes10 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group13.H1 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl
  · exact checked10

end E19GeometryCompactOther3Group14

namespace E19GeometryCompactOther3Group15

/-! Check ordinary six-outside profiles with a fixed second mask. -/

private def codes12 : List (Nat × Nat) := [(64,0x99d3594ca6551e66d56ab569131a64c5ab4b6ab2995316ab29954aa45229146a351a8d49a351a66d56532a9146a351e8c4a680d66732994ec6a351accc6ac4a33128cd26231188c4), (64,0x998d5894662519a4c462310954e25341a0ca2512a9cd0680d46a366f5446d501b5406cde1b5406cde651569aca6532a9ed56acc5aad56acc5aaca98b5594ca65340944a2553894d0), (64,0x198cda5331ab128cc4a334989abd531188c419928954e253406b33998daa0361b32a61316acc5aaca2512995336acc1ab48a34c5aaca655228d48a332a8d47253406b33994ec6a35), (64,0x6512a9c4a680d667331acca76351acce76351ab128d46693118933198d66733654c262d598b569148a432a90ca99b5660d5a451a62d56532a9146a45199546a38d667329d8d46a33), (64,0x65355aad565329a53b9db4a653b6934bb1d7ebb4a653b6934bb1d7ebb49a4d2eb75badd6ea928944aa7129a03599ccc6c36a80d86cca9835662d56512a9c4a25329ab306ab5594ca), (4,0xa1329aad5)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,12)).mpr
    (E19Case5Ordered.W026.verify 10 12 codes12 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group13.H2 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl
  · exact checked12

end E19GeometryCompactOther3Group15

namespace E19GeometryCompactOther3Group16

/-! Check ordinary six-outside profiles with a fixed second mask. -/

private def codes17 : List (Nat × Nat) := [(64,0xa25106d4e1b539a140a05369b406f5128836a20d9bd441b5106d501b379bd406532a80ca65531aad56ab55aad56535594ca6534288d3a23429cd36850194ca6ab5698d56ab2994ca), (47,0xda88361b5106cd3a0502814d653568140a03286c36a20d86d40a05029ae1a20d994d5a0501a740650da9c361b0da9c366832994d0)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,17)).mpr
    (E19Case5Ordered.W026.verify 10 17 codes17 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group13.H3 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl
  · exact checked17

end E19GeometryCompactOther3Group16

namespace E19GeometryCompactOther3Group17

/-! Check ordinary six-outside profiles with a fixed second mask. -/

private def codes18 : List (Nat × Nat) := [(63,0x12a884a255028140a0128944aa21289540a05028140a0128953d25128953d25126a753a23968944254f4924aa21268140a054e8140a0511c34470b8688e1a2d028140a0502a540)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,18)).mpr
    (E19Case5Ordered.W026.verify 10 18 codes18 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(23,0x12a9c4a68534944a2553894d0a6928954e25341a0caa753a9b4d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,20)).mpr
    (E19Case5Ordered.W026.verify 10 20 codes20 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(2,0x94d0)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,24)).mpr
    (E19Case5Ordered.W026.verify 10 24 codes24 (by decide +kernel))

private def codes3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,3)).mpr
    (E19Case5Ordered.W026.verify 10 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,5)).mpr
    (E19Case5Ordered.W026.verify 10 5 codes5 (by decide +kernel))

private def codes6 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,6)).mpr
    (E19Case5Ordered.W026.verify 10 6 codes6 (by decide +kernel))

private def codes9 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,9)).mpr
    (E19Case5Ordered.W026.verify 10 9 codes9 (by decide +kernel))

private def codes33 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,33)).mpr
    (E19Case5Ordered.W026.verify 10 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,34)).mpr
    (E19Case5Ordered.W026.verify 10 34 codes34 (by decide +kernel))

private def codes36 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,36)).mpr
    (E19Case5Ordered.W026.verify 10 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,40)).mpr
    (E19Case5Ordered.W026.verify 10 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26,10,48)).mpr
    (E19Case5Ordered.W026.verify 10 48 codes48 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group13.H4 := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked18
  · exact checked20
  · exact checked24
  · exact checked3
  · exact checked5
  · exact checked6
  · exact checked9
  · exact checked33
  · exact checked34
  · exact checked36
  · exact checked40
  · exact checked48

end E19GeometryCompactOther3Group17

private theorem E19GeometryCompactOther3Group13.checked : E19GeometryCompactOther3Group12.H1 := E19GeometryCompactOther3Group13.main E19GeometryCompactOther3Group14.checked E19GeometryCompactOther3Group15.checked E19GeometryCompactOther3Group16.checked E19GeometryCompactOther3Group17.checked

namespace E19GeometryCompactOther3Group18

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes116_6_10 : List (Nat × Nat) := [
  (64,0x3f8d9364fe408d735d0235cd735cdb3c0d9364d835d0235cef39ce739cd3370dc3f8dc4350d434fe3f8fe370ee398dc370dc3f90040917408fc3f0da408fc45cfc3f1173f0d5434fe3f0fc3f0d93a8d7),
  (64,0x3f0fc3f0fc3f1b93f9b83f0fc3f0fc3f0fb3f0d73f0fc3f1b739ce7360d83f8ef458e739d1934ce739cd33f8dc370fe370e6398e63f8fe3f8d8360d93a8e83a0e739cd8364d9360fe35ce6398d936518),
  (64,0x4350d4350b42d0b4350d4361f45d1787e1f4350d434e0434f83e1173e0f84290d4350a8b0fe370dc371b8364d93f8d7398e63650235cd935d02370dc3f8dc368e64090236902398dc37100408da40900),
  (26,0x39ce78ba288a51639e26898e83a0e789a288b62689a29458e739ce73810d434e0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 10)).mpr
    (E19Case5Ordered.W116.verify 6 10 codes116_6_10 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group12.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked116_6_10

end E19GeometryCompactOther3Group18

namespace E19GeometryCompactOther3Group19

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes26_5_18 : List (Nat × Nat) := [
  (61,0x7c3e61f0e9b3e9f0f8a25161945835127138a23e1f31187c226d3f874da89458651289447e3e9f0fc7c3e60d449cc1a8938a23e27cf89b5128950a73e9f8fa7c4e27144a6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 5, 18)).mpr
    (E19Case5Ordered.W026.verify 5 18 codes26_5_18 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group12.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked26_5_18

end E19GeometryCompactOther3Group19

namespace E19GeometryCompactOther3Group110

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes116_5_18 : List (Nat × Nat) := [
  (19,0xbc2f09b26c9b2f0be2f8c22f8c326c9b2f0bd2f8c2308be)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 18)).mpr
    (E19Case5Ordered.W116.verify 5 18 codes116_5_18 (by decide +kernel))

private def codes26_6_24 : List (Nat × Nat) := [
  (8,0x68b45a2d068b45a0d0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 24)).mpr
    (E19Case5Ordered.W026.verify 6 24 codes26_6_24 (by decide +kernel))

private def codes26_20_0 : List (Nat × Nat) := [
  (2,0x12492)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 20, 0)).mpr
    (E19Case5Ordered.W026.verify 20 0 codes26_20_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group12.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked116_5_18
  · exact checked26_6_24
  · exact checked26_20_0

end E19GeometryCompactOther3Group110

private theorem E19GeometryCompactOther3Group12.checked : E19GeometryCompactOther3Group10.H2 := E19GeometryCompactOther3Group12.main E19GeometryCompactOther3Group13.checked E19GeometryCompactOther3Group18.checked E19GeometryCompactOther3Group19.checked E19GeometryCompactOther3Group110.checked

namespace E19GeometryCompactOther3Group111

/-! Check one small group of Case 5 profiles. -/

private def codes26_6_10 : List (Nat × Nat) := [
  (64,0x5eb857abd70b616aa954afd7ea954aa552a95faa576bb5dadd6ebb54ad552a954afd7ea9673395aad56b399cad56b8192c965b259cce56ab55ace6a37d52a955ab556b85c2ad56ab),
  (64,0x5a2d19ee65a2d176bb5aad56ab158b3d5aad67b9968b45e2f178d172aa552a958ac552a96b2d96cb6722d952a954aa562ce672d168b46738d92b45a3399cb46738952a955aad56bd),
  (64,0x6c2d56ae85aad57ebf5aaed76b55aaed76bb5baed84bd5eaf17abd5eaf1a2d872b0582b55aad56ab158ad56ab158b755aad56aed76b55ab3d5aad5daed6cb65b39d6cb65bad99eb4),
  (64,0x58b399cb45a3399cc967b3968ce672d19ce254aa556ab55ad57ead5eaf57abd5eaf1a2d16c2f57ad172ac56ab558ac562bc5e2f1a2d15b2d962b65b2c562bd5eaf57ae1613617abd),
  (64,0x58ac57ae15fad56abf5faf57abd5eb456ab55fac55abb5dad56abf58ad56ab167ab55acf56ab55ab7732d56abf56b3d5abc72af1a2d154aa562a954aa552b158aa56ce454ad952a9),
  (64,0x6733992cf67339c4b4d3b399cb46738952a955b1d56ab55aad56c562aad6abf56b399cad56ab5a8c756b197abd68b4562e55e2f1cad168b4578d168ac56cb658ac582ea58b05d4b1),
  (64,0x56b755ab55aafd62ad5daed6ab55fac56ab558b3d5aad67ab55aad5bb996ab55fab59ead54aa562a95a2a552a958ac552cf6733d9cb6722d19cce64b3952b654aa562ce672d168ce),
  (64,0x5b391c8a954ad96ce458aa552b1672d168ce64b3d9cb4672d152a954ac562a955aad96cb55aad7ae15fad56abf5fafd5ab55fab562b15b2d962b15a3a982ea58ac562cf67afd6abf),
  (64,0x68b45a2bc68b4562b658ac5d4ea58ac562bd70afd6abf5eaf57abd68af57ad15aafd62bb5aafd62b558add6abf72af178e568b45a2bc68b4562a954ac552a954ac552a958ac552b6),
  (64,0x58ac568d66b32d978c5a325acd6c6359adc35a2d192c95c2e170b158b2d56ab55aad56ab65aad56c555efb7cbfe0ab787c25fab77fbf56ab58dbe56b19a2bd5eb45a2b168af178e5),
  (11,0x2c5ceb1e0ac78bc1e0ac7198c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 10)).mpr
    (E19Case5Ordered.W026.verify 6 10 codes26_6_10 (by decide +kernel))

private def codes116_5_10 : List (Nat × Nat) := [
  (64,0x27c9223c8a250822088a22882228892ac9b26cbc294a52b4ad2bc8f21c8723ca2288ac250a2288a2294a2240902948a2388e2348e230ad2489223ca2288ac28ca2288a222882208a220889204a2204a2),
  (64,0x2a4ad220a9288a22dca2288a2294a22acaa280a52b4882a4a2288ad294a5288b42889b26c9b2808f23c8721c8f23c8f2289424090244b2240902448d2588e2388d2348e290902408f2288d2388e2288e),
  (64,0x21ca2288946b4a52288e239ac6759d6aca2289aa250a2288a6228892088228882224a1288a16a4a6284a22308c280a026c9b280a026c9b280b2220b6220be220882d4ab2a8bc26c9b2f0a5294ad2b4bd),
  (64,0x23ca828df828ca328ca87d0a32a1f429df728caf28ca37dc917ec91220a5220a229488288a5288b42c8b221c8a6788721c8d2588e2388721c8a2388e2399d6ac8a208822288220889228896b8a52959f),
  (56,0x281ff83caa2a5fe2a8a97fa0f7fc9c2708f23dfa7f09024090290a483890240a47f0922488f23e0d7d1f4835f48360c82caa2a89123dfe7e8a82a1f9240a87e60a7f88f24892)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 10)).mpr
    (E19Case5Ordered.W116.verify 5 10 codes116_5_10 (by decide +kernel))

private def codes116_6_12 : List (Nat × Nat) := [
  (64,0x44d1c3a0e739ce7360d9364d834cd7364d941505414d735ce6398dc370db438dc3710e390fa3e8e43c0e4390fa364d9360d735cf03e8e734cd3380dc370dc4391b370dc34cfa3691a468fa3e8fa3e8d5),
  (64,0x46d1b46d1b87227438d9364d935cd93650e35ce6398dc420fa364d76e90e370fa3e91a3e91a468e739cd834cd339ce734cd334cd334d1d3a0e83a0d8360d83a0d8360d8364d9360d9364d936505414d9),
  (19,0xe739d25414e83a0e88ad053a0e839d1b4162a46d1b39d1b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 6, 12)).mpr
    (E19Case5Ordered.W116.verify 6 12 codes116_6_12 (by decide +kernel))

private def codes26_6_17 : List (Nat × Nat) := [
  (64,0x77385dcd369bb1a6e865329d6d5743a1aae86534da2d165355d0d5653415ed168345a0d1683a994ca652bdd4de773b5d8d96f3b1b2eb743a194e8653add2d56ab415ed175329d2d5),
  (53,0xd168b455ed168b45dcee7634da2d1653ab32ea753a9d0ca653adaad574329aae86ab29a6d168b4594d057b95a2d168b41a2d175665d4eaccba9d4de)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 6, 17)).mpr
    (E19Case5Ordered.W026.verify 6 17 codes26_6_17 (by decide +kernel))

private def codes206_12_0 : List (Nat × Nat) := [
  (24,0xcdd2d1a3d0cfcfcecdcbcd93cb93cdcda7cc7acc8047724e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 12, 0)).mpr
    (E19Case5Ordered.W206.verify 12 0 codes206_12_0 (by decide +kernel))

private def codes116_18_0 : List (Nat × Nat) := [
  (6,0x59cef5a95c5715c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 18, 0)).mpr
    (E19Case5Ordered.W116.verify 18 0 codes116_18_0 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group10.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked26_6_10
  · exact checked116_5_10
  · exact checked116_6_12
  · exact checked26_6_17
  · exact checked206_12_0
  · exact checked116_18_0

end E19GeometryCompactOther3Group111

namespace E19GeometryCompactOther3Group112

/-! Check one small group of Case 5 profiles. -/

private def codes116_9_0 : List (Nat × Nat) := [
  (64,0x501364d9364fd3e4e1394f13c4f13b4d93d4ed364f13b4e9394e1344d9374d1364d1354cd344cd304bd304bd324a5314c12f4a5284a1274b12c4b5304bd2e4a52849d2c4b52c4ad2a4a9294a12749926),
  (64,0x4e9444e93a50d364d9364f948531485214b5254750d435154a4f93e4e1494f13c4f13b4f53b4ed3e4f13b4f13b521485193951d4350d454d94651d4650d454e9444e93a50d364e93a4e539509364d941),
  (64,0x6f5bc6ed54551505495455154545525495555153549515414f5414f5393e5214c4c1304a5435213e4f93e4a5494f13c4e13b4ed4d4f13c4f13b4f53b4ed3e50d3c4ed45521304a5435194750d4351528),
  (64,0x4e5424d936505424d9c871d364d9c6519394f13c4f13b4d93d4ed367153c4ed3a4e5c470d364dd354d9c24d5354d5334cdc14cd334bd294b9be49dc04b52d4bd2e4a5be49dc04b5c06fd2a4a9296f927),
  (64,0x4f13b4f53b51d3c4ed454a539519474a5295152e4e92e4e93a7253a4a5364d9364d9cc51d47515c44f13c4ed3d4ed3c4ed3c4ed464e54772d395153651947519465153a7293a4e9c94e9464d93a4e939),
  (64,0x502439093f4f93e4e241901384e23f8fa3e8f9388f93f8f5384e1348ee3c4d1344d23b8e63a4d1348e5308e2384a1284b12c4ad308e2378d9284b2354b12b8d2344c1288ce328c6304a5294f12f4ed3c),
  (64,0x531304c14b50e4a9254350e474a1444a12850d284b12c4f94c9314b925434f93e4e2404e13e50d4b92d4c92e4b52e419254350e475124a9254b50e475124851143512474fe46501409164390e4450140),
  (15,0x13e5313052d3e4f93890138902404f94350e4b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 9, 0)).mpr
    (E19Case5Ordered.W116.verify 9 0 codes116_9_0 (by decide +kernel))

private def codes116_3_6 : List (Nat × Nat) := [
  (64,0xe4390d40401004010350100300c3500c0300c370dc030f80300c3500c030f40300c0300c3c0ec3a0e83a0d4390e4370e4390e0350e0360d8370d8360d0360d0350d0340c80300c3200c0300c320cc32),
  (64,0x10c4212004010040104711c0300c4600c0300c4511403104461040300c451140310444104431084110841104101003a010040e83a0d40401004010040d40400c030d40300c030ec3a0e83a0d4390e43f),
  (64,0xe4391184600c031184600c3d1100300c100e83a0100411c471140300c4500c3a11438010471140300c4500c450f40300c031284a1284a124040104711804010040104711c0300c4600c0300c4511403),
  (64,0x130451144313c4a1284a1283a0e83a0e8040103a00c3b0ec4e010040d43511803130030100410c431080300c4200c4d1343b0e83a0e84b1304612c390e442108390e0460e03b010040d435118030dc03),
  (64,0xc0300c4500c4462c4f62d8b00c03628340d0491283a0e83a1284a1284a0e83a0e83a1403a0e846140501404e13846118400e83a11c47114531144a1284a128491404711c46148511404711c4713046),
  (64,0xd9e40d8360d804011e4011e378842789e2010360d836784476344611c461444c0ec3b00d8c1444b1304b0ec4600c390e40300c4500c0300c0300c030ec47119856140300c036158511c0300c4600c03),
  (41,0x4910de810de810dea7a5e8010041084d135e579c040dc36798360d8040dc360100401004040100100410804011e50100401036)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 3, 6)).mpr
    (E19Case5Ordered.W116.verify 3 6 codes116_3_6 (by decide +kernel))

private def codes26_12_0 : List (Nat × Nat) := [
  (64,0xad56ab4d0ac34da0caabd694b57ac34eb0d3ac37ab4ca65329ab596ab5594d565342b0ca6ab29a0d369d5dbc7e6532aacd565559aaca65341a0caab35594caaad52a95465551a495),
  (64,0x6ab2994d36ab29a0d069d5da67e65355aacaab35594ca6834194d5ab35594caaad52a955aa32aa8d24ab41a15870d61c29f3f56ebb5dad56ab07eae561c3584d1fab07eadd6ab75a),
  (64,0x6ab5595566ab299555aa55194d5ab35594caaad52a955aa32aa8d2693492a9568341c39c4fd7738e5ad56ab5583f561c2e1add6eb55bad34da157ce342b55a69d61a6d365356b6d5),
  (64,0x68341c35dce396b0e170b4eaf9c68561a6d369b41a0d369d5da67e65355aaca6ab2994d0abb4da0ca6ab5594ca65341a4d269256b55aadd6ab75aad56994d5adb55aaca6535594ca),
  (10,0x194d565355a4d269349a495)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked26_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (26, 12, 0)).mpr
    (E19Case5Ordered.W026.verify 12 0 codes26_12_0 (by decide +kernel))

private def codes206_10_0 : List (Nat × Nat) := [
  (64,0xa7c8c3c27ac77a8072c2c21d1d1dc2761dc6c37a7a72c2c2727a7a20208fc1258f2020c3c5c2a3c2a31d1dc4c3c27aa3a47a72c22520c1c020252c7a7a202020),
  (25,0xc9c9aac3c5a4a3c9c993cbca9396c9c6c9c37ac4c9c9c7a7c7)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked206_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (206, 10, 0)).mpr
    (E19Case5Ordered.W206.verify 10 0 codes206_10_0 (by decide +kernel))

private def codes116_5_17 : List (Nat × Nat) := [
  (14,0x3046b1acc12ecbb1ac6b304bb300bb300bf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked116_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.certificate_spec (116, 5, 17)).mpr
    (E19Case5Ordered.W116.verify 5 17 codes116_5_17 (by decide +kernel))

private theorem checked : E19GeometryCompactOther3Group10.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked116_9_0
  · exact checked116_3_6
  · exact checked26_12_0
  · exact checked206_10_0
  · exact checked116_5_17

end E19GeometryCompactOther3Group112

private theorem E19GeometryCompactOther3Group10.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := E19GeometryCompactOther3Group10.main E19GeometryCompactOther3Group11.checked E19GeometryCompactOther3Group12.checked E19GeometryCompactOther3Group111.checked E19GeometryCompactOther3Group112.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := E19GeometryCompactOther3Group10.checked
