import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5FourthChunks10

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(25, 6, 9)], Need key

private def H2 : Prop := ∀ key ∈ [(25, 3, 18)], Need key

private def H3 : Prop := ∀ key ∈ [(35, 5, 12)], Need key

private def H4 : Prop := ∀ key ∈ [(35, 20, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1 (25, 6, 9) (by decide)
  · exact h2 (25, 3, 18) (by decide)
  · exact h3 (35, 5, 12) (by decide)
  · exact h4 (35, 20, 0) (by decide)

end E19Case5FourthChunks10

/-! Split the fixed outside mask pair into third-mask certificate groups. -/

namespace E19Case5FourthChunks11

private noncomputable def Need : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec

private def H1 : Prop := ∀ l ∈ [10], Need (25,6,9,l)

private def H2 : Prop := ∀ l ∈ [12, 33, 34, 40, 3, 5, 6, 48], Need (25,6,9,l)

private def H3 : Prop := ∀ l ∈ [9, 20], Need (25,6,9,l)

private def H4 : Prop := ∀ l ∈ [18, 17, 24, 36], Need (25,6,9,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5FourthChunks10.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (25,6,9) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25,6,9)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.cover_third 25 6 9 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,3)).mp (h2 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,5)).mp (h2 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,6)).mp (h2 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,9)).mp (h3 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,10)).mp (h1 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,12)).mp (h2 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,24)).mp (h4 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,33)).mp (h2 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,34)).mp (h2 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,40)).mp (h2 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,48)).mp (h2 48 (by decide))

end E19Case5FourthChunks11

namespace E19Case5FourthChunks12

/-! Verify a third-mask group of five-outside profiles. -/

private def codes10 : List (Nat × Nat) := [(64,0x12224046090112240480901282104a08d11a2404a08d11a1e83d0911221e83d093126244498930f41e84688d0f41e8478920f41e84688d0f42304609012024448891120230460901121e83d07f0fe1e83d08f11c1e844889), (64,0x4887b8f69ed3da924f69ec3b676d232463b676ced9df3f076d241df3be7e0ef9db3b677cfc1db3d67aced9db3b6911222443da7b4f79db3b677ced9df3d676ced9db1202504a08d12224c4989112624c4608d11824048091), (64,0x3b677d2f9db3d67aced9db3b67ad2e1db4b897d2e2674b8910f69ed48c76ced9df3b677cf59db3b676cf71ed3da7b5249ed3d876ceda4648c76ced9db3be7e0eda483be77cfc1df3b676cef9f83b67acf59db3b676d22244), (64,0x4be97d34a694be97d34aad55a9712e26e4b89b93625c4b897d2fa5f4ce7b4f6a5f3b676cef9db3b67acef9eb3b676ced9eb3b69b0f69ed3da9acf6a6a3b676d2fa5f3b676ced9db3f076ceda693be77d2f9df4d27c5341db), (64,0x692d25a534a692d29a534a696d2da534a694d25a4b4a68cd19a3b4968ed1da5b4651e9ad35a6b4be9a534a6e4dc97d56a5c4b89b93726c4d89b147a6b51e9ad35a6a51e9ad35a6a554aa92fa5f4be9a534a6e4dc9a534a5f), (64,0x3e29a0ed9db3be7e0ed9eb3d676ced9db3d67aceda44488911342684882404a09411a2444989312224c4988c11a230480901222444808c120225a9351692d29a5349694d25a3347692d1da9b526a4d49a93516a0d3da7349), (64,0x4b89713726e4b899d362674be76ced9df3b676cf59df3d676ced9db3d676cf69ed48c76ced9df3b676cf59df3d676ced9db3d676cf71ed3da7b5249ed3d876ceda4648c76ced9db3b677cfc1db3b67ad241df3be7e0efa48), (64,0x3d67aced9db48c918ed9db488910f4c0b488910480941282344889312624449893118234460901202444889011824044b526a2d25a534a692d29a5401692d19a3b4968f005a3a8f4d69ad35a5f4d29a53726e4d2ab52faad), (64,0x3b677ced9db3d677cf59db3b69b8ed9db3d676d239ed4927b4f6a463b676cef9db3be7aced9db48c76ced9ee3dc7b5249ed3da924f6c0c3da924f69ec3b676d232463b676ced9df3f076d241df3be7e0ef9db3b677cfc1db), (64,0x3be7ad2224448c911221eb48891c4209411a2444989312624c4688c84909048891848230460896a4d49a8b51692d29a5349694d25a334768ed25a4b4751e9ad35a6b4be9a53726e4be9712e26e4dc9b0f6a6b3da7b52f9db), (55,0xd6da834b694d29a534b68cd1da3b5068ed1e32b4768a9ad35a5f4d29b92fa5c4b89b93725c55aab62a25f3be77d349df3d69712e26e4dc970f5a4448e925249ec3d8919241df3be77d241eb)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,10)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 10 codes10 (by decide +kernel))

private theorem checked : E19Case5FourthChunks11.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact checked10

end E19Case5FourthChunks12

namespace E19Case5FourthChunks13

/-! Verify a third-mask group of five-outside profiles. -/

private def codes12 : List (Nat × Nat) := [(64,0x120240408811442044088b1161e83d07b0f61e84b8970f61ec4b8950f41e85087a0f42283d88a1202403d87b1202544a8891202404088110222c4587a0f41ec3d87a12e25c3d07a12c1e83d08a0f6228480900f62404a889), (64,0x3ba774f19e348a914ee9dd3c2914ee9dd3c678d22a4548a774ee9e148a774ee9e33c691522a453ba774f71e13c2784f09ea3d4784ee9db3c0774ee9dd3b67c0ee9dd3c678cf01e33ba76cf01dd3ba76cef1dd3ba774ee9dd), (64,0x694d31a334d698d31a534a6a8d29a63464c2985542614beb01332664be97d2fa754b898530a614c297d332664be97d2fa754b8985229dd3ba9993324548a998ef1dd3ba77530a453ba9993324548a998ef1dd3ba774f0a45), (64,0x48a78cef1dd3ba774f0a453ba774f19e348a915229e33bc778ee9dd3ba240480811022884088111622c3d07a0f61ec3d09712e1ec3d89712a1e83d0a10f41e84507b1142404807b0f62404a895112d35a634c6bad29a5354), (64,0x12a1e83d0a10f41e84507b1142404807b0f62404a895112d35a634c6bad29a5354694d29a334c68cd1130a615509852fac04cc9992fa5f4cc9d52fa754b8970ee9dd4cc99922a454cc778ee9dd3ba785229dd3ba78cf1a45), (64,0x4b898530a4548a774eea664cc91522a663bc774ee9dd3ba784f0a4548a774ee9e33c6915229dd3ba774f09e148a915229dd3ba78cf1a4548a914ee9dd3ba240480811022884088111622c3d07a0f61ec3d09712e1ec3d897), (64,0x49292522a453c07c12424848a915241de48a778f81eb84708e1342312c22c3d07a0f61ec3d42584a1e83d07a0f41ec454248481ee12095112d35a6be7698d31aeb4a694d51a534c68cd7d30a615509852fac04cc97d2fa5f), (26,0x1adc676a8d29a534a6a8d1a333445629a92fa694be97d2e25c4be9a522a6948a7792e25c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,12)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 12 codes12 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [(38,0x1a42a83e87a0fa1f43ee251a43596b2d215428e51caa0fa1e83e87d0fb9e83e87d0fb9e73ce7a0fa1f43e87a0fa1f41282704a09b)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,33)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 33 codes33 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [(34,0x1ad28e3d079cf41e73ce79e0689d128251ad35a51ca3960a8e51ca39471e83ce7a0f41e713a2504a09d13a2504e094)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,34)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 34 codes34 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [(2,0xcc09e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,40)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 40 codes40 (by decide +kernel))

private def codes3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,3)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,5)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 5 codes5 (by decide +kernel))

private def codes6 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,6)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 6 codes6 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,48)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 48 codes48 (by decide +kernel))

private theorem checked : E19Case5FourthChunks11.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked12
  · exact checked33
  · exact checked34
  · exact checked40
  · exact checked3
  · exact checked5
  · exact checked6
  · exact checked48

end E19Case5FourthChunks13

namespace E19Case5FourthChunks14

/-! Verify a third-mask group of five-outside profiles. -/

private def codes9 : List (Nat × Nat) := [(64,0x3be778ee9db3be774ed9de3ba774ed9ec3ba774ed9eb3ba774f49ea3bc7a4ee9db3d4774ed9de3ba7a4ed88d0f62344507b11822c450891022044688d0f61ec3d07a11a2343d08a1141ec4607a0f422c4587a11422844889), (64,0x3c677d22a453c6778ef1dd3ba911221ea3d4910ef1de48e91cf69e148a914ee9dd3c677d22a453c6778ef1dd3ba911221ea3d4910ef1de48e91cf71ee3da784f69ed3da784f69ed3ba76cf01dd3b6774ed9df3ba774ed9eb), (64,0x4ccab1562664ea9d52e25c4b89715425c4b89d52e2674b8914eea453bc774ee9ea3bc91cf6a6148a914ee9dd4cc77d22a454cc778ef1dd3ba9712e1ea4b8970ef25c48e971229dd48a778ee9dd3d4778f69e148a914ee9dd), (64,0x3d4910ef1de48e91c4687b11a2283d88c11622844b48692d2da3349688d21a334569ad35a4348698d25a534a696d2da534668cd25a234768ed21a434768cd19a2b444d69b9562754b8971542754ce98530a6b4c29b937266), (64,0x48e91c4687b11a2283d88c11622844b48692d2da3349688d21a33454d69b9562754b8971542754ce775229de3ba774f51de48e914eea453bc774ee9ea3bc91cf69e148a914ee9dd3c677d22a453c6778ef1dd3ba911221ea), (64,0x11a2283d88c11622844b48692d2da3349688d21a33454d69b95625c4b8aa13aa6748a775229de3ba774f51de48e914eea453bc774ee9ea3bc91cf69e148a914ee9dd3c677d22a453c6778ef1dd3ba911221ea3d4910ef1de), (26,0x1a8344696d19a2a5c4b8ab13ac544b8971561de48e914fc2453bc918f59e03bc91c4687b)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,9)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 9 codes9 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(64,0x48a914ee9dd3e8774f09f448a914ee9dd3c27d122a4548a774ee9f448a774f29e53e87d0f09f43e87a8fa1dd3e67ccee9dd3e6774440881022045108110222c4588610c1ec3d88612e25c3d87b12e2204408110c2183d886), (64,0x1442044088b1162183d87b12e1ec3db4d698d3130a614be774f09f448a914ee9dd3e8914ee888110204408a21022044588b10c2183d87b10c25c4b87b0f625da6b4d7ced31a635d69ad3130a614d49852fac04c297d309f4), (29,0x24a48a7804408811109c3db4d698d3130a613e8914ee9e13e8915229dd3ba7d1229dd11022040881)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,20)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 20 codes20 (by decide +kernel))

private theorem checked : E19Case5FourthChunks11.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact checked9
  · exact checked20

end E19Case5FourthChunks14

namespace E19Case5FourthChunks15

/-! Verify a third-mask group of five-outside profiles. -/

private def codes18 : List (Nat × Nat) := [(64,0x3be77cfc1df3e277cef9f83be794f29e54947b4f29ed4947c8f99f348c7ccef9df3be77cf29ed3e677cef8841082644689112624c48893126230440881082204408d110220468981302444889113024c4989312623446893), (64,0x55697d2fa5f5569b52f9ed4d67b4f6a5f3e477cef9df3e47c4f29e54d69acf6a6b4d47c8f9a5f4be97cf91df3e477cefa6d3da794f69ed3e67c8ef9df3be794f29ed3ca7b4f6a4a3da928f69e53da928f91f33e6918f99f2), (64,0x3da928f91f33e6918f99f23be77cf91df3befc8420841322344889312624449893118d49a93516a2d25abb57692d25ac3516a4d49a93526a0d5dabb49692d25abb56696a3d35a6b4d697d55a6e4dcabd5726b4d6a3d35a6a), (64,0x3da794f69ed3e677cef9df3ca794f2a4a3da794f6a4a3e67cd231f33be77cef9df1082104c88d12224c488936a4d45a4b57692d5d35a6b4beaad3725f3be77cf91ed3ca7b4f69f33e477cef9df3e47c4f29e53ca928f69e5), (20,0x4947b1231df3be210488936a4d45a4b576929ad35a6b3da97cef9df)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,18)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 18 codes18 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [(64,0x3ba78cefa4548a78cef1de3da7d122a453ba774f19df48a914f19de3bc794f29ed3e87b4f69ed3e87b4f69dd3e67ccee9f23ba77cef9dd3ba78cf89df3bc774ef9df3ba78cef08d0f6234450811022343d8931262344988a), (64,0x3ba914ef1ed3e8915229dd3ba78cefa4548a78cef1de11a1ec4688a690d25a5b5569ad35a434c6acd59a5b566aa9ad372ac4c298530a6e4ccab1229dd48a778f69f448a775331df48a998ef2453ba914ef1ed3e8915229dd), (36,0x48a7e122b48692d2d35a453ba915229dd48a7b4fa24548a774ee9df48a9144687b11ad21a4b4b6aa9ad372ac3ba914ef245)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,17)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 17 codes17 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(64,0x69ad21a434c6989ad30a614d698530a5f48a7b530a4548a914eea453da78522a4548a774f69e148a915229dd3307d8f69e13da7b4f69e13da7b4ee9f53c0774408811442343d89a132204408811022344688d10c2183d87b), (36,0x48a2104208d0f6d2135a4548a7b4f0a4548a914ee8811022884687b6909ad229ed3c291522a453ba204408a211a1eda434d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,24)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 24 codes24 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [(11,0x2744e89d13a79c4e89d13a2744e89d)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,9,36)).mpr
    (E19Case5Ordered.W025.verifyThird 6 9 36 codes36 (by decide +kernel))

private theorem checked : E19Case5FourthChunks11.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact checked18
  · exact checked17
  · exact checked24
  · exact checked36

end E19Case5FourthChunks15

private theorem E19Case5FourthChunks11.checked : E19Case5FourthChunks10.H1 := E19Case5FourthChunks11.main E19Case5FourthChunks12.checked E19Case5FourthChunks13.checked E19Case5FourthChunks14.checked E19Case5FourthChunks15.checked

namespace E19Case5FourthChunks16

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_3_18 : List (Nat × Nat) := [
  (64,0x561141a8120245081804d058134160500560ac1582b0561141a02b0560ac228340881100901206a0481a83a06a0c01a81206a0c01603706e0dc090120740481602c0580480901206a13c270350241381a84d06e0dc1b84d),
  (64,0x470614cd19a342668cd19a336614c2a3e33665ccd9973368f4cb99746a8d4cca3c3328eccc98a3326291d23a32e664c2985314668cd19a31a614c2a3931a614c2a3830a684cd19a334684cd185336664c2985334684cd02b),
  (64,0x5229892f25e4bc614cd199332988cc98a47465cc299a334614c299a334684cd98533466cc298547c66ccb99b32e66d1e99732e8d51a999332628cc98a474664cb999476664c2985314668cd19a334634c2985472634c2985),
  (64,0x334664cc98a3326291d197332614c298a334668cd18530a614cd19a3426681a8120245081804d0581341631361ec3981302604c0989b125eebdd89311620bdd7bb1061cc3d87b0e61cc394aa91524a49492634c6a5931291),
  (38,0x11db1361ea54c299b30a614cd99733665ccd99732e664c519931465cc2985314614c29850560ac228350245081830f61ca44cd185)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 18)).mpr
    (E19Case5Ordered.W025.verifyStream 3 18 codes25_3_18 (by decide +kernel))

private theorem checked : E19Case5FourthChunks10.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_3_18

end E19Case5FourthChunks16

namespace E19Case5FourthChunks17

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_5_12 : List (Nat × Nat) := [
  (64,0x198c4623c178c4543a1a0f0790e178bc8f09848c46c311513462311e0a866311a0d0782f178f05e2f1e0bc6231178bc5e2f188d86231150c8643c1e0cc6c361b0a87436188c45229),
  (37,0x16c884261e4d26c249b668542c8e3c8711e1236268c4782a870c4683c178c4550e23c246c4d188e4782a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 12)).mpr
    (E19Case5Ordered.W035.verifyStream 5 12 codes35_5_12 (by decide +kernel))

private theorem checked : E19Case5FourthChunks10.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked35_5_12

end E19Case5FourthChunks17

namespace E19Case5FourthChunks18

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_20_0 : List (Nat × Nat) := [
  (11,0xf0783c1e0d0786b1e0f0783c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 20, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 20 0 codes35_20_0 (by decide +kernel))

private theorem checked : E19Case5FourthChunks10.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked35_20_0

end E19Case5FourthChunks18

private theorem E19Case5FourthChunks10.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := E19Case5FourthChunks10.main E19Case5FourthChunks11.checked E19Case5FourthChunks16.checked E19Case5FourthChunks17.checked E19Case5FourthChunks18.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := E19Case5FourthChunks10.checked
