import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5ThirdChunks20

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(25, 6, 6)], Need key

private def H2 : Prop := ∀ key ∈ [(25, 3, 17)], Need key

private def H3 : Prop := ∀ key ∈ [(25, 9, 17)], Need key

private def H4 : Prop := ∀ key ∈ [(25, 6, 20)], Need key

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1 (25, 6, 6) (by decide)
  · exact h2 (25, 3, 17) (by decide)
  · exact h3 (25, 9, 17) (by decide)
  · exact h4 (25, 6, 20) (by decide)

end E19Case5ThirdChunks20

/-! Split the fixed outside mask pair into third-mask certificate groups. -/

namespace E19Case5ThirdChunks21

private noncomputable def Need : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec

private def H1 : Prop := ∀ l ∈ [9], Need (25,6,6,l)

private def H2 : Prop := ∀ l ∈ [12, 24, 33], Need (25,6,6,l)

private def H3 : Prop := ∀ l ∈ [6, 20, 18], Need (25,6,6,l)

private def H4 : Prop := ∀ l ∈ [17, 10, 36, 40, 34, 3, 5, 48], Need (25,6,6,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5ThirdChunks20.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (25,6,6) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25,6,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.cover_third 25 6 6 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,3)).mp (h4 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,6)).mp (h3 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,9)).mp (h1 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,10)).mp (h4 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,12)).mp (h2 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,24)).mp (h2 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,33)).mp (h2 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,40)).mp (h4 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,48)).mp (h4 48 (by decide))

end E19Case5ThirdChunks21

namespace E19Case5ThirdChunks22

/-! Verify a third-mask group of five-outside profiles. -/

private def codes9 : List (Nat × Nat) := [(64,0x12624c3d87b0f624c3c87d2c21e83d07b0f41e4428800f61ec3d8790f21e03c8790fe5843e87a0f41ec3d0790f2208410811021e83d07b0f61e83d07a0f41e8400790f41e83f87a0f41f83d07d0f81e83d07b0f41e03c878), (64,0x48a774ed9de3ba774ee9dd488910ef1dd3b6770ee9db3bc774ee1e43c4784f09dc3c2774ed9e03ba76cee9dd3b677cee9db3bc774ee9dd3ba774ed9dc3ba76cef1dd3b876c410821022045107f1022045107a0f41ec3d87a), (64,0x3ba770ef1dc3c4784f09e13c2915229dd3b6918ee9dd3ba76cef9dd3ba78cefa4548a914ee9db48a774ed9de3ba774ee9dd488910ef1dd3b6770ee9db3bc774ee1e43c4784f0a4548a774eda463ba774ed9dd3be914ee9db), (64,0x4eaa9d531e148a9b8ee9db3be774ee9db4f0914ef2453bc774ee9db4f0774ee9de3b8778ee1e23c2774ed9dd3ba76cefa663b676ceda5d4ba974ef25d3ba76cee9db3ba770f21e148a918ee9db3be774eea4548a778ee9dd), (64,0x684cfda0b4167cd05a1b41682d09a1342682d059f341680cfd9f2634c69ad35a6b4dc9993326e4dc9b95626e4ea9752ea6e4dc9752eaa84dc9d553a6c54e98d31aaa5529b9372664cc9992ea5d4baaa12ea5d4ba9753725d), (64,0x104208408811441fc408811441e83d07b0f61e8498930f61ec3d8930f21f4b087a0f41ec3d07910a2003d87b0f61e43c8780f21e43f9610fa1e83d07b0f41e43cbdc67ecfda0b417bccf9a0b4367ef75a0b41682cfdeeb3f), (64,0x3be774ee9db4f0914ef2453bc774ee9db4f0774ee9de3b8778ee1e23c278522a453ba76d231dd3ba76ced9dd3b677d229e33ba76d229dd3b6778ee9dd3ba76d3c1dd3ba911222443bc778ef1dd3b6770ee9db3bc774ee1e4), (64,0xf21e59fb3f682d05a0b3f7bad05a0b417fcd01a0bdd67ef759fa634d69b93326e4cc9b93aa5d4ba9b93725d4bafe1fca5d7f0aa13aaa74dc9d553a6e3b6774eda453bc774ee9db4f0774ee9de3b8778ee1e148a918ee9db), (64,0x3b8774ee9dd488910f01e0488778ee9db3b8774ed9de3ba770f2082104204408a20fe204408a20f41e83d87b0f424c4987b0f61ec498790fa5843d07a0f61e83c8851001ec3d87b0f21e43c0790f21fcb087d0f41e83d87a), (64,0x3b8774ee9db4f0774ee9dc550779539dc3bc770f09e13b891522a463ba76cef9dd3ba915229de3ba76cee1dd3ba774f01dc3bc770f11dc3c2784f09e148a914ee9db48c774ee9db3ba77d229dd3b6914ee9db3bc774ee9db), (64,0x3bc9dd231de4ef08e118840f41e83d87a0f41e8400790fa1e83d07a0f2f719fb3f682d059fbdd682d05ef33e682d05a1b3f7bacfd31a6b4dc9993726e4ba9753726e4ba9755426e4eaa9cf0a454dc76cee9db48a778ee9db), (31,0xf7a323dd7ba9752ebf87f09752ea774ee92522a463be77d242453bc9112224648c911224477e2912239e0)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,9)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 9 codes9 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks21.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact checked9

end E19Case5ThirdChunks22

namespace E19Case5ThirdChunks23

/-! Verify a third-mask group of five-outside profiles. -/

private def codes12 : List (Nat × Nat) := [(64,0x3ba999229dd3ba76cef1dd3ba785229dd3ba774f0a453ba774ee9e148a774ee9dd3c2784ee9dd3ba20840881102204510a21021e83d07b0f61ec4b8800f61ec3d87a0f41f43d07a0f41ec3d87b0f41e43c07a2b61ec3c87a), (64,0x3ba77441081102204408a21442043d07a0f61ec3d87a12e2003d87b0f61e43c87a0f41f43d07a7de1e83d07b0f61ec3d0790f01e8ad87b0f21e43c079684d09a0b4168298d31a63550aa131a664ccab1562664cc785229dd), (64,0xf2d09a1341682d0da0b41682f76003414c698d542a84c6ab1562664cc99933266558ab1332664ea9d53325d4ba774eea454cc774ee9db3bc774ee9e148a774ee9e348a774ee9db3bc774ee9e148a774eea453ba774ed9de), (64,0x3c2784f0a4548a914ee9db48a774ee9dd3c278522a4548a774eda453ba774ee882104204408a2102204af881102288510810f41e83d87b0f625c4007b0f61ec3d07a0fa1e83d07a0f61ec3d87a0f21e03d15b1001ec3d87b), (64,0x48a915229e03c09212424549092122a4548a920ef1de3bc911224230f41e9a13427caf8da1341682d0df1b4168298d31a63550aa131a66558ab1331e13c291522a453ba774eea6648a774eda453ba774ed9de3ba774ee9dd), (2,0x124a49)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,12)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 12 codes12 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(64,0x3ba208410811022883f8811022884088610c1ec3db3f67e9ad35a6b4d6914f09dd3ba914f09e13c291522a453c278522a4548a798f09e13b8784410821022045107f1022045108110c2183d87b1042084088110c2183d87b), (39,0x9143f1631081f43db3f4d691522a453c2784f0a4548a914410821022045107f1022045108110c1ec3db3f4d6914f09e148a915229dd)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,24)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 24 codes24 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [(59,0xf99f2a635507a0f39e83d07a0f11e73cf028f41e73d07884288510a214b296610a214b2be67ca98d31ab0550aa1491e83d0788f41e83d079cf41e23c47a0f39e23d079c4288510a214b296610a214b2885)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,33)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 33 codes33 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks21.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked12
  · exact checked24
  · exact checked33

end E19Case5ThirdChunks23

namespace E19Case5ThirdChunks24

/-! Verify a third-mask group of five-outside profiles. -/

private def codes6 : List (Nat × Nat) := [(64,0x3ca76ced9db3b676ced9db3ca794ed9db3b676ced9db3b676ced9db3b676ced9db3b6220b008811057c4407a0f42003d15e100200ae8802b81e83d0800f41e83c87a2b62003c87a0f42003d07a0f21e83c87a2b656cad95b), (64,0xf21e8ad8800f21e5f70797da1e83d0800f41e83c87a0f21e8ad95b2b656dee3dc682d05a0b41682d05a0a5e4bc97954a5e4d29a554a694d29792f2a94bc9792f25e4bc76ced9db3b676ceda773b676ced9db4ee76ced9e5), (64,0x5569a534a694d29792f25e4bc9792f2a94bc76ced9db3b676ced9db3b676cf29e53b676ced9db3b676d3b9db3b676ceda773b676ced9db3b676ced9db3b676c4408811057c4407a0f42003d07a1002003c87a0f42003d07a), (64,0x3b7040ed9db3b6794f29db3b676ced9db3b622044160110220af8880f41e84007a1002003d07a1001e83d0790f456c400802ba2003c95f0f41e84007a0f41e43d0790f456cad95b2b6d05a0b41682d05a0b416829792f2ab), (60,0x4929260841049092124248488911222444889113ba447b8f71a0b41682d05a0b414bc9792f2694d29792f25e4bc9792f1db3b676ced9db3b676ced9db3b676ceda773b6794f29e5822794ed9db82076ced9db)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,6)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 6 codes6 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(64,0xf61ec3d88612e1ec4bb42684f91f1b424c49792f2a75629792f25e48a915229dd3ba774f09e13c291522a453c278522a4548a785229e13c220841081102288408812c8204408a2144204430860f61ec3d89712e1ec3d87b), (62,0x2242453c0d09a125e4bc979229dd3c2784f0a4548a914f0a4510420840881102204510a21022183d87b0f625c3db42684f8d2f25e558774f09e148a915229dd3ba774f0a453ba20841081102204408a214420443086)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,20)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 20 codes20 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [(54,0xee1dc3b8770ee0840fe20c498933b8918ef9df3b8770f92461081fc4189312624d9fa5e4d6978ee26e3be77cf91e53b8794f29dc3b87b0ee1dc3b8210421630fe20c4989310e24c44087)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,18)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 18 codes18 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks21.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked6
  · exact checked20
  · exact checked18

end E19Case5ThirdChunks24

namespace E19Case5ThirdChunks25

/-! Verify a third-mask group of five-outside profiles. -/

private def codes17 : List (Nat × Nat) := [(64,0x3c2915229dd3c8918ee9dd3be774efa453ba77d229dd3c6794f09e13b8784ee9e43c0774ef9dd3ba77cef9dd3c6208410811022883f881102288430860f61ec430931261ec3d87b1265883e96112624c3d8932c220843086), (64,0x4dc9b95626e4bcaad2f2454dc774ef9df3ba7753327848a779229de3c87c8f0a4548c774ef9df3ba77522a453bc794f09e13c278522a453ba791231dd3ba774ef9df3ba774f19df48a915229dd3be914ee9e33bc774f29e1), (64,0x3ba774f91df3ba78cefa453c6774efa453ba78cef1dd104208408811441fc408811442184307b0f6218498930f61ec3d8932c41f4b08931261ec499617c4cfd9fbe167cf799f33e7c0cfdefb3f4bc97935a6b4d69b93326e), (64,0x48a77d229dd104208408811441fc408811442183d87b1261ec3d87b0fa24c3db3f67ecf99f34067ef7d2f26b4dc9993726e4dc77ceea6648a778f0a4548c774ef9df3ba774f1a7848a779229de3ca784f0a4548a774f2246), (49,0x44848a918ef9df48a2203ebe267ecfd9f33e67e97935a5e48a9b8ef9dd48a784f09dc48a915231df3be774eea4548a794ee1e13c2784f0a4548a791231dd3ba77cee9df)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,17)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 17 codes17 (by decide +kernel))

private def codes10 : List (Nat × Nat) := [(64,0x7e276c4207f10024c4988012624c3c8800f2214400790f21e53626b4dc9b135a693b676d3b9db3b676cf41dc3b676ced9e83b876ced9db1081fc40093126200498800f22144007910a2103d07a1061e83d07a0f41e83d07a), (64,0x3b677d3b9db3b676cf41dc3be7b8f41dc3b87b0ee1db3b677d231db3b6210421650fe2004989310024c4007910a200400800f2d05ffa6b4dc9a53726e7f49752ea5d3b676d3b9db3b69dcf41dc3b676ced9df3b676ceda77), (21,0x25d4ba7b1231df3be77d3ba444889104007967ecfd35a6b4dc771371db)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,10)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 10 codes10 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [(5,0xae15c59c57167)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,36)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 36 codes36 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [(3,0x21442885)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,40)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 40 codes40 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [(2,0x42885)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,34)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 34 codes34 (by decide +kernel))

private def codes3 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,3)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 3 codes3 (by decide +kernel))

private def codes5 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,5)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 5 codes5 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,6,6,48)).mpr
    (E19Case5Ordered.W025.verifyThird 6 6 48 codes48 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks21.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked17
  · exact checked10
  · exact checked36
  · exact checked40
  · exact checked34
  · exact checked3
  · exact checked5
  · exact checked48

end E19Case5ThirdChunks25

private theorem E19Case5ThirdChunks21.checked : E19Case5ThirdChunks20.H1 := E19Case5ThirdChunks21.main E19Case5ThirdChunks22.checked E19Case5ThirdChunks23.checked E19Case5ThirdChunks24.checked E19Case5ThirdChunks25.checked

namespace E19Case5ThirdChunks26

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_3_17 : List (Nat × Nat) := [
  (64,0x324648d019e30a678c398730e634c398730a674ce99d33a67ccf99f30a67ccf18730e61cce99d33a674a084a07e1281f8400801002004009812c2504a07a0fc2503f0240480904b0941242484707e0fc2384709011c1e846),
  (64,0x33a680ce99f33e674cf99f33e61d1b18b30a62cc29853168c0c598746e64917a2f340678c398730e680cf99e30a678c298533c64917a2f45e674ce9a033a67ccf99d33e67ccf98746c62cc298b30e614c598730e61cc6992),
  (64,0x51c9854b2614c2a4147a8f30e67cc299f4c298517a6134061cd019e30a614c919d33a680ce99d30a61ccf98533e62cc298b30a614c5a3031661d1b99245e8bcd019e30e61cc39a033e678c299e30a614cf19245e8bd1799d),
  (64,0x33e614cfa373248bd179a033c61cc398734067ccf18533c614c299245e674ce9a033a67ccf99d33e1281f84a07ec5186b0c61ac316e2dc5b8b71732e6606c0d862e6618ba586ae65ccc2d8630c616c2d49a90520a394728e),
  (41,0x22f45ec5186b0d52661cc298530e614c5985316614c2a3031664917a2f30e61cc398530a614c922f2821282530d618c358629052067ccf987)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 3, 17)).mpr
    (E19Case5Ordered.W025.verifyStream 3 17 codes25_3_17 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks20.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_3_17

end E19Case5ThirdChunks26

namespace E19Case5ThirdChunks27

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_9_17 : List (Nat × Nat) := [
  (64,0x30e61cc398736484cdb1b636c848d918536461cc399e30e61cd918730e61cc2a1142284908a1133e67ccf9b230a614c2a1142267ccf9b630e61cc398742284508a0f422844618e31c43846f8e11be3806f8de1bc3706e8dc),
  (64,0x6dae29c4b6d710e1dc3b8870ea39472934c298547a90568984c39b63746e8dd21233e844cf99f3166e8dd22f30e6d8dd1ba374848cfa1133e67cc59ba3748bcc39b63746e8dd21233e844cf99f316614c5987316614c298b),
  (24,0x3166e8dd22f30e6e8dd1ba45e61cdb1ba3746e90919f42267ccfb73718e2db6b6d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 17)).mpr
    (E19Case5Ordered.W025.verifyStream 9 17 codes25_9_17 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks20.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_9_17

end E19Case5ThirdChunks27

namespace E19Case5ThirdChunks28

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_6_20 : List (Nat × Nat) := [
  (64,0x3ee788f51ea3d47dcf11ea3c47e4fb9f73c47dcfd9e23f47b4ee1ed3d47b4fb9ea138270b796f2dc5cc4e09c2de5bcb709c13826c4d88210422c4108211622c540a81042084588b1042084588b1502a04e09c104208540a8),
  (64,0x2de2704e16f2de5b84e09c13626c4108b10422c4588210422c45b484c27a8f51ea1042084588210422c458a81502084108211622c540a86b2d65a4348690fa931a63566acd30a614c2984fd9f73f6788f51ea3d47ecfb9fb),
  (20,0x8184748eb59690d2131ab34c27ecfb9fb3c47a8f51f73c47a84e09c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 20)).mpr
    (E19Case5Ordered.W025.verifyStream 6 20 codes25_6_20 (by decide +kernel))

private theorem checked : E19Case5ThirdChunks20.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_6_20

end E19Case5ThirdChunks28

private theorem E19Case5ThirdChunks20.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := E19Case5ThirdChunks20.main E19Case5ThirdChunks21.checked E19Case5ThirdChunks26.checked E19Case5ThirdChunks27.checked E19Case5ThirdChunks28.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := E19Case5ThirdChunks20.checked
