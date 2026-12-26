import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-! Verify the whole Case 5 group from its smaller certificates. -/

namespace E19Case5CombinedFourOutGroupThree

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(114, 5, 6), (114, 5, 12), (134, 10, 0), (114, 3, 9), (114, 3, 17), (114, 6, 40), (114, 5, 33)], C k

private def H2 : Prop := ∀ k ∈ [(124, 9, 0), (124, 6, 10), (114, 5, 5), (114, 3, 20), (124, 24, 0)], C k

private def H3 : Prop := ∀ k ∈ [(124, 3, 6), (124, 5, 10), (124, 17, 0), (114, 5, 20), (124, 3, 20), (114, 3, 36)], C k

private def H4 : Prop := ∀ k ∈ [(114, 3, 6), (124, 3, 3), (114, 5, 18), (124, 5, 12), (124, 6, 24), (124, 5, 33)], C k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 6)).mp (h4 (114, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 9)).mp (h1 (114, 3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 17)).mp (h1 (114, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 20)).mp (h2 (114, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 36)).mp (h3 (114, 3, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 5)).mp (h2 (114, 5, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 6)).mp (h1 (114, 5, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 12)).mp (h1 (114, 5, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 18)).mp (h4 (114, 5, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 20)).mp (h3 (114, 5, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 33)).mp (h1 (114, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 40)).mp (h1 (114, 6, 40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 3)).mp (h4 (124, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 6)).mp (h3 (124, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 20)).mp (h3 (124, 3, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 10)).mp (h3 (124, 5, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 12)).mp (h4 (124, 5, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 33)).mp (h4 (124, 5, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 10)).mp (h2 (124, 6, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 24)).mp (h4 (124, 6, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 9, 0)).mp (h2 (124, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 17, 0)).mp (h3 (124, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 24, 0)).mp (h2 (124, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 10, 0)).mp (h1 (134, 10, 0) (by decide))

end E19Case5CombinedFourOutGroupThree

section

/-! Check one small group of Case 5 profiles. -/

private def codes114_5_6 : List (Nat × Nat) := [
  (64,0x2ecba2e4b8098180681806026060180741f07c210841f09425084210802407c1f08c1f07c220741e06818060210681c0801807c180601807c1c07c180741e0741a06018064180681c06c1a0601906017),
  (64,0x2e4b8310c430cc32e0c330cb82e0c22e4b92f8be2e4b92e4be2f8b92f4b92e4c1304b92e4bf300be2f4b92e4b82e0b92f4bd2ecb92e4b82e0b92e4bf2e8b92fcba2f8bd2f0b92e4b82e0b92e4bb2e8b9),
  (64,0x2e8b9524ba2e4b8310c430cc32e0c330cb8308b92e4be2f8b92e4b92f8be2e4bd2e4b9304b92e4bf2f8bd2e4b92e0b82e4bd2f5422e4b92e0b92e4bf2e4bf2f8bd2f0b92e4b82e0b92e5422e8b9508ba),
  (64,0x5bd49565715c1595256f5256e3114930d49524c352549308b92e4be2f8b92e4b92f8be2e4bd2e4b952cb92e4bf2f94a2e4b9524b82e4bd529492e4b9524b92e4bf2e5492f94a528b92e5492e0b92e542),
  (64,0x6b5aa6a1a86a5a86a9ac6adaa6a1a96a1a75d9495d94952576525495d5595614b5614a565585d158529735654b52d4b565725614a56549525585297152949565495254956571565495614a5295952549),
  (64,0x30e298a0c330d422e8c3508ba30e270601f07c1807c1e6d1a86d5a86a1b46a1a86b5aa6a9b06c1aa6a9aa6c1b06a9b36a9aa6c9aa6a9b16b5ae6a9a86a1b06a9ac6bda86a9a86a1a86a9ac6a9a86b5ae),
  (64,0x971af6a1ac6ba4c52d4a52d715294b5294b2fd4a8be2f30cc3308c330cc130a2e8b8be2f8bf8b22c2f8be8b22d8b22c3062c2fcbf2fa2a8ae2b2f8be2e9422e9428ae2b304c12fcbf2fcbf2fa2a8a8c3),
  (64,0x310b8310c42e2cbb4cbcb44bcb3ed0b42d22f2d02f6d0b42d1b42d0b3cbc2f4c4310b82e0c42f4bdb30c4310b82e0c4b3cc4b3cbc2f4bc310c42e0b82e0c4b3acd312ccb2cc42e0260768409826075a8),
  (20,0x6b5adc45b46d1ad52558526fc56149562cf524c4560c4310c4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 6)).mpr
    (E19Case5Ordered.W114.verifyStream 5 6 codes114_5_6 (by decide +kernel))

private def codes114_5_12 : List (Nat × Nat) := [
  (64,0x5b16c5614a30d49524b82f8be2e4b952cc82e4bf2d8b8528c330cb82e0be2f8b92e4c8320b92fcb62e0bd30cc32e0b82f8be2e4b9320c82e4bf2d8b82f426060180a0210841f07c280a01f0541508414),
  (64,0x2d8b62e0bd0981da12846a1b069a5e9424d52e4f2f94b2fcc330cc1304be2fa2c8b0c1304bf2fcc02f8ba0602107c1f691a86a1a46c1b06a9aa6e1b86a9a5695b06917752549521585615952d4b53959),
  (22,0x6d1adc43195255853949562d0b42d6b58b82e0bc2f2d0b40b72ded0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 12)).mpr
    (E19Case5Ordered.W114.verifyStream 5 12 codes114_5_12 (by decide +kernel))

private def codes134_10_0 : List (Nat × Nat) := [
  (62,0xc04848c1c1c048bebfbfbe44447b7b7b7b9a7d7d997d477c7c984797969594949393487d7d4847467c477b49484a49494849484746464747464544434443)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked134_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 10, 0)).mpr
    (E19Case5Ordered.W134.verifyStream 10 0 codes134_10_0 (by decide +kernel))

private def codes114_3_9 : List (Nat × Nat) := [
  (24,0x2a4a82a0a827c9f2809f27c9f29ca729c9f29ca027c9f27ca729ca727c9f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 9)).mpr
    (E19Case5Ordered.W114.verifyStream 3 9 codes114_3_9 (by decide +kernel))

private def codes114_3_17 : List (Nat × Nat) := [
  (13,0xb32a0a82a09f27ca027c9f27ca729ca7)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 17)).mpr
    (E19Case5Ordered.W114.verifyStream 3 17 codes114_3_17 (by decide +kernel))

private def codes114_6_40 : List (Nat × Nat) := [
  (2,0xf43d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 40)).mpr
    (E19Case5Ordered.W114.verifyStream 6 40 codes114_6_40 (by decide +kernel))

private def codes114_5_33 : List (Nat × Nat) := [
  (1,0xb5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 33)).mpr
    (E19Case5Ordered.W114.verifyStream 5 33 codes114_5_33 (by decide +kernel))

private theorem passes1 : E19Case5CombinedFourOutGroupThree.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_5_6
  · exact checked114_5_12
  · exact checked134_10_0
  · exact checked114_3_9
  · exact checked114_3_17
  · exact checked114_6_40
  · exact checked114_5_33

end

section

/-! Check one small group of Case 5 profiles. -/

private def codes124_9_0 : List (Nat × Nat) := [
  (64,0x19c6519466198641886218861188611846218465194651ac6a1a0681a46419c68190661986419c6519465198661906519062184611886018c621846218461188621806318862184601705f1785c1745c),
  (64,0x1a06419c68198661886a1a0602d8b5188611cc731cc731cc5c1d878194651dc761d4651c0741d0731cc731cc65194651c4701c8701c46f1c0701bc6f1c065194651bc6f1b86d1b062184651946819064),
  (64,0x3ecc43f4fb3e4f93f0fb3ecfb3e8f93e4f93e0f73d8c43d4c4310f7310c4310f63d8f63d8f63d4731cc73194761d4651c0701cc731cc721bc701bc6f1bc6219c651a0641906719466198621886219cb7),
  (64,0x3ecf93f0f94a4f93ed283e4f93e4f7310c43d8f63d4f83e0f73ed0340d033ecfb3ecf6408fb40cfb409023ed01400f73dd003d8f63fcf73dcf73dcf63fcf83e0fb3d8f9310fb310fc310f7310fe310c4),
  (64,0x59d4d561594e159505384e1384d9384e13855949524fb408f73dcf6310c44e1384e0f93ed3d4f0f93e4c4310f63dd033ecfb409023dcf7310fb3e4f93ecc43e0f740cfb4ad02408f73dcf6310fd3ed2a),
  (64,0x184fb6d8f73ddb53ddb23ecfa3e8fa3ed286d1b36ccf76c9b162d8f1e18b1c0706398e6398d1bc701bc6f1bc6219d8b1a0686306762d8a624621886219cb71a06b19c681a5881886a1a06318c6355941),
  (64,0x8d0602d8b53e22789900894f8310fd8912a3f0fc8912a3f0fc3e0c43d4731cc73194761d4651c8721cc731cc72814721d861196031906480865801ff17060810611860319202806007fdfe18461180b6),
  (29,0x651d6381d638816048dc6580c6419202196007fdfe182048de3680c6480a01801ff7fa35)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 9, 0)).mpr
    (E19Case5Ordered.W124.verifyStream 9 0 codes124_9_0 (by decide +kernel))

private def codes124_6_10 : List (Nat × Nat) := [
  (64,0x4fd5c3a1393b0e93a13a3a0e83a1393a0ec3a4e83a0e83b0e93a0e83a0522ac4d1384e1344e134aa1384e1385215452148541484e1384d1104e1384310c5310c4e138441384e1184e1384e1384310c43),
  (64,0x88222148522acab135f51344d1344d7d8521484d148525a13a4e9d15a1d13a1393a1396b5343a0e86b0e83a0e84e5393a055164a41384e2904e138aa290aa1384e138aa1393f4fd655953f4fd5c4e93f),
  (39,0x24e9362088a478822088a20888ab1344d11a331344d118461353f4fce98813f888e93b0e9880ec3a4e94d4e988e2388220)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 10)).mpr
    (E19Case5Ordered.W124.verifyStream 6 10 codes124_6_10 (by decide +kernel))

private def codes114_5_5 : List (Nat × Nat) := [
  (64,0x88e232d013691a6695a4691a4691a4691a35216d5b1485b1485216b521482d4b72d8b52d4b52d4b52d5482d4b72d8b52d4b52d4b52d5412d4b72d8b52d4b52d4b52d4b40501605414050140501405013),
  (24,0xc4148520b72dcb62dcb650541b29415041669a4b88e25896268962388e24)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 5)).mpr
    (E19Case5Ordered.W114.verifyStream 5 5 codes114_5_5 (by decide +kernel))

private def codes114_3_20 : List (Nat × Nat) := [
  (42,0xb24b2a0a82040a82840b02c0d0340d689a15a968298a1298a1298a6298a828ca12840b02c0b02c120480d034110340d034110400d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 20)).mpr
    (E19Case5Ordered.W114.verifyStream 3 20 codes114_3_20 (by decide +kernel))

private def codes124_24_0 : List (Nat × Nat) := [
  (11,0x733e0f83e0731cc731cc7322065)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 24, 0)).mpr
    (E19Case5Ordered.W124.verifyStream 24 0 codes124_24_0 (by decide +kernel))

private theorem passes2 : E19Case5CombinedFourOutGroupThree.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked124_9_0
  · exact checked124_6_10
  · exact checked114_5_5
  · exact checked114_3_20
  · exact checked124_24_0

end

section

/-! Check one small group of Case 5 profiles. -/

private def codes124_3_6 : List (Nat × Nat) := [
  (64,0x2ecc7304bb2ecbb0601826011048150481204814050120501804812048140501404812050122609926018060180441504811048140701b04814048140601806818060190601705815048110501304811),
  (64,0x31cc231d172f0bc484bc30cc731cc230cc3328c7304bb2f0c12ecbb2ed1a2ecbb2f8bb2f8bb2f0c12f0c6468c231cc72f0bc30cc731cc230cc7304bb2f0c12ecbb2ed1a2ecbb2f8bb2f8bc31cc731cc7),
  (64,0x51146515384e1484d93e511444e1384dd44511415114b51136468c731cc331cc12ecbb2ecbb468c231cbc304c730cbb2f0bb2f8c12ecbb468bb2f8bb2f91a31cc730cc7304bb2ecbb460c64691a468c2),
  (64,0x678c731d20678ca328c72f8c16691e2f8be2f8c1318c731d202f8be2f8be2f8be304c10601805c11044150556c054140501105018060170601405014050110501405c9905d414e1364f9384f94451144),
  (64,0x2f1da260982601276c1204812765d9049d97681204812765d976412049d90489876098505c27094b50537511445114431cc7328c7304c72f8be318c731cca31cc131cbe2f8be318c6480c731d1e478c1),
  (64,0x49454e1364e13e4d93e4d91a2f0c330cbc4f8bb2ecbb2ed1a2f0c330cbc474bb2ecbb2ee1184d1a4691a308bc2f0bc2f0c330cc3308c3468bc474bb2ecbb484bc474bb2ecbb468bb2ee102ed1a2ecbc),
  (14,0x928c2908bc30a412f11d3091d308bc049d9)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 6)).mpr
    (E19Case5Ordered.W124.verifyStream 3 6 codes124_3_6 (by decide +kernel))

private def codes124_5_10 : List (Nat × Nat) := [
  (64,0x3603f2709c2703c0e83a0f0300e89f278350e09c270300cc9d0cc9c27035270320c83f0c8320d83e0f4300f0300cc3a0e83a0e83b0e83a0e4300cc380c0300cc330dc320c8360d8320c8350c4320d431),
  (64,0x274362749d5695b5693d565595653c36ce236cd9364d8368d836ce3388e236cd9360d8394db36ce3370dc388e2388db364d8360d8394e5394db36cdb36cdc370e438cdc388dc370db36cd9368d9360d8),
  (64,0x38ce2388e286ce3388e25083f2709c2709e79c307a4300cde4278357a09c270300cde40cc9c27035270db690e4370da36cd9364d8368d85d5750d8360f03a0e83c0f03a27d735c8380e03c0f09d27431),
  (15,0x41278300cde80c0300cc338c09e0d43537a1a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 10)).mpr
    (E19Case5Ordered.W124.verifyStream 5 10 codes124_5_10 (by decide +kernel))

private def codes124_17_0 : List (Nat × Nat) := [
  (64,0x33cce314db314c536cdb31ce536cc731cc7314c5354d2348d501806018650c832194701c0731cc730f03a0f0060180601806034320c8651943c0c8700c8321cc320c865194700f03c0e83a1943a0a027),
  (41,0x651d4751cc9c270650fc651cc7362c320c98b1c0705d42a0a83c0e83c33cd5394db3ed1e478d5464cf354e536cdb4791e35519)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 17, 0)).mpr
    (E19Case5Ordered.W124.verifyStream 17 0 codes124_17_0 (by decide +kernel))

private def codes114_5_20 : List (Nat × Nat) := [
  (48,0xb5ad6b6edbb6ad930cc38c6318c0cd6f1bc6e1b86e1bb5dd775e5775e14e30cc3320c83214e30cc3320c8320cd30cc3320c8320cd098260a0280a02c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 20)).mpr
    (E19Case5Ordered.W114.verifyStream 5 20 codes114_5_20 (by decide +kernel))

private def codes124_3_20 : List (Nat × Nat) := [
  (19,0x11a77dde32c2e0b51c4691a314c5314cb31cc70b82d0b82d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 20)).mpr
    (E19Case5Ordered.W124.verifyStream 3 20 codes124_3_20 (by decide +kernel))

private def codes114_3_36 : List (Nat × Nat) := [
  (6,0x9f67d00c0a00c0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 36)).mpr
    (E19Case5Ordered.W114.verifyStream 3 36 codes114_3_36 (by decide +kernel))

private theorem passes3 : E19Case5CombinedFourOutGroupThree.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked124_3_6
  · exact checked124_5_10
  · exact checked124_17_0
  · exact checked114_5_20
  · exact checked124_3_20
  · exact checked114_3_36

end

section

/-! Check one small group of Case 5 profiles. -/

private def codes114_3_6 : List (Nat × Nat) := [
  (64,0x25c952889725c9725ca12849725c95288972549d2749d28c9d27491274a325c9725ca12849725c9528897254a22840b02c0a0200a0340a0280a0340c0200902c0b0280b02c0c02c0a020090200601c06),
  (64,0x2749d2749725c972849725ca225c9d2749d25c9725c9725c9725c9725c9725c99298a6298a32749d284a12849d2749d284a12849d274a5294a1284a1254952549d2749d2509d274a425c9725ca128497),
  (64,0x599655956551d6451d4751d64591475916451d4751d6358d6351d4758d47589615849725c97298a12749d284a12749d2749d25c9725ca125c97288972749d2749725c9725c9725ca62849d274a12849d),
  (64,0x969475854751c9551e2128ca328ca188894284a125495250a424ca3284a1254952889528c9128ca12549502c0b7fd9d66d9b6699b6799b66d9b6719c6699a6759b66d9b6719c6719b6699a6699866598),
  (41,0x19d6770c595635949d2749db2099266c72749d2749d2bc9d2749d2749d2749d2bc9d276c62749d2749d266c52667d9f40866d9c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 6)).mpr
    (E19Case5Ordered.W114.verifyStream 3 6 codes114_3_6 (by decide +kernel))

private def codes124_3_3 : List (Nat × Nat) := [
  (64,0x2ecbb2ec060140a01806018060180601806004010300501405028050280c0140502c0a0280801c06018050180a0180601806014040180602809018050200701c06018050100100c01004030080100400),
  (64,0x2ecbb2ecbb458bc2ecbb2f8c12ecbe2f0be308be2f8be2ecbb2ecbb2f918460c2309172f0bc458bc304c2308be2ecbb2ed162f0bb2ecbe304bb2f8c22f8be2ecbb2ecbb2f8bc2f8bb2ecbb2ecbe2f0bb),
  (64,0x2f8be004050280502805519485214551d4451144521465114451544511475194551144308bc304c22f8bb2ecbb2ecbe304bb2f8bb2ecbe2f0be2ecbb46118308c245cbc2f1162f0c1308c22f8bb2ecbb),
  (64,0x84611308c22f0bc30a102ecbb2ed162f0bb2ecc22ecbb2ed162f0bb2ed162f0c2308bb2ecbb011d3748047480466d9b6719c304c166cbe6699a2f8be2f8c12f8be6699a2f8be2f8c12f8be304be2f8be),
  (1,0x4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 3)).mpr
    (E19Case5Ordered.W124.verifyStream 3 3 codes124_3_3 (by decide +kernel))

private def codes114_5_18 : List (Nat × Nat) := [
  (64,0x318b9530c6530c330cc2330c62e4b9318c62e4c5318c531cc730cc3308c330ccc330c22e4b9318c62e4b92e4c6318b9314b92e4c6318b92e4c5098260ac2b0ac2b07c1f0a81f09c2709c2909c2709c27),
  (60,0xb5ad6b62d8b5ed5b56d7b54260982930cc3308cc31a2c8b0c631a2c314c63160380c1f07c1f6ddb76ddb76e9b66d9b66e5b66d9b66d94d5354d5355c5315c5714c30cc35354d318b92e4c6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 18)).mpr
    (E19Case5Ordered.W114.verifyStream 5 18 codes114_5_18 (by decide +kernel))

private def codes124_5_12 : List (Nat × Nat) := [
  (64,0xbc9e0bc350d5e00c033354d60c8320d8360f8a30e83a5cca30e9720d0360c4d2348cf33cdb36cdb348dc348d2354d2354dc370db36cdb364322709c0d8300c03a0e89e0bc3a0d4340c0330c8300e83a),
  (13,0x410c09e0d4cf3883f2709c0bc300c0a1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 12)).mpr
    (E19Case5Ordered.W124.verifyStream 5 12 codes124_5_12 (by decide +kernel))

private def codes124_6_24 : List (Nat × Nat) := [
  (24,0x3ac5a169341644757ceb3aceb3c4e93aceb1685a1284a168521485a11c4e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 24)).mpr
    (E19Case5Ordered.W124.verifyStream 6 24 codes124_6_24 (by decide +kernel))

private def codes124_5_33 : List (Nat × Nat) := [
  (5,0xcf33cdd33ccf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 33)).mpr
    (E19Case5Ordered.W124.verifyStream 5 33 codes124_5_33 (by decide +kernel))

private theorem passes4 : E19Case5CombinedFourOutGroupThree.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_3_6
  · exact checked124_3_3
  · exact checked114_5_18
  · exact checked124_5_12
  · exact checked124_6_24
  · exact checked124_5_33

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 :=
  E19Case5CombinedFourOutGroupThree.main passes1 passes2 passes3 passes4
