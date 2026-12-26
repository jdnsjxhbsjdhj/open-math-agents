import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(114, 10, 0), (114, 6, 33), (124, 5, 24), (114, 3, 33), (114, 5, 17)], C k

private def H2 : Prop := ∀ k ∈ [(124, 3, 5), (124, 3, 9), (114, 3, 12), (124, 3, 17), (134, 17, 0)], C k

private def H3 : Prop := ∀ k ∈ [(114, 6, 9), (124, 6, 6), (114, 3, 10), (124, 18, 0), (124, 6, 18), (124, 5, 34)], C k

private def H4 : Prop := ∀ k ∈ [(124, 6, 9), (114, 6, 10), (114, 3, 3), (124, 3, 12), (124, 5, 17), (114, 3, 24), (124, 3, 34)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 3)).mp (h4 (114, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 10)).mp (h3 (114, 3, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 12)).mp (h2 (114, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 24)).mp (h4 (114, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 33)).mp (h1 (114, 3, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 17)).mp (h1 (114, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 9)).mp (h3 (114, 6, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 10)).mp (h4 (114, 6, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 33)).mp (h1 (114, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 10, 0)).mp (h1 (114, 10, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 5)).mp (h2 (124, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 9)).mp (h2 (124, 3, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 12)).mp (h4 (124, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 17)).mp (h2 (124, 3, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 34)).mp (h4 (124, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 17)).mp (h4 (124, 5, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 24)).mp (h1 (124, 5, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 34)).mp (h3 (124, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 6)).mp (h3 (124, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 9)).mp (h4 (124, 6, 9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 18)).mp (h3 (124, 6, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 18, 0)).mp (h3 (124, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 17, 0)).mp (h2 (134, 17, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes114_10_0 : List (Nat × Nat) := [
  (64,0x1a0711b06b1a0681a0711d0731c8651ac6f1a06c1ac681c470194691946b1bc6d1946b1bc6c1b8681a0671b06b1a0681a0671886d1a86c1ac6819c6a194691a0681a0671986519464184631886118460),
  (64,0x471144611b46d1645115451144691a4611845d1845114451184511745119465144611445d144591445514451144511344c661a4661a46118469184651ac6f1bc68194741946b1bc751946b1bc6c1cc68),
  (64,0x46d1b4c126499314c1264992f4991445114499144b9144b52d4b12b4a92a46d2a4a92a4a51b4a127491244851c4991b46d254711c48d1c4911c48d1c4891b485204811846d1b47d1446d1b4711e4711d),
  (64,0x4a92a4a91b4a92a4a91b4511b46d264512a4a91b4911c4991b4951c4811846d1446d1b471144611b4591445114451344cd2b4a92a4a92a4a92a4a52b481204c91b46d144a92a4a9294a92a46d1b49114),
  (64,0x601545518456d5b57d515456551d5751d525694751d5a5595f545515514751d1b4a92a4a91b4511b46d54451144a95446d244712646d5b471515451b51d1b51d524711451d4756914545555454745114),
  (64,0x1a06819e151b06c1906018e1418213181ee7b9ee7a5ee7b9ee7a5ed7a5e97c1ef7b9ee7a5ed7b1ec7a5ec7b1eb7a9e979de97a5ea79dea7a5e87a1e779de65958057d5f5518b61d8b62d8a6298a55185),
  (64,0x4711c4723d47116471138f11345d1644e1885e1c870688621b85e1885c6c868681a07185c71862171a06c85c7186219862171b61885c6d1b06e1a06819c6c85c681a0671b6161b2171a0678586c1b868),
  (64,0x51e525598251d475595655d4753e465514754d4754d47491248fd2551d5751d1c4711c51d475591c51d4f9194754d53481204823f481244911c8fe3f495208fd204911c8fd1c4951c4823d4823e45d1c),
  (64,0x1ac6bab6b01aaaf1ac6f1a86a19469ab865196adab065196ab186aaaa461186a87a6777b6777b6769d5eb9cde99d1e97a6737a2749cde97a1e87adeb7ae729c6705518b961546125762e469198b51d57),
  (64,0x49af44991bbd52646ef44691846d1f46d1bbcaf24611bbcef247d1a469184611aad0691a4611a4651ac6f1beae196b31ac651aeb2abaae1ac651aeae1ac651a4651aeb01946b1beafac6aeabaadabc6b),
  (64,0xcdd5fc1f08c1d5f54551595526298a549525495f54551595815951b4998a4998a4995f5455146d5246d1b54af2bc95246d55bc95f5455554565462fe59563596f6bdef6bd91bbd2f44991bbd51b46d26),
  (25,0x1e6cfb3dcef3dcf33b7ab3a7a9ea79de779dea79dea7ab39ce1e779de7799e6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 10, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 10 0 codes114_10_0 (by decide +kernel))

private def codes114_6_33 : List (Nat × Nat) := [
  (34,0x3c8e1384e10f43d71dc771dc760180601803c8e1384e13c8f23c8e1384dc384e1380f10f43d0f43d0f83a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 33)).mpr
    (E19Case5Ordered.W114.verifyStream 6 33 codes114_6_33 (by decide +kernel))

private def codes124_5_24 : List (Nat × Nat) := [
  (15,0x405ecd5354e5394db36cdb36c400c8321003c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 24)).mpr
    (E19Case5Ordered.W124.verifyStream 5 24 codes124_5_24 (by decide +kernel))

private def codes114_3_33 : List (Nat × Nat) := [
  (4,0x25c9725c99)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 33)).mpr
    (E19Case5Ordered.W114.verifyStream 3 33 codes114_3_33 (by decide +kernel))

private def codes114_5_17 : List (Nat × Nat) := [
  (3,0xcb328c9)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 17)).mpr
    (E19Case5Ordered.W114.verifyStream 5 17 codes114_5_17 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked114_10_0
  · exact checked114_6_33
  · exact checked124_5_24
  · exact checked114_3_33
  · exact checked114_5_17

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes124_3_5 : List (Nat × Nat) := [
  (64,0x30cc4300c32ecbb2ecc22f0bb2ecbe304bb2ecbb2ecbb2ecbb300bb2ecbf2ecbd2ecbb2ecbb2f0bb2ecbb2ecbe2f40d0400f03c0d0840d03c0d25c0d034962580d0340d0400f03c0f0340d03c0e0340d),
  (64,0x2f8bb2ecbb464bb2ecbe2ecbe2ecbb2ecc42ecbb310bb2f8c4314c5464c431119310c4305192f8bb2ecbb464bb2ecbe2ecbe2ecbb2ecbb2f8c6318c5314c5314c32f0bc2f0c3310bc310c42f0c3310c4),
  (64,0x511445254451d44524c5310c4311192f8bb2ecbb2ecbb2ecbb2ecbb310c546519304bb2ed192ecbe2ecbe314c4310c4464be2ecbb2ecbb2ecbb2ecbb2ecc4314c53151c464c431119310c4304c431119),
  (64,0x315194659d46519464c13051b464be66919465192f8be2f8be2f8c5464be2f8be2f8be0356b0900e0342103497034970340d25c970340d52949525405254751144511445114451144511495294952540),
  (64,0x2ed1c08c1008dd7041d608c96259d5755d425896259d4535c17054c5354c511445114451144511445114d46519305192f9192f8be315192f8be2f8c546519305192f9192f8be31519464be2f8be2f8c5),
  (64,0x529495254a5251c310c4310c2320bb2ecbb2ecbb2ecbb2ecbb3111c310c4310c2320bb2ecbb2ecbb2ecbb2ecbb310ce4711c470c2310c42f0c431212308c82ecbb2ed1c2ecbb320bb470bb2ecbb310bb),
  (27,0x2492f240310c4310c2320bc320bc310bc3123f310bc31096529495254951d4951d49)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 5)).mpr
    (E19Case5Ordered.W124.verifyStream 3 5 codes124_3_5 (by decide +kernel))

private def codes124_3_9 : List (Nat × Nat) := [
  (64,0x310c446cc43111946ccd465194651b46d1b46519314c5314c530cc430cc4324c3310c4310c330cc3324c330cc830cc330cc3018060180d0140503c05014050280a0280d0280601806034060180a0180d),
  (64,0x46d1b4654a5294a535495254052549525405254c501495254950149314c5464c431119310c446cc43111946ccd4651b46d1b464c531519310c4464c4310c44651b3351946d19314c53151c464c431119),
  (35,0xce4711c47215310c4324c4310c4470c88511c4711c3211c314c546519675194651946d1b46d1946d9f4651b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 9)).mpr
    (E19Case5Ordered.W124.verifyStream 3 9 codes124_3_9 (by decide +kernel))

private def codes114_3_12 : List (Nat × Nat) := [
  (64,0x6595f5a1605815f59ca6284a1288a129ca6284a1288a129ca6298a62a0a3284a12949f284a1284a2288a72c8a4284a702c0b02c0b028030340a0280d0340a028040340c0140502c0b0280402c030100a),
  (59,0x30fc395f59d5f59ca92cac3b04b2b0a7d9f67da040802281a06819f67d0427da027f6525b92a49284a72a0a1284a2284a702c0b02c0d0280a0340a0340b02c0202e00029956599765d96)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 12)).mpr
    (E19Case5Ordered.W114.verifyStream 3 12 codes114_3_12 (by decide +kernel))

private def codes124_3_17 : List (Nat × Nat) := [
  (63,0x11c47215854c9324c53151946519465a2689525454031519464cd314c53151c465193351946519334c5314c547119464cd46519464cd314c5314c5334cd334cd324cd330290a02809c2609c2709825)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 17)).mpr
    (E19Case5Ordered.W124.verifyStream 3 17 codes124_3_17 (by decide +kernel))

private def codes134_17_0 : List (Nat × Nat) := [
  (22,0x5a1f15216f3d6f1f160015151f1f163e153d3d403d3d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked134_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 17, 0)).mpr
    (E19Case5Ordered.W134.verifyStream 17 0 codes134_17_0 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked124_3_5
  · exact checked124_3_9
  · exact checked114_3_12
  · exact checked124_3_17
  · exact checked134_17_0

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes114_6_9 : List (Nat × Nat) := [
  (64,0x374cf36cdf37cdd374dd37cdb36cd835ccf33cde374cf36cdb378dc368dd374dd370db36cdb368d9360d7358411043d0f43e0e8401003e1003f0fc3f0f83f0fc3f0fc3d0f43e0f83d0ec3c0ec3a0ec3a),
  (64,0x384e1360cf33cde374cf36cdd36ccf33cde374cf36cdb378dd36d52354d5384e1360cf33cde374cf36cdd36ccf33cde374cf36cdb378dd36cda354d5354d5384e2384e1380d833ccf360d833ccf33cde),
  (64,0x10209102088220781c4681e068143a8103a71dc771dc7715c4711c6715c4719c6719c4711c5715c4709c3709c2709c254551551805495b55d5b55d5b56d5256d515455455d5154d55551525595254551),
  (64,0x711c4711c4715c470e6298261981546115754e465515791a535525255956374cf33ccf33cdd33cdb550dd36d56388e239ce0374cf33cdd374cf36cdd36ccf33cdd374cf36cdb39cdd36e3481c3a81c40),
  (64,0xc0d515558154afd54951360deb8151544d65455537952bf552354d5384e1362e0378de35ae035ee3b88d5378de358d535cd7378dab84da104410f69311291a4e92a483d0f6910f43ca428ea3e8e98dc5),
  (18,0x72b22c8721729cac81cac7f1ec731dc71515498154551)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 9)).mpr
    (E19Case5Ordered.W114.verifyStream 6 9 codes114_6_9 (by decide +kernel))

private def codes124_6_6 : List (Nat × Nat) := [
  (64,0x50ce83a0ec3b0e83a0e83a0e83a0e83a0e83a0e83a0e83a0e816c5b16c5b2a45b10c43290432a0a429044290a710c432904310ca610c5b16c5b10c432904310ca510ca410c55154551544310c4311043),
  (64,0x7c1f07c1ce739cd3a14350ce83a0e83a0e83a0e83a17e154556045510c432904310ca42918010c432904310d7f10d7e290a52957d2957c10c432904310ca510ca410c55154551553f4fd3f5715c3a143),
  (60,0x91a45910a98ca312a5f02a4ec3b21d8761d874ec3b21d874ec3b0ec3b05b16c5b16c5b2a45b2a0a87cca82a0a82a0a87cca82a0a62a05b16ca97c85b16df116c5b2a45b16ca616ca916df0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 6)).mpr
    (E19Case5Ordered.W124.verifyStream 6 6 codes124_6_6 (by decide +kernel))

private def codes114_3_10 : List (Nat × Nat) := [
  (64,0x298a6298a62c4a6298a628cb02bca1284a1288a5294a1284a1288a2294a5284a1284a2288ab294a5294ae294a5290ad28ca1284a1288a2290a2288ac2b0a1284a1288a22aca2288aa0280a0300a0300a),
  (64,0x64b0d6496558d6559563596c72bec62bec62bc009f80066d9c66d4758547284a251ca3284a2284a22880a0300a66d9b6719b6719b595475914758d47298a1288a128947298a1288a1288a22b4a3298a6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 10)).mpr
    (E19Case5Ordered.W114.verifyStream 3 10 codes114_3_10 (by decide +kernel))

private def codes124_18_0 : List (Nat × Nat) := [
  (64,0x20888208471284a11c81204ce42ceb468e93390b3ad1a3a4ce338eb314eb018060180611c821284a11c81204812281d0180601806018060347d208521484711c4e1284a20481148521482a1481d1384e),
  (5,0x822205b16c7d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 18, 0)).mpr
    (E19Case5Ordered.W124.verifyStream 18 0 codes124_18_0 (by decide +kernel))

private def codes124_6_18 : List (Nat × Nat) := [
  (51,0xe93a4e914858161f57d5344edb04d13b60c5915c4e1384e5a1663a53a3a53b3a4f33a4e94d0e93a4e9148522cc581604e138b213852148591484e1385813857)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 18)).mpr
    (E19Case5Ordered.W124.verifyStream 6 18 codes124_6_18 (by decide +kernel))

private def codes124_5_34 : List (Nat × Nat) := [
  (11,0x1ef2709c270a22709c270420f841)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 34)).mpr
    (E19Case5Ordered.W124.verifyStream 5 34 codes124_5_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_6_9
  · exact checked124_6_6
  · exact checked114_3_10
  · exact checked124_18_0
  · exact checked124_6_18
  · exact checked124_5_34

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes124_6_9 : List (Nat × Nat) := [
  (64,0x2ac5a11c4e1384d1144e2a85a1304e1384d1144e2a8461344913049148521484a140501404e1384711c4e1384e144501405013c4f1404f1384e1144e1184d1284a124481284a1304b128491204711845),
  (64,0x4992749cf13aceb49cf03c12749d273acea3c1273a8eb3a9263aceb3c1273acea3c1273a8eb3a9263b0ec3a4eb3ace83a0eb3a0e83a0e83a0eb3a0e83a8e83a0e83a0e83a0eb3a0e83a8e83a4e814852),
  (64,0x608471384e2c0b0138aa2b84c1384e2c0b0138aa2b0aa2b84c1316157562585615915f57d625895f5796158d62585615856057d5e5752749cea4e4ea3aceb3c1273c0eb3a9393c1273c0ea3a8ea3acea),
  (64,0x87e1e87a1e3a8eb3a926148522ac5a135f51144d114462bc5a7d0521484d114522bc461344912c495a1d073d605813969d2749ced4e5a74d1276ad273b5aa4e5396a52769da76a1a74d1396998360cb1),
  (41,0x24c49a2088a1e3a9262ac4d114468cc45114461184d1244b1256158561889613a9268862087a2087a213aceb3ba1e3acea8821f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 9)).mpr
    (E19Case5Ordered.W124.verifyStream 6 9 codes124_6_9 (by decide +kernel))

private def codes114_6_10 : List (Nat × Nat) := [
  (64,0x378d233ccf33cd5354ce354d539cd3354cf33cde34ccf33ccf378d033ce6344d1394d133ccf378d333ccf348d233ccf33ccf390d138c3d0c8320c8380c4310e0310c4330e0330c4310c8310c4330c432),
  (64,0x33ce833c320e0380ce070c8320cc330c9ca6fdbf6f9be725be6fdc86f9be6f951545545517b5695a6055a5ed53545515515154551550de33ccf378cf33d53378d233ccf33d5333cd539cde33ccf378cf),
  (64,0x378d5356e5b94deb80de378de37ae4354de378de3543da5292a483d0f43d0f43da4264711c4711c4711c45525495153919545524691954344cf33ccf33ccf33cce39cd133ccf3accf33ce8344d233ccf),
  (23,0x1cac8b21729ca729ca54581605515455154551378deb81515455154551)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 10)).mpr
    (E19Case5Ordered.W114.verifyStream 6 10 codes114_6_10 (by decide +kernel))

private def codes114_3_3 : List (Nat × Nat) := [
  (64,0x2589b25895254952509a25c9725c9925c972549725c9725c992589725c9526097254942449425c9725c992589725c95260972549625494244942509324c9324891244912449124490000000040000400),
  (64,0x2649d2749d2749d0025991c958849425494254957f99264993649936495d5755e5755e574972749d25c9725c972749d25c9725c9725c9725c9725c9725c992789d2749d2509d2749d274942749d27096),
  (3,0x192bfc9d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 3)).mpr
    (E19Case5Ordered.W114.verifyStream 3 3 codes114_3_3 (by decide +kernel))

private def codes124_3_12 : List (Nat × Nat) := [
  (64,0x900e03421535414e1384d94b468c44e0c4310c4468c4478c43111a3111e310c4314c5314cb31cc431cc4310c7310c730cc4328c73280d0400f03c0d084180340d0441103c0f0902303c0e0442203421),
  (22,0x750134711a31121310c42601008dd70401332d194791b480ca0342d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 12)).mpr
    (E19Case5Ordered.W124.verifyStream 3 12 codes124_3_12 (by decide +kernel))

private def codes124_5_17 : List (Nat × Nat) := [
  (32,0x398e1354d5694d5348d2354d235cd735cd735cd5398e6348d2354d2354d2348d2348d5354d2380e0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 5, 17)).mpr
    (E19Case5Ordered.W124.verifyStream 5 17 codes124_5_17 (by decide +kernel))

private def codes114_3_24 : List (Nat × Nat) := [
  (16,0xa0a82a0c0b02c11298a6298a828ca102c0b03c0f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 24)).mpr
    (E19Case5Ordered.W114.verifyStream 3 24 codes114_3_24 (by decide +kernel))

private def codes124_3_34 : List (Nat × Nat) := [
  (7,0x98018060180601806)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 3, 34)).mpr
    (E19Case5Ordered.W124.verifyStream 3 34 codes124_3_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked124_6_9
  · exact checked114_6_10
  · exact checked114_3_3
  · exact checked124_3_12
  · exact checked124_5_17
  · exact checked114_3_24
  · exact checked124_3_34

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := E19Case5Combined0.checked
