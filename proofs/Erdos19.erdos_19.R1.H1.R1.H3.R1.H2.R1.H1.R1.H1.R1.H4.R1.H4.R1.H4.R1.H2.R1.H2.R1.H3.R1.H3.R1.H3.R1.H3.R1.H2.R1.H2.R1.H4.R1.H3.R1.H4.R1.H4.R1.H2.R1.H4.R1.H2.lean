import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5FourthChunks20

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(25, 3, 3)], Need key

private def H2 : Prop := ∀ key ∈ [(25, 17, 0)], Need key

private def H3 : Prop := ∀ key ∈ [(35, 6, 17)], Need key

private def H4 : Prop := ∀ key ∈ [(25, 9, 24)], Need key

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1 (25, 3, 3) (by decide)
  · exact h2 (25, 17, 0) (by decide)
  · exact h3 (35, 6, 17) (by decide)
  · exact h4 (25, 9, 24) (by decide)

end E19Case5FourthChunks20

/-! Split the fixed outside mask pair into third-mask certificate groups. -/

namespace E19Case5FourthChunks21

private noncomputable def Need : (Nat × Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6, 24], Need (25,3,3,l)

private def H2 : Prop := ∀ l ∈ [10, 9, 40, 48], Need (25,3,3,l)

private def H3 : Prop := ∀ l ∈ [3, 18, 17], Need (25,3,3,l)

private def H4 : Prop := ∀ l ∈ [5, 12, 20, 34, 33, 36], Need (25,3,3,l)

private theorem main : H1 → H2 → H3 → H4 → E19Case5FourthChunks20.H1 := by
  intro h1 h2 h3 h4 key hk
  have he : key = (25,3,3) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25,3,3)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.cover_third 25 3 3 (by decide) (by decide)
  intro l hl
  change l ∈ ([3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48] : List Nat) at hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,5)).mp (h4 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,9)).mp (h2 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,10)).mp (h2 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,17)).mp (h3 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,18)).mp (h3 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,20)).mp (h4 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,24)).mp (h1 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,33)).mp (h4 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,34)).mp (h4 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,36)).mp (h4 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,40)).mp (h2 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,48)).mp (h2 48 (by decide))

end E19Case5FourthChunks21

namespace E19Case5FourthChunks22

/-! Verify a third-mask group of five-outside profiles. -/

private def codes6 : List (Nat × Nat) := [(64,0x2fc5f8be17c2f8890be17c2f65ecbd9842f65ecbe17b2f8604bf97c2f85f0bf97b2f65ecbd80c00c0180300600c0480901102203c0781001e03c0180301e03c0780f00600c080100060140180000003c0781001e01003000), (64,0x2f6610bd97b2f85ecbe1812fe604bf1812f8604be1812f85f0bf97e448614c09853025fcc09852f65ecbd97e2fc5ecbd97b2f65f8bf17b3068a0bf17e2fc89cbd97b2f6610bd97b2f65ecbf17e2f65ecbe2242f6890bf97e), (64,0x448614c0985302604bf981322604c29813225ecbd97b2fc5f8bd97b2f65ecbf17e2f65ecc1a282fc5f8bf2273065f4bd97b2f6610bd97b3205ecbd97b2fc5f8bd97b2f8890bda242fe5f8bf17e2f85f0be2242f85f0bd97b), (64,0x4b09cd39a734e69f93da7d4f69e93d2804f49e939a734b29cd3d2734f4604bd97b2f65ecbda2430a968c297b2f65f8bf17b4b0960bd97b2f65ed1217f2fc5f8be17c4485f0be17b2f6964bd97c2f65f0c097b2f65ecbd97b), (64,0x2f8604be17c2fe0300300600c018032cf59cb21672c3586b29652cf59eb2564ace59cb25642c8590b2161ac3586b0d63ac7586b3566ac358ab0d61ace586b3561ac44b496539a594e69cd3fa7b4b496939a734b296539a58), (64,0x302614bd97b2f65f8bf17b2f65ecbd97e2fc5ecbd9834505f8bf17e44e60cbe97b2f65ecc217b2f6640bd97b2f65f8bf17b2f65f11217b4485fcbf17e2fc5f0be17c4485f0be17b2f65ecc217b2f65f0bd97c3025fcbe181), (64,0x2f6890bf97e2fc5f8be17c2f8890be17c2f65ecbd9842f65ecbe17b2f8604bf9812fc604be17c2f85fc0600600c0180300659cb21672c35869692ca734b29cd3997b2f65ecbd97b3025ecbd97b2f65ed12185302614c097f), (64,0x586b0d2d2594b29cd399812f65ecbd97b2f6604bd97b2f65ecbda2430a604c29813025fcc0991302614c09912f65ecbd97e2fc5ecbd97b2f65f8bf17b3068a0bf17e2fc89cbd97b2f6610bd97b2f65ecbf17e2f65ecbe224), (9,0x1812fc60cbf17c2f8b3d672ce)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,6)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 6 codes6 (by decide +kernel))

private def codes24 : List (Nat × Nat) := [(59,0x6051318144c898c200d302898c0a2644c61006ad759eb3d6a2d359ca052d25a516a112c98144c605132264b26051318144c898c218144c6051322630860406812024044088110220580b01601e03c08010)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,24)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 24 codes24 (by decide +kernel))

private theorem checked : E19Case5FourthChunks21.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · exact checked6
  · exact checked24

end E19Case5FourthChunks22

namespace E19Case5FourthChunks23

/-! Verify a third-mask group of five-outside profiles. -/

private def codes10 : List (Nat × Nat) := [(64,0x2f85f11217c2f8048090110220440881602c0440881602c03c0781002003c0780f01e0200780f00600c0801002000c0280501e03c0801001e0180a80f01e0180500f01e0180280f00c00c018100200400180500a00c01014), (64,0x2f8890bda242fc5f0be2242fe604bf9813025fcc099130263cc09912f65ecbd97e2fc5ecbd97b2f65f8bf17b2f660d1417e2fc5f9139832fa5ecbd97b3085ecbd9902f65ecbd97e2fc5ecbd97c4485ed1217f2fc5f8bf17c), (64,0x3065f4bd97b2f6964bd97b3205ecbd97b2fc5f8bd97b2f8890bda242fc5f0be17c4485f1121812fe604c0981302604bd97b2f65f8bf17b2f65ecbf17e2f65ecc1a282fc5f8bf1832f65ecbd9842f65ecbd97b2fc5f8bd97b), (64,0x4b4a1139a734b29652ca734e69652ca734b09612c28350496139a734b296539a734e69652ca594e69cd3d2804e69f93da7b4fa9ed3d27a4486052d181302604c097b2f65ecbf17e2f65ecbd97e2fc5ecc1a582fc5f8bf258), (64,0x2f65ecbe2242f6890bf17c2f85f11217c5a2b3167acc59eb3167ad05a0b39672ce590b21672ce590b21642c858eb1d642c8590b39672c8586b0d672ce59cb0d61acd59ab0d61ac3586b0d3fa7b4fe96942a5a4b49f53fa5a), (64,0x3065ecbd97b3085ecbd97b2f65f8bf17b2f65f11217b4485fcbf17e2fc5f0be2243025fcc0981302604c097b2f65ecbf17e2f65ecbd97b2fc5f8bd97b3068a0bf17e2fc89cc197d2f65ecbd9842f65ecc817b2f65ecbf17e), (30,0x11217f3025fcc09812fe604c898131e604c897b2f65ecbf17e2f65ecbd97e2fc5ecbd9834505f8bf17e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,10)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 10 codes10 (by decide +kernel))

private def codes9 : List (Nat × Nat) := [(64,0x3045f8bf1822fc5f11217e2f85f11222644c898bf17e304608bf17e304608be97e2f8890bf97e2fc5f0be17c2f85f0bf97b2f65ecbd97b0160340680a01c0380180301c0380180500a038028030060340700300a01406813), (64,0x4485f8be17c2f85f1662cc58eb1d642c8590b1d642c7596b0d61ac3586a053da7b4fa96d2da584b09612da584b69e93f27b4b696d3d27a448898bf17e304608bf17e304608be97e2f8890bf17c2f85f0be22444c5f8bf182), (32,0x448899132262fc5f8c11822fc5f8c117e2f8890bf97e2fc5f0be22444c5f8bf1823045f8bf1823045f4bf17c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,9)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 9 codes9 (by decide +kernel))

private def codes40 : List (Nat × Nat) := [(1,0x1f)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,40)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 40 codes40 (by decide +kernel))

private def codes48 : List (Nat × Nat) := []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,48)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 48 codes48 (by decide +kernel))

private theorem checked : E19Case5FourthChunks21.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact checked10
  · exact checked9
  · exact checked40
  · exact checked48

end E19Case5FourthChunks23

namespace E19Case5FourthChunks24

/-! Verify a third-mask group of five-outside profiles. -/

private def codes3 : List (Nat × Nat) := [(64,0x2f85f0be17f2f888d1197c2f85f00600c01802c0580a01200c0180601000c0180300600c040030060140380400600c0000300a018018030000000180300a014018000000000200000600c000030000080000000400400000), (64,0x2f85f0be2242f85f0bf97e3185f0be17c44688cbe17c2f8890bfa242fe890bf97b2f65ecbf17b2f65ecbd97e2f68951297e2fc5f91298c2f65ecbd97e2f65ecbe17b4485fcbf17e2fc5f0be17c4485f0be18c2f85f11217f), (64,0x2f69612c17b2f65f8bd97c2f6890bf17c2f85f11217c2f85fcbe17c2fe5f0be17c448890bfa24448890bd97b2f65f8bd97b2f65f8bd97b44a894bf17e2fc5f4c617b2f65ecbf17b2f65f0bda242fc5f0be2242fe5f8bf17e), (64,0x594b2564ac958eb21642c8586b0d63ac358cb0d61ac3586b0d61ac358ab15622c34fe9ed3da7b4e69cd39a7c4e69cd2c2734e69f539a7a4e69f93da7b4fa9ed3d27a4f89612c27a4f69e92c2584485fcbd97b2f65f8bd97b), (64,0x318890bf97e2fc5f8be17c2f85fcc617c44688cbe2244485fcbd97b2f65f8bd97b2f65ecbf17b2f6894bf2252fa5ecbd97b2fc5ecbd97c2f6890bf17c2f85f11217c2f8890bf97c2f85f11217c2f85fcbe17c2f85f0be2ca), (33,0x2242fe890bfa242fe890bd97b2f65f8bd97b2f65f8bda252fc5ecbd97b2fc5ecbd97c2f6890bf97e2fc5f8be17c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,3)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 3 codes3 (by decide +kernel))

private def codes18 : List (Nat × Nat) := [(64,0x306610c199430660d1418345460cc198030a604c29813028acc0991302614c0991328650c2184308650c1994306610c19943068a0c1a2a30689c09012022044088160220440b00f01e0400800f01e03c0781b0360400801b), (64,0x3068a0c1a27306b29652cf59eb3d64ac959cb39672c9592b614528a4b49692d2894b29652ca82504600c29854b4614ca1944b29652c99432865114227300614c098530260515981322604c2981322650ca184308610c1994), (40,0x300614c09853028acc0985302650c2184308650c19843068a0c198030a604c2981456604c2981328650c2184308650c1994306610c1994)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,18)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 18 codes18 (by decide +kernel))

private def codes17 : List (Nat × Nat) := [(57,0x22644c64cc998230489913193326608c1182304b5d6b2d550296d442264b6608c122944c89913193326608c118232660914a2644c898c9993304608c1193304600c101a01a064070180300380c017)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,17)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 17 codes17 (by decide +kernel))

private theorem checked : E19Case5FourthChunks21.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact checked3
  · exact checked18
  · exact checked17

end E19Case5FourthChunks24

namespace E19Case5FourthChunks25

/-! Verify a third-mask group of five-outside profiles. -/

private def codes5 : List (Nat × Nat) := [(64,0x44c5f8bf1823045f8bf1822fc5f11217f2fc5f8be17c2f85f0be18244c5f0be17c3005fcbd97b2f65ecbf17b2f65ecbd97b2fc5ecbd97d2f65ecbd97b2f85ecbd97b2f65e80680501a0340700300600c0180e00601406800), (64,0x4b09ed2da584b09f93da5b4f49e93d27a2fc5f0be2262fc608c12242fe5f8be17c2f85f0bf17c2f88911322644c5f8bf1823045f8bf1823045f4bf17c4485fcbf17e2f85f0be17c2f86091317e2fc5f0be17c2f85f0bf224), (64,0x2f85f0be00d00a03561ac34b09612c17c2f85f8be17c448898bf17e304608bf17e304608be97e2f8890bf97e2fc5f0be17c2f85f0c12262f85f0be17c2f80340280d586b0d61acc58eb21642c3586b1d61acb586b152c258), (39,0x5f8be17c586b0d2c2582fc5f0be17e2f85f11222644c898bf17e304608bf17e3045f8be2242fe5f8bf17c2f85f0be17c304898bf17e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,5)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 5 codes5 (by decide +kernel))

private def codes12 : List (Nat × Nat) := [(64,0x3025fcc09812f65ecbd97b2fc5ecbd97b2f65ecbd97b2fc5ecbd97d2f60440880d02003c0780601e0180780f00c03c03006024048088110220580b00f01e0400800f01e03c01803020040018050200540780f01c03c02806), (64,0x4b29612c25b4b69614025950c9653d18144c8991317e306608bf17e3045f52c9902fc5f0c0a263028991317e2fc60cc117e2fc5f8c11832fa610c817e2f86051318144c898bf17e306608bf17e2fc608c197d308640bf17c), (64,0x1e03c0300f00c03c0780601e0180318144c605132262fc5f8c19822fc5f8bf1823065f4c21902fc5f00881101a0400780f00c03c0300f01e0180780600cb3167ad45a6b39642c858eb1d642cb59cb49672cb5029693ea87), (31,0x440800300600c018030266051318144c898bf17e306608bf17e2fc608c197d308640bf17c02204406810)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,12)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 12 codes12 (by decide +kernel))

private def codes20 : List (Nat × Nat) := [(64,0x1a0400780e302898c0a2644c610c20110220340800f01e03807acf59c9692ca264b26051318144c898c2184302898c0a2644c610c218130a604c0984306608c19833040440880d02003c0780e01e0480901101e03c0800f), (9,0x18144c6051322630861008811)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,20)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 20 codes20 (by decide +kernel))

private def codes34 : List (Nat × Nat) := [(30,0xc318530c614c2a2d45cb656228d51aa314618630c614c2a2e45c618c298630a8b91681f03e07c0f01e)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,34)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 34 codes34 (by decide +kernel))

private def codes33 : List (Nat × Nat) := [(10,0xcb99750e8b0cba2c32e0740e81c)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,33)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 33 codes33 (by decide +kernel))

private def codes36 : List (Nat × Nat) := [(8,0x3e07cc318503e07c0f81f)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 22000000 in
private def checked36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.third_spec (25,3,3,36)).mpr
    (E19Case5Ordered.W025.verifyThird 3 3 36 codes36 (by decide +kernel))

private theorem checked : E19Case5FourthChunks21.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked5
  · exact checked12
  · exact checked20
  · exact checked34
  · exact checked33
  · exact checked36

end E19Case5FourthChunks25

private theorem E19Case5FourthChunks21.checked : E19Case5FourthChunks20.H1 := E19Case5FourthChunks21.main E19Case5FourthChunks22.checked E19Case5FourthChunks23.checked E19Case5FourthChunks24.checked E19Case5FourthChunks25.checked

namespace E19Case5FourthChunks26

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_17_0 : List (Nat × Nat) := [
  (64,0x68158350560d41a81582b0560ac1a0ce0d2158671420d41a41582b0560ac2d85b0681dc6706a0d40ac1585b0ac1a82e02b0560ac1582b0b616c2d85b088158670560d41a8350560ac158090561be158698640c81d02b0df),
  (64,0x30a720c599730e62cc398730e61cc9192324648c519230e61cc399b30a614cd9c8390720c518a314614c298530a614c598530e62cc298530e61cc9192324648c298730e61cc398730a614c282b0560d03502b0560ac15834),
  (64,0x48690d219c8390720e41c848662cdd1ba45e61cdd1ba37462ce41c830e8bce418745e66cc29c8390714e41c83b071921a4348665d21985390720e41c848662cdd1ba45e61cdd1ba37462ce41c831661cc398730e648c918b),
  (64,0xd41a5c9b6d726cedbcb3c6fcb71b6b02726de59daf7660cc16e36d5cca4d5ba9354aa4d5ba9552661d219c845e90d21997390721179ba39061ce4243390720c398b390720c3a2f30e66ce41c8390714e41c83b090d21997),
  (46,0xe41c839061ce4187390720e41ba3740ac1a02b0560d01a02b0560d0c3a433908bd21a4332e90ce41c83908bcc39ba3741a82b06a0ac1a8350ce0d215867142)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 17, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 17 0 codes25_17_0 (by decide +kernel))

private theorem checked : E19Case5FourthChunks20.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_17_0

end E19Case5FourthChunks26

namespace E19Case5FourthChunks27

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_6_17 : List (Nat × Nat) := [
  (64,0x964b0be6a98cb2592c97cbcd269349a6666f98cba5c6998cba5c702f97cbe702f97cbf31974ba5c6a98cb2585f2fcc6592c399acb45a39168d46a2d168e25f2f9a4e0692d168e05f),
  (64,0x2d4b2632c961a6672e961acd6652d16a592c34cc66331961aa632c964be5e6934cce5c5f3817cbf2c2fcb0d45a964b0be6934cc662702f97e63312fcc4d66b32994b45a301a8b52c),
  (9,0x12c98cb24d2e961acd758)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 6, 17)).mpr
    (E19Case5Ordered.W035.verifyStream 6 17 codes35_6_17 (by decide +kernel))

private theorem checked : E19Case5FourthChunks20.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked35_6_17

end E19Case5FourthChunks27

namespace E19Case5FourthChunks28

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_9_24 : List (Nat × Nat) := [
  (46,0x1a9c830e1146c04506a0d5ca37e526a94e4187316720e418738862ce41c831661cc398730e664cc8451b01141a8d91b01146c04508a36c228db06a3381a8ce)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_9_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 9, 24)).mpr
    (E19Case5Ordered.W025.verifyStream 9 24 codes25_9_24 (by decide +kernel))

private theorem checked : E19Case5FourthChunks20.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_9_24

end E19Case5FourthChunks28

private theorem E19Case5FourthChunks20.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := E19Case5FourthChunks20.main E19Case5FourthChunks21.checked E19Case5FourthChunks26.checked E19Case5FourthChunks27.checked E19Case5FourthChunks28.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := E19Case5FourthChunks20.checked
