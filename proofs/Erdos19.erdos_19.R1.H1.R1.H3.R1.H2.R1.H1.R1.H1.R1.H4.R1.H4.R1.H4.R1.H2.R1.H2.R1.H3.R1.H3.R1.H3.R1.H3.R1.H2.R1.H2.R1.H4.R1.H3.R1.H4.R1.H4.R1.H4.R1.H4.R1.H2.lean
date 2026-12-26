import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec

private def H1 : Prop := ∀ l ∈ [6], C (5,5,l)

private def H2 : Prop := ∀ l ∈ [10], C (5,5,l)

private def H3 : Prop := ∀ l ∈ [5, 20, 3, 24, 33, 34, 36, 40, 48], C (5,5,l)

private def H4 : Prop := ∀ l ∈ [9, 12, 18, 17], C (5,5,l)

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  have hkey : key = (5,5) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,5)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 5 5 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,3)).mp (h3 3 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,5)).mp (h3 5 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,6)).mp (h1 6 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,9)).mp (h4 9 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,10)).mp (h2 10 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,12)).mp (h4 12 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,17)).mp (h4 17 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,18)).mp (h4 18 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,20)).mp (h3 20 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,24)).mp (h3 24 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,33)).mp (h3 33 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,34)).mp (h3 34 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,36)).mp (h3 36 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,40)).mp (h3 40 (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,48)).mp (h3 48 (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data6 : List (Nat × Nat) := [
  (64,0x762d166b45a28d46ec51ad146a37628d4761b0d8546a552a8d46ec51a8ec6a35a2b558ab552a54aa5522a14ea652a9d46a55228d46a35328d46a351a954aa451a8d46a351a8d46a3),
  (64,0x5229148a476a9146a357a8d5eb459abd5eaf51a8d5eaf51a8dd8a351ae1476157ab946a552a9148b158a8d5ea351abd46a35728d5eae51a8d62b151ab946a5b22954aa551a8dd8a3),
  (64,0x5e2a9d8ec5a2cd68a552a91496552291daa4523b548bc53abd5eaf5a2cd5eaf57ad166af57a9148b158abd5ebc552bd5eba52d914ab151a8dd8a35a2cd68a351bb146b451a8ec2a5),
  (64,0x5ca9158a4522c14ca65a2cd5f685c2b146a35229172a35328d46af51ab94cae51a8d5ea3572a55b6456ad56ab55aa954aa45259548a458ac562a8552bd5ea552d9ecca552ac562b1),
  (64,0x5829148ed5329968b3532994caf5229162af57af14eaf5d2e14aeb52ac546a35328d68b35329946a37628d68a351add48a4522e54ca65a2cd4ca6532bd46a35328d70b7532b97eb9),
  (64,0x58a954ab158a9548a4523b548a45e29d5eaf5a2cd5eaf5a2cd5eaf57ac55eb852a8d46be5f2d56ab55ca9148b058ac54ca552bad596952ab162b158af176a6532d166a65329148b0),
  (64,0x58af97cb55aae572b55aae5d6ac582c562b677b05d6acb4bad58b158ac554b65b302d4c075ab160b075ab1dab65b302d4c0602fd72b9562b1d6ac582d980c05b2fd6ab55fa9148b1),
  (64,0x51a8d5ca357ab946a358ac546ae51a9d46a551a8d46b3b428d46a351a8ec35fb0d8546a3b1a8d4aa351a8ec6a3b028d6ab55cae57eb15fab56ab5b62d56b6b5fbc156b158bbd56b1),
  (64,0x5a65146a37628d68a3b1a8d46a3b0d7ec2a55229148a451a8d5ea357a8d68b357abd5f945728d46af57a8d5ca351bb146a35c28ec2afafab95cae51a9546ae52a9148a357a8d46af),
  (64,0x51a8d5ea35729d4aa55229148a4542a95eaf52a96cca55e2a9d8ec5d2ced0a552a9148a4522f14eaf57abf2ab357da166afb429148af57af154af57ae94b6452a8d46ec51a8d68b3),
  (64,0x5a28ec6a351a8d6eb7cb2dd48a4522e54ca65a2cd4ca6536515caf5728d46a651ae16ea65bab95cae5729158a4522c14ca65a2cd5f685c2b146a35229172a35328d46af51ab94cae),
  (64,0x532954aac52ab162b158af176a6532e966a6b429148b05829148ed5329968b3532994d685c2bd70a4522c55eaf5e29d5eba5c295d6a558a8d46a651a8d68b35329b299651a8dd8a3),
  (64,0x5b30180ac563ad58b05b30180b65229162b157a954ab158bb168a55229148ed5229178a757abf2ab459abd5f685c2d166af57abed0b858abd70a551ad146a351d8d46a4522c162b1),
  (64,0x51a8d62b151ab946a751a954b6652a954aa351bb146ecb0ed2c36151a8dd8a352a8d46ec51a8ec0a358bc156b158aa956aa75ab160b158ad9dec1562b162aa5b2d980ac75ab1dab6),
  (64,0x51a8dd8a35a28ec3b4b0a954aa4525b148a476a9148ed5228d46af51abd68b357abd5ea351abd5ea351bb146a3b0ed15eaf57ab946a357a954aa4522c562a357a8d46af51a8d5eae),
  (64,0x54ab55bb556ab56ab55aad54aa552292caa4522c562b1552bd5ea552d994ab1553b1d8a552a9148a4523b548a757abd5ea4522c562af52a96c96652a9562b158a8d46ec51ad166b4),
  (64,0x5badd4ca65229172b95229172a6532d166a6532995ea351a9946b85badd4ca6532b95ebf5cae548ac5229160a6532cd5eac51a8d48a45ca8d4ca351abd46ae532b946a357a8d5ca7),
  (64,0x522c162b1532954aac52ab162b158aed4ca659a9948a4582c148a476a994cb3532994caf5229162af57a9d5ea552bad596952ab162b158a8d46a651ad166a65328d46ec51ad146a3),
  (64,0x5cae558ac562c17ead5aad6d8b55adad7ea4522c562a552ac562a552a91496552291daa45229d5eaf59abd5eb357abd5eb157a954ab158a8d46ec51af95acd5aad572b95aad572a4),
  (52,0xe428d46a45328d46b75bf1948a351a8d46a351f1d6ab55cae57eb15fab56ab55faad62b155af95acd5aad56ab9562c162b160ab158b1562b1dabf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,6)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 6 data6 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H1 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified6

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data10 : List (Nat × Nat) := [
  (64,0x532954aac5e2ed4ca45229148a6532cd5ea4522c55ebc5dabd74b852a9562a351a9946b351a8d46b451a8d6ea45229172a45329968b3532995eaf51a8d4ca351ae146b7532b94aa5),
  (64,0x532c1daa6532c55eaf5c3ad62a65a2cd4ca6762d146a35bae54ca6532e14cae5aafd62ad612d558b15b30554ac5b2e558ac5b3017ea4522c54aa45e2ed5eb35f2d56abd5229162b1),
  (64,0xb5afd62ef612c562be5cae560eb5639d62b15b302d4c0583b6d4c05cab160c05b2d57eb152a9562b1523b548af5a2cd5eaf57abd62af5c29546a35f2e560eb5639d62b1532d166a6),
  (64,0xb42e15eaf5c2c55eb852a8d68a351a8d92a3582b162b1532cd4d68583b54ca65c2c55eaf5c3ad62a65a2cd4ca679659d8b464a8d46b75be596eb9532995ca65c2995cae5cad56b6d),
  (64,0x58abd5eeb5639d62b1532d166a6533b168a351add6ea6532e572a65329970a6532b962c258aa960ac58ac56cc0602c1db6a602b160c05b2c54aa558ac5d8b4523b548af5a2cd5eaf),
  (64,0x5cad6d6bf58b0962cd5cae560ac58ac560ed5cab160b55adb6d6bf58a954ab158a91496f76a915eb357abd5eaf58abd4aa558ac546a37628d9ab95cac158b158a9966a6583b54ca6),
  (23,0x3b946a351ab162a659bc968a351add6ea65badf92a6532b95dc9)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,10)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 10 data10 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl
  · exact verified10

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data5 : List (Nat × Nat) := [
  (64,0x76a915eaf5a2cd5eaf592c546a352291aaa451abd46a357a8d46ae51abd5ca351abd46a35728d4aa551ad146a37628d4761b0a8d46ec51a8ec0a35a2cebea451a8d46a351a8d46a3),
  (64,0x51a8d48a451abd46a357a8d46ae51abd5ca351abd46a35728d4ea351a8d476151a8d476051d8146d558ac180a457b5562b0532bec4b151a8d60a657ab94cae57ab96ab558ac548a4),
  (64,0x52291aaa451abd46a357a8d46af5728d46af51a8d5ca353a8d4aa551d8546a37628d476051ac560c0522bd62b0532bec4b151a8d60a657ab94cae57ab94ea4522bd5eb459abd5eb2),
  (34,0x38cd558ac148af6aac560a657ac546a3582995eae532b95eae53ad56ab158a9148ed522bd62a3)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,5)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 5 data5 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (7,0x2e5c8e05cafdc8d5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,20)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 20 data20 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,3)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 3 data3 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,24)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 24 data24 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,33)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,34)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,36)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,40)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,48)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 48 data48 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified5
  · exact verified20
  · exact verified3
  · exact verified24
  · exact verified33
  · exact verified34
  · exact verified36
  · exact verified40
  · exact verified48

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Verify a third-mask group of seven-outside Case 5 profiles. -/

private def data9 : List (Nat × Nat) := [
  (64,0x64b5562b0602915ed558ac14caf752c546a3582995eae532b95eae5aac558b65aad562a4522914cb459abd64b151a8d48a45829146a651a8d5ea351ab946a65728d46af51a8d5ca3),
  (55,0x2c546a3582995eae532b95eae64b5562b0522bdaab1582995eb151a8d60a657ab94cae57ab992b15830148af58ac14caf752c546a3582995eae532b95eae)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,9)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 9 data9 (by decide +kernel))

private def data12 : List (Nat × Nat) := [
  (64,0x52291daa459abd5eb158ac5d6ac58ac56cc075ac158b6605a980ac602c562a4522bd5eb457da170b95aad5aab55cb5562eb562c562eb582b16cc0b530158c05aa9148b457ad558c3),
  (21,0xb95aad5aab55aae572d558ab162b1562c160ac562d56ad5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,12)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 12 data12 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (28,0x5cdc17ee65cdbd84e7613097371b85b6d6bfb7b0adcc25f2e572e76139dcec2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,18)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 18 data18 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (6,0x1aae071355c0e2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,5,17)).mpr
    (E19Case5Ordered.W027.verifyThird 5 5 17 data17 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact verified9
  · exact verified12
  · exact verified18
  · exact verified17

end E19Case5GeometryWhole4

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := E19Case5GeometryWhole0.checked
