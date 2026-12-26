import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

namespace E19Case5Combined0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(114, 9, 0), (114, 20, 0), (114, 5, 34)], C k

private def H2 : Prop := ∀ k ∈ [(114, 12, 0), (114, 3, 5), (124, 6, 17), (114, 3, 18), (114, 24, 0), (134, 18, 0), (124, 6, 34)], C k

private def H3 : Prop := ∀ k ∈ [(114, 6, 6), (124, 12, 0), (114, 6, 17), (114, 6, 18), (124, 6, 33), (114, 6, 36)], C k

private def H4 : Prop := ∀ k ∈ [(114, 6, 12), (134, 6, 0), (114, 18, 0), (114, 6, 20), (124, 6, 20), (114, 3, 34), (114, 6, 34)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 5)).mp (h2 (114, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 18)).mp (h2 (114, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 34)).mp (h4 (114, 3, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 34)).mp (h1 (114, 5, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 6)).mp (h3 (114, 6, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 12)).mp (h4 (114, 6, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 17)).mp (h3 (114, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 18)).mp (h3 (114, 6, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 20)).mp (h4 (114, 6, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 34)).mp (h4 (114, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 36)).mp (h3 (114, 6, 36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 9, 0)).mp (h1 (114, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 12, 0)).mp (h2 (114, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 18, 0)).mp (h4 (114, 18, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 20, 0)).mp (h1 (114, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 24, 0)).mp (h2 (114, 24, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 17)).mp (h2 (124, 6, 17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 20)).mp (h4 (124, 6, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 33)).mp (h3 (124, 6, 33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 34)).mp (h2 (124, 6, 34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 12, 0)).mp (h3 (124, 12, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 6, 0)).mp (h4 (134, 6, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 18, 0)).mp (h2 (134, 18, 0) (by decide))

end E19Case5Combined0

namespace E19Case5Combined1

/-! Check one small group of Case 5 profiles. -/

private def codes114_9_0 : List (Nat × Nat) := [
  (64,0x3e8f83e4fc3e4fb3e4f83e4fa3e4f83dcf43d8f53d0f43cc5f17c5f1605c16c581785e17c5f17c5e1745d1785d1745c16c58148521685916057158521485514c541405214c5013c4e148511404f1384d),
  (64,0x428f93e50a3e50b3e50a3e5094210740903408f43f4fd3e4fc3e5063e0f93d4fd3d1054110240d024090340900404f93f0f93f4f83e4fc3e4fd3e0f93e4fc3e5003e4f83e4ff3f4fe3e4fc3e4fd3e0f9),
  (64,0x408fd3f4f9510f9518f93f4f440903408f93e5443e5463e4f9510f9514f951105411054491241512448f440903409064450240d024190b42d104390240d02409034090f438f9434f942d0c3e50a3e50b),
  (64,0x58d494090240d0242d0b40903408f93e54c3e54c3e50252549561583e54b3e5593e558529025254951cf951d47528f93e5495254a3e5494151244902409034090b42d0240d023e4f9428f9428f940903),
  (64,0x761d8781df779dd771d8761db765da759d8765d6755d4761d7759d5751d353549525895dd89625785394d625895714c5717752549561585654b52d59621585294d5254951d5951d475294c565495254a),
  (64,0x8dcfc3f4f83e0f81605c16c5e84a121785d1745d1705b160521485a1645815c5614852844531520d148531521083c5283a0d8320b135e5795e5779e5795e5791e4795e5795e478de3791e378de2785de),
  (64,0x5297151d0b42e458e8fd3f64452d4b3e0f83f54a51e4451d47528f890d4751d4a3e14740e3940d0342d0b8e50340d0b8e23b42e3a8e23940d033f4fd8e0fc3f0f83e0fd3ea3940d033f6383f0fd3e0f8),
  (64,0x779e17926f7926e9b5e2785de761d8781df779dd771d87626c75dda9a1d89adda9aa69761d79a267999d3625895e18995a45955896264d9364452d4b912449354a95589625479114751d4a9124351d47),
  (64,0x4090440aedbb6ebbb2eb51aebbb6ee4090440aedbaeecbad46baeea41104515454105f17ea1a96a4a985f17ea7a9aa5a92a114050a8ea2a86a0a7c50154551469e1429da7050a6e9a1545114299a6297),
  (64,0x6218856167c11495255c5615cbf1495256358d4940912bbd12572f0409495255856188621886218856167409495255c6215857188622fc5254958d63526f1449124090244902bbeef4091240aefbc2ef),
  (43,0x1d9cbf32cd336cd734ccf32cbdd675b31cc32fcbb2d759db76dd9cb1d6cadd975b2aca5dbca1d6c9f26c9549c1706c17045254956158)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 9, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 9 0 codes114_9_0 (by decide +kernel))

private def codes114_20_0 : List (Nat × Nat) := [
  (64,0x384e1360d80f43d20c41111cf630c230a030e87f209c771dc773dcf645916418c630d8360b8310e1384d84d8d8310c4384e12d536360d80f4180f4180601820c830e8411043a11044104410a02811044),
  (5,0x1f27d70a360c4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 20, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 20 0 codes114_20_0 (by decide +kernel))

private def codes114_5_34 : List (Nat × Nat) := [
  (32,0x310c42e0b8a2c1d6dda86a1a85354952549310c42e0b8310c4310c42e0c4310b8068180681806018)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_5_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 5, 34)).mpr
    (E19Case5Ordered.W114.verifyStream 5 34 codes114_5_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked114_9_0
  · exact checked114_20_0
  · exact checked114_5_34

end E19Case5Combined1

namespace E19Case5Combined2

/-! Check one small group of Case 5 profiles. -/

private def codes114_12_0 : List (Nat × Nat) := [
  (64,0x23c851fc7f2088e22c8b2348d224892308b20c832208b20c8322c822248a20887208892208220887218852108320c7f20882204801fc7e1f47c1e8791e87a1dc7b1dc7a1e4771dc781e0771dc771d876),
  (64,0x4d5354e1384dd374d9354d5354d5404fd3a4e93f4d9364d9364f93a4e93d4f93a4e93d4e5394e5384f1384e13b4e1364e93a4d9394d5354e1384d5374dd354d9354d5354d47622c8320c8822c8320c7f),
  (64,0x5515c5715c53180601806118456d5b5218c539525614a4d9364d93a535545515c5715c4e14c4d93a4e9394d5354e13856d5b4d935549355614a4fd3a4e9364d9364e93e4e93a4e5394e1384d93a4e939),
  (64,0x208872248787a1e208818747e1f0791f0761dc771e4771dc781dc771dc761d9f97c9f57d5fd7f5fa7f1fa7e1f87edfb7e9f97d9f57e1f67ddf67d5f47cdf27c9f27c9f152580601806318c6314d53554),
  (64,0x552566318495d8c6317852e4f55d4a905844e1374d54b4d53552a40902404f93e9093e906414e1384dd3e9093e905354d5384e1374de404d5354d5354d48f8807f1fc8222c8987c8b87a1e22c822248a),
  (64,0x4e539beafa4d936be6f9be6f8b02bb20c8320ebfafabd232bc23480232bb20c8320eb9aeab9ae48320eb9202b81e87a1eab6ad87a1e87aadeb61eab6ad6b59ea7b7e27a7e2797d2789e2787c6787c58c),
  (53,0x1f27d743d0742d07407c9f27c9f27cb3f52306c17075230653952561364e95c4e939be9364d94e54af8561554e93f4e93a4d9364d93abed3a4e9394e539be9364e93a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 12, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 12 0 codes114_12_0 (by decide +kernel))

private def codes114_3_5 : List (Nat × Nat) := [
  (64,0x27c9527c9525c9725c9725c9725c9725c9525c9725c9927c9f2809f27c9f254952549f2549725c9727c9725c9525c9525c9725c9f25c97254972549500c04014050100400c0300c0300c0300c0300c02),
  (64,0x2549f2549f2549524c9f27c9525495254036559665d9765996655956559565595655956559457d5d5816057d5e57d6057d6057d5f5816057d5f25c9f27c9527c9525c9725c9725c9725c9725c9525c9f),
  (26,0xc2d5f57c99b12c3b0499b0899b04992a499264a92a4992667c65648254a827c9f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 5)).mpr
    (E19Case5Ordered.W114.verifyStream 3 5 codes114_3_5 (by decide +kernel))

private def codes124_6_17 : List (Nat × Nat) := [
  (64,0x57d6249d273b4eb3c0f049d273c4eb3ad273c0f049d2749ceb4cceb3acf049ceb3c8f13a4eb3acf03c0eb3acf03c0ef3b8eb3aced148522c45a11c4e138b01144e2bc5a130521484a1384e11c4e1584c),
  (45,0x2218b0ee884eb3acee3b8eb148527f45a160457f0451692749ced4d1276ad273b5af4cd8360cb1608471384e2c0b0139866144c5855d58964)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 17)).mpr
    (E19Case5Ordered.W124.verifyStream 6 17 codes124_6_17 (by decide +kernel))

private def codes114_3_18 : List (Nat × Nat) := [
  (52,0xb1caf28ca1289a06819f5a569298a1288a6284a22b4a3298a6298a6298a62c4a6298a628cb02bca1284a1288a5294a1284a1288a2294a5284a1284a22880f03c0e)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 18)).mpr
    (E19Case5Ordered.W114.verifyStream 3 18 codes114_3_18 (by decide +kernel))

private def codes114_24_0 : List (Nat × Nat) := [
  (22,0x7a98e4e88320c5fa84587b98e4e93a4a93a4e8f446c8320c5f17c58)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_24_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 24, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 24 0 codes114_24_0 (by decide +kernel))

private def codes134_18_0 : List (Nat × Nat) := [
  (8,0x5a00291571002c29)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked134_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 18, 0)).mpr
    (E19Case5Ordered.W134.verifyStream 18 0 codes134_18_0 (by decide +kernel))

private def codes124_6_34 : List (Nat × Nat) := [
  (3,0x5b16c5b)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 34)).mpr
    (E19Case5Ordered.W124.verifyStream 6 34 codes124_6_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_12_0
  · exact checked114_3_5
  · exact checked124_6_17
  · exact checked114_3_18
  · exact checked114_24_0
  · exact checked134_18_0
  · exact checked124_6_34

end E19Case5Combined2

namespace E19Case5Combined3

/-! Check one small group of Case 5 profiles. -/

private def codes114_6_6 : List (Nat × Nat) := [
  (64,0x338390c82e0c8320bc2e0c8320c8310c4380c4310c4310e0370c4310cc340d4310c4380c4310cc310c4310c8370c4310cc360c4320d0350d0310c4320c4310cc310c8310b82e0bc2e0b8300b82f0b82d),
  (64,0x33ccf348cf33ccf33ccf33cd133ccf348cf344cf338ce338ce354d5354d334cd533ccf344d333ccf33cd1344cf33cd134ccf33cd2348cf33ccf33cd4344d433ccf344d333ccf348d233cd1340cf338ce),
  (64,0x5457a5e97a5e9515455134d5133ccf344cf33ccf33ccf33ccf344cf33cd233ccf33ccf5414f33ce333ccf344cf33cd233cd133cce338ce338d5354d5354d3354cf33cd133ccf33d43340cf344cf33cd1),
  (64,0x6fdbe6f9bf6f9be6f9be6f9bf6f9be701be6f9be6f9be6f9bf6f9be701be6fdbe6f5bd6f55154551545515ed515695a5ed5a5695a5695a5ed5a5697c569515457f5f9515457d545515ed515457c5457b),
  (64,0x97dc0702469457c91a46918cf33ccf33ccf8ccce338d3338cf33cd133ccf33ccf33ccf33cd133ccf348cf33ccf33d508c8cf38ccf33cd133ccf348cf344cf338ce338ce0c8380cc320cc32705bd6fdbf),
  (64,0xc6b1ac6b1bc6951c095154551546e0b815154551354d5354d5356dc356e0b82dcb82e0b82e0b82dcb82e0b76e0354d5b7cf1354d5b78d5356dc354d5b74d5b70d5350d4350d4a328ca368ca368c97dc0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 6)).mpr
    (E19Case5Ordered.W114.verifyStream 6 6 codes114_6_6 (by decide +kernel))

private def codes124_12_0 : List (Nat × Nat) := [
  (64,0x4390d430921405a168ba2e8b924892160582e0b824c922485a16056240561689124450140501404f24892140501685a2489225092248581605825493250932489216858240561689124050140501404f),
  (64,0x2e4b924cb82e093245982e4b92e0b82409324c912459765d9765997659615a1615610e4e90d4350e4350e43512449124390e45515451134390e449124450e4390e441104390e4350f4350f4350f4390e),
  (54,0x16a3e1608f16056140501405013c5013d118ad118aa0e248501685a83e0f83892248581620d8360c24892168581585616850140501405013d0e43d106ed992e8ba2e598)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 12, 0)).mpr
    (E19Case5Ordered.W124.verifyStream 12 0 codes124_12_0 (by decide +kernel))

private def codes114_6_17 : List (Nat × Nat) := [
  (64,0x374db388e1384e1360df378de374df36cdd36cea39ce2384e1388e1384e0360e9378d8360e837cde378dd37cdb37cdf374dd374df36cdb360d71044111c460f83a100400f8400fc3f0fc3e0fc3f0fc3f),
  (63,0x2e8384e1384d8378de35ae910441110e2388e7380dd37cdf374dd37cdb374db8283a10040101c771dc771dc5719c6719c5719c6719c660154551806115b56d8456ce2384e1384d837cde378dd37cdb)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 17)).mpr
    (E19Case5Ordered.W114.verifyStream 6 17 codes114_6_17 (by decide +kernel))

private def codes114_6_18 : List (Nat × Nat) := [
  (64,0xb94de378de39ce73b0eb3ace8741d0725c972554551856158555154378de378e83bce739ce7378ed378de378ef39ce73c0ef39ce73b8e73b4de378ec378de378eb3ac390e44a128490c431124310c448),
  (1,0x2e5)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 18)).mpr
    (E19Case5Ordered.W114.verifyStream 6 18 codes114_6_18 (by decide +kernel))

private def codes124_6_33 : List (Nat × Nat) := [
  (21,0x2218853516c5b2a45a585643c5353d0f13c45b16ca91685b16c50)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 33)).mpr
    (E19Case5Ordered.W124.verifyStream 6 33 codes124_6_33 (by decide +kernel))

private def codes114_6_36 : List (Nat × Nat) := [
  (5,0x28c130320b832)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 36)).mpr
    (E19Case5Ordered.W114.verifyStream 6 36 codes114_6_36 (by decide +kernel))

private theorem checked : E19Case5Combined0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_6_6
  · exact checked124_12_0
  · exact checked114_6_17
  · exact checked114_6_18
  · exact checked124_6_33
  · exact checked114_6_36

end E19Case5Combined3

namespace E19Case5Combined4

/-! Check one small group of Case 5 profiles. -/

private def codes114_6_12 : List (Nat × Nat) := [
  (64,0x358cf37cd1344e5344cf33cd8360cf348d233ccf104410b8320c84110445104410c8440c4310e0440c4310c4310e0420c4310cc4010034100400d4310c438110310cc430c4310c8420c4310cc3c0c432),
  (64,0x569525495756956555575455138951544d8360d833d5733cdf344d1344df558cf33cd8360cf348d233d5533ce2354d5360d8360cf358cf37cd1344d133ccf360d833cd2348cf33ce2354d5360d8360cf),
  (64,0x37e3433ccf344d333cd2348cf8d4cf828320b83210040108401004010040100320cdbd6f5bf6fdcf731be731be735cd739cd6f9be6fdcc6f9c872dbe6f97a5e97d545515ed8355d5255d576095254952),
  (64,0xb82e7b9ee3b9ee0b80d8362e0b9ae6358d53544110441106931104411293a4e9311293a543c73dcc73265995cc9957a9195755d82559575595733cd137ccf33ce2388e234cd334ccf340cf37cd1344d1),
  (31,0x324c9323735cd735cd5f551c0d525495236951360d854ae754ae0ba0da368d5354d8360d8360d6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 12)).mpr
    (E19Case5Ordered.W114.verifyStream 6 12 codes114_6_12 (by decide +kernel))

private def codes134_6_0 : List (Nat × Nat) := [
  (64,0x292975762a2a752a29732c2a742973297171722872717171712c2c2c29292c292b2929292b2c2c29292b292a292b2b29292b2b2b2b2b2b292a292b2c2b2a2928),
  (64,0x74a8a7a78a712b75757471712b722b2b2b8d2b8a757575748a73738c7574748b748a737371712c79292971717877712c292975762a2a752a297371712b2b2b2c),
  (64,0x78b8c62a29297878b8b72ab72a282828b82978b8292aba787978b978b778b9b829292a2a29b4b7b62a2ab52ab429b42928288aab2b75a974728d2baa75a97473),
  (20,0xd1b5b5b479b779d3b7d2b7d2d1d0cfcecdccb829)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked134_6_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (134, 6, 0)).mpr
    (E19Case5Ordered.W134.verifyStream 6 0 codes134_6_0 (by decide +kernel))

private def codes114_18_0 : List (Nat × Nat) := [
  (64,0x25c9725c9725c9725c994aca6298a6298d8284a6298a6298d8284a1284a6298a6298a3498a1284de284030c8030c8320f43d00c0b02c6f0e86802c0b02c0b1bc4502c0b1bc311a0310c4681a03103c0f),
  (64,0x9f43d1ac6f104417a5cf7318b62ca128ce2388a3284a102c0b0e86802c0b02c401a1c771dc771dee7b9e9731e963d8e6398b62d8b298a6298a6284a125c9725c97298a6298a6298a1284a1298a125c97),
  (13,0x1cac733d638d8498f2384e1361263627d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 18, 0)).mpr
    (E19Case5Ordered.W114.verifyStream 18 0 codes114_18_0 (by decide +kernel))

private def codes114_6_20 : List (Nat × Nat) := [
  (64,0x745cf731cc7318761d8760d8360d83618e2388e2360d8360d837ce2388da388e2360d8360d8358df388e2388d8360d8360df104410e43912c411044510441114440c431108440c4310c431108420c431),
  (24,0x36ae8368d8360d8360d610444388e238a368da368d8df82840101d2749cf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 20)).mpr
    (E19Case5Ordered.W114.verifyStream 6 20 codes114_6_20 (by decide +kernel))

private def codes124_6_20 : List (Nat × Nat) := [
  (35,0xeb7edfb7edf97e445114456bc4a1284a11c4711c4761d5f3aceb3acf33ac4a128b41284a11c4711c4711445)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked124_6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (124, 6, 20)).mpr
    (E19Case5Ordered.W124.verifyStream 6 20 codes124_6_20 (by decide +kernel))

private def codes114_3_34 : List (Nat × Nat) := [
  (13,0x9966d6525c9725c9725c9725c9725c0a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_3_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 3, 34)).mpr
    (E19Case5Ordered.W114.verifyStream 3 34 codes114_3_34 (by decide +kernel))

private def codes114_6_34 : List (Nat × Nat) := [
  (7,0xf25e8ce3c83d0c832)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked114_6_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.certificate_spec (114, 6, 34)).mpr
    (E19Case5Ordered.W114.verifyStream 6 34 codes114_6_34 (by decide +kernel))

private theorem checked : E19Case5Combined0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked114_6_12
  · exact checked134_6_0
  · exact checked114_18_0
  · exact checked114_6_20
  · exact checked124_6_20
  · exact checked114_3_34
  · exact checked114_6_34

end E19Case5Combined4

private theorem E19Case5Combined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := E19Case5Combined0.main E19Case5Combined1.checked E19Case5Combined2.checked E19Case5Combined3.checked E19Case5Combined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := E19Case5Combined0.checked
