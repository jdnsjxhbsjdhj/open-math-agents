import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5ThirdFallback40

private noncomputable def Need : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(25, 6, 12)], Need key

private def H2 : Prop := ∀ key ∈ [(35, 3, 3)], Need key

private def H3 : Prop := ∀ key ∈ [(35, 10, 0), (25, 6, 24)], Need key

private def H4 : Prop := ∀ key ∈ [(35, 5, 9), (25, 5, 17), (25, 20, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (25, 6, 12) (by decide)
  · exact h2 (35, 3, 3) (by decide)
  · exact h3 (35, 10, 0) (by decide)
  · exact h4 (35, 5, 9) (by decide)
  · exact h4 (25, 5, 17) (by decide)
  · exact h3 (25, 6, 24) (by decide)
  · exact h4 (25, 20, 0) (by decide)

end E19Case5ThirdFallback40

namespace E19Case5ThirdFallback41

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes25_6_12 : List (Nat × Nat) := [
  (64,0x11a24c4787b1182044088111622c3d87b0f61ec3d07a2d62583d07a0f41ec3d87a2d42483d9691382704e09c102204468811022343d87b11022044088130260538a71262204408110c2183d88612624c4087b0f61e83d07a),
  (64,0x102204468811022344687b0f62044088b1162044088b1161ec3d87b0f6220440841085b4468881102344689813029c538931265b0b609311a220440811022884088111a234430860f61ec430931261ec3d89311824c4988d),
  (64,0x3d07dcf69ed3c27b4f51ed3c2784f51ea3c2794f69e53da7b4f29ed3da7b4f09ed3d47b4ee9f23c0774ee9dd3be77cee9dd3c677cef9df3ba77cef9dd3ba78cef1dd3c2784ee9dd3ba270b789c1385bcb796e1382704d89b),
  (64,0x3d07dd22a453da794f69ed3da914ee9dd3c677d22a453ba774f41f748a914f69ed3ca7b5251ed3da914ee9dd3c677d22a4548a774ee9e83ee915229ed3ca7b5251ed3da914ee9dd3c677d22a4548a774ee9e73d07a0f41f7),
  (64,0x4c698d542a84c298530a6b4bc97935a5e4c298535a614dc9b9332ac4cc9b930a5f4c698530a6b4bc9853726648a914f6a5e3da7b52f9f83be77cf6a453ba775331df48a915331de3ba775229dd48a9792fa5f3be774efa66),
  (64,0x10c24c4987b0f624c460931262344689311e1ec460811022044588b0f61ec3d87b0f41e8b58960f41e8b50920f41e83d87b0f45a84907b2d25a5acb48690fa9a93527d2d49a9348696d39ab356696d2da5b55690d49a5b56),
  (64,0x3bc778ee9dd48a7744088111a2044088d11a1ec3d88110222c4588110222c4587b0f61ec3d8881102104216d11a2204408d11a2604c0a714e260498932d85b04989311823447888110204408a21022044688d10c2183d87b),
  (64,0x4be97d3aa5f3be774eea663be91522a663bc774eea453bc77522a453da794f69ed48c7e0ef9df3da914ee9dd3c677d22a453c6778ee9dd48a77522a453da794f6a4a3da919231df3be77cf6a453ba774f19df48a915229e3),
  (64,0x10222c4587b0f61ec3d87a0f45ac4b07a0f41e83d87b0f45a84907b0f65a5a43ea6a4d49f4b52696d59a9348696d39ab356696d2dab355696d55a7c034c29852f25e4d69792fa6e4c298535a614dc9b9332ac4cc9b930a5f),
  (64,0x1362044088d1022044688d0f61ec4088111622c4088111622c3d87b0f61ec44088108210b688d1102204688d13029c538932d85b04988d110220408811442044088d11a2183d87b1261ec3d89311a2343d88110222c45881),
  (64,0x3d07dd22a4548a7b4f69e53da7b4f69e148a914ee9dd3be915229dd48a774f41f73d07dcfba4548a915251ed3ca7b5251ed3da78522a4548a774ee9df48a915229dd48a7744e09c2de5bcb7173138270b796f2dc2704e09b),
  (64,0xf41e9acb59690d21a43ea6a4d49f4b526a4d49a4348696d39ab34b696d2df54124c698d542a84c29852f26b4bc98535a614c29852fa4548a7b52f1ed3da97cef9ed4c2915229dd3ba77d22a453ba91522a453ba774f41f7),
  (59,0xfa634b4b8d2d2e3426a4d69ad2fa6e3be91522c4a4947b1252463bf1292524548a918fc1df48a91522a4548a915229de1082104208411a1ec3d888110222138a7110220444270f624c4b0960f61ec3d07a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 12)).mpr
    (E19Case5Ordered.W025.verifyStream 6 12 codes25_6_12 (by decide +kernel))

private theorem checked : E19Case5ThirdFallback40.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked25_6_12

end E19Case5ThirdFallback41

namespace E19Case5ThirdFallback42

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_3_3 : List (Nat × Nat) := [
  (64,0x136db6020136c02db6d80804db00b69b6db6e009b60100b71b6dc00b71b6db6e009b6db00805b6dc6c36c02da6c361b0d96cb61b0d80301408040180c0403008000401000000000),
  (64,0x18140a030036000d86db6db8026db6c02016db71b0db00b79b8dc6f00804db6d80804db0080404016db6db8026d80402dc6c36db6dc0136c02016e378020000371b8dd6e36db602),
  (64,0x6e00db806033700c06110880c0611089b6db02815b6db6db6c04026db6c02db6d8140adb6d8040204020140a0411b7db6db6e009b6db00805b6dc6db6c0a056db6c02016db71b003),
  (64,0x815be020080c0c066e01844061136db60502b6db6db01009b6db00b6db60502b6c0204020140adf6db6db8026db6c02016db71b60500b71bcdc01009b6db01008020200b6db801),
  (64,0x28180c22110880ae0720540c06720180c22110180c221108c460502814080411b8c080411810080502815c4de6f385bce0700844221700840c061108844050136db60502b6db601),
  (64,0x6c00c060501b6000d86e009b6db6db6c04db00b71b0006e36db6020136db6db6db6db6db0136c02dc6db71b60100b6db8d86db6db0db6c361b0030180dcce773395ca06030884422),
  (64,0x281408df6fb6db6dc0136db60100b6db8db02b6c02016db71bcdc01009b6db01009b6010080802db6e36c02016e00db8060336db6056db6db6db02011b6db6db6c0adb6d805b6dc),
  (64,0x3015c815030180c23118140a0511810080402379c021108180c2211015b6db02b6db60102b7c0401018180c061101844db6d8140adb6db6db6026db6db6db02815b6db008040804),
  (64,0x181406d800361b8026db6db6db0136c02dc6c001b8dc6e36db6020136db6db6db6c04db00b71b6db6e009b6016e369b6db6c36db0d96c37004016e005b8dc00b700c06110884405),
  (64,0x2815bedb6db7004db6d80402db6e36db60502b6c02dc6f371b8de01009b6db01008020200b6db6dc01005b8036e0180cdb6d815b6db6db6c08046db6db6db02b6db6016db71b003),
  (64,0x110880a0602b902a060301846050281408046f38042060308844056db6c0adb6d8040adf0100406dc030180c06110880c0611089b6db02815b6db6d809b6db6db6c0a056d8040804),
  (26,0x1b80200b7002dc6e005b8dc01005b8016e37002dc0180c06e6728180c22)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 3, 3)).mpr
    (E19Case5Ordered.W035.verifyStream 3 3 codes35_3_3 (by decide +kernel))

private theorem checked : E19Case5ThirdFallback40.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact checked35_3_3

end E19Case5ThirdFallback42

namespace E19Case5ThirdFallback43

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_10_0 : List (Nat × Nat) := [
  (64,0x5eaf58abf622cd68b359b0d86c361af566b361b0d86c25aad57cbe5eb057abd602fd72b95caf57abf5eaf57cbd5e99178b8322ed72b95cae8c8b95c1916eb65aad4c864322d166b2),
  (64,0x97192773b59cb258b459cb2592c99ccd68b459cb2593a9d2ca733399cce592c594e6592c592d258b2962ca66b559acd66bd6131d7cb55f2f57ac65eaf58cc65a2cd84b559acd7ac6),
  (64,0x59cb2592c99cce66c25aacd66b5964b16931964b258c562af57d33972f6632e9730d86c399cce672e972f6632c963166731964b16ab5974c57b31974ba5cbd97192646498cba5d2e),
  (64,0x99cce66b45a2ce592c9d4e9653999cce6748594b258b2594e6592ca42ca8eb496519652c594b288b2a2aca6733a251166b55aaf97cb55acba63319dacd66b39dacd673c964b258b4),
  (64,0x963157abe972f6632e9730d86c399cce5d2e5ecc6592c62cce632c964ba62bd98cba5d2e5c4ca652e972f65c6499192632e974b96eb6324b8c864324b258b459cb2592c9d4e96533),
  (64,0x964ea753999cce672c964e6592c5a552592c962caa92c964b1653399cce67319630e58c599cce632e994ca5cb63219258b299ac964b2974b258b459cb258c399cce672c962d2632c),
  (64,0x964b17d2e98cba5d31964b16abe5f2d56b2e98cc65cbd98cba5d2e5ecc65d2e971926531974ba5d2e5a99276b359ace76b359cf2592c962d1672c964b2673399ad16733962d1672c),
  (64,0xc05fe597e99cce597e96516fb7c5f4c5672c5f4b266be98cba5d32972d4c8b3964ce672c962cd6ab55f2d56b2e9dacd673b59ace792c962ce592c99ccd84be5f2d566b35acb25931),
  (12,0x98cb2593398cba652e994bb0180)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_10_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 10, 0)).mpr
    (E19Case5Ordered.W035.verifyStream 10 0 codes35_10_0 (by decide +kernel))

private def codes25_6_24 : List (Nat × Nat) := [
  (64,0x56698d31ab3566985309f43f67d0fa1f73ee7a8fd9f43e87dcfb9ea3d47f8fe9fb3e87d0fa1fb3e87d0f69ed3f87b4f689d1282504e8941282504588b13a2744a09c1282744e8941382504d89b1602c04588b1602c04588b),
  (29,0x8b116d21599f43f67d0fa1f73ee7a84e8941282744a09412822c459ea11622da43596b2d21a434c)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_6_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 6, 24)).mpr
    (E19Case5Ordered.W025.verifyStream 6 24 codes25_6_24 (by decide +kernel))

private theorem checked : E19Case5ThirdFallback40.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact checked35_10_0
  · exact checked25_6_24

end E19Case5ThirdFallback43

namespace E19Case5ThirdFallback44

/-! Verify one set of Case 5 outside-mask pairs. -/

private def codes35_5_9 : List (Nat × Nat) := [
  (64,0x158c45244188a45631180a8862a150c09030161208e2b158b85a2d169185a2d148a8862a15114542a150a45443150a45629149105244148c05430148a8862a148ac582b148a45229),
  (64,0x168b48c331510c542a150cc542a198cc6633220cc5e2f178b85e2e188a49431189246229188c45231188a46231188c06030178bc5a2d238bc5e47178c45443188a48a2a150a88a43),
  (64,0x838bc5f14188be0e31158a898341a0d096341a0d06834178bc5a2d178bc8e2f1791c5a2f188a88631188bc5e2f178c46631188bc5e2d178bc5e311510c6233151146432168b45a2d),
  (64,0x150c46714188c45e2f8a450622a188aa2a3114c1c622a838bc5f14188be0e31158a8683423c52282f17c522831150c45515188ce1114188c45e2f8a450622a188aa2a3114c1c622a),
  (64,0x1541e2907158d06914178be2831150c62831188bc5f148a0c45431154546229838c45507178be283117c1c622b15452282a8ac22283118c505515838aa0f14838ae282f17c506231),
  (28,0x8a4522b158a5aa0b148ac560f1583c520f6923c52282a8ac5062318a0aa2b07)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked35_5_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (35, 5, 9)).mpr
    (E19Case5Ordered.W035.verifyStream 5 9 codes35_5_9 (by decide +kernel))

private def codes25_5_17 : List (Nat × Nat) := [
  (64,0x3566d0d59ab3646ecdd9d23a2750e91bb3646ace99ab3566acd59b23766c8dd1ba3746c8dd1ba3646acda1ab3566d0d59ab368748e89ba36c6e8dd1ba374740da1b4368724da1c93686d0ac0740e81ccab8640e815839872),
  (64,0x37490cdd1ab3686a0dd1ba48690cdb1ba3746e8d59ab3926d0da1a83746e921a4336c6e8dd1ba3566ace49b4368758d41aa3546a0d51a83746e8dd1a83546e8d41ba3746e8dd1b23766c8dd9b636c754db1b23766d8d91b2),
  (64,0x4866e8d41ba37490d219ba3746e8ac0740e8ce19c33566c9855a1ab36890cdd1ab36890d219b63746e8dd1ab356724da1b40e81d0399577b2ce19c33566cce59c33766ccd55fa61568a3930a8f4c26e8d59b44c26e8d5a65),
  (9,0x243486f659c33857e984dd1ba)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_5_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 5, 17)).mpr
    (E19Case5Ordered.W025.verifyStream 5 17 codes25_5_17 (by decide +kernel))

private def codes25_20_0 : List (Nat × Nat) := [
  (55,0x6e8dd0941282502d85b13648c3506a0d4d21a42a554a6e8dd1ba374714e41c838a720e41ba3d47a8e41c83747a8ee0940b62504a06a0b616c3b85b0b626c9186a0d416c4a05b12848c3506a)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked25_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1.certificate_spec (25, 20, 0)).mpr
    (E19Case5Ordered.W025.verifyStream 20 0 codes25_20_0 (by decide +kernel))

private theorem checked : E19Case5ThirdFallback40.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact checked35_5_9
  · exact checked25_5_17
  · exact checked25_20_0

end E19Case5ThirdFallback44

private theorem E19Case5ThirdFallback40.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := E19Case5ThirdFallback40.main E19Case5ThirdFallback41.checked E19Case5ThirdFallback42.checked E19Case5ThirdFallback43.checked E19Case5ThirdFallback44.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := E19Case5ThirdFallback40.checked
