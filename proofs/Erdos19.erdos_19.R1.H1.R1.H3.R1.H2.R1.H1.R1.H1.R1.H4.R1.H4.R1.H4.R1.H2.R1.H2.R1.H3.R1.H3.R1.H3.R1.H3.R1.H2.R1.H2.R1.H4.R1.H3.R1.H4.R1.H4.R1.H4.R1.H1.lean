import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1

namespace E19Case5SevenGroup0

private noncomputable def C : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(5, 6)], C k

private def H2 : Prop := ∀ k ∈ [(5, 10), (6, 17), (9, 18), (6, 20), (3, 40), (5, 3), (5, 33), (5, 36), (5, 48), (6, 5), (6, 33), (6, 36), (6, 48), (9, 5), (9, 24), (9, 34), (9, 40), (17, 0), (20, 0), (33, 0), (36, 0), (48, 0)], C k

private def H3 : Prop := ∀ k ∈ [(5, 9), (5, 12)], C k

private def H4 : Prop := ∀ k ∈ [(3, 10), (9, 12), (9, 17), (5, 18)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,10)).mp (h4 (3,10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,40)).mp (h2 (3,40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,3)).mp (h2 (5,3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,6)).mp (h1 (5,6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,9)).mp (h3 (5,9) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,10)).mp (h2 (5,10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,12)).mp (h3 (5,12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,18)).mp (h4 (5,18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,33)).mp (h2 (5,33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,36)).mp (h2 (5,36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,48)).mp (h2 (5,48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,5)).mp (h2 (6,5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,17)).mp (h2 (6,17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,20)).mp (h2 (6,20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,33)).mp (h2 (6,33) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,36)).mp (h2 (6,36) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,48)).mp (h2 (6,48) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,5)).mp (h2 (9,5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,12)).mp (h4 (9,12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,17)).mp (h4 (9,17) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,18)).mp (h2 (9,18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,24)).mp (h2 (9,24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,34)).mp (h2 (9,34) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,40)).mp (h2 (9,40) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (17,0)).mp (h2 (17,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (20,0)).mp (h2 (20,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (33,0)).mp (h2 (33,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (36,0)).mp (h2 (36,0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (48,0)).mp (h2 (48,0) (by decide))

end E19Case5SevenGroup0

namespace E19Case5SevenGroup1

/-! Check every third-mask certificate of this seven-outside subgroup. -/


private def data6 : List (Nat × Nat) := [
  (64,0x6528d477251b198cc651ac5b4a351ac562a3b928d4aa36228d4aa556ab158c86431d4aa4622a54aa5523198aa652b1146a55228d46a35328d46a351a954aa451a8d46a351a8d46a3),
  (64,0x52a9148ed52b7548a45229162b16331194ca65319a17368342e8d0653298cd06532974a558a8da172522d546ca6336948a45229162b151a8d94a365319a1736834146a36532946a3),
  (64,0x51b4146a35ba9548a45233146a3532998ccf532994cca51a8d4ca3b92dd4cc65229198a36828d46ca51dc960b751a8d94a3b92b56ab55aad54aa45229148b158ac54aa552ac562b1),
  (64,0x532994aa56c2b2d2a5565e158acba3114ca6bb3414ca652a9548a46633148a46631988a6533199ea65329994a45233194d0bb34194babba959aa55628d46a651dd9a0a65328d4775),
  (64,0x653298ca551af96ab55aae548a4522c562a56c2954aac58ac562a46637548a4522c58cc4653298cd0bab41a0ca6334194babba9562a3535c97ebe5faf97eb95ca9148cc5229198a4),
  (64,0xbab5db0c1662b198cc662b198d76f35daed66bb5dbccc64331aed76b3797eb55aafd48a4522c562a552a9562b152a9148a4523b548a56ea9148b16331194ca63342e6d0ba34194ca),
  (64,0x6436990b158af97cad5aad572b95aad572cc5633162cc562c562da642b158da562c562b1563317ebe5faf97eb95cb3158cc662b198ac6f379b4c86c2b2d2da565e158ac6bb65aed7),
  (64,0x51b2946a351b2946a3b928d8cc6cc65d8cc651ac547726d28d46b158a8ee4a3b928d46a352a956ab55aae56ab55cafd62b158afd7ead5aad6d8b55adad7ebf6d32162b16d32162b1),
  (64,0x5231954ca653294ac46229188ca6ea9148c66232994ca5d341a1996832974c66832994ba52a8d54d06828da0a3b928ee4a451b298ca36528ee4c66d29148a351b2946ca51b41a199),
  (64,0x51dd546d051dc946a351add6ece5ba9548a45233146a35329946c667a994ca6cd339957251a8d4ca3b92dd4cb7672dd8d725229198a36828d46ca51dc960b751a8d94a3b95c94aa4),
  (64,0x6329ae4a45233148a4662914ca652a9558ac565d188a6532e9a19952a9548a4523318cc45329b36cf5366d48a466329a17668329757752b354aac51a8d4ca351dd9a0a6536659ca3),
  (64,0xb928d48a4522c562a6532954aac58ac56374622994ca66829998a667a99baa45229162c66232994ba63342ead0686672ecabbb19a0ca5d5dd4ab151a9aeca651b4146a651dc94772),
  (64,0x6bb59bca45229162b1653294aa558ac588c46829548a476a914ac66232994ca67b1988ca6ea9148b16331194ca5d319a173686672f746832994ca5d5dd74ca63296e8d051b4146a3),
  (64,0x51dc946a551a954ab158ac590da642c562de6f32154ac662b162b16caa990ac58b5daecc5633198ac662b1bcde6d32158ac5635db2d76bb6182ac662b198d76f35daed76632198d7),
  (64,0x58b1194ca652954aa558ac562a351ed946d052a9148ed5aa8d46ca6536990a45229148b158a8d46ca51b29a0d051b2946a36528d46c6cc5b18cc66328d46b158b6946a358ac54772),
  (64,0x67a994ca66528d46a651dc96eb7532994cc66529148cc51b4146a36528ee4b05ba8d46ca51dcae4a956ab56ab55aad54aa55229148a458ac562a552ac54aa452b75baa45229148b1),
  (64,0x53299a0a552a9148a4663114ca667a9948a466329a0d0652954acd565a54aacbc2b158a351a994776682994ca351dd546d051a8d6eb7532994aa55229198cc5229198a351a994cc6),
  (64,0x58ac548cc6eb7548a4662c548a458b1194ca685d5a0d06534194a566a954aac58ac562a351a9946a6b929198a65fba59abf74ae57eb95ca9148cc5229198a4532994aa5562b158c4),
  (64,0x52a9548a452291daa452b75baa4526dd48a458ac562c465329a1736834194ca653294aa552ac562a351ed946be5f2b56ab55cae56ab55ca9148cc58a9148b158a954aac5629558b1),
  (64,0x58b215abe56ad56ab55cab158b158b2158b15fba59abf74ae57eb95cab198ac662b190ac562b182ac5633190cc5fafd5ab55adb16ab5b5afd7ea4522c562a4522c562a552a9562b1),
  (52,0x52299bac451a914cdd6272146a3e472148a351a9946a351add6f725228d46a351a8d47725aad56ab95aad572bf58ac562ad5fab56ab55fb2190b1)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,6)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 6 data6 (by decide +kernel))


private def data9 : List (Nat × Nat) := [
  (64,0x5228d46a651a9996cf5329946a36528d94a351a9946a365a8d6ea66728d4aa566b3548a4522914ccb6232964ac51a8d48a46629146a651a8d94a351b2d46a65ba8d46ca51a8d92a3),
  (64,0x5229162b158b51a6a6532954aac68b114ca552a9148a45229148a468b114ca65333d96c46532948a458b2996d065349a2a552ac546a35328da0a351a8da0a351add4aa45229148cc),
  (64,0x653255aad5aad56ad5662b162b156b21b6ad56ad56ada642b198ac58ac554d955321aed860ab158d76bb5d9aac5635dacad5229162a55234588ca622a55aad5aad56ad552a9548a4),
  (64,0x5329aecd05329948a4663314ccb67a994cb16832996a57729562a35328de4d05329946a3bab4146a35ba9198a665b3d4ca65332d6ea6675e558cc5332996ac51a8d98a66532d4cb7),
  (64,0x6bb59af7956331aede56ad56ad55229162b152a9562b152a9148a476a91a2c46532996cf65b3d96c46532962ca68a9546a356b356ad55229198b1532954ad8563894aac58ac5a2c4),
  (64,0x51a8d98a66532d4cb76532592b55adb5aab156ab56ab5b6ad56ad56ab6990b158b6990b158ab59ab55adb5aacc5633162d96d321b0ac7136958b158b5db2d76bdd5aecc56331997a),
  (64,0x5229198cc5332d9ea65367196b16832996a57729562a351a9946a3793414ca67933946a3bab4146c951a8d6eb7672dd48cc5332d9ea6533c996a665add4cb76733958cc5332996ac),
  (64,0x52a9562b1623414aa452291daa468b1194ca5932d9ecb67e7196cb6232994b265ac594d152a8da0a351a8d92a35229198b1532954ad8563894aac58ac5a2c4532996576682994cd2),
  (64,0x65b3d4ca65332d6eb7532999d79563314cca5628d46cc5332996a65bb2992c958b6990b158b7990aa662b198b16cb6990ac562c5aed96bb5d58ccbd35daeac6635dbca4522c562ca),
  (64,0x6aa9148cc58a994aa56c2b1c4a5562c562c453299a0a65329148cc662999ea6532c5a0ca52a95dcac7129558b158a8d46a651bc9a0a65328d47756828d46b75ba994ca45233198a6),
  (64,0x5633162c8562b162ac665e558cc56ab56ab5b6ad56ad56aa9148b158a954ab158a954aa4525f948a476a9188ca6533d96cf6232994b1652954ab158a8d479d51ab55acd66ad56b6d),
  (64,0x51b41e4a351b4146a351add6ea65badf92a4523b54cf267a99e4a6672dd6ea6532dd9ccee4ab146a35829994c9532dd94c964ad56b6d6aac55aad5aad5aac858ac590ad56b356ad5),
  (40,0x58f2958c15229162ca6eb7548c465311dca351a8d48a458a99badd563114ca45333f91c8563b958b151a8d4ca3)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,9)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 9 data9 (by decide +kernel))


private def data10 : List (Nat × Nat) := [
  (64,0x6bb5984d76b2fd48a4522c54aa46eb7188ca682f96ab55aaf948a4522c562b152ab148a4522b1baa45229162dc6232994ca6832da0ca6532da0ca5d2e94ab151a999ca45628d4ccb),
  (64,0x562c562a458b2996d065b4194cb52ac546a6672fd5ab55aad57ebf58b3158b158ab584c25f2b56ab55633158b158b2158df5fae5b4c85633158ac5631dbcde6435db0c1562b1aed7),
  (64,0x6d2b1ceac6bb65aed7bab5d98ac66331bcd76b35d98d76f2fd6ab55fa9148b158a954aa558ac548a4523b54add5229162dc6232994cb6832da0cb6832994ca5d29546b55cac5b0a5),
  (64,0x5328d4ca3673396ab55cae562b55fab56ab5b6ad56b6b5fac5b4c258ac5b4c258ac5b4c258ac57cb55aae572cc58b6158e758b6958b158b317ebe5f2e598ac66331bcda6436158e7),
  (64,0x67b2d94dd5229162dc6232994ba65b4196d06932d96d06532974cb652e94b9d6828da0a351b2546b16c29558b158a994d76682994ca65329162ca65b4196d06932d94cb52ac54cf2),
  (64,0x5533162ac6d2b162b16cb5daed7662b198cc6f36990ac6d2b1ceac6bb65aed76bb3158cc66379aed66bb31aede5229162b1652954aa558ac588c46834148a4523b54aca6532d9ecb),
  (64,0x65329a0cb6834194ca652954aa558ac546a3cea8d7cb55aae572cc58b6158e758a9558b158b3148a4662c594d065b4194ee52ab162b151a8d4ca6672c562da612c562de6130962aa),
  (64,0x562b162b15fba59abe5cae572ac6633190ac5639d58ac6633198b55fab56ab5b6ad56b6b5fac548a458ac54aa558ac54aa558ac548a4b7bb548a476a95badd52292dea4522c562c4),
  (64,0x58b2948ca6eb7548c465341dca3cea8d46a358ab14ca465341dcac58a994cd051a8d4ca3672dd4cce5cad56ab95cac56abf56ad56ab5b5afd62c258ac584c258b356ab55cae598b1),
  (6,0x163ca5630548a4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,10)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 10 data10 (by decide +kernel))


private def data12 : List (Nat × Nat) := [
  (64,0x6d2b162b1662b198cc662b198ac5faf97ebf662b198ac6d2b2f0ac6c30598ac6633158cc5635dbcd76bb59aed66f37960de5aac562a45229148d16832994b558ac558ac60ab182d7),
  (64,0x6bb5dacd76b379bcb06f2c562a45229194ca67b3da2c46532994a465341a2d065329759e5d28d6ab55cafd62b55aad5aabf58ac562b15aaf96ab55aae57cb1662b162b16d2b162b1),
  (64,0x523b548a4523b548a4522c562d06532962b158ac562b1662b162b1552b1b4ac58ac5aed76bab198ac662b2f4d76bb5d98ac662b1bcda565e158d76bb6182cc5633198ac662b1aede),
  (64,0x5fac56ab55ab557eb158ac56abe56ad56ab95aad572be58ab162b1562b162b1562b198ac5fba57cb95cafd72b95fab198ac565e158c15633158cc562c16ab55ab557eb158ac562a4),
  (8,0x58ab158c15cad56ab9)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,12)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 12 data12 (by decide +kernel))

private def data17 : List (Nat × Nat) := [
  (64,0x79b89c4e079b81c0f371381c4f4725b5aae26db85e8e4b6b6dc8d56ab82fce0705f5c0db70df2f6f4725b5aaf371389c0f371381c4e079b89c57970389cae17238dc4db70b81c0e0),
  (17,0xe4b6b55c2e472355c37b72356f2e2705f9c0e0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,17)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 17 data17 (by decide +kernel))

private def data18 : List (Nat × Nat) := [
  (59,0x2e572b974dc1d2bf5cae5cec2b7b0984e76130972be5cae572e7b82fdd371b85b57ee9b5afedec2b7b0984c2b7309ccbe5cae572e773b0984e7612fdd2b97439dccc2)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,18)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 18 data18 (by decide +kernel))

private def data20 : List (Nat × Nat) := [
  (19,0x2e572bf7238dc0b95fae572bf71b917ee46aafdc0e0)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,20)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 20 data20 (by decide +kernel))

private def data24 : List (Nat × Nat) := [
  (5,0xb95cafd72bf)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,24)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 24 data24 (by decide +kernel))

private def data3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,3)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 3 data3 (by decide +kernel))

private def data5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,5)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 5 data5 (by decide +kernel))

private def data33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,33)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 33 data33 (by decide +kernel))

private def data34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,34)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 34 data34 (by decide +kernel))

private def data36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,36)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 36 data36 (by decide +kernel))

private def data40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,40)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 40 data40 (by decide +kernel))

private def data48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private def verified48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,48)).mpr
    (E19Case5Ordered.W027.verifyThird 5 6 48 data48 (by decide +kernel))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem checked : E19Case5SevenGroup0.H1 := by
  intro key hk
  have hkey : key = (5,6) := List.mem_singleton.mp hk
  subst key
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,6)).mpr
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.cover_third 5 6 (by decide)
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,3)).mp verified3
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,5)).mp verified5
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,6)).mp verified6
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,9)).mp verified9
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,10)).mp verified10
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,12)).mp verified12
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,17)).mp verified17
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,18)).mp verified18
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,20)).mp verified20
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,24)).mp verified24
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,33)).mp verified33
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,34)).mp verified34
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,36)).mp verified36
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,40)).mp verified40
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.third_spec (5,6,48)).mp verified48

end E19Case5SevenGroup1

/-! Split the remaining seven-outside Case 5 saturation proofs by mask pair. -/

namespace E19Case5SevenGroup2

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(5, 10)], Need key

private def H2 : Prop := ∀ key ∈ [(6, 17), (3, 40), (5, 36), (6, 33), (9, 5), (9, 40), (33, 0)], Need key

private def H3 : Prop := ∀ key ∈ [(9, 18), (5, 3), (5, 48), (6, 36), (9, 24), (17, 0), (36, 0)], Need key

private def H4 : Prop := ∀ key ∈ [(6, 20), (5, 33), (6, 5), (6, 48), (9, 34), (20, 0), (48, 0)], Need key

private theorem main : H1 → H2 → H3 → H4 → E19Case5SevenGroup0.H2 := by
  intro h1 h2 h3 h4 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (5, 10) (by decide)
  · exact h2 (6, 17) (by decide)
  · exact h3 (9, 18) (by decide)
  · exact h4 (6, 20) (by decide)
  · exact h2 (3, 40) (by decide)
  · exact h3 (5, 3) (by decide)
  · exact h4 (5, 33) (by decide)
  · exact h2 (5, 36) (by decide)
  · exact h3 (5, 48) (by decide)
  · exact h4 (6, 5) (by decide)
  · exact h2 (6, 33) (by decide)
  · exact h3 (6, 36) (by decide)
  · exact h4 (6, 48) (by decide)
  · exact h2 (9, 5) (by decide)
  · exact h3 (9, 24) (by decide)
  · exact h4 (9, 34) (by decide)
  · exact h2 (9, 40) (by decide)
  · exact h3 (17, 0) (by decide)
  · exact h4 (20, 0) (by decide)
  · exact h2 (33, 0) (by decide)
  · exact h3 (36, 0) (by decide)
  · exact h4 (48, 0) (by decide)

end E19Case5SevenGroup2

namespace E19Case5SevenGroup3

/-! Verify the remaining seven-outside Case 5 mask pairs. -/

private def data5_10 : List (Nat × Nat) := [
  (64,0x5229148ed523b5baa4522c5b8c46532996d06832da0ca6532994dc773c96ab55cac562d86eab162b158b3158a45229162b16532996d065b41a0ca6532da0ca6532ddcb1792999ca6),
  (64,0x6d2b162b1662b17ebe5fae572bf662b198cc56379b4c85636958ac5635db2d76bb3158cc662b198ac6f35daed76bb79bccc6133184d76bb59bcde5fad56abf5229162b16eb75bab1),
  (64,0x5fafd7ecc5633158ac6c30558cc562b158d76f35daed66f37960de5aac548a452291a2d0652d56ab95cafd62bf56ad56ab55fafd62da612c562c2612d56ab95aad572be662c562ac),
  (64,0x4f30984b95f2e57ce761309e89e4f27dc4db4ea79c0e06da753af472355e6e270381c0f370381b69e70381c0b55aae57eb15aac562be5aad5aabe58b3158b158ab158ac662b158ac),
  (64,0x58a9148a468b4194ca5cad56a9e4f2c562da612c562b973ac57ccc6c2b1cee76cb5eead7663596ab16eb7562b176a9194cb6832da0ca773c962cb5cafd72bf71af972b95fb9d7e9d),
  (64,0xb8a793c9eb7db9856e612e5cee74f3d13c9e4f5f9c17d705f13a9d713cdc4e2712e56ab56aafd62b158ad572b158b6958b158b3198be6636959785633158cc66379aed66bb796ab1),
  (64,0x68e7d62b1612c740e758dd5aecc5639db2d76bb31acb16eb7562b162341a0ed65b2d48ca65b4196d06932d94cb77675a0d0793cb3ef258a994ccb65a999cb96aafd3ed55fb81729e),
  (64,0x58a99c16f61309cf7e70381c4f37138962b158ac562da562c562d76bb5d98cc6b35d98da565e158d76bb3158cc66379aed66bb7962b15229194cf67b2994a465341a2d06532b399e),
  (64,0x76a9148ed5229148b158b4194ca58ae53cb54f2c562c258ae5ceb14f2e598ac73b316ab54f27962b16eb7562b1b7bb548a4b7ac594d065b4194ee772c562f268675a0b973ac598cb),
  (64,0x683cb3ef2e773562a6532999ca6672e53ebf5ca793cb94f2793c9d4eae5aab55ab557eb158ac572b55aae572b158ab162b1663317cb95cae598acbc2b158cc662d56ad55fac562b1),
  (47,0x2c562ac582b158b15229148ca6529148b16534194b168341a19f58b7562c476b3d48b165341a0ca773b962b1ceb41a19d683c9a19d)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,10)).mpr
    (E19Case5Ordered.W027.verify (5,10) data5_10 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified5_10

end E19Case5SevenGroup3

namespace E19Case5SevenGroup4

/-! Verify the remaining seven-outside Case 5 mask pairs. -/

private def data6_17 : List (Nat × Nat) := [
  (44,0x4ca65349a7aa6932994da6deaf54ca65449a5128934a24ca6534994ca6532997abd5369b4da6d32994d26934a150a85349a)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,17)).mpr
    (E19Case5Ordered.W027.verify (6,17) data6_17 (by decide +kernel))

private def data3_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,40)).mpr
    (E19Case5Ordered.W027.verify (3,40) data3_40 (by decide +kernel))

private def data5_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,36)).mpr
    (E19Case5Ordered.W027.verify (5,36) data5_36 (by decide +kernel))

private def data6_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,33)).mpr
    (E19Case5Ordered.W027.verify (6,33) data6_33 (by decide +kernel))

private def data9_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,5)).mpr
    (E19Case5Ordered.W027.verify (9,5) data9_5 (by decide +kernel))

private def data9_40 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_40 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,40)).mpr
    (E19Case5Ordered.W027.verify (9,40) data9_40 (by decide +kernel))

private def data33_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified33_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (33,0)).mpr
    (E19Case5Ordered.W027.verify (33,0) data33_0 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified6_17
  · exact verified3_40
  · exact verified5_36
  · exact verified6_33
  · exact verified9_5
  · exact verified9_40
  · exact verified33_0

end E19Case5SevenGroup4

namespace E19Case5SevenGroup5

/-! Verify the remaining seven-outside Case 5 mask pairs. -/

private def data9_18 : List (Nat × Nat) := [
  (19,0x5413f504f2793c9e4fd413e9f4f2793cf64ea793cf6)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,18)).mpr
    (E19Case5Ordered.W027.verify (9,18) data9_18 (by decide +kernel))

private def data5_3 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,3)).mpr
    (E19Case5Ordered.W027.verify (5,3) data5_3 (by decide +kernel))

private def data5_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,48)).mpr
    (E19Case5Ordered.W027.verify (5,48) data5_48 (by decide +kernel))

private def data6_36 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_36 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,36)).mpr
    (E19Case5Ordered.W027.verify (6,36) data6_36 (by decide +kernel))

private def data9_24 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,24)).mpr
    (E19Case5Ordered.W027.verify (9,24) data9_24 (by decide +kernel))

private def data17_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (17,0)).mpr
    (E19Case5Ordered.W027.verify (17,0) data17_0 (by decide +kernel))

private def data36_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified36_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (36,0)).mpr
    (E19Case5Ordered.W027.verify (36,0) data36_0 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified9_18
  · exact verified5_3
  · exact verified5_48
  · exact verified6_36
  · exact verified9_24
  · exact verified17_0
  · exact verified36_0

end E19Case5SevenGroup5

namespace E19Case5SevenGroup6

/-! Verify the remaining seven-outside Case 5 mask pairs. -/

private def data6_20 : List (Nat × Nat) := [
  (4,0x5028140a0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,20)).mpr
    (E19Case5Ordered.W027.verify (6,20) data6_20 (by decide +kernel))

private def data5_33 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_33 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,33)).mpr
    (E19Case5Ordered.W027.verify (5,33) data5_33 (by decide +kernel))

private def data6_5 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,5)).mpr
    (E19Case5Ordered.W027.verify (6,5) data6_5 (by decide +kernel))

private def data6_48 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_48 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,48)).mpr
    (E19Case5Ordered.W027.verify (6,48) data6_48 (by decide +kernel))

private def data9_34 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_34 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,34)).mpr
    (E19Case5Ordered.W027.verify (9,34) data9_34 (by decide +kernel))

private def data20_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (20,0)).mpr
    (E19Case5Ordered.W027.verify (20,0) data20_0 (by decide +kernel))

private def data48_0 : List (Nat × Nat) := [
  
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified48_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (48,0)).mpr
    (E19Case5Ordered.W027.verify (48,0) data48_0 (by decide +kernel))

private theorem checked : E19Case5SevenGroup2.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified6_20
  · exact verified5_33
  · exact verified6_5
  · exact verified6_48
  · exact verified9_34
  · exact verified20_0
  · exact verified48_0

end E19Case5SevenGroup6

private theorem E19Case5SevenGroup2.checked : E19Case5SevenGroup0.H2 := E19Case5SevenGroup2.main E19Case5SevenGroup3.checked E19Case5SevenGroup4.checked E19Case5SevenGroup5.checked E19Case5SevenGroup6.checked

namespace E19Case5SevenGroup7

/-! Check one small group of seven-outside Case 5 profiles. -/

private def data5_9 : List (Nat × Nat) := [
  (64,0x522e54ca65a2cd4ca6532bd5eb459a994cb84b2995cb55ab5562b175ab160ac5b30148af5ab5562b15229160a45329968b357abdd4b15a2d148b05329968b357abd5ca6572595eae),
  (64,0x6eb75d6ac75ab162b158af176a6532d166a65229160b052291daa45329968b3532994caf57a9148b158abd5ebc5dabd5eb84c3add6b14ba994cb459a994cb459bb168b4532d12ca4),
  (64,0x6030180bf5cae558ac75ab160ac5b30180b6602fd6ab55fa9148b158b75bab16ea9148a476a9148bc5dabd5eb459abd68b357abd5eb157ae1dcb45a2f97cb55aae548a4582c562a6),
  (64,0x562b186b65b30158c05aa9148b457ad56ab95cafd62bf56ad56ab55fbc184b158b097cb55aae56ab55caf5d6ac582c562b677b0558eb562c562c35b2d980eb562c1d6ac76ab16cb6),
  (64,0x5a2f960eb5639d62a65a2cd4ca658299d6b453299d8a65cafd72be5cae57ee75fa6dd2c2612f972bd5caf584e7613c584db4d381c0e05aad572b55f2d56a9a75ab162b1563bdd6ac),
  (64,0x6139dceb95aad5aab55cac5d6ac58ac5d6b05b302d4c05aa9148b457ae56ab57abd562ef612c562be5cac1d6ac73ac56cc0b5301616a5aac5badd58ac548ed57ad166af57abddcb4),
  (64,0x76abd68b357abed0b857ae1dcec5a2d168f2b1ad160eb5639d62a65a2cd4ca6b42c14cb875a9968b353299e5967658d2c964b2995cae5cafd34d55cdc536f57adbd856e612f972e7),
  (64,0x53299d8965329972a653382dec273b0962b158bad58b158ad980eb582d9816a602c562a4522bd5eb457da170b177b0962b161ac1d6ac73ac56cc0b5301616a58b75bab158bb168a4),
  (64,0x5cad56af57aac584b158af932b9582b1ceb1582d56af57aac5badd58ac548a4b7bb55eb357abd5eee772c562b459bb168be4cae560eb5639d62a659a994cb0533ad58e758a9968b3),
  (64,0x562c54cb3532c14cee565a562a65a2cd4ca679659d9634b7154ca6e5a592dc5582995ca657715729a5ca6d32b95aad5aab55aae572b1562c562ac582c16ab56aa9148ed522cd5eaf),
  (46,0x162b1562b162a4522915eb357ac568b458f3160ac58b75bab17629148ed57acd5eaf773b962b1762d168b3762d1e5635a2592cb0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_9 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,9)).mpr
    (E19Case5Ordered.W027.verify (5,9) data5_9 (by decide +kernel))

private def data5_12 : List (Nat × Nat) := [
  (64,0x5f2e5cee76139d84d56db91aaf472281aae270389c0f3713897ebf5ab5562b158b3198ac5fb3158cc56301bcc05fafd72bf73af972c2613d1c8db70b91c0e0703817eb158ab158c0),
  (64,0x58b3158cc562fd72b95633158bf5229184c273b09cec270381c4e071381e6e2712c562b16633158d76bb5d58ac662b198ac6bb5d80de602bd5eb85fafd736b5fba6d6bf6130984b9),
  (28,0x58ab158ac5fafd72e9b5afd72b95cb55c8d572281aabf5fae56ab55cb5562b1)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,12)).mpr
    (E19Case5Ordered.W027.verify (5,12) data5_12 (by decide +kernel))

private theorem checked : E19Case5SevenGroup0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact verified5_9
  · exact verified5_12

end E19Case5SevenGroup7

namespace E19Case5SevenGroup8

/-! Check one small group of seven-outside Case 5 profiles. -/

private def data3_10 : List (Nat × Nat) := [
  (64,0x783c06030180c1e0f0180c06030902806180884422120783c6e810b0582c893f0582c16449f8f2793ca24fc160b22406030a8542a0e0780c060f09044220f449f82c160b00c2a15),
  (64,0x68c864323d11088443d110880a01078f4443d110880a3d110880a22a01008022a0100020f00814020f028140a229e4f27941a08f444221e888443d1e88a793c8386432190c80603),
  (64,0xb0590e7e3c9e4f216130c81c32190c8640f078c81c32070c864321903c22120783c1e112203c22440783c1c0e072747a0e4e8481e0f089101e112203c1e0f09048240d068c81a32),
  (64,0x138481a32190c81a32231e9100a05029227a0d028148001078041e1e220140a01078140a22a010080229e4f2453c9e4f27a44220f4803c914f279191181e0f0180c06120500c220f),
  (64,0x20100804012a744a9e4f2788040251009447201008032068c88c46078c8640d231181e0f070381c0e070a47a29370381c292403c22120783c1e111003c221e0783c0412090082412),
  (64,0x1a91088444e8e53a3d4ea748844221108875220a53c29148a53c294f92892254ea78529e14a793e4020124924012a753a294e8a4969d14a745c29201008040201248e40201248049),
  (64,0x448542a32191105240200c81e290782900023c83c24163c8c81e444003c2c32230c86446191188c354f9186a35190c93c32190c93c32231486a9e282753c324f118649e231108844),
  (64,0xa9dc660f0a8482c0f0a8542a06198c864291903c520f190280432078481e163c83cee3207910640f090581e1522100800f078581480011e41e120a858f2870a9d81e444003c2a16),
  (7,0x3c241507858f20f)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,10)).mpr
    (E19Case5Ordered.W027.verify (3,10) data3_10 (by decide +kernel))

private def data9_12 : List (Nat × Nat) := [
  (64,0x615397cbe1cd3872bd5f11088446111088c214d345229a60969829a60a698295010080e020381c04020101c0e0702fd7e2914a81d6eba2d159945665159945193328acca2b00f279),
  (64,0xa2b310079601e4f2795c2fd7e32190ca9e3261309844e5f1108844220a4534c148a69829201008040202fd7e2975d168acc660c9994566300f2bf5f8c8654f192fc6b4f1953d7ec2),
  (64,0xa2d168b46a31e4f3463cafd7e32a78ca9c3914d30534c14afd7e2914d3052eba2d159945660ca9832a2b317f46a3309844422111c0e0201008040203ae8b45663310080401e8f4cc),
  (5,0x1e3a2d168bea)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,12)).mpr
    (E19Case5Ordered.W027.verify (9,12) data9_12 (by decide +kernel))

private def data9_17 : List (Nat × Nat) := [
  (26,0x1329a7aa6536f54ca6532994d26532997aa6d369c7aa6d32994ca6534a2)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified9_17 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (9,17)).mpr
    (E19Case5Ordered.W027.verify (9,17) data9_17 (by decide +kernel))

private def data5_18 : List (Nat × Nat) := [
  (13,0x1504fd413e9e4f2793c9e4fa79ec9d)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified5_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (5,18)).mpr
    (E19Case5Ordered.W027.verify (5,18) data5_18 (by decide +kernel))

private theorem checked : E19Case5SevenGroup0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact verified3_10
  · exact verified9_12
  · exact verified9_17
  · exact verified5_18

end E19Case5SevenGroup8

private theorem E19Case5SevenGroup0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := E19Case5SevenGroup0.main E19Case5SevenGroup1.checked E19Case5SevenGroup2.checked E19Case5SevenGroup7.checked E19Case5SevenGroup8.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := E19Case5SevenGroup0.checked
