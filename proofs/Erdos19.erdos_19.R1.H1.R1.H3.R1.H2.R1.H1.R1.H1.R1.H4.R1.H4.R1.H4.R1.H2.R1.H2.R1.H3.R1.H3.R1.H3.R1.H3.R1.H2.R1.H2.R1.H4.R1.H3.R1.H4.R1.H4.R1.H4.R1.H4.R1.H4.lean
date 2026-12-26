import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-! Split a Case 5 certificate group by its known outside mask pairs. -/

namespace E19Case5SevenFinalTail0

private noncomputable def Need : (Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec

private def H1 : Prop := ∀ key ∈ [(6, 12)], Need key

private def H2 : Prop := ∀ key ∈ [(3, 12)], Need key

private def H3 : Prop := ∀ key ∈ [(12, 0)], Need key

private theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact h1 (6, 12) (by decide)
  · exact h2 (3, 12) (by decide)
  · exact h3 (12, 0) (by decide)

end E19Case5SevenFinalTail0

namespace E19Case5SevenFinalTail1

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data6_12 : List (Nat × Nat) := [
  (64,0x80c0e03198a466290180c0e071889282070186636650c80c071b2e99cba07038540a890a81442751ca1c7207038140e03019d46239178cc0633018ac5229108cc062b1481c06192e),
  (64,0x80c06198d99432030197cbe5f2f976ca5d8d97cbe5d3397483590381c0e07028151205028840a051085472150a8140e07028140e33198cc66750a8bc2a150180c6629198a4662901),
  (64,0x8140a050381c0e07188bc5e25128ba8207038bc5e070180c32190c80c320301864060303864f67b3d8ec763b198cc6603018cc6629198a40603198a466290180c06030984cca6b01),
  (29,0x10180cd6030186432190381c0e05028140a05108e42a05028140a05038bc5e150a)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (6,12)).mpr
    (E19Case5Ordered.W027.verify (6,12) data6_12 (by decide +kernel))

private theorem checked : E19Case5SevenFinalTail0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified6_12

end E19Case5SevenFinalTail1

namespace E19Case5SevenFinalTail2

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data3_12 : List (Nat × Nat) := [
  (64,0x1e8f47a4422110ea4422110522e14a80922e24894902e170b88040249248047201008095251008c29148f540a00783cda122ba0c2465090c88c0a38220140a401acf2793d1e41453),
  (64,0x14918520f090c8140a230281e531a91092402003c248005028f2790514ca662230c86a3d220a49229201008c2907848140a3c9e41453231186432230c88c461a9448c351a9349c4d),
  (4,0x230c87a29)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (3,12)).mpr
    (E19Case5Ordered.W027.verify (3,12) data3_12 (by decide +kernel))

private theorem checked : E19Case5SevenFinalTail0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified3_12

end E19Case5SevenFinalTail2

namespace E19Case5SevenFinalTail3

/-! Verify one set of Case 5 outside-mask pairs. -/

private def data12_0 : List (Nat × Nat) := [
  (64,0x81c0e155885406331980b82030370406029f4fa7d3c9e4f3d93c9e4d26932994cbd5389c4ca6d32994d28934a14d2697ebf855617b0a5f40db70aac282030170405c10181b820301),
  (62,0x17ebf5fc2ab10a81c0d41588556140a05f40e03016130985018cc6602e080c0632e080c0602c0603793e9f4fa793c9e4f26934997aa71ea994ca65449a5126944bf5fafe150a)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
private def verified12_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1.certificate_spec (12,0)).mpr
    (E19Case5Ordered.W027.verify (12,0) data12_0 (by decide +kernel))

private theorem checked : E19Case5SevenFinalTail0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  subst key
  exact verified12_0

end E19Case5SevenFinalTail3

private theorem E19Case5SevenFinalTail0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := E19Case5SevenFinalTail0.main E19Case5SevenFinalTail1.checked E19Case5SevenFinalTail2.checked E19Case5SevenFinalTail3.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := E19Case5SevenFinalTail0.checked
