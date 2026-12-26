import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace E19Case5GeometryWhole0

private noncomputable def C : (Nat × Nat × Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec

private def H1 : Prop := ∀ k ∈ [(115, 3, 6), (115, 6, 18), (115, 3, 18), (115, 20, 0)], C k

private def H2 : Prop := ∀ k ∈ [(115, 3, 5), (205, 9, 0), (115, 5, 20), (205, 18, 0)], C k

private def H3 : Prop := ∀ k ∈ [(115, 5, 10), (125, 9, 0), (115, 5, 12), (125, 17, 0)], C k

private def H4 : Prop := ∀ k ∈ [(125, 3, 5), (115, 6, 12), (125, 3, 3), (125, 3, 12), (125, 3, 24)], C k

private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 5)).mp (h2 (115, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 6)).mp (h1 (115, 3, 6) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 18)).mp (h1 (115, 3, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 10)).mp (h3 (115, 5, 10) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 12)).mp (h3 (115, 5, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 20)).mp (h2 (115, 5, 20) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 12)).mp (h4 (115, 6, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 18)).mp (h1 (115, 6, 18) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 20, 0)).mp (h1 (115, 20, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 3)).mp (h4 (125, 3, 3) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 5)).mp (h4 (125, 3, 5) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 12)).mp (h4 (125, 3, 12) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 24)).mp (h4 (125, 3, 24) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 9, 0)).mp (h3 (125, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 17, 0)).mp (h3 (125, 17, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 9, 0)).mp (h2 (205, 9, 0) (by decide))
  · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 18, 0)).mp (h2 (205, 18, 0) (by decide))

end E19Case5GeometryWhole0

namespace E19Case5GeometryWhole1

/-! Check one small group of Case 5 profiles. -/

private def codes115_3_6 : List (Nat × Nat) := [
  (64,0x941b06c2406c1a06c1b0642306c1b0682206c190641c0681906819084210841f06c1b0801b0801b06c1f06c1e0781d064190641c06c1b0701b06c1a0701a06c1b0641b06c1a06c190641a0641706017),
  (64,0x6419084210842108421084240741d0741d0b4270741d09c2c08c2408c2b0b0230902308c2b0a8290a0210842107c2008c2008020074190741906427074190641b06c2406c1b06c1b0902306c1b06826),
  (64,0x591604f53d4f53c4f53d5013d4f53d4f53c58d3d4f5405893d4f1615813a4fd3f4fd3d4f53d4f15f4f55f4f542511445115f57d444f55f5793d50946511445115f57d445115e5794450d5d5082f0642e),
  (64,0x5294a529435993d4f53d4f15f4f53d4f53c57d3d4f53d4f1425254957d5f57d495255e5793d57d5e4f5425194a529415054150541505635853d4f53d4f13d4f53d4f53c4f53d4f53d4f53c5953d4f540),
  (64,0x50d66511445115f57d4457d4f53d3f4fd4150541505415054c58544511445914451144511645114d5354d595655356450541505415853c57d3c57d3d4f53d4f1425254957d5f525495795f5794a52948),
  (64,0x5793d505415053d4f53d4f53d4f53d4f53d4f53d4f53f4fd3d4f53d4f55f511444f55f579445114454551545515456759d415054153141505415855f57d41505415056157d5f57d3f4fd3f5413f4fd3f),
  (64,0x505415053d4f53d4f53d4f53d4f53d4f53d4f53d4f55f4f5445113d57d3d4f55e51144511515455150541505415055f57d5f4fd4450541505445114451144511415054157d3c57d3d5254957d495255f),
  (64,0x8fa4f93a4e8923d8f6248f6328f63d8923d8ca3d902378fa3e8fa4d9323e8fa3e92e3792e4b505415054157d5f50541505445114451144511415054157d3c57d3d4f5495255f5254957d5e5793d4f53d),
  (64,0x511445794451144a3c24a3e910ae90a3c2e06c1b06c1b06c1b06c1b0682ea381b06c1b06c1b07a4f93e4f8de5393a378922494e4e93a2494a2493a4f93a378fa248fa3e9464d892508ca248fa328de3e),
  (64,0x4f13c5354a4f14a4f161b46d15855f57ed1b45615114451144511445294a5855f4f15f4f14d5354d57d4d5355f5795e4f15e5294a529614f14d4f13c5354d5293c4f14a5293c5114457d44511445115f),
  (64,0x525495254952549525495253f4fd49525425253f4fd3f509464fd3f4fc19c501fc5023c48190671308c23088230881908819c481f08c22c482308b119562494a5092e5589252942f8be24b92d5f5354d),
  (63,0x24e8fa4d93baeeb7aceb3aceb1418f94952549505495254952549525495455154541505415056459141505415937c59141505415054259142509495254952549591425194352549505415054952549)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_6 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 6)).mpr
    (E19Case5Ordered.W115.verifyStream 3 6 codes115_3_6 (by decide +kernel))

private def codes115_6_18 : List (Nat × Nat) := [
  (64,0x8889d2d09d27e729ca388e2386f9be6fa226d5c8721ad6f9d46f9be6f9b56d5c8721b5721ad6b5d46f9be74dbe6f9be749d2328b02c0c9280a02808c230a0280b43209d2308c230b72309f2cc9f27c9f),
  (11,0x1c86b5be6f9be2c0a0d06deb7ade)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 18)).mpr
    (E19Case5Ordered.W115.verifyStream 6 18 codes115_6_18 (by decide +kernel))

private def codes115_3_18 : List (Nat × Nat) := [
  (52,0x58f805857793e555855d58d61575795e57959d6758d6758d785e16658561575785e166585615dd5d57566599665755d5755d0e83a0e8380e4380e0380dc360d836)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_18 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 18)).mpr
    (E19Case5Ordered.W115.verifyStream 3 18 codes115_3_18 (by decide +kernel))

private def codes115_20_0 : List (Nat × Nat) := [
  (16,0x2809d651942b927280a02746c49cc34d92748d23)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_20_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 20, 0)).mpr
    (E19Case5Ordered.W115.verifyStream 20 0 codes115_20_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H1 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked115_3_6
  · exact checked115_6_18
  · exact checked115_3_18
  · exact checked115_20_0

end E19Case5GeometryWhole1

namespace E19Case5GeometryWhole2

/-! Check one small group of Case 5 profiles. -/

private def codes115_3_5 : List (Nat × Nat) := [
  (64,0x24120240b0340c044080200d024090340904009020080240c0200f0200f02008020090240d024090240d034090300e02c0902008034090300c0200802c0802408020080240a02408020070180601805),
  (64,0x4f53d4f53c5593d5513d4f53d4f13d4f5554f53d4f53d4f1564f53d555554f53c5515350d3d4f53d4f53c5493c4f1404f13c04408020110581605412050110441104c100401004010018080200d03409),
  (64,0x561434f53d4f53c4f53d4f53d4f13d4f53d4f53d4f1564f53d5555454d3d4f53d4f13d4f5554f53d4f53d4f1564f53d555554f53c5313c5013c5013c4fd3f4fd3f55d524f53d4f53c4f53d4f53d4f13d),
  (64,0x55d5750541505585594150541561565593f4fd3f4fd3f565525495850d44511445594451144511565115b571565595656d4c56941505415613c4f13d4f53d4f13d4f5554f1555294a529525495954952),
  (64,0x4f155529525493d4f53d4f53d4f53d4f53d4f53d4f53f4fd3f4fd3f5493d4f53d4f53d4f53d4f13d4f53d4f53d4f53d4f13d4f5554f53d4f53d4f53d4f5564f53d5553d5493c4f1404f13c55d5755d57),
  (64,0x4fd3f4fd3f4f53d4f53d4f53d4f53c4f53d4f53d4f53d4f53c4f53d5553d4f53d4f53d4f53d4f5554f5525013c55d5755d4150541505565593f4fd3f511445114451144505415053c4f13d4f53d4f53d),
  (64,0x9123e88e3e8fa2588e2390e3e8fa238fa238fa3e8fa238fa3e90a415054150541559564fd3f4fd44511445114451141505414f13c4f53d4f53d4f53c5554a549524f53d4f53d4f53d4f53d4f53d4f53d),
  (64,0xa2a89a1c0a02a88a1e8691e4791e469224691a258964891a258964a8964791a46896258f63e8fa3d8f62590e4791a258fa498fa3e9124488e3e8fa2388e3e9224891e46896469163e8fa459163e8fa25),
  (64,0x4f13c5354d4f155529525493cb413c4f2d05554a4f13c529554f14a5294a549445114451144511444f1445113c55544511444f144511555113c5553c5a13c5a1555553c549404f28d03414a328b03687),
  (64,0x5300804b10c3c0804f0ec2f0d0230b02008c330b952f792a44952f792a4488e2388e23bdaf5bd13c4f14d4f13c9114a4f14a4f14451152b45525495655ad254952511445114451144b45525493c4f14d),
  (64,0xded54505415055455169509425a56955153de9435614952549525495254952549525495253f4fd3f4fd3f56149525495254952549551495093f4fd3f5513f4fd534fd42519425a542509425a5425094c),
  (40,0x91baa8fa468fa3ee9a3ee9a3eeae3e505548f969919495254952549525494fd4952551545515054150541551544fd3f4fd54)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 3, 5)).mpr
    (E19Case5Ordered.W115.verifyStream 3 5 codes115_3_5 (by decide +kernel))

private def codes205_9_0 : List (Nat × Nat) := [
  (64,0x61616e60605d5d656d65645c6b646c61635f6b64635d6a61695d6a5d69686766635f65645c635d62615e5d625c5d5e6061605d5f5a5d5e595d585c5c5b5a5958),
  (62,0x65747363657474637a63757a756579796b77787663777775767565746574736364635d6364645d635f6b5f635d6a67695d6a5d697271636463645d5d706f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 9, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 9 0 codes205_9_0 (by decide +kernel))

private def codes115_5_20 : List (Nat × Nat) := [
  (31,0x38ecc32da8aa19a59c6519f69994650731cc6c1b07e1b06c1f8731344d1c8721f44d134721c87d)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_20 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 20)).mpr
    (E19Case5Ordered.W115.verifyStream 5 20 codes115_5_20 (by decide +kernel))

private def codes205_18_0 : List (Nat × Nat) := [
  (6,0x80928f80578f)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked205_18_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (205, 18, 0)).mpr
    (E19Case5Ordered.W205.verifyStream 18 0 codes205_18_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H2 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked115_3_5
  · exact checked205_9_0
  · exact checked115_5_20
  · exact checked205_18_0

end E19Case5GeometryWhole2

namespace E19Case5GeometryWhole3

/-! Check one small group of Case 5 profiles. -/

private def codes115_5_10 : List (Nat × Nat) := [
  (64,0x154591c06f1745e16c601484d1344f1344d13c521705c15455170591645515459150591645316459158551505814855154581505415c4d1344f13c551645915455164541545416052154551605415057),
  (64,0x6098a629916458b62d916459164d8b62d8b6459162d92659896458962989180521b0521b05213c5a1344d1bc6f1546517c4d134691344d1c45f18c631545518c5916455154591344d1bc6f1545916455),
  (64,0x6299164591649916258d63594651946298a609826298a6298660d826099d629826098a629916459864d916459164d9365594651946459160d8364d8360d9260d826298c60d8360d8c60d8b60d8360982),
  (64,0x8a62c8a2298a6288ea288f23c8a2288a2688a2289758a629836758a6459164994646296498a60e2962e2a60d8389d8a64591649916499163d896518a629836758a645916519164d92629836318b60d83),
  (64,0x17c6318c5518c6f154771c29d17e9ea745f17e9b14c5515456a7061a6c5314c5615454160581545815057a686f1bc55a5e971569715454160581545516054150578f26a8a62c8ea3c8f23b8ee298ea29),
  (64,0xc9076c971e1487614b24c8f24c8e2cbfeffbcefe99a679766597665b658360d8e9758f976dc655836759d64d936499d60d936499560ed9b66db60d836399d64d9364993649a163d8fa686f1bc55a7c5f),
  (64,0x6298a87d8c62d8c8aa1f6998a6459164596645916246d14852c9f27cb076194651946218b271d85dcac5214b2b13c521705cca86217329c905c1705c17062c931e14852c9324ca3271484f1db261745d),
  (30,0x97fb28a2288a22889d8a62e288aa2889d916462762664699a66298ae35a3629916459064789)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_10 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 10)).mpr
    (E19Case5Ordered.W115.verifyStream 5 10 codes115_5_10 (by decide +kernel))

private def codes125_9_0 : List (Nat × Nat) := [
  (64,0x5aad95eb359add6cb65b2d966b55aac55eaf59ac962b158ad166b3592c562b0572bd5cad562a150a9542b150a552a9550ab52aa950a552aa54ea552a9550a752a994aa552a9146a2),
  (64,0x60b0584c15d3016cb65d2e974a858a9562a55c2e14aa55b2d97eb65d2e974b65b2f97ab65b2d978bc5d2e962ba5d2e962b15e2f170b858ac562b85dae974b65b2e562b85c2d96cb8),
  (64,0x5bac563695badad16758ac160ca61b2988c6623196cba58ae16cb65e2c562b35b2c580c06530186ca6532994c96232188c86331188c4623218cc663b198ac562b0d86c46231186c1),
  (42,0x168b359ad166b4f3ab95db4f3797c9e3f130158ac5caed68b3dbedb6bb45dad166b457ed15eaf5b5ad636ab4adad0b6)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_9_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 9, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 9 0 codes125_9_0 (by decide +kernel))

private def codes115_5_12 : List (Nat × Nat) := [
  (64,0x1cc521b05213c6c13c4f1804d1347217c551344d1c85f15455194651344d1a44d134721c86318c551546316459154551644916459120591644917c6216c4d1344f17c551545916453100591104415454),
  (64,0x18c5518c6318c5f1544015a3c9a6298ae2b99e3b8ee298a6298a5806018a645806017f6518360d8060d946018062991601806518360d8063594601806098260180629916458464d80601806518360d80),
  (49,0x19ce318a6298a64789e2590e358a8706d1484fc9f27cb45d194651945d1771c13c621705c67d9f67d7a64d935fd9560d8360d83a685f17c55a7e9fa7c63)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_5_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 5, 12)).mpr
    (E19Case5Ordered.W115.verifyStream 5 12 codes115_5_12 (by decide +kernel))

private def codes125_17_0 : List (Nat × Nat) := [
  (19,0x328aaca623108ec06515594ca621dd88c46211ccec4)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_17_0 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 17, 0)).mpr
    (E19Case5Ordered.W125.verifyStream 17 0 codes125_17_0 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H3 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked115_5_10
  · exact checked125_9_0
  · exact checked115_5_12
  · exact checked125_17_0

end E19Case5GeometryWhole3

namespace E19Case5GeometryWhole4

/-! Check one small group of Case 5 profiles. -/

private def codes125_3_5 : List (Nat × Nat) := [
  (64,0x1307038230e0703826128703828140984e2613098381c12894381c0e07038230e070442511070381b0e06c481c0e08c361c0e088361c1086c401f0f06c361b0e870381c0e06c361b),
  (64,0x1287038250e3e0381c12871f0f70e875ec267b3d8381c12870381c1289438f810888381c1286c38f80dbdc42221087038f60e071ec1c7b071ea1b0d86c402a150a44e261308c3a1d),
  (64,0x2349e4b292349c8d297c4a24a1d0ec9c8c1d7c3e24cf992c943a1d0ec903b240ec8e44f67b3d8521d133e48c460e89852230e070461c22bd84cf612894381c10870441b0dbd84cf6),
  (64,0xd86dee1b7b88444210d86dec260dbd84c1b0dbe43a1d7c9188c1d0ecb047292308e52451389df32793ca6532894c964ef81389e582394ca447297c4ae562395be24c1d0e8743b2a),
  (64,0xe471f8cf67b3d8537a135f6f97bbd0985379bc5e1ec267b0944b7610886ec220d86dec267b096ed7612dd83c1b0d89436f77b8a854f6133d9ed7710896ef76bb0944b761086c3625),
  (12,0x1309795c91309795c90d86c3624)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_5 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 5)).mpr
    (E19Case5Ordered.W125.verifyStream 3 5 codes125_3_5 (by decide +kernel))

private def codes115_6_12 : List (Nat × Nat) := [
  (64,0x290bf29086218bf21886218be2f4862f0ad2b48c2308d2308c2ec872188821c88218862209822086214ba2a09b2a0ba224882148c2308c21c87220882208829ca822ca82a0a722087220a72509422092),
  (64,0x6bdba6bdbc6e1b06b5ac6b1a769dc2709a76d1ac6f1bc6bdaf6e9ba6bdbc6e08020080200802008d2c8c3308af2308c2ec8c2308721c882208c230bb2ec8c2308721c8822088220ad2b4a4290c1300a4),
  (64,0xab488220a729c8829e749ca72a06348d26b8c6318c6809ca728d2349da758da368d2348d1ac6b1a769dc269dbc6f1b46b1bc6f1af6bdba6bdaf6e1bc6e1af6e1b06b5ac6b1a769dc269db46b1bc6f1af),
  (64,0x2a0a8cf33c2a0a82a0a8cea7c8c7018c636c1dbc6f1af6bdbd6f6e4b82e0b81bc6f1b46f5bc6f1af6bdba6bdaf6e1bc6e1af6e2ae30eae30cc322088aaaaaaa8ba2e8ba2eaaaaa8c32e888220ba2e8ba),
  (53,0x2749bfb8ee1c269e7672e76701b06c1ad6b5c2e65a769dc269f9a72dcb70b95e55c0701c0e55ad880b22bcb22bcb2cdf37cdf372fca82a0ad2b4ad2f4bf2b4ad2b4a8)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked115_6_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (115, 6, 12)).mpr
    (E19Case5Ordered.W115.verifyStream 6 12 codes115_6_12 (by decide +kernel))

private def codes125_3_3 : List (Nat × Nat) := [
  (64,0x782c1a0a0682c1a040582c1a0b02034060d020141c0d0182c160a05830160a0481c0804020100e04040100e06030100804018100804020100604028100804020100804018080200),
  (64,0x50540e080a03c1e0f0783c1e0b06834140d05834140d0584c1a0d090341c0b0582c140b058341a0a0682c160c07034220d0703412090381c20070381c2007040240e09038180c0f),
  (60,0x302814060501c0e0d070341c0d040001e0d05834160d0201008060303c1e0f0c05c320f0c850280f0783c160d068681a0d0583412190803c1e180b81c200d038341c16)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_3 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 3)).mpr
    (E19Case5Ordered.W125.verifyStream 3 3 codes125_3_3 (by decide +kernel))

private def codes125_3_12 : List (Nat × Nat) := [
  (64,0x148d4682ec1098422e110ddf23a2a9186c331b8e86ef81c098521c1c0b86c33130705c22150e07034130983a26130fc4c2611870381c1187070381a0b864321b0c86626250705c22),
  (2,0x6826)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_12 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 12)).mpr
    (E19Case5Ordered.W125.verifyStream 3 12 codes125_3_12 (by decide +kernel))

private def codes125_3_24 : List (Nat × Nat) := [
  (6,0x8e472391cac55)
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private def checked125_3_24 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.certificate_spec (125, 3, 24)).mpr
    (E19Case5Ordered.W125.verifyStream 3 24 codes125_3_24 (by decide +kernel))

private theorem checked : E19Case5GeometryWhole0.H4 := by
  intro key hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked125_3_5
  · exact checked115_6_12
  · exact checked125_3_3
  · exact checked125_3_12
  · exact checked125_3_24

end E19Case5GeometryWhole4

private theorem E19Case5GeometryWhole0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := E19Case5GeometryWhole0.main E19Case5GeometryWhole1.checked E19Case5GeometryWhole2.checked E19Case5GeometryWhole3.checked E19Case5GeometryWhole4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := E19Case5GeometryWhole0.checked
