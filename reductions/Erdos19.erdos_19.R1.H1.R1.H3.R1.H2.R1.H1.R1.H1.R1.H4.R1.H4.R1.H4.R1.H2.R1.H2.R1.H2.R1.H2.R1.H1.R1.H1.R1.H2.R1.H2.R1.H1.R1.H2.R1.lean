import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(1092, 2084), (1344, 2114), (2096, 2624), (2116, 2320), (2066, 4132), (2120, 3074), (2114, 4164), (2114, 4610), (2368, 4672), (2562, 4624)]

private def group2 : List (Nat × Nat) := [(530, 2084), (560, 1282), (2084, 2576), (1060, 2312), (832, 2240), (2240, 3074), (2368, 3104), (2116, 4368), (2116, 4624)]

private def group3 : List (Nat × Nat) := [(592, 1042), (704, 1104), (2066, 2624), (1092, 2306), (1060, 2320), (1092, 2592), (2562, 3136), (592, 3074), (2068, 4640), (1092, 3200), (1044, 3136)]

private def group4 : List (Nat × Nat) := [(1096, 2084), (832, 1092), (1096, 2180), (1104, 2320), (2128, 2688), (1096, 2312), (1042, 2592), (2240, 4416), (2240, 4864)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(1092, 2084), (530, 2084), (592, 1042), (1096, 2084), (832, 1092), (704, 1104), (560, 1282), (1344, 2114), (1096, 2180), (2066, 2624), (2084, 2576), (2096, 2624), (2116, 2320), (1092, 2306), (1060, 2312), (1104, 2320), (832, 2240), (1060, 2320), (2128, 2688), (2066, 4132), (2120, 3074), (1096, 2312), (1092, 2592), (2240, 3074), (2114, 4164), (2368, 3104), (2562, 3136), (1042, 2592), (2240, 4416), (2116, 4368), (592, 3074), (2114, 4610), (2368, 4672), (2068, 4640), (2116, 4624), (2240, 4864), (2562, 4624), (1092, 3200), (1044, 3136)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(1092, 2084), (530, 2084), (592, 1042), (1096, 2084), (832, 1092), (704, 1104), (560, 1282), (1344, 2114), (1096, 2180), (2066, 2624), (2084, 2576), (2096, 2624), (2116, 2320), (1092, 2306), (1060, 2312), (1104, 2320), (832, 2240), (1060, 2320), (2128, 2688), (2066, 4132), (2120, 3074), (1096, 2312), (1092, 2592), (2240, 3074), (2114, 4164), (2368, 3104), (2562, 3136), (1042, 2592), (2240, 4416), (2116, 4368), (592, 3074), (2114, 4610), (2368, 4672), (2068, 4640), (2116, 4624), (2240, 4864), (2562, 4624), (1092, 3200), (1044, 3136)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
