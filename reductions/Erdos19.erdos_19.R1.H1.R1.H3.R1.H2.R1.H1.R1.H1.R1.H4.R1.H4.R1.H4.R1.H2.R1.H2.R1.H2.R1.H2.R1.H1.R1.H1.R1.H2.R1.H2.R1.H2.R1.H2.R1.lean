import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(1044, 2084), (2068, 2120), (1216, 2128), (592, 2308), (2116, 3088), (2068, 3080), (2114, 4360), (2084, 4384), (2592, 4672), (704, 3088)]

private def group2 : List (Nat × Nat) := [(592, 2096), (1072, 2128), (1344, 2066), (1092, 2312), (1042, 2068), (1216, 2320), (1072, 2688), (592, 3076), (2084, 4624), (1044, 3074)]

private def group3 : List (Nat × Nat) := [(560, 1096), (592, 1216), (1216, 2120), (704, 2128), (2116, 3074), (1060, 2562), (2096, 4162), (2624, 3104), (2116, 4864), (560, 3136)]

private def group4 : List (Nat × Nat) := [(1092, 2114), (560, 2116), (1104, 2192), (704, 2192), (1072, 2336), (2084, 4168), (1344, 2576), (2116, 4384), (1216, 2688)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(1044, 2084), (592, 2096), (560, 1096), (1092, 2114), (560, 2116), (592, 1216), (1072, 2128), (2068, 2120), (1104, 2192), (1216, 2120), (1344, 2066), (1216, 2128), (704, 2128), (592, 2308), (1092, 2312), (704, 2192), (1072, 2336), (1042, 2068), (2116, 3088), (2116, 3074), (2068, 3080), (1060, 2562), (1216, 2320), (2084, 4168), (1072, 2688), (2096, 4162), (1344, 2576), (2114, 4360), (2084, 4384), (2116, 4384), (2624, 3104), (592, 3076), (2592, 4672), (2084, 4624), (2116, 4864), (1216, 2688), (1044, 3074), (560, 3136), (704, 3088)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(1044, 2084), (592, 2096), (560, 1096), (1092, 2114), (560, 2116), (592, 1216), (1072, 2128), (2068, 2120), (1104, 2192), (1216, 2120), (1344, 2066), (1216, 2128), (704, 2128), (592, 2308), (1092, 2312), (704, 2192), (1072, 2336), (1042, 2068), (2116, 3088), (2116, 3074), (2068, 3080), (1060, 2562), (1216, 2320), (2084, 4168), (1072, 2688), (2096, 4162), (1344, 2576), (2114, 4360), (2084, 4384), (2116, 4384), (2624, 3104), (592, 3076), (2592, 4672), (2084, 4624), (2116, 4864), (1216, 2688), (1044, 3074), (560, 3136), (704, 3088)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
