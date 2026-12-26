import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(592, 2068), (1044, 2114), (704, 2120), (2084, 3080), (2116, 3080), (2120, 3088), (2068, 4162), (2368, 3080), (2114, 4736)]

private def group2 : List (Nat × Nat) := [(1096, 2066), (832, 1096), (832, 2120), (1096, 2116), (2240, 2592), (2068, 4144), (2066, 4164), (2084, 4368), (2240, 4610)]

private def group3 : List (Nat × Nat) := [(592, 1044), (1092, 1296), (1344, 2120), (2114, 2592), (2068, 2562), (1092, 2624), (2120, 4288), (2128, 4416), (560, 3104), (2368, 4624)]

private def group4 : List (Nat × Nat) := [(560, 2114), (832, 1072), (2068, 2240), (2116, 2562), (1344, 2240), (1096, 2320), (2096, 4368), (2116, 4672), (1092, 3074), (530, 3076)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(592, 2068), (1096, 2066), (592, 1044), (560, 2114), (832, 1072), (1092, 1296), (832, 1096), (1044, 2114), (2068, 2240), (704, 2120), (1344, 2120), (832, 2120), (2114, 2592), (1096, 2116), (2116, 2562), (2084, 3080), (1344, 2240), (2068, 2562), (2116, 3080), (2240, 2592), (2120, 3088), (2068, 4144), (1092, 2624), (1096, 2320), (2066, 4164), (2068, 4162), (2120, 4288), (2096, 4368), (2128, 4416), (2084, 4368), (2368, 3080), (2116, 4672), (1092, 3074), (2114, 4736), (2240, 4610), (560, 3104), (530, 3076), (2368, 4624)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(592, 2068), (1096, 2066), (592, 1044), (560, 2114), (832, 1072), (1092, 1296), (832, 1096), (1044, 2114), (2068, 2240), (704, 2120), (1344, 2120), (832, 2120), (2114, 2592), (1096, 2116), (2116, 2562), (2084, 3080), (1344, 2240), (2068, 2562), (2116, 3080), (2240, 2592), (2120, 3088), (2068, 4144), (1092, 2624), (1096, 2320), (2066, 4164), (2068, 4162), (2120, 4288), (2096, 4368), (2128, 4416), (2084, 4368), (2368, 3080), (2116, 4672), (1092, 3074), (2114, 4736), (2240, 4610), (560, 3104), (530, 3076), (2368, 4624)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
