import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(560, 704), (832, 2114), (2096, 2306), (2084, 3136), (2066, 3076), (2240, 3104), (2096, 4356), (2128, 4624), (1072, 3080)]

private def group2 : List (Nat × Nat) := [(832, 2084), (1092, 2180), (2096, 2368), (1344, 2128), (2128, 2336), (1104, 2592), (2096, 4168), (1216, 2624), (2128, 4864)]

private def group3 : List (Nat × Nat) := [(592, 1090), (592, 1282), (2096, 2114), (1104, 2306), (2114, 3200), (2368, 2592), (1096, 2592), (2096, 4384), (2114, 4640), (1344, 3076)]

private def group4 : List (Nat × Nat) := [(704, 1060), (704, 1042), (1092, 2192), (1060, 2180), (2120, 2688), (1072, 2592), (1042, 2562), (2084, 4354), (704, 3076), (1344, 3074)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(560, 704), (832, 2084), (592, 1090), (704, 1060), (704, 1042), (592, 1282), (1092, 2180), (832, 2114), (1092, 2192), (2096, 2114), (2096, 2368), (2096, 2306), (1104, 2306), (1344, 2128), (1060, 2180), (2084, 3136), (2120, 2688), (2128, 2336), (2114, 3200), (2066, 3076), (2368, 2592), (1072, 2592), (1104, 2592), (2240, 3104), (2096, 4168), (1042, 2562), (1096, 2592), (2096, 4356), (2096, 4384), (2084, 4354), (1216, 2624), (2128, 4624), (704, 3076), (2114, 4640), (2128, 4864), (1344, 3074), (1072, 3080), (1344, 3076)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(560, 704), (832, 2084), (592, 1090), (704, 1060), (704, 1042), (592, 1282), (1092, 2180), (832, 2114), (1092, 2192), (2096, 2114), (2096, 2368), (2096, 2306), (1104, 2306), (1344, 2128), (1060, 2180), (2084, 3136), (2120, 2688), (2128, 2336), (2114, 3200), (2066, 3076), (2368, 2592), (1072, 2592), (1104, 2592), (2240, 3104), (2096, 4168), (1042, 2562), (1096, 2592), (2096, 4356), (2096, 4384), (2084, 4354), (1216, 2624), (2128, 4624), (704, 3076), (2114, 4640), (2128, 4864), (1344, 3074), (1072, 3080), (1344, 3076)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
