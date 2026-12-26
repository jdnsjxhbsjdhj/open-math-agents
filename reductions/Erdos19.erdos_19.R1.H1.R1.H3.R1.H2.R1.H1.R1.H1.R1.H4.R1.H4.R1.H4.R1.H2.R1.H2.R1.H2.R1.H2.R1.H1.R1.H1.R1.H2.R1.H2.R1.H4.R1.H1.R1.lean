import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(592, 2066), (2084, 2128), (1044, 2120), (2084, 3088), (2240, 2576), (1104, 2576), (2562, 3104), (2114, 4384), (832, 3076)]

private def group2 : List (Nat × Nat) := [(1344, 2084), (560, 1284), (2084, 2562), (704, 1296), (2120, 2592), (2240, 3088), (2084, 4176), (2624, 3074), (2114, 4864), (1092, 3088)]

private def group3 : List (Nat × Nat) := [(1096, 2068), (592, 1296), (1060, 2192), (1072, 2306), (560, 2368), (2128, 3328), (1092, 2688), (2576, 3074), (1104, 3074), (1092, 3104)]

private def group4 : List (Nat × Nat) := [(560, 1156), (592, 2120), (530, 2114), (2116, 2816), (1092, 2336), (2128, 3076), (2096, 4360), (2116, 4416), (2240, 4624)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(592, 2066), (1344, 2084), (1096, 2068), (560, 1156), (592, 2120), (592, 1296), (560, 1284), (2084, 2128), (530, 2114), (1060, 2192), (2084, 2562), (1044, 2120), (1072, 2306), (704, 1296), (2116, 2816), (2084, 3088), (2120, 2592), (1092, 2336), (560, 2368), (2240, 2576), (1104, 2576), (2128, 3328), (2128, 3076), (2240, 3088), (1092, 2688), (2084, 4176), (2562, 3104), (2096, 4360), (2116, 4416), (2114, 4384), (2624, 3074), (2576, 3074), (1104, 3074), (2114, 4864), (2240, 4624), (832, 3076), (1092, 3088), (1092, 3104)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(592, 2066), (1344, 2084), (1096, 2068), (560, 1156), (592, 2120), (592, 1296), (560, 1284), (2084, 2128), (530, 2114), (1060, 2192), (2084, 2562), (1044, 2120), (1072, 2306), (704, 1296), (2116, 2816), (2084, 3088), (2120, 2592), (1092, 2336), (560, 2368), (2240, 2576), (1104, 2576), (2128, 3328), (2128, 3076), (2240, 3088), (1092, 2688), (2084, 4176), (2562, 3104), (2096, 4360), (2116, 4416), (2114, 4384), (2624, 3074), (2576, 3074), (1104, 3074), (2114, 4864), (2240, 4624), (832, 3076), (1092, 3088), (1092, 3104)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
