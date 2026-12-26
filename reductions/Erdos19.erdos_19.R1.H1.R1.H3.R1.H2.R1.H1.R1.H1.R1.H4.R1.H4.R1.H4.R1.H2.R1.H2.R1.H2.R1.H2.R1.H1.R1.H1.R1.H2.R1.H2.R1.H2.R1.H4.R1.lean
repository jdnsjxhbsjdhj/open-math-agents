import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(560, 2068), (1104, 2180), (2084, 2688), (2114, 2816), (2128, 2816), (1044, 2368), (2116, 4176), (2624, 3076), (2114, 4624), (1104, 3080)]

private def group2 : List (Nat × Nat) := [(1216, 2066), (832, 1216), (2114, 2308), (560, 2306), (1092, 2320), (2084, 4162), (1060, 2592), (2128, 4384), (2128, 4736)]

private def group3 : List (Nat × Nat) := [(1060, 2068), (704, 1044), (1044, 2066), (560, 2312), (530, 2240), (2120, 3200), (2114, 4168), (2576, 3080), (1072, 3074), (1072, 3136)]

private def group4 : List (Nat × Nat) := [(1060, 2096), (1072, 2120), (2066, 2240), (2068, 2368), (1096, 2192), (704, 2576), (2120, 4176), (2592, 3088), (1096, 2688)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(560, 2068), (1216, 2066), (1060, 2068), (1060, 2096), (1072, 2120), (704, 1044), (832, 1216), (1104, 2180), (2066, 2240), (1044, 2066), (2084, 2688), (2114, 2308), (2114, 2816), (560, 2306), (560, 2312), (2068, 2368), (1092, 2320), (1096, 2192), (2128, 2816), (530, 2240), (2120, 3200), (1044, 2368), (704, 2576), (2084, 4162), (2114, 4168), (1060, 2592), (2116, 4176), (2120, 4176), (2592, 3088), (2128, 4384), (2624, 3076), (2576, 3080), (1072, 3074), (2114, 4624), (2128, 4736), (1096, 2688), (1104, 3080), (1072, 3136)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(560, 2068), (1216, 2066), (1060, 2068), (1060, 2096), (1072, 2120), (704, 1044), (832, 1216), (1104, 2180), (2066, 2240), (1044, 2066), (2084, 2688), (2114, 2308), (2114, 2816), (560, 2306), (560, 2312), (2068, 2368), (1092, 2320), (1096, 2192), (2128, 2816), (530, 2240), (2120, 3200), (1044, 2368), (704, 2576), (2084, 4162), (2114, 4168), (1060, 2592), (2116, 4176), (2120, 4176), (2592, 3088), (2128, 4384), (2624, 3076), (2576, 3080), (1072, 3074), (2114, 4624), (2128, 4736), (1096, 2688), (1104, 3080), (1072, 3136)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
