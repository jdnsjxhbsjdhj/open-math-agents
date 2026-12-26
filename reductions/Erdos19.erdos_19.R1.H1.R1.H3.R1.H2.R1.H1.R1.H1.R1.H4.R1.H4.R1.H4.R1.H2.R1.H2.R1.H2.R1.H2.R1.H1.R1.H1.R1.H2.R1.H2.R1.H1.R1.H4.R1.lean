import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(1072, 2068), (2084, 2240), (560, 2240), (2084, 3200), (2116, 3104), (2084, 4144), (2114, 4176), (560, 3076), (2084, 4672), (1044, 3104)]

private def group2 : List (Nat × Nat) := [(530, 1060), (592, 1168), (2114, 2336), (2114, 2576), (704, 2116), (2128, 3200), (2576, 3104), (1060, 2624), (2120, 4610)]

private def group3 : List (Nat × Nat) := [(592, 1092), (832, 1104), (592, 2240), (832, 2128), (2240, 2816), (2120, 3328), (1216, 2592), (2592, 3136), (530, 3074), (530, 3136)]

private def group4 : List (Nat × Nat) := [(1072, 2114), (1072, 2116), (560, 2192), (592, 2312), (2096, 3076), (2068, 4164), (1104, 2688), (2066, 4416), (2576, 4672), (1104, 3104)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(1072, 2068), (530, 1060), (592, 1092), (1072, 2114), (1072, 2116), (832, 1104), (592, 1168), (2084, 2240), (560, 2192), (592, 2240), (560, 2240), (2114, 2336), (2114, 2576), (832, 2128), (592, 2312), (2084, 3200), (704, 2116), (2096, 3076), (2240, 2816), (2116, 3104), (2120, 3328), (2084, 4144), (2128, 3200), (2068, 4164), (1104, 2688), (2114, 4176), (1216, 2592), (2576, 3104), (2592, 3136), (1060, 2624), (2066, 4416), (560, 3076), (2576, 4672), (2084, 4672), (2120, 4610), (530, 3074), (1044, 3104), (1104, 3104), (530, 3136)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(1072, 2068), (530, 1060), (592, 1092), (1072, 2114), (1072, 2116), (832, 1104), (592, 1168), (2084, 2240), (560, 2192), (592, 2240), (560, 2240), (2114, 2336), (2114, 2576), (832, 2128), (592, 2312), (2084, 3200), (704, 2116), (2096, 3076), (2240, 2816), (2116, 3104), (2120, 3328), (2084, 4144), (2128, 3200), (2068, 4164), (1104, 2688), (2114, 4176), (1216, 2592), (2576, 3104), (2592, 3136), (1060, 2624), (2066, 4416), (560, 3076), (2576, 4672), (2084, 4672), (2120, 4610), (530, 3074), (1044, 3104), (1104, 3104), (530, 3136)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
