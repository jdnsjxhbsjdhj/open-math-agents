import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(1092, 2068), (2066, 2120), (2096, 2308), (1072, 2312), (560, 2562), (1092, 2562), (2096, 4288), (2624, 3328), (2128, 4640), (592, 3136)]

private def group2 : List (Nat × Nat) := [(1060, 2066), (560, 1288), (2096, 2562), (2066, 3104), (2120, 2816), (1072, 2624), (530, 2624), (2120, 4384), (1060, 2688), (1344, 3104)]

private def group3 : List (Nat × Nat) := [(560, 1090), (2084, 2120), (2096, 2116), (592, 2320), (2128, 2562), (592, 2688), (1042, 2368), (2592, 3328), (2096, 4864), (832, 3080)]

private def group4 : List (Nat × Nat) := [(1092, 2120), (530, 1092), (1104, 2240), (2068, 3136), (1092, 2368), (1344, 2592), (2116, 4288), (2624, 3088), (560, 3080)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(1092, 2068), (1060, 2066), (560, 1090), (1092, 2120), (530, 1092), (2084, 2120), (560, 1288), (2066, 2120), (1104, 2240), (2096, 2116), (2096, 2308), (2096, 2562), (2066, 3104), (2068, 3136), (1072, 2312), (592, 2320), (2120, 2816), (1092, 2368), (2128, 2562), (560, 2562), (1092, 2562), (592, 2688), (1344, 2592), (1072, 2624), (2096, 4288), (2116, 4288), (530, 2624), (1042, 2368), (2592, 3328), (2120, 4384), (2624, 3088), (2624, 3328), (560, 3080), (2096, 4864), (2128, 4640), (1060, 2688), (832, 3080), (592, 3136), (1344, 3104)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(1092, 2068), (1060, 2066), (560, 1090), (1092, 2120), (530, 1092), (2084, 2120), (560, 1288), (2066, 2120), (1104, 2240), (2096, 2116), (2096, 2308), (2096, 2562), (2066, 3104), (2068, 3136), (1072, 2312), (592, 2320), (2120, 2816), (1092, 2368), (2128, 2562), (560, 2562), (1092, 2562), (592, 2688), (1344, 2592), (1072, 2624), (2096, 4288), (2116, 4288), (530, 2624), (1042, 2368), (2592, 3328), (2120, 4384), (2624, 3088), (2624, 3328), (560, 3080), (2096, 4864), (2128, 4640), (1060, 2688), (832, 3080), (592, 3136), (1344, 3104)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
