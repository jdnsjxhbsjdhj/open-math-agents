import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(1104, 2068), (1216, 2096), (2114, 2312), (2066, 3136), (2116, 3200), (2066, 4144), (1344, 2562), (2562, 3076), (2066, 4672), (530, 3104)]

private def group2 : List (Nat × Nat) := [(1104, 2096), (560, 1296), (832, 2068), (1096, 2306), (2096, 3080), (1216, 2576), (1344, 2624), (2114, 4672), (2562, 4640), (2368, 4610)]

private def group3 : List (Nat × Nat) := [(560, 1092), (592, 1344), (1044, 2116), (1060, 2128), (2116, 3328), (560, 2624), (1044, 2576), (2096, 4354), (2116, 4610), (1096, 2816)]

private def group4 : List (Nat × Nat) := [(592, 1072), (2066, 2084), (2084, 2306), (2116, 2592), (2096, 3136), (2128, 3080), (2066, 4288), (2592, 3074), (2240, 4640)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(1104, 2068), (1104, 2096), (560, 1092), (592, 1072), (2066, 2084), (592, 1344), (560, 1296), (1216, 2096), (1044, 2116), (2084, 2306), (832, 2068), (2114, 2312), (2066, 3136), (1096, 2306), (2116, 2592), (1060, 2128), (2096, 3136), (2096, 3080), (2116, 3328), (2116, 3200), (560, 2624), (2066, 4144), (2128, 3080), (1216, 2576), (1344, 2624), (1344, 2562), (1044, 2576), (2066, 4288), (2592, 3074), (2096, 4354), (2562, 3076), (2114, 4672), (2562, 4640), (2066, 4672), (2116, 4610), (2240, 4640), (2368, 4610), (530, 3104), (1096, 2816)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[524,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[524,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[524,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[524,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(1104, 2068), (1104, 2096), (560, 1092), (592, 1072), (2066, 2084), (592, 1344), (560, 1296), (1216, 2096), (1044, 2116), (2084, 2306), (832, 2068), (2114, 2312), (2066, 3136), (1096, 2306), (2116, 2592), (1060, 2128), (2096, 3136), (2096, 3080), (2116, 3328), (2116, 3200), (560, 2624), (2066, 4144), (2128, 3080), (1216, 2576), (1344, 2624), (1344, 2562), (1044, 2576), (2066, 4288), (2592, 3074), (2096, 4354), (2562, 3076), (2114, 4672), (2562, 4640), (2066, 4672), (2116, 4610), (2240, 4640), (2368, 4610), (530, 3104), (1096, 2816)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
