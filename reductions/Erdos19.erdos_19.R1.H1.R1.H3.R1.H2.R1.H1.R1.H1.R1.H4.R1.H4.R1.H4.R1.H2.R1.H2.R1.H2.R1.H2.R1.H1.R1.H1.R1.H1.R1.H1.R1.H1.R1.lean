import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(324, 524), (196, 800), (324, 2066), (772, 2336), (76, 2180), (580, 2576), (2116, 4288), (2060, 4384), (772, 3080), (2592, 4672)]

private def group2 : List (Nat × Nat) := [(578, 2066), (324, 776), (644, 1288), (578, 2320), (770, 1288), (76, 2306), (2308, 2688), (772, 3104), (2116, 4736)]

private def group3 : List (Nat × Nat) := [(580, 800), (524, 1168), (772, 2192), (2060, 2624), (2114, 2312), (2306, 2624), (2564, 3104), (832, 3074), (2592, 3136), (800, 3104)]

private def group4 : List (Nat × Nat) := [(578, 2116), (580, 1216), (704, 1284), (800, 2306), (2116, 2306), (196, 268), (800, 2624), (2116, 4368), (580, 3104), (772, 3136)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(324, 524), (578, 2066), (580, 800), (578, 2116), (580, 1216), (524, 1168), (324, 776), (196, 800), (704, 1284), (644, 1288), (772, 2192), (324, 2066), (800, 2306), (2060, 2624), (578, 2320), (772, 2336), (770, 1288), (2114, 2312), (2116, 2306), (76, 2180), (196, 268), (2306, 2624), (580, 2576), (76, 2306), (2308, 2688), (800, 2624), (2116, 4288), (2564, 3104), (832, 3074), (2060, 4384), (2116, 4368), (772, 3080), (2592, 3136), (580, 3104), (772, 3104), (800, 3104), (772, 3136), (2592, 4672), (2116, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(324, 524), (578, 2066), (580, 800), (578, 2116), (580, 1216), (524, 1168), (324, 776), (196, 800), (704, 1284), (644, 1288), (772, 2192), (324, 2066), (800, 2306), (2060, 2624), (578, 2320), (772, 2336), (770, 1288), (2114, 2312), (2116, 2306), (76, 2180), (196, 268), (2306, 2624), (580, 2576), (76, 2306), (2308, 2688), (800, 2624), (2116, 4288), (2564, 3104), (832, 3074), (2060, 4384), (2116, 4368), (772, 3080), (2592, 3136), (580, 3104), (772, 3104), (800, 3104), (772, 3136), (2592, 4672), (2116, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
