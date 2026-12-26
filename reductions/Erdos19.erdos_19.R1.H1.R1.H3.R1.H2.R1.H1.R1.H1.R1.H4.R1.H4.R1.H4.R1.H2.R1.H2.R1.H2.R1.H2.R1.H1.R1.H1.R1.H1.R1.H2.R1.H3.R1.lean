import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(322, 530), (772, 1344), (770, 1284), (2116, 2576), (524, 2368), (832, 2336), (76, 2576), (2060, 4360), (2562, 4672), (832, 3104)]

private def group2 : List (Nat × Nat) := [(524, 800), (196, 776), (322, 2066), (644, 2306), (772, 2368), (196, 2568), (76, 2568), (2180, 4624), (2114, 4640)]

private def group3 : List (Nat × Nat) := [(578, 776), (580, 2128), (800, 2180), (800, 2308), (2116, 2312), (2240, 2306), (2562, 3200), (2180, 4416), (2180, 4612), (2114, 4736), (2624, 4736)]

private def group4 : List (Nat × Nat) := [(644, 832), (578, 2120), (644, 1344), (196, 2192), (76, 2312), (2306, 2592), (2060, 4228), (580, 3076), (644, 3088), (578, 3200)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(322, 530), (524, 800), (578, 776), (644, 832), (578, 2120), (580, 2128), (196, 776), (772, 1344), (644, 1344), (770, 1284), (800, 2180), (322, 2066), (644, 2306), (196, 2192), (800, 2308), (2116, 2576), (772, 2368), (524, 2368), (2116, 2312), (76, 2312), (2306, 2592), (2240, 2306), (832, 2336), (196, 2568), (76, 2568), (2562, 3200), (2060, 4228), (76, 2576), (2060, 4360), (580, 3076), (2180, 4416), (2180, 4612), (644, 3088), (2562, 4672), (2180, 4624), (832, 3104), (2114, 4640), (578, 3200), (2114, 4736), (2624, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(322, 530), (524, 800), (578, 776), (644, 832), (578, 2120), (580, 2128), (196, 776), (772, 1344), (644, 1344), (770, 1284), (800, 2180), (322, 2066), (644, 2306), (196, 2192), (800, 2308), (2116, 2576), (772, 2368), (524, 2368), (2116, 2312), (76, 2312), (2306, 2592), (2240, 2306), (832, 2336), (196, 2568), (76, 2568), (2562, 3200), (2060, 4228), (76, 2576), (2060, 4360), (580, 3076), (2180, 4416), (2180, 4612), (644, 3088), (2562, 4672), (2180, 4624), (832, 3104), (2114, 4640), (578, 3200), (2114, 4736), (2624, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
