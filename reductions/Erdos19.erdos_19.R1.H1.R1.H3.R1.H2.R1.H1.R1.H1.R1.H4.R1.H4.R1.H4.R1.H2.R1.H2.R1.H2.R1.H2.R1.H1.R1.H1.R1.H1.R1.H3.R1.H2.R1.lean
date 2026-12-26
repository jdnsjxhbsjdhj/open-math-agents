import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(524, 704), (772, 2128), (578, 2306), (580, 2308), (322, 784), (772, 2592), (196, 2576), (2114, 4384), (580, 3200), (2308, 4736)]

private def group2 : List (Nat × Nat) := [(76, 656), (704, 2116), (76, 592), (2116, 2568), (2308, 2568), (770, 2564), (324, 2576), (2306, 4610), (2116, 4640)]

private def group3 : List (Nat × Nat) := [(578, 784), (832, 2116), (644, 1296), (2114, 2592), (322, 2128), (770, 2576), (800, 2688), (578, 3076), (2562, 4736), (2060, 4624)]

private def group4 : List (Nat × Nat) := [(644, 776), (772, 2116), (524, 2192), (2060, 2114), (800, 2240), (322, 2116), (2368, 2688), (800, 3074), (770, 3088), (322, 2576)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(524, 704), (76, 656), (578, 784), (644, 776), (772, 2116), (832, 2116), (704, 2116), (772, 2128), (524, 2192), (644, 1296), (76, 592), (578, 2306), (580, 2308), (2060, 2114), (2116, 2568), (2114, 2592), (322, 784), (800, 2240), (322, 2128), (2308, 2568), (770, 2564), (322, 2116), (770, 2576), (772, 2592), (196, 2576), (324, 2576), (800, 2688), (2368, 2688), (800, 3074), (578, 3076), (2114, 4384), (2306, 4610), (770, 3088), (2562, 4736), (322, 2576), (2060, 4624), (2116, 4640), (580, 3200), (2308, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(524, 704), (76, 656), (578, 784), (644, 776), (772, 2116), (832, 2116), (704, 2116), (772, 2128), (524, 2192), (644, 1296), (76, 592), (578, 2306), (580, 2308), (2060, 2114), (2116, 2568), (2114, 2592), (322, 784), (800, 2240), (322, 2128), (2308, 2568), (770, 2564), (322, 2116), (770, 2576), (772, 2592), (196, 2576), (324, 2576), (800, 2688), (2368, 2688), (800, 3074), (578, 3076), (2114, 4384), (2306, 4610), (770, 3088), (2562, 4736), (322, 2576), (2060, 4624), (2116, 4640), (580, 3200), (2308, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
