import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(196, 530), (644, 2128), (524, 2240), (704, 1312), (2116, 2592), (2368, 2562), (2060, 4162), (2116, 4384), (2308, 4610), (2336, 4736)]

private def group2 : List (Nat × Nat) := [(196, 584), (76, 776), (2060, 2562), (832, 2306), (2060, 2306), (324, 2568), (772, 2624), (644, 3104), (2240, 4672)]

private def group3 : List (Nat × Nat) := [(580, 776), (524, 1092), (772, 1312), (772, 2320), (2180, 2306), (578, 2564), (2336, 2624), (2306, 4416), (524, 3104), (2624, 3328)]

private def group4 : List (Nat × Nat) := [(644, 2066), (578, 1092), (770, 1344), (76, 208), (2116, 2320), (644, 2568), (2564, 3328), (644, 3074), (644, 3080), (2306, 4640)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(196, 530), (196, 584), (580, 776), (644, 2066), (578, 1092), (524, 1092), (76, 776), (644, 2128), (770, 1344), (772, 1312), (524, 2240), (2060, 2562), (832, 2306), (76, 208), (772, 2320), (704, 1312), (2060, 2306), (2116, 2592), (2116, 2320), (2180, 2306), (578, 2564), (644, 2568), (2368, 2562), (324, 2568), (772, 2624), (2336, 2624), (2060, 4162), (2564, 3328), (644, 3074), (2306, 4416), (2116, 4384), (644, 3080), (2308, 4610), (524, 3104), (644, 3104), (2624, 3328), (2306, 4640), (2240, 4672), (2336, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(196, 530), (196, 584), (580, 776), (644, 2066), (578, 1092), (524, 1092), (76, 776), (644, 2128), (770, 1344), (772, 1312), (524, 2240), (2060, 2562), (832, 2306), (76, 208), (772, 2320), (704, 1312), (2060, 2306), (2116, 2592), (2116, 2320), (2180, 2306), (578, 2564), (644, 2568), (2368, 2562), (324, 2568), (772, 2624), (2336, 2624), (2060, 4162), (2564, 3328), (644, 3074), (2306, 4416), (2116, 4384), (644, 3080), (2308, 4610), (524, 3104), (644, 3104), (2624, 3328), (2306, 4640), (2240, 4672), (2336, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
