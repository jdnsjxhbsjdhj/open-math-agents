import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(524, 656), (324, 784), (2114, 2564), (772, 2306), (2060, 2336), (578, 2592), (2240, 2336), (2114, 4356), (2114, 4616)]

private def group2 : List (Nat × Nat) := [(770, 2060), (322, 656), (196, 832), (76, 2192), (322, 2562), (644, 2562), (324, 2624), (578, 3074), (2114, 4610), (2624, 3200), (2306, 4736)]

private def group3 : List (Nat × Nat) := [(322, 584), (578, 1216), (770, 1312), (2114, 2180), (196, 2306), (2336, 2562), (2180, 4288), (2306, 4384), (2336, 4416), (2240, 4640)]

private def group4 : List (Nat × Nat) := [(772, 2066), (578, 1104), (324, 800), (580, 2320), (2240, 2562), (832, 2564), (578, 2816), (2180, 4610), (800, 3136)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(524, 656), (770, 2060), (322, 584), (772, 2066), (578, 1104), (578, 1216), (322, 656), (324, 784), (196, 832), (324, 800), (770, 1312), (2114, 2564), (772, 2306), (76, 2192), (580, 2320), (2114, 2180), (2060, 2336), (2240, 2562), (196, 2306), (322, 2562), (644, 2562), (2336, 2562), (832, 2564), (578, 2592), (578, 2816), (2240, 2336), (2180, 4288), (324, 2624), (578, 3074), (2306, 4384), (2114, 4356), (2114, 4610), (2180, 4610), (2336, 4416), (2114, 4616), (2624, 3200), (800, 3136), (2240, 4640), (2306, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(524, 656), (770, 2060), (322, 584), (772, 2066), (578, 1104), (578, 1216), (322, 656), (324, 784), (196, 832), (324, 800), (770, 1312), (2114, 2564), (772, 2306), (76, 2192), (580, 2320), (2114, 2180), (2060, 2336), (2240, 2562), (196, 2306), (322, 2562), (644, 2562), (2336, 2562), (832, 2564), (578, 2592), (578, 2816), (2240, 2336), (2180, 4288), (324, 2624), (578, 3074), (2306, 4384), (2114, 4356), (2114, 4610), (2180, 4610), (2336, 4416), (2114, 4616), (2624, 3200), (800, 3136), (2240, 4640), (2306, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
