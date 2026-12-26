import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Divide the current prefix certificates into smaller groups. -/
namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
private noncomputable def NeedPath : (Nat × List Nat) → Prop :=
  Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.prefix_path_spec

private def group1 : List (Nat × Nat) := [(196, 578), (770, 2128), (76, 274), (644, 2336), (2114, 2816), (704, 2564), (2562, 3104), (2240, 4356), (2116, 4624), (2060, 4640)]

private def group2 : List (Nat × Nat) := [(324, 584), (580, 2180), (196, 2066), (76, 772), (770, 2368), (644, 2592), (580, 2816), (580, 3088), (2308, 4624)]

private def group3 : List (Nat × Nat) := [(324, 644), (644, 2114), (196, 2060), (644, 2312), (322, 2192), (2180, 2816), (322, 2568), (770, 3074), (2116, 4612), (770, 3200)]

private def group4 : List (Nat × Nat) := [(324, 656), (772, 2114), (580, 1284), (578, 2312), (196, 2308), (2308, 2576), (324, 2592), (2308, 4416), (2592, 3328), (2060, 4736)]

set_option maxRecDepth 20000 in
private theorem partition :
    ([(196, 578), (324, 584), (324, 644), (324, 656), (772, 2114), (644, 2114), (580, 2180), (770, 2128), (580, 1284), (76, 274), (196, 2060), (196, 2066), (76, 772), (578, 2312), (644, 2312), (644, 2336), (770, 2368), (2114, 2816), (196, 2308), (322, 2192), (2180, 2816), (2308, 2576), (704, 2564), (644, 2592), (580, 2816), (2562, 3104), (324, 2592), (322, 2568), (770, 3074), (2308, 4416), (2240, 4356), (2116, 4612), (580, 3088), (2592, 3328), (2116, 4624), (2308, 4624), (2060, 4640), (770, 3200), (2060, 4736)] : List (Nat × Nat)).all (fun k => (group1.contains k || (group2.contains k || (group3.contains k || group4.contains k)))) = true := by
  decide +kernel

def H1 : Prop := ∀ k ∈ group1, NeedPath (0,[52,k.1,k.2])

def H2 : Prop := ∀ k ∈ group2, NeedPath (0,[52,k.1,k.2])

def H3 : Prop := ∀ k ∈ group3, NeedPath (0,[52,k.1,k.2])

def H4 : Prop := ∀ k ∈ group4, NeedPath (0,[52,k.1,k.2])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  intro k hk
  change k ∈ ([(196, 578), (324, 584), (324, 644), (324, 656), (772, 2114), (644, 2114), (580, 2180), (770, 2128), (580, 1284), (76, 274), (196, 2060), (196, 2066), (76, 772), (578, 2312), (644, 2312), (644, 2336), (770, 2368), (2114, 2816), (196, 2308), (322, 2192), (2180, 2816), (2308, 2576), (704, 2564), (644, 2592), (580, 2816), (2562, 3104), (324, 2592), (322, 2568), (770, 3074), (2308, 4416), (2240, 4356), (2116, 4612), (580, 3088), (2592, 3328), (2116, 4624), (2308, 4624), (2060, 4640), (770, 3200), (2060, 4736)] : List (Nat × Nat)) at hk
  have hc := List.all_eq_true.mp partition _ hk
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with h | h | h | h
  · exact h1 k h
  · exact h2 k h
  · exact h3 k h
  · exact h4 k h

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
