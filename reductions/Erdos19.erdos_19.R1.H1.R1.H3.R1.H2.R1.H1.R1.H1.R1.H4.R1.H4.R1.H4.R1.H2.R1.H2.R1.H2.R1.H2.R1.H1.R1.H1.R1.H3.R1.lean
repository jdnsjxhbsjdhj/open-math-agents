import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

private noncomputable def Need : (Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.tail_pair_spec

private def keys1 : List (Nat × Nat) := [(532, 2084), (2060, 2576), (532, 2240), (2060, 4164), (2060, 4176), (2060, 4116), (2060, 4416)]
theorem keys1_eq : keys1 = [(532, 2084), (2060, 2576), (532, 2240), (2060, 4164), (2060, 4176), (2060, 4116), (2060, 4416)] := rfl
def H1 : Prop := ∀ k ∈ keys1, Need k

private def keys2 : List (Nat × Nat) := [(532, 2060), (2060, 2128), (532, 1344), (2060, 2368), (532, 2368), (532, 2562)]
theorem keys2_eq : keys2 = [(532, 2060), (2060, 2128), (532, 1344), (2060, 2368), (532, 2368), (532, 2562)] := rfl
def H2 : Prop := ∀ k ∈ keys2, Need k

private def keys3 : List (Nat × Nat) := [(532, 1092), (532, 2116), (2060, 2592), (2060, 2240), (2060, 2066), (532, 2624), (532, 3074), (532, 3076), (532, 3104), (532, 3136), (532, 6146), (532, 6148), (532, 6176), (532, 6208), (532, 6656), (532, 7168), (2060, 4114), (2060, 4132), (2060, 4144), (2060, 4168), (2060, 4288), (2060, 4610), (2060, 4612), (2060, 4616), (2060, 4624), (2060, 4640), (2060, 4672), (2060, 6146), (2060, 6160), (2060, 6176), (2060, 6208), (2060, 6656)]
theorem keys3_eq : keys3 = [(532, 1092), (532, 2116), (2060, 2592), (2060, 2240), (2060, 2066), (532, 2624), (532, 3074), (532, 3076), (532, 3104), (532, 3136), (532, 6146), (532, 6148), (532, 6176), (532, 6208), (532, 6656), (532, 7168), (2060, 4114), (2060, 4132), (2060, 4144), (2060, 4168), (2060, 4288), (2060, 4610), (2060, 4612), (2060, 4616), (2060, 4624), (2060, 4640), (2060, 4672), (2060, 6146), (2060, 6160), (2060, 6176), (2060, 6208), (2060, 6656)] := rfl
def H3 : Prop := ∀ k ∈ keys3, Need k

private def keys4 : List (Nat × Nat) := [(532, 2114), (2060, 2096), (532, 832), (2060, 2562), (2060, 2624), (532, 2592)]
theorem keys4_eq : keys4 = [(532, 2114), (2060, 2096), (532, 832), (2060, 2562), (2060, 2624), (532, 2592)] := rfl
def H4 : Prop := ∀ k ∈ keys4, Need k

set_option maxRecDepth 24000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.tail_of_pairs
  intro key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.valid_tails_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.tail_pair_spec key).mp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4 (532, 832) (by decide)
  · exact h3 (532, 1092) (by decide)
  · exact h2 (532, 1344) (by decide)
  · exact h2 (532, 2060) (by decide)
  · exact h1 (532, 2084) (by decide)
  · exact h4 (532, 2114) (by decide)
  · exact h3 (532, 2116) (by decide)
  · exact h1 (532, 2240) (by decide)
  · exact h2 (532, 2368) (by decide)
  · exact h2 (532, 2562) (by decide)
  · exact h4 (532, 2592) (by decide)
  · exact h3 (532, 2624) (by decide)
  · exact h3 (532, 3074) (by decide)
  · exact h3 (532, 3076) (by decide)
  · exact h3 (532, 3104) (by decide)
  · exact h3 (532, 3136) (by decide)
  · exact h3 (532, 6146) (by decide)
  · exact h3 (532, 6148) (by decide)
  · exact h3 (532, 6176) (by decide)
  · exact h3 (532, 6208) (by decide)
  · exact h3 (532, 6656) (by decide)
  · exact h3 (532, 7168) (by decide)
  · exact h3 (2060, 2066) (by decide)
  · exact h4 (2060, 2096) (by decide)
  · exact h2 (2060, 2128) (by decide)
  · exact h3 (2060, 2240) (by decide)
  · exact h2 (2060, 2368) (by decide)
  · exact h4 (2060, 2562) (by decide)
  · exact h1 (2060, 2576) (by decide)
  · exact h3 (2060, 2592) (by decide)
  · exact h4 (2060, 2624) (by decide)
  · exact h3 (2060, 4114) (by decide)
  · exact h1 (2060, 4116) (by decide)
  · exact h3 (2060, 4132) (by decide)
  · exact h3 (2060, 4144) (by decide)
  · exact h1 (2060, 4164) (by decide)
  · exact h3 (2060, 4168) (by decide)
  · exact h1 (2060, 4176) (by decide)
  · exact h3 (2060, 4288) (by decide)
  · exact h1 (2060, 4416) (by decide)
  · exact h3 (2060, 4610) (by decide)
  · exact h3 (2060, 4612) (by decide)
  · exact h3 (2060, 4616) (by decide)
  · exact h3 (2060, 4624) (by decide)
  · exact h3 (2060, 4640) (by decide)
  · exact h3 (2060, 4672) (by decide)
  · exact h3 (2060, 6146) (by decide)
  · exact h3 (2060, 6160) (by decide)
  · exact h3 (2060, 6176) (by decide)
  · exact h3 (2060, 6208) (by decide)
  · exact h3 (2060, 6656) (by decide)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! Erdős 19 degree-five star branch. -/
