import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-! Verify the complete outside-star mask branch. -/

namespace OutsideLastPlanBranch1

private noncomputable def Need : (Nat × Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec

private def group1 : List (Nat × Nat × Nat) := [(532, 2084, 2114), (532, 2084, 2368), (532, 2084, 2568), (532, 2084, 2688), (532, 2084, 3088), (532, 2084, 4164), (532, 2240, 2592), (532, 2084, 4288), (532, 2084, 4356), (532, 2240, 3104), (532, 2084, 4360), (2060, 2576, 4132), (2060, 2576, 4288), (532, 2084, 4864), (2060, 2576, 4640), (532, 2240, 4672), (532, 2240, 4864), (2060, 4164, 4616), (2060, 4116, 4610), (2060, 4416, 4612), (2060, 4164, 4736), (2060, 4116, 4672), (532, 2084, 4108), (532, 2084, 4144), (532, 2084, 5122), (532, 2084, 5136), (532, 2084, 5248), (532, 2084, 6152), (532, 2084, 6272), (532, 2084, 7168), (532, 2240, 2312), (532, 2240, 3080), (532, 2240, 4114), (532, 2240, 4162), (532, 2240, 4176), (532, 2240, 4354), (532, 2240, 4368), (532, 2240, 5122), (532, 2240, 5136), (532, 2240, 5248), (532, 2240, 6148), (532, 2240, 6176), (532, 2240, 7168), (2060, 2576, 3328), (2060, 2576, 4354), (2060, 2576, 4368), (2060, 2576, 4864), (2060, 2576, 5128), (2060, 2576, 5184), (2060, 2576, 6146), (2060, 2576, 6272), (2060, 4116, 4162), (2060, 4116, 4354), (2060, 4116, 4736), (2060, 4116, 5128), (2060, 4116, 5248), (2060, 4116, 6176), (2060, 4116, 6400), (2060, 4164, 4240), (2060, 4164, 4384), (2060, 4164, 5128), (2060, 4164, 5248), (2060, 4164, 6160), (2060, 4164, 6400), (2060, 4176, 4228), (2060, 4176, 4360), (2060, 4176, 5122), (2060, 4176, 5152), (2060, 4176, 6146), (2060, 4176, 6400), (2060, 4416, 4736), (2060, 4416, 5128), (2060, 4416, 5248), (2060, 4416, 6176), (2060, 4416, 7168)]
theorem group1_eq : group1 = [(532, 2084, 2114), (532, 2084, 2368), (532, 2084, 2568), (532, 2084, 2688), (532, 2084, 3088), (532, 2084, 4164), (532, 2240, 2592), (532, 2084, 4288), (532, 2084, 4356), (532, 2240, 3104), (532, 2084, 4360), (2060, 2576, 4132), (2060, 2576, 4288), (532, 2084, 4864), (2060, 2576, 4640), (532, 2240, 4672), (532, 2240, 4864), (2060, 4164, 4616), (2060, 4116, 4610), (2060, 4416, 4612), (2060, 4164, 4736), (2060, 4116, 4672), (532, 2084, 4108), (532, 2084, 4144), (532, 2084, 5122), (532, 2084, 5136), (532, 2084, 5248), (532, 2084, 6152), (532, 2084, 6272), (532, 2084, 7168), (532, 2240, 2312), (532, 2240, 3080), (532, 2240, 4114), (532, 2240, 4162), (532, 2240, 4176), (532, 2240, 4354), (532, 2240, 4368), (532, 2240, 5122), (532, 2240, 5136), (532, 2240, 5248), (532, 2240, 6148), (532, 2240, 6176), (532, 2240, 7168), (2060, 2576, 3328), (2060, 2576, 4354), (2060, 2576, 4368), (2060, 2576, 4864), (2060, 2576, 5128), (2060, 2576, 5184), (2060, 2576, 6146), (2060, 2576, 6272), (2060, 4116, 4162), (2060, 4116, 4354), (2060, 4116, 4736), (2060, 4116, 5128), (2060, 4116, 5248), (2060, 4116, 6176), (2060, 4116, 6400), (2060, 4164, 4240), (2060, 4164, 4384), (2060, 4164, 5128), (2060, 4164, 5248), (2060, 4164, 6160), (2060, 4164, 6400), (2060, 4176, 4228), (2060, 4176, 4360), (2060, 4176, 5122), (2060, 4176, 5152), (2060, 4176, 6146), (2060, 4176, 6400), (2060, 4416, 4736), (2060, 4416, 5128), (2060, 4416, 5248), (2060, 4416, 6176), (2060, 4416, 7168)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(532, 2084, 2120), (532, 2084, 2312), (532, 2084, 2562), (532, 2084, 2192), (532, 2084, 3080), (532, 2084, 3200), (532, 2240, 3076), (532, 2084, 4162), (2060, 2576, 4164), (532, 2084, 4368), (532, 2084, 4416), (532, 2240, 4416), (532, 2084, 4610), (532, 2084, 4672), (2060, 2576, 4162), (2060, 4164, 4368), (2060, 2576, 4612), (2060, 4176, 4612), (2060, 4164, 4624), (2060, 4116, 4616), (2060, 4164, 4640), (2060, 4416, 4640)]
theorem group2_eq : group2 = [(532, 2084, 2120), (532, 2084, 2312), (532, 2084, 2562), (532, 2084, 2192), (532, 2084, 3080), (532, 2084, 3200), (532, 2240, 3076), (532, 2084, 4162), (2060, 2576, 4164), (532, 2084, 4368), (532, 2084, 4416), (532, 2240, 4416), (532, 2084, 4610), (532, 2084, 4672), (2060, 2576, 4162), (2060, 4164, 4368), (2060, 2576, 4612), (2060, 4176, 4612), (2060, 4164, 4624), (2060, 4116, 4616), (2060, 4164, 4640), (2060, 4416, 4640)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(532, 2084, 2128), (532, 2084, 2306), (532, 2084, 2624), (2060, 2576, 3136), (2060, 2576, 3104), (532, 2084, 3328), (532, 2240, 3074), (532, 2084, 4168), (2060, 2576, 4176), (532, 2084, 4384), (2060, 2576, 4116), (2060, 2576, 4168), (532, 2084, 4640), (532, 2084, 4736), (2060, 2576, 4114), (532, 2240, 4736), (2060, 2576, 4616), (2060, 2576, 4610), (2060, 4176, 4610), (2060, 4416, 4610), (2060, 4176, 4640), (2060, 4176, 4736), (532, 2084, 4114), (532, 2084, 4228), (532, 2084, 5124), (532, 2084, 5152), (532, 2084, 5376), (532, 2084, 6160), (532, 2084, 6400), (532, 2240, 2306), (532, 2240, 2320), (532, 2240, 3088), (532, 2240, 4132), (532, 2240, 4164), (532, 2240, 4228), (532, 2240, 4356), (532, 2240, 4384), (532, 2240, 5124), (532, 2240, 5152), (532, 2240, 5376), (532, 2240, 6152), (532, 2240, 6400), (2060, 2576, 3074), (2060, 2576, 4228), (2060, 2576, 4356), (2060, 2576, 4384), (2060, 2576, 5122), (2060, 2576, 5136), (2060, 2576, 5248), (2060, 2576, 6176), (2060, 2576, 6400), (2060, 4116, 4168), (2060, 4116, 4360), (2060, 4116, 4864), (2060, 4116, 5152), (2060, 4116, 5376), (2060, 4116, 6208), (2060, 4116, 6656), (2060, 4164, 4354), (2060, 4164, 4864), (2060, 4164, 5136), (2060, 4164, 5376), (2060, 4164, 6176), (2060, 4164, 6656), (2060, 4176, 4354), (2060, 4176, 4384), (2060, 4176, 5124), (2060, 4176, 5248), (2060, 4176, 6176), (2060, 4176, 6656), (2060, 4416, 5122), (2060, 4416, 5136), (2060, 4416, 6146), (2060, 4416, 6272)]
theorem group3_eq : group3 = [(532, 2084, 2128), (532, 2084, 2306), (532, 2084, 2624), (2060, 2576, 3136), (2060, 2576, 3104), (532, 2084, 3328), (532, 2240, 3074), (532, 2084, 4168), (2060, 2576, 4176), (532, 2084, 4384), (2060, 2576, 4116), (2060, 2576, 4168), (532, 2084, 4640), (532, 2084, 4736), (2060, 2576, 4114), (532, 2240, 4736), (2060, 2576, 4616), (2060, 2576, 4610), (2060, 4176, 4610), (2060, 4416, 4610), (2060, 4176, 4640), (2060, 4176, 4736), (532, 2084, 4114), (532, 2084, 4228), (532, 2084, 5124), (532, 2084, 5152), (532, 2084, 5376), (532, 2084, 6160), (532, 2084, 6400), (532, 2240, 2306), (532, 2240, 2320), (532, 2240, 3088), (532, 2240, 4132), (532, 2240, 4164), (532, 2240, 4228), (532, 2240, 4356), (532, 2240, 4384), (532, 2240, 5124), (532, 2240, 5152), (532, 2240, 5376), (532, 2240, 6152), (532, 2240, 6400), (2060, 2576, 3074), (2060, 2576, 4228), (2060, 2576, 4356), (2060, 2576, 4384), (2060, 2576, 5122), (2060, 2576, 5136), (2060, 2576, 5248), (2060, 2576, 6176), (2060, 2576, 6400), (2060, 4116, 4168), (2060, 4116, 4360), (2060, 4116, 4864), (2060, 4116, 5152), (2060, 4116, 5376), (2060, 4116, 6208), (2060, 4116, 6656), (2060, 4164, 4354), (2060, 4164, 4864), (2060, 4164, 5136), (2060, 4164, 5376), (2060, 4164, 6176), (2060, 4164, 6656), (2060, 4176, 4354), (2060, 4176, 4384), (2060, 4176, 5124), (2060, 4176, 5248), (2060, 4176, 6176), (2060, 4176, 6656), (2060, 4416, 5122), (2060, 4416, 5136), (2060, 4416, 6146), (2060, 4416, 6272)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(532, 2084, 2240), (532, 2084, 2320), (532, 2084, 2816), (532, 2084, 3074), (532, 2084, 3136), (532, 2240, 2562), (532, 2240, 2816), (532, 2084, 4176), (532, 2240, 2336), (532, 2240, 3328), (532, 2084, 4354), (2060, 2576, 4144), (2060, 2576, 4416), (532, 2084, 4616), (532, 2240, 4610), (2060, 2576, 4672), (532, 2240, 4640), (2060, 4164, 4610), (2060, 4116, 4416), (2060, 4176, 4616), (2060, 4116, 4640), (2060, 4416, 4616), (2060, 4416, 4624), (532, 2084, 4240), (532, 2084, 5128), (532, 2084, 5184), (532, 2084, 6146), (532, 2084, 6208), (532, 2084, 6656), (532, 2240, 2308), (532, 2240, 2568), (532, 2240, 4108), (532, 2240, 4144), (532, 2240, 4168), (532, 2240, 4240), (532, 2240, 4360), (532, 2240, 4616), (532, 2240, 5128), (532, 2240, 5184), (532, 2240, 6146), (532, 2240, 6160), (532, 2240, 6656), (2060, 2576, 3200), (2060, 2576, 4240), (2060, 2576, 4360), (2060, 2576, 4736), (2060, 2576, 5124), (2060, 2576, 5152), (2060, 2576, 5376), (2060, 2576, 6208), (2060, 2576, 7168), (2060, 4116, 4288), (2060, 4116, 4384), (2060, 4116, 5122), (2060, 4116, 5184), (2060, 4116, 6146), (2060, 4116, 6272), (2060, 4116, 7168), (2060, 4164, 4360), (2060, 4164, 5122), (2060, 4164, 5152), (2060, 4164, 6146), (2060, 4164, 6272), (2060, 4164, 7168), (2060, 4176, 4356), (2060, 4176, 4864), (2060, 4176, 5128), (2060, 4176, 5376), (2060, 4176, 6272), (2060, 4176, 7168), (2060, 4416, 5124), (2060, 4416, 5152), (2060, 4416, 6160), (2060, 4416, 6656)]
theorem group4_eq : group4 = [(532, 2084, 2240), (532, 2084, 2320), (532, 2084, 2816), (532, 2084, 3074), (532, 2084, 3136), (532, 2240, 2562), (532, 2240, 2816), (532, 2084, 4176), (532, 2240, 2336), (532, 2240, 3328), (532, 2084, 4354), (2060, 2576, 4144), (2060, 2576, 4416), (532, 2084, 4616), (532, 2240, 4610), (2060, 2576, 4672), (532, 2240, 4640), (2060, 4164, 4610), (2060, 4116, 4416), (2060, 4176, 4616), (2060, 4116, 4640), (2060, 4416, 4616), (2060, 4416, 4624), (532, 2084, 4240), (532, 2084, 5128), (532, 2084, 5184), (532, 2084, 6146), (532, 2084, 6208), (532, 2084, 6656), (532, 2240, 2308), (532, 2240, 2568), (532, 2240, 4108), (532, 2240, 4144), (532, 2240, 4168), (532, 2240, 4240), (532, 2240, 4360), (532, 2240, 4616), (532, 2240, 5128), (532, 2240, 5184), (532, 2240, 6146), (532, 2240, 6160), (532, 2240, 6656), (2060, 2576, 3200), (2060, 2576, 4240), (2060, 2576, 4360), (2060, 2576, 4736), (2060, 2576, 5124), (2060, 2576, 5152), (2060, 2576, 5376), (2060, 2576, 6208), (2060, 2576, 7168), (2060, 4116, 4288), (2060, 4116, 4384), (2060, 4116, 5122), (2060, 4116, 5184), (2060, 4116, 6146), (2060, 4116, 6272), (2060, 4116, 7168), (2060, 4164, 4360), (2060, 4164, 5122), (2060, 4164, 5152), (2060, 4164, 6146), (2060, 4164, 6272), (2060, 4164, 7168), (2060, 4176, 4356), (2060, 4176, 4864), (2060, 4176, 5128), (2060, 4176, 5376), (2060, 4176, 6272), (2060, 4176, 7168), (2060, 4416, 5124), (2060, 4416, 5152), (2060, 4416, 6160), (2060, 4416, 6656)] := rfl

private def H1 : Prop := ∀ key ∈ group1, Need key

private def H2 : Prop := ∀ key ∈ group2, Need key

private def H3 : Prop := ∀ key ∈ group3, Need key

private def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.keys1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.tail_pair_spec key).mpr
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 532 2084
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool532_2084] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2114)).mp (h1 (532, 2084, 2114) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2120)).mp (h2 (532, 2084, 2120) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2128)).mp (h3 (532, 2084, 2128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2192)).mp (h2 (532, 2084, 2192) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2240)).mp (h4 (532, 2084, 2240) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2306)).mp (h3 (532, 2084, 2306) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2312)).mp (h2 (532, 2084, 2312) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2320)).mp (h4 (532, 2084, 2320) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2368)).mp (h1 (532, 2084, 2368) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2562)).mp (h2 (532, 2084, 2562) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2568)).mp (h1 (532, 2084, 2568) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2624)).mp (h3 (532, 2084, 2624) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2688)).mp (h1 (532, 2084, 2688) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2816)).mp (h4 (532, 2084, 2816) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3074)).mp (h4 (532, 2084, 3074) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3080)).mp (h2 (532, 2084, 3080) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3088)).mp (h1 (532, 2084, 3088) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3136)).mp (h4 (532, 2084, 3136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3200)).mp (h2 (532, 2084, 3200) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3328)).mp (h3 (532, 2084, 3328) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4108)).mp (h1 (532, 2084, 4108) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4114)).mp (h3 (532, 2084, 4114) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4144)).mp (h1 (532, 2084, 4144) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4162)).mp (h2 (532, 2084, 4162) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4164)).mp (h1 (532, 2084, 4164) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4168)).mp (h3 (532, 2084, 4168) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4176)).mp (h4 (532, 2084, 4176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4228)).mp (h3 (532, 2084, 4228) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4240)).mp (h4 (532, 2084, 4240) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4288)).mp (h1 (532, 2084, 4288) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4354)).mp (h4 (532, 2084, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4356)).mp (h1 (532, 2084, 4356) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4360)).mp (h1 (532, 2084, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4368)).mp (h2 (532, 2084, 4368) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4384)).mp (h3 (532, 2084, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4416)).mp (h2 (532, 2084, 4416) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4610)).mp (h2 (532, 2084, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4616)).mp (h4 (532, 2084, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4640)).mp (h3 (532, 2084, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4672)).mp (h2 (532, 2084, 4672) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4736)).mp (h3 (532, 2084, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4864)).mp (h1 (532, 2084, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5122)).mp (h1 (532, 2084, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5124)).mp (h3 (532, 2084, 5124) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5128)).mp (h4 (532, 2084, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5136)).mp (h1 (532, 2084, 5136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5152)).mp (h3 (532, 2084, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5184)).mp (h4 (532, 2084, 5184) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5248)).mp (h1 (532, 2084, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5376)).mp (h3 (532, 2084, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6146)).mp (h4 (532, 2084, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6152)).mp (h1 (532, 2084, 6152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6160)).mp (h3 (532, 2084, 6160) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6208)).mp (h4 (532, 2084, 6208) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6272)).mp (h1 (532, 2084, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6400)).mp (h3 (532, 2084, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6656)).mp (h4 (532, 2084, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 7168)).mp (h1 (532, 2084, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 2060 2576
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool2060_2576] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3074)).mp (h3 (2060, 2576, 3074) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3104)).mp (h3 (2060, 2576, 3104) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3136)).mp (h3 (2060, 2576, 3136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3200)).mp (h4 (2060, 2576, 3200) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3328)).mp (h1 (2060, 2576, 3328) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4114)).mp (h3 (2060, 2576, 4114) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4116)).mp (h3 (2060, 2576, 4116) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4132)).mp (h1 (2060, 2576, 4132) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4144)).mp (h4 (2060, 2576, 4144) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4162)).mp (h2 (2060, 2576, 4162) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4164)).mp (h2 (2060, 2576, 4164) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4168)).mp (h3 (2060, 2576, 4168) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4176)).mp (h3 (2060, 2576, 4176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4228)).mp (h3 (2060, 2576, 4228) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4240)).mp (h4 (2060, 2576, 4240) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4288)).mp (h1 (2060, 2576, 4288) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4354)).mp (h1 (2060, 2576, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4356)).mp (h3 (2060, 2576, 4356) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4360)).mp (h4 (2060, 2576, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4368)).mp (h1 (2060, 2576, 4368) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4384)).mp (h3 (2060, 2576, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4416)).mp (h4 (2060, 2576, 4416) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4610)).mp (h3 (2060, 2576, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4612)).mp (h2 (2060, 2576, 4612) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4616)).mp (h3 (2060, 2576, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4640)).mp (h1 (2060, 2576, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4672)).mp (h4 (2060, 2576, 4672) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4736)).mp (h4 (2060, 2576, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4864)).mp (h1 (2060, 2576, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5122)).mp (h3 (2060, 2576, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5124)).mp (h4 (2060, 2576, 5124) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5128)).mp (h1 (2060, 2576, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5136)).mp (h3 (2060, 2576, 5136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5152)).mp (h4 (2060, 2576, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5184)).mp (h1 (2060, 2576, 5184) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5248)).mp (h3 (2060, 2576, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5376)).mp (h4 (2060, 2576, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6146)).mp (h1 (2060, 2576, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6176)).mp (h3 (2060, 2576, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6208)).mp (h4 (2060, 2576, 6208) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6272)).mp (h1 (2060, 2576, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6400)).mp (h3 (2060, 2576, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 7168)).mp (h4 (2060, 2576, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 532 2240
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool532_2240] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2306)).mp (h3 (532, 2240, 2306) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2308)).mp (h4 (532, 2240, 2308) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2312)).mp (h1 (532, 2240, 2312) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2320)).mp (h3 (532, 2240, 2320) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2336)).mp (h4 (532, 2240, 2336) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2562)).mp (h4 (532, 2240, 2562) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2568)).mp (h4 (532, 2240, 2568) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2592)).mp (h1 (532, 2240, 2592) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2816)).mp (h4 (532, 2240, 2816) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3074)).mp (h3 (532, 2240, 3074) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3076)).mp (h2 (532, 2240, 3076) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3080)).mp (h1 (532, 2240, 3080) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3088)).mp (h3 (532, 2240, 3088) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3104)).mp (h1 (532, 2240, 3104) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3328)).mp (h4 (532, 2240, 3328) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4108)).mp (h4 (532, 2240, 4108) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4114)).mp (h1 (532, 2240, 4114) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4132)).mp (h3 (532, 2240, 4132) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4144)).mp (h4 (532, 2240, 4144) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4162)).mp (h1 (532, 2240, 4162) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4164)).mp (h3 (532, 2240, 4164) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4168)).mp (h4 (532, 2240, 4168) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4176)).mp (h1 (532, 2240, 4176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4228)).mp (h3 (532, 2240, 4228) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4240)).mp (h4 (532, 2240, 4240) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4354)).mp (h1 (532, 2240, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4356)).mp (h3 (532, 2240, 4356) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4360)).mp (h4 (532, 2240, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4368)).mp (h1 (532, 2240, 4368) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4384)).mp (h3 (532, 2240, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4416)).mp (h2 (532, 2240, 4416) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4610)).mp (h4 (532, 2240, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4616)).mp (h4 (532, 2240, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4640)).mp (h4 (532, 2240, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4672)).mp (h1 (532, 2240, 4672) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4736)).mp (h3 (532, 2240, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4864)).mp (h1 (532, 2240, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5122)).mp (h1 (532, 2240, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5124)).mp (h3 (532, 2240, 5124) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5128)).mp (h4 (532, 2240, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5136)).mp (h1 (532, 2240, 5136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5152)).mp (h3 (532, 2240, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5184)).mp (h4 (532, 2240, 5184) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5248)).mp (h1 (532, 2240, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5376)).mp (h3 (532, 2240, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6146)).mp (h4 (532, 2240, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6148)).mp (h1 (532, 2240, 6148) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6152)).mp (h3 (532, 2240, 6152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6160)).mp (h4 (532, 2240, 6160) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6176)).mp (h1 (532, 2240, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6400)).mp (h3 (532, 2240, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6656)).mp (h4 (532, 2240, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 7168)).mp (h1 (532, 2240, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 2060 4164
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool2060_4164] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4240)).mp (h1 (2060, 4164, 4240) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4354)).mp (h3 (2060, 4164, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4360)).mp (h4 (2060, 4164, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4368)).mp (h2 (2060, 4164, 4368) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4384)).mp (h1 (2060, 4164, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4610)).mp (h4 (2060, 4164, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4616)).mp (h1 (2060, 4164, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4624)).mp (h2 (2060, 4164, 4624) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4640)).mp (h2 (2060, 4164, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4736)).mp (h1 (2060, 4164, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4864)).mp (h3 (2060, 4164, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5122)).mp (h4 (2060, 4164, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5128)).mp (h1 (2060, 4164, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5136)).mp (h3 (2060, 4164, 5136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5152)).mp (h4 (2060, 4164, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5248)).mp (h1 (2060, 4164, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5376)).mp (h3 (2060, 4164, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6146)).mp (h4 (2060, 4164, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6160)).mp (h1 (2060, 4164, 6160) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6176)).mp (h3 (2060, 4164, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6272)).mp (h4 (2060, 4164, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6400)).mp (h1 (2060, 4164, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6656)).mp (h3 (2060, 4164, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 7168)).mp (h4 (2060, 4164, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 2060 4176
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool2060_4176] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4228)).mp (h1 (2060, 4176, 4228) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4354)).mp (h3 (2060, 4176, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4356)).mp (h4 (2060, 4176, 4356) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4360)).mp (h1 (2060, 4176, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4384)).mp (h3 (2060, 4176, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4610)).mp (h3 (2060, 4176, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4612)).mp (h2 (2060, 4176, 4612) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4616)).mp (h4 (2060, 4176, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4640)).mp (h3 (2060, 4176, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4736)).mp (h3 (2060, 4176, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4864)).mp (h4 (2060, 4176, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5122)).mp (h1 (2060, 4176, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5124)).mp (h3 (2060, 4176, 5124) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5128)).mp (h4 (2060, 4176, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5152)).mp (h1 (2060, 4176, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5248)).mp (h3 (2060, 4176, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5376)).mp (h4 (2060, 4176, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6146)).mp (h1 (2060, 4176, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6176)).mp (h3 (2060, 4176, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6272)).mp (h4 (2060, 4176, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6400)).mp (h1 (2060, 4176, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6656)).mp (h3 (2060, 4176, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 7168)).mp (h4 (2060, 4176, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 2060 4116
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool2060_4116] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4162)).mp (h1 (2060, 4116, 4162) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4168)).mp (h3 (2060, 4116, 4168) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4288)).mp (h4 (2060, 4116, 4288) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4354)).mp (h1 (2060, 4116, 4354) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4360)).mp (h3 (2060, 4116, 4360) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4384)).mp (h4 (2060, 4116, 4384) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4416)).mp (h4 (2060, 4116, 4416) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4610)).mp (h1 (2060, 4116, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4616)).mp (h2 (2060, 4116, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4640)).mp (h4 (2060, 4116, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4672)).mp (h1 (2060, 4116, 4672) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4736)).mp (h1 (2060, 4116, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4864)).mp (h3 (2060, 4116, 4864) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5122)).mp (h4 (2060, 4116, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5128)).mp (h1 (2060, 4116, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5152)).mp (h3 (2060, 4116, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5184)).mp (h4 (2060, 4116, 5184) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5248)).mp (h1 (2060, 4116, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5376)).mp (h3 (2060, 4116, 5376) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6146)).mp (h4 (2060, 4116, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6176)).mp (h1 (2060, 4116, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6208)).mp (h3 (2060, 4116, 6208) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6272)).mp (h4 (2060, 4116, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6400)).mp (h1 (2060, 4116, 6400) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6656)).mp (h3 (2060, 4116, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 7168)).mp (h4 (2060, 4116, 7168) (by decide))
  · apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.cover_pair_third 2060 4416
    intro l hl
    rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_pool2060_4416] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4610)).mp (h3 (2060, 4416, 4610) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4612)).mp (h1 (2060, 4416, 4612) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4616)).mp (h4 (2060, 4416, 4616) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4624)).mp (h4 (2060, 4416, 4624) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4640)).mp (h2 (2060, 4416, 4640) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4736)).mp (h1 (2060, 4416, 4736) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5122)).mp (h3 (2060, 4416, 5122) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5124)).mp (h4 (2060, 4416, 5124) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5128)).mp (h1 (2060, 4416, 5128) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5136)).mp (h3 (2060, 4416, 5136) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5152)).mp (h4 (2060, 4416, 5152) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5248)).mp (h1 (2060, 4416, 5248) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6146)).mp (h3 (2060, 4416, 6146) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6160)).mp (h4 (2060, 4416, 6160) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6176)).mp (h1 (2060, 4416, 6176) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6272)).mp (h3 (2060, 4416, 6272) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6656)).mp (h4 (2060, 4416, 6656) (by decide))
    · exact (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 7168)).mp (h1 (2060, 4416, 7168) (by decide))

end OutsideLastPlanBranch1

namespace OutsideLastPlanProof1

/- Verify the four certificate sets for the outside-star mask group. -/

namespace OutsideLastPlanGroup1_1

private noncomputable def Need : (Nat × Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec

private def group1 : List (Nat × Nat × Nat) := [(532, 2084, 2114), (532, 2084, 4356), (2060, 2576, 4288), (532, 2240, 4672), (2060, 4416, 4612)]
theorem group1_eq : group1 = [(532, 2084, 2114), (532, 2084, 4356), (2060, 2576, 4288), (532, 2240, 4672), (2060, 4416, 4612)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(532, 2084, 2368), (532, 2240, 2592), (532, 2240, 3104), (2060, 2576, 4132), (2060, 4164, 4616), (2060, 4116, 4672), (532, 2084, 4144), (532, 2084, 5136), (532, 2084, 6152), (532, 2084, 7168), (532, 2240, 3080), (532, 2240, 4162), (532, 2240, 4354), (532, 2240, 5122), (532, 2240, 5248), (532, 2240, 6176), (2060, 2576, 3328), (2060, 2576, 4368), (2060, 2576, 5128), (2060, 2576, 6146), (2060, 4116, 4162), (2060, 4116, 4736), (2060, 4116, 5248), (2060, 4116, 6400), (2060, 4164, 4384), (2060, 4164, 5248), (2060, 4164, 6400), (2060, 4176, 4360), (2060, 4176, 5152), (2060, 4176, 6400), (2060, 4416, 5128), (2060, 4416, 6176)]
theorem group2_eq : group2 = [(532, 2084, 2368), (532, 2240, 2592), (532, 2240, 3104), (2060, 2576, 4132), (2060, 4164, 4616), (2060, 4116, 4672), (532, 2084, 4144), (532, 2084, 5136), (532, 2084, 6152), (532, 2084, 7168), (532, 2240, 3080), (532, 2240, 4162), (532, 2240, 4354), (532, 2240, 5122), (532, 2240, 5248), (532, 2240, 6176), (2060, 2576, 3328), (2060, 2576, 4368), (2060, 2576, 5128), (2060, 2576, 6146), (2060, 4116, 4162), (2060, 4116, 4736), (2060, 4116, 5248), (2060, 4116, 6400), (2060, 4164, 4384), (2060, 4164, 5248), (2060, 4164, 6400), (2060, 4176, 4360), (2060, 4176, 5152), (2060, 4176, 6400), (2060, 4416, 5128), (2060, 4416, 6176)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(532, 2084, 2568), (532, 2084, 4164), (532, 2084, 4288), (532, 2084, 4360), (2060, 2576, 4640), (2060, 4116, 4610)]
theorem group3_eq : group3 = [(532, 2084, 2568), (532, 2084, 4164), (532, 2084, 4288), (532, 2084, 4360), (2060, 2576, 4640), (2060, 4116, 4610)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(532, 2084, 2688), (532, 2084, 3088), (532, 2084, 4864), (532, 2240, 4864), (2060, 4164, 4736), (532, 2084, 4108), (532, 2084, 5122), (532, 2084, 5248), (532, 2084, 6272), (532, 2240, 2312), (532, 2240, 4114), (532, 2240, 4176), (532, 2240, 4368), (532, 2240, 5136), (532, 2240, 6148), (532, 2240, 7168), (2060, 2576, 4354), (2060, 2576, 4864), (2060, 2576, 5184), (2060, 2576, 6272), (2060, 4116, 4354), (2060, 4116, 5128), (2060, 4116, 6176), (2060, 4164, 4240), (2060, 4164, 5128), (2060, 4164, 6160), (2060, 4176, 4228), (2060, 4176, 5122), (2060, 4176, 6146), (2060, 4416, 4736), (2060, 4416, 5248), (2060, 4416, 7168)]
theorem group4_eq : group4 = [(532, 2084, 2688), (532, 2084, 3088), (532, 2084, 4864), (532, 2240, 4864), (2060, 4164, 4736), (532, 2084, 4108), (532, 2084, 5122), (532, 2084, 5248), (532, 2084, 6272), (532, 2240, 2312), (532, 2240, 4114), (532, 2240, 4176), (532, 2240, 4368), (532, 2240, 5136), (532, 2240, 6148), (532, 2240, 7168), (2060, 2576, 4354), (2060, 2576, 4864), (2060, 2576, 5184), (2060, 2576, 6272), (2060, 4116, 4354), (2060, 4116, 5128), (2060, 4116, 6176), (2060, 4164, 4240), (2060, 4164, 5128), (2060, 4164, 6160), (2060, 4176, 4228), (2060, 4176, 5122), (2060, 4176, 6146), (2060, 4416, 4736), (2060, 4416, 5248), (2060, 4416, 7168)] := rfl

private def H1 : Prop := ∀ key ∈ group1, Need key

private def H2 : Prop := ∀ key ∈ group2, Need key

private def H3 : Prop := ∀ key ∈ group3, Need key

private def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
private theorem main : H1 → H2 → H3 → H4 → OutsideLastPlanBranch1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OutsideLastPlanBranch1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (532, 2084, 2114) (by decide)
  · exact h2 (532, 2084, 2368) (by decide)
  · exact h3 (532, 2084, 2568) (by decide)
  · exact h4 (532, 2084, 2688) (by decide)
  · exact h4 (532, 2084, 3088) (by decide)
  · exact h3 (532, 2084, 4164) (by decide)
  · exact h2 (532, 2240, 2592) (by decide)
  · exact h3 (532, 2084, 4288) (by decide)
  · exact h1 (532, 2084, 4356) (by decide)
  · exact h2 (532, 2240, 3104) (by decide)
  · exact h3 (532, 2084, 4360) (by decide)
  · exact h2 (2060, 2576, 4132) (by decide)
  · exact h1 (2060, 2576, 4288) (by decide)
  · exact h4 (532, 2084, 4864) (by decide)
  · exact h3 (2060, 2576, 4640) (by decide)
  · exact h1 (532, 2240, 4672) (by decide)
  · exact h4 (532, 2240, 4864) (by decide)
  · exact h2 (2060, 4164, 4616) (by decide)
  · exact h3 (2060, 4116, 4610) (by decide)
  · exact h1 (2060, 4416, 4612) (by decide)
  · exact h4 (2060, 4164, 4736) (by decide)
  · exact h2 (2060, 4116, 4672) (by decide)
  · exact h4 (532, 2084, 4108) (by decide)
  · exact h2 (532, 2084, 4144) (by decide)
  · exact h4 (532, 2084, 5122) (by decide)
  · exact h2 (532, 2084, 5136) (by decide)
  · exact h4 (532, 2084, 5248) (by decide)
  · exact h2 (532, 2084, 6152) (by decide)
  · exact h4 (532, 2084, 6272) (by decide)
  · exact h2 (532, 2084, 7168) (by decide)
  · exact h4 (532, 2240, 2312) (by decide)
  · exact h2 (532, 2240, 3080) (by decide)
  · exact h4 (532, 2240, 4114) (by decide)
  · exact h2 (532, 2240, 4162) (by decide)
  · exact h4 (532, 2240, 4176) (by decide)
  · exact h2 (532, 2240, 4354) (by decide)
  · exact h4 (532, 2240, 4368) (by decide)
  · exact h2 (532, 2240, 5122) (by decide)
  · exact h4 (532, 2240, 5136) (by decide)
  · exact h2 (532, 2240, 5248) (by decide)
  · exact h4 (532, 2240, 6148) (by decide)
  · exact h2 (532, 2240, 6176) (by decide)
  · exact h4 (532, 2240, 7168) (by decide)
  · exact h2 (2060, 2576, 3328) (by decide)
  · exact h4 (2060, 2576, 4354) (by decide)
  · exact h2 (2060, 2576, 4368) (by decide)
  · exact h4 (2060, 2576, 4864) (by decide)
  · exact h2 (2060, 2576, 5128) (by decide)
  · exact h4 (2060, 2576, 5184) (by decide)
  · exact h2 (2060, 2576, 6146) (by decide)
  · exact h4 (2060, 2576, 6272) (by decide)
  · exact h2 (2060, 4116, 4162) (by decide)
  · exact h4 (2060, 4116, 4354) (by decide)
  · exact h2 (2060, 4116, 4736) (by decide)
  · exact h4 (2060, 4116, 5128) (by decide)
  · exact h2 (2060, 4116, 5248) (by decide)
  · exact h4 (2060, 4116, 6176) (by decide)
  · exact h2 (2060, 4116, 6400) (by decide)
  · exact h4 (2060, 4164, 4240) (by decide)
  · exact h2 (2060, 4164, 4384) (by decide)
  · exact h4 (2060, 4164, 5128) (by decide)
  · exact h2 (2060, 4164, 5248) (by decide)
  · exact h4 (2060, 4164, 6160) (by decide)
  · exact h2 (2060, 4164, 6400) (by decide)
  · exact h4 (2060, 4176, 4228) (by decide)
  · exact h2 (2060, 4176, 4360) (by decide)
  · exact h4 (2060, 4176, 5122) (by decide)
  · exact h2 (2060, 4176, 5152) (by decide)
  · exact h4 (2060, 4176, 6146) (by decide)
  · exact h2 (2060, 4176, 6400) (by decide)
  · exact h4 (2060, 4416, 4736) (by decide)
  · exact h2 (2060, 4416, 5128) (by decide)
  · exact h4 (2060, 4416, 5248) (by decide)
  · exact h2 (2060, 4416, 6176) (by decide)
  · exact h4 (2060, 4416, 7168) (by decide)

end OutsideLastPlanGroup1_1

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_1

private def plans532_2084_2114 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(2963603673601, [37002, 41090, 45066, 49281, 53259, 66315, 66698, 66826, 67650, 68618, 69760, 70666, 73857, 74243, 74762, 75777, 81958, 81986, 82950, 83974, 102404]), (11700071325187, [66626, 69674, 69697, 73769, 77833, 98438, 106496, 114688]), (63411345033477, [69889, 70145, 82440]), (76623234253065, [82056, 82186]), (64184617019407, [86027])], [(37,0x40800000000)]),
  (0, [(28794286644224, [43013, 49409, 66307, 66635, 66699, 67649, 67846, 68614, 69671, 69703, 69895, 70155, 70667, 73867, 74251, 74757, 77832, 81963, 86023, 100362, 114697]), (91109220459265, [51201, 75777, 81986, 82950, 83980, 98567]), (82000062470659, [73769, 106496]), (65060614048005, [66827, 82056, 82440]), (94215420297481, [82186])], [(35,0x10200000)]),
  (0, [(107959123844096, [41095, 43011, 49280, 66307, 66635, 67649, 67846, 68614, 69671, 69703, 69767, 74251, 74757, 77832, 81963, 86023, 98434, 100362, 114697]), (108701406503681, [51201, 66698, 70147, 70666, 75777, 81986, 82182, 82950, 83980]), (11631351847427, [73769, 73862, 106496]), (54602367109381, [66827, 82440]), (63450539115784, [82054])], [(36,0x810000000)]),
  (0, [(107856228651904, [49409, 53254, 66635, 67649, 67846, 69703, 69762, 69891, 70663, 73768, 74248, 74757, 75782, 81963, 83974, 100362, 102407, 114697]), (20740476281601, [51201, 66316, 66698, 68618, 70148, 77828, 81986, 82950, 98567]), (29292223814787, [69674, 82053, 86021]), (59099767689481, [82186, 82442]), (3718334679317, [66818])], [(35,0x10200000)]),
  (0, [(46283535553408, [49280, 49416, 53254, 66635, 67649, 67846, 69703, 69762, 69895, 70663, 73768, 73864, 74248, 74763, 77832, 81963, 83974, 98442, 102407, 114697]), (82313135825665, [66316, 66698, 69673, 70148, 81986, 82950, 98567]), (55955112352259, [68610, 82180, 86021]), (88685080101125, [66827, 82440]), (15050583097609, [82056])], [(35,0x10200000)]),
  (0, [(55079670518656, [49280, 49416, 66635, 67649, 67846, 69703, 69762, 69891, 70148, 70663, 73768, 73864, 74244, 74757, 81963, 83974, 98442, 100362, 114697]), (82313135825665, [51201, 66316, 66698, 69676, 75777, 81986, 82950, 86022, 98567]), (82652800092421, [66827, 82440]), (92566288115977, [68618, 82058, 82186])], [(35,0x10200000)]),
  (0, [(72683801940864, [66635, 67649, 67851, 69703, 69762, 69891, 70663, 73768, 74248, 74757, 81963, 83974, 86023, 100362]), (11944380310273, [66316, 66698, 68618, 70148, 75777, 77828, 81986, 82950, 102404]), (11700037770371, [69674, 73862, 106496]), (739586382085, [66820, 82440]), (14388236591116, [98571]), (83372384403725, [82184])], [(32,0x81)]),
  (0, [(11944380474113, [66698, 67650, 67845, 68618, 69760, 70148, 70666, 73857, 74243, 74764, 75777, 77828, 81986, 82950, 83973, 102404]), (80992391006469, [66315, 66827, 69706, 69889, 73765, 81960, 82051, 82440, 106498]), (41438862164233, [69664, 98439]), (100799611001870, [66626, 100355]), (621298672420, [86020])], [(32,0x81)]),
  (0, [(20396878897921, [66315, 66698, 67653, 67851, 68618, 69760, 70148, 70666, 74243, 74753, 75777, 77828, 81964, 81990, 82060, 82188, 82444, 82950, 98432, 98567, 102404]), (99781231892995, [66626, 69674, 69708, 73768, 73862, 86021]), (41283270875397, [69889, 106498]), (14492523757836, [66816])], [(32,0x81)]),
  (0, [(55079402083200, [66635, 67649, 67846, 69703, 69762, 69891, 70661, 73768, 73864, 74248, 74763, 75782, 81963, 98442, 100362, 106504]), (99561716097793, [66315, 66698, 68618, 69676, 70148, 77828, 81986, 82950, 83980, 98567]), (53515337734405, [66827, 82051, 82440]), (94215420297481, [82188])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(33123613678592, [66635, 67649, 68614, 69671, 69703, 69767, 74757, 77828, 81963, 83972, 86023, 98442, 100362, 114697]), (108701406503681, [66698, 70666, 73771, 75777, 81986, 82950, 102404]), (99660967992835, [73862, 106496]), (97496609593605, [82051])], [(24,0x0)]),
  (0, [(99059950553984, [67846, 69891, 73768, 73864, 74241, 75784, 77832, 82177, 86021, 98433, 100357, 114697]), (20393051566595, [69674, 69772, 70156, 82049, 83973, 98564, 106496]), (97513955180809, [81962, 82433, 102410])], [(22,0x0)]),
  (0, [(91109220459265, [67650, 67851, 69664, 69888, 70144, 74241, 75777, 77828, 81986, 83980, 98567, 100352, 102404]), (23794665664003, [69708, 73766, 82438, 86021, 106496, 114688]), (27127865547013, [81960]), (71125676114185, [82186])], [(21,0x0)]),
  (0, [(99558194026757, [67658, 69665, 69700, 73764, 73859, 74245, 81960, 82051, 82440, 83972, 106498]), (15050987514121, [70144, 75781, 98440, 102410, 114695]), (21020073560341, [69763, 77835, 100356]), (86087480509080, [81988]), (96970180418723, [86021])], [(21,0x0)]),
  (0, [(11099071714048, [69671, 69762, 69891, 73768, 73864, 74248, 74757, 81963, 86023, 98442, 102406, 114697]), (46888237175553, [70658, 77828, 82950, 98567]), (11700071325187, [106496]), (28424146632964, [70151, 82181, 82440]), (88700516702469, [82051])], [(21,0x0)]),
  (0, [(99060001903360, [69667, 69703, 69762, 73768, 73864, 74248, 74757, 82947, 86023, 98442, 102406, 114697]), (99892425732609, [70666, 81986, 82054, 82438]), (29292223815171, [77833, 106496]), (53516144613637, [70145, 81960])], [(20,0x0)]),
  (0, [(55079535776640, [69703, 69762, 69891, 73768, 73864, 74248, 81963, 86021, 98442, 114697]), (49637016251137, [69668, 77828, 81986, 82442, 98567, 102412]), (29292223366659, [82050, 106496]), (53516144613637, [70145]), (68054780324878, [82177])], [(20,0x0)]),
  (0, [(82313135825665, [73860, 74241, 74753, 75777, 81986, 82948, 83980, 98436, 98567, 106500]), (90864874970627, [82188, 100352, 114688]), (13933721819397, [82051, 82440])], [(15,0x0)]),
  (0, [(63875579513856, [74241, 74757, 81963, 82177, 98433, 100362, 114697]), (38332662321921, [73858, 75777, 82950, 83970, 98567]), (108343244380675, [73768, 82049, 106496]), (9501319764229, [82440])], [(16,0x0)]),
  (0, [(3148290237185, [74241, 74753, 75777, 81986, 82948, 83980, 98567, 106500]), (20929511282205, [73769, 82183, 100355]), (2371501792415, [81962, 82442, 114699])], [(14,0x0)]),
  (0, [(68273625998336, [74251, 74757, 75779, 81963, 82947, 98442, 100362, 114697]), (9522794600709, [73765, 73859, 81992, 82051, 82440, 83976, 106506])], [(15,0x0)]),
  (0, [(38332662326017, [74753, 75777, 81955, 81986, 82950, 83980, 98567]), (108697579184643, [73769, 73862, 100352, 106496, 114688]), (9535679502597, [82051]), (6254490075401, [82186, 98439])], [(15,0x0)]),
  (0, [(63875570078592, [73768, 73864, 74248, 75784, 81963, 98442, 100357, 114697]), (89219376130817, [81986, 83980, 98567]), (108457060566531, [82050, 106496]), (756889993481, [82186, 82433])], [(15,0x0)]),
  (0, [(77070255530880, [82048, 83974, 86023, 98442, 100362, 114697]), (82068781948419, [81989, 82946]), (49117693872389, [82185, 82440, 102401]), (48585687736585, [98567])], [(12,0x0)]),
  (0, [(72671722870272, [81963, 82434, 86023, 98562, 100362, 114697]), (11944380474113, [81986, 82950, 83980, 102404]), (57025304308750, [82177])], [(11,0x0)]),
  (0, [(103492357856256, [83972, 86023, 98442, 98563, 100362, 114696]), (29517239100161, [81986, 82950, 102404]), (94146700820745, [81961, 82056]), (4248746699790, [82177])], [(12,0x0)]),
  (0, [(99060000887680, [86021, 98442, 100357, 114696]), (11708160070401, [81986, 82442, 83980, 98567, 102410]), (98078036598024, [81958, 82054, 82177])], [(12,0x0)]),
  (0, [(72671680926464, [81963, 86023, 98442, 102406, 114697]), (11944383259393, [81986, 82181, 82950, 98567]), (53501018380549, [82051, 82440])], [(11,0x0)]),
  (0, [(38313332122369, [81986, 82950, 83980, 98567, 114689]), (82068781948419, [82188, 100352]), (44720093534469, [81960, 82049, 82440]), (6265227493641, [98437])], [(11,0x0)]),
  (0, [(99073238631296, [98442, 98560, 100362, 106496]), (55924856235137, [102404])], [(5,0x0)]),
  (0, [(55684330197761, [98567, 100354, 102412]), (46781330639363, [106496]), (94215420297481, [98439])], [(5,0x0)]),
  (0, [(27127865448709, [106498]), (23846676119561, [98567, 102410]), (65820592024590, [100353])], [(4,0x0)]),
  (0, [(82291745168514, [98444, 106504]), (13044839197710, [100355, 102412])], [(4,0x0)]),
  (0, [(55684330206465, [98567, 102412]), (71108330658053, [106498]), (94215420297481, [98439]), (45782230254474, [100353])], [(5,0x0)]),
  (0, [(58673625869057, [98567, 100357, 102404]), (90864874522115, [98432, 106496])], [(5,0x0)]),
  (0, [(55079938954112, [98442]), (108701406503681, [98566, 102404]), (46884409859587, [106496])], [(4,0x0)]),
  (0, [(63875495105408, [98442, 100362, 106505]), (58447353291020, [98571])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2114 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2114)).mpr
    (third_of_reject (532, 2084, 2114) plans532_2084_2114 (by decide +kernel))

private def plans532_2084_4356 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(3965617048576, [82177, 83974, 98433, 100362, 114696]), (12484702241922, [82436, 98564, 99340]), (77007162976771, [82049, 82946])], [(10,0x0)]),
  (0, [(20171390259969, [82950, 83980, 98567, 99338, 100352, 114689]), (704861841669, [81960, 82437]), (88178843767049, [98340]), (57059664583694, [82177])], [(10,0x0)]),
  (0, [(28967483282177, [82950, 83970, 98567, 99338, 100354, 114689]), (85803255998979, [82049, 98347]), (66286455959940, [81964, 82181, 98443])], [(11,0x0)]),
  (0, [(100709217995776, [82177, 98336, 98433, 100357, 114696]), (90540134437633, [83970, 98567]), (15514001738243, [81957, 82050]), (97528280784136, [82439])], [(10,0x0)]),
  (0, [(11388165362433, [82181, 82950, 99333, 114690]), (85802987563523, [81955, 82049, 98435, 98564]), (67950755819780, [82440]), (49618024016133, [98337])], [(10,0x0)]),
  (0, [(100722506073088, [98433, 98560, 100362, 106496]), (20190717684481, [99338])], [(5,0x0)]),
  (0, [(62789396728832, [98336, 100362]), (15434511821315, [98564, 99333, 106496])], [(5,0x0)]),
  (0, [(12748690918400, [98336, 98442, 100362]), (82852238394498, [99340, 106504])], [(5,0x0)]),
  (0, [(55375089767681, [98567, 99338, 100354]), (71073606013573, [98434, 106498]), (88189581187337, [98340])], [(6,0x0)]),
  (0, [(55375090979585, [98346, 98442, 98567, 100354]), (24230604843523, [106496])], [(5,0x0)]),
  (0, [(56729156062208, [98336, 98433]), (20190717678337, [98566, 99333]), (50618883910147, [106496])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4356 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4356)).mpr
    (third_of_reject (532, 2084, 4356) plans532_2084_4356 (by decide +kernel))

private def plans2060_2576_4288 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (65, [], []),
  (0, [(72130230234243, [81993, 82050, 102402, 114688]), (38597479248901, [82184]), (96825766058644, [98825])], [(8,0x438600000)]),
  (0, [(47281972321280, [81963, 82177, 98826, 102407, 114696]), (53062618727173, [82056, 98338])], [(9,0x438600000)]),
  (0, [(47284119804928, [81963, 98826, 102407, 114696]), (54538044189827, [81993]), (98619865193736, [82177, 98337])], [(9,0x438600000)]),
  (65, [], []),
  (0, [(80926323256451, [98348, 114688])], [(8,0x10404183060c1)]),
  (0, [(30898541571203, [102402]), (3383257379093, [98817])], [(2,0x0)]),
  (0, [(45752722131459, [98817, 102402]), (20974503899413, [98340])], [(3,0x0)]),
  (0, [(19353672100995, [102412]), (110113734077574, [98338, 98826])], [(3,0x0)]),
  (0, [(36964111754371, [102402]), (88046327835411, [98339]), (72107551787926, [98822])], [(3,0x0)]),
  (67, [], []),
  (0, [(45741951167619, [98348])], [(2,0x2180)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4288 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4288)).mpr
    (third_of_reject (2060, 2576, 4288) plans2060_2576_4288 (by decide +kernel))

private def plans532_2240_4672 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(96942934858752, [98442, 98820]), (48550861980163, [102402]), (37933459123334, [98377, 98562])], [(5,0x0)]),
  (0, [(44719746337283, [98438, 102402]), (70772958321285, [98338, 98820]), (37946343982214, [98569])], [(5,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(37933526229638, [98342, 98377, 102401])], [(5,0x3060000)]),
  (0, [(58975423437824, [98826]), (58449673924097, [98370, 102412]), (96884851572996, [98342])], [(6,0x3060000)]),
  (0, [(50213732619264, [98820]), (2749154108550, [98377]), (98258936929544, [98342])], [(5,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4672 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4672)).mpr
    (third_of_reject (532, 2240, 4672) plans532_2240_4672 (by decide +kernel))

private def plans2060_4416_4612 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (0, [(64356614802432, [98562, 98826]), (26440562782853, [98338])], [(4,0x800000)]),
  (0, [(64358804198400, [98336, 98819])], [(3,0x10000)]),
  (0, [(54714181059714, [98564, 100363]), (44266525701125, [98337])], [(3,0x0)]),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4612 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4612)).mpr
    (third_of_reject (2060, 4416, 4612) plans2060_4416_4612 (by decide +kernel))

private theorem checkedGroup1 : OutsideLastPlanGroup1_1.H1 := by
  intro key hk
  rw [OutsideLastPlanGroup1_1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2114
  · exact checked532_2084_4356
  · exact checked2060_2576_4288
  · exact checked532_2240_4672
  · exact checked2060_4416_4612

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_1

private def plans532_2084_2368 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(36683392101121, [49281, 49409, 51201, 66602, 66698, 67650, 67851, 68613, 69676, 69700, 69760, 70148, 73857, 74243, 74764, 75777, 81986, 82950, 83980, 98567, 100357]), (107838585711107, [66315, 77833, 86021, 114688]), (38672334457093, [66827, 69889, 81960, 82442]), (91646318511238, [82060]), (99163222626569, [66635, 82186, 98439])], [(35,0x10200000)]),
  (0, [(53567791700992, [49416, 51204, 66307, 66635, 67649, 67846, 69767, 69891, 74251, 74757, 77832, 81963, 83974, 98336, 98563, 100362, 114697]), (71867764189953, [66602, 66698, 68613, 69676, 69700, 70148, 73769, 75777, 81986, 82950]), (28673748511235, [82053, 86021]), (82129360264456, [49184, 82182]), (4268090241301, [66818]), (21545064043031, [82434])], [(35,0x10200000)]),
  (0, [(80663865600769, [49281, 49409, 66602, 66698, 67650, 67851, 68613, 69673, 69700, 69760, 70148, 73857, 74243, 74764, 77828, 81986, 82950, 83980, 98348, 98432, 98567]), (55061759142403, [49187, 66315, 73769, 82180, 86021, 114688]), (91433856549125, [66827, 69899, 82440]), (88794516802442, [66631, 82053]), (21190308070294, [81958])], [(35,0x10200000)]),
  (0, [(28673748511235, [66315, 66690, 67843, 69674, 69708, 69772, 70156, 73769, 73862, 74249, 75779, 77833, 82946, 83973, 86021, 100352, 106496]), (65060210870533, [66601, 66827, 67658, 69889, 82051, 82442]), (3449845979912, [98565]), (63829863207440, [68610, 74754, 98442]), (109213246358422, [81991]), (1204096150039, [66636, 82183])], [(32,0x81)]),
  (0, [(53442298225664, [66308, 66635, 67649, 67851, 69703, 69771, 69891, 70151, 74251, 74757, 77832, 81963, 86023, 98336, 100362, 106504]), (10295112870657, [66602, 66698, 68613, 69676, 75777, 81986, 82950, 83980, 98572]), (20066701191683, [73768, 73862]), (3487962797061, [66820, 82442]), (90367129604105, [82188])], [(32,0x81)]),
  (0, [(10295113034497, [66602, 66698, 67650, 67845, 68613, 69676, 69700, 69760, 70148, 73857, 74243, 74764, 75777, 77828, 81986, 82950, 83973, 98348, 100357]), (72637038569987, [66315, 69900, 73768, 86021, 98432]), (82641655841029, [66827, 82051, 82440, 106498]), (90367129604361, [66635, 81956])], [(32,0x81)]),
  (0, [(10295113034497, [66602, 66698, 67650, 67851, 68613, 69676, 69700, 69760, 70148, 73857, 74243, 74764, 77828, 81964, 81986, 82444, 82950, 86028, 98348, 98432, 98567]), (38019061100035, [66315, 69892, 73769, 75779]), (99163626318089, [66635, 82056, 82188, 106503]), (106757212738071, [66820])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(98290402994945, [73857, 74764, 75777, 77828, 81955, 81986, 82950, 83980, 100357]), (99042492688899, [73769, 86021, 106496, 114688]), (100244981814789, [98345, 98434]), (90367533295881, [82056])], [(24,0x3264c990a64c99)]),
  (0, [(89459953019649, [69700, 69760, 69900, 70148, 74241, 75777, 77828, 81986, 83980, 98444, 98567, 100357, 106505]), (82653198555397, [73859, 82051, 82440, 86024]), (71572840649239, [82183, 114695])], [(21,0xe85)]),
  (0, [(100159462181888, [69767, 69891, 70151, 74241, 77832, 82177, 86021, 98336, 98433, 100357, 114697]), (23489193847553, [69673, 73857, 75777, 82442, 83980, 98567]), (19843295750659, [73769, 82049, 106496]), (82640771356696, [81954])], [(22,0x1d)]),
  (0, [(89494314855169, [69664, 69700, 69888, 70144, 74241, 75777, 77828, 81986, 83980, 98567, 100352]), (19877655489027, [73766, 82438, 86021, 106496, 114688]), (3598118880150, [81958, 98347]), (111639265653021, [82183])], [(21,0xe85)]),
  (0, [(38019597347331, [69674, 69708, 69762, 70156, 73769, 73862, 74249, 75778, 77833, 82050, 83973, 86018, 100352, 106496, 114688]), (36388468331031, [81991, 82434, 98341]), (82651508793368, [81956, 98442])], [(21,0x5)]),
  (0, [(45479485117185, [73857, 74243, 74764, 77828, 82950, 98348, 98567]), (11081629575683, [73769, 81955, 86021, 98435, 106496, 114688]), (32272437330180, [82181, 82440]), (55251476992265, [82056])], [(20,0xa14285)]),
  (0, [(98243158289153, [73857, 74243, 74762, 81986, 82950, 98348, 98444]), (28673748511235, [73769, 77833, 86021, 106496, 114688]), (107959694174473, [82056]), (73956128785302, [81958]), (36457843102500, [82434])], [(19,0x3a74e9d)]),
  (0, [(45479485123329, [69674, 69700, 69760, 70148, 73857, 74243, 77828, 81986, 82442, 98346, 98442, 98567]), (28673751132675, [73769, 82050, 86018, 106496, 114688]), (37081719327111, [82177]), (29986401092502, [81958]), (21545064043031, [69892])], [(20,0x0)]),
  (0, [(107052146928769, [73860, 74241, 74753, 75777, 81986, 82054, 82948, 83974, 98567, 100357, 106505]), (90246399666691, [82188, 114688]), (2406199369993, [82442, 98439])], [(15,0x0)]),
  (0, [(36683392094977, [73857, 74243, 74764, 75777, 82950, 83970, 98348, 98567, 100357]), (107793488554499, [73768, 82049, 106496, 114688]), (12249717156101, [81960, 82440]), (90367129606409, [98439]), (68570176939022, [82177])], [(17,0x0)]),
  (0, [(1499020012289, [74243, 74764, 75777, 81986, 82948, 83980, 98340, 98567, 100357]), (107838585711107, [73766, 82438, 106496, 114688]), (97961094228503, [81952, 82183])], [(15,0x0)]),
  (0, [(38019597347331, [73769, 73862, 74249, 75779, 82946, 83973, 100352, 106496, 114688]), (12271166832901, [81995, 82440, 98345]), (44554166215814, [81953, 82059]), (90367533295881, [74757, 98439])], [(16,0x0)]),
  (0, [(64975081280512, [74757, 81963, 83972, 98336, 98436, 98564, 100362, 114697]), (36683392101121, [73857, 75777, 81986, 82950]), (107838585711107, [73769, 106496]), (2406603073801, [82056]), (94958397350926, [82177])], [(16,0x0)]),
  (0, [(81450306644483, [82946, 83973, 86021, 100352, 114688]), (90940485671560, [82054, 82182]), (46386664481033, [81994, 82442, 98439, 98567])], [(11,0x0)]),
  (0, [(10295113034497, [81986, 82950, 83980, 98348, 98567, 100352]), (55062027577859, [86021, 114688]), (99721546308872, [81958, 82182, 82435])], [(11,0x0)]),
  (0, [(100193819827200, [83972, 86023, 98336, 98442, 98563, 100362, 114696]), (27867971660545, [81986, 82950]), (91514003266312, [81959, 82183]), (46387068184841, [82056])], [(12,0x0)]),
  (0, [(100159453795328, [86021, 98336, 98442, 100357, 114696]), (111430796651265, [81986, 82442, 98567]), (49856303506566, [82060, 82180, 83972]), (99727312428296, [81958])], [(12,0x0)]),
  (0, [(10295113034497, [81986, 82181, 82950, 98348, 98567]), (28673480075779, [86021, 98441, 114688]), (56249484460293, [81957, 82053, 82440])], [(11,0x0)]),
  (0, [(36664064682753, [81986, 82950, 83980, 98348, 98444, 98567, 100357, 114689]), (81450306644483, [82188]), (90367264860425, [82048]), (1105312229911, [82434]), (50139656016422, [81952])], [(12,0x0)]),
  (0, [(54275588795521, [98444, 98567, 100357, 106505])], [(4,0x0)]),
  (0, [(54275578139393, [98348, 98567, 100357]), (46231574825475, [106496]), (90367129606409, [98439])], [(5,0x0)]),
  (0, [(19998789117961, [98346, 98567, 106503]), (3598122025878, [100363])], [(4,0x0)]),
  (0, [(37469309479427, [98432, 100352]), (90367129604361, [106498]), (62914222430743, [98341])], [(4,0x0)]),
  (0, [(54275578146049, [98348, 98567, 100357]), (73856702879237, [98434, 106498])], [(5,0x0)]),
  (0, [(54275579357953, [98346, 98442, 98567, 100357]), (19877655489027, [106496])], [(5,0x0)]),
  (0, [(107052136278785, [98566]), (46265934555651, [98435, 106496]), (62776747627031, [98341])], [(4,0x0)]),
  (0, [(46265934555651, [100352, 106496]), (90367129604361, [98439, 98567]), (62776722139671, [98344])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2368 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2368)).mpr
    (third_of_reject (532, 2084, 2368) plans532_2084_2368 (by decide +kernel))

private def plans532_2240_2592 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(33174874237443, [70668, 73769, 73862, 75779, 77833, 82946, 86021, 98368, 98438]), (106111769937030, [74757, 82436, 83976, 98569, 102405]), (75707979502859, [70146, 82050, 82186]), (91521945362830, [81986])], [(32,0x2850a1408102040810204081)]),
  (0, [(37022630783491, [70156, 70668, 73769, 73862, 75785, 77833, 81960, 82946, 86021, 98344, 98432, 98560, 102412]), (47846020242053, [82051, 82187, 82440, 83974]), (40320140057864, [74763])], [(32,0x2850a1408102040810204081)]),
  (24, [], []),
  (24, [], []),
  (0, [(19430981511683, [70156, 70668, 73769, 75785, 77833, 81960, 82954, 98344, 98368]), (106111769937030, [74757, 82436, 83976]), (73915230245902, [81986])], [(32,0x3060000000001830000000000c0000002850a1408102040810204081)]),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(107391911733763, [75785, 82946, 83979, 98347, 98368, 114688]), (74224562948487, [74757]), (109114668213262, [81986]), (32454930973458, [81961])], [(15,0xc18000000030600000000285)]),
  (0, [(112339711437315, [73769, 75778, 98368, 114688]), (9354746168454, [81956, 82436]), (3437395224841, [98337]), (109099577168910, [81986, 83969])], [(14,0x1830000000060c000000c00)]),
  (0, [(81003632667139, [82946, 86021, 98368, 98438, 102412, 114688]), (10503395548292, [82440, 83979, 98569]), (5506450599046, [82060]), (100611961207175, [81993]), (93311446555272, [82182])], [(12,0x0)]),
  (24, [], []),
  (0, [(6089242902916, [81964, 83979, 86019, 98342, 98373]), (44539118257286, [82436, 102410, 114692]), (63519371447178, [81987])], [(13,0x60c0000000003060000)]),
  (0, [(81003364231683, [81955, 82954, 86021, 98368, 102412, 114688]), (57005440647813, [82440, 98338]), (36664727179920, [81993])], [(13,0x60c0000000003060000)]),
  (0, [(81003632667139, [82946, 98348, 98368, 114688]), (11014746309766, [81956, 81988, 82437]), (3561551946766, [83969])], [(12,0x60c0000000003060000)]),
  (0, [(45802082910723, [98369, 98432, 102412]), (35743025759366, [98562])], [(4,0x0)]),
  (0, [(45819260586499, [98337, 98438, 98561, 102412])], [(4,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(35743025791622, [98342, 98377, 102405])], [(5,0x3060000)]),
  (0, [(19430981511683, [98368, 102412]), (64927243559950, [98345])], [(5,0x3060000)]),
  (0, [(55676620643328, [102407]), (50698343426563, [98368]), (22725262939403, [98342])], [(5,0x3060000)]),
  (0, [(45819260578307, [98348, 98368])], [(4,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2592 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2592)).mpr
    (third_of_reject (532, 2240, 2592) plans532_2240_2592 (by decide +kernel))

private def plans532_2240_3104 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(109041176553987, [82946, 83979, 98344, 98368, 106496])], [(15,0xc1800000000a142850a14285)]),
  (0, [(109041176553987, [73769, 74249, 75778, 81960, 98344, 98368, 106496]), (79292707963798, [81986]), (42023437703703, [83970])], [(14,0x18300000030600000000c00)]),
  (0, [(82652897487363, [82946, 83976, 86021, 98368]), (96901109463431, [81993, 82052, 102410]), (28338961457420, [98436, 98571]), (18235538879901, [82183])], [(10,0x0)]),
  (24, [], []),
  (0, [(82652897487363, [81960, 82946, 83979, 86021, 98344, 98368]), (5760575201806, [81986, 102412])], [(12,0x60c0000000003060000)]),
  (0, [(1951085043980, [83973, 86022, 102402]), (6266912529571, [81992, 98348]), (68171881091876, [81957]), (49899118973478, [98369])], [(11,0xc1800000003060000)]),
  (0, [(29876070918659, [81960, 81993, 82954, 86021, 98344, 98368]), (99216918715550, [102403])], [(11,0xc1800000003060000)]),
  (0, [(82652897487363, [81960, 82946, 98344, 98368]), (37644200649118, [81990]), (49658602902054, [83968])], [(10,0xc1800000003060000)]),
  (0, [(72207539644931, [98368, 98438, 106496]), (65995147052438, [102411]), (20433488393629, [98560])], [(5,0x0)]),
  (0, [(47468525406723, [98337, 98561, 106496]), (6064981039749, [98434]), (18404963115534, [102412])], [(5,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(21080246331907, [98344, 98368, 106496]), (62215199208733, [102411])], [(6,0x3060000)]),
  (0, [(47399808543235, [98344, 98368, 106496]), (45931684372748, [102402])], [(6,0x3060000)]),
  (0, [(47468525398531, [98344, 98368, 106496])], [(5,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3104 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3104)).mpr
    (third_of_reject (532, 2240, 3104) plans532_2240_3104 (by decide +kernel))

private def plans2060_2576_4132 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (9, [], []),
  (0, [(10793597283073, [82182, 83980, 86016, 98345, 100352, 102412, 114694]), (100831786965768, [99329])], [(10,0x2c00b)]),
  (0, [(46195480333312, [100353, 114696]), (10007820643459, [98347, 102409])], [(9,0x91224489)]),
  (0, [(54991573355520, [82177, 114696]), (85341312125443, [82049]), (91374129648645, [86028]), (4074763720840, [99329]), (12321088351123, [98339, 102405])], [(9,0x160000b)]),
  (0, [(72583759399936, [82177, 83974, 100353, 114697]), (85324400692355, [82049, 98348, 99340])], [(9,0x160000b)]),
  (11, [], []),
  (0, [(14955622968451, [99333, 100352, 102412]), (107914715016326, [98338])], [(4,0x0)]),
  (0, [(11011108211712, [100362]), (41345009323139, [99333, 102412]), (80422072341393, [98339])], [(4,0x0)]),
  (0, [(89172657843331, [98347, 100352, 102412])], [(3,0x0)]),
  (0, [(50139995057283, [102412]), (83273826441992, [99329]), (40904775185555, [98339])], [(3,0x0)]),
  (0, [(63787397942272, [100353]), (50139995057283, [98348, 99340])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4132 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4132)).mpr
    (third_of_reject (2060, 2576, 4132) plans2060_2576_4132 (by decide +kernel))

private def plans2060_4164_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (0, [(11822722325504, [98336, 98819, 100362]), (40347670941187, [102402])], [(4,0x0)]),
  (0, [(20618815347712, [98336, 100362]), (897993016577, [98566, 102412])], [(4,0x0)]),
  (0, [(55803590089728, [98336, 98562, 98826]), (53674551084545, [102412])], [(4,0x0)]),
  (0, [(64599280458752, [98336, 98562, 98826, 100362])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4616)).mpr
    (third_of_reject (2060, 4164, 4616) plans2060_4164_4616 (by decide +kernel))

private def plans2060_4116_4672 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (6, [], []),
  (0, [(64427885044736, [98336, 98826])], [(3,0x18000)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4672 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4672)).mpr
    (third_of_reject (2060, 4116, 4672) plans2060_4116_4672 (by decide +kernel))

private def plans532_2084_4144 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (5, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (25, [], []),
  (0, [], []),
  (25, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4144 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4144)).mpr
    (third_of_reject (532, 2084, 4144) plans532_2084_4144 (by decide +kernel))

private def plans532_2084_5136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5136)).mpr
    (third_of_reject (532, 2084, 5136) plans532_2084_5136 (by decide +kernel))

private def plans532_2084_6152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6152)).mpr
    (third_of_reject (532, 2084, 6152) plans532_2084_6152 (by decide +kernel))

private def plans532_2084_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 7168)).mpr
    (third_of_reject (532, 2084, 7168) plans532_2084_7168 (by decide +kernel))

private def plans532_2240_3080 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3080 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3080)).mpr
    (third_of_reject (532, 2240, 3080) plans532_2240_3080 (by decide +kernel))

private def plans532_2240_4162 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4162 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4162)).mpr
    (third_of_reject (532, 2240, 4162) plans532_2240_4162 (by decide +kernel))

private def plans532_2240_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4354)).mpr
    (third_of_reject (532, 2240, 4354) plans532_2240_4354 (by decide +kernel))

private def plans532_2240_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5122)).mpr
    (third_of_reject (532, 2240, 5122) plans532_2240_5122 (by decide +kernel))

private def plans532_2240_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5248)).mpr
    (third_of_reject (532, 2240, 5248) plans532_2240_5248 (by decide +kernel))

private def plans532_2240_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6176)).mpr
    (third_of_reject (532, 2240, 6176) plans532_2240_6176 (by decide +kernel))

private def plans2060_2576_3328 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_3328 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3328)).mpr
    (third_of_reject (2060, 2576, 3328) plans2060_2576_3328 (by decide +kernel))

private def plans2060_2576_4368 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4368 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4368)).mpr
    (third_of_reject (2060, 2576, 4368) plans2060_2576_4368 (by decide +kernel))

private def plans2060_2576_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5128)).mpr
    (third_of_reject (2060, 2576, 5128) plans2060_2576_5128 (by decide +kernel))

private def plans2060_2576_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6146)).mpr
    (third_of_reject (2060, 2576, 6146) plans2060_2576_6146 (by decide +kernel))

private def plans2060_4116_4162 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4162 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4162)).mpr
    (third_of_reject (2060, 4116, 4162) plans2060_4116_4162 (by decide +kernel))

private def plans2060_4116_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4736)).mpr
    (third_of_reject (2060, 4116, 4736) plans2060_4116_4736 (by decide +kernel))

private def plans2060_4116_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5248)).mpr
    (third_of_reject (2060, 4116, 5248) plans2060_4116_5248 (by decide +kernel))

private def plans2060_4116_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6400)).mpr
    (third_of_reject (2060, 4116, 6400) plans2060_4116_6400 (by decide +kernel))

private def plans2060_4164_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4384)).mpr
    (third_of_reject (2060, 4164, 4384) plans2060_4164_4384 (by decide +kernel))

private def plans2060_4164_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5248)).mpr
    (third_of_reject (2060, 4164, 5248) plans2060_4164_5248 (by decide +kernel))

private def plans2060_4164_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6400)).mpr
    (third_of_reject (2060, 4164, 6400) plans2060_4164_6400 (by decide +kernel))

private def plans2060_4176_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4360)).mpr
    (third_of_reject (2060, 4176, 4360) plans2060_4176_4360 (by decide +kernel))

private def plans2060_4176_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5152)).mpr
    (third_of_reject (2060, 4176, 5152) plans2060_4176_5152 (by decide +kernel))

private def plans2060_4176_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6400)).mpr
    (third_of_reject (2060, 4176, 6400) plans2060_4176_6400 (by decide +kernel))

private def plans2060_4416_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5128)).mpr
    (third_of_reject (2060, 4416, 5128) plans2060_4416_5128 (by decide +kernel))

private def plans2060_4416_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6176)).mpr
    (third_of_reject (2060, 4416, 6176) plans2060_4416_6176 (by decide +kernel))

private theorem checkedGroup2 : OutsideLastPlanGroup1_1.H2 := by
  intro key hk
  rw [OutsideLastPlanGroup1_1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2368
  · exact checked532_2240_2592
  · exact checked532_2240_3104
  · exact checked2060_2576_4132
  · exact checked2060_4164_4616
  · exact checked2060_4116_4672
  · exact checked532_2084_4144
  · exact checked532_2084_5136
  · exact checked532_2084_6152
  · exact checked532_2084_7168
  · exact checked532_2240_3080
  · exact checked532_2240_4162
  · exact checked532_2240_4354
  · exact checked532_2240_5122
  · exact checked532_2240_5248
  · exact checked532_2240_6176
  · exact checked2060_2576_3328
  · exact checked2060_2576_4368
  · exact checked2060_2576_5128
  · exact checked2060_2576_6146
  · exact checked2060_4116_4162
  · exact checked2060_4116_4736
  · exact checked2060_4116_5248
  · exact checked2060_4116_6400
  · exact checked2060_4164_4384
  · exact checked2060_4164_5248
  · exact checked2060_4164_6400
  · exact checked2060_4176_4360
  · exact checked2060_4176_5152
  · exact checked2060_4176_6400
  · exact checked2060_4416_5128
  · exact checked2060_4416_6176

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_1

private def plans532_2084_2568 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(20190717682433, [66602, 66698, 67650, 67851, 68618, 69760, 70148, 70666, 73769, 74243, 74764, 75777, 81990, 82435, 82950, 83980, 98567, 99338, 102412]), (33140514499715, [66315, 66626, 69674, 69708, 77833, 82053, 86021, 100352]), (61762077591813, [66827, 69889]), (83108176807181, [82184])], [(32,0x81)]),
  (0, [(10295113034497, [66602, 66698, 67650, 67845, 68618, 69700, 69760, 70148, 70666, 73769, 74243, 74764, 75777, 77828, 81986, 82950, 83973, 98345, 99338, 102412]), (107357549374595, [66315, 66626, 69674, 81960, 82053, 86021, 100352]), (26578105537541, [66827, 69889, 82442])], [(32,0x81)]),
  (0, [(71524168018689, [66315, 66602, 66698, 67650, 67851, 68613, 69700, 69760, 70666, 73769, 74243, 74753, 75777, 77828, 81986, 83980, 86020, 98345, 98567, 100357, 102412]), (106256711959434, [69668, 69894, 82050, 82182, 82437]), (97176822788373, [66818, 70150, 81952]), (19280286167325, [66635])], [(32,0x81)]),
  (0, [(10295113034497, [66602, 66698, 67650, 67851, 68618, 69700, 69760, 70148, 70666, 73769, 74243, 74764, 77828, 81964, 81986, 82444, 82950, 98345, 98567, 99338, 102412]), (42057408291971, [66308, 66626, 69674, 75779, 82053, 86021]), (35373795906565, [66827, 69889]), (82616441642248, [82182])], [(32,0x81)]),
  (0, [(73908488379392, [66307, 66635, 67649, 67846, 69767, 69891, 70661, 74251, 74763, 77831, 81963, 83974, 98336, 98563, 100362]), (98290402994945, [66602, 66698, 68618, 69676, 69700, 70148, 73769, 75777, 81986, 82950, 99338]), (19396619152515, [82053]), (52965981950981, [66827, 82442]), (47555299289353, [82188])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(110350673422593, [73769, 74753, 75777, 77828, 81955, 81986, 82054, 83974, 86027, 98345, 99338]), (98560919612547, [82946, 100352, 102412]), (49178362780424, [114694])], [(24,0x193264c990a64c99)]),
  (0, [(89459953019649, [69700, 69760, 70148, 74241, 75777, 77828, 81986, 83980, 98567, 102412]), (13959630953736, [69898, 82054, 82182, 86018, 114692]), (117360399627, [82438, 100359])], [(19,0xe85)]),
  (0, [(100709217995776, [69891, 70151, 74241, 77832, 82177, 86021, 98336, 100353, 114697]), (92737277831937, [69760, 73769, 75777, 82048, 83980, 98567, 102412]), (19293539936771, [69674]), (56494898323733, [81952, 82432])], [(20,0x1d)]),
  (0, [(92758753159937, [69664, 69700, 70144, 73760, 74240, 75777, 77824, 81952, 81990, 82432, 83980, 86016, 98345, 98567, 100352, 102412]), (19396619152515, [69894, 114688]), (31551811755272, [82177])], [(21,0xe85)]),
  (0, [(49143997799688, [69668, 69697, 70151, 73771, 74251, 75776, 81958, 82054, 83974, 86018, 98337, 114696]), (21310526238997, [69763, 77835, 82432, 100356]), (36296159269399, [81991, 102403])], [(19,0x5)]),
  (0, [(45479485117185, [74243, 74764, 77828, 82950, 98345, 98567, 99338, 102412]), (10875471145475, [81955, 82053, 86021, 114688]), (56350988620041, [82186, 82442])], [(20,0x2850a14285)]),
  (0, [(98243158289153, [73769, 74243, 74762, 81986, 82950, 98345, 99333, 102412]), (28192712174723, [77833, 82053, 86021, 114688]), (5163538128136, [81958]), (92179134628237, [82438])], [(19,0x1d3a74e9d)]),
  (0, [(89459950234369, [69700, 69760, 70148, 73769, 74243, 77828, 81986, 82181, 98345, 98567, 102412]), (28192711650435, [69674, 82050, 86021, 114688]), (91535739234569, [82433]), (56494894133525, [69890, 81952])], [(18,0x0)]),
  (0, [(80663868221569, [74243, 74753, 81986, 82054, 82948, 83974, 98567, 99338]), (89765363330179, [75788, 82188, 100352, 114688]), (3574430474505, [82442])], [(13,0x0)]),
  (0, [(36683392094977, [73769, 74243, 74764, 75777, 82950, 83970, 98345, 98567, 99338]), (112191535065603, [82049, 100352, 114688]), (3595905325321, [81962, 82442]), (66955269233678, [82177])], [(15,0x0)]),
  (0, [(39982195026689, [73760, 74240, 74764, 75777, 81952, 81990, 82432, 82950, 83980, 98345, 98567, 99338, 100352]), (107632427280899, [114688]), (109286466903054, [82177])], [(15,0x0)]),
  (0, [(13370678460677, [73765, 74251, 74763, 75782, 81995, 82440, 83974, 99332, 100362]), (49143974731016, [81958, 82054, 82954, 98338, 114696])], [(14,0x0)]),
  (0, [(36683392101121, [73769, 74764, 75777, 81955, 81986, 82950, 83980, 98345, 98567, 99338]), (107357549374595, [82053, 100352, 114688]), (66736160775432, [82182])], [(14,0x0)]),
  (0, [(89459891514113, [73769, 74243, 75777, 81986, 83980, 98340, 98567]), (107357548850307, [82050, 100352, 114688]), (3574792235273, [82433]), (110935675689998, [82177]), (21310526238997, [81952])], [(13,0x0)]),
  (0, [(74334361224448, [82048, 83974, 86023, 98560, 114697]), (80644529793793, [81986, 82950, 99338, 102412]), (81244148214275, [100352]), (5506454269062, [82436]), (99721537920264, [82182])], [(12,0x0)]),
  (0, [(97548256812032, [83972, 98336, 98563, 99332, 100362, 114696]), (27867971660545, [81986, 82950, 102412]), (89765363330179, [82053, 86021]), (53163411539078, [81956]), (93158975740680, [82182])], [(13,0x0)]),
  (0, [(89440622816001, [81986, 83980, 98345, 98567, 102412, 114689]), (44367318516870, [81956, 82060, 82186, 82436, 86016]), (63381932493706, [100361])], [(12,0x0)]),
  (0, [(54667311715328, [81963, 98336, 114696]), (10295113034497, [81986, 82181, 82950, 98567, 99333, 102412]), (33140246064259, [82053, 86021]), (57348996088069, [82440])], [(12,0x0)]),
  (0, [(36664064682753, [81986, 82950, 83980, 98345, 98567, 99338, 114689]), (80969270307971, [82053, 82188, 100352]), (2977565288713, [81962, 82442])], [(12,0x0)]),
  (0, [(100722506073088, [98560, 100362]), (54275588795521, [99338, 102409])], [(4,0x0)]),
  (0, [(54206858662657, [98567, 99338, 102412]), (45956730456579, [100352]), (91534690658569, [98340])], [(5,0x0)]),
  (0, [(4797823167233, [98345, 98566, 99338, 102412]), (45784898219139, [100352])], [(5,0x0)]),
  (0, [(83769213934722, [99340, 100363]), (91534690658569, [98340]), (26505639728395, [102412])], [(4,0x0)]),
  (0, [(54275578146049, [98345, 98567, 99338, 102412]), (47987695959178, [100362])], [(5,0x0)]),
  (0, [(54275579357953, [98345, 98567, 100362, 102410])], [(4,0x0)]),
  (0, [(107052136278785, [98345, 98566, 99333]), (45784898219139, [102412])], [(4,0x0)]),
  (0, [(45784898219139, [98348, 99340, 100352]), (22755603389704, [98565])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2568 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2568)).mpr
    (third_of_reject (532, 2084, 2568) plans532_2084_2568 (by decide +kernel))

private def plans532_2084_4164 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (29, [], []),
  (0, [(89112528300547, [73862, 74249, 75779, 82049, 82188, 83973, 98564, 100352, 106496, 114688]), (111724233069835, [82438, 98432])], [(12,0x0)]),
  (0, [(67723869162496, [74241, 82177, 82434, 98336, 98562, 100357, 114697]), (35583880467201, [75777, 83970]), (108903200303619, [73769]), (96985674209545, [81962]), (17823070423958, [106499])], [(12,0x0)]),
  (0, [(32539497073664, [74241, 82055, 82439, 83975, 98336, 98433, 100357, 106503, 114697]), (9943463242243, [73768, 75779]), (97483320606981, [73856]), (41787213978135, [81952])], [(13,0x0)]),
  (0, [(67723869162496, [82177, 83972, 98336, 98433, 100357, 114697]), (106704714344963, [73769, 73862, 75779, 82049, 98564, 106496]), (79393513330953, [81962])], [(13,0x0)]),
  (0, [(6168397876224, [82177, 86021, 98433, 100357, 114696]), (80316435278339, [82049, 83973, 98564]), (89438705364102, [82436, 102405])], [(10,0x0)]),
  (0, [(88888987134721, [81952, 83980, 86016, 98338, 98567, 100352, 102412]), (53928156211715, [114688]), (68547984436358, [82180, 82436])], [(10,0x0)]),
  (0, [(13298043587584, [81963, 83972, 86021, 98336, 98442, 100357, 114697]), (32266018165505, [98567, 102412]), (80316435278339, [82049]), (97038396920196, [82181])], [(11,0x0)]),
  (0, [(73771183115008, [81963, 82177, 86021, 98336, 98433, 114697]), (27539608709635, [82049, 98564]), (15050547076360, [102400]), (79341026416664, [82440])], [(10,0x0)]),
  (0, [(76519962184704, [82055, 82177, 82439, 83975, 98336, 98433, 100357, 114697]), (41062111187713, [98567]), (2977565301001, [81962])], [(10,0x0)]),
  (0, [(21290229312257, [98442, 98567, 100362, 102410, 106505])], [(5,0x0)]),
  (0, [(92206947075202, [98572, 100354, 106504]), (71675431931913, [98337, 102410])], [(5,0x0)]),
  (0, [(14947310996480, [98336, 98442, 100357, 106505]), (32559396132107, [102412])], [(5,0x0)]),
  (0, [(91658973483777, [98567, 100354, 102412]), (10102780776713, [98340, 98439]), (91981514744076, [106502])], [(6,0x0)]),
  (0, [(58928178793472, [98336, 98433]), (21290229306113, [98567, 102410]), (45132063189507, [106496])], [(5,0x0)]),
  (0, [(50131683118080, [98336, 98433, 100362, 106503]), (45132063189507, [98564])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4164 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4164)).mpr
    (third_of_reject (532, 2084, 4164) plans532_2084_4164 (by decide +kernel))

private def plans532_2084_4288 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(89765362806275, [73862, 74249, 81986, 82050, 82188, 106496, 114688]), (90957746096519, [82441]), (5704709087497, [98436, 98567])], [(10,0x0)]),
  (0, [(64975090093056, [74241, 81963, 82177, 98336, 98433, 114697]), (41081438606081, [73857, 98567]), (107243732216323, [73768, 82049, 106496]), (8951199049989, [82438])], [(12,0x0)]),
  (0, [(20994666927104, [74251, 81963, 81991, 82183, 82439, 98336, 106503, 114697]), (5897066523393, [98567]), (80356894224528, [73765])], [(10,0x0)]),
  (0, [(29790759949312, [74251, 81963, 81991, 82055, 82439, 98336, 98442, 106503, 114697]), (12271166832901, [73764, 73861])], [(11,0x0)]),
  (0, [(64975073317888, [81963, 98336, 98442, 114697]), (37233147915009, [73857, 81986, 82181, 98567]), (12284056966661, [73764, 106498]), (73365568440711, [82057])], [(11,0x0)]),
  (0, [(70472648336128, [86021, 98442, 102406, 114697]), (88890878078081, [81986, 82054, 82181, 98567]), (89438705362950, [82436])], [(9,0x0)]),
  (0, [(14693159545601, [81986, 82181, 98567, 102412]), (54580990717443, [86021, 114688]), (110329427339270, [81956, 82436, 98345])], [(9,0x0)]),
  (0, [(100159462286336, [86021, 98336, 98442, 114696]), (46009913518849, [81986, 98567, 102410]), (80969269784067, [82050]), (57552869206022, [81956, 82180])], [(10,0x0)]),
  (0, [(73771225060352, [81963, 81991, 82055, 82183, 82439, 98336, 98442, 114697]), (41062111193857, [98567])], [(9,0x0)]),
  (0, [(96874214851328, [98442, 102406]), (48533542560131, [98563, 106496])], [(4,0x0)]),
  (0, [(58673624650497, [98567, 102412]), (19293539412483, [106496]), (39973568161798, [98345, 98442])], [(5,0x0)]),
  (0, [(19396685736067, [106496]), (23297298835465, [98337, 98567]), (98004915327120, [102401])], [(4,0x0)]),
  (0, [(49877531634433, [102412]), (36988267900419, [98432]), (63777510922903, [98338, 106501])], [(4,0x0)]),
  (0, [(90009706048257, [98566, 102412]), (19396621774339, [98347, 106496]), (73856702879237, [98434])], [(5,0x0)]),
  (0, [(47383306773504, [98336, 98442, 106503]), (35255251716900, [98563])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4288 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4288)).mpr
    (third_of_reject (532, 2084, 4288) plans532_2084_4288 (by decide +kernel))

private def plans532_2084_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(1216879924224, [81991, 82183, 82439, 83974, 100362, 114696]), (57329770311171, [82946]), (24568861502598, [98569, 99329])], [(9,0x0)]),
  (0, [(26768460032769, [81986, 82948, 83980, 98340, 98567, 99338, 114689]), (66252029112708, [81962, 100358]), (15771426303110, [82180])], [(10,0x0)]),
  (0, [(97960480871424, [81991, 82183, 82439, 98336, 100357, 114696]), (88341111188225, [83980, 98567]), (49856286764166, [81953])], [(9,0x0)]),
  (0, [(9195601406721, [81986, 82181, 82948, 98340, 98567, 99333]), (68019408187652, [81962, 82440, 114690])], [(9,0x0)]),
  (0, [(100722506073088, [98560, 100362, 106496]), (53176077167745, [99338])], [(4,0x0)]),
  (0, [(67724272339968, [98336, 98562, 100362]), (53176066511617, [99338]), (50629621336579, [106496])], [(5,0x0)]),
  (0, [(62776511927296, [98336, 100362]), (79542982878338, [99340, 106504])], [(4,0x0)]),
  (0, [(67724322775296, [98336, 98562, 99332, 100362]), (49630520951690, [106499])], [(5,0x0)]),
  (0, [(55375626251009, [98346, 98567, 100352]), (15278224825358, [106502])], [(4,0x0)]),
  (0, [(53980418937856, [98336, 106503]), (105952624651009, [98566, 99333])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4360)).mpr
    (third_of_reject (532, 2084, 4360) plans532_2084_4360 (by decide +kernel))

private def plans2060_2576_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(48490727629955, [100352, 102409]), (81555333095689, [99335])], [(3,0x0)]),
  (0, [(49051254393347, [98347, 100352, 102412]), (107632067680260, [99328])], [(4,0x0)]),
  (0, [(56838571179272, [99329, 100363]), (71650065819657, [102410]), (75488357899026, [98340])], [(4,0x0)]),
  (0, [(79315335349378, [98344, 100360, 102403]), (40812399830147, [99333])], [(4,0x0)]),
  (0, [(23201960176771, [98347, 100352, 102409])], [(3,0x0)]),
  (0, [(49590239243395, [98347, 102409]), (8880354144533, [99334])], [(3,0x0)]),
  (0, [(49590239243395, [98347, 99340, 100352])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4640)).mpr
    (third_of_reject (2060, 2576, 4640) plans2060_2576_4640 (by decide +kernel))

private def plans2060_4116_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(12378642590851, [99333]), (24371064789001, [98823])], [(4,0x810000)]),
  (0, [(39626183552131, [99333, 100352, 102409])], [(3,0x0)]),
  (0, [(22033729072259, [100352, 102409]), (6993467742212, [98822])], [(3,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4610)).mpr
    (third_of_reject (2060, 4116, 4610) plans2060_4116_4610 (by decide +kernel))

private theorem checkedGroup3 : OutsideLastPlanGroup1_1.H3 := by
  intro key hk
  rw [OutsideLastPlanGroup1_1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2568
  · exact checked532_2084_4164
  · exact checked532_2084_4288
  · exact checked532_2084_4360
  · exact checked2060_2576_4640
  · exact checked2060_4116_4610

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_1

private def plans532_2084_2688 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(73359051329920, [66603, 66635, 67649, 67846, 69762, 69891, 73771, 73864, 74248, 74763, 81995, 82443, 82955, 83974, 98442, 98563]), (22939505140481, [66698, 69673, 70148, 77828, 99338, 102404]), (30116589087235, [66315, 68610, 70668, 82180, 86021]), (67244198084869, [66827, 69706, 82051])], [(32,0x81)]),
  (0, [(73370996707712, [66635, 67649, 67851, 69762, 69891, 73768, 74248, 74763, 77831, 81963, 83974, 86023, 98336, 98563]), (14143411956481, [66316, 66602, 66698, 69673, 69700, 70148, 81986, 82950, 99338, 102412]), (12249525136515, [68610, 70668, 82180]), (71317984974852, [73867]), (4572437954821, [66827, 82440])], [(32,0x81)]),
  (0, [(73359051329920, [66635, 67649, 67846, 69762, 69891, 73768, 73864, 74248, 74763, 81963, 81985, 83974, 98336, 98434]), (14143412120321, [66602, 66698, 69673, 69700, 70148, 77828, 82950, 99338, 102412]), (74079874722307, [66315, 68610, 70668, 86021]), (32059825996037, [66827, 82440]), (94944853394566, [82060])], [(32,0x81)]),
  (0, [(29378586218880, [66635, 67649, 67846, 69762, 69891, 73768, 73864, 74248, 74763, 81963, 83974, 98336, 98442]), (14143413332737, [66316, 66602, 66698, 68613, 69673, 69700, 77828, 81986, 86020, 98567, 102412]), (76424955833478, [70657, 82060, 82436]), (44128844518032, [66823, 82183]), (98029009214751, [70155])], [(32,0x81)]),
  (0, [(55766865285504, [66635, 67649, 67846, 69762, 69891, 70661, 73768, 73864, 74248, 74763, 81963, 82949, 98336, 98442, 98563]), (102138702080769, [66315, 66602, 66698, 69673, 69700, 70148, 77828, 81986, 83980, 99338]), (21320764500483, [68610]), (58448105062661, [66827, 82051, 82184, 82440])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(38174629044608, [77827, 81963, 82947, 83974, 98336, 98442, 102403, 114697]), (100476743330307, [86021]), (102428972695813, [99332]), (59760481305734, [82059]), (62557222722574, [81986])], [(24,0x3264c993264c990a64c99)]),
  (0, [(93308252105473, [69700, 69760, 70148, 74241, 77828, 81986, 83980, 98432, 98567, 102412]), (24576109216902, [73856, 82060, 82186, 82436, 114692]), (97707234550798, [69892]), (17684699984272, [86021])], [(19,0xe85)]),
  (0, [(99747145320832, [69767, 69891, 73768, 73864, 74241, 77831, 82177, 86021, 98336, 98433, 98563, 114697]), (20942538942979, [69674, 70156, 82049, 83973, 102412]), (17878005166736, [82443]), (81998671648792, [81954])], [(20,0x1d)]),
  (0, [(93308251580417, [69673, 69700, 69888, 70148, 74241, 77828, 81958, 81986, 83974, 98560, 102400]), (21320496065027, [73769, 82180, 82438, 86021, 114688]), (94017207413254, [98345])], [(19,0xe85)]),
  (0, [(102428972826885, [69700, 73764, 73861, 82440, 83972]), (103740946416774, [69770, 70154, 74240, 81956, 82060, 98442, 102405, 114692]), (61734451808912, [77828, 98338]), (36296159269399, [81991]), (80852769554714, [69667, 86021])], [(19,0x5)]),
  (0, [(55766814951808, [74241, 74763, 81963, 82177, 98336, 98433, 98563, 114697]), (49327784203009, [82950, 99338, 102412]), (10875202710019, [86021]), (44916821301508, [82440]), (50380272731270, [82060])], [(22,0x28000142850a14285)]),
  (0, [(55766865285504, [74248, 74763, 81963, 82947, 98336, 98442, 102403, 114697]), (102641204800257, [81986, 99333]), (90031382866435, [86021]), (27337520060676, [82440]), (103740946416774, [82060])], [(21,0xe800074e9d3a74e9d)]),
  (0, [(55766680314240, [69771, 69891, 73768, 73864, 74248, 77831, 81963, 86021, 98336, 98442, 98563, 114697]), (19671228623363, [69674, 69699, 82180]), (949241092356, [70151, 82440]), (77352668440582, [82060, 102405]), (97741594811406, [81986])], [(20,0x0)]),
  (0, [(84512158918785, [73860, 74243, 74753, 81986, 82054, 82948, 83974, 98432, 98567, 99338]), (91689240242691, [82180, 114688]), (40965668719498, [82437])], [(13,0x0)]),
  (0, [(64425469021184, [74241, 74763, 81963, 82177, 83974, 98336, 98433, 114697]), (40525223498497, [73857, 82950, 99338]), (108892731746819, [73768, 82049, 98564]), (93598489127173, [82440])], [(15,0x0)]),
  (0, [(20582493196672, [73768, 74248, 74763, 81963, 83974, 98336, 98563, 114697]), (40531693447169, [81986, 99338]), (109281426287107, [82180, 82438, 82954])], [(13,0x0)]),
  (0, [(29378586218880, [73768, 73864, 74248, 74763, 81963, 83974, 98336, 98442, 114697]), (102428941893893, [82049, 82440, 99332]), (47679390883080, [81990, 82954])], [(14,0x0)]),
  (0, [(64335325041024, [73760, 73864, 74763, 81963, 83972, 98442, 98563, 99332, 114697]), (40531691186945, [81986, 82950]), (14468045226245, [82184]), (22657348769035, [98342]), (80495295662998, [82048])], [(14,0x0)]),
  (0, [(93308182211329, [73857, 74243, 81986, 83980, 98340, 98432, 98567]), (109281694198275, [73769, 82050, 114688]), (14468045226245, [82184, 82440]), (94944853394566, [81953])], [(13,0x0)]),
  (0, [(73359051329920, [82048, 83974, 98442, 98563, 114697]), (85042576304897, [81986, 82950, 102412]), (82893147220483, [82180, 86021]), (49652414693637, [82440, 99332])], [(12,0x0)]),
  (0, [(73359051329920, [81963, 82434, 83974, 98336, 98562, 114697]), (10295113033729, [81986, 82950, 99338, 102400]), (49652414693637, [82184]), (6983923172486, [86028])], [(12,0x0)]),
  (0, [(73359051329920, [81963, 83972, 98336, 98442, 98563, 99332, 114697]), (32266018171649, [81986, 82950, 102412]), (82893147220483, [82180, 86021]), (6983923172486, [82060])], [(13,0x0)]),
  (0, [(99747145425280, [86021, 98336, 98442, 98563, 114696]), (111430855371521, [81986, 82442]), (18572051491331, [83973]), (50964388283526, [81956, 82060, 82186, 102410])], [(12,0x0)]),
  (0, [(73359001133440, [81963, 83974, 98336, 98442, 98563, 114697]), (41062111193857, [81986, 82950]), (82893147220483, [82180]), (49652383760645, [82049, 82440, 99332])], [(12,0x0)]),
  (0, [(99760164962688, [98442, 98560]), (42168295261318, [99338, 102405])], [(4,0x0)]),
  (0, [(58123877225217, [98432, 98567, 99338, 102412]), (28464144553227, [98342])], [(5,0x0)]),
  (0, [(58123877066753, [98560, 99338, 102400]), (112537039438982, [98340])], [(4,0x0)]),
  (0, [(83082019167362, [98344, 98440, 99340]), (76040693760261, [102411])], [(4,0x0)]),
  (0, [(76040693760261, [98571, 99332]), (42168295293574, [98342, 98441, 102405])], [(5,0x0)]),
  (0, [(58123878443777, [98346, 98432, 98567, 102412])], [(4,0x0)]),
  (0, [(55766865285504, [98336, 98442, 98563]), (110900435364609, [99333]), (41240649280646, [102405])], [(5,0x0)]),
  (0, [(64563226743168, [98336, 98442, 98563]), (41240649280646, [99329])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2688 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2688)).mpr
    (third_of_reject (532, 2084, 2688) plans532_2084_2688 (by decide +kernel))

private def plans532_2084_3088 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(99232012937731, [82946, 83973, 86021, 98432, 100352]), (96936112308485, [99332, 106498]), (58658016887942, [81988, 98338, 102405])], [(26,0x190064c993264c993264c990a64c99)]),
  (0, [(88910194420481, [69700, 69760, 70148, 73857, 74243, 75777, 77828, 81986, 83973, 102412, 106505]), (23370029761670, [82060, 82436]), (73673111640727, [69888, 98434, 100354]), (52968720900120, [86025])], [(19,0xe85)]),
  (0, [(101258973809664, [69767, 69891, 70151, 74241, 77832, 83969, 86021, 98336, 98433, 100357]), (22025143953923, [69674, 73768, 73862, 75779, 82049]), (97980069287179, [102412]), (23868157320206, [82442, 106496]), (108857482156567, [81960])], [(20,0x1d)]),
  (0, [(88910194420481, [69664, 69700, 69888, 70144, 74243, 75777, 77828, 81986, 83973, 100352, 102412]), (22128218713603, [73766, 82438, 86021]), (93842388976774, [81954, 98338, 106496])], [(19,0xe85)]),
  (0, [(102638481998982, [69770, 70154, 73770, 73856, 74240, 75784, 81954, 81988, 82436, 83976, 98338, 100360, 102405, 106496]), (15600742705417, [69664, 82056, 98439]), (102685102169102, [69700, 77824]), (21260597506325, [86027])], [(21,0x5)]),
  (0, [(44929729303297, [82950, 99338, 102412]), (13435276470787, [86021, 98432, 106499]), (27874390819076, [82440, 98342])], [(20,0xa142850a142850a14285)]),
  (0, [(44916844342017, [81986, 82950, 86027, 99338, 102412]), (90435919915523, [98432, 106499]), (102638481998982, [82436, 98338])], [(21,0x1d0074e9d3a74e9d3a74e9d)]),
  (0, [(57278508803072, [69703, 69771, 69891, 70151, 74251, 77832, 81963, 81985, 86021, 98336, 98434]), (88910194420481, [73857, 102412]), (30924310949379, [69674, 73768, 82050]), (76146587936774, [82436, 106496])], [(18,0x0)]),
  (0, [(80114112407681, [73860, 74243, 74753, 81986, 82054, 82948, 83973, 99338]), (2406199369993, [75781, 82442, 98439]), (79524088987661, [100353]), (112035245972494, [106496])], [(13,0x0)]),
  (0, [(36133636281089, [73857, 74243, 74764, 75777, 82950, 83970, 99338, 100354]), (109992511810051, [73768, 82049, 106496]), (10600063838469, [81960, 82440, 98432]), (55242837533854, [98339])], [(15,0x0)]),
  (0, [(949264198401, [74243, 74764, 75777, 81986, 82948, 83973, 98340, 99338]), (111434575021190, [81953, 82436, 100360, 106496]), (100061336017431, [73761])], [(13,0x0)]),
  (0, [(108028105959939, [73769, 73862, 74249, 75779, 82946, 83973, 98432, 100352]), (10621496738053, [81961, 81995, 82440, 99332, 106506]), (46408080563464, [74754, 82054, 98338])], [(16,0x0)]),
  (0, [(36133636287233, [73857, 74764, 75777, 81955, 81986, 82950, 83973, 99338]), (10634367473157, [73765, 98434, 100354, 106498]), (2406603073801, [82056]), (100407178475797, [98340])], [(14,0x0)]),
  (0, [(88910135700225, [73857, 74243, 75777, 81986, 83973, 98340]), (110089148149251, [73768, 82050, 98432, 100352]), (93842388976774, [81953, 82436, 106496])], [(13,0x0)]),
  (0, [(4515372966912, [81985, 83974, 86023, 98434, 100362]), (19071034928262, [82060, 82436, 99338, 102405]), (27679683969292, [82952])], [(10,0x0)]),
  (0, [(9745625262849, [81952, 81990, 82432, 82950, 83973, 86016, 99338, 100352, 102412]), (5881458754694, [98338])], [(10,0x0)]),
  (0, [(101258303349760, [83972, 86023, 98336, 98434, 99332, 100362]), (27326805795585, [81986, 82950, 102412]), (5881458754694, [81954]), (46387068184841, [82056])], [(11,0x0)]),
  (0, [(101258973914112, [81985, 86021, 98336, 98434, 100357]), (88914489322241, [83973, 102412]), (49758308828294, [81954, 82060, 82436])], [(10,0x0)]),
  (0, [(9745357220609, [81986, 82950, 99333, 102412]), (54599814365445, [81957, 82053, 82440]), (76250202932358, [86016, 98338, 98432])], [(10,0x0)]),
  (0, [(36125046287105, [81986, 82950, 83973, 99338]), (83724491828739, [100352]), (2427809474825, [81962, 82058, 82442, 98437]), (100401812386069, [98340])], [(10,0x0)]),
  (0, [(101272261886976, [98434, 100362, 106496]), (53554031832193, [99338, 102412])], [(5,0x0)]),
  (0, [(13298446869504, [98336, 98434, 100362]), (53725822325505, [99338, 102412]), (1839093930245, [106498])], [(6,0x0)]),
  (0, [(111434440803462, [98338, 100360, 102405, 106496]), (13342620616976, [99330])], [(5,0x0)]),
  (0, [(53725822135553, [99338, 102412]), (72207032784389, [98434, 100354, 106498]), (41065830875782, [98338])], [(6,0x0)]),
  (0, [(53725822331649, [98346, 98442, 100362, 102410]), (15278224825358, [106496])], [(5,0x0)]),
  (0, [(57278911980544, [98336, 98434]), (44929729309441, [99334, 102412]), (55153865310469, [106498])], [(5,0x0)]),
  (0, [(66074468131840, [98336, 98434, 100362, 106505]), (100405704700181, [99328])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3088 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3088)).mpr
    (third_of_reject (532, 2084, 3088) plans532_2084_3088 (by decide +kernel))

private def plans532_2084_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(101272261886976, [98442, 98560, 100362]), (55355737189505, [99338])], [(4,0x0)]),
  (0, [(66075004898304, [98336, 98433, 100362]), (20171390266113, [98566, 99338])], [(5,0x0)]),
  (0, [(66083636646912, [98336, 98562, 100362]), (2580009429761, [99338])], [(4,0x0)]),
  (0, [(66075046810624, [98336, 98442, 100362]), (81742006133890, [99340])], [(4,0x0)]),
  (0, [(63876023587840, [98336, 98442, 100362]), (55355737255169, [98567, 99338])], [(5,0x0)]),
  (0, [(38863087938305, [98346, 98567, 100362]), (9220173454350, [98438])], [(4,0x0)]),
  (0, [(57278953821184, [98336, 98442]), (108132320488193, [98566, 99333])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4864)).mpr
    (third_of_reject (532, 2084, 4864) plans532_2084_4864 (by decide +kernel))

private def plans532_2240_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(49124235297283, [98368, 98438]), (61628708723726, [98563, 98828])], [(4,0x0)]),
  (0, [(49117792848387, [98438, 98817]), (17855203107854, [98561]), (46561137136272, [98342])], [(4,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(111454841424140, [98339, 98370])], [(4,0x3060000)]),
  (0, [(22729513773571, [98368]), (61628708676622, [98828]), (46260490472080, [98342])], [(5,0x3060000)]),
  (0, [(57326198461440, [98826]), (55149603925505, [98370]), (62800527982852, [98342])], [(5,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4864)).mpr
    (third_of_reject (532, 2240, 4864) plans532_2240_4864 (by decide +kernel))

private def plans2060_4164_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(66145344426752, [98336, 98826]), (30324132747268, [98569])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4736)).mpr
    (third_of_reject (2060, 4164, 4736) plans2060_4164_4736 (by decide +kernel))

private def plans532_2084_4108 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4108 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4108)).mpr
    (third_of_reject (532, 2084, 4108) plans532_2084_4108 (by decide +kernel))

private def plans532_2084_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5122)).mpr
    (third_of_reject (532, 2084, 5122) plans532_2084_5122 (by decide +kernel))

private def plans532_2084_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5248)).mpr
    (third_of_reject (532, 2084, 5248) plans532_2084_5248 (by decide +kernel))

private def plans532_2084_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6272)).mpr
    (third_of_reject (532, 2084, 6272) plans532_2084_6272 (by decide +kernel))

private def plans532_2240_2312 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2312 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2312)).mpr
    (third_of_reject (532, 2240, 2312) plans532_2240_2312 (by decide +kernel))

private def plans532_2240_4114 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4114 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4114)).mpr
    (third_of_reject (532, 2240, 4114) plans532_2240_4114 (by decide +kernel))

private def plans532_2240_4176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4176)).mpr
    (third_of_reject (532, 2240, 4176) plans532_2240_4176 (by decide +kernel))

private def plans532_2240_4368 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4368 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4368)).mpr
    (third_of_reject (532, 2240, 4368) plans532_2240_4368 (by decide +kernel))

private def plans532_2240_5136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5136)).mpr
    (third_of_reject (532, 2240, 5136) plans532_2240_5136 (by decide +kernel))

private def plans532_2240_6148 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6148 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6148)).mpr
    (third_of_reject (532, 2240, 6148) plans532_2240_6148 (by decide +kernel))

private def plans532_2240_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 7168)).mpr
    (third_of_reject (532, 2240, 7168) plans532_2240_7168 (by decide +kernel))

private def plans2060_2576_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4354)).mpr
    (third_of_reject (2060, 2576, 4354) plans2060_2576_4354 (by decide +kernel))

private def plans2060_2576_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4864)).mpr
    (third_of_reject (2060, 2576, 4864) plans2060_2576_4864 (by decide +kernel))

private def plans2060_2576_5184 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5184 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5184)).mpr
    (third_of_reject (2060, 2576, 5184) plans2060_2576_5184 (by decide +kernel))

private def plans2060_2576_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6272)).mpr
    (third_of_reject (2060, 2576, 6272) plans2060_2576_6272 (by decide +kernel))

private def plans2060_4116_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4354)).mpr
    (third_of_reject (2060, 4116, 4354) plans2060_4116_4354 (by decide +kernel))

private def plans2060_4116_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5128)).mpr
    (third_of_reject (2060, 4116, 5128) plans2060_4116_5128 (by decide +kernel))

private def plans2060_4116_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6176)).mpr
    (third_of_reject (2060, 4116, 6176) plans2060_4116_6176 (by decide +kernel))

private def plans2060_4164_4240 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4240 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4240)).mpr
    (third_of_reject (2060, 4164, 4240) plans2060_4164_4240 (by decide +kernel))

private def plans2060_4164_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5128)).mpr
    (third_of_reject (2060, 4164, 5128) plans2060_4164_5128 (by decide +kernel))

private def plans2060_4164_6160 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6160 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6160)).mpr
    (third_of_reject (2060, 4164, 6160) plans2060_4164_6160 (by decide +kernel))

private def plans2060_4176_4228 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4228 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4228)).mpr
    (third_of_reject (2060, 4176, 4228) plans2060_4176_4228 (by decide +kernel))

private def plans2060_4176_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5122)).mpr
    (third_of_reject (2060, 4176, 5122) plans2060_4176_5122 (by decide +kernel))

private def plans2060_4176_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6146)).mpr
    (third_of_reject (2060, 4176, 6146) plans2060_4176_6146 (by decide +kernel))

private def plans2060_4416_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4736)).mpr
    (third_of_reject (2060, 4416, 4736) plans2060_4416_4736 (by decide +kernel))

private def plans2060_4416_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5248)).mpr
    (third_of_reject (2060, 4416, 5248) plans2060_4416_5248 (by decide +kernel))

private def plans2060_4416_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 7168)).mpr
    (third_of_reject (2060, 4416, 7168) plans2060_4416_7168 (by decide +kernel))

private theorem checkedGroup4 : OutsideLastPlanGroup1_1.H4 := by
  intro key hk
  rw [OutsideLastPlanGroup1_1.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2688
  · exact checked532_2084_3088
  · exact checked532_2084_4864
  · exact checked532_2240_4864
  · exact checked2060_4164_4736
  · exact checked532_2084_4108
  · exact checked532_2084_5122
  · exact checked532_2084_5248
  · exact checked532_2084_6272
  · exact checked532_2240_2312
  · exact checked532_2240_4114
  · exact checked532_2240_4176
  · exact checked532_2240_4368
  · exact checked532_2240_5136
  · exact checked532_2240_6148
  · exact checked532_2240_7168
  · exact checked2060_2576_4354
  · exact checked2060_2576_4864
  · exact checked2060_2576_5184
  · exact checked2060_2576_6272
  · exact checked2060_4116_4354
  · exact checked2060_4116_5128
  · exact checked2060_4116_6176
  · exact checked2060_4164_4240
  · exact checked2060_4164_5128
  · exact checked2060_4164_6160
  · exact checked2060_4176_4228
  · exact checked2060_4176_5122
  · exact checked2060_4176_6146
  · exact checked2060_4416_4736
  · exact checked2060_4416_5248
  · exact checked2060_4416_7168

end

private theorem verifiedBranch1 : OutsideLastPlanBranch1.H1 :=
  OutsideLastPlanGroup1_1.main checkedGroup1 checkedGroup2 checkedGroup3 checkedGroup4

end OutsideLastPlanProof1

namespace OutsideLastPlanProof2

/- Verify the four certificate sets for the outside-star mask group. -/

namespace OutsideLastPlanGroup1_2

private noncomputable def Need : (Nat × Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec

private def group1 : List (Nat × Nat × Nat) := [(532, 2084, 2120), (2060, 2576, 4164), (532, 2240, 4416), (2060, 4164, 4368), (2060, 4164, 4624)]
theorem group1_eq : group1 = [(532, 2084, 2120), (2060, 2576, 4164), (532, 2240, 4416), (2060, 4164, 4368), (2060, 4164, 4624)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(532, 2084, 2312), (532, 2240, 3076), (532, 2084, 4368), (532, 2084, 4610), (2060, 2576, 4162), (2060, 4116, 4616)]
theorem group2_eq : group2 = [(532, 2084, 2312), (532, 2240, 3076), (532, 2084, 4368), (532, 2084, 4610), (2060, 2576, 4162), (2060, 4116, 4616)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(532, 2084, 2562), (532, 2084, 3200), (532, 2084, 4672), (2060, 4176, 4612), (2060, 4164, 4640)]
theorem group3_eq : group3 = [(532, 2084, 2562), (532, 2084, 3200), (532, 2084, 4672), (2060, 4176, 4612), (2060, 4164, 4640)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(532, 2084, 2192), (532, 2084, 3080), (532, 2084, 4162), (532, 2084, 4416), (2060, 2576, 4612), (2060, 4416, 4640)]
theorem group4_eq : group4 = [(532, 2084, 2192), (532, 2084, 3080), (532, 2084, 4162), (532, 2084, 4416), (2060, 2576, 4612), (2060, 4416, 4640)] := rfl

private def H1 : Prop := ∀ key ∈ group1, Need key

private def H2 : Prop := ∀ key ∈ group2, Need key

private def H3 : Prop := ∀ key ∈ group3, Need key

private def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
private theorem main : H1 → H2 → H3 → H4 → OutsideLastPlanBranch1.H2 := by
  intro h1 h2 h3 h4 key hk
  rw [OutsideLastPlanBranch1.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (532, 2084, 2120) (by decide)
  · exact h2 (532, 2084, 2312) (by decide)
  · exact h3 (532, 2084, 2562) (by decide)
  · exact h4 (532, 2084, 2192) (by decide)
  · exact h4 (532, 2084, 3080) (by decide)
  · exact h3 (532, 2084, 3200) (by decide)
  · exact h2 (532, 2240, 3076) (by decide)
  · exact h4 (532, 2084, 4162) (by decide)
  · exact h1 (2060, 2576, 4164) (by decide)
  · exact h2 (532, 2084, 4368) (by decide)
  · exact h4 (532, 2084, 4416) (by decide)
  · exact h1 (532, 2240, 4416) (by decide)
  · exact h2 (532, 2084, 4610) (by decide)
  · exact h3 (532, 2084, 4672) (by decide)
  · exact h2 (2060, 2576, 4162) (by decide)
  · exact h1 (2060, 4164, 4368) (by decide)
  · exact h4 (2060, 2576, 4612) (by decide)
  · exact h3 (2060, 4176, 4612) (by decide)
  · exact h1 (2060, 4164, 4624) (by decide)
  · exact h2 (2060, 4116, 4616) (by decide)
  · exact h3 (2060, 4164, 4640) (by decide)
  · exact h4 (2060, 4416, 4640) (by decide)

end OutsideLastPlanGroup1_2

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_2

private def plans532_2084_2120 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(4784669928193, [36906, 41002, 45062, 49186, 66316, 66602, 66634, 66827, 67650, 68613, 69760, 70148, 70666, 73857, 74243, 74762, 75777, 81986, 82182, 82950, 83980, 102412, 114694]), (12799582954627, [53250, 69674, 69697, 77833, 81957, 106496]), (31525505209349, [69889, 73765, 82442]), (10279505265798, [82052]), (73325103065353, [98340]), (39445603821583, [86027])], [(37,0x40800000000)]),
  (0, [(92758487736449, [49409, 51202, 66827, 67650, 67851, 68613, 69708, 69760, 70148, 74243, 74753, 77825, 81958, 81986, 82054, 83974, 98567, 100357]), (85298597341699, [43014, 66315, 70658, 73862, 75779, 82946, 86021, 106496, 114688]), (57913786894597, [66634, 69889, 73765, 82440]), (90917289109769, [66593]), (22349484343309, [82184])], [(35,0x10200000)]),
  (0, [(12730897017347, [41004, 43014, 49187, 66315, 67649, 67843, 69674, 69708, 69766, 70156, 70658, 73769, 73862, 74249, 75779, 82946, 83973, 86021, 100352, 106496, 114688]), (58004020537605, [51204, 66634, 66827, 68614, 77829, 81960, 82056, 82184, 82442]), (45463877387398, [74757, 81988]), (64550050733320, [66593]), (90917289109769, [98340])], [(36,0x810000000)]),
  (0, [(101314064853761, [49413, 51201, 66316, 66602, 67650, 67851, 68613, 69668, 69760, 70666, 74241, 74753, 75777, 77828, 81986, 82950, 83980, 98567, 100357, 102412]), (111755595885699, [53250, 66626, 69708, 70156, 73862, 86021, 114688]), (40321600850181, [66827, 69889, 81960, 82056, 82440]), (48473560564493, [82182])], [(35,0x10200000)]),
  (0, [(49169795518848, [49192, 49409, 53254, 66635, 67649, 67846, 69762, 69891, 73768, 73864, 74248, 74763, 81963, 83974, 98336, 98563, 114698]), (83962400484097, [66602, 66827, 68613, 69673, 69700, 70148, 77828, 81986, 82950, 102412]), (59528525130883, [66315, 82180, 86021]), (10844845447172, [70663, 82440]), (75490937946373, [82056])], [(35,0x10200000)]),
  (0, [(40373652167680, [49190, 49409, 66307, 66635, 67649, 67846, 69767, 69891, 74251, 74757, 75782, 81963, 83974, 98336, 98563, 100358, 114698]), (83996765104897, [51201, 66602, 68613, 69676, 69700, 70148, 81986, 82950, 86022]), (57913784275973, [66827, 70666, 73765, 73861, 82442]), (55801368062217, [82058, 82186])], [(35,0x10200000)]),
  (0, [(22046148436737, [66316, 66602, 67650, 67851, 68613, 69760, 70148, 70666, 74243, 74753, 75777, 77828, 81990, 82435, 82950, 83980, 98567, 100357, 102404]), (32590758685827, [66626, 69674, 69708, 73862, 86021, 106496]), (66709477263621, [66827, 69889, 73765, 82051]), (83647195202829, [82184])], [(32,0x81)]),
  (0, [(48434427505409, [66316, 66602, 67650, 67851, 68613, 69700, 69760, 70148, 70666, 74243, 74753, 75777, 77828, 81986, 82950, 83980, 102412]), (74355021032579, [66626, 69674, 69900, 73768, 73862, 86021, 100352, 106505]), (31525102556165, [66827, 81961, 82442]), (89444342465670, [82052]), (98291350625294, [98343])], [(32,0x81)]),
  (0, [(22046148438785, [66316, 66602, 67660, 67851, 68613, 69700, 69760, 70148, 70666, 74243, 74753, 75777, 77828, 81964, 81990, 82060, 82188, 82444, 82950, 98567, 102412]), (37109606229123, [66626, 69674, 73862, 86021, 106505]), (40321195578373, [66827, 69889, 73765]), (99713382131977, [98340])], [(32,0x81)]),
  (0, [(55079351854080, [66308, 66635, 67649, 67846, 69703, 69771, 69891, 70151, 70661, 74251, 74763, 75782, 77832, 81963, 82057, 82953, 98336, 100362, 106504]), (101210985638657, [66602, 68613, 69676, 81986, 83980, 98567]), (19516883315203, [73768, 73862]), (57913381622789, [66827, 82442]), (50785114695945, [82188])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(37487301469184, [66635, 67649, 68614, 69667, 69703, 69767, 74757, 75779, 77832, 81963, 82057, 82947, 86023, 98336, 100362, 114697]), (110350671129345, [66602, 70666, 73771, 73857, 81986]), (98560924331139, [83972, 106505]), (47867590103325, [102403])], [(24,0x0)]),
  (0, [(92758487902977, [67650, 67851, 69700, 69760, 70148, 74241, 75777, 77828, 81986, 83980, 98567, 100357, 102412, 106505]), (63106978012174, [69892, 73862, 82177, 82433]), (3887126130973, [82060, 114690]), (29164040464543, [86021])], [(21,0x0)]),
  (0, [(101808729623552, [67846, 69767, 69891, 70151, 74241, 77832, 82177, 86021, 98336, 100353, 114698]), (19293544655363, [69674, 73769, 73862, 75779, 82049, 83973, 98564, 106496]), (99713382131977, [82433, 102410]), (84839792515096, [81954])], [(22,0x0)]),
  (0, [(101554586430209, [67650, 69673, 69700, 69760, 70148, 73857, 74243, 75777, 77828, 81986, 82442, 83980, 98346, 100357, 102412]), (101894249387013, [73764, 106498, 114696]), (108509475154185, [82056]), (84850529951768, [81956]), (35496380897826, [86024])], [(21,0x0)]),
  (0, [(48778020000513, [69760, 70148, 70658, 73857, 74243, 74764, 77828, 82950, 98567, 102412, 114690]), (28424146599940, [81964, 82181, 82440, 86023, 98342, 106502]), (93098156364805, [69889, 73765]), (55801636497673, [82056])], [(21,0x5)]),
  (0, [(101541693172481, [70148, 70666, 73857, 74243, 74762, 81986, 82950, 102412]), (28192180153475, [69674, 69708, 73764, 77833, 81956, 86021, 106505, 114693]), (57913784275973, [82442]), (108509449988361, [82056, 98340])], [(20,0x74000)]),
  (0, [(55079485547520, [69703, 69771, 69891, 70151, 74251, 77832, 81963, 82057, 86021, 98336, 114697]), (48778020006657, [69674, 73857, 81986, 82442, 98567, 102410]), (57913784275973, [73764, 106498]), (63106978536462, [82177])], [(20,0x0)]),
  (0, [(83962403104897, [73860, 74243, 74753, 81986, 82054, 82948, 83974, 98567, 100357]), (89765368048771, [75779, 82188, 106496, 114688]), (83922073108493, [82438])], [(14,0x0)]),
  (0, [(39981926978305, [73857, 74243, 74764, 75777, 82950, 83970, 98567, 100354, 114690]), (107243737459203, [73768, 82049, 106496]), (13899001369221, [81960, 82440]), (63106978536462, [82177]), (56942754376463, [98336])], [(16,0x0)]),
  (0, [(3148287453953, [74243, 74764, 75777, 81986, 82948, 83980, 98340, 98567]), (107357017582723, [73766, 82180, 82438, 100352, 106505, 114693]), (96999024171543, [81952])], [(15,0x0)]),
  (0, [(14023555426565, [73861, 74245, 75781, 81960, 81995, 82056, 82442, 83974, 100363, 106501]), (48057348005128, [73771, 74754, 82954, 98338, 114696])], [(15,0x0)]),
  (0, [(39981926984449, [73857, 74764, 75777, 81955, 81986, 82950, 83980, 98567, 100357]), (107357553568899, [98347, 106496, 114688]), (13933321786373, [73765]), (2956358887689, [82056]), (107053083911182, [82177])], [(15,0x0)]),
  (0, [(92758426397441, [73857, 74243, 75777, 81986, 83980, 98340, 98567, 100357]), (107357548850307, [82050, 106496, 114688]), (13933321786373, [73764, 82442]), (107087443647502, [82177]), (36525895293463, [81952])], [(15,0x0)]),
  (0, [(2316349711360, [82057, 82953, 83974, 86023, 100362, 114696]), (72156002495619, [81993, 102409]), (49117691253765, [82185, 82442]), (46936823996681, [98567])], [(11,0x0)]),
  (0, [(13593647917825, [81986, 82950, 83980, 98567, 100352, 102412]), (55680502869123, [86021, 114688]), (49117691253765, [82442]), (99721537920264, [81958, 82182]), (54310885514254, [98343])], [(12,0x0)]),
  (0, [(75420500463744, [81963, 83972, 86023, 98336, 98564, 100362, 114698]), (31166506543873, [81986, 82950, 102412]), (28336099760132, [82056]), (99728112491784, [82182])], [(12,0x0)]),
  (0, [(99059950658560, [82057, 86021, 98336, 100357, 114696]), (92739157699329, [81986, 83980, 98567, 102412]), (49856286764166, [81956, 82180, 82436])], [(12,0x0)]),
  (0, [(13593647917825, [81986, 82181, 82950, 98567, 102412]), (28192448457859, [86021, 114688]), (57898751901957, [81957, 82053, 82440]), (46936798832905, [98340])], [(11,0x0)]),
  (0, [(39962599566081, [81986, 82950, 83980, 98567, 100357, 114689]), (80969275026563, [82188]), (49117733196805, [82049, 82442, 98337]), (2977565288713, [81962])], [(11,0x0)]),
  (0, [(101822017700864, [98560, 100362, 106496]), (57574123678849, [102412])], [(4,0x0)]),
  (0, [(57574113022721, [98567, 100354, 102412]), (45956735175171, [106496]), (19126513425422, [98343])], [(5,0x0)]),
  (0, [(81479844733952, [98336, 98562, 100362]), (31525913007109, [106498]), (20548544931849, [102410])], [(5,0x0)]),
  (0, [(36988273405059, [100352, 102405, 106505]), (10330420403214, [98343])], [(4,0x0)]),
  (0, [(57574113029377, [98567, 100357, 102412]), (93098156364805, [106498]), (44682718626698, [98345])], [(5,0x0)]),
  (0, [(81467764614144, [98336, 100357]), (57574114241281, [98567, 102410]), (45784897694851, [106496])], [(5,0x0)]),
  (0, [(55079888724992, [98336]), (110350671162113, [98566]), (45784902937731, [106496]), (48027627782412, [102402])], [(4,0x0)]),
  (0, [(63875444876288, [98336, 100362, 106505]), (21662534212872, [98565])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2120 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2120)).mpr
    (third_of_reject (532, 2084, 2120) plans532_2084_2120 (by decide +kernel))

private def plans2060_2576_4164 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (61, [], []),
  (0, [(29140165204992, [74241, 75782, 81963, 83974, 98826, 100359, 114697]), (15505412328579, [73768, 73862, 82050]), (80989356319384, [82440, 98346])], [(12,0x0)]),
  (69, [], []),
  (0, [(4641537006592, [82177, 86021, 98826, 100357, 114697]), (99698349744393, [82056, 82433, 102410]), (96864414997140, [83971])], [(9,0x0)]),
  (0, [(48383631428608, [81963, 82177, 82434, 86023, 98826, 100353, 102407, 114697]), (98632758484232, [83974, 98337])], [(10,0x0)]),
  (0, [(13197111860224, [81963, 83972, 86021, 100357, 102407, 114697]), (85473112562952, [82177, 98337]), (76587905157906, [82057])], [(9,0x0)]),
  (0, [(73120505533184, [81963, 82177, 86023, 98826, 102406, 114697]), (6273781569672, [82054]), (64156162305423, [98336]), (64955447157013, [82432])], [(9,0x0)]),
  (0, [(65973669993472, [81963, 82177, 98826, 100357, 114697]), (85874156506243, [82049]), (2930320660745, [82433, 83979, 98337])], [(9,0x0)]),
  (0, [(99508909376512, [98826, 100362, 102407])], [(3,0x0)]),
  (0, [(12206843899011, [100352, 102402]), (54652293373192, [98337, 98823])], [(4,0x0)]),
  (0, [(11547979160576, [98819, 100362, 102407]), (38594662471714, [98341])], [(4,0x0)]),
  (0, [(3382796001557, [100356]), (50853222650657, [102402]), (3425862949410, [98341])], [(3,0x0)]),
  (0, [(55528444271616, [98826, 102407]), (53003025915144, [98337])], [(3,0x0)]),
  (0, [(64324268858368, [98826, 100362]), (68241259729431, [98341])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4164 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4164)).mpr
    (third_of_reject (2060, 2576, 4164) plans2060_2576_4164 (by decide +kernel))

private def plans532_2240_4416 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(85951432370691, [82050, 98368, 98438, 114688]), (88512336139398, [81988, 82180, 82436, 83970, 98562]), (44118921748745, [98823])], [(10,0x0)]),
  (24, [], []),
  (0, [(85951432370691, [83979, 98347, 98368, 114688]), (58274435736710, [81953]), (6638841549838, [81986])], [(10,0x1830000003060000)]),
  (0, [(33174605801987, [81993, 98368, 114688]), (53706908385925, [82440, 98338, 98820]), (20033210227223, [81952])], [(11,0x1830000003060000)]),
  (0, [(50767060296195, [98368, 98438, 106496]), (88099386859785, [98567, 98823])], [(5,0x0)]),
  (0, [(50767060290051, [98438, 98817, 106496]), (35747320726662, [98569]), (24245313332238, [98343])], [(5,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(8934953363721, [98379, 106498]), (15450025615886, [98343])], [(5,0x3060000)]),
  (0, [(50698343426563, [98368, 106496]), (88099899615497, [98337, 98822])], [(6,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4416 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4416)).mpr
    (third_of_reject (532, 2240, 4416) plans532_2240_4416 (by decide +kernel))

private def plans2060_4164_4368 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(72193320027392, [82048, 83974, 114697]), (71339987176579, [100352]), (30527247294732, [82444]), (101189450766996, [98828])], [(6,0x0)]),
  (0, [(45907582786560, [82434, 83975, 98336, 98826, 100362, 114697])], [(7,0x2)]),
  (0, [(10723210697728, [83972, 98336, 100357, 114697])], [(6,0x102)]),
  (0, [(30514419997440, [98336, 98826, 114697])], [(6,0x8102)]),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4368 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4368)).mpr
    (third_of_reject (2060, 4164, 4368) plans2060_4164_4368 (by decide +kernel))

private def plans2060_4164_4624 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (0, [(11623602891017, [102410]), (105843525361932, [100356]), (71470501107736, [98345])], [(3,0x0)]),
  (0, [(57349778840576, [98336, 98819]), (99584507947273, [102410])], [(3,0x0)]),
  (0, [(66145334991872, [98336, 98819, 100362])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4624 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4624)).mpr
    (third_of_reject (2060, 4164, 4624) plans2060_4164_4624 (by decide +kernel))

private theorem checkedGroup1 : OutsideLastPlanGroup1_2.H1 := by
  intro key hk
  rw [OutsideLastPlanGroup1_2.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2120
  · exact checked2060_2576_4164
  · exact checked532_2240_4416
  · exact checked2060_4164_4368
  · exact checked2060_4164_4624

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_2

private def plans532_2084_2312 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(54667303328768, [49409, 66307, 66635, 66699, 67649, 67846, 69707, 69895, 70155, 70667, 73867, 74251, 74757, 77832, 81963, 83974, 100362, 114697]), (41081438612225, [50184, 51201, 66602, 68618, 69676, 75777, 81986, 82950, 98567]), (110587364780547, [86021]), (39222089222405, [66827, 82056, 82440]), (91535360712969, [82186, 99329])], [(35,0x10200000)]),
  (0, [(73521326533377, [49186, 49409, 51201, 66602, 66634, 66700, 67650, 67851, 68613, 69676, 69700, 70148, 70666, 73769, 73857, 74243, 75777, 77828, 81986, 82950, 83980, 98345, 98567]), (27917329998979, [66308, 81957, 82180, 100352, 114693]), (56822862594309, [66827, 69889, 82056, 82440]), (2510992742434, [86024])], [(35,0x10200000)]),
  (0, [(47520528077184, [49192, 49409, 50179, 66635, 66699, 67649, 67846, 69707, 69891, 70155, 70667, 73768, 73864, 74248, 74763, 77835, 81963, 83974, 98336, 98563, 114697]), (54030966992003, [66315, 68610, 69672, 82180, 82954, 86021]), (13593624516612, [66593, 82440, 99328]), (74391426318597, [66827, 82056]), (15278222728206, [81986])], [(35,0x10200000)]),
  (0, [(23489252565761, [66602, 67650, 67851, 68618, 69676, 69708, 70148, 73857, 74243, 74764, 75777, 77828, 81990, 82435, 82950, 83980, 98567, 106497]), (30872771766787, [66315, 66690, 70658, 73769, 86021, 100352]), (56813872613637, [66827, 69889, 82051, 99332]), (94202541759502, [66626, 82177])], [(32,0x81)]),
  (0, [(14693159545601, [66602, 67650, 67845, 68618, 69676, 69700, 70148, 73857, 74243, 74764, 75777, 77828, 81986, 82950, 83973, 98348]), (75385817639427, [66315, 66690, 69900, 70658, 73768, 86021, 100352]), (56803132588293, [66827, 81961, 82051, 82440, 99332, 106498]), (27548124549916, [66635])], [(32,0x81)]),
  (0, [(11944381688577, [66316, 66602, 66698, 67650, 67851, 68613, 69676, 69700, 69900, 70156, 70666, 74241, 74764, 75777, 77828, 81986, 83980, 86020, 98348, 98567]), (56813869995013, [66827, 73765, 73859, 82051, 82442, 100354, 106498]), (58550415567113, [66635, 82188]), (72242839487382, [81958])], [(32,0x81)]),
  (0, [(14693159545601, [66602, 67650, 67851, 68618, 69676, 69700, 70148, 73857, 74243, 74764, 77828, 81964, 81986, 82444, 82950, 86028, 98348, 98567]), (39668332733571, [66308, 66690, 70658, 75779, 106505]), (39221683950597, [66827, 69889, 73765, 82051]), (10693304929543, [99333]), (72171113497482, [82182]), (65059320569880, [66633])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(102688449506049, [69676, 69700, 73857, 74764, 75777, 77828, 81955, 81986, 82950, 83980]), (98011163798659, [70660, 73764, 86021, 100352, 106505]), (100794737628165, [99332, 114696]), (58298053174406, [82059, 98341])], [(24,0x190a64c99)]),
  (0, [(93857999530753, [67851, 69700, 69900, 70148, 74241, 75777, 77828, 81986, 83980, 98567, 106505]), (56263229644824, [82052, 82180, 82440, 100353]), (97985839860764, [73857]), (29859288305823, [114699]), (98636703208611, [86021])], [(19,0x5)]),
  (0, [(100159462181888, [67846, 69891, 70151, 74241, 77832, 82177, 86021, 98336, 100353, 114697]), (18743784122883, [69672, 73769, 73862, 75779, 82049, 83973, 98564, 106496]), (82548427397144, [81954, 82440])], [(20,0x0)]),
  (0, [(98613273959424, [67649, 69703, 69895, 70151, 77832, 82434, 86021, 98336, 98562, 100357, 114697]), (22625898048003, [69672, 73766, 74249, 75779, 82180, 83973]), (91998644737029, [106498]), (1880131961750, [81958, 81987])], [(21,0xe80)]),
  (0, [(100794737759237, [67658, 69697, 73764, 73861, 75782, 82442, 83972, 100354, 106498, 114696]), (82651506614296, [69667, 70147, 74250, 77824, 82052, 98346]), (100228032403615, [81962, 81994]), (37695404152866, [86024])], [(19,0x0)]),
  (0, [(49877531628289, [70658, 73857, 74243, 74764, 77828, 82950, 98348, 98567, 114690]), (10050837425667, [73769, 81955, 86021, 106496]), (31138523983876, [82181, 82440, 99328]), (56350988620041, [82056])], [(20,0x14285)]),
  (0, [(103740716428033, [70666, 73857, 74243, 74762, 81986, 82950, 99333]), (27642419620995, [73764, 77833, 81956, 86021, 106505]), (56814272648197, [82442, 114696]), (46753207821446, [82059]), (111258229057801, [98340])], [(19,0x74e9d)]),
  (0, [(54632808848384, [69703, 69895, 70151, 73867, 74251, 77832, 81963, 86021, 98336, 114697]), (93857996745473, [69676, 81986, 82181, 98567]), (31421993429507, [73769, 82050]), (56814272648197, [82442, 106498])], [(18,0x0)]),
  (0, [(111450182789889, [73857, 74243, 75777, 81986, 82948, 98567, 106505]), (75402992691715, [82188, 83973, 100352, 114688]), (3574430474505, [82056, 82442, 99335]), (46237674018192, [74754])], [(15,0x0)]),
  (0, [(41081438606081, [73857, 74243, 74764, 75777, 82950, 83970, 98348, 98567, 100354, 114690]), (10521136343555, [73768, 82188, 106496]), (12799489741445, [81960, 82056, 82440]), (102461757509897, [99335])], [(17,0x0)]),
  (0, [(11824532171013, [73867, 74245, 75781, 81960, 81995, 82056, 82442, 83974, 99332, 100358, 106506]), (49501951765638, [73760]), (44209057504520, [74754, 82954, 98338, 114696])], [(16,0x0)]),
  (0, [(39981926984449, [73857, 74764, 75777, 81955, 81986, 82950, 83980, 98348, 98567, 99338]), (110587364780547, [73769, 100352, 106496, 114688]), (3574834178313, [82056]), (107053083911182, [82177])], [(16,0x0)]),
  (0, [(100159453795328, [81991, 82055, 82183, 82439, 83975, 98336, 100357, 106503, 114697]), (19877119241347, [73862, 74250, 75779, 98560]), (12833810158597, [73764]), (36388445852183, [81952])], [(15,0x0)]),
  (0, [(3415861339136, [83974, 86023, 100362, 114696]), (84199085713923, [82946, 98564]), (48018179625989, [82185, 82442, 99332]), (47554895585545, [81994, 82056])], [(11,0x0)]),
  (0, [(14693159545601, [81986, 82950, 83980, 98348, 98567, 100352]), (57810806647299, [86021, 114688]), (48018179625989, [82442, 99332]), (111428946306182, [82180]), (96972759047432, [81958])], [(12,0x0)]),
  (0, [(33365529799425, [81986, 82950, 83980, 98567, 99338, 114689]), (84199085713923, [86021, 98347, 100352]), (103085668642820, [81960, 82056]), (58652388172934, [82180])], [(12,0x0)]),
  (0, [(98613273959424, [86021, 98336, 100357, 114696]), (94938180954881, [81986, 83980, 98567]), (4766351038468, [81964]), (49856295150726, [82060, 82180, 82436])], [(11,0x0)]),
  (0, [(14693159545601, [81986, 82181, 82950, 98348, 98567, 99333]), (31422259145219, [86021, 114688]), (48003155640581, [81958, 82056, 82438])], [(11,0x0)]),
  (0, [(42161622821633, [81986, 82950, 83980, 98567, 99338, 114689]), (80419514494083, [82188, 100352]), (66337928452100, [81964, 82440, 98342]), (48018221569029, [82049])], [(12,0x0)]),
  (0, [(100172750259200, [98560, 100362, 106496]), (59773146934401, [99338])], [(4,0x0)]),
  (0, [(58673624650497, [98348, 98567, 100354]), (45132063197699, [106496]), (93665664489737, [99335])], [(5,0x0)]),
  (0, [(30426401379333, [99332, 100354, 106498]), (81062183389959, [98561]), (21167020222473, [98340])], [(5,0x0)]),
  (0, [(84868725628034, [99340, 100363, 106504]), (40705867129990, [98341])], [(4,0x0)]),
  (0, [(91998644737029, [99332, 100354, 106498]), (93665664487689, [98340, 98567])], [(5,0x0)]),
  (0, [(58673625869057, [98348, 98567]), (89215070219395, [100352, 106505])], [(4,0x0)]),
  (0, [(56179400352768, [98336]), (111450182789889, [98566, 99333]), (49014713625091, [106496])], [(4,0x0)]),
  (0, [(64974956504064, [98336, 100362, 106505]), (49014713625091, [98564]), (20563022585096, [99329])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2312 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2312)).mpr
    (third_of_reject (532, 2084, 2312) plans532_2084_2312 (by decide +kernel))

private def plans532_2240_3076 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(107941130775043, [82946, 83979, 98344, 98432, 98560]), (11562080426629, [82187, 106498])], [(13,0xe850a14285)]),
  (0, [(107941130775043, [73769, 73862, 74249, 75778, 81960, 82050, 98344, 98432, 98560]), (11562122369669, [82187, 82440, 83972, 98820, 106498])], [(14,0x0)]),
  (0, [(74939138943491, [82441, 82946, 83977, 86021, 98432, 98564]), (99349767920904, [82054, 82182, 98823]), (32737007968524, [102402])], [(10,0x0)]),
  (0, [(55165777881603, [81960, 82946, 86021, 98344]), (29154322569861, [82187, 82440, 83974, 98571]), (82215433871628, [102402]), (54444502813590, [98827])], [(10,0x0)]),
  (0, [(90350149970435, [81960, 82946, 83979, 86021, 98344, 98438]), (50045043486213, [82051]), (99350153796872, [82181, 102407]), (38073744888464, [98567])], [(10,0x0)]),
  (0, [(3050596671756, [82187, 82444, 86022, 98339, 98436, 98571, 102402]), (38025700184720, [82050, 83977]), (28062339629974, [81958, 98822])], [(11,0x0)]),
  (0, [(28776559290883, [81960, 82441, 82954, 86021, 98344, 98438]), (55527569244805, [82051, 82184, 98571]), (2601586269448, [98823]), (74790837420950, [102411])], [(11,0x0)]),
  (0, [(83758851566083, [82188, 82946, 98438, 98564]), (46746508614277, [81960, 82049, 82440, 83974, 98337]), (92366127254791, [98828])], [(10,0x0)]),
  (0, [(46368882182659, [98438, 106496]), (73134787680901, [98571, 98825]), (56648895562646, [102411])], [(5,0x0)]),
  (0, [(29154325092997, [98338, 98571, 106498]), (111613689996422, [102401]), (1673045738390, [98822])], [(5,0x0)]),
  (0, [(38225223731715, [98432]), (99523066747525, [98338, 106498]), (46573327228168, [98823]), (15106424038414, [102412])], [(5,0x0)]),
  (0, [(73134787680901, [98338, 98434, 98571, 106498]), (108603041849612, [102402])], [(5,0x0)]),
  (0, [(20633569741315, [98438, 98564, 106496]), (90553782377736, [98342, 98823]), (81556006920216, [102411])], [(6,0x0)]),
  (0, [(54976809409536, [98442, 98826, 106504]), (46299760142851, [98344, 98560]), (50329730883852, [102402])], [(6,0x0)]),
  (0, [(46368479619587, [98344, 98432, 98560, 106508]), (20185048161544, [98823])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3076 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3076)).mpr
    (third_of_reject (532, 2240, 3076) plans532_2240_3076 (by decide +kernel))

private def plans532_2084_4368 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(4515414774784, [81991, 82055, 82439, 82947, 83974, 98442, 100362, 114697]), (44706759852293, [99332])], [(9,0x0)]),
  (0, [(35564553054977, [81986, 82950, 83980, 99338, 114689]), (44706759852293, [82440, 100363]), (99721509608712, [81958, 98338])], [(9,0x0)]),
  (0, [(37213820496641, [81986, 82950, 83980, 99338, 114689]), (68004417716612, [81964, 82056, 98342, 98440, 100361])], [(10,0x0)]),
  (0, [(101259015721984, [81991, 82055, 82439, 98336, 98442, 100357, 114697]), (14697459919617, [83980]), (102476083109128, [81958])], [(9,0x0)]),
  (0, [(68019450321156, [81964, 82440, 82953, 98342, 99331, 114690]), (50202139574533, [82049]), (52994471678217, [98437]), (555592325783, [81991])], [(9,0x0)]),
  (0, [(98523482817536, [98442, 100362, 106496]), (89267617964297, [99335])], [(4,0x0)]),
  (0, [(63326225828864, [98336, 98433, 100362]), (44582340938243, [106496]), (97483317985541, [99332])], [(5,0x0)]),
  (0, [(63339152544768, [98336, 100362]), (38637607692419, [99333, 106508])], [(4,0x0)]),
  (0, [(63326267773952, [98336, 98442, 99332, 100362]), (71095038918917, [106506])], [(5,0x0)]),
  (0, [(30340473791488, [98336, 98442, 100357, 106505])], [(4,0x0)]),
  (0, [(54530174751744, [98336, 98442, 106503]), (53502852874501, [99332])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4368 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4368)).mpr
    (third_of_reject (532, 2084, 4368) plans532_2084_4368 (by decide +kernel))

private def plans532_2084_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(48980353901059, [98564, 100352]), (36663489408134, [98432, 99338, 102405])], [(5,0x0)]),
  (0, [(4515238642944, [98562]), (24568727245958, [99338, 102405]), (20548141228041, [100356])], [(4,0x0)]),
  (0, [(36663220972678, [98432, 99338, 102405]), (55756105194760, [100363])], [(4,0x0)]),
  (0, [(73306947065349, [98434, 99332, 100354]), (36663489415814, [98569, 102405])], [(5,0x0)]),
  (0, [(58654297238273, [98567, 102412]), (93063897689603, [100352]), (23469349835910, [98432])], [(4,0x0)]),
  (0, [(52893750371328, [98442]), (49083433102851, [98563]), (45828605149452, [102402]), (85849295402386, [99339])], [(4,0x0)]),
  (0, [(61689306522624, [98442, 100362]), (1479117319302, [98569, 99329])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4610)).mpr
    (third_of_reject (532, 2084, 4610) plans532_2084_4610 (by decide +kernel))

private def plans2060_2576_4162 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (33, [], []),
  (0, [(37047222420744, [82177, 83974, 86018, 98823, 100363, 114696]), (111772241605266, [102408])], [(9,0x8c023)]),
  (33, [], []),
  (0, [(91374129650693, [82051, 82184, 98820, 114696]), (11737394356489, [102410]), (63056648580495, [86024])], [(8,0x4600023)]),
  (0, [(84890079865985, [82054, 83980, 98823, 114689]), (85891302828547, [100352]), (2941058064649, [82180])], [(8,0x4600023)]),
  (35, [], []),
  (0, [(54639408465160, [98823]), (38640631731089, [100353, 102411])], [(3,0x0)]),
  (0, [(76530722675717, [98820, 100354, 102410])], [(3,0x0)]),
  (35, [], []),
  (0, [(38597571517445, [102410]), (85383962538642, [98822])], [(2,0x0)]),
  (0, [(50706930739715, [100352]), (47362858592533, [98817])], [(2,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4162 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4162)).mpr
    (third_of_reject (2060, 2576, 4162) plans2060_2576_4162 (by decide +kernel))

private def plans2060_4116_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (0, [(1688267009281, [99338, 102412]), (55568833719427, [98347, 100352])], [(4,0x0)]),
  (0, [(20384461630595, [100352, 102409]), (3145579698180, [98342, 98822])], [(4,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4616)).mpr
    (third_of_reject (2060, 4116, 4616) plans2060_4116_4616 (by decide +kernel))

private theorem checkedGroup2 : OutsideLastPlanGroup1_2.H2 := by
  intro key hk
  rw [OutsideLastPlanGroup1_2.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2312
  · exact checked532_2240_3076
  · exact checked532_2084_4368
  · exact checked532_2084_4610
  · exact checked2060_2576_4162
  · exact checked2060_4116_4616

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_2

private def plans532_2084_2562 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(15002397027073, [66315, 66602, 66698, 67650, 67851, 68618, 69668, 69760, 70666, 74243, 74764, 75777, 77828, 81986, 82950, 83980, 99338, 102412]), (15548328455299, [66626, 69708, 70156, 73862, 81960, 86021, 100352]), (2251052585605, [66820, 69899, 82440]), (30073667355782, [82187, 98569])], [(32,0x81)]),
  (0, [(15002397190913, [66315, 66602, 66698, 67650, 67845, 68618, 69668, 69760, 70666, 73857, 74243, 74764, 75777, 77828, 81986, 82950, 83973, 99338, 102412]), (74629898971651, [66626, 86021, 98432, 100352]), (28776326105349, [66827, 69706, 69889, 70145, 81960, 82440]), (41989021673737, [82056])], [(32,0x81)]),
  (0, [(11394625874689, [66316, 66602, 66698, 67650, 67851, 68613, 69700, 69760, 70666, 74241, 74764, 75777, 81986, 83980, 86020, 98567, 100357, 102412]), (73676176764038, [73868, 81956, 82060, 82436]), (59099767689481, [66635, 69664, 70144, 82186, 98439]), (73839844991244, [66827]), (48228540722190, [69892, 77824])], [(32,0x81)]),
  (0, [(15002397190913, [66315, 66602, 66698, 67650, 67851, 68618, 69668, 69760, 70666, 73857, 74243, 74764, 77828, 81964, 81986, 82444, 82950, 98432, 98567, 99338, 102412]), (100485601700355, [66626, 75779, 86021]), (46231115147525, [66827, 69889, 82051]), (77228370280970, [69698, 82182]), (75433235813643, [70146])], [(32,0x81)]),
  (0, [(73908488379392, [66307, 66635, 67649, 67846, 69767, 69891, 70661, 74251, 74763, 77831, 81963, 83974, 98442, 98563, 100362]), (99389914622721, [66602, 66698, 68618, 69676, 69700, 70148, 73857, 75777, 81986, 82950, 99338]), (55164605171973, [66827, 82051, 82440]), (94765176115465, [82188])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(111211812039425, [73857, 75777, 77828, 81955, 81986, 82950, 86027, 100363]), (74871249721986, [82051, 83977, 99340, 114688]), (99145472805125, [74764, 102401]), (102263477512966, [98441])], [(24,0x193264c990a64c99)]),
  (0, [(93067725548289, [69760, 74241, 75777, 77828, 81986, 83980, 98567, 102412]), (21277574333574, [70154, 73856, 82060, 82186, 82436, 98442, 114692]), (3413747799307, [100359]), (3471100813580, [69698, 86022]), (102104609958926, [69892])], [(21,0xe85)]),
  (0, [(24241342261763, [69674, 69772, 70156, 73862, 74249, 75779, 77833, 82049, 83973, 86021, 98564, 100352, 114688]), (102370868047243, [82186, 98432, 102412]), (65043748299020, [82442]), (107757945199255, [69888, 81959])], [(20,0x1d)]),
  (0, [(94167239273217, [69664, 69888, 70144, 74241, 75777, 77828, 81986, 83980, 98567, 100352, 102412]), (90349379913989, [69700, 81960, 82440]), (91646318511238, [86028, 114692]), (45887634361095, [82182])], [(19,0xe85)]),
  (0, [(93619634350849, [69668, 69760, 73857, 74243, 75777, 77828, 81986, 83980, 86027, 100363, 102412]), (99145472936197, [69700, 70145, 81960, 82440]), (100442411533446, [82060, 98442, 114692])], [(19,0x5)]),
  (0, [(50186769273601, [73857, 74243, 74764, 77828, 82950, 98567, 99338, 102412, 114690]), (15548395563907, [81955, 86021, 98435]), (31722681516292, [82181, 82440]), (47631493661830, [82060])], [(20,0x50a14285)]),
  (0, [(102641204800001, [73857, 74243, 74764, 81958, 81986, 82054, 82438, 82950, 99333, 102404]), (55165007825157, [77834]), (100442411533446, [114692]), (100228115669260, [86022, 98436])], [(19,0x1d3a74e9d)]),
  (0, [(94167234390785, [69668, 69760, 73857, 74243, 77828, 81986, 82181, 98567, 102412]), (55165010446597, [69700, 69889, 70145, 81960, 82440]), (74054133557254, [82060, 98441, 114692]), (47526164384135, [86018])], [(18,0x0)]),
  (0, [(41390686907521, [74241, 74753, 75777, 81986, 82054, 83974, 98567, 99338]), (11047145711877, [73861, 82185, 82440]), (108966864065803, [82947, 100359]), (82272868057101, [98440, 114699])], [(15,0x0)]),
  (0, [(37782903722753, [73857, 74243, 74764, 75777, 82950, 83970, 98567, 99338, 100354, 114690]), (57564678980226, [81961, 82057, 82185, 82441, 98439])], [(15,0x0)]),
  (0, [(6206304168705, [74243, 74764, 75777, 81986, 82948, 83980, 98567, 99338]), (109238504555654, [81953, 82436, 114692]), (111166961069067, [82186, 100359])], [(13,0x0)]),
  (0, [(11171657812229, [73861, 75782, 81960, 81992, 82440, 83974, 100362]), (46957836377352, [74251, 74754, 82054, 82954, 114690]), (1116060326551, [98443, 99332])], [(14,0x0)]),
  (0, [(37782903728897, [73857, 74764, 75777, 81955, 81986, 82950, 83980, 98567, 99338]), (112545869867523, [100352, 114688]), (23206030847371, [82186, 98444]), (28626137231645, [82060])], [(14,0x0)]),
  (0, [(94167175670529, [73857, 74243, 75777, 81986, 83980, 98567]), (11184542714117, [81960, 82440, 100362]), (91646318511238, [82060, 114692]), (19796982995607, [98443]), (48061099119644, [82186])], [(13,0x0)]),
  (0, [(77069903074560, [81963, 82434, 83974, 98562, 102407, 114697]), (10054594865921, [81986, 82950, 99338, 100352]), (3685388289158, [86028]), (99721537920264, [82182])], [(12,0x0)]),
  (0, [(32025500003073, [81986, 82950, 83980, 98567, 102412, 114689]), (31191434756738, [81961, 82057, 82185, 86022, 98444]), (86157590800899, [100352]), (14408058770827, [99333])], [(13,0x0)]),
  (0, [(111190337202945, [81986, 82442, 98567, 114689]), (37993728590085, [82053, 82184, 83974, 100362, 102410]), (47665853400198, [81956, 86016, 98432])], [(12,0x0)]),
  (0, [(54667311715328, [81963, 98442, 114696]), (15002397190913, [81986, 82181, 82950, 98567, 99333, 102412]), (55165007825157, [82053, 82440]), (74054132466822, [86016])], [(12,0x0)]),
  (0, [(40821593025281, [81986, 82950, 83980, 98567, 114689]), (85642194725379, [82188, 100352]), (90349379913989, [81957, 82049, 82440, 99329]), (14958619890955, [98444])], [(12,0x0)]),
  (0, [(97011385900032, [98442, 98563, 100362]), (58982872951937, [99338, 102409])], [(5,0x0)]),
  (0, [(20121998207745, [98566, 99338, 102412]), (50629621336579, [100352]), (12516694655119, [98432])], [(5,0x0)]),
  (0, [(28777134033157, [100362, 102401]), (109238504555654, [98569, 99338])], [(4,0x0)]),
  (0, [(38644274594950, [99338, 100363, 102405]), (57043714879765, [98435])], [(4,0x0)]),
  (0, [(58982862302465, [98567, 99338, 102412]), (72757193869573, [100362]), (40690826357510, [98441])], [(5,0x0)]),
  (0, [(55375090985729, [98442, 98567, 100362, 102410])], [(4,0x0)]),
  (0, [(111759420435201, [98566, 99333]), (55165007825157, [98440, 102401])], [(4,0x0)]),
  (0, [(56247658946828, [98436, 100356]), (35228156250910, [98563]), (46755555417247, [99331])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2562 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2562)).mpr
    (third_of_reject (532, 2084, 2562) plans532_2084_2562 (by decide +kernel))

private def plans532_2084_3200 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(97912448134657, [98432, 99338, 102412]), (99240598056451, [86021, 106496]), (94765579806985, [98340])], [(24,0xc993264c993264c993264c990a64c99)]),
  (0, [(89116363500673, [69700, 69760, 70148, 74243, 75777, 77828, 81990, 82054, 82188, 82444, 98432, 98567, 102412, 106505]), (57373477241100, [73864, 86026]), (103754548503566, [69892])], [(19,0xe85)]),
  (0, [(101278872605963, [69676, 69772, 70146, 73760, 73857, 74241, 75777, 77825, 82050, 82437, 86016, 98432, 98562, 102412]), (66143796797708, [98339, 106502]), (24417913134094, [69892, 82177]), (83190642513944, [81954])], [(20,0x1d)]),
  (0, [(89116355110913, [69700, 69888, 70148, 74243, 75777, 77828, 81958, 81990, 82188, 82444, 98560, 102400]), (20067171280387, [69674, 73766, 86021, 98342, 106502])], [(19,0xe85)]),
  (0, [(15600877119753, [69664, 70144, 73770, 74245, 75781, 81962, 81994, 82056, 82442, 98340, 98439, 102410, 106503]), (4596919107852, [69698, 73864, 86022]), (41793717408279, [69771, 77824])], [(19,0x5)]),
  (0, [(44929729303297, [82444, 82950, 98432, 98567, 99338, 102412]), (32616037335300, [98342, 106502])], [(22,0xa000050a142850a142850a14285)]),
  (0, [(97693402475265, [82444, 82950, 98432, 99333, 102412]), (28871853878787, [106496]), (110158717430025, [98340])], [(21,0x3a0001d3a74e9d3a74e9d3a74e9d)]),
  (0, [(88910194420481, [69700, 69760, 70148, 73857, 74243, 77828, 81964, 81986, 82181, 82444, 98432, 98567, 102412]), (28863263516163, [69674, 73769, 82050, 86021]), (46427458062727, [98338]), (94765554641161, [106503]), (41787278367383, [69888])], [(20,0x0)]),
  (0, [(80320270478849, [73860, 74243, 74753, 75777, 81990, 82054, 82188, 82948, 98432, 98567, 99338]), (6804245881097, [82442]), (39735427974026, [106499])], [(13,0x0)]),
  (0, [(36133636281089, [73857, 74243, 74764, 81964, 82444, 82950, 98432, 98567, 99338]), (107794025424387, [73769, 75785, 82049, 98344, 106496]), (90407906331911, [82177])], [(15,0x0)]),
  (0, [(36339796977665, [74243, 74753, 75777, 81958, 81990, 82188, 82444, 98560, 99338]), (39735511860106, [98345, 106499]), (22163335353484, [73763]), (20195384857372, [82955])], [(13,0x0)]),
  (0, [(11171252551941, [73765, 73859, 75782, 81995, 82051, 82440, 98347, 99339, 106506]), (6826258639113, [74245, 74757, 81962, 98439]), (41116762758158, [82956])], [(14,0x0)]),
  (0, [(36133636287233, [73857, 74764, 81955, 81986, 82950, 98432, 98567, 99338]), (11184123287045, [73765, 75781, 82051, 106498]), (72815678344455, [82177]), (6804649584905, [98340])], [(14,0x0)]),
  (0, [(88910135700225, [73857, 74243, 81964, 81986, 82444, 98340, 98432, 98567]), (108028100716035, [73769, 75778, 82050]), (6804607641865, [106503]), (39735503471498, [82182])], [(13,0x0)]),
  (0, [(74884117038336, [82048, 82436, 86023, 98560, 99333]), (24465246989446, [81988, 82180, 98432, 102405]), (4036539594136, [82953])], [(10,0x0)]),
  (0, [(9745357219841, [81958, 81986, 82438, 82950, 98560, 99338, 102400]), (112528449547398, [82180, 86016, 98336])], [(10,0x0)]),
  (0, [(27318215846657, [81964, 81986, 82060, 82188, 82950, 98432, 98567, 99338, 102412]), (59751891414150, [86016, 98336])], [(11,0x0)]),
  (0, [(88892402117377, [81986, 82048, 98432, 98567, 102412]), (50852720225414, [81956, 82180, 82436, 86016, 98336])], [(10,0x0)]),
  (0, [(10295113034497, [81964, 81990, 82181, 82444, 82950, 98432, 98567, 99333, 102412]), (46353519100165, [82051]), (77344077458566, [86016, 98336])], [(12,0x0)]),
  (0, [(36114308868865, [81964, 81986, 82060, 82188, 82444, 82950, 98432, 98567, 99338]), (92503834643719, [98343])], [(10,0x0)]),
  (0, [(53931991411841, [98432, 98567, 99338, 102412, 106505])], [(5,0x0)]),
  (0, [(53725822325505, [98432, 98567, 99338, 102412]), (2594647451909, [106498]), (98613466812681, [98340])], [(6,0x0)]),
  (0, [(53725822167041, [98560, 99338, 102400]), (81611830151943, [106502]), (24396835629065, [98340])], [(5,0x0)]),
  (0, [(106708541156865, [98432, 99338]), (42080250004614, [102405, 106496]), (3377333384594, [98348])], [(5,0x0)]),
  (0, [(106708541156609, [98432, 98566, 99338]), (72756788598277, [106498]), (94765714024713, [98340]), (48627646185994, [102404])], [(6,0x0)]),
  (0, [(53931981974273, [98346, 98432, 98567, 102410]), (91962540038920, [106507])], [(5,0x0)]),
  (0, [(64425737561088, [98336, 98442, 106504]), (23792837991176, [98565]), (106537654279182, [99335])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3200 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3200)).mpr
    (third_of_reject (532, 2084, 3200) plans532_2084_3200 (by decide +kernel))

private def plans532_2084_4672 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(99622994445312, [98442, 98560, 100362]), (53725832981633, [102412])], [(4,0x0)]),
  (0, [(23469925149441, [98566, 102412]), (18194027784707, [98441, 100352]), (63347970802582, [98346])], [(5,0x0)]),
  (0, [(108680158850182, [98336, 98569, 102410]), (4571279859980, [100356])], [(4,0x0)]),
  (0, [(41620686963846, [98432, 102405]), (11429932030990, [100355]), (54294932664597, [98340])], [(4,0x0)]),
  (0, [(94938180954881, [98566]), (77155237762565, [98434, 100354]), (38311414680198, [98336, 102410])], [(5,0x0)]),
  (0, [(58928178865152, [98336, 98442]), (111430855371521, [98566]), (45784964279811, [102402])], [(4,0x0)]),
  (0, [(50132085842944, [98336, 98442, 100362]), (3127042583686, [98569])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4672 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4672)).mpr
    (third_of_reject (532, 2084, 4672) plans532_2084_4672 (by decide +kernel))

private def plans2060_4176_4612 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (0, [(88208332373122, [100354, 102406]), (26578013270661, [98338, 98820])], [(4,0x0)]),
  (0, [(88143911597061, [98338, 100354]), (15025216989449, [102410])], [(3,0x0)]),
  (0, [(35367353467653, [98338, 98824, 102406])], [(3,0x0)]),
  (0, [(44376089309829, [98337, 98820, 100354])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4612 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4612)).mpr
    (third_of_reject (2060, 4176, 4612) plans2060_4176_4612 (by decide +kernel))

private def plans2060_4164_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(36011978136320, [98336, 102406]), (98493853669380, [98569])], [(3,0x0)]),
  (0, [(44808113099776, [98336, 100362]), (74406466511236, [98569])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4640)).mpr
    (third_of_reject (2060, 4164, 4640) plans2060_4164_4640 (by decide +kernel))

private theorem checkedGroup3 : OutsideLastPlanGroup1_2.H3 := by
  intro key hk
  rw [OutsideLastPlanGroup1_2.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2562
  · exact checked532_2084_3200
  · exact checked532_2084_4672
  · exact checked2060_4176_4612
  · exact checked2060_4164_4640

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_2

private def plans532_2084_2192 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (28, [], []),
  (28, [], []),
  (0, [(17978809461505, [41002, 66316, 66602, 66634, 68613, 74243, 74762, 81986, 82950, 98348, 114694]), (35820641200643, [49187, 66690, 73769, 106496]), (56803937894661, [66827, 82440]), (53065407857558, [81958])], [(36,0xe003870000387000038700003800e1c3870e00380000000000813800e00)]),
  (0, [(88175754816001, [49281, 50180, 53259, 66315, 66634, 66698, 66826, 67650, 68618, 69760, 70666, 73857, 74243, 74764, 75777, 81958, 81986, 82950, 83974, 102404]), (72644300767874, [66602, 69702, 70150, 77828, 82057, 82185, 82441, 86022, 99340]), (53756424628739, [69674, 114688]), (37023065966853, [69889]), (54262923166854, [98444])], [(35,0x10200000)]),
  (28, [], []),
  (0, [(11071112676482, [49189, 49283, 53255, 66304, 67659, 69702, 70150, 70662, 73764, 73864, 75784, 77828, 81992, 82185, 82954, 86025, 98344, 98440]), (27368144513539, [66626, 66690, 69674, 69772, 74249, 83973, 114688]), (97455261811846, [66594, 68613, 81956, 82060, 82437, 102405]), (107593555516168, [69893]), (88114023580045, [66819])], [(35,0x10200000)]),
  (28, [], []),
  (0, [(17807010638337, [66315, 66602, 66634, 66698, 66826, 67650, 68618, 69760, 70666, 73857, 74243, 74762, 75777, 82435, 82950, 83974, 99338, 102404, 106497]), (19797680923266, [69702, 70150, 73761, 77828, 81992, 82057, 82185, 86022, 98444]), (27213531556355, [69674]), (47869603234053, [69889])], [(32,0x81)]),
  (28, [], []),
  (0, [(9182717717249, [66316, 66602, 66634, 66698, 66826, 67650, 68613, 69760, 70666, 74241, 74762, 75777, 81986, 82182, 83980, 86020, 102412]), (98962518123650, [69702, 70150, 73761, 77828, 98337, 98434, 106504]), (18525842474118, [73856, 81956, 82436]), (8949186380173, [69673]), (32575889969808, [69893, 82049])], [(32,0x81)]),
  (28, [], []),
  (1, [], []),
  (1, [], []),
  (0, [(105952624388865, [67650, 68611, 69700, 69760, 70666, 73771, 73857, 75777, 77828, 81955, 81986, 82950, 86027, 99338, 114694]), (97462011833859, [69674, 83973, 98438, 106496]), (100784402874629, [74764, 82051]), (59757528515718, [98338, 102405])], [(26,0x64c99)]),
  (0, [(88347553639169, [69760, 70148, 73857, 74243, 75777, 81986, 82182, 83980, 102412, 106505, 114694]), (70521837537677, [77826, 82438]), (97707234550798, [69703, 69892, 98438]), (20204151351311, [82056, 86024])], [(19,0x1c)]),
  (0, [(88347553633025, [70148, 73857, 74243, 75777, 82182, 83970, 102412, 114690]), (18297141071363, [69674, 73769, 77833, 81957, 82049, 98438, 106496]), (103477895861515, [86016]), (70521837529485, [82437, 98347]), (18370599181326, [69892])], [(20,0xe00)]),
  (0, [(93673312954369, [70148, 74243, 75777, 81958, 81986, 83974, 102400]), (18297174633987, [69674, 69697, 73766, 82438, 86021, 98342, 106496, 114688]), (91988309983493, [82184]), (70521775145357, [77827])], [(19,0x380001c)]),
  (0, [(88347561995009, [70148, 73771, 73857, 74243, 75777, 81986, 83980, 86027, 102412, 114694]), (100784403005701, [69697, 82051, 82440, 98435, 106498]), (26541372424589, [77826, 81962, 98347])], [(21,0x3800e1c)]),
  (28, [], []),
  (0, [(97960489259776, [70151, 73768, 73864, 74248, 86021, 98336, 98442, 102406, 106501, 114697]), (88347553639169, [81986, 82181]), (27093267131907, [82050]), (56803937894661, [82440]), (70752645842054, [81954]), (19884291492496, [77828])], [(20,0x3870e1c)]),
  (28, [], []),
  (28, [], []),
  (28, [], []),
  (28, [], []),
  (28, [], []),
  (0, [(88347494918913, [74243, 81986, 98340, 114694]), (106258104331779, [73769, 106496]), (12823478026501, [82440]), (79395743662998, [81958])], [(14,0x3800e0038700003800e00)]),
  (0, [(71585632486656, [82048, 83974, 86023, 99333, 114697]), (11071649612930, [81992, 82185, 82436]), (79869825789443, [82946, 98438]), (19071303363718, [102405])], [(11,0x0)]),
  (28, [], []),
  (0, [(26768459836161, [81986, 82182, 82950, 83980, 99338, 102412, 114689]), (79869825789443, [86021, 98347, 98438]), (54254400349318, [82060]), (89864735824648, [81959])], [(12,0x0)]),
  (0, [(88341110991617, [81986, 82182, 83980, 102412, 114689]), (45458307327110, [82060, 82436, 86016, 98336, 98432]), (11408058329103, [81963])], [(11,0x0)]),
  (28, [], []),
  (28, [], []),
  (0, [(52991391116417, [99338, 102412, 106505]), (92566152847625, [98436])], [(4,0x0)]),
  (0, [(17978809461505, [99334, 102412]), (44685420137987, [98438, 106496]), (92463073646857, [98340])], [(5,0x0)]),
  (28, [], []),
  (28, [], []),
  (0, [(56462983179521, [98432, 99338, 102412]), (74396123939077, [106498]), (92566152859913, [98340])], [(5,0x0)]),
  (0, [(53163181550337, [98346, 102410, 106506]), (88665918287363, [98438])], [(4,0x0)]),
  (28, [], []),
  (28, [], []),
  (0, [], []),
  (28, [], []),
  (0, [], []),
  (28, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2192 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2192)).mpr
    (third_of_reject (532, 2084, 2192) plans532_2084_2192 (by decide +kernel))

private def plans532_2084_3080 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(106502380301057, [81955, 81986, 82950, 86027, 99338]), (73770798505090, [98336, 100363]), (97461944724611, [83973, 106496]), (54724633724038, [102405])], [(24,0xc993264c993264c990a64c99)]),
  (0, [(88910194256641, [69700, 69760, 70148, 74243, 75777, 77828, 81986, 83980, 102412, 106505]), (57269190074380, [73865, 82435, 86026, 100355]), (98256990364686, [69892, 82177]), (46464461257886, [98563])], [(19,0xe85)]),
  (0, [(96860927298560, [69767, 69891, 70151, 74241, 77832, 82177, 86021, 100353, 106504]), (65268912194690, [73761, 98560, 102410]), (18297107524739, [69674, 73862, 75779, 81960, 83973, 98344]), (4492631941132, [82442])], [(20,0x1d)]),
  (0, [(88910194256641, [69664, 69700, 69888, 70144, 74243, 75777, 77828, 81986, 83980, 100352, 102412]), (20067204506755, [73766, 81957, 82438, 106505]), (35373798429701, [86017, 98563]), (6820560962454, [98341]), (97433795408157, [82188])], [(21,0xe85)]),
  (0, [(35373798429701, [69675, 69697, 70145, 73765, 73861, 75782, 81995, 82442, 83974, 86017, 100354, 106498]), (4492630892556, [69762]), (65775614626064, [77828, 98342]), (298942409875, [74244, 102405]), (18247479701789, [81957])], [(19,0x5)]),
  (0, [(18541450078977, [82181, 82950, 99333, 102412]), (9501048071299, [98344, 98563, 106496]), (27874390818820, [82440, 86023])], [(20,0x142850a142850a14285)]),
  (0, [(97693402376961, [81986, 82950, 99333, 102412]), (27093200546947, [81960, 86021, 98344, 106496]), (52965984474117, [82442])], [(19,0xe9d3a74e9d3a74e9d)]),
  (0, [(52880462291968, [69703, 69771, 69891, 70151, 74251, 77832, 81963, 86021, 106504]), (88910194256641, [81986, 82181, 102412]), (28863297004675, [69674, 73862]), (52965983425541, [73764, 82442, 98564]), (33215285560214, [98341])], [(18,0x0)]),
  (0, [(83962402941057, [73860, 74243, 74753, 81986, 82948, 83974, 99338, 106497]), (88665851702403, [75779, 82188, 82440, 100352]), (48183428581648, [98563])], [(13,0x0)]),
  (0, [(36133636117249, [73858, 74243, 74764, 75777, 82950, 83970, 99338, 100354]), (56464227763330, [73761, 82176, 98343, 98560, 106504]), (9490369358979, [81960]), (8951201567365, [82440])], [(15,0x0)]),
  (0, [(949264034561, [74243, 74764, 75777, 81986, 82948, 83980, 98340, 99338]), (108028134728835, [73766, 81957, 82438, 100352, 106505]), (8985516839941, [98563]), (4605626329353, [82188])], [(15,0x0)]),
  (0, [(9075753101573, [73861, 74245, 75781, 81960, 81995, 82442, 83974, 99332, 100363, 106501]), (101249579687948, [73763, 74754]), (48196313483536, [98342]), (10106244700325, [82952])], [(14,0x0)]),
  (0, [(36133636123393, [74764, 75777, 81955, 81986, 82950, 83980, 99338]), (106258037746819, [73862, 98344, 100352, 106496]), (8985519363077, [73765]), (107053083911182, [82177]), (37668393917598, [98563])], [(14,0x0)]),
  (0, [(88910135536385, [73860, 74243, 75777, 81986, 83980, 98340]), (108028125817987, [100352, 106505]), (8985518314501, [73764, 82442, 98564]), (107087443647502, [82177]), (91957702232336, [81957])], [(13,0x0)]),
  (0, [(117058020352, [83974, 86023, 98568, 100362, 102408]), (79869758680579, [82440, 82946]), (44169891451909, [82185, 99332]), (19620924959878, [81988])], [(10,0x0)]),
  (0, [(10295112870657, [81990, 82950, 83980, 99338, 100352, 102412]), (53481479613571, [81960, 86021, 98344]), (44169891451909, [82442, 98563]), (107580647222406, [82180])], [(12,0x0)]),
  (0, [(74882825195648, [81963, 83972, 86023, 98336, 99332, 100362]), (27318215748353, [81986, 82950, 102412]), (28063356411010, [82185, 98564])], [(11,0x0)]),
  (0, [(96861195805696, [83974, 86021, 98568, 100357, 102408]), (88890866903809, [81986]), (45904917900422, [81956, 82180, 82436, 98336])], [(10,0x0)]),
  (0, [(52880739537920, [81963, 86023, 98568, 102408]), (9745357056769, [81986, 82181, 82950, 99333]), (27092932111491, [98344]), (52950949576965, [82440])], [(10,0x0)]),
  (0, [(36114308770561, [81986, 82950, 83980, 99338]), (79869758680195, [81960, 82188, 98344, 100352]), (44169933394949, [82433]), (27024754330642, [98565])], [(10,0x0)]),
  (0, [(96874215375872, [100362, 106504]), (53725830556801, [99338, 102412]), (38634218069256, [98565])], [(5,0x0)]),
  (0, [(18541450078977, [98566, 99338, 102412]), (44685420137603, [98344, 100352, 106496])], [(6,0x0)]),
  (0, [(81020434865282, [98336, 99340, 100363, 106504]), (37132447679622, [102405])], [(5,0x0)]),
  (0, [(53725822168321, [99338, 102412]), (88150356562949, [100354, 106498]), (45232474440586, [98345]), (99206151096734, [98563])], [(6,0x0)]),
  (0, [(53725822167809, [98346, 100362, 102410]), (20067204506755, [106505]), (91410770959624, [98565])], [(5,0x0)]),
  (0, [(52880865469440, [106504]), (106502380301057, [98566, 99333]), (44685386591363, [98344]), (48551614418956, [102402])], [(5,0x0)]),
  (0, [(61676421620736, [100362, 106504]), (44685386591363, [98344]), (8985519363077, [99332]), (21042032024840, [98565])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3080 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3080)).mpr
    (third_of_reject (532, 2084, 3080) plans532_2084_3080 (by decide +kernel))

private def plans532_2084_4162 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (29, [], []),
  (0, [(41081441391361, [73858, 74241, 75777, 83970, 98567, 100354, 106505, 114690]), (15514035300867, [82050]), (9003269136649, [82180, 82442, 98436])], [(12,0x0)]),
  (0, [(21544422740992, [74251, 100357, 114697]), (5897069308673, [75777, 81986, 83980, 98567, 106505]), (103788908239886, [82177, 82433])], [(10,0x0)]),
  (0, [(30340515763200, [74251, 82048, 98442, 100357, 114697]), (15020348545285, [73859, 81992, 82440, 83972, 106506]), (35962720099592, [75776])], [(11,0x0)]),
  (0, [(3952236696576, [83972, 98442, 100357, 114697]), (41081441397505, [75777, 81986, 98567, 106505]), (90957754485767, [82057, 82177]), (35988489902856, [73866])], [(11,0x0)]),
  (0, [(14693159545601, [81986, 83980, 98567, 100352, 102412]), (107030891408518, [82180, 82436, 86016]), (98622021059848, [114692])], [(9,0x0)]),
  (0, [(32266018171649, [81986, 83980, 98567, 102412, 114689]), (97038396643716, [82056, 86019]), (54254333275270, [82180, 98432]), (88765074774792, [100363])], [(10,0x0)]),
  (0, [(73771191505792, [82048, 86021, 98442, 114697]), (14693162330881, [81986, 82181, 98567, 102412]), (47453836024069, [82440])], [(9,0x0)]),
  (0, [(74320980874240, [82048, 98442, 100357, 114697]), (41062111193857, [81986, 83980, 98567]), (2966827868425, [82180, 82433])], [(9,0x0)]),
  (0, [(58673627435777, [98567, 100354, 102412, 106505]), (39047196054662, [98442])], [(5,0x0)]),
  (0, [(58673635306625, [98567, 100352, 102412, 106505])], [(4,0x0)]),
  (0, [(85401977624837, [98440, 106498]), (36307812232326, [100363, 102405])], [(4,0x0)]),
  (0, [(91658984664193, [98567, 102412, 106505]), (91431758930188, [98436, 100355])], [(5,0x0)]),
  (0, [(58673635306625, [98567, 102412, 106505]), (38672733444357, [98440])], [(4,0x0)]),
  (0, [(47932659966976, [98442, 100362, 106505]), (18363999329544, [98565])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4162 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4162)).mpr
    (third_of_reject (532, 2084, 4162) plans532_2084_4162 (by decide +kernel))

private def plans532_2084_4416 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(85917072109059, [81986, 82050, 83973, 100352, 114688]), (23469366617222, [82180, 82436, 98432, 98569])], [(9,0x0)]),
  (0, [(41062052473601, [81986, 83980, 98567, 100352, 114689]), (111428954662022, [81953, 82180, 82436, 98336])], [(9,0x0)]),
  (0, [(32265959451393, [81986, 83980, 98340, 98567, 114689]), (85917072109059, [82050, 100352]), (14671931417734, [82180, 98432]), (44187640703241, [81961])], [(10,0x0)]),
  (0, [(14693100825345, [81986, 82181, 98340, 98567]), (24344420953603, [81955, 98435, 114688]), (53500708012293, [82053, 82440])], [(9,0x0)]),
  (0, [(58673568197761, [98567, 106505]), (50715520255491, [98432, 100352])], [(4,0x0)]),
  (0, [(62226311023616, [98336, 98442, 100357, 106505]), (54275578139393, [98567])], [(5,0x0)]),
  (0, [(24344488061059, [100352, 106496]), (17799723919369, [98337, 98567])], [(4,0x0)]),
  (0, [(83941029389442, [98438]), (107906767891971, [100352]), (11766885522696, [98338]), (88168064405769, [106498])], [(4,0x0)]),
  (0, [(58673565936897, [98340, 98567]), (24344421477891, [100352, 106496]), (71107926431237, [98434])], [(5,0x0)]),
  (0, [(111450124069633, [98340, 98566]), (50732700020227, [98435, 106496])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4416 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4416)).mpr
    (third_of_reject (532, 2084, 4416) plans532_2084_4416 (by decide +kernel))

private def plans2060_2576_4612 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(97000916917248, [98826]), (70489758904965, [99337])], [(4,0x810000)]),
  (0, [(70650551743109, [98338]), (58500589296904, [98823, 99329])], [(5,0x40800000)]),
  (0, [(14846514043904, [98819]), (70489758904965, [98338]), (97961228971540, [99340])], [(5,0x40800000)]),
  (0, [(44095398097925, [98338, 100354, 102410]), (67330903653640, [99329])], [(4,0x0)]),
  (0, [(94268937477384, [98337, 100358]), (18147260881934, [98827, 102412])], [(4,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4612 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4612)).mpr
    (third_of_reject (2060, 2576, 4612) plans2060_2576_4612 (by decide +kernel))

private def plans2060_4416_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(49899476888707, [98347]), (55848680686738, [98570])], [(2,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4640)).mpr
    (third_of_reject (2060, 4416, 4640) plans2060_4416_4640 (by decide +kernel))

private theorem checkedGroup4 : OutsideLastPlanGroup1_2.H4 := by
  intro key hk
  rw [OutsideLastPlanGroup1_2.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2192
  · exact checked532_2084_3080
  · exact checked532_2084_4162
  · exact checked532_2084_4416
  · exact checked2060_2576_4612
  · exact checked2060_4416_4640

end

private theorem verifiedBranch2 : OutsideLastPlanBranch1.H2 :=
  OutsideLastPlanGroup1_2.main checkedGroup1 checkedGroup2 checkedGroup3 checkedGroup4

end OutsideLastPlanProof2

namespace OutsideLastPlanProof3

/- Verify the four certificate sets for the outside-star mask group. -/

namespace OutsideLastPlanGroup1_3

private noncomputable def Need : (Nat × Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec

private def group1 : List (Nat × Nat × Nat) := [(532, 2084, 2128), (2060, 2576, 4176), (2060, 2576, 4168), (532, 2240, 4736), (2060, 4176, 4640), (2060, 4176, 4736)]
theorem group1_eq : group1 = [(532, 2084, 2128), (2060, 2576, 4176), (2060, 2576, 4168), (532, 2240, 4736), (2060, 4176, 4640), (2060, 4176, 4736)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(532, 2084, 2306), (532, 2240, 3074), (532, 2084, 4384), (532, 2084, 4640), (2060, 2576, 4616), (2060, 4416, 4610), (532, 2084, 4114), (532, 2084, 4228), (532, 2084, 5124), (532, 2084, 5152), (532, 2084, 5376), (532, 2084, 6160), (532, 2084, 6400), (532, 2240, 2306), (532, 2240, 2320), (532, 2240, 3088), (532, 2240, 4132), (532, 2240, 4164), (532, 2240, 4228), (532, 2240, 4356), (532, 2240, 4384), (532, 2240, 5124), (532, 2240, 5152), (532, 2240, 5376), (532, 2240, 6152), (532, 2240, 6400), (2060, 2576, 3074), (2060, 2576, 4228), (2060, 2576, 4356), (2060, 2576, 4384), (2060, 2576, 5122), (2060, 2576, 5136), (2060, 2576, 5248), (2060, 2576, 6176), (2060, 2576, 6400), (2060, 4116, 4168), (2060, 4116, 4360), (2060, 4116, 4864), (2060, 4116, 5152), (2060, 4116, 5376), (2060, 4116, 6208), (2060, 4116, 6656), (2060, 4164, 4354), (2060, 4164, 4864), (2060, 4164, 5136), (2060, 4164, 5376), (2060, 4164, 6176), (2060, 4164, 6656), (2060, 4176, 4354), (2060, 4176, 4384), (2060, 4176, 5124), (2060, 4176, 5248), (2060, 4176, 6176), (2060, 4176, 6656), (2060, 4416, 5122), (2060, 4416, 5136), (2060, 4416, 6146), (2060, 4416, 6272)]
theorem group2_eq : group2 = [(532, 2084, 2306), (532, 2240, 3074), (532, 2084, 4384), (532, 2084, 4640), (2060, 2576, 4616), (2060, 4416, 4610), (532, 2084, 4114), (532, 2084, 4228), (532, 2084, 5124), (532, 2084, 5152), (532, 2084, 5376), (532, 2084, 6160), (532, 2084, 6400), (532, 2240, 2306), (532, 2240, 2320), (532, 2240, 3088), (532, 2240, 4132), (532, 2240, 4164), (532, 2240, 4228), (532, 2240, 4356), (532, 2240, 4384), (532, 2240, 5124), (532, 2240, 5152), (532, 2240, 5376), (532, 2240, 6152), (532, 2240, 6400), (2060, 2576, 3074), (2060, 2576, 4228), (2060, 2576, 4356), (2060, 2576, 4384), (2060, 2576, 5122), (2060, 2576, 5136), (2060, 2576, 5248), (2060, 2576, 6176), (2060, 2576, 6400), (2060, 4116, 4168), (2060, 4116, 4360), (2060, 4116, 4864), (2060, 4116, 5152), (2060, 4116, 5376), (2060, 4116, 6208), (2060, 4116, 6656), (2060, 4164, 4354), (2060, 4164, 4864), (2060, 4164, 5136), (2060, 4164, 5376), (2060, 4164, 6176), (2060, 4164, 6656), (2060, 4176, 4354), (2060, 4176, 4384), (2060, 4176, 5124), (2060, 4176, 5248), (2060, 4176, 6176), (2060, 4176, 6656), (2060, 4416, 5122), (2060, 4416, 5136), (2060, 4416, 6146), (2060, 4416, 6272)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(532, 2084, 2624), (532, 2084, 3328), (532, 2084, 4736), (2060, 2576, 4610)]
theorem group3_eq : group3 = [(532, 2084, 2624), (532, 2084, 3328), (532, 2084, 4736), (2060, 2576, 4610)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(2060, 2576, 3136), (2060, 2576, 3104), (532, 2084, 4168), (2060, 2576, 4116), (2060, 2576, 4114), (2060, 4176, 4610)]
theorem group4_eq : group4 = [(2060, 2576, 3136), (2060, 2576, 3104), (532, 2084, 4168), (2060, 2576, 4116), (2060, 2576, 4114), (2060, 4176, 4610)] := rfl

private def H1 : Prop := ∀ key ∈ group1, Need key

private def H2 : Prop := ∀ key ∈ group2, Need key

private def H3 : Prop := ∀ key ∈ group3, Need key

private def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
private theorem main : H1 → H2 → H3 → H4 → OutsideLastPlanBranch1.H3 := by
  intro h1 h2 h3 h4 key hk
  rw [OutsideLastPlanBranch1.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (532, 2084, 2128) (by decide)
  · exact h2 (532, 2084, 2306) (by decide)
  · exact h3 (532, 2084, 2624) (by decide)
  · exact h4 (2060, 2576, 3136) (by decide)
  · exact h4 (2060, 2576, 3104) (by decide)
  · exact h3 (532, 2084, 3328) (by decide)
  · exact h2 (532, 2240, 3074) (by decide)
  · exact h4 (532, 2084, 4168) (by decide)
  · exact h1 (2060, 2576, 4176) (by decide)
  · exact h2 (532, 2084, 4384) (by decide)
  · exact h4 (2060, 2576, 4116) (by decide)
  · exact h1 (2060, 2576, 4168) (by decide)
  · exact h2 (532, 2084, 4640) (by decide)
  · exact h3 (532, 2084, 4736) (by decide)
  · exact h4 (2060, 2576, 4114) (by decide)
  · exact h1 (532, 2240, 4736) (by decide)
  · exact h2 (2060, 2576, 4616) (by decide)
  · exact h3 (2060, 2576, 4610) (by decide)
  · exact h4 (2060, 4176, 4610) (by decide)
  · exact h2 (2060, 4416, 4610) (by decide)
  · exact h1 (2060, 4176, 4640) (by decide)
  · exact h1 (2060, 4176, 4736) (by decide)
  · exact h2 (532, 2084, 4114) (by decide)
  · exact h2 (532, 2084, 4228) (by decide)
  · exact h2 (532, 2084, 5124) (by decide)
  · exact h2 (532, 2084, 5152) (by decide)
  · exact h2 (532, 2084, 5376) (by decide)
  · exact h2 (532, 2084, 6160) (by decide)
  · exact h2 (532, 2084, 6400) (by decide)
  · exact h2 (532, 2240, 2306) (by decide)
  · exact h2 (532, 2240, 2320) (by decide)
  · exact h2 (532, 2240, 3088) (by decide)
  · exact h2 (532, 2240, 4132) (by decide)
  · exact h2 (532, 2240, 4164) (by decide)
  · exact h2 (532, 2240, 4228) (by decide)
  · exact h2 (532, 2240, 4356) (by decide)
  · exact h2 (532, 2240, 4384) (by decide)
  · exact h2 (532, 2240, 5124) (by decide)
  · exact h2 (532, 2240, 5152) (by decide)
  · exact h2 (532, 2240, 5376) (by decide)
  · exact h2 (532, 2240, 6152) (by decide)
  · exact h2 (532, 2240, 6400) (by decide)
  · exact h2 (2060, 2576, 3074) (by decide)
  · exact h2 (2060, 2576, 4228) (by decide)
  · exact h2 (2060, 2576, 4356) (by decide)
  · exact h2 (2060, 2576, 4384) (by decide)
  · exact h2 (2060, 2576, 5122) (by decide)
  · exact h2 (2060, 2576, 5136) (by decide)
  · exact h2 (2060, 2576, 5248) (by decide)
  · exact h2 (2060, 2576, 6176) (by decide)
  · exact h2 (2060, 2576, 6400) (by decide)
  · exact h2 (2060, 4116, 4168) (by decide)
  · exact h2 (2060, 4116, 4360) (by decide)
  · exact h2 (2060, 4116, 4864) (by decide)
  · exact h2 (2060, 4116, 5152) (by decide)
  · exact h2 (2060, 4116, 5376) (by decide)
  · exact h2 (2060, 4116, 6208) (by decide)
  · exact h2 (2060, 4116, 6656) (by decide)
  · exact h2 (2060, 4164, 4354) (by decide)
  · exact h2 (2060, 4164, 4864) (by decide)
  · exact h2 (2060, 4164, 5136) (by decide)
  · exact h2 (2060, 4164, 5376) (by decide)
  · exact h2 (2060, 4164, 6176) (by decide)
  · exact h2 (2060, 4164, 6656) (by decide)
  · exact h2 (2060, 4176, 4354) (by decide)
  · exact h2 (2060, 4176, 4384) (by decide)
  · exact h2 (2060, 4176, 5124) (by decide)
  · exact h2 (2060, 4176, 5248) (by decide)
  · exact h2 (2060, 4176, 6176) (by decide)
  · exact h2 (2060, 4176, 6656) (by decide)
  · exact h2 (2060, 4416, 5122) (by decide)
  · exact h2 (2060, 4416, 5136) (by decide)
  · exact h2 (2060, 4416, 6146) (by decide)
  · exact h2 (2060, 4416, 6272) (by decide)

end OutsideLastPlanGroup1_3

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_3

private def plans532_2084_2128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(81570846448640, [41100, 43011, 49280, 66307, 66635, 67649, 67846, 68614, 69703, 69771, 69891, 70151, 74251, 74757, 77832, 81963, 86023, 98434, 100362, 114698]), (109010653948033, [51202, 66602, 66698, 81986, 82054, 82438, 83974]), (45716181899779, [70658, 73769, 73862, 75779, 82946, 106496]), (100160142742039, [82183])], [(36,0x810000000)]),
  (0, [(28794288315392, [43013, 66307, 66635, 66699, 67649, 67846, 68614, 69703, 70151, 70667, 73867, 74251, 74757, 77832, 81963, 86023, 98336, 100362, 114697]), (47678516669185, [40996, 49186, 51201, 66601, 69673, 69900, 75777, 81986, 83980]), (83099040459267, [73769, 82180, 82946]), (72374504986628, [82440, 106507]), (65050275102981, [82051])], [(36,0x810000000)]),
  (0, [(100214556633857, [49281, 51201, 66315, 66601, 66698, 67650, 67851, 68613, 69668, 69760, 73857, 74243, 74764, 75777, 77828, 81986, 83980, 100357, 102412]), (63651965315587, [53250, 66626, 70668, 82946, 86021, 114688]), (37224534580356, [69703, 70151, 81964, 82188, 82440]), (35923554339077, [69899, 98435]), (54262923166854, [82060])], [(35,0x10200000)]),
  (0, [(21290237602561, [51201, 66316, 66601, 66698, 67650, 67851, 68613, 69673, 69700, 69760, 70148, 73769, 74243, 74764, 75777, 77828, 81986, 83980, 98345, 100357, 102412]), (48258265754115, [49187, 53250, 66626, 70668, 82180, 82946, 86021]), (19629649069190, [81954, 82436, 114692]), (81029839199496, [69898, 82054])], [(35,0x10200000)]),
  (0, [(46421016646016, [49192, 49280, 53254, 66635, 67649, 67846, 69762, 69891, 73768, 73864, 74248, 74763, 81963, 83974, 98336, 98434, 114697]), (82862888758017, [66316, 66601, 66698, 68613, 69673, 69700, 70148, 77828, 81986, 102412]), (57054623967747, [70668, 82180, 82949, 86021]), (107039481300102, [82060, 82436])], [(35,0x10200000)]),
  (0, [(55217059339264, [49280, 66307, 66635, 67649, 67846, 69767, 69891, 70148, 74244, 74757, 81963, 83974, 98336, 98434, 100362, 114697]), (93299650931457, [49186, 51201, 66602, 68613, 69676, 69700, 73769, 73857, 75777, 81986, 82950, 86022]), (82642461147397, [66698, 82051, 82184, 82440]), (36681482962054, [70657])], [(35,0x10200000)]),
  (0, [(21049719433985, [66315, 66601, 66698, 67650, 67851, 68613, 69668, 69760, 73857, 74243, 74764, 75777, 77828, 81990, 82435, 83980, 100357, 102412, 106497]), (30511997757955, [66626, 69708, 70156, 70668, 73768, 82946, 86021, 98432]), (62300693334277, [69899, 82051, 82184])], [(32,0x81)]),
  (0, [(2302930035712, [66635, 67649, 67846, 68614, 69703, 69771, 69891, 70151, 74251, 74757, 77832, 81963, 86023, 100362, 106504]), (12494136126209, [66316, 66601, 66698, 70666, 75777, 81986, 83980, 102412]), (12919811713539, [69674, 73768, 73862, 82946]), (72408906668036, [82188, 98342]), (3030993381637, [82442])], [(32,0x81)]),
  (0, [(12494144580353, [66316, 66601, 66698, 67650, 67851, 68613, 69673, 69700, 69760, 70148, 73857, 74243, 74764, 77828, 81964, 81986, 82060, 82188, 82444, 98432, 102412]), (39308627650051, [66626, 70668, 73769, 75779, 82946, 86021]), (98613870504201, [98340, 106503]), (79374641267606, [69897])], [(32,0x81)]),
  (0, [(55079351854080, [66635, 67649, 67846, 69703, 69771, 69891, 70151, 70661, 74251, 74763, 75782, 77832, 81963, 98336, 98434, 100362, 106504]), (100489434540801, [66315, 66601, 66698, 68613, 69673, 73857, 81986, 83980]), (63308367931907, [73769, 82946]), (77361941435406, [82054, 82177, 82442])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(109251171756801, [67650, 68611, 69673, 69700, 69760, 73771, 74753, 75777, 77828, 81955, 81986, 86027, 100357]), (100794839360003, [66626, 70660, 73862, 82946, 83973, 106496, 114688]), (53899998276742, [82059, 102401]), (85419730970889, [98340, 98439])], [(26,0x64019)]),
  (0, [(82862883252993, [67650, 67851, 69700, 69760, 70148, 74241, 75777, 77828, 81986, 82442, 83980, 98442, 100357, 102410]), (81003931113733, [69889, 73859, 82051, 106498]), (62003171941390, [82177]), (64989361475738, [86021]), (72070248833074, [114688])], [(21,0x0)]),
  (0, [(99059950652416, [67846, 69891, 70151, 74241, 77832, 82177, 86021, 98336, 98433, 100357, 114697]), (19293543082499, [69674, 69772, 73769, 73862, 75779, 82049, 83973, 106496]), (81021244742920, [81958]), (99629605164299, [102412]), (108857481927191, [82434])], [(22,0x0)]),
  (0, [(91658981780225, [67650, 67851, 69664, 69700, 69888, 70144, 74243, 75777, 77828, 81986, 83980, 100352, 102412]), (21595642408451, [73766, 82438, 86021, 106496, 114688]), (90339084517637, [82184, 98345]), (4607444845462, [81958])], [(21,0x0)]),
  (0, [(11099073385216, [69891, 70151, 73768, 73864, 74248, 74757, 81963, 86023, 98336, 98434, 102406, 114697]), (21290237602561, [77828, 82181]), (10703677172227, [82946, 106496]), (28424146895108, [82440]), (91026237309189, [82051]), (74976192201622, [70662])], [(21,0x285)]),
  (0, [(99060003476224, [69703, 70151, 73768, 73864, 74248, 74757, 82947, 86023, 98336, 98434, 102406, 114697]), (100442181544705, [70666, 81986]), (30391735430659, [77833, 106496]), (81204999887108, [81964, 82440]), (75547417971606, [82048])], [(21,0x7401d)]),
  (0, [(55079485547520, [69703, 69771, 69891, 70151, 74251, 77832, 81963, 86021, 98336, 98434, 114697]), (47678516669185, [69673, 73857, 81986, 82442, 102412]), (30391734906371, [73769, 82050, 106496]), (2040162785540, [82188])], [(20,0x0)]),
  (0, [(82862893049985, [73860, 74243, 74753, 81986, 82054, 82438, 82948, 83974, 100357]), (91964386586115, [75779, 82188, 106496, 114688]), (50107439494544, [98442])], [(14,0x0)]),
  (0, [(63875581185024, [74241, 74757, 81963, 82177, 98336, 98433, 100362, 114697]), (38882423640833, [73857, 75777, 83970]), (109442755996163, [73768, 82049, 82946, 106496]), (11699978119429, [82440])], [(16,0x0)]),
  (0, [(99059995059200, [74754, 81991, 82183, 82434, 98336, 100354, 106503, 114697]), (3698051558145, [74243, 75777, 82948, 83980]), (100061333330455, [73761, 81952])], [(14,0x0)]),
  (0, [(63875581060096, [74251, 74757, 75779, 81963, 82947, 98336, 98434, 100362, 114697]), (45858324749576, [73771, 73867, 82054, 83974]), (42177602905102, [81986, 106496]), (3310810436119, [82434])], [(16,0x0)]),
  (0, [(63875581191168, [74757, 81963, 83972, 98336, 98434, 100362, 114697]), (38882423646977, [73857, 75777, 81986]), (11665966502533, [82051, 106498]), (112546347082766, [73770, 82177]), (3540592529943, [82951])], [(15,0x0)]),
  (0, [(91658914671361, [73857, 74243, 75777, 81986, 83980, 98340, 100357]), (107357548850691, [73769, 82050, 106496, 114688]), (11174251512069, [82184, 82440, 98435]), (20896496130583, [81952])], [(15,0x0)]),
  (0, [(2316349711360, [83974, 86023, 98434, 100362, 114696]), (13032307950722, [81992, 82185, 82436]), (83168293563907, [82946]), (19071303363718, [102401]), (68565210883086, [82048])], [(11,0x0)]),
  (0, [(12494136290049, [81986, 83980, 100352, 102412]), (56780014497283, [82946, 86021, 114688]), (107030891408518, [81956, 82180, 82436, 98336])], [(11,0x0)]),
  (0, [(99059953280000, [83972, 86023, 98336, 98434, 100362, 114696]), (30066994916097, [81986, 102412]), (83168293563907, [82946]), (54254329605254, [81956, 82060, 82180])], [(12,0x0)]),
  (0, [(97960439030784, [86021, 98336, 98442, 100357, 114696]), (91639646071553, [81986, 83980, 102412]), (79869758156291, [82050]), (46377544106245, [82184, 82440]), (45458240253062, [81956])], [(12,0x0)]),
  (0, [(72671682597632, [81963, 86023, 98336, 98434, 102406, 114697]), (12494144580353, [81986, 82181]), (30391466995203, [82949]), (71846519319686, [82060, 82436])], [(11,0x0)]),
  (0, [(72671674213376, [81963, 81991, 82439, 83975, 98336, 98434, 100362, 114697]), (83168293563907, [82188, 82946]), (102669549351189, [82048])], [(11,0x0)]),
  (0, [(99073238729728, [98434, 100362, 106496]), (56474609790081, [102412])], [(4,0x0)]),
  (0, [(21290237602561, [100357, 102412]), (47880842267139, [106496]), (24585416860686, [98343, 98438])], [(5,0x0)]),
  (0, [(14991888058640, [98339]), (32304703254805, [100356]), (4628922532758, [102409]), (65113220616599, [106498])], [(4,0x0)]),
  (0, [(55924853877505, [102412]), (39187294825987, [98432, 100352]), (75495635566853, [106498]), (15789323838478, [98343])], [(5,0x0)]),
  (0, [(56474601401601, [100357, 102412]), (91045215535372, [98340, 98436, 106502])], [(5,0x0)]),
  (0, [(45784897695235, [100352, 102402, 106496]), (89832236260616, [98433]), (65113242341911, [98341])], [(5,0x0)]),
  (0, [(55079888724992, [98336, 98434]), (47983921475075, [106496]), (47065555730700, [102402])], [(4,0x0)]),
  (0, [(63875444876288, [98336, 98434, 100362, 106505])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2128)).mpr
    (third_of_reject (532, 2084, 2128) plans532_2084_2128 (by decide +kernel))

private def plans2060_2576_4176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (69, [], []),
  (0, [(102585378483329, [81986, 83974, 98823, 102412, 114689]), (75428762496131, [82050, 86021, 100352]), (38047723435013, [82442])], [(9,0x0)]),
  (0, [(40261067082883, [81957, 82049, 98817, 100352, 102402]), (6236779721349, [82440, 83972, 86021, 98338]), (90936177073416, [114696])], [(10,0x0)]),
  (0, [(57836576451715, [83973, 86021, 100352, 102402, 114688]), (99134774981253, [81960, 81989, 82440, 98338]), (98619873582344, [98821])], [(10,0x0)]),
  (0, [(93020948540547, [82050, 83973, 86021, 98347, 100352, 102402, 114688]), (73839092548370, [81961, 81989])], [(9,0x0)]),
  (0, [(40244121971843, [81955, 86021, 102402, 114688]), (55639909479429, [81995, 82051, 82442, 98338, 98820])], [(9,0x0)]),
  (0, [(110613134584963, [82050, 83973, 100352, 114688]), (731297687817, [81962, 98825]), (2424033581591, [82434, 98337]), (26734105059352, [81993])], [(9,0x0)]),
  (0, [(58604913372289, [98823, 102412]), (40478268842008, [100363])], [(3,0x0)]),
  (0, [(49188960738568, [98337, 100358]), (22074091024661, [98817]), (107838637478423, [102403])], [(4,0x0)]),
  (0, [(54639408471304, [98337, 98821]), (40478402928664, [100363, 102403])], [(4,0x0)]),
  (0, [(76531259553285, [98338, 100354, 102410])], [(3,0x0)]),
  (0, [(58604904984065, [98823, 102412]), (2817922477588, [98337])], [(3,0x0)]),
  (0, [(63858251371031, [98341, 98816, 100357])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4176)).mpr
    (third_of_reject (2060, 2576, 4176) plans2060_2576_4176 (by decide +kernel))

private def plans2060_2576_4168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (57, [], []),
  (57, [], []),
  (0, [(2994954443776, [83974, 86023, 98826, 100362, 114696]), (53988285754499, [81993, 102409])], [(9,0xedd80)]),
  (0, [(99511056862208, [83974, 98826, 100353, 102407, 114696]), (5779365704325, [81960, 86021, 98338])], [(10,0xedd80)]),
  (57, [], []),
  (0, [(55530591755264, [81963, 98826, 102407, 114696]), (80393476254211, [86021]), (46304932408069, [81987, 98338])], [(9,0x76ec000)]),
  (0, [(73122777799680, [81963, 83974, 98826, 100359, 114697]), (80376564821123, [98348]), (32657740668168, [81986])], [(9,0x76ec000)]),
  (0, [(101709945373696, [98826, 100357, 102407])], [(3,0x0)]),
  (0, [(45202963696131, [98817, 100352, 102412]), (111480358377476, [98337])], [(4,0x0)]),
  (0, [(36414353319043, [100352]), (72693211507717, [98338]), (41070127295622, [102405])], [(4,0x1d80)]),
  (59, [], []),
  (0, [(57729614486528, [98826, 102407]), (28712746363653, [98338])], [(3,0x0)]),
  (0, [(48933387246592, [98826, 100359]), (45192192732291, [98348])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4168)).mpr
    (third_of_reject (2060, 2576, 4168) plans2060_2576_4168 (by decide +kernel))

private def plans532_2240_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(31456621505027, [98368, 98438, 102405]), (57555196461701, [98825]), (36285533820038, [98569])], [(5,0x0)]),
  (0, [(49048807557635, [98438, 98817]), (70749336001157, [98338, 102406]), (39595611423878, [98569])], [(5,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(74047870878341, [98338, 98373]), (38483282043526, [102401])], [(5,0x3060000)]),
  (0, [(49048807549443, [98368, 102402]), (57555062243973, [98338, 98820])], [(6,0x3060000)]),
  (0, [(49048807549443, [98368]), (30364934963460, [98342, 98822])], [(5,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4736)).mpr
    (third_of_reject (532, 2240, 4736) plans532_2240_4736 (by decide +kernel))

private def plans2060_4176_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(49796397673603, [98347, 102402])], [(2,0x0)]),
  (0, [(49796397673603, [98347, 100352])], [(2,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4640)).mpr
    (third_of_reject (2060, 4176, 4640) plans2060_4176_4640 (by decide +kernel))

private def plans2060_4176_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(44919402673157, [98338, 98820])], [(2,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4736)).mpr
    (third_of_reject (2060, 4176, 4736) plans2060_4176_4736 (by decide +kernel))

private theorem checkedGroup1 : OutsideLastPlanGroup1_3.H1 := by
  intro key hk
  rw [OutsideLastPlanGroup1_3.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2128
  · exact checked2060_2576_4176
  · exact checked2060_2576_4168
  · exact checked532_2240_4736
  · exact checked2060_4176_4640
  · exact checked2060_4176_4736

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_3

private def plans532_2084_2306 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(109093128903680, [49409, 50179, 66307, 66635, 67649, 67846, 69767, 69891, 74251, 74757, 75782, 77832, 81961, 83974, 86025, 98563, 100362, 114697]), (23489255186561, [51212, 66698, 68618, 69708, 70148, 73769, 81986, 82054]), (27024514636291, [70658, 82946]), (58832768216198, [66594, 66827, 82436, 99338]), (83228863503624, [82182])], [(35,0x10200000)]),
  (0, [(111450185408641, [49288, 49409, 51202, 66698, 67650, 67851, 68613, 69708, 69760, 70148, 73769, 74243, 77825, 81958, 81986, 82054, 83974, 98567, 100357]), (27024513587715, [66315, 70658, 73862, 75785, 82946, 114688]), (55585958150405, [66827, 69889, 82184, 82440]), (50036675193990, [66594]), (102462161201417, [98439]), (107560262276491, [66635]), (97455159514512, [86021])], [(35,0x10200000)]),
  (0, [(47520528077184, [49280, 49416, 50179, 66635, 67649, 67846, 69762, 69891, 73768, 73864, 74248, 74763, 81961, 83974, 86025, 98442, 98563, 114697]), (79564356591745, [66602, 66698, 69708, 70148, 77825, 81986, 82054, 99338]), (53412525267459, [66315, 68610, 70658, 82180, 82954]), (91433856549125, [66827, 82440])], [(35,0x10200000)]),
  (0, [(57840344736768, [66308, 66635, 67649, 67851, 69703, 69771, 69891, 70151, 74251, 74757, 77832, 81963, 86023, 100362, 106504]), (76265813155969, [66698, 68618, 81986, 83974, 98572]), (13830341536259, [70658, 73862, 75779, 82946]), (3350564213381, [66820, 82440, 99332]), (71013085421580, [66598, 73763]), (80623600615437, [82184])], [(32,0x81)]),
  (0, [(14693162164353, [66698, 67650, 67845, 68618, 69708, 69760, 70148, 74243, 74753, 77825, 81958, 81986, 82054, 83973]), (70987838237187, [66315, 69900, 70658, 73768, 73862, 75779, 82946, 86021, 98432, 100352]), (52954844498181, [66827, 82440, 99332, 106498]), (90715711349894, [66594]), (12483762061728, [66627])], [(32,0x81)]),
  (0, [(14693161117825, [66698, 67650, 67851, 68613, 69700, 69760, 70156, 74243, 74764, 77825, 81958, 81986, 82054, 82438, 83974, 86020, 98567, 100357]), (52965583489285, [66315, 66827, 69889, 70657, 73765, 73859, 75782, 106498]), (58550415567113, [66593, 66635, 82188, 98439])], [(32,0x81)]),
  (0, [(17648099304961, [66315, 66602, 66698, 67653, 67851, 68618, 69708, 69764, 69900, 70148, 70666, 73761, 74243, 74753, 75777, 77825, 81958, 81990, 82054, 82188, 86028, 98567, 99338]), (97393258813955, [73862, 82946, 98438, 106496]), (35373395872005, [66827, 82440]), (36643806584845, [66632])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(102688452124801, [69760, 74753, 77825, 81955, 81986, 82054, 83974]), (97393258813955, [69708, 70658, 73769, 73862, 75779, 82946, 100352, 106496, 114688]), (100244984432901, [86028, 99332]), (58847808988294, [98437])], [(24,0x190a64c99)]),
  (0, [(94957511156481, [67650, 67851, 69760, 70148, 74241, 75777, 77825, 81986, 83980, 98567, 106505]), (14500827275529, [73866, 82056, 82180, 82442, 98436, 100356]), (27847042482189, [69705, 69900, 114699]), (18221602846096, [86021])], [(21,0x0)]),
  (0, [(100159462181888, [67846, 69767, 69891, 70151, 74241, 77832, 81961, 82177, 86021, 98433, 100357, 114697]), (18297141081603, [73769, 73862, 75779, 82049, 106496]), (98770611705227, [82435, 83972, 98562])], [(20,0x0)]),
  (0, [(93857999364225, [67650, 67851, 69708, 69888, 70144, 74243, 77825, 81958, 81986, 83974, 98567, 100352]), (18228421614083, [73766, 75779, 82438, 106496, 114688]), (45877769358087, [82177, 86025])], [(19,0x0)]),
  (0, [(100244984563973, [67658, 69696, 70145, 73764, 73861, 75782, 81960, 82440, 83972, 106498]), (62283670760848, [69765, 77828, 82050, 86021, 98442, 100354]), (47529723221524, [74251, 81984, 114688])], [(19,0x0)]),
  (0, [(23489255186561, [74243, 74753, 77825, 81958, 82054, 82181, 98567, 99333]), (9432328591875, [70658, 73769, 73859, 82946, 98435, 106496, 114688]), (31172928317700, [82440, 86023])], [(20,0x14285)]),
  (0, [(102641204800001, [73761, 73857, 74243, 74762, 77825, 81958, 81986, 82054, 82438, 82950, 98444, 99333]), (27024514636291, [70658, 106496, 114688]), (46753231414406, [86020])], [(19,0x74e9d)]),
  (0, [(57931343731712, [69703, 69767, 69891, 70151, 74251, 77832, 81963, 86021, 98442, 98563, 114698]), (93857999364225, [81986, 82054, 82181]), (27024517257731, [73769, 73862, 106496]), (56264480131333, [82440])], [(18,0x0)]),
  (0, [(41081441226881, [73858, 74243, 74753, 81958, 82054, 83970, 98567, 100354, 114690]), (106178647960067, [73768, 82946, 106496]), (88665750110469, [75777, 82440]), (88717862164745, [98439, 99335]), (80623600609293, [82184])], [(17,0x0)]),
  (0, [(5897069142145, [74243, 74753, 81958, 81986, 82948, 83974, 98567, 106500]), (106189351836163, [73766, 75779, 82438, 100352, 114688]), (80623558672397, [82184, 99336])], [(15,0x0)]),
  (0, [(12271169440005, [73765, 73861, 75782, 81960, 81992, 82440, 83974, 99332, 100363, 106506]), (50051707579526, [74241, 82059]), (48057348005128, [74754, 82954, 114690]), (42181897858062, [98438])], [(16,0x0)]),
  (0, [(41081441230977, [74753, 81955, 81986, 82054, 83974, 98567]), (106189351836163, [73769, 73862, 75779, 82946, 100352, 106496, 114688]), (12284054341893, [99332]), (5705137957129, [98439]), (44678602429840, [82187])], [(16,0x0)]),
  (0, [(94957452271745, [73860, 74243, 81958, 81986, 82054, 83974, 98436, 98567, 106500]), (18228455156227, [73769, 75779, 82188, 100352, 114688]), (12284054341893, [82440])], [(15,0x0)]),
  (0, [(3415861339136, [83974, 86023, 98442, 100362, 114696]), (14693159543553, [81986, 82950, 98567]), (47468426430725, [82185, 82440, 99332]), (49685199364361, [82056])], [(12,0x0)]),
  (0, [(5878010159233, [81958, 81990, 83974, 98567, 114689]), (53412793702915, [82946, 100352]), (47468426430725, [82440, 99332]), (108680217535622, [82180, 86016])], [(11,0x0)]),
  (0, [(32266020790401, [81958, 81986, 82054, 83974, 98444, 98567, 114689]), (79801072769539, [82946, 100352]), (47331029428485, [86028, 99332]), (55903659402374, [82180])], [(12,0x0)]),
  (0, [(101911808842752, [86021, 98442, 98563, 100357, 114696]), (93838671945857, [81958, 81986, 82054, 83974]), (47107566380166, [82180, 82436])], [(11,0x0)]),
  (0, [(14693159543553, [81986, 82181, 82950, 98567, 99333]), (27024246200835, [81957, 98441, 114688]), (56249484460293, [82053, 82440]), (73495845446790, [86016])], [(11,0x0)]),
  (0, [(41062113812609, [81958, 81986, 82054, 83974, 98444, 98567, 114689]), (79801072769539, [82188, 82946, 100352]), (47468468373765, [82440, 99329])], [(12,0x0)]),
  (0, [(100172750259200, [98442, 98560, 100362, 106496]), (73856705497349, [99332])], [(5,0x0)]),
  (0, [(23489255186561, [98566]), (44616700676611, [100352, 106496]), (41244877139078, [98437, 99338])], [(5,0x0)]),
  (0, [(58673627111553, [98572, 100352]), (29876645660933, [99332, 106498])], [(4,0x0)]),
  (0, [(35820109146627, [98432, 99333, 100352]), (97386439619984, [106500])], [(4,0x0)]),
  (0, [(59532618116353, [98567, 99338]), (73856705497349, [106498]), (65642985692424, [100352]), (88682891256076, [98436])], [(5,0x0)]),
  (0, [(58673626228865, [98567]), (18228421614083, [100352, 106496]), (92031259516168, [98433])], [(4,0x0)]),
  (0, [(56179400352768, [98442]), (58673626916353, [98567, 99333]), (44616734222851, [106496])], [(4,0x0)]),
  (0, [(82567184389120, [98442, 100362, 106503]), (44616734222851, [98564]), (53499458691340, [99328])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2306 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2306)).mpr
    (third_of_reject (532, 2084, 2306) plans532_2084_2306 (by decide +kernel))

private def plans532_2240_3074 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(107391909112323, [82946, 83979, 98368, 98438, 98571, 106496]), (12661592033925, [82051]), (111107533609998, [81986, 82177])], [(13,0xa14285)]),
  (0, [(107391909112323, [73769, 73862, 74249, 75778, 82050, 98368, 98438, 98827, 106496]), (12661633976965, [82440, 83972, 98571]), (111107537280014, [81986, 82177])], [(14,0x0)]),
  (0, [(4824610512128, [81995, 82443, 82955, 83974, 86023, 98820]), (83752277518851, [82180, 98368, 98438]), (18143122203782, [82060, 98569, 102405])], [(12,0x0)]),
  (0, [(54615350979075, [81993, 82946, 86021, 98368, 98827]), (30253836798597, [82440, 83974, 98571, 102401]), (106103247119494, [82180])], [(10,0x0)]),
  (0, [(81003630045699, [82946, 83979, 86021, 98368, 98438, 98571]), (47845980900869, [82051, 102401]), (53326683743366, [82180]), (5760038396302, [81986])], [(10,0x0)]),
  (0, [(44530595964038, [82060, 82180, 82436, 83972, 86016, 98377, 98444, 98569, 98822]), (851573416204, [81991, 102402])], [(11,0x0)]),
  (0, [(28226803476995, [81993, 82180, 82954, 86021, 98368, 98438, 98827]), (56642115865221, [82051, 82440, 98571, 102401])], [(11,0x0)]),
  (0, [(81003630045699, [82188, 82946, 98368, 98438, 98827]), (47846022843013, [82049, 82440, 83974, 98561]), (5554421013518, [81986])], [(10,0x0)]),
  (0, [(45819257965059, [98438, 98817, 106496]), (3865960385157, [98571, 102401])], [(5,0x0)]),
  (0, [(30253836798597, [98571, 102401, 106498]), (67126266862606, [98822]), (100800908660880, [98374])], [(5,0x0)]),
  (0, [(37006526753283, [98432, 98827]), (14350514035726, [102412]), (100779999072784, [98374]), (68549219523095, [106501])], [(5,0x0)]),
  (0, [(74234301909637, [98434, 98571, 102401, 106498]), (103529046512144, [98374])], [(5,0x0)]),
  (0, [(20633440246275, [98368, 98438, 98827, 106496]), (64377487793166, [98563, 102412])], [(6,0x0)]),
  (0, [(55402011171840, [98442, 98826, 106504]), (50148453394947, [98368]), (56642115865221, [98571, 102401])], [(6,0x0)]),
  (0, [(45819257956867, [98368, 98438, 98827, 106496]), (53628399984908, [98571])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3074 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3074)).mpr
    (third_of_reject (532, 2240, 3074) plans532_2240_3074 (by decide +kernel))

private def plans532_2084_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(3862537837568, [83972, 98442, 98563, 99332, 100362, 114696]), (44719647364613, [82185]), (44187641225481, [81994, 82056]), (22594715687579, [82947])], [(10,0x0)]),
  (0, [(35564553054977, [81955, 81986, 82950, 83980, 98567, 99338, 114689]), (57879526125059, [82188, 98347, 100352])], [(10,0x0)]),
  (0, [(100709218100224, [83972, 98336, 98442, 100357, 114696]), (90540134443777, [81955, 81986, 98567]), (106292298520069, [82053]), (49857612129414, [82180])], [(10,0x0)]),
  (0, [(11394624662273, [81955, 81986, 82181, 82950, 98567, 99333]), (31490978622979, [98347, 114688]), (67916371171588, [82056]), (44188019763465, [98439])], [(10,0x0)]),
  (0, [(96874215375872, [98442, 99332, 100362, 106503]), (28986810706689, [98566])], [(5,0x0)]),
  (0, [(55375089767169, [98567, 99338, 100354]), (50629621336579, [98347, 106496]), (88168106350857, [98439])], [(6,0x0)]),
  (0, [(27127849719301, [99332, 100354, 106498]), (22747593353225, [98340, 98567])], [(5,0x0)]),
  (0, [(63236073427968, [98442, 99332, 100362]), (81192250320002, [106504]), (88168106348809, [98340])], [(5,0x0)]),
  (0, [(55375089773313, [98346, 98442, 98567, 100362]), (621298672420, [106502])], [(5,0x0)]),
  (0, [(56729206493696, [98336, 98442, 99332]), (108151647906561, [98566]), (53515740386821, [106498])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4384)).mpr
    (third_of_reject (532, 2084, 4384) plans532_2084_4384 (by decide +kernel))

private def plans532_2084_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(27337553915009, [98566, 99338, 102412]), (38861036229766, [98432]), (67335216438024, [100363])], [(5,0x0)]),
  (0, [(19621634452225, [98566, 99338, 102412]), (48980353894915, [98347, 100352]), (18027001797646, [98438])], [(6,0x0)]),
  (0, [(76699042120068, [98342, 98569, 99331, 102410]), (20479825455113, [100358])], [(5,0x0)]),
  (0, [(79293860512898, [98444, 100363]), (38861170486406, [98336, 99338, 102405])], [(5,0x0)]),
  (0, [(54806006541057, [98346, 98567, 100362, 102410]), (94262629243656, [98433])], [(5,0x0)]),
  (0, [(57278962307584, [98336, 98442, 99332]), (107582564674305, [98566]), (49676895846668, [102402])], [(5,0x0)]),
  (0, [(67723735573504, [98336, 98442, 99332, 100362]), (74515990774148, [98569])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4640)).mpr
    (third_of_reject (532, 2084, 4640) plans532_2084_4640 (by decide +kernel))

private def plans2060_2576_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(55222589930760, [99329]), (38075843793809, [98824])], [(4,0x810000)]),
  (0, [(47401986951683, [98817]), (108731579308036, [98337, 99328])], [(5,0x40800000)]),
  (0, [(38612437050499, [99333]), (76530630407173, [98338]), (99648494949265, [98824])], [(5,0x40800000)]),
  (0, [(55637553196163, [98347, 100352, 102409]), (67867774565640, [99329])], [(4,0x0)]),
  (0, [(20453181107331, [100352, 102409]), (94256052583688, [98337]), (82547230486805, [98817])], [(4,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4616)).mpr
    (third_of_reject (2060, 2576, 4616) plans2060_2576_4616 (by decide +kernel))

private def plans2060_4416_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(83984337349763, [98817]), (13061348510734, [98560])], [(3,0x10000)]),
  (0, [(11281176867845, [98563]), (20353122869257, [98823])], [(3,0x10000)]),
  (0, [(90447889532034, [98819])], [(2,0x200)]),
  (0, [(53614669431938, [98564, 100363])], [(2,0x0)]),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4610)).mpr
    (third_of_reject (2060, 4416, 4610) plans2060_4416_4610 (by decide +kernel))

private def plans532_2084_4114 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4114 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4114)).mpr
    (third_of_reject (532, 2084, 4114) plans532_2084_4114 (by decide +kernel))

private def plans532_2084_4228 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (5, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4228 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4228)).mpr
    (third_of_reject (532, 2084, 4228) plans532_2084_4228 (by decide +kernel))

private def plans532_2084_5124 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5124 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5124)).mpr
    (third_of_reject (532, 2084, 5124) plans532_2084_5124 (by decide +kernel))

private def plans532_2084_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5152)).mpr
    (third_of_reject (532, 2084, 5152) plans532_2084_5152 (by decide +kernel))

private def plans532_2084_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5376)).mpr
    (third_of_reject (532, 2084, 5376) plans532_2084_5376 (by decide +kernel))

private def plans532_2084_6160 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6160 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6160)).mpr
    (third_of_reject (532, 2084, 6160) plans532_2084_6160 (by decide +kernel))

private def plans532_2084_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6400)).mpr
    (third_of_reject (532, 2084, 6400) plans532_2084_6400 (by decide +kernel))

private def plans532_2240_2306 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2306 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2306)).mpr
    (third_of_reject (532, 2240, 2306) plans532_2240_2306 (by decide +kernel))

private def plans532_2240_2320 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2320 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2320)).mpr
    (third_of_reject (532, 2240, 2320) plans532_2240_2320 (by decide +kernel))

private def plans532_2240_3088 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3088 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3088)).mpr
    (third_of_reject (532, 2240, 3088) plans532_2240_3088 (by decide +kernel))

private def plans532_2240_4132 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4132 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4132)).mpr
    (third_of_reject (532, 2240, 4132) plans532_2240_4132 (by decide +kernel))

private def plans532_2240_4164 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4164 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4164)).mpr
    (third_of_reject (532, 2240, 4164) plans532_2240_4164 (by decide +kernel))

private def plans532_2240_4228 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4228 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4228)).mpr
    (third_of_reject (532, 2240, 4228) plans532_2240_4228 (by decide +kernel))

private def plans532_2240_4356 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4356 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4356)).mpr
    (third_of_reject (532, 2240, 4356) plans532_2240_4356 (by decide +kernel))

private def plans532_2240_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4384)).mpr
    (third_of_reject (532, 2240, 4384) plans532_2240_4384 (by decide +kernel))

private def plans532_2240_5124 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5124 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5124)).mpr
    (third_of_reject (532, 2240, 5124) plans532_2240_5124 (by decide +kernel))

private def plans532_2240_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5152)).mpr
    (third_of_reject (532, 2240, 5152) plans532_2240_5152 (by decide +kernel))

private def plans532_2240_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5376)).mpr
    (third_of_reject (532, 2240, 5376) plans532_2240_5376 (by decide +kernel))

private def plans532_2240_6152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6152)).mpr
    (third_of_reject (532, 2240, 6152) plans532_2240_6152 (by decide +kernel))

private def plans532_2240_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6400)).mpr
    (third_of_reject (532, 2240, 6400) plans532_2240_6400 (by decide +kernel))

private def plans2060_2576_3074 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_3074 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3074)).mpr
    (third_of_reject (2060, 2576, 3074) plans2060_2576_3074 (by decide +kernel))

private def plans2060_2576_4228 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4228 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4228)).mpr
    (third_of_reject (2060, 2576, 4228) plans2060_2576_4228 (by decide +kernel))

private def plans2060_2576_4356 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4356 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4356)).mpr
    (third_of_reject (2060, 2576, 4356) plans2060_2576_4356 (by decide +kernel))

private def plans2060_2576_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4384)).mpr
    (third_of_reject (2060, 2576, 4384) plans2060_2576_4384 (by decide +kernel))

private def plans2060_2576_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5122)).mpr
    (third_of_reject (2060, 2576, 5122) plans2060_2576_5122 (by decide +kernel))

private def plans2060_2576_5136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5136)).mpr
    (third_of_reject (2060, 2576, 5136) plans2060_2576_5136 (by decide +kernel))

private def plans2060_2576_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5248)).mpr
    (third_of_reject (2060, 2576, 5248) plans2060_2576_5248 (by decide +kernel))

private def plans2060_2576_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6176)).mpr
    (third_of_reject (2060, 2576, 6176) plans2060_2576_6176 (by decide +kernel))

private def plans2060_2576_6400 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_6400 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6400)).mpr
    (third_of_reject (2060, 2576, 6400) plans2060_2576_6400 (by decide +kernel))

private def plans2060_4116_4168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (57, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4168)).mpr
    (third_of_reject (2060, 4116, 4168) plans2060_4116_4168 (by decide +kernel))

private def plans2060_4116_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4360)).mpr
    (third_of_reject (2060, 4116, 4360) plans2060_4116_4360 (by decide +kernel))

private def plans2060_4116_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4864)).mpr
    (third_of_reject (2060, 4116, 4864) plans2060_4116_4864 (by decide +kernel))

private def plans2060_4116_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5152)).mpr
    (third_of_reject (2060, 4116, 5152) plans2060_4116_5152 (by decide +kernel))

private def plans2060_4116_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5376)).mpr
    (third_of_reject (2060, 4116, 5376) plans2060_4116_5376 (by decide +kernel))

private def plans2060_4116_6208 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6208 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6208)).mpr
    (third_of_reject (2060, 4116, 6208) plans2060_4116_6208 (by decide +kernel))

private def plans2060_4116_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6656)).mpr
    (third_of_reject (2060, 4116, 6656) plans2060_4116_6656 (by decide +kernel))

private def plans2060_4164_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4354)).mpr
    (third_of_reject (2060, 4164, 4354) plans2060_4164_4354 (by decide +kernel))

private def plans2060_4164_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4864)).mpr
    (third_of_reject (2060, 4164, 4864) plans2060_4164_4864 (by decide +kernel))

private def plans2060_4164_5136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5136)).mpr
    (third_of_reject (2060, 4164, 5136) plans2060_4164_5136 (by decide +kernel))

private def plans2060_4164_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5376)).mpr
    (third_of_reject (2060, 4164, 5376) plans2060_4164_5376 (by decide +kernel))

private def plans2060_4164_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6176)).mpr
    (third_of_reject (2060, 4164, 6176) plans2060_4164_6176 (by decide +kernel))

private def plans2060_4164_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6656)).mpr
    (third_of_reject (2060, 4164, 6656) plans2060_4164_6656 (by decide +kernel))

private def plans2060_4176_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4354)).mpr
    (third_of_reject (2060, 4176, 4354) plans2060_4176_4354 (by decide +kernel))

private def plans2060_4176_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (69, [], []),
  (69, [], []),
  (69, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4384)).mpr
    (third_of_reject (2060, 4176, 4384) plans2060_4176_4384 (by decide +kernel))

private def plans2060_4176_5124 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5124 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5124)).mpr
    (third_of_reject (2060, 4176, 5124) plans2060_4176_5124 (by decide +kernel))

private def plans2060_4176_5248 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5248 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5248)).mpr
    (third_of_reject (2060, 4176, 5248) plans2060_4176_5248 (by decide +kernel))

private def plans2060_4176_6176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_6176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6176)).mpr
    (third_of_reject (2060, 4176, 6176) plans2060_4176_6176 (by decide +kernel))

private def plans2060_4176_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6656)).mpr
    (third_of_reject (2060, 4176, 6656) plans2060_4176_6656 (by decide +kernel))

private def plans2060_4416_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5122)).mpr
    (third_of_reject (2060, 4416, 5122) plans2060_4416_5122 (by decide +kernel))

private def plans2060_4416_5136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5136)).mpr
    (third_of_reject (2060, 4416, 5136) plans2060_4416_5136 (by decide +kernel))

private def plans2060_4416_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6146)).mpr
    (third_of_reject (2060, 4416, 6146) plans2060_4416_6146 (by decide +kernel))

private def plans2060_4416_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6272)).mpr
    (third_of_reject (2060, 4416, 6272) plans2060_4416_6272 (by decide +kernel))

private theorem checkedGroup2 : OutsideLastPlanGroup1_3.H2 := by
  intro key hk
  rw [OutsideLastPlanGroup1_3.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2306
  · exact checked532_2240_3074
  · exact checked532_2084_4384
  · exact checked532_2084_4640
  · exact checked2060_2576_4616
  · exact checked2060_4416_4610
  · exact checked532_2084_4114
  · exact checked532_2084_4228
  · exact checked532_2084_5124
  · exact checked532_2084_5152
  · exact checked532_2084_5376
  · exact checked532_2084_6160
  · exact checked532_2084_6400
  · exact checked532_2240_2306
  · exact checked532_2240_2320
  · exact checked532_2240_3088
  · exact checked532_2240_4132
  · exact checked532_2240_4164
  · exact checked532_2240_4228
  · exact checked532_2240_4356
  · exact checked532_2240_4384
  · exact checked532_2240_5124
  · exact checked532_2240_5152
  · exact checked532_2240_5376
  · exact checked532_2240_6152
  · exact checked532_2240_6400
  · exact checked2060_2576_3074
  · exact checked2060_2576_4228
  · exact checked2060_2576_4356
  · exact checked2060_2576_4384
  · exact checked2060_2576_5122
  · exact checked2060_2576_5136
  · exact checked2060_2576_5248
  · exact checked2060_2576_6176
  · exact checked2060_2576_6400
  · exact checked2060_4116_4168
  · exact checked2060_4116_4360
  · exact checked2060_4116_4864
  · exact checked2060_4116_5152
  · exact checked2060_4116_5376
  · exact checked2060_4116_6208
  · exact checked2060_4116_6656
  · exact checked2060_4164_4354
  · exact checked2060_4164_4864
  · exact checked2060_4164_5136
  · exact checked2060_4164_5376
  · exact checked2060_4164_6176
  · exact checked2060_4164_6656
  · exact checked2060_4176_4354
  · exact checked2060_4176_4384
  · exact checked2060_4176_5124
  · exact checked2060_4176_5248
  · exact checked2060_4176_6176
  · exact checked2060_4176_6656
  · exact checked2060_4416_5122
  · exact checked2060_4416_5136
  · exact checked2060_4416_6146
  · exact checked2060_4416_6272

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_3

private def plans532_2084_2624 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(27368078453251, [66315, 66626, 66690, 67843, 69674, 69772, 70668, 73769, 73862, 74249, 75779, 77833, 82946, 83973, 86021, 98564, 100352]), (14991889728646, [66594, 67656, 68613, 82060, 82180, 82437, 102405]), (68320374561544, [69893]), (77083174343947, [70146]), (84746706830605, [69705, 98440]), (26773721755925, [66818]), (109632014779286, [81991])], [(32,0x81)]),
  (0, [(13593647753985, [66316, 66602, 66636, 66698, 66828, 67650, 67851, 68613, 69700, 69760, 70148, 70666, 73769, 73868, 74243, 75777, 77828, 81986, 82950, 83980, 98345, 100357, 102412]), (36010123109507, [69674, 81957]), (32584075773062, [82180, 82437, 98569]), (18295513303946, [69894]), (73864941084684, [86022])], [(32,0x81)]),
  (0, [(71709733559296, [66307, 66635, 67649, 67846, 69767, 69891, 74251, 75782, 77832, 81963, 81985, 83974, 98336, 98442, 100362]), (71331364088323, [66690, 69674, 70668, 73768, 73862, 82946, 86021]), (94156726928518, [66594, 68613, 82060, 82437, 102401]), (68320374561544, [66817]), (40339754232073, [70144]), (106256443526026, [69698])], [(32,0x81)]),
  (0, [(37109633754627, [66308, 66626, 66690, 67649, 67850, 69674, 69697, 70668, 73769, 73862, 74249, 75785, 77833, 81957, 81989, 82443, 82946, 98432, 102412]), (111748912972934, [66594, 68613, 69772, 82180, 98569]), (85912560605960, [69893]), (111808010037513, [70144, 82056, 98340]), (71667128402188, [66816, 86022])], [(32,0x81)]),
  (0, [(19671563119107, [66315, 66626, 66690, 67649, 67843, 69674, 69697, 69772, 70668, 73769, 73862, 74249, 77836, 81960, 82949, 83973, 98344, 98564, 100352]), (3135632475270, [66594, 66827, 75784, 82060, 82436]), (68320360930056, [69898]), (94215420301577, [68618, 70144, 82188, 98439]), (74651716410382, [81986])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(71022422088834, [77827, 82051, 82954, 86025, 98444, 100363, 114688]), (98836400318979, [83973]), (102952819950726, [75782, 81956, 81990, 98342, 102401])], [(24,0x64c993264c990a64c99)]),
  (0, [(111454480542465, [69700, 69760, 69898, 70148, 73865, 74241, 75777, 77828, 81986, 82442, 98441, 98567, 100357]), (23787982750854, [82060, 82180, 102401]), (15614683389192, [83974, 114692]), (53196360550677, [86021])], [(21,0xe85)]),
  (0, [(62520535778434, [70147, 73764, 73864, 74243, 75784, 82058, 82186, 86025, 98344, 98440, 98572, 100360, 102410]), (19656530733571, [69665, 69772, 77836, 83973, 114688]), (50036675208326, [69895, 81956, 82436])], [(22,0x1d)]),
  (0, [(22781331381248, [69891, 74251, 77831, 81963, 86021, 98336, 98563, 100357, 114698]), (111454477691649, [69664, 69700, 70144, 73769, 75777, 81986, 82442]), (19671026346499, [82180, 83973]), (50176261817478, [102401])], [(21,0xe85)]),
  (0, [(93312541305601, [69700, 69760, 70148, 73771, 74241, 75777, 77828, 81986, 83980, 86027, 100357, 102412]), (50036675193990, [69675, 73868, 81956, 82059, 82436, 98442, 114692]), (18011988472085, [98340])], [(21,0x5)]),
  (0, [(10875470096899, [74249, 77836, 81955, 82946, 86021, 98564, 114688]), (27325708730628, [82181, 98342]), (50380272731270, [82060, 82436, 102401]), (59099767689481, [98439])], [(20,0x142850a14285)]),
  (0, [(28467656141315, [74249, 77836, 82946, 86021, 114688]), (27333225126148, [81964, 82440, 98342]), (102952819950726, [82060, 102401]), (6818590563592, [81989, 98437])], [(19,0x74e9d3a74e9d)]),
  (0, [(53030920264704, [69767, 69891, 73858, 74251, 77832, 81963, 86021, 98442, 98563, 114697]), (49881832008449, [69674, 69700, 70148, 73769, 81986, 82442, 98345, 102412]), (27368077928963, [82050]), (50176261834758, [82180])], [(20,0x0)]),
  (0, [(90040307296771, [73862, 74249, 75788, 82188, 82946, 83973, 98564, 100352, 114688]), (42002962455816, [82054, 82439]), (6254490067209, [81994, 98436])], [(13,0x0)]),
  (0, [(53715851347074, [73764, 73864, 74243, 75783, 82185, 82954, 98343, 98439, 98567, 100360]), (9765222099459, [83973, 114688]), (6275964918025, [81962, 82056, 82442])], [(15,0x0)]),
  (0, [(107631956568579, [73766, 74249, 82180, 82438, 82946, 83973, 98560, 100352, 114693]), (111748912972934, [75784, 81953]), (112267546432523, [98342]), (20379755460125, [81996])], [(13,0x0)]),
  (0, [(50806127074568, [73771, 73867, 74251, 75776, 81958, 82054, 82946, 83974, 98338, 114696]), (53479885392778, [82437, 98434, 100361]), (20631438267281, [81987])], [(14,0x0)]),
  (0, [(68391227890952, [73771, 73867, 75776, 81958, 82054, 82182, 82954, 83974, 98338, 98565, 114696]), (6254893771017, [98439]), (36093857778570, [100361]), (24306615162123, [81996])], [(14,0x0)]),
  (0, [(106532915128835, [73769, 73862, 74249, 75778, 81986, 82050, 83973, 98564, 100352, 114688]), (14991889728646, [81956, 82180, 82437, 98442]), (6254851827977, [98337])], [(15,0x0)]),
  (0, [(81244214274563, [82946, 83973, 86021, 98564, 100352, 114688]), (6056210082950, [82060, 82436, 102401]), (90931233036936, [82182]), (50234955178249, [81994, 98436])], [(12,0x0)]),
  (0, [(54855935207939, [81993, 82946, 83973, 86021, 98564, 100352, 114688]), (6195796706438, [81956, 82180, 82437, 102401]), (94215420301577, [98340])], [(12,0x0)]),
  (0, [(29517239102209, [81986, 82950, 83980, 98345, 98567, 102412, 114689]), (27342607189122, [82185, 86025, 98440, 100360]), (97589226176900, [81964]), (936609219718, [82060])], [(13,0x0)]),
  (0, [(27367810017795, [81993, 82180, 82949, 86021, 98441, 98564, 114688]), (76564540884102, [81956, 82060, 82437, 102401]), (50235333716233, [98340])], [(12,0x0)]),
  (0, [(72809245187072, [81963, 83974, 98336, 98442, 98563, 100362, 114697]), (107632493341187, [81993, 82946]), (93106746310917, [82049, 82184, 82440])], [(12,0x0)]),
  (0, [(46042628866563, [98432, 98564, 100352]), (41380168795270, [102401])], [(4,0x0)]),
  (0, [(46044776253955, [98337, 98564, 100352, 102401]), (94214750251273, [98439])], [(5,0x0)]),
  (0, [(111748912972934, [98569, 102401]), (76622564206601, [98338, 100354])], [(4,0x0)]),
  (0, [(37263212390915, [98432, 100352, 102405]), (94214750251273, [98340])], [(4,0x0)]),
  (0, [(41240582179462, [98342, 98441, 98569, 100361, 102401])], [(5,0x0)]),
  (0, [(58677920836353, [98345, 98567, 100357, 102412]), (94779501714696, [98433])], [(5,0x0)]),
  (0, [(46059842185731, [98564]), (59595148500232, [102400]), (41898802255115, [98342]), (45278849335564, [98436])], [(4,0x0)]),
  (0, [(46059842185731, [98564, 100352]), (54049306779916, [98436]), (79801839132079, [98336])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2624 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2624)).mpr
    (third_of_reject (532, 2084, 2624) plans532_2084_2624 (by decide +kernel))

private def plans532_2084_3328 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(38586677306368, [98336, 98442, 100362, 106504]), (103238205319937, [99338])], [(24,0x64c993264c993264c993264c990a64c99)]),
  (0, [(94064157960961, [69700, 69760, 69900, 70148, 74243, 75777, 77828, 81986, 83980, 98444, 98567, 106505]), (101555491693582, [73862, 82054, 82177, 82433, 100355])], [(19,0xe85)]),
  (0, [(101258973809664, [69767, 69891, 70151, 74241, 77829, 82177, 98336, 98433, 100357]), (65440308255874, [73761, 82058, 98570, 106504]), (18743784122883, [69674, 73862, 75779, 81960, 83973]), (22218856324110, [82442])], [(20,0x1d)]),
  (0, [(94064160058113, [69664, 69700, 69888, 70144, 74243, 75777, 77828, 81986, 83980, 98348, 98567, 100352]), (18967127239171, [73766, 81960, 82438]), (45877811301127, [82177, 106502])], [(19,0xe85)]),
  (0, [(102467741179043, [69761, 70145, 73760, 75781, 77825, 81955, 81993, 82437, 98435, 100359]), (88032476744484, [69669, 69704, 74244, 82052, 83972, 98340, 106503]), (35264123445314, [73865])], [(19,0x5)]),
  (0, [(56178863377408, [98336, 98433, 106504]), (50461647180545, [82950, 98567, 99338])], [(20,0x2850a142850a142850a14285)]),
  (0, [(56178863350784, [82947, 98336, 98442, 106504]), (103225320352513, [99333])], [(19,0xe9d3a74e9d3a74e9d3a74e9d)]),
  (0, [(57381587917824, [69703, 69767, 69891, 70151, 74251, 77829, 81963, 98336, 98442, 98563]), (94442112297729, [69676, 73857, 81986, 82181, 106497]), (27763215018499, [73768]), (45877786134919, [82052, 82441])], [(18,0x0)]),
  (0, [(106502391114881, [73860, 74241, 74753, 75777, 81986, 82054, 82187, 82948, 83974, 98567, 99338, 106505]), (89335871416835, [98432, 100352]), (110860145213453, [82438])], [(15,0x0)]),
  (0, [(64974956399616, [74241, 74763, 75782, 81963, 82177, 98336, 98433, 100362, 106504]), (41665554158337, [73857, 82950, 83970, 98567, 99338]), (67081001051266, [73761, 82438]), (106693976926723, [82049])], [(17,0x0)]),
  (0, [(20994533233664, [74251, 74763, 75782, 81963, 81991, 82183, 82439, 98336, 100362, 106503]), (6481182075649, [82948, 83980, 98567, 99338]), (110037608966659, [73766])], [(15,0x0)]),
  (0, [(29790626255872, [74251, 74763, 75782, 81963, 81991, 82055, 82439, 98336, 98442, 100362, 106503]), (12270764179717, [73765, 73859, 83976, 99332]), (46408080563464, [82954])], [(16,0x0)]),
  (0, [(64884762090496, [73760, 74763, 81963, 83972, 98442, 98563, 99332, 100362, 106504]), (41665554164481, [73857, 75777, 81986, 82950]), (12283634914821, [82051, 82188]), (6804649584905, [98340])], [(16,0x0)]),
  (0, [(47382761968640, [74251, 75782, 81963, 81991, 82055, 82183, 82439, 83975, 98336, 98442, 100362, 106503]), (89459950234369, [73857, 98567]), (106928052218371, [73768])], [(15,0x0)]),
  (0, [(3415190250496, [82184, 98442, 98568, 100362]), (71743685372419, [81993, 82954, 83973]), (17971800122502, [82436, 99338]), (49685199364361, [82056])], [(10,0x0)]),
  (0, [(15277275097857, [81986, 82950, 83980, 98567, 99338, 100352]), (54151499328003, [81960]), (105931388167302, [82180, 82436, 98341])], [(10,0x0)]),
  (0, [(100159328592896, [82184, 83972, 98336, 98442, 98568, 99332, 100362]), (32850133723905, [81986, 82049, 82950]), (80539778394627, [81960])], [(11,0x0)]),
  (0, [(101362053028864, [98336, 98442, 98563, 100357]), (94422784879361, [81986, 82049, 83969]), (44255658845318, [82180, 82436]), (100755948706568, [81956])], [(10,0x0)]),
  (0, [(56178871768064, [81963, 82184, 98336, 98442, 98568]), (15277275097857, [81986, 82950, 99333]), (56249081807109, [82051, 82440])], [(10,0x0)]),
  (0, [(73771091366912, [81963, 81991, 82055, 82183, 82439, 98336, 98442, 100362]), (41646226746113, [82950, 83969, 98567, 99338])], [(12,0x0)]),
  (0, [(100172213388288, [98442, 98560, 100362, 106496]), (58879793736833, [99338])], [(5,0x0)]),
  (0, [(59257740202753, [98567, 99338, 100354, 106497]), (45132063197699, [98344]), (3487958718725, [98440])], [(6,0x0)]),
  (0, [(37081718278919, [98569, 99333, 106502]), (23296920309769, [98340]), (52975564235020, [100356])], [(5,0x0)]),
  (0, [(36559850154499, [98432, 99333, 100352]), (40705867129990, [98341]), (111257850532105, [106498])], [(5,0x0)]),
  (0, [(58673624657153, [98348, 98567, 106497]), (73856300226053, [98434, 99332, 100354])], [(6,0x0)]),
  (0, [(45837117498368, [98336, 98442, 100362, 106504]), (58879784299265, [98567])], [(5,0x0)]),
  (0, [(57278375109632, [98336, 98442, 106505]), (112034298342145, [98566, 99333])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3328 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3328)).mpr
    (third_of_reject (532, 2084, 3328) plans532_2084_3328 (by decide +kernel))

private def plans532_2084_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(100159873750016, [98442]), (53725832981633, [98567, 99333, 102412])], [(4,0x0)]),
  (0, [(53725822325505, [98567, 99333, 102412]), (45681550576131, [98441]), (90916860254473, [98340])], [(5,0x0)]),
  (0, [(950203722497, [98566, 99333, 102412]), (110329426291846, [98336])], [(4,0x0)]),
  (0, [(54530132780032, [98336, 98442]), (44929729309441, [99338, 102412])], [(4,0x0)]),
  (0, [(53725822332161, [98567, 99333, 102412]), (38861170494086, [98336, 98432])], [(5,0x0)]),
  (0, [(57278919742208, [98336, 98442]), (58654297238273, [98567, 102412])], [(4,0x0)]),
  (0, [(64974964790272, [98336, 98442]), (30637665386756, [98569]), (47453360505093, [99332])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4736)).mpr
    (third_of_reject (532, 2084, 4736) plans532_2084_4736 (by decide +kernel))

private def plans2060_2576_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(48501498579459, [98817]), (12649031650318, [99339])], [(4,0x810000)]),
  (0, [(89250438094857, [98823, 99335])], [(4,0x810000)]),
  (0, [(39712888202371, [99333]), (40873402867977, [98823])], [(4,0x810000)]),
  (0, [(73232724669957, [99337, 100354, 102410])], [(3,0x0)]),
  (0, [(22102448548995, [100352, 102409]), (980513527812, [98822])], [(3,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4610)).mpr
    (third_of_reject (2060, 2576, 4610) plans2060_2576_4610 (by decide +kernel))

private theorem checkedGroup3 : OutsideLastPlanGroup1_3.H3 := by
  intro key hk
  rw [OutsideLastPlanGroup1_3.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact checked532_2084_2624
  · exact checked532_2084_3328
  · exact checked532_2084_4736
  · exact checked2060_2576_4610

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_3

private def plans2060_2576_3136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(106399311015041, [74241, 74762, 75777, 77833, 81986, 83974, 86020, 98823, 100357, 102409]), (18832397380742, [73803, 82436])], [(23,0x1b000000000640193264c991a64c89)]),
  (0, [(45220676306054, [70657, 73856, 74240, 75787, 81956, 82059, 82436, 83975, 100360]), (111671800672533, [73768, 74761, 98340]), (17939236544536, [77824, 98827, 102403]), (98638271617305, [86020])], [(22,0x22bd4b05ca1)]),
  (0, [(62813397658758, [73856, 74757, 75782, 83976, 98342, 100360, 102405]), (13283679813014, [82048, 82180]), (4165507615387, [77826]), (56505586031774, [86020])], [(22,0x2c000000048912244891224489)]),
  (0, [(54016769338502, [73760, 73803, 74757, 75787, 81956, 81988, 100360, 102405]), (1271356567698, [77827, 83974]), (12525120855198, [86020]), (85371335841951, [98348])], [(23,0x19800000000620003162c52b11ac58a1)]),
  (0, [(22131469003910, [73856, 75784, 81988, 82186, 98826, 102405]), (98028346258066, [73800, 77827, 82057, 83977, 100364]), (58908127570197, [86021])], [(20,0x8c000000002100010a1428508d)]),
  (0, [(48381618691072, [69891, 74241, 75782, 77832, 81963, 82177, 83974, 98820, 100362, 102407]), (58908127437077, [73768, 73865, 82048, 82440]), (32577600430239, [86021, 98348])], [(20,0x4500f52b5)]),
  (0, [(89201141427334, [73760, 77836, 81956, 81988, 86028, 100360, 102405]), (4487588350870, [73798, 75779, 82180, 98341, 98822]), (100922571230107, [83971])], [(21,0xec00000000390001cb97295a8d)]),
  (0, [(39671958866838, [73798, 74241, 75779, 81958, 81987, 82048, 98341, 98819, 100355, 102411]), (79511887569560, [69706, 73760, 77824, 82440, 83969]), (63453899921689, [86020]), (59648778484513, [73860])], [(21,0x457a0128d)]),
  (0, [(45220726645894, [73856, 74240, 82060, 82436, 86020]), (76500313485589, [74761, 82182, 98340, 98817]), (74856330955670, [102411]), (102946344605855, [77825])], [(18,0x3c000000068d1a3468d)]),
  (0, [(45220676316294, [73760, 73803, 74240, 81956, 81988, 82436]), (88530559910285, [77826, 86025, 98347, 98823]), (111615886929941, [74754]), (74856330890134, [102411])], [(19,0x1b8000000006a000356ad5aa5)]),
  (0, [(30915726158339, [73768, 73862, 77833, 81994, 82050, 86021, 102402]), (52890685813765, [73792, 82184, 98338, 98820]), (71608954333190, [81956])], [(19,0x10c0000000041000004182f60a5)]),
  (0, [(79734542385165, [73794, 74247, 82184, 82438, 98823]), (46017020005776, [73857, 81995, 82049]), (48037071569818, [100352]), (22203823596205, [74757])], [(12,0x138000000250000000)]),
  (0, [(10040599194758, [73760, 73856, 74240, 74757, 81956, 82060, 82436, 83975, 100360]), (83643834043286, [75784, 82180, 98347, 98822])], [(13,0x0)]),
  (0, [(106793327471750, [73760, 74240, 74757, 81953, 81988, 82436, 100360]), (32519839985941, [73803, 82182, 98340, 98817])], [(13,0x1f80000003d0000000)]),
  (0, [(111684618465557, [73769, 73803, 73862, 74249, 74761, 75783, 81952, 82048, 83975, 98340, 98817, 100358]), (83652423977878, [81991]), (35485846092577, [82437])], [(14,0x0)]),
  (0, [(27590880576274, [73772, 74760, 81961, 81985, 82057, 100357]), (58908119052565, [73803, 73865, 98340]), (83652423977878, [82180])], [(12,0x238000000450000000)]),
  (0, [(107882072254979, [73769, 73862, 74249, 75778, 81994, 82050, 83973, 98344, 100352]), (10036321002630, [82186, 82436, 98826]), (23723746963733, [73803, 81952])], [(14,0x0)]),
  (0, [(1240211205254, [81988, 82060, 82436, 100360, 102405]), (99574544603796, [83971, 86017, 98825]), (85296406636821, [82182])], [(9,0x0)]),
  (0, [(20445659213332, [82052, 82187, 86017, 98337, 98825, 100362]), (57264144911254, [82434, 102411]), (21046881229335, [81964, 83969])], [(10,0x0)]),
  (0, [(1240211205254, [81956, 81988, 82436, 86028, 100360, 102405]), (58908664246549, [82185, 98339, 98817]), (12250653989399, [83977])], [(10,0x0)]),
  (0, [(1240205962374, [81956, 81988, 82060, 98342, 100360, 102405]), (45183066096402, [83977]), (85296406507797, [82182]), (13283679800214, [86026])], [(9,0x0)]),
  (0, [(45220676316294, [81956, 81988, 82060, 82186, 82436, 86016, 98336, 98816, 100360]), (85296406507797, [83975]), (30875865844630, [102411])], [(11,0x0)]),
  (0, [(71609491204486, [81956, 81988, 82436, 86016, 98336, 98816, 102405]), (67704220463381, [82048, 82182])], [(9,0x0)]),
  (0, [(66950271721476, [82060, 82440, 83979, 98337, 98822, 100354]), (15002594285727, [81957, 82185]), (74329997974690, [81989])], [(9,0x0)]),
  (0, [(73229739240579, [100352, 102412]), (6131569436949, [98817])], [(3,0x0)]),
  (0, [(90832696248835, [98344, 98817, 100352, 102412])], [(4,0x0)]),
  (0, [(90821925284995, [98344, 100352, 102412]), (80367438181394, [98821])], [(4,0x0)]),
  (0, [(38045904022659, [98344, 100352, 102412]), (52860818206997, [98817])], [(4,0x0)]),
  (0, [(36424583301766, [98342, 100360, 102405])], [(3,0x0)]),
  (0, [(71609492253830, [102405]), (67703822528789, [98336, 98816])], [(3,0x0)]),
  (0, [(47940971801731, [98344, 98828, 100352])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_3136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3136)).mpr
    (third_of_reject (2060, 2576, 3136) plans2060_2576_3136 (by decide +kernel))

private def plans2060_2576_3104 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(27495192724480, [73803, 74757, 75782, 77832, 83974, 100362, 102407]), (39694634593411, [74250, 82946, 86021]), (93572347606021, [81995, 99332])], [(23,0x1b000000000640193264c991a64c89)]),
  (0, [(13306355526787, [70660, 73768, 73862, 74250, 77833, 82054, 82946, 83973, 86021, 100352, 102412]), (45768284654214, [75787, 81954, 98338, 99338]), (20049599548305, [74755])], [(22,0x22bd4b05ca1)]),
  (0, [(36291285748736, [74757, 75782, 77832, 82177, 83974, 100353, 102407]), (27294596207873, [73857, 82954, 98345]), (13306355526787, [82054, 86021]), (90812831110149, [99332])], [(24,0x2c000000048912244891224489)]),
  (0, [(2486823640066, [73761, 73795, 81961, 81992, 82954, 83977, 86022, 99340, 100363, 102403]), (39694634593411, [77833, 98347]), (96872224535557, [74764, 75782])], [(25,0x19800000000620003162c52b11ac58a1)]),
  (0, [(3374822593803, [73857, 75777, 77825, 82050, 82179, 83972, 100359, 102412]), (96943330132626, [73800, 81985]), (38637834311959, [86023])], [(18,0x2100010a1428508d)]),
  (0, [(45087378770944, [69891, 74241, 75782, 77832, 81963, 82177, 83974, 100353, 102407]), (100131845838091, [73760, 73856, 82050, 86016, 98336])], [(18,0x4500f52b5)]),
  (0, [(22102448548995, [73766, 77833, 81958, 83973, 86021, 100352, 102412]), (38057789828101, [75781, 81987, 82184, 98338]), (28259719322888, [73801])], [(19,0x390001cb97295a8d)]),
  (0, [(102368440628229, [69700, 73764, 73802, 74245, 75782, 77834, 82051, 83972, 98338, 100354]), (46832596332052, [73857, 81991, 86017]), (79237009662616, [81956, 102403])], [(19,0x457a0128d)]),
  (0, [(11114076710019, [74250, 77833, 82946, 98344, 102412]), (55628500970501, [73861, 82051, 82184, 99332]), (45789809812614, [86020]), (38559194678539, [74752])], [(18,0x3c000000068d1a3468d)]),
  (0, [(39694634593411, [73768, 74250, 77833, 81955, 82946, 86021, 102412]), (58387975517189, [73802, 81995, 98338, 99332]), (38559194944779, [74752])], [(19,0x1b8000000006a000356ad5aa5)]),
  (0, [(53883337155584, [73797, 73861, 77831, 81963, 86021, 102407]), (28716969239683, [73768, 81989, 82050, 98344]), (58387975517189, [82184])], [(17,0x41000004182f60a5)]),
  (0, [(92471192726659, [73804, 73862, 74252, 74764, 82054, 82188, 82946, 99340, 100352]), (73220875394580, [81991])], [(12,0x138000000250000000)]),
  (0, [(13306447801475, [73768, 73862, 74250, 74764, 82054, 82188, 82946, 83973, 98348, 99340, 100352]), (90812831118341, [75777]), (20017678126344, [81958])], [(13,0x0)]),
  (0, [(110063378771075, [73766, 74246, 81958, 82946, 100352]), (20004793244936, [73801, 74763, 82179, 99329]), (96978517633299, [98339]), (73220875397652, [81988])], [(13,0x1f80000003d0000000)]),
  (0, [(102368440562693, [73765, 73802, 74245, 75777, 82049, 83974, 98337, 99332, 100354]), (73220875398676, [73857, 81991, 82944]), (101299659477812, [81952]), (71646945248317, [74754])], [(14,0x0)]),
  (0, [(110080558639619, [73768, 73862, 82054, 82946, 98347, 100352]), (14407498871813, [73802, 74764, 82184, 99332]), (20967008638219, [81996]), (110656227693457, [81956])], [(14,0x11c00000000450000000)]),
  (0, [(110063378771075, [73768, 73862, 74250, 75778, 82050, 83973, 100352]), (14407515649029, [73802, 82184, 98338]), (73220874841620, [81991]), (21045610518807, [81952])], [(12,0x0)]),
  (0, [(1382194324480, [83974, 86023, 100362, 102407]), (74879006682243, [81993, 82054, 82946]), (49591882494981, [82184, 99332])], [(9,0x0)]),
  (0, [(97863936904192, [82177, 83974, 86024, 100353, 102407]), (49581187019397, [81960, 82051, 98338, 99332]), (101336879769865, [82945])], [(10,0x0)]),
  (0, [(57286820637827, [81993, 82946, 83973, 86021, 100352, 102409]), (99169630444808, [81955, 82179, 99329]), (73345654890764, [98345])], [(10,0x0)]),
  (0, [(71475708170368, [81963, 83972, 99332, 100362, 102407]), (92471192726659, [81993, 82054, 82946, 86021, 98347]), (49591882494981, [82184])], [(11,0x0)]),
  (0, [(45087513093120, [81963, 83974, 86023, 100362, 102407]), (48697757640969, [82049, 82177, 98337]), (71098991256, [81993])], [(9,0x0)]),
  (0, [(53883480183808, [81963, 82184, 86024, 102407]), (72821208079490, [82954, 99340]), (83692011137539, [82054]), (58387975517189, [98338]), (12170915616011, [81988])], [(9,0x0)]),
  (0, [(62679699137536, [81963, 83974, 100362]), (83675099704451, [82054, 82188, 82946, 98348, 99340]), (12170915616011, [81996])], [(9,0x0)]),
  (0, [(97863936902144, [100362, 102407]), (20967008648459, [99328])], [(3,0x0)]),
  (0, [(48501498579459, [100352, 102401]), (107082311866372, [98337, 99328])], [(4,0x0)]),
  (0, [(53438529940611, [98344, 99333, 100352, 102412])], [(4,0x0)]),
  (0, [(81376917128322, [98344, 99340, 100360]), (39694903028867, [102412])], [(4,0x0)]),
  (0, [(22102448548995, [100352, 102412]), (29763103757579, [98336])], [(3,0x0)]),
  (0, [(53883740333056, [102407]), (55089440633861, [98338]), (38559194682635, [99328])], [(3,0x0)]),
  (0, [(62679296484352, [100362]), (47940971801731, [98344, 99340])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_3104 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3104)).mpr
    (third_of_reject (2060, 2576, 3104) plans2060_2576_3104 (by decide +kernel))

private def plans532_2084_4168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (29, [], []),
  (0, [(5897077173377, [74241, 75777, 81986, 83974, 98567, 106505]), (89215607516675, [82188, 82438, 100352, 114688])], [(10,0x0)]),
  (0, [(41081438606081, [74243, 75777, 83970, 98567, 100352, 114690]), (15513498528259, [73766, 82180, 82438]), (14448757188869, [81960, 106498]), (57492510059279, [98336])], [(12,0x0)]),
  (0, [(5897066490625, [73771, 74243, 75777, 81986, 83980, 98340]), (54030698688003, [81956, 100352, 106508]), (14470190088453, [82440]), (45858322652424, [114696])], [(11,0x0)]),
  (0, [(5897066523393, [75777, 81955, 81986, 83980, 98340, 98567]), (14483077600773, [73764, 100354, 106498]), (73365568441095, [82177, 114692])], [(11,0x0)]),
  (0, [(88890878078081, [81986, 83974, 98567, 100352, 102412]), (54031235427843, [86021, 114688]), (89440047502470, [82180, 82436])], [(9,0x0)]),
  (0, [(32266018237185, [81986, 83980, 98567, 100352, 102412, 114689]), (85366779522563, [82180, 86021]), (58652379786374, [81956, 98336])], [(10,0x0)]),
  (0, [(14693159545601, [81986, 82181, 98567, 102412]), (19396618628611, [82438, 86021, 114688]), (58448507715845, [81957]), (76244565830790, [98336])], [(9,0x0)]),
  (0, [(41062111259393, [81986, 83980, 98567, 100352, 114689]), (80419514494467, [82188, 82438]), (111448307171846, [81953, 98345])], [(9,0x0)]),
  (0, [(101808729728000, [98562, 100357]), (58673635306625, [102412, 106505])], [(4,0x0)]),
  (0, [(58673624650497, [98567, 100352, 102412]), (45132063197699, [106496]), (71126078970121, [98340])], [(5,0x0)]),
  (0, [(36438512872963, [100352]), (90183881993350, [102405]), (88717862261001, [98340, 106498])], [(4,0x0)]),
  (0, [(22644295148544, [98336, 100357]), (58961857457667, [102402]), (76055726134789, [98563, 106498])], [(5,0x0)]),
  (0, [(57828667237376, [98336, 98562]), (45784897695235, [102402, 106496])], [(4,0x0)]),
  (0, [(49032574215168, [98336, 98562, 100362, 106503])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4168)).mpr
    (third_of_reject (532, 2084, 4168) plans532_2084_4168 (by decide +kernel))

private def plans2060_2576_4116 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (33, [], []),
  (57, [], []),
  (65, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (0, [(10448467076096, [73861, 81963, 98826, 114697]), (35846343896195, [73768, 74250, 82050, 98348]), (90848815031430, [82436])], [(12,0x1000008000000800000)]),
  (0, [(72021118682368, [82048, 114697]), (71030715985027, [82946]), (6186402917510, [82436, 99330]), (46405961391368, [98823])], [(10,0x408000040800000)]),
  (0, [(53438529940611, [82946, 114688]), (67759054072966, [81954, 82436, 98338]), (94739406313737, [98823, 99335])], [(11,0x20400000040800000)]),
  (0, [(88622902029443, [82946, 83973, 86021, 98347, 100352, 102409, 114688]), (6186402917510, [81954]), (83239600921864, [82054, 99329])], [(10,0x0)]),
  (0, [(11124545686019, [81957, 82050, 98345, 98825, 100352, 102402, 114688]), (50166868028550, [82436, 83975, 86016])], [(10,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [(98409397748736, [98826]), (55202054413576, [99329])], [(4,0x810000)]),
  (0, [(11124545686019, [99333]), (99335653633158, [98338]), (6681330757909, [98817])], [(5,0x40800000)]),
  (0, [(35846612331651, [98347, 99333, 100352, 102412])], [(4,0x0)]),
  (0, [(18254157851779, [100352, 102412]), (59086604436265, [98337]), (56738734300089, [98820])], [(4,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4116 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4116)).mpr
    (third_of_reject (2060, 2576, 4116) plans2060_2576_4116 (by decide +kernel))

private def plans2060_2576_4114 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (9, [], []),
  (25, [], []),
  (25, [], []),
  (4, [], []),
  (25, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (25, [], []),
  (0, [(98409397748736, [98826, 114696]), (6408578413189, [99337])], [(10,0x408000040864c99)]),
  (25, [], []),
  (0, [(33281786195073, [82950, 83974, 86027, 102409, 114689]), (72679983426691, [100352]), (50382559130629, [99337])], [(9,0xd9b)]),
  (0, [(111347111767169, [83974, 86027, 98823, 102409, 114689]), (10875983978500, [100361]), (49799419699465, [82433])], [(9,0xd9b)]),
  (4, [], []),
  (4, [], []),
  (0, [(86058344322177, [98823, 99334])], [(4,0x810000)]),
  (27, [], []),
  (0, [(94363024241669, [99337, 100354]), (80421805380497, [102411])], [(3,0x0)]),
  (0, [(58570553633921, [98823, 102409]), (89172657843331, [100352])], [(3,0x0)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4114 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4114)).mpr
    (third_of_reject (2060, 2576, 4114) plans2060_2576_4114 (by decide +kernel))

private def plans2060_4176_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(48696919592067, [98817, 100352, 102402])], [(3,0x0)]),
  (0, [(21209095351427, [100352]), (24373213306889, [98824, 102410])], [(3,0x0)]),
  (0, [(39901061459075, [100352, 102402])], [(2,0x0)]),
  (0, [(48696886045827, [102402]), (23271663264393, [98822])], [(2,0x0)]),
  (0, [(48696886045827, [100352]), (13365961562772, [98823])], [(2,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4610)).mpr
    (third_of_reject (2060, 4176, 4610) plans2060_4176_4610 (by decide +kernel))

private theorem checkedGroup4 : OutsideLastPlanGroup1_3.H4 := by
  intro key hk
  rw [OutsideLastPlanGroup1_3.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked2060_2576_3136
  · exact checked2060_2576_3104
  · exact checked532_2084_4168
  · exact checked2060_2576_4116
  · exact checked2060_2576_4114
  · exact checked2060_4176_4610

end

private theorem verifiedBranch3 : OutsideLastPlanBranch1.H3 :=
  OutsideLastPlanGroup1_3.main checkedGroup1 checkedGroup2 checkedGroup3 checkedGroup4

end OutsideLastPlanProof3

namespace OutsideLastPlanProof4

/- Verify the four certificate sets for the outside-star mask group. -/

namespace OutsideLastPlanGroup1_4

private noncomputable def Need : (Nat × Nat × Nat) → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec

private def group1 : List (Nat × Nat × Nat) := [(532, 2084, 2240), (532, 2240, 2336), (2060, 2576, 4416), (2060, 4164, 4610), (2060, 4416, 4616), (2060, 4416, 4624)]
theorem group1_eq : group1 = [(532, 2084, 2240), (532, 2240, 2336), (2060, 2576, 4416), (2060, 4164, 4610), (2060, 4416, 4616), (2060, 4416, 4624)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(532, 2084, 2320), (532, 2240, 2816), (532, 2084, 4354), (532, 2240, 4610), (2060, 4176, 4616), (532, 2084, 4240), (532, 2084, 5128), (532, 2084, 6146), (532, 2084, 6656), (532, 2240, 2568), (532, 2240, 4144), (532, 2240, 4240), (532, 2240, 4616), (532, 2240, 5184), (532, 2240, 6160), (2060, 2576, 3200), (2060, 2576, 4360), (2060, 2576, 5124), (2060, 2576, 5376), (2060, 2576, 7168), (2060, 4116, 4384), (2060, 4116, 5184), (2060, 4116, 6272), (2060, 4164, 4360), (2060, 4164, 5152), (2060, 4164, 6272), (2060, 4176, 4356), (2060, 4176, 5128), (2060, 4176, 6272), (2060, 4416, 5124), (2060, 4416, 6160)]
theorem group2_eq : group2 = [(532, 2084, 2320), (532, 2240, 2816), (532, 2084, 4354), (532, 2240, 4610), (2060, 4176, 4616), (532, 2084, 4240), (532, 2084, 5128), (532, 2084, 6146), (532, 2084, 6656), (532, 2240, 2568), (532, 2240, 4144), (532, 2240, 4240), (532, 2240, 4616), (532, 2240, 5184), (532, 2240, 6160), (2060, 2576, 3200), (2060, 2576, 4360), (2060, 2576, 5124), (2060, 2576, 5376), (2060, 2576, 7168), (2060, 4116, 4384), (2060, 4116, 5184), (2060, 4116, 6272), (2060, 4164, 4360), (2060, 4164, 5152), (2060, 4164, 6272), (2060, 4176, 4356), (2060, 4176, 5128), (2060, 4176, 6272), (2060, 4416, 5124), (2060, 4416, 6160)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(532, 2084, 2816), (532, 2240, 2562), (532, 2240, 3328), (532, 2084, 4616), (532, 2240, 4640), (2060, 4116, 4416)]
theorem group3_eq : group3 = [(532, 2084, 2816), (532, 2240, 2562), (532, 2240, 3328), (532, 2084, 4616), (532, 2240, 4640), (2060, 4116, 4416)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(532, 2084, 3074), (532, 2084, 3136), (532, 2084, 4176), (2060, 2576, 4144), (2060, 2576, 4672), (2060, 4116, 4640), (532, 2084, 5184), (532, 2084, 6208), (532, 2240, 2308), (532, 2240, 4108), (532, 2240, 4168), (532, 2240, 4360), (532, 2240, 5128), (532, 2240, 6146), (532, 2240, 6656), (2060, 2576, 4240), (2060, 2576, 4736), (2060, 2576, 5152), (2060, 2576, 6208), (2060, 4116, 4288), (2060, 4116, 5122), (2060, 4116, 6146), (2060, 4116, 7168), (2060, 4164, 5122), (2060, 4164, 6146), (2060, 4164, 7168), (2060, 4176, 4864), (2060, 4176, 5376), (2060, 4176, 7168), (2060, 4416, 5152), (2060, 4416, 6656)]
theorem group4_eq : group4 = [(532, 2084, 3074), (532, 2084, 3136), (532, 2084, 4176), (2060, 2576, 4144), (2060, 2576, 4672), (2060, 4116, 4640), (532, 2084, 5184), (532, 2084, 6208), (532, 2240, 2308), (532, 2240, 4108), (532, 2240, 4168), (532, 2240, 4360), (532, 2240, 5128), (532, 2240, 6146), (532, 2240, 6656), (2060, 2576, 4240), (2060, 2576, 4736), (2060, 2576, 5152), (2060, 2576, 6208), (2060, 4116, 4288), (2060, 4116, 5122), (2060, 4116, 6146), (2060, 4116, 7168), (2060, 4164, 5122), (2060, 4164, 6146), (2060, 4164, 7168), (2060, 4176, 4864), (2060, 4176, 5376), (2060, 4176, 7168), (2060, 4416, 5152), (2060, 4416, 6656)] := rfl

private def H1 : Prop := ∀ key ∈ group1, Need key

private def H2 : Prop := ∀ key ∈ group2, Need key

private def H3 : Prop := ∀ key ∈ group3, Need key

private def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
private theorem main : H1 → H2 → H3 → H4 → OutsideLastPlanBranch1.H4 := by
  intro h1 h2 h3 h4 key hk
  rw [OutsideLastPlanBranch1.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 (532, 2084, 2240) (by decide)
  · exact h2 (532, 2084, 2320) (by decide)
  · exact h3 (532, 2084, 2816) (by decide)
  · exact h4 (532, 2084, 3074) (by decide)
  · exact h4 (532, 2084, 3136) (by decide)
  · exact h3 (532, 2240, 2562) (by decide)
  · exact h2 (532, 2240, 2816) (by decide)
  · exact h4 (532, 2084, 4176) (by decide)
  · exact h1 (532, 2240, 2336) (by decide)
  · exact h3 (532, 2240, 3328) (by decide)
  · exact h2 (532, 2084, 4354) (by decide)
  · exact h4 (2060, 2576, 4144) (by decide)
  · exact h1 (2060, 2576, 4416) (by decide)
  · exact h3 (532, 2084, 4616) (by decide)
  · exact h2 (532, 2240, 4610) (by decide)
  · exact h4 (2060, 2576, 4672) (by decide)
  · exact h3 (532, 2240, 4640) (by decide)
  · exact h1 (2060, 4164, 4610) (by decide)
  · exact h3 (2060, 4116, 4416) (by decide)
  · exact h2 (2060, 4176, 4616) (by decide)
  · exact h4 (2060, 4116, 4640) (by decide)
  · exact h1 (2060, 4416, 4616) (by decide)
  · exact h1 (2060, 4416, 4624) (by decide)
  · exact h2 (532, 2084, 4240) (by decide)
  · exact h2 (532, 2084, 5128) (by decide)
  · exact h4 (532, 2084, 5184) (by decide)
  · exact h2 (532, 2084, 6146) (by decide)
  · exact h4 (532, 2084, 6208) (by decide)
  · exact h2 (532, 2084, 6656) (by decide)
  · exact h4 (532, 2240, 2308) (by decide)
  · exact h2 (532, 2240, 2568) (by decide)
  · exact h4 (532, 2240, 4108) (by decide)
  · exact h2 (532, 2240, 4144) (by decide)
  · exact h4 (532, 2240, 4168) (by decide)
  · exact h2 (532, 2240, 4240) (by decide)
  · exact h4 (532, 2240, 4360) (by decide)
  · exact h2 (532, 2240, 4616) (by decide)
  · exact h4 (532, 2240, 5128) (by decide)
  · exact h2 (532, 2240, 5184) (by decide)
  · exact h4 (532, 2240, 6146) (by decide)
  · exact h2 (532, 2240, 6160) (by decide)
  · exact h4 (532, 2240, 6656) (by decide)
  · exact h2 (2060, 2576, 3200) (by decide)
  · exact h4 (2060, 2576, 4240) (by decide)
  · exact h2 (2060, 2576, 4360) (by decide)
  · exact h4 (2060, 2576, 4736) (by decide)
  · exact h2 (2060, 2576, 5124) (by decide)
  · exact h4 (2060, 2576, 5152) (by decide)
  · exact h2 (2060, 2576, 5376) (by decide)
  · exact h4 (2060, 2576, 6208) (by decide)
  · exact h2 (2060, 2576, 7168) (by decide)
  · exact h4 (2060, 4116, 4288) (by decide)
  · exact h2 (2060, 4116, 4384) (by decide)
  · exact h4 (2060, 4116, 5122) (by decide)
  · exact h2 (2060, 4116, 5184) (by decide)
  · exact h4 (2060, 4116, 6146) (by decide)
  · exact h2 (2060, 4116, 6272) (by decide)
  · exact h4 (2060, 4116, 7168) (by decide)
  · exact h2 (2060, 4164, 4360) (by decide)
  · exact h4 (2060, 4164, 5122) (by decide)
  · exact h2 (2060, 4164, 5152) (by decide)
  · exact h4 (2060, 4164, 6146) (by decide)
  · exact h2 (2060, 4164, 6272) (by decide)
  · exact h4 (2060, 4164, 7168) (by decide)
  · exact h2 (2060, 4176, 4356) (by decide)
  · exact h4 (2060, 4176, 4864) (by decide)
  · exact h2 (2060, 4176, 5128) (by decide)
  · exact h4 (2060, 4176, 5376) (by decide)
  · exact h2 (2060, 4176, 6272) (by decide)
  · exact h4 (2060, 4176, 7168) (by decide)
  · exact h2 (2060, 4416, 5124) (by decide)
  · exact h4 (2060, 4416, 5152) (by decide)
  · exact h2 (2060, 4416, 6160) (by decide)
  · exact h4 (2060, 4416, 6656) (by decide)

end OutsideLastPlanGroup1_4

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_4

private def plans532_2084_2240 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(11631385389571, [41091, 66315, 66600, 66690, 67649, 67843, 69708, 69772, 70156, 70658, 73769, 73862, 74249, 75779, 82946, 86021, 98438, 98564, 106496, 114688]), (59013256579333, [49280, 49417, 66624, 69889, 77829, 81960, 82440, 83974]), (32093417023753, [74757, 82056]), (21043814285325, [82184]), (13044839721998, [81986]), (11066722103952, [66823])], [(35,0x10200000)]),
  (0, [(81999528307203, [40998, 49187, 66315, 66690, 67850, 69672, 69708, 70156, 70658, 73769, 73862, 74249, 75779, 82180, 82946, 86021, 98560]), (67809388925957, [49414, 66601, 66624, 67648, 69889, 82442, 83974, 98345, 106498, 114696]), (70616822925703, [74757, 77828, 82057]), (90917289109769, [66826]), (101040129694734, [81986]), (26619146732438, [81958])], [(35,0x10200000)]),
  (0, [(11631360223747, [40998, 41091, 49187, 66315, 66600, 66690, 67649, 67843, 69674, 69708, 69772, 70156, 70658, 73769, 73862, 74249, 75779, 77833, 82946, 86021, 98438, 106496, 114688]), (59000411013381, [49280, 66624, 82184, 82440, 83974, 98345]), (45463877396486, [66827, 74752, 81954, 81988]), (70616822925703, [82057])], [(36,0x810000000)]),
  (0, [(55955380775427, [49281, 53250, 66315, 66600, 66626, 66690, 67843, 69674, 69772, 70668, 74249, 75779, 77833, 82946, 86021, 98564, 114688]), (41421112477957, [49417, 67648, 69706, 69889, 70145, 73861, 81960, 82440, 83974, 102401]), (53163411539078, [66827, 74757, 82060, 98444]), (62522196077582, [82177]), (23779825300112, [81995])], [(35,0x10200000)]),
  (0, [(29292223802499, [49420, 53250, 66315, 66600, 66626, 66690, 67843, 69674, 69708, 69772, 70156, 70668, 74250, 77833, 82053, 82946, 86021, 102412, 114688]), (85427875224840, [49186, 69893, 73771, 75776, 81958, 82182, 83974, 98565]), (20548544932233, [66826, 67658, 82434, 98340]), (83447943650318, [81986]), (6187605889680, [74754])], [(35,0x10200000)]),
  (0, [(35425849842688, [49190, 49286, 49414, 66307, 66635, 67649, 67846, 69767, 69891, 74251, 74757, 75782, 81963, 83974, 98442, 98563, 114697]), (111757502916614, [66594, 66698, 70657, 82060, 82180, 82437, 98345]), (44228536519047, [69674, 69706, 70152, 73767, 73860, 82953, 86025]), (58550147131657, [81994]), (6187639247504, [66823])], [(35,0x10200000)]),
  (0, [(29412487703043, [66315, 66600, 66626, 66690, 67850, 69674, 69708, 69772, 73768, 73862, 74249, 75779, 77833, 82946, 86021, 98432, 98564]), (61761674938629, [66827, 67658, 69889, 70145, 70657, 82051, 82440, 83974, 102401, 106498]), (82547683575053, [74754, 82184]), (88911146232846, [81986])], [(32,0x81)]),
  (0, [(38209179919875, [66308, 66600, 66626, 66690, 67649, 67843, 69674, 69697, 70668, 73769, 73862, 74249, 75779, 81957, 81985, 82946, 86021, 106505]), (6236740293637, [66820, 69899, 70145, 82442, 83974, 98345]), (111751729781512, [98565]), (21875292494862, [77824, 82177]), (64461319514384, [69765, 74756]), (105783052993430, [102411])], [(32,0x81)]),
  (0, [(73255511764483, [66315, 66626, 66690, 67844, 69674, 69708, 69900, 70668, 73768, 73862, 74249, 75779, 77833, 82946, 86021, 98432]), (79343120957701, [66601, 66827, 67658, 82051, 82440, 83974, 106498]), (89444342507526, [69772, 74752, 81954, 81988, 98345, 102401]), (37225465125640, [70151])], [(32,0x81)]),
  (0, [(52880328598528, [66308, 66635, 67649, 67846, 69703, 69771, 69891, 70151, 70661, 74251, 74763, 75782, 77832, 81963, 98442, 106504]), (20616394680835, [66600, 66690, 69674, 73768, 73862, 82954, 98564]), (26636357814663, [81988, 82052, 82177, 82441, 83970]), (14983732269712, [66823, 98342])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(99660967980547, [69674, 69708, 70660, 73769, 73862, 75779, 77833, 82946, 86021, 98438, 106496, 114688]), (102993760884229, [74764, 81960, 83974, 98345]), (58847867708550, [82059, 102401]), (65855757605902, [69764, 81986])], [(24,0xa64c99)]),
  (0, [(73272688477699, [67844, 69708, 73862, 74249, 75778, 77833, 81986, 82050, 86021, 98432, 98560, 102402, 106496, 114688]), (85401977624837, [67648, 69889, 82440, 83972]), (38324966791944, [70151, 82177]), (62557222198286, [69771])], [(21,0x0)]),
  (0, [(96860927298560, [67846, 69767, 69891, 70151, 74241, 75781, 77832, 82177, 86021, 98433, 106501, 114697]), (20393051564547, [69674, 73769, 73862, 82049, 98564]), (101828628419851, [83970, 102412]), (18370603375630, [82433, 98343]), (80441746003992, [81954])], [(22,0x0)]),
  (0, [(20496130780675, [67843, 69674, 69708, 69894, 73766, 74249, 75779, 77833, 82438, 86021, 98342, 106496, 114688]), (29528873769736, [67658, 70151, 82177]), (30046003347981, [98564]), (62557226916878, [81986]), (15005207628432, [83978, 102405]), (1880143758230, [81958])], [(21,0x0)]),
  (0, [(89817777481993, [67660, 69664, 69697, 70144, 73772, 74245, 75777, 82056, 82433, 98337, 98439, 106503, 114695]), (62820546384528, [77828, 81995, 83978, 86021, 102405]), (39044916679319, [69771, 73858]), (80452483440664, [81956])], [(21,0x0)]),
  (0, [(20740473498369, [70148, 70666, 73857, 74243, 74764, 77828, 82181, 82950, 98432, 98567, 102412]), (11700104867331, [73769, 81955, 86021, 106496, 114688]), (46016332929284, [82440, 98342]), (76487630631568, [82049])], [(22,0x14285)]),
  (0, [(99892425730817, [70148, 70666, 73857, 74243, 74762, 81986, 82950, 98432, 102412]), (29292223802883, [73769, 77833, 86021, 106496, 114688]), (44554216547462, [82059, 82436]), (91412482965901, [98347]), (70599620363158, [81958])], [(21,0x74e9d)]),
  (0, [(90864874958339, [73862, 74249, 75779, 82188, 82946, 98438, 106496, 114688]), (38324951587592, [74754]), (82616465440781, [82438, 83980, 98570]), (109836222716942, [81986]), (46869569475984, [82049])], [(14,0x0)]),
  (0, [(108343244368387, [73768, 73862, 74249, 74753, 75785, 82049, 82946, 98438, 98564, 106496, 114688]), (14998513002757, [81960, 82440, 83974, 98345]), (88209017358727, [82177])], [(16,0x0)]),
  (0, [(82822581928461, [73772, 75778, 82184, 82438, 98347, 98564, 114699]), (50176159518864, [74754, 81995, 83978]), (103359868443159, [74241, 81952, 106501]), (15623574262947, [82946])], [(14,0x0)]),
  (0, [(15019945902341, [73765, 73861, 75782, 81995, 82440, 83974, 98345, 106506]), (47121044609800, [74250, 74754, 82954, 114694]), (39467470150670, [98438]), (50120274195088, [82059]), (21499407122714, [81957])], [(15,0x0)]),
  (0, [(15032833414661, [73765, 73861, 74764, 75782, 81960, 83974, 98345, 98434, 106498]), (70616789371271, [82057, 82177, 82953, 114692]), (106503328621582, [81986]), (27675891752984, [98572])], [(15,0x0)]),
  (0, [(89459950234369, [73857, 74243, 75777, 81986, 83980, 98340, 98432, 98567]), (108457060478467, [73769, 82050, 106496, 114688]), (2406603073801, [82433]), (109836222716942, [82177]), (24431252705943, [81952])], [(15,0x0)]),
  (0, [(117326455808, [83974, 86023, 98442, 114696]), (82068781936131, [82946]), (17971791735942, [81988, 82180, 82436, 98569, 102401]), (97107266845063, [82057])], [(11,0x0)]),
  (0, [(55680502869507, [81993, 82946, 86021, 114688]), (105931446854790, [82180, 82436, 83972, 98569, 102401]), (103020061269256, [81958]), (41427310645392, [98342])], [(11,0x0)]),
  (0, [(82068781936131, [82946, 83979, 86021, 98347, 98438, 114688]), (53154885051526, [82060, 82180, 98569, 102401]), (4283106450446, [81986]), (82882693738773, [81952])], [(12,0x0)]),
  (0, [(96860927403008, [86021, 98442, 114696]), (111430855371521, [81986, 82442, 98567]), (44358728625286, [81956, 82060, 82180, 102401]), (36432267317904, [83978, 98342])], [(12,0x0)]),
  (0, [(11944380476161, [81986, 82181, 82950, 98432, 98567, 102412]), (29291955367427, [86021, 114688]), (58998263529733, [81957, 82053, 82440, 98345])], [(12,0x0)]),
  (0, [(82068781936131, [82188, 82946, 98438, 114688]), (88209001630087, [82057, 82441]), (4272369032206, [81986, 83969]), (41372011336336, [98342, 98565]), (100470526095637, [81952])], [(11,0x0)]),
  (0, [(96874215375872, [98442]), (55746589039880, [106507]), (3718930280725, [98565]), (41969574359064, [102406])], [(4,0x0)]),
  (0, [(46781330639363, [98438, 98564, 106496]), (35575520461958, [102401]), (102944662491792, [98342])], [(5,0x0)]),
  (0, [(56434349392397, [98347, 98564]), (62556421610510, [106502]), (99667037294736, [102401])], [(4,0x0)]),
  (0, [(79783480515714, [98444, 106504]), (41255681664134, [102401]), (102944662491792, [98342])], [(4,0x0)]),
  (0, [(76605481948677, [98345, 98434, 106498]), (102944662491792, [102405]), (24195064797847, [98567])], [(5,0x0)]),
  (0, [(58673625869057, [98432, 98567, 102412]), (20496130780675, [106496]), (98004914279056, [98342])], [(5,0x0)]),
  (0, [(52880865469440, [98442]), (108701403720449, [98566]), (45784900840963, [106496]), (94215933045001, [98340]), (94148569469584, [102405])], [(5,0x0)]),
  (0, [(61676983555072, [98442]), (46884409847299, [106496]), (50168909664912, [98342]), (39104205114148, [98563])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2240 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2240)).mpr
    (third_of_reject (532, 2084, 2240) plans532_2084_2240 (by decide +kernel))

private def plans532_2240_2336 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(53756391086595, [49282, 70658, 74249, 81957, 81989, 82946, 98368, 114688]), (38878879287941, [49221, 49411, 73859, 82051, 82440, 98434]), (58284351587462, [74757, 98569]), (93299897116939, [82186])], [(35,0x102000000000001020000000040810201020408102040810200000)]),
  (24, [], []),
  (0, [(27230673066499, [70658, 73769, 73862, 74249, 81989, 82946, 98368, 98438, 106496]), (64888395926149, [82051, 82440, 98571]), (12819283743248, [74754, 82187])], [(32,0x810000000000408000000000204081008102040810204081)]),
  (0, [(71090839857667, [70658, 73768, 73862, 74249, 82946, 98432, 98564]), (47296205707909, [81960, 82051, 82187, 82440, 98338, 106498]), (72363030391049, [74757])], [(32,0x810000000000408000000000204081008102040810204081)]),
  (24, [], []),
  (24, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (0, [(18331534371331, [73769, 74249, 98368, 106496, 114688]), (49485551323527, [82441, 98343]), (48450061865616, [81995]), (82488078173078, [81958])], [(16,0xc18000020030600000800c00)]),
  (0, [(79904185526787, [82946, 98368, 98438, 114688]), (23091377513606, [82180, 82436, 98569]), (98412912721159, [81993, 82057])], [(11,0x102000000000)]),
  (24, [], []),
  (0, [(79904185526787, [82946, 83979, 86021, 98347, 98368, 114688]), (58275744359558, [81954]), (39963206488720, [81995])], [(12,0x60c0000000003060000)]),
  (0, [(5681727610886, [81954, 82436, 83972, 86020, 98345, 98377]), (45974751324425, [114695]), (63506553621386, [81987])], [(12,0x60c0000000003060000)]),
  (4, [], []),
  (4, [], []),
  (0, [(44702562894339, [98432]), (89954812731657, [98379, 98567, 106498])], [(4,0x0)]),
  (0, [(44719813429763, [98438, 106496]), (40696460510342, [98341, 98569])], [(4,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(111454807859468, [98339, 106502]), (13250998690318, [98371])], [(5,0x3060000)]),
  (0, [(18331534371331, [98368, 106496]), (80821901085959, [98341])], [(5,0x3060000)]),
  (4, [], []),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2336 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2336)).mpr
    (third_of_reject (532, 2240, 2336) plans532_2240_2336 (by decide +kernel))

private def plans2060_2576_4416 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(77078029937795, [81993, 82050, 114688]), (35848705422341, [82184, 82442]), (88153073950985, [98823])], [(8,0x100040000000)]),
  (0, [(44533235192832, [81963, 82055, 82183, 98826, 114695]), (670774211205, [82442, 98338])], [(9,0x8000040000000)]),
  (0, [(59485843893379, [81993, 114688]), (53960330883349, [81952, 82432, 98339, 98817]), (48655951041564, [82186])], [(9,0x8000040000000)]),
  (0, [(94670215982211, [81993, 82050, 83973, 98347, 100352, 114688]), (80348609949973, [81952, 82182])], [(8,0x0)]),
  (4, [], []),
  (0, [(1183772879125, [98817])], [(2,0x200)]),
  (0, [(50700521835011, [98817]), (21151389064456, [98337])], [(3,0x10000)]),
  (0, [(21138504170760, [98337]), (1183772750101, [98817])], [(3,0x10000)]),
  (0, [(53959928230165, [98340, 98817])], [(3,0x10000)]),
  (0, [(71033706657285, [98338, 100354])], [(2,0x0)]),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4416 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4416)).mpr
    (third_of_reject (2060, 2576, 4416) plans2060_2576_4416 (by decide +kernel))

private def plans2060_4164_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(4573220701440, [98562]), (13409434741891, [100352, 102402]), (73196253009929, [98823])], [(4,0x0)]),
  (0, [(13369313690880, [98819]), (90413529793666, [100363]), (38011880921353, [102410])], [(3,0x0)]),
  (0, [(11623601854729, [98569, 102410]), (107493061239052, [100356])], [(3,0x0)]),
  (0, [(6787575157892, [98569, 98822]), (99584506910985, [102410])], [(3,0x0)]),
  (0, [(48799965260931, [98817, 100352]), (13198452071060, [98563])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4610)).mpr
    (third_of_reject (2060, 4164, 4610) plans2060_4164_4610 (by decide +kernel))

private def plans2060_4416_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (0, [(72407461803013, [98337, 98820])], [(3,0x10000)]),
  (0, [(55946790841475, [98347, 100352]), (11554841471241, [98569])], [(3,0x0)]),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4616)).mpr
    (third_of_reject (2060, 4416, 4616) plans2060_4416_4616 (by decide +kernel))

private def plans2060_4416_4624 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [(53064913618050, [100363]), (67292893547926, [98341])], [(2,0x0)]),
  (4, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_4624 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 4624)).mpr
    (third_of_reject (2060, 4416, 4624) plans2060_4416_4624 (by decide +kernel))

private theorem checkedGroup1 : OutsideLastPlanGroup1_4.H1 := by
  intro key hk
  rw [OutsideLastPlanGroup1_4.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2240
  · exact checked532_2240_2336
  · exact checked2060_2576_4416
  · exact checked2060_4164_4610
  · exact checked2060_4416_4616
  · exact checked2060_4416_4624

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_4

private def plans532_2084_2320 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(59615105653760, [49280, 50179, 66307, 66635, 67649, 67846, 69767, 74251, 74757, 77832, 81963, 83974, 98434, 100362, 114697]), (62208886725123, [51211, 66690, 69674, 69708, 70156, 70658, 73862, 75779, 81989, 82946]), (38659448506629, [66827, 82184, 82440]), (55913532687494, [66594, 99338]), (48057376316680, [82054, 86018]), (89267617980681, [68618])], [(35,0x10200000)]),
  (0, [(27024548178435, [66315, 66690, 67649, 67843, 69674, 69708, 69766, 70156, 70658, 73769, 74249, 77836, 82053, 82946, 83973, 86021, 100352, 114688]), (73843817988357, [49191, 51204, 66827, 68614, 75782, 82184, 82440, 99332]), (20729160729734, [66594, 74757, 81954]), (54152369056009, [98340]), (2316383655179, [66635]), (79599652953102, [50178, 81986])], [(35,0x10200000)]),
  (0, [(21132198681600, [49280, 51204, 66307, 66635, 67649, 67851, 69767, 74251, 75782, 77832, 81963, 83974, 98336, 98442, 100362, 114697]), (27024547129859, [66690, 69674, 69708, 70156, 70658, 73769, 73862, 82946, 86021]), (20729160598662, [49185, 66597, 66827, 68613, 82436]), (80471928645897, [82056]), (10598999018378, [82182]), (44820694078353, [81987])], [(35,0x10200000)]),
  (0, [(45321504821632, [49190, 49280, 50179, 66635, 67649, 67846, 69767, 73768, 73864, 74248, 74763, 81963, 83974, 98336, 98442, 114697]), (79564353972993, [66307, 66602, 66698, 69673, 69700, 70147, 77828, 81986, 82182, 82950, 99338]), (106189091777027, [68610, 70658, 86021]), (91433856549125, [66827, 82440]), (108688748774534, [82060])], [(35,0x10200000)]),
  (0, [(27024514636291, [66315, 66690, 67649, 67843, 69674, 69708, 69766, 70156, 70658, 73769, 73862, 74249, 75779, 77833, 81989, 82946, 100352, 106496]), (65047324920069, [66827, 82051, 82184, 82440, 83974, 98435, 99332]), (3999601793800, [66593, 86018]), (84869975157001, [68618, 74757]), (88361386224654, [66626])], [(32,0x81)]),
  (0, [(57290588922880, [66308, 66635, 67649, 67851, 69703, 69771, 70151, 74251, 74757, 81963, 86023, 98336, 100362]), (15792671009537, [66602, 66698, 68618, 70666, 75777, 77828, 81986, 82182, 82950, 83980, 99338]), (18297174632579, [69674, 73769, 73862, 106496]), (6391719336708, [82440]), (3475076333829, [66820])], [(32,0x81)]),
  (0, [(15792672385793, [66307, 66602, 66698, 67650, 67851, 68613, 69700, 69760, 70147, 70666, 74241, 74764, 75777, 77828, 81986, 82182, 83980, 86020, 100357]), (20724865762438, [66827, 73856, 81956, 82436, 106496]), (58550415567113, [66635, 69664, 82056, 98340, 98439]), (80615965864213, [73769])], [(32,0x81)]),
  (0, [(9195601406721, [66307, 66602, 66698, 67650, 67851, 68618, 69676, 69700, 69764, 70147, 70666, 73857, 74243, 74764, 77828, 81964, 81986, 82182, 82444, 82950, 86028, 98348, 99338]), (29862950224133, [66827, 73765, 75782, 106506]), (20346440262790, [82060, 98444]), (105953572283406, [66626])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(97393292356099, [69708, 70658, 73769, 73862, 75779, 82946, 83973, 86021, 100352, 106496, 114688]), (100232096923909, [74764, 98435, 99332]), (55549265718406, [81956, 81988, 82059, 98338]), (18417382626193, [77833])], [(26,0x3200c990a64c99)]),
  (0, [(94957511158529, [69700, 69760, 70147, 74241, 75777, 77828, 81986, 82182, 83980, 106505, 114694]), (20724865762438, [73856, 82436, 98442]), (12873004227848, [82054, 86018, 100352])], [(19,0xe85)]),
  (0, [(100159462181888, [69767, 70151, 74241, 77832, 82177, 86021, 98336, 98433, 100357, 114697]), (18292846104067, [67843, 69674, 73768, 75779, 81957, 82049, 106496]), (99079849350411, [73857, 83972]), (79245597612056, [82440])], [(20,0x0)]),
  (0, [(18227918481923, [69670, 69708, 70156, 73766, 74249, 75779, 77830, 82180, 82438, 83973, 86021, 100352]), (38659848519941, [81987, 106499, 114691]), (91093609940102, [81954, 98338])], [(19,0xe85)]),
  (0, [(100232097054981, [67658, 69697, 73764, 73861, 75782, 82440, 83972, 98435, 106506]), (99889702962310, [69770, 70154, 74240, 81954, 81988, 98338]), (44209080573192, [69668, 86018, 114696]), (22909864784149, [77835, 82048, 100356])], [(21,0x0)]),
  (0, [(9432362134019, [70658, 73769, 73859, 74249, 81955, 82946, 86021, 98435, 106496, 114688]), (32787833405700, [77826, 82181, 82440, 98342]), (91436004032773, [74758, 99332]), (58550011875593, [82056])], [(20,0x14285)]),
  (0, [(103740716428033, [70666, 73857, 74243, 74762, 81986, 82950, 99333, 114694]), (27024548178435, [73769, 86021, 106496]), (99889702962310, [81954, 82436, 98338]), (48057331424520, [98432]), (110708473243913, [82056]), (94917176279437, [77826])], [(21,0x3a74e9d)]),
  (0, [(56178997175296, [69703, 69771, 70151, 74251, 77832, 81963, 86021, 98336, 98434, 114697]), (27024550799875, [69674, 73769, 73862, 82050, 106496]), (56251631943941, [82184, 82440]), (73501424953350, [81988])], [(18,0x0)]),
  (0, [(88597199333891, [73862, 74249, 75779, 82188, 82946, 83973, 100352, 106496, 114688]), (35412964482312, [74754, 98435]), (5704734253321, [81994, 82056, 82442, 99335])], [(15,0x0)]),
  (0, [(106178614397443, [73768, 73862, 74249, 74753, 75785, 81957, 82049, 82946, 100352, 106496, 114688]), (12236849031429, [82184, 82440, 83974, 98435]), (64705330873478, [98338, 99329])], [(17,0x0)]),
  (0, [(106188848704003, [73766, 74249, 75779, 82180, 82438, 82946, 83973, 100352]), (108685795984518, [74757, 81953, 81988, 98338, 99329, 106496]), (92607055450887, [114692])], [(15,0x0)]),
  (0, [(106189385378307, [73769, 73862, 75779, 82946, 83973, 98347, 100352, 106496, 114688]), (12215376752133, [74764, 81960, 99332]), (88215292582664, [98435]), (5705137957129, [82056, 82178]), (105953572283406, [81986])], [(16,0x0)]),
  (0, [(18228455156227, [73769, 73862, 74249, 75779, 82188, 83973, 100352, 106496, 114688]), (12271169454341, [82440, 98435]), (90715669406854, [81953, 98338]), (5155340200201, [82056]), (105987873365006, [81986])], [(15,0x0)]),
  (0, [(73771720615168, [82048, 83974, 86023, 98434, 114697]), (14681578013826, [81992, 82185, 82436, 99340]), (79801106311683, [82946, 100352])], [(11,0x0)]),
  (0, [(6977519168257, [81990, 82182, 82950, 83980, 99338, 114689]), (53412827245059, [86021, 100352]), (47455941542149, [82440]), (3132679718022, [81954, 98338])], [(11,0x0)]),
  (0, [(33365529799425, [81986, 82182, 82950, 83980, 99338, 114689]), (79801106311683, [86021, 98347, 100352]), (103154430067076, [81964, 82056, 98440])], [(12,0x0)]),
  (0, [(100159462286336, [86021, 98336, 98434, 100357, 114696]), (94938180954881, [81986, 82182, 83980]), (47113144829062, [81954, 82436]), (49685603068169, [82056])], [(11,0x0)]),
  (0, [(27024489458179, [81993, 82946, 86021, 98441, 114688]), (56249484460293, [81957, 82053, 82184, 82440, 99332]), (73501423895686, [98338])], [(11,0x0)]),
  (0, [(38863087938305, [81986, 82950, 83980, 98348, 98444, 99338, 114689]), (79801131477507, [82188, 100352]), (47455580864773, [82049, 82440]), (89840937344264, [81958])], [(12,0x0)]),
  (0, [(100159865463808, [98434, 100362]), (59773146934401, [99338, 106505])], [(4,0x0)]),
  (0, [(44616700660227, [100352, 106496]), (73843817994501, [98435, 99332]), (38325641610374, [98338])], [(5,0x0)]),
  (0, [(29863760675077, [99332, 106506]), (108685661766790, [98338]), (56853469338888, [100352])], [(4,0x0)]),
  (0, [(35820109146627, [98432, 99333, 100352]), (73843817988357, [106506]), (38317051806854, [98338])], [(5,0x0)]),
  (0, [(59773136088321, [99338]), (73843817988357, [98435, 106506]), (38317051806342, [98338, 100361])], [(5,0x0)]),
  (0, [(59773137496833, [98346, 98442, 100362]), (18228455156227, [106496])], [(4,0x0)]),
  (0, [(56179400352768, [98336, 98434]), (59773138546177, [99333]), (44616734222851, [106496])], [(4,0x0)]),
  (0, [(64974956504064, [98336, 98434, 100362, 106505]), (35568281126022, [99329])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2320 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2320)).mpr
    (third_of_reject (532, 2084, 2320) plans532_2084_2320 (by decide +kernel))

private def plans532_2240_2816 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(55401742736384, [73760, 74251, 74757, 81995, 82443, 82955, 98442, 98826]), (32625118423555, [70156, 70658, 73862, 75779, 86021, 98368]), (64888453073541, [82051, 83974, 98571]), (90972726402062, [82177])], [(32,0x2850a1408102040810204081)]),
  (0, [(54976540974080, [74251, 74757, 75782, 81963, 98442, 98826]), (47296264428165, [73769, 73859, 82051, 82187, 82440, 83974, 98338, 98571]), (48385536314631, [70660, 82953, 86025]), (31131344349449, [70144])], [(32,0x2850a1408102040810204081)]),
  (24, [], []),
  (24, [], []),
  (0, [(50586432734342, [70657, 74240, 74757, 75784, 81956, 83976, 98377]), (1808763472263, [70152, 73767, 82953, 86025, 98343]), (939457647248, [81995])], [(32,0x3060000000001830000000000c0000002850a1408102040810204081)]),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(103543618415107, [82946, 98368, 114688]), (110214179841038, [81986, 83969, 98345]), (105933904155280, [74754]), (79731869420438, [81958])], [(15,0xc18000000030600000a00285)]),
  (0, [(24378781215235, [73769, 74249, 75779, 98368, 114688]), (15402060645510, [81956, 82436, 98341, 98826]), (5636150044937, [83978]), (110214179841038, [81986])], [(16,0xc18000000030600000000c00)]),
  (0, [(2218666763398, [82060, 82180, 82436, 83972, 98373, 98437, 98562]), (99512415960327, [81993, 82953, 86025, 98823, 114692])], [(12,0x0)]),
  (24, [], []),
  (0, [(2218661708934, [81956, 81988, 83972, 98341, 98373]), (61975348387080, [82954, 86018, 114694])], [(12,0x60c0000000003060000)]),
  (0, [(99141689678848, [83974, 86021, 98826, 114696]), (2390499172358, [82436, 98345]), (62407041993610, [81987]), (17973029507728, [81956, 98372])], [(13,0x60c0000000003060000)]),
  (0, [(27677316098563, [81993, 82946, 86021, 98368, 114688]), (93117534061189, [81958, 82438, 98338]), (70942144072598, [98822])], [(13,0x60c0000000003060000)]),
  (0, [(41790339712134, [98373, 98562]), (66026755234830, [98435]), (53349958028182, [98827])], [(4,0x0)]),
  (0, [(41794634679430, [98341, 98569]), (97137866707600, [98433, 98824])], [(4,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(41790339744390, [98342, 98373])], [(4,0x3060000)]),
  (0, [(81921437879559, [98343, 98380, 98828])], [(5,0x3060000)]),
  (0, [(56222350023680, [98826]), (41790348133510, [98341, 98373])], [(5,0x3060000)]),
  (0, [(50767060281859, [98368]), (41790348133510, [98341]), (53181664676108, [98826])], [(5,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2816 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2816)).mpr
    (third_of_reject (532, 2240, 2816) plans532_2240_2816 (by decide +kernel))

private def plans532_2084_4354 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(35564553054977, [81986, 82950, 83980, 98567, 99338, 114689]), (57879526125059, [82188, 100352]), (24568861463686, [82436])], [(9,0x0)]),
  (0, [(27318215846657, [81986, 82948, 83980, 98567, 99338]), (93063898213891, [82188, 100352, 114688]), (35391548203273, [82056, 98437])], [(10,0x0)]),
  (0, [(111430857992321, [81986, 82054, 83974, 98567, 114689]), (99177548225800, [82177, 82439, 98433]), (44188044927241, [100356])], [(9,0x0)]),
  (0, [(14143412120321, [81986, 82181, 82948, 98567, 99333]), (31490978622979, [114688]), (55699697713413, [82049, 82440]), (44187616059657, [98436])], [(9,0x0)]),
  (0, [(66637645612032, [98433, 98560, 100362, 106496]), (58123879846017, [99338])], [(5,0x0)]),
  (0, [(5064994456576, [98562, 100362, 106503]), (53176068974721, [99338])], [(4,0x0)]),
  (0, [(63339110695936, [98442, 100362, 106496]), (111205840072195, [99333])], [(4,0x0)]),
  (0, [(66637645612032, [98442, 98560, 99332, 100362, 106496])], [(5,0x0)]),
  (0, [(58673625869057, [98567, 106505]), (23244909850115, [100352]), (90381966908680, [98433])], [(4,0x0)]),
  (0, [(57841552589824, [98442, 98560, 106496]), (58123879493121, [99333])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4354 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4354)).mpr
    (third_of_reject (532, 2084, 4354) plans532_2084_4354 (by decide +kernel))

private def plans532_2240_4610 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(49117859940867, [98438, 98817]), (15519917350020, [98569]), (36285533858950, [102401])], [(4,0x0)]),
  (0, [(85218799991559, [98380, 98823, 102410]), (4110636672014, [98561])], [(4,0x0)]),
  (0, [(40321165666819, [98368, 98432]), (36285332497542, [102401]), (71160056322583, [98821])], [(4,0x0)]),
  (0, [(77092568505476, [98373, 98569]), (36285533866630, [98441, 102401])], [(4,0x0)]),
  (0, [(22729513773571, [98368, 98438]), (6725032281220, [98569, 98822]), (23091394286726, [102401])], [(5,0x0)]),
  (0, [(52928110009344, [98442, 98826]), (49049075984899, [98368]), (103480847572100, [98569]), (12906729694222, [102412])], [(5,0x0)]),
  (0, [(49117792840195, [98368, 98438]), (33112103394436, [98569, 98822])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4610 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4610)).mpr
    (third_of_reject (532, 2240, 4610) plans532_2240_4610 (by decide +kernel))

private def plans2060_4176_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (0, [(55843711626371, [98347, 100352, 102402])], [(3,0x0)]),
  (0, [(53691739319809, [98823, 102412]), (41414667416581, [98338])], [(3,0x0)]),
  (0, [(47597374418051, [100352]), (32798033909764, [98342, 98822])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4616)).mpr
    (third_of_reject (2060, 4176, 4616) plans2060_4176_4616 (by decide +kernel))

private def plans532_2084_4240 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (29, [], []),
  (0, [], []),
  (29, [], []),
  (0, [], []),
  (29, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4240 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4240)).mpr
    (third_of_reject (532, 2084, 4240) plans532_2084_4240 (by decide +kernel))

private def plans532_2084_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5128)).mpr
    (third_of_reject (532, 2084, 5128) plans532_2084_5128 (by decide +kernel))

private def plans532_2084_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6146)).mpr
    (third_of_reject (532, 2084, 6146) plans532_2084_6146 (by decide +kernel))

private def plans532_2084_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6656)).mpr
    (third_of_reject (532, 2084, 6656) plans532_2084_6656 (by decide +kernel))

private def plans532_2240_2568 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2568 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2568)).mpr
    (third_of_reject (532, 2240, 2568) plans532_2240_2568 (by decide +kernel))

private def plans532_2240_4144 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4144 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4144)).mpr
    (third_of_reject (532, 2240, 4144) plans532_2240_4144 (by decide +kernel))

private def plans532_2240_4240 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4240 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4240)).mpr
    (third_of_reject (532, 2240, 4240) plans532_2240_4240 (by decide +kernel))

private def plans532_2240_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4616)).mpr
    (third_of_reject (532, 2240, 4616) plans532_2240_4616 (by decide +kernel))

private def plans532_2240_5184 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5184 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5184)).mpr
    (third_of_reject (532, 2240, 5184) plans532_2240_5184 (by decide +kernel))

private def plans532_2240_6160 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6160 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6160)).mpr
    (third_of_reject (532, 2240, 6160) plans532_2240_6160 (by decide +kernel))

private def plans2060_2576_3200 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_3200 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 3200)).mpr
    (third_of_reject (2060, 2576, 3200) plans2060_2576_3200 (by decide +kernel))

private def plans2060_2576_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4360)).mpr
    (third_of_reject (2060, 2576, 4360) plans2060_2576_4360 (by decide +kernel))

private def plans2060_2576_5124 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5124 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5124)).mpr
    (third_of_reject (2060, 2576, 5124) plans2060_2576_5124 (by decide +kernel))

private def plans2060_2576_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5376)).mpr
    (third_of_reject (2060, 2576, 5376) plans2060_2576_5376 (by decide +kernel))

private def plans2060_2576_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 7168)).mpr
    (third_of_reject (2060, 2576, 7168) plans2060_2576_7168 (by decide +kernel))

private def plans2060_4116_4384 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4384 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4384)).mpr
    (third_of_reject (2060, 4116, 4384) plans2060_4116_4384 (by decide +kernel))

private def plans2060_4116_5184 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5184 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5184)).mpr
    (third_of_reject (2060, 4116, 5184) plans2060_4116_5184 (by decide +kernel))

private def plans2060_4116_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6272)).mpr
    (third_of_reject (2060, 4116, 6272) plans2060_4116_6272 (by decide +kernel))

private def plans2060_4164_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (61, [], []),
  (61, [], []),
  (61, [], []),
  (61, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (61, [], []),
  (61, [], []),
  (61, [], []),
  (61, [], []),
  (61, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 4360)).mpr
    (third_of_reject (2060, 4164, 4360) plans2060_4164_4360 (by decide +kernel))

private def plans2060_4164_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5152)).mpr
    (third_of_reject (2060, 4164, 5152) plans2060_4164_5152 (by decide +kernel))

private def plans2060_4164_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6272)).mpr
    (third_of_reject (2060, 4164, 6272) plans2060_4164_6272 (by decide +kernel))

private def plans2060_4176_4356 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4356 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4356)).mpr
    (third_of_reject (2060, 4176, 4356) plans2060_4176_4356 (by decide +kernel))

private def plans2060_4176_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5128)).mpr
    (third_of_reject (2060, 4176, 5128) plans2060_4176_5128 (by decide +kernel))

private def plans2060_4176_6272 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_6272 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 6272)).mpr
    (third_of_reject (2060, 4176, 6272) plans2060_4176_6272 (by decide +kernel))

private def plans2060_4416_5124 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5124 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5124)).mpr
    (third_of_reject (2060, 4416, 5124) plans2060_4416_5124 (by decide +kernel))

private def plans2060_4416_6160 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_6160 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6160)).mpr
    (third_of_reject (2060, 4416, 6160) plans2060_4416_6160 (by decide +kernel))

private theorem checkedGroup2 : OutsideLastPlanGroup1_4.H2 := by
  intro key hk
  rw [OutsideLastPlanGroup1_4.group2_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2320
  · exact checked532_2240_2816
  · exact checked532_2084_4354
  · exact checked532_2240_4610
  · exact checked2060_4176_4616
  · exact checked532_2084_4240
  · exact checked532_2084_5128
  · exact checked532_2084_6146
  · exact checked532_2084_6656
  · exact checked532_2240_2568
  · exact checked532_2240_4144
  · exact checked532_2240_4240
  · exact checked532_2240_4616
  · exact checked532_2240_5184
  · exact checked532_2240_6160
  · exact checked2060_2576_3200
  · exact checked2060_2576_4360
  · exact checked2060_2576_5124
  · exact checked2060_2576_5376
  · exact checked2060_2576_7168
  · exact checked2060_4116_4384
  · exact checked2060_4116_5184
  · exact checked2060_4116_6272
  · exact checked2060_4164_4360
  · exact checked2060_4164_5152
  · exact checked2060_4164_6272
  · exact checked2060_4176_4356
  · exact checked2060_4176_5128
  · exact checked2060_4176_6272
  · exact checked2060_4416_5124
  · exact checked2060_4416_6160

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_4

private def plans532_2084_2816 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(22939505140481, [66602, 66698, 67650, 67851, 69676, 69708, 69760, 70148, 73857, 74243, 74764, 75777, 81990, 82435, 82950, 83980, 86022, 98567, 99338]), (32522039208451, [66315, 70658, 73769, 100352]), (65060209821957, [66827, 69889, 82051]), (91535495964937, [68618, 82188, 98439]), (76533418530059, [66635])], [(32,0x81)]),
  (0, [(3540012637184, [66307, 66635, 67649, 67846, 69767, 69891, 70148, 74244, 74757, 81963, 83974, 98563, 100362]), (14143411956481, [66602, 66698, 69676, 69700, 75777, 81986, 82950, 86022, 98348, 99338]), (3487961224197, [66820, 70657, 73765, 73861, 82442]), (28984901567622, [82180]), (91535495964681, [68618])], [(32,0x81)]),
  (0, [(73908756814848, [66307, 66635, 67649, 67846, 69767, 69891, 70148, 74244, 74757, 81963, 81985, 83974, 98336, 98434, 100362]), (14684569545473, [66602, 68618, 69676, 69700, 73769, 73857, 75777, 82950, 86022]), (58452400029957, [66698, 66827, 82051, 82440, 99332]), (90557552723078, [70666])], [(32,0x81)]),
  (0, [(55217057637376, [66308, 66635, 67649, 67851, 69767, 69891, 74251, 74757, 75782, 81963, 82179, 98336, 98442, 98563, 100362]), (14143413332737, [66602, 66698, 68613, 69676, 69700, 70156, 81986, 83980, 86020]), (72587410941062, [70657, 73760, 73868, 82060, 82436]), (70566945685772, [66816])], [(32,0x81)]),
  (0, [(14143412120321, [66602, 66698, 67650, 67851, 69676, 69700, 69760, 70148, 73857, 74243, 74764, 81964, 81986, 82444, 82950, 86022, 98348, 98432, 98567, 99338]), (108149738767494, [66827, 70666, 75784, 82180]), (72815711898887, [69898, 73771, 82052]), (79316128389896, [66311]), (109127682009353, [68618]), (75433906902283, [66635])], [(32,0x81)]),
  (1, [], []),
  (1, [], []),
  (0, [(29928291703808, [81963, 83972, 98336, 98442, 99332, 100362, 114697]), (102138702080769, [81986, 82950, 86022]), (54995223323782, [82059])], [(24,0x193264c993264c990a64c99)]),
  (0, [(93308252105473, [69700, 69760, 69900, 70148, 74241, 75777, 81986, 83980, 86022, 98444, 98567]), (20188808545414, [73856, 82060, 82180, 82436]), (101544787829774, [100355]), (54295875324181, [114692])], [(19,0xe85)]),
  (0, [(100159596399616, [69767, 69891, 70148, 74241, 82177, 83974, 86021, 98336, 98433, 100357, 114697]), (100179402921227, [69676, 73760, 73857, 75777, 82050, 98562]), (54291043492117, [81952, 82432])], [(20,0x1d)]),
  (0, [(93342613940993, [69664, 69700, 69888, 70144, 74241, 75777, 81986, 83980, 86022, 98567, 100352]), (90557586244102, [73772, 81964, 82180, 82437, 98341]), (12370659059977, [114690])], [(19,0xe85)]),
  (0, [(99353645745286, [69770, 70154, 73770, 73856, 74240, 75784, 81956, 81988, 82060, 82436, 83972, 98341, 98437]), (12370659059977, [69664, 69706, 86026, 114690]), (19106671407381, [100356])], [(19,0x5)]),
  (0, [(56179131812864, [74757, 81963, 82177, 98336, 98433, 114697]), (49327784203009, [82950, 86022, 98567, 99338]), (72931006940294, [82060, 82436])], [(20,0xa142850a14285)]),
  (0, [(56316570770432, [74757, 81963, 82947, 98336, 98435, 114697]), (102641204800257, [81986, 86022, 99333]), (99353645745286, [82060, 82436])], [(19,0x3a74e9d3a74e9d)]),
  (0, [(56316570246144, [69767, 69891, 70148, 74244, 81963, 86021, 98336, 98442, 98563, 114697]), (72965401255942, [69669, 69701, 73770, 73868, 82060, 82180, 82436]), (54291576172821, [81986])], [(18,0x0)]),
  (0, [(110900437625985, [73860, 74241, 74753, 75777, 81986, 82054, 82948, 83974, 98567, 99338]), (94644446177795, [82188, 100352, 114688]), (4605222625545, [82442, 98436])], [(15,0x0)]),
  (0, [(64975224835072, [74241, 74757, 81963, 82177, 83974, 98336, 98433, 100362, 114697]), (40531691180801, [73857, 75777, 82950, 98567, 99338]), (10531873761795, [73769]), (12249733933317, [82440]), (92566152861961, [82048])], [(17,0x0)]),
  (0, [(65112663792640, [74244, 74754, 81963, 82434, 83974, 98336, 98562, 100362, 114697]), (5347319098113, [75777, 81986, 82948, 99338]), (108149738767494, [82180]), (73943309920521, [73770])], [(15,0x0)]),
  (0, [(29928291703808, [74244, 74757, 81963, 83974, 98336, 98442, 100362, 114697]), (12271166832901, [73765, 73861, 75786, 81995, 82440, 99332]), (44209057307912, [82054, 82954])], [(16,0x0)]),
  (0, [(38724384726016, [74757, 81963, 83974, 98336, 98442, 98563, 100362, 114697]), (40531691186945, [73857, 75777, 81986, 82950, 99338]), (103440539200003, [73769, 82188]), (3574565742857, [82058])], [(16,0x0)]),
  (0, [(93308182211329, [73857, 74243, 75777, 81986, 83980, 98340, 98567]), (24275702000131, [73769, 82188, 100352, 114688]), (90557552723078, [81953, 82060, 82436, 98437])], [(15,0x0)]),
  (0, [(3549005323264, [83974, 86023, 98442, 98563, 100362, 114696]), (85042576304897, [81986, 82950]), (5506454269062, [82060, 82436]), (88191681438344, [82182]), (48585687736585, [99335])], [(12,0x0)]),
  (0, [(5878007540481, [81990, 82950, 83980, 86022, 98345, 98567, 114689]), (2596622500998, [81956, 82180, 82436, 99338, 100364])], [(12,0x0)]),
  (0, [(38724384726016, [81963, 83974, 98336, 98442, 98563, 100362, 114696]), (32266018171649, [81986, 82950, 86022]), (2596622500998, [82060, 82180, 99338])], [(13,0x0)]),
  (0, [(100297035357184, [83974, 86021, 98336, 98442, 98563, 100357, 114696]), (111430855371521, [81986, 82442]), (46577087612038, [81956, 82060, 82180])], [(12,0x0)]),
  (0, [(54667353657728, [81963, 98336, 98442, 114696]), (14143412120321, [81986, 82181, 82950, 86022, 98567, 99333]), (91433856549125, [82053, 82438])], [(12,0x0)]),
  (0, [(100174897742848, [98442, 98560, 100362]), (58123879492737, [99338])], [(4,0x0)]),
  (0, [(58123877225217, [98348, 98567, 99338, 100354]), (37780994589830, [98437])], [(5,0x0)]),
  (0, [(5348124240641, [98348, 98566, 99338]), (74973296764937, [100354])], [(4,0x0)]),
  (0, [(37780994589830, [98341, 98437, 99338]), (13618217868302, [100355])], [(4,0x0)]),
  (0, [(58123843677441, [98348, 98567, 99338]), (74028543513221, [98434, 100354])], [(5,0x0)]),
  (0, [(58123878443777, [98346, 98442, 98567]), (13618219965454, [100355])], [(4,0x0)]),
  (0, [(56316570770432, [98336, 98442, 98563]), (110900435364609, [99333])], [(4,0x0)]),
  (0, [(65112395357184, [98336, 98442, 98563, 100362]), (58123877231361, [99338])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_2816 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 2816)).mpr
    (third_of_reject (532, 2084, 2816) plans532_2084_2816 (by decide +kernel))

private def plans532_2240_2562 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(38671898225155, [70156, 70668, 74249, 75779, 77833, 81960, 82946, 86021, 98432, 98560, 98827, 102412]), (59382525756550, [73856, 74757, 82060, 82436, 83976]), (38876628393224, [82182])], [(32,0x2850a1408102040810204081)]),
  (0, [(29695711806598, [70657, 73856, 74240, 74757, 75784, 81956, 82187, 82436, 83976, 98377, 98569, 102401]), (12396042133772, [82944, 86022]), (82135433824525, [70152, 77826, 98823]), (67244458322192, [81995])], [(32,0x2850a1408102040810204081)]),
  (0, [(73839627315715, [70156, 70668, 74249, 75779, 77833, 82946, 86021, 98432, 98827, 102412]), (20900424090758, [73856, 74757, 81956, 82060, 82436, 98377]), (101787555671435, [81986, 83972])], [(32,0x2850a1408102040810204081)]),
  (0, [(73856804465155, [70156, 70668, 74249, 75779, 77833, 82054, 82946, 86021, 98368, 102412]), (90177220512389, [73859, 81960, 83974, 98434, 98571]), (3442621106567, [74757]), (58114182845707, [82186]), (4229134160528, [81995])], [(32,0x2850a1408102040810204081)]),
  (0, [(21080246331907, [70156, 70668, 74249, 75779, 77833, 81960, 82954, 98368, 98827]), (108860549006470, [73856, 74757, 82436, 83976, 98569]), (20347587153159, [82052, 98436]), (74548066771982, [82177]), (13025227182736, [81995])], [(32,0x2850a1408102040810204081)]),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(109041176553987, [75779, 82946, 83979, 98368, 98571, 114688]), (110892083161355, [73857, 74752, 82186]), (109732472415246, [82055]), (28466167808664, [81956, 81988, 98443])], [(13,0x0)]),
  (0, [(109041176553987, [74249, 75778, 82050, 98368, 98827, 114688]), (15608219117574, [73866, 81956, 82186, 82436, 98441, 98569]), (109457598702606, [83975]), (20033206033047, [81988])], [(14,0x0)]),
  (0, [(59563153304067, [81993, 82946, 86021, 98368, 98827, 114688]), (3307432739974, [81956, 82436, 83980, 98569, 102401]), (100443088755976, [82182])], [(12,0x0)]),
  (0, [(30847837373058, [81961, 81992, 82057, 82185, 83977, 86022, 98434, 98564]), (82652897487363, [82946, 98368, 102412, 114688])], [(12,0x0)]),
  (0, [(2258132075652, [81964, 83979, 86019, 98371, 98435, 98563, 98822]), (47287897851014, [82060, 82186, 82436, 102401, 114692]), (39412161387031, [81996])], [(13,0x0)]),
  (0, [(29876070918659, [81993, 82180, 82954, 86021, 98368, 98441, 98827, 102412, 114688]), (73676176917638, [81956, 82060, 82436, 98569])], [(13,0x0)]),
  (0, [(72994373374976, [81963, 82055, 82183, 83974, 98439, 98567, 98826, 114695]), (82652897487363, [82946, 98368]), (63829709495428, [82440]), (55241955584143, [81985])], [(12,0x0)]),
  (0, [(47468393814531, [98368, 98827, 102412]), (38491804828806, [98444, 98562])], [(5,0x0)]),
  (0, [(47468525406723, [98817, 102412]), (37396588168326, [98444, 98569])], [(4,0x0)]),
  (0, [(108860549006470, [98377, 98569, 98820, 102401])], [(4,0x0)]),
  (0, [(38671898225155, [98368, 98432, 98827, 102412])], [(4,0x0)]),
  (0, [(38491804861062, [98377, 98441, 98569, 102401])], [(4,0x0)]),
  (0, [(21080246331907, [98368, 98827, 102412]), (41962020454950, [98440]), (32144210942511, [98565])], [(5,0x0)]),
  (0, [(47399808543235, [98368, 98827, 102412]), (38491871937670, [98444, 98569])], [(5,0x0)]),
  (0, [(47468525398531, [98368, 98444, 98827]), (38491871937670, [98569])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2562 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2562)).mpr
    (third_of_reject (532, 2240, 2562) plans532_2240_2562 (by decide +kernel))

private def plans532_2240_3328 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (0, [(106842153298435, [82954, 98344, 98368, 106496])], [(15,0xc1800002800a142850a14285)]),
  (0, [(106842153298435, [73769, 74249, 75778, 81960, 98344, 98368, 106496]), (110007992050702, [81986, 82433, 98826]), (90781530067600, [83979])], [(16,0xc18000000030600000000c00)]),
  (0, [(80453874231811, [82440, 82952, 83976, 98368, 98438, 98824]), (24190377469062, [82048, 82180, 98565]), (66233010086926, [81993])], [(10,0x0)]),
  (24, [], []),
  (0, [(80453874231811, [81960, 82954, 83979, 98344, 98368]), (4439843460110, [81986])], [(10,0xc1800000003060000)]),
  (0, [(100240932871168, [98820]), (182911180806, [82436, 83972, 98345, 98377]), (66027426276366, [81986]), (33003883529110, [81958])], [(11,0xc1800000003060000)]),
  (0, [(27677316098563, [81960, 81993, 82954, 98344, 98368]), (56077325058693, [82440]), (66027426276366, [98826])], [(11,0xc1800000003060000)]),
  (0, [(80453874231811, [81960, 82954, 98344, 98368]), (6616705041542, [81988, 82436, 83976]), (4661030020110, [98826])], [(12,0x60c0000000003060000)]),
  (0, [(71657649613315, [98368, 98438, 106496]), (66026721680398, [98563, 98826])], [(5,0x0)]),
  (0, [(45269502151171, [98344, 98438, 98817, 106496]), (3316201970309, [98571])], [(5,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(92621960241678, [98371, 106497]), (97687622521488, [98342])], [(5,0x3060000)]),
  (0, [(89249967254019, [98344, 98368, 106496]), (66026721633294, [98826])], [(6,0x3060000)]),
  (0, [(57326181684224, [98826]), (45200785287683, [98344, 98368, 106496])], [(6,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_3328 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 3328)).mpr
    (third_of_reject (532, 2240, 3328) plans532_2240_3328 (by decide +kernel))

private def plans532_2084_4616 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(949532240641, [98566, 99338, 102412]), (36663489369222, [100364])], [(4,0x0)]),
  (0, [(54256250721025, [98567, 99338, 100352, 102412]), (76073478443273, [98340])], [(5,0x0)]),
  (0, [(949532633857, [99338, 102412]), (42159705369734, [98336]), (54579531236234, [100360])], [(4,0x0)]),
  (0, [(949532240641, [98566, 99338, 102412]), (55680502869507, [98347, 100352])], [(5,0x0)]),
  (0, [(53157007534849, [98346, 98567, 100362, 102410])], [(4,0x0)]),
  (0, [(106502380464897, [98566, 99333]), (59039607692552, [102400]), (48577384218892, [98340])], [(4,0x0)]),
  (0, [(2579472329473, [98566, 99338]), (47434165661187, [100352]), (100271265422600, [98338])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4616 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4616)).mpr
    (third_of_reject (532, 2084, 4616) plans532_2084_4616 (by decide +kernel))

private def plans532_2240_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(48550861980163, [98432]), (38484551832710, [98377, 98562, 102401])], [(4,0x0)]),
  (0, [(49117792848387, [98347, 98438]), (35197559669894, [98569, 102401])], [(4,0x0)]),
  (24, [], []),
  (24, [], []),
  (0, [(22729513773571, [98347, 98368]), (61628708676622, [102412])], [(5,0x3060000)]),
  (0, [(54599848111617, [98370, 102412]), (45750541101571, [98347])], [(5,0x3060000)]),
  (0, [(49117792840195, [98347, 98368])], [(4,0x3060000)]),
  (0, [], []),
  (0, [], []),
  (24, [], []),
  (24, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4640)).mpr
    (third_of_reject (532, 2240, 4640) plans532_2240_4640 (by decide +kernel))

private def plans2060_4116_4416 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(71024551527680, [82048, 114697]), (41277228463109, [82437]), (105734883301641, [98823])], [(6,0x40010000)]),
  (0, [(44636314407936, [82434, 98336, 98826, 114696])], [(7,0x2000010002)]),
  (0, [(90203449994371, [83973, 98347, 100352, 114688])], [(6,0x102)]),
  (4, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [], []),
  (0, [], []),
  (4, [], []),
  (0, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4416 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4416)).mpr
    (third_of_reject (2060, 4116, 4416) plans2060_4116_4416 (by decide +kernel))

private theorem checkedGroup3 : OutsideLastPlanGroup1_4.H3 := by
  intro key hk
  rw [OutsideLastPlanGroup1_4.group3_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_2816
  · exact checked532_2240_2562
  · exact checked532_2240_3328
  · exact checked532_2084_4616
  · exact checked532_2240_4640
  · exact checked2060_4116_4416

end

section

/- Verify a small group of outside-star layouts. -/

open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OutsideLastPlanGroup1_4

private def plans532_2084_3074 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(98015525088001, [81990, 82950, 83980, 99338, 102412, 106497]), (98690842241539, [86021, 100352]), (62822548347656, [98437]), (94638466501136, [82049])], [(24,0xc993264c993264c990a64c99)]),
  (0, [(101259024143232, [69703, 69762, 69891, 70144, 73864, 74248, 82048, 86021, 98442, 100357]), (89116355633921, [75777, 77828, 81990, 82435, 83980, 98567, 102404, 106505]), (10046915746568, [82180])], [(21,0xe85)]),
  (0, [(64340796609666, [70147, 73761, 74243, 82050, 82186, 86022, 98444, 98572, 100363, 102410, 106504]), (19293539936771, [69674, 69772, 73862, 75779, 77833, 83973]), (75400857988365, [69898, 82437])], [(20,0x1d)]),
  (0, [(89116357731073, [69664, 69888, 70144, 74243, 75777, 77828, 81990, 82435, 83980, 98567, 100352, 102404]), (19516883053059, [69708, 73766, 86021]), (91998244702469, [106498]), (27638157253384, [82177])], [(19,0xe85)]),
  (0, [(100794337724677, [69700, 70145, 73764, 73859, 75782, 82051, 82440, 83972, 102401, 106498]), (45230343363336, [69668, 74247, 98433]), (68250187434512, [69765, 77828, 81995, 86021]), (24318614221077, [100356])], [(19,0x5)]),
  (0, [(19091206054657, [82181, 82435, 82950, 98567, 99333, 102404, 106497]), (10600593239555, [86021]), (31172925706500, [82058]), (91998244702469, [98432])], [(20,0x2850a142850a14285)]),
  (0, [(98243158288897, [81990, 82054, 82435, 82950, 99333, 102404, 106497]), (28322098063875, [86021]), (40807612126603, [98440])], [(19,0xe9d3a74e9d3a74e9d)]),
  (0, [(89459950232321, [69760, 70148, 73857, 74243, 77828, 81990, 82181, 82435, 98567, 102404, 106497]), (28312970832387, [69674, 69708, 73768, 82050, 86021, 98432]), (56813875235077, [69889])], [(18,0x0)]),
  (0, [(35893128768641, [74241, 74753, 75777, 81986, 82054, 82435, 83974, 98567, 99338, 106505]), (89885627230723, [73862, 82184, 82946, 98432, 100352])], [(15,0x0)]),
  (0, [(36683392101121, [73857, 74243, 74764, 75777, 82435, 82950, 83980, 98567, 99338, 106497]), (55536112178306, [73761, 82050, 82185, 98439, 100363])], [(15,0x0)]),
  (0, [(1499020010241, [74243, 74764, 75777, 81990, 82435, 82948, 83980, 98567, 99338, 106497]), (107477813275139, [73766, 100352]), (84196951016717, [82184])], [(13,0x0)]),
  (0, [(12820522600709, [73765, 73859, 75782, 81992, 82051, 82440, 83974, 99332, 100363, 106506]), (45231259523848, [74250, 74754, 82954]), (92993044038925, [98440])], [(14,0x0)]),
  (0, [(36683392099073, [73763, 73857, 74764, 75777, 81990, 82950, 83980, 98567, 99338, 106497]), (107598067542531, [100352]), (12833390725381, [82051]), (75400857994509, [82186, 98439])], [(14,0x0)]),
  (0, [(89459891512065, [73857, 74243, 75777, 81990, 82435, 83980, 98436, 98567, 106497]), (107477808032259, [73768, 82050, 100352]), (111451130407950, [82177])], [(13,0x0)]),
  (0, [(101272396104960, [82048, 83974, 86023, 98560]), (72293441186307, [81993, 82946, 98432, 100352]), (48017779591429, [82185, 82440, 99332, 102401])], [(12,0x0)]),
  (0, [(10295113032449, [81990, 82435, 82950, 83980, 98567, 99338, 100352, 102404]), (54701255141891, [86021]), (58674572274702, [82177])], [(10,0x0)]),
  (0, [(27627453491969, [81990, 82049, 82950, 83969, 98433, 98567, 99338, 100353, 102412]), (29162868020354, [82185, 86022])], [(11,0x0)]),
  (0, [(89200104647425, [81990, 82049, 82435, 83969, 98433, 98567, 100353, 102412]), (100755948706568, [82177]), (748494192908, [86022])], [(10,0x0)]),
  (0, [(10295113032449, [81990, 82181, 82435, 82950, 98567, 99333, 102404]), (28192443739651, [86021, 98441]), (56813872613637, [82051])], [(10,0x0)]),
  (0, [(36423546514177, [81990, 82049, 82435, 82950, 83969, 98433, 98567, 99338, 100353]), (81113151711747, [82188])], [(10,0x0)]),
  (0, [(103458400242688, [98433, 100362, 106504]), (54275578143489, [98567, 99338, 102404])], [(6,0x0)]),
  (0, [(30425593547013, [99332, 102401, 106498]), (54027380858120, [98563]), (73270155166602, [100361])], [(5,0x0)]),
  (0, [(79542966096514, [98444, 99340, 106504]), (37109605968387, [100352]), (54028605758216, [102405])], [(5,0x0)]),
  (0, [(27887299076865, [98566, 99338, 102404, 106497]), (79922172832009, [98439]), (88682983530764, [100356])], [(6,0x0)]),
  (0, [(53931981974273, [98442, 98567, 100362, 102404]), (58276332592057, [106498])], [(5,0x0)]),
  (0, [(107052136276737, [98566, 99333, 102404, 106497]), (56813872613637, [98440])], [(5,0x0)]),
  (0, [(45905162119683, [98432, 98564, 100352, 106508]), (50658001390096, [99339])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3074 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3074)).mpr
    (third_of_reject (532, 2084, 3074) plans532_2084_3074 (by decide +kernel))

private def plans532_2084_3136 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (0, [(106502381677313, [86020, 100357]), (57198534732934, [102401]), (91535764400393, [83980, 98340, 98439, 106503])], [(24,0x193264c993264c993264c990a64c99)]),
  (0, [(88910195632897, [69700, 69760, 74241, 75777, 77828, 81986, 83980, 86020, 98567, 100357, 102412, 106505]), (76108361964055, [69892, 70144, 82055, 82183, 82434, 98437]), (98260734545180, [73864])], [(21,0xe85)]),
  (0, [(101258973809664, [69767, 69891, 70151, 74241, 77832, 82177, 86021, 98336, 98433, 100357]), (88889255564033, [73858, 75777, 82048, 83970, 98567, 102412]), (67639331511426, [73761, 106504]), (100331857422601, [69664, 82433]), (81998671648792, [81954])], [(22,0x1d)]),
  (0, [(88910195632897, [69664, 69700, 69888, 70144, 74241, 75777, 77828, 81986, 83980, 86020, 98567, 100352, 102412]), (15669461756169, [98340, 106503]), (67505025047566, [82177]), (4622879884182, [81958]), (97895367586077, [73772, 82444])], [(21,0xe85)]),
  (0, [(39792219521942, [69763, 70153, 73862, 74250, 75779, 81958, 81987, 82048, 98347, 98443, 100355, 102411, 106499]), (96970183040163, [73760, 77825, 83978, 86021]), (88032473080612, [69704, 82433]), (110067705809860, [69674])], [(21,0x5)]),
  (0, [(18541451455233, [86020, 98567, 102412]), (31722681516292, [82440, 98342, 106502]), (56350988620041, [98439])], [(20,0x50a142850a142850a14285)]),
  (0, [(97693403753217, [86020, 102412]), (48402441710726, [82436]), (109127925278985, [98340, 98439, 106503])], [(19,0x1d3a74e9d3a74e9d3a74e9d)]),
  (0, [(44929730521857, [69674, 69700, 69760, 74241, 77828, 81986, 82442, 86020, 98346, 98442, 98567, 102410]), (30941490720259, [73769, 73862, 82050, 106496]), (91535739234569, [70144, 82188]), (96987426329763, [69889]), (105624658594596, [81954])], [(20,0x0)]),
  (0, [(80114111359105, [73860, 74243, 74764, 81986, 82052, 82438, 83974, 98567, 100357]), (3574430474505, [75781, 82180, 98436]), (47878425156506, [106496])], [(13,0x0)]),
  (0, [(36133637493505, [73858, 74241, 74764, 75777, 83970, 98567, 100354]), (58834647080066, [73761, 82185, 98337, 98439, 106504]), (3595905325321, [81962, 82056, 82442])], [(15,0x0)]),
  (0, [(949265410817, [74241, 74764, 75777, 81986, 83980, 98340, 98567, 100357]), (19095897346844, [73761, 81957, 82186]), (27526581563677, [82444]), (9026508166307, [106498])], [(13,0x0)]),
  (0, [(18752005320989, [73859, 74757, 75779, 81957, 81987, 82051, 83971, 98346, 98435, 100355, 106499]), (39185733196958, [74251]), (9009252818083, [73760]), (83065340569007, [82442])], [(14,0x0)]),
  (0, [(3574834178313, [74757, 75781, 81961, 82056, 82188, 98340, 98439, 98567, 106503]), (29397921980440, [73868, 81988, 83969, 100353]), (13813741067301, [73764])], [(14,0x0)]),
  (0, [(89116295342849, [73860, 74243, 75777, 81988, 82052, 83980, 98340, 98567, 100357]), (108028100717059, [73769, 98432]), (3574792235273, [82188, 82433, 106503]), (45484118742044, [81958])], [(15,0x0)]),
  (0, [(47554895585545, [81994, 82056, 82180, 82442, 98436, 98567, 100356, 102410]), (30958891507980, [86022]), (65855086517262, [83973])], [(10,0x0)]),
  (0, [(9745358793473, [81986, 83980, 86020, 98567, 100352, 102412]), (91535360708873, [82188, 98340]), (57403736064918, [82432]), (80303181639965, [81964])], [(10,0x0)]),
  (0, [(98544823442432, [83972, 86023, 98336, 98442, 98568, 100362, 102408]), (27318217419521, [81986]), (32461402922114, [82185]), (57552864488582, [81956, 82060])], [(11,0x0)]),
  (0, [(88890868574977, [81986, 83980, 86020, 98567, 100357, 102412]), (48756776184966, [81956, 82060, 82180, 82436, 98336, 98432])], [(12,0x0)]),
  (0, [(9745358433025, [81986, 82181, 86020, 98567, 102412]), (47555274123529, [82056, 98340, 98439]), (74995922109334, [81958]), (21751964416155, [82440])], [(10,0x0)]),
  (0, [(36114310441729, [81986, 83980, 98567, 100357]), (3596040579337, [81962, 82058, 82188, 82442, 98340, 98437])], [(10,0x0)]),
  (0, [(53725831933057, [98567, 100357, 102412, 106505]), (72293441186307, [98432])], [(5,0x0)]),
  (0, [(18541451455233, [98566, 100357, 102412]), (90863033654024, [106505]), (91535360710921, [98340, 98439])], [(6,0x0)]),
  (0, [(94711337982728, [98563]), (21167020222473, [98340, 102410, 106503]), (12805748721936, [100363])], [(5,0x0)]),
  (0, [(38209117596163, [98432, 100352]), (39606348688518, [102401]), (109127950444809, [98340, 106498])], [(5,0x0)]),
  (0, [(53725823544577, [98567, 100357, 102412]), (91535360708873, [98340, 98439, 106498])], [(6,0x0)]),
  (0, [(55079888724992, [98336, 98442, 106504]), (106502381677313, [98566]), (59099768203529, [102410])], [(5,0x0)]),
  (0, [(36133637499649, [98566, 100357]), (57347841663244, [98436]), (27526623506717, [98346]), (61657640141486, [106506])], [(5,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_3136 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 3136)).mpr
    (third_of_reject (532, 2084, 3136) plans532_2084_3136 (by decide +kernel))

private def plans532_2084_4176 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (0, [(93308240931585, [73857, 74243, 75777, 81986, 83980]), (757334778121, [82056, 98436, 100356, 106503, 114695]), (47990556462480, [82444])], [(11,0x0)]),
  (0, [(14998513002757, [73764, 73856, 74245, 75781, 81960, 82440, 83972, 106498, 114688]), (9024743987465, [82056, 98340, 98439]), (42211962641422, [100355])], [(13,0x0)]),
  (0, [(42211962641422, [74240, 75782, 81986, 100355, 106502]), (26598079988630, [73769, 81958, 83976, 98347, 114695]), (98968263168535, [82434])], [(11,0x0)]),
  (0, [(97496205497861, [73764, 73861, 75782, 81960, 83972, 98434, 100354, 106498]), (106885015189781, [82048, 98340, 114692]), (35965076308886, [81987])], [(12,0x0)]),
  (0, [(93288913513217, [81986, 83980, 86027, 102412, 114689]), (40286802783747, [82050, 98432, 100352]), (94387849827462, [82436])], [(9,0x0)]),
  (0, [(5878015896321, [81990, 83980, 86027, 102412, 114689]), (40286802783747, [82438, 100352]), (111978693733510, [81956, 98336])], [(9,0x0)]),
  (0, [(32266026527489, [81986, 83980, 86027, 102412, 114689]), (93063360916995, [81956, 82050, 98347, 98432, 100352])], [(10,0x0)]),
  (0, [(73771191505664, [81963, 86021, 98336, 98442, 114697]), (55699728646405, [81995, 82440]), (76794321644678, [82060, 102405])], [(9,0x0)]),
  (0, [(41062119549697, [81986, 83980, 114689]), (2977565288713, [81962, 82058, 82433, 98337, 98439]), (7021148101646, [100355])], [(9,0x0)]),
  (0, [(58123879492737, [98442, 102412]), (88717862445321, [100356, 106498])], [(4,0x0)]),
  (0, [(41622834414726, [98442, 102405, 106496]), (88717862459657, [98340]), (96956030058764, [100356])], [(5,0x0)]),
  (0, [(12792898390288, [98342]), (27906656743701, [100356]), (61803524031894, [102411, 106499])], [(4,0x0)]),
  (0, [(76605481948677, [98434, 100354, 106498]), (88158997512460, [98340, 102402])], [(5,0x0)]),
  (0, [(45784897695235, [102402, 106496]), (44179337707788, [98340, 98436])], [(4,0x0)]),
  (0, [(20563003710728, [98433]), (52975564947724, [98340, 100356]), (63783891079703, [106498])], [(4,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_4176 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 4176)).mpr
    (third_of_reject (532, 2084, 4176) plans532_2084_4176 (by decide +kernel))

private def plans2060_2576_4144 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (33, [], []),
  (49, [], []),
  (49, [], []),
  (4, [], []),
  (49, [], []),
  (37, [], []),
  (49, [], []),
  (49, [], []),
  (49, [], []),
  (0, [(72679983426691, [81993, 83973, 86021, 100352, 102409, 114688]), (93100876275977, [99335])], [(9,0xcd980)]),
  (0, [(98959153538048, [83974, 100362, 102407, 114696]), (41360578710659, [81957]), (6333374411781, [86028, 98338]), (92035693944072, [99329])], [(10,0xcd980)]),
  (49, [], []),
  (0, [(111715002364933, [98338, 100354, 114696]), (96928868184210, [102408])], [(9,0x3162c58b1)]),
  (0, [(41343633599619, [81955, 81993, 86021, 102409, 114688]), (58938444231685, [98338]), (64705916022159, [99336])], [(9,0x66cc000)]),
  (0, [(81476076448899, [83973, 98347, 99340, 100352, 114688]), (5129343904009, [81962]), (26560124006546, [81989])], [(9,0x66cc000)]),
  (0, [(46291704374403, [100352, 102412]), (75369747650564, [99328])], [(3,0x0)]),
  (0, [(46291737906307, [98347, 100352, 102412]), (75378337585156, [99328])], [(4,0x0)]),
  (51, [], []),
  (0, [(19903425293443, [98347, 100352, 102412])], [(3,0x0)]),
  (0, [(46291704360067, [98347, 102412]), (12728242188565, [99328])], [(3,0x0)]),
  (0, [(46291704360067, [98347, 99340, 100352])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4144 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4144)).mpr
    (third_of_reject (2060, 2576, 4144) plans2060_2576_4144 (by decide +kernel))

private def plans2060_2576_4672 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [(106533495576580, [98822]), (91030031999241, [100356]), (2833040320789, [102409])], [(3,0x0)]),
  (0, [(44653207882243, [100352, 102402]), (18162298969102, [98827]), (63311458864022, [98341])], [(4,0x0)]),
  (0, [(59036783885576, [98337, 98823]), (73435698472969, [100354, 102410])], [(4,0x0)]),
  (0, [(91027884517641, [98337]), (84664774254616, [98827, 100356, 102403])], [(4,0x0)]),
  (0, [(50692736300037, [98338, 100354, 102410])], [(3,0x0)]),
  (0, [(38597479248901, [98338]), (5566701547028, [98823]), (72107015015318, [102411])], [(3,0x0)]),
  (0, [(50689750871171, [100352]), (44161201383689, [98337, 98825])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4672 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4672)).mpr
    (third_of_reject (2060, 2576, 4672) plans2060_2576_4672 (by decide +kernel))

private def plans2060_4116_4640 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (0, [(27078848879616, [98336, 100357]), (23133240700035, [102409])], [(3,0x0)]),
  (0, [(53467178701312, [98336]), (61611530378254, [99339])], [(3,0x18000)]),
  (0, [(62262684654592, [98336, 100362]), (74338932436996, [99328])], [(3,0x0)]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4640 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4640)).mpr
    (third_of_reject (2060, 4116, 4640) plans2060_4116_4640 (by decide +kernel))

private def plans532_2084_5184 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_5184 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 5184)).mpr
    (third_of_reject (532, 2084, 5184) plans532_2084_5184 (by decide +kernel))

private def plans532_2084_6208 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2084_6208 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2084, 6208)).mpr
    (third_of_reject (532, 2084, 6208) plans532_2084_6208 (by decide +kernel))

private def plans532_2240_2308 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_2308 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 2308)).mpr
    (third_of_reject (532, 2240, 2308) plans532_2240_2308 (by decide +kernel))

private def plans532_2240_4108 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4108 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4108)).mpr
    (third_of_reject (532, 2240, 4108) plans532_2240_4108 (by decide +kernel))

private def plans532_2240_4168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], []),
  (1, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4168)).mpr
    (third_of_reject (532, 2240, 4168) plans532_2240_4168 (by decide +kernel))

private def plans532_2240_4360 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], []),
  (5, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_4360 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 4360)).mpr
    (third_of_reject (532, 2240, 4360) plans532_2240_4360 (by decide +kernel))

private def plans532_2240_5128 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], []),
  (24, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_5128 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 5128)).mpr
    (third_of_reject (532, 2240, 5128) plans532_2240_5128 (by decide +kernel))

private def plans532_2240_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6146)).mpr
    (third_of_reject (532, 2240, 6146) plans532_2240_6146 (by decide +kernel))

private def plans532_2240_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked532_2240_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (532, 2240, 6656)).mpr
    (third_of_reject (532, 2240, 6656) plans532_2240_6656 (by decide +kernel))

private def plans2060_2576_4240 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4240 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4240)).mpr
    (third_of_reject (2060, 2576, 4240) plans2060_2576_4240 (by decide +kernel))

private def plans2060_2576_4736 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], []),
  (4, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_4736 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 4736)).mpr
    (third_of_reject (2060, 2576, 4736) plans2060_2576_4736 (by decide +kernel))

private def plans2060_2576_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 5152)).mpr
    (third_of_reject (2060, 2576, 5152) plans2060_2576_5152 (by decide +kernel))

private def plans2060_2576_6208 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_2576_6208 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 2576, 6208)).mpr
    (third_of_reject (2060, 2576, 6208) plans2060_2576_6208 (by decide +kernel))

private def plans2060_4116_4288 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (4, [], []),
  (4, [], []),
  (65, [], []),
  (65, [], []),
  (65, [], []),
  (65, [], []),
  (65, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (65, [], []),
  (65, [], []),
  (65, [], []),
  (65, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_4288 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 4288)).mpr
    (third_of_reject (2060, 4116, 4288) plans2060_4116_4288 (by decide +kernel))

private def plans2060_4116_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 5122)).mpr
    (third_of_reject (2060, 4116, 5122) plans2060_4116_5122 (by decide +kernel))

private def plans2060_4116_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 6146)).mpr
    (third_of_reject (2060, 4116, 6146) plans2060_4116_6146 (by decide +kernel))

private def plans2060_4116_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4116_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4116, 7168)).mpr
    (third_of_reject (2060, 4116, 7168) plans2060_4116_7168 (by decide +kernel))

private def plans2060_4164_5122 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_5122 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 5122)).mpr
    (third_of_reject (2060, 4164, 5122) plans2060_4164_5122 (by decide +kernel))

private def plans2060_4164_6146 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_6146 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 6146)).mpr
    (third_of_reject (2060, 4164, 6146) plans2060_4164_6146 (by decide +kernel))

private def plans2060_4164_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4164_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4164, 7168)).mpr
    (third_of_reject (2060, 4164, 7168) plans2060_4164_7168 (by decide +kernel))

private def plans2060_4176_4864 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_4864 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 4864)).mpr
    (third_of_reject (2060, 4176, 4864) plans2060_4176_4864 (by decide +kernel))

private def plans2060_4176_5376 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_5376 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 5376)).mpr
    (third_of_reject (2060, 4176, 5376) plans2060_4176_5376 (by decide +kernel))

private def plans2060_4176_7168 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4176_7168 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4176, 7168)).mpr
    (third_of_reject (2060, 4176, 7168) plans2060_4176_7168 (by decide +kernel))

private def plans2060_4416_5152 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  (2, [], []),
  (2, [], []),
  (2, [], []),
  (2, [], [])
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_5152 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 5152)).mpr
    (third_of_reject (2060, 4416, 5152) plans2060_4416_5152 (by decide +kernel))

private def plans2060_4416_6656 : List (Nat × List (Nat × List Nat) × List (Nat × Nat)) := [
  
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private def checked2060_4416_6656 :=
  (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.third_spec (2060, 4416, 6656)).mpr
    (third_of_reject (2060, 4416, 6656) plans2060_4416_6656 (by decide +kernel))

private theorem checkedGroup4 : OutsideLastPlanGroup1_4.H4 := by
  intro key hk
  rw [OutsideLastPlanGroup1_4.group4_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked532_2084_3074
  · exact checked532_2084_3136
  · exact checked532_2084_4176
  · exact checked2060_2576_4144
  · exact checked2060_2576_4672
  · exact checked2060_4116_4640
  · exact checked532_2084_5184
  · exact checked532_2084_6208
  · exact checked532_2240_2308
  · exact checked532_2240_4108
  · exact checked532_2240_4168
  · exact checked532_2240_4360
  · exact checked532_2240_5128
  · exact checked532_2240_6146
  · exact checked532_2240_6656
  · exact checked2060_2576_4240
  · exact checked2060_2576_4736
  · exact checked2060_2576_5152
  · exact checked2060_2576_6208
  · exact checked2060_4116_4288
  · exact checked2060_4116_5122
  · exact checked2060_4116_6146
  · exact checked2060_4116_7168
  · exact checked2060_4164_5122
  · exact checked2060_4164_6146
  · exact checked2060_4164_7168
  · exact checked2060_4176_4864
  · exact checked2060_4176_5376
  · exact checked2060_4176_7168
  · exact checked2060_4416_5152
  · exact checked2060_4416_6656

end

private theorem verifiedBranch4 : OutsideLastPlanBranch1.H4 :=
  OutsideLastPlanGroup1_4.main checkedGroup1 checkedGroup2 checkedGroup3 checkedGroup4

end OutsideLastPlanProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OutsideLastPlanBranch1.main
    OutsideLastPlanProof1.verifiedBranch1
    OutsideLastPlanProof2.verifiedBranch2
    OutsideLastPlanProof3.verifiedBranch3
    OutsideLastPlanProof4.verifiedBranch4
