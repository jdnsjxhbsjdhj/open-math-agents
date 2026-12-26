import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

private noncomputable def Need : List Nat → Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.prefix_spec

private def group1 : List (List Nat) := [[42, 84, 140], [42, 146, 200], [42, 146, 592], [42, 648, 784], [42, 648, 832], [42, 52, 2688]]
theorem group1_eq : group1 = [[42, 84, 140], [42, 146, 200], [42, 146, 592], [42, 648, 784], [42, 648, 832], [42, 52, 2688]] := rfl

private def group2 : List (List Nat) := [[42, 140, 322], [42, 84, 176], [42, 140, 704], [42, 140, 832], [42, 82, 642]]
theorem group2_eq : group2 = [[42, 140, 322], [42, 84, 176], [42, 140, 704], [42, 140, 832], [42, 82, 642]] := rfl

private def group3 : List (List Nat) := [[42, 52, 200], [42, 148, 328], [42, 176, 644], [42, 148, 672], [42, 52, 2240], [168, 208, 304], [168, 560, 832], [42, 84, 2688], [42, 148, 2368], [42, 648, 1296], [42, 656, 1296], [42, 656, 1344]]
theorem group3_eq : group3 = [[42, 52, 200], [42, 148, 328], [42, 176, 644], [42, 148, 672], [42, 52, 2240], [168, 208, 304], [168, 560, 832], [42, 84, 2688], [42, 148, 2368], [42, 648, 1296], [42, 656, 1296], [42, 656, 1344]] := rfl

private def group4 : List (List Nat) := [[42, 140, 580], [42, 140, 176], [42, 176, 336], [42, 148, 580], [42, 176, 772]]
theorem group4_eq : group4 = [[42, 140, 580], [42, 140, 176], [42, 176, 336], [42, 148, 580], [42, 176, 772]] := rfl

def H1 : Prop := ∀ key ∈ group1, Need key

def H2 : Prop := ∀ key ∈ group2, Need key

def H3 : Prop := ∀ key ∈ group3, Need key

def H4 : Prop := ∀ key ∈ group4, Need key

set_option maxRecDepth 24000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 key hk
  rw [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.group1_eq] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.prefix_spec key).mp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h4 [42, 176, 772] (by decide)
  · exact h3 [42, 176, 644] (by decide)
  · exact h2 [42, 140, 704] (by decide)
  · exact h4 [42, 140, 580] (by decide)
  · exact h1 [42, 648, 832] (by decide)
  · exact h1 [42, 648, 784] (by decide)
  · exact h3 [42, 148, 328] (by decide)
  · exact h1 [42, 146, 592] (by decide)
  · exact h3 [42, 52, 200] (by decide)
  · exact h2 [42, 140, 322] (by decide)
  · exact h1 [42, 84, 140] (by decide)
  · exact h2 [42, 140, 832] (by decide)
  · exact h4 [42, 148, 580] (by decide)
  · exact h3 [42, 148, 672] (by decide)
  · exact h4 [42, 176, 336] (by decide)
  · exact h3 [42, 648, 1296] (by decide)
  · exact h1 [42, 146, 200] (by decide)
  · exact h3 [42, 52, 2240] (by decide)
  · exact h2 [42, 84, 176] (by decide)
  · exact h4 [42, 140, 176] (by decide)
  · exact h1 [42, 52, 2688] (by decide)
  · exact h3 [168, 560, 832] (by decide)
  · exact h3 [42, 656, 1296] (by decide)
  · exact h3 [42, 656, 1344] (by decide)
  · exact h3 [42, 84, 2688] (by decide)
  · exact h3 [42, 148, 2368] (by decide)
  · exact h2 [42, 82, 642] (by decide)
  · exact h3 [168, 208, 304] (by decide)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-! Erdős 19 degree-five star branch. -/
