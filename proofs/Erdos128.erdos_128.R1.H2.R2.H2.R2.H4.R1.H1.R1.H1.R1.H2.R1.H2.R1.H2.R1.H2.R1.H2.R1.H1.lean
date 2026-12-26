import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count the common neighbors twice in the sum of the two codegrees. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G a b m N U n hcap htriple x hx hxa hxb
  have hax : ¬ G.Adj x a := fun h => hx (Or.inl h.symm)
  have hbx : ¬ G.Adj x b := fun h => hx (Or.inr h.symm)
  have ha := hcap x a hxa hax
  have hb := hcap x b hxb hbx
  have h₁ := Set.ncard_union_add_ncard_inter U (N x)
  have h₂ := Set.ncard_union_add_ncard_inter (N x ∩ N a) (N x ∩ N b)
  have hu : (N x ∩ N a) ∪ (N x ∩ N b) = U ∩ N x := by
    ext y
    change (y ∈ N x ∧ y ∈ N a) ∨ (y ∈ N x ∧ y ∈ N b) ↔
      (y ∈ N a ∨ y ∈ N b) ∧ y ∈ N x
    tauto
  have hi : (N x ∩ N a) ∩ (N x ∩ N b) = N x ∩ N a ∩ N b := by
    ext y
    change (y ∈ N x ∧ y ∈ N a) ∧ (y ∈ N x ∧ y ∈ N b) ↔
      (y ∈ N x ∧ y ∈ N a) ∧ y ∈ N b
    tauto
  rw [hu, hi] at h₂
  have h₃ := htriple x hx
  omega
