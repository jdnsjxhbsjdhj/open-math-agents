import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1.H1 := by
  classical
  intro S t hsid
  let P := fun d a : ℕ => a ∈ S ∧ a + d ∈ S
  let f := fun d : ℕ => if h : ∃ a, P d a then Classical.choose h else 0
  refine ⟨(Icc 1 t).image f, card_image_le.trans (by simp), ?_⟩
  intro a ha c hc hac hct
  let d := c - a
  have eq : a + d = c := by dsimp [d]; omega
  have hex : ∃ b, P d b := ⟨a, ha, eq.symm ▸ hc⟩
  have hf : P d (f d) := by
    simp only [f, dif_pos hex]
    exact Classical.choose_spec hex
  refine mem_image.mpr ⟨d, mem_Icc.mpr (by dsimp [d]; omega), ?_⟩
  have h := hsid (f d) hf.1 (f d + d) hf.2 c hc a ha (by omega)
  rcases h with h | h <;> omega
