import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R5.H2.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R3.H2.R3.H2.R1
-- H1 := a dense family of quadruples has a dense fibre over the last two coordinates.
-- Proof: pigeonhole over the |V|^2 values of (f 2, f 3); on a fibre, f is determined by (f 0, f 1).

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R3_H2_R1.H1 := by
  intro α V F η hV hF hη
  have hv := Finset.card_pos.1 hV
  have hm : ∀ f ∈ F, (f 2, f 3) ∈ V ×ˢ V :=
    fun f h => Finset.mem_product.2 ⟨hF f h 2, hF f h 3⟩
  have hc : (V ×ˢ V).card • (η * (V.card : ℝ) ^ 2) ≤ (F.card : ℝ) := by
    rw [nsmul_eq_mul, Finset.card_product]; push_cast; nlinarith
  obtain ⟨⟨a,b⟩, h, hl⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm (hv.product hv) hc
  obtain ⟨ha,hb⟩ := Finset.mem_product.1 h
  refine ⟨a, ha, b, hb, (F.filter fun f => (f 2,f 3) = (a,b)).image fun f => (f 0,f 1), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hl
    · intro f hf g hg e
      have d := Prod.mk.inj ((Finset.mem_filter.1 hf).2.trans (Finset.mem_filter.1 hg).2.symm)
      obtain ⟨x,y⟩ := Prod.mk.inj e
      funext i
      fin_cases i
      · exact x
      · exact y
      · exact d.1
      · exact d.2
  · intro e he
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at he
    obtain ⟨f, ⟨h,x,y⟩, rfl⟩ := he
    exact ⟨f,h,x,y,rfl,rfl⟩
