import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H2_R1.H2 := by
  intro s hs
  have h : Summable (fun d : ℕ => ((d : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  exact ⟨∑' d : ℕ, ((d : ℝ) ^ s)⁻¹, fun B =>
    h.sum_le_tsum (Finset.Icc 1 B) (fun d _ => by positivity)⟩
