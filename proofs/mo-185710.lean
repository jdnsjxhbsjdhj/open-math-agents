import OMAStatements.S_mo_185710

open MeasureTheory OMA.S_mo_185710

theorem OMA.solution : type_of% @OMA.S_mo_185710.main := by
  intro R hR f hf ψ hψ C hC a b _
  let g (p : ℝ × ℝ) := f (R p) * analyzing ψ a b p.1
  have hg : Integrable g := by
    have hc : Continuous (fun p : ℝ × ℝ => analyzing ψ a b p.1) := by unfold analyzing; fun_prop
    have hb (p : ℝ × ℝ) : ‖analyzing ψ a b p.1‖ ≤ ‖(Real.sqrt a : ℂ)⁻¹‖ * C := by
      unfold analyzing
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    exact ((hR.integrable_comp hf.aestronglyMeasurable).2 hf).mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  trans ∫ p, g p
  · rw [Measure.volume_eq_prod ℝ ℝ] at hg ⊢
    rw [integral_prod g hg]
    congr 1
    ext t
    simp [projection, g, integral_mul_const]
  · simpa [g] using hR.integral_comp R.measurableEmbedding (fun x => f x * analyzing ψ a b (R.symm x).1)
