import OMAStatements.S_mo_240324

open OMA.S_mo_240324

theorem OMA.solution : type_of% @OMA.S_mo_240324.main := by
  intro E F _ _ _ _ f hf Φ hΦ hL ε hε
  let a : ℝ → ℝ := fun s => max 0 (min 1 (2 * s - 1))
  let b : ℝ → ℝ := fun s => ε * max 0 (min 1 (2 * s))
  let g : E → F × E := fun x => (f x, ε • x)
  let G : ℝ → E → (E →L[ℝ] F × E) := fun s x =>
    ((1 - a s) • Φ x + a s • fderiv ℝ f x).prod (b s • ContinuousLinearMap.id ℝ E)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  refine ⟨g, G, hf.prodMk (contDiff_id.const_smul ε), ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Function.LeftInverse (fun p : F × E => ε⁻¹ • p.2) g := fun x => by
      simp [g, smul_smul, inv_mul_cancel₀ hε.ne']
    exact h.isEmbedding (by fun_prop) (hf.continuous.prodMk (by fun_prop))
  · intro x
    simp [g, Prod.norm_def, norm_smul, abs_of_pos hε, mul_nonneg hε.le (norm_nonneg x)]
  · have h1 : Continuous fun p : ℝ × E => (1 - a p.1) • Φ p.2 + a p.1 • fderiv ℝ f p.2 := by
      fun_prop
    have h2 : Continuous fun p : ℝ × E => b p.1 • ContinuousLinearMap.id ℝ E := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (h1.prodMk h2)
  · intro x
    have h0 : a 0 = 0 := by norm_num [a]
    have h0' : b 0 = 0 := by norm_num [b]
    simp [G, h0, h0']
  · intro x
    have h0 : a 1 = 1 := by norm_num [a]
    have h0' : b 1 = ε := by norm_num [b]
    have hd : HasFDerivAt g ((fderiv ℝ f x).prod (ε • ContinuousLinearMap.id ℝ E)) x :=
      ((hf.differentiable one_ne_zero) x).hasFDerivAt.prodMk ((hasFDerivAt_id x).const_smul ε)
    rw [hd.fderiv]
    simp [G, h0, h0']
  · intro s hs x
    by_cases h : s ≤ 1 / 2
    · obtain ⟨L, hL⟩ := hL x
      refine ⟨L.comp (ContinuousLinearMap.fst ℝ F E), fun v => ?_⟩
      have h0 : a s = 0 := by
        have : min 1 (2 * s - 1) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
        exact max_eq_left this
      simp [G, h0, hL]
    · refine ⟨ε⁻¹ • ContinuousLinearMap.snd ℝ F E, fun v => ?_⟩
      have h0 : b s = ε := by
        have : min 1 (2 * s) = 1 := min_eq_left (by linarith)
        simp [b, this]
      simp [G, h0, smul_smul, inv_mul_cancel₀ hε.ne']
