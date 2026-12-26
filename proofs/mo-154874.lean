import OMAStatements.S_mo_154874

open MeasureTheory Filter Topology OMA.S_mo_154874

-- p sends μ to the finite measure with density weight; momentTopology is induced by
-- the pair (normalize, mass) of p, which lives in a metrizable space.
theorem OMA.solution : type_of% @OMA.S_mo_154874.main := by
  have c : Continuous weight := continuous_const.add continuous_abs
  have w x : 0 < weight x := by unfold weight; positivity
  let p (μ : P₁) : FiniteMeasure ℝ := ⟨μ.1.1.withDensity (.ofReal <| weight ·), have := μ.1.2; isFiniteMeasure_withDensity_ofReal ((integrable_const 1).add μ.2).2⟩
  let t μ := ((p μ).normalize, (p μ).mass)
  have k F (μ : P₁) : F ≤ @nhds _ momentTopology μ ↔ ∀ g, Tendsto (test g) F (𝓝 (test g μ)) := by
    rw [momentTopology, nhds_iInf]
    simp [nhds_induced, tendsto_iff_comap]
  refine ⟨@FirstCountableTopology.mk _ (_) fun μ => ?_, fun s μ => k _ μ⟩
  convert comap.isCountablyGenerated (𝓝 (t μ)) t
  refine eq_of_forall_le_iff fun F => ?_
  rw [k, ← tendsto_iff_comap, nhds_prod_eq, tendsto_prod_iff', FiniteMeasure.tendsto_normalize_iff_tendsto fun h => μ.1.2.ne_zero _ <| by
    simpa [EventuallyEq, (w _).not_ge] using (withDensity_eq_zero_iff (by fun_prop)).1 congr(($h).1), FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  simp [p, integral_withDensity_eq_integral_toReal_smul c.measurable.ennreal_ofReal, (w _).le]
  rfl
