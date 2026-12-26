import OMAStatements.S_mo_380884
open OMA.S_mo_380884 MeasureTheory Topology

-- Abstract step: energies that vary by a small relative error, uniformly in f, have a continuous infimum.
theorem OMA.L {T F} [TopologicalSpace T] (x : F) (E : T → F → ℝ) (H : ∀ t, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ f, ‖E s f - E t f‖ ≤ ε * E t f) : Continuous fun t => ⨅ f, E t f := by
  have := Nonempty.intro x
  have P t f : 0 ≤ E t f := by simpa using (H t 1 one_pos).self_of_nhds f
  have B t f := ciInf_le ⟨0, Set.forall_mem_range.2 (P t)⟩ f
  refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun δ h => ?_
  obtain ⟨ε, p, q⟩ := exists_pos_mul_lt h (⨅ f, E t f)
  filter_upwards [H t ε p] with s k
  refine (abs_sub_le_iff.2 ⟨?_, sub_le_comm.1 (le_ciInf fun f => ?_)⟩).trans_lt q
  · rw [sub_le_iff_le_add', ← mul_one_add, Real.iInf_mul_of_nonneg (by positivity)]
    exact le_ciInf fun f => by linarith [B s f, abs_le.1 (k f)]
  · obtain _ | _ := le_total ε 1 <;> nlinarith [B t f, P s f, Real.iInf_nonneg (P t), abs_le.1 (k f)]

-- The coefficient hypothesis and ellipticity give exactly such a relative error for the Dirichlet energies.
theorem OMA.solution : type_of% @OMA.S_mo_380884.main := by
  intro n m _ _ M N _ _ _ _ _ _ _ _ _ _ _ μ _ _ A B g _ e c f₀ h₀ I
  refine L ⟨f₀, h₀, .refl _⟩ _ fun t ε h => ?_
  obtain ⟨d, p, k⟩ := e t
  filter_upwards [c t (ε*d) (by positivity)] with s q f
  rw [← integral_sub (I s _ f.2.1) (I t _ f.2.1), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((I t _ f.2.1).const_mul ε) (.of_forall fun x => ?_)
  simp only [density, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Real.norm_two, mul_div_assoc', Finset.mul_sum]
  gcongr
  exact norm_sum_le_of_le _ fun j _ => (q x _).trans (by grw [mul_assoc, k])
