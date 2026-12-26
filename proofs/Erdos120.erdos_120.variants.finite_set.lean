import FormalConjectures.ErdosProblems.«120»

open Set MeasureTheory Filter
open scoped Topology Pointwise

theorem OMA.solution : type_of% @Erdos120.erdos_120.variants.finite_set := by
  rintro A h ⟨E, u, p, j⟩
  lift A to Finset ℝ using h
  obtain ⟨K, s, v, t⟩ := u.exists_lt_isCompact p
  have h0 : Tendsto (fun a : ℝ ↦ ∑ x ∈ A, volume (((a * x) +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum A fun x _ =>
      (tendsto_measure_vadd_sdiff_isCompact_isClosed v v.isClosed).comp
        (by simpa using (continuous_mul_const x).tendsto 0)
  obtain ⟨a, l, m⟩ := (nhdsWithin_neBot.1
    (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))) (h0.eventually_lt_const t)
  refine l.not_ge ((le_trans (measure_mono fun b bb ↦ ?_)
    (measure_biUnion_finset_le A fun x ↦ -(a * x) +ᵥ (((a * x) +ᵥ K) \ K))).trans_eq ?_)
  · obtain ⟨_, ⟨x, xk, rfl⟩, e⟩ := not_subset.1 (j a b m)
    exact mem_iUnion₂.2 ⟨x, xk, a * x + b,
      ⟨⟨b, bb, rfl⟩, (e <| s ·)⟩, by simp⟩
  · simp
