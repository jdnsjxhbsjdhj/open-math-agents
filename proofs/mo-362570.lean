import OMAStatements.S_mo_362570

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_362570
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  classical
  intro Ω m P hP F W hcomplete _ hW hall
  have hnull (x : ℝ) : P {ω | W 1 ω = x} = 0 := by
    have hl := hW.1.toIsPreBrownianReal.hasLaw_eval 1
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact (hl.measure_eq (p := fun y => y = x) (measurableSet_singleton x)).trans
      (measure_singleton x)
  let X : ℝ → ℝ≥0 → Ω → ℝ := fun x _ ω => if W 1 ω = x then x + 1 else x
  have hs : Solves P F W (fun _ => 0) (fun _ => 0) X := by
    intro x
    refine ⟨?_, Eventually.of_forall (fun _ => continuous_const),
      fun _ _ => 0, fun _ => measurable_const, Eventually.of_forall (fun _ => continuous_const),
      ?_, ?_⟩
    · intro t
      have hm : MeasurableSet[F t] {ω | W 1 ω = x} :=
        F.mono (show (0 : ℝ≥0) ≤ t from zero_le) _ (hcomplete _ (hnull x))
      exact Measurable.ite hm measurable_const measurable_const
    · intro t
      have hz (n : ℕ) : itoSum W (fun _ _ => 0) t n = fun _ => 0 := by
        funext ω
        simp [itoSum]
      simp only [hz]
      exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
        (Eventually.of_forall fun _ => tendsto_const_nhds)
    · have hx : ∀ᵐ ω ∂P, W 1 ω ≠ x := by
        simpa [ae_iff] using hnull x
      filter_upwards [hx] with ω hω
      intro t
      simp [X, hω]
  obtain ⟨N, hN, hd⟩ := hall _ _ X (differentiable_const _) (differentiable_const _)
    ⟨0, LipschitzWith.const _⟩ ⟨0, LipschitzWith.const _⟩ hs
  have hn : ∀ᵐ ω ∂P, ω ∉ N := by simpa [ae_iff] using hN
  obtain ⟨ω, hω⟩ := hn.exists
  have hc := (hd ω hω 0).continuous
  have he : closure ({W 1 ω}ᶜ : Set ℝ) ⊆ {x | X x 0 ω = x} := by
    refine closure_minimal ?_ (isClosed_eq hc continuous_id)
    intro x hx
    have hne : x ≠ W 1 ω := hx
    exact if_neg hne.symm
  rw [(dense_compl_singleton _).closure_eq] at he
  have bad : X (W 1 ω) 0 ω = W 1 ω := he (Set.mem_univ _)
  simp [X] at bad
