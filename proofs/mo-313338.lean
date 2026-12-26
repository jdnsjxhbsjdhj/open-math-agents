import OMAStatements.S_mo_313338
-- Indicators of sets in the algebra approximate all indicators, so S is dense by Lp.induction;
-- J then extends by continuity (extendOfNorm), and the norm identity passes to the closure.
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_313338.main := fun μ _ _ _ _ _ A hA g S hS J => by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have d : Dense (SetLike.coe S) := Lp.induction this.1 (motive := (· ∈ S.topologicalClosure)) (fun c s hs hμ => by
      rw [Lp.simpleFunc.coe_indicatorConst]
      refine closure_mono ?_ ((Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hA g).indicatorConstLp_subset_closure 2 c ⟨s, hs, hμ.ne, rfl⟩)
      rintro _ ⟨t, ht, _, rfl⟩
      apply hS t ht)
    (fun _ _ _ _ _ => add_mem) S.isClosed_topologicalClosure
  have e := LinearMap.extendOfNorm_eq (f := J.toLinearMap) (e := S.subtype) d.denseRange_val ⟨1, by simp⟩
  refine ⟨d, ⟨_, d.induction (fun s h => by simpa using congrArg norm (e ⟨s, h⟩)) (isClosed_eq ?_ ?_)⟩, e, fun s f h => .congr (fun n => e (s n)) (.comp (Continuous.tendsto ?_ f) h)⟩ <;> fun_prop
