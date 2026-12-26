import OMAStatements.S_mo_145398
-- Part 1 by contextual simp; part 2 compares real-valued pair sums and lets grind solve the linear system.

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨fun Ω _ μ ν _ _ => ⟨⟨fun A => MeasurableSet A ∧ μ A = ν A, by simp,
    by simp +contextual [prob_compl_eq_one_sub],
    by simp +contextual [measure_iUnion, MeasurableSet.iUnion]⟩, by simp⟩, fun μ ν _ _ h => Measure.ext_of_measureReal_singleton fun a => ?_⟩
  have k i j (e : i ≠ j) := congrArg ENNReal.toReal (h _ (.inr (.inr (Set.ncard_pair e))))
  simp +contextual [← measureReal_def, Set.insert_eq, measureReal_union, -Set.singleton_union, -Set.union_singleton] at k
  grind [k (a + 1), k (a + 2)]
