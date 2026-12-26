import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R2

/-!
Each bounded coordinate is constant on a set of rows in a fixed ultrafilter
containing every tail. Intersecting finitely many such sets with the tail
starting at `m` gives a row witnessing agreement on the first `m` coordinates.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R2.H1 := by
  intro B u hu
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have stable (i : ℕ) : ∃ a : ℕ, ∀ᶠ n in U, a = u n i := by
    have h : ∀ᶠ n in U, ∃ a ∈ Set.Iic (B i), a = u n i :=
      Eventually.of_forall fun n => ⟨u n i, hu n i, rfl⟩
    obtain ⟨a, _, ha⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (P := fun a n => a = u n i) (Set.finite_Iic (B i))).mp h
    exact ⟨a, ha⟩
  choose f hf using stable
  refine ⟨f, fun m => ?_⟩
  have hagree : ∀ᶠ n in U, ∀ i ∈ Set.Iio m, f i = u n i :=
    (eventually_all_finite (Set.finite_Iio m)).mpr fun i _ => hf i
  exact (((eventually_ge_atTop m).filter_mono hU).and hagree).exists
