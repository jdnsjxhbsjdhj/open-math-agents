import OMAStatements.S_mo_501435

open OMA.S_mo_501435 Set MeasureTheory

-- Same counterexample (u = 1, v = 0 on the whole line, zero measures); the null subgradient image is a one-line term.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501435.main) := fun h => by
  have H (c : ℝ) E : volume (subgradImage (univ : Set (Point 1)) (fun _ => c) E) = 0 :=
    measure_mono_null (fun p ⟨x, _, hx⟩ => by simpa using hx (x + p) trivial) (measure_singleton 0)
  exact not_le.2 one_pos (h 1 one_pos univ isOpen_univ 0 (fun _ => 1) (fun _ => 0) (convexOn_const _ convex_univ) (convexOn_const _ convex_univ) continuousOn_const continuousOn_const (by simp) 0 0 volume inferInstance inferInstance inferInstance (by simp [H]) (by simp [H]) (.zero _) (.zero _) Measure.restrict_le_self.absolutelyContinuous (.of_forall fun x => by simp) 0 trivial)
