import OMAStatements.S_mo_190764

open OMA.S_mo_190764

theorem OMA.solution : type_of% @OMA.S_mo_190764.main := by
  intro V K av mv fv fk e he U W hu hw hne
  have dis : U ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    by_contra hn
    have link : ∀ x ∈ U, ∀ y ∈ W, det2 (e x) (e y) = 0 := by
      intro x hx y hy
      have a := (hu x).mp hx z hz.1
      have b := (hw z).mp hz.2 y hy
      unfold det2 at a b ⊢
      by_cases h : (e z).1 = 0
      · have k : (e z).2 ≠ 0 := fun l => hn (he z (Prod.ext h l))
        apply (mul_eq_zero.mp (show (e z).2 * ((e x).1*(e y).2 - (e x).2*(e y).1) = 0 by
          linear_combination (e y).2 * a + (e x).2 * b)).resolve_left k
      · apply (mul_eq_zero.mp (show (e z).1 * ((e x).1*(e y).2 - (e x).2*(e y).1) = 0 by
          linear_combination (e y).1 * a + (e x).1 * b)).resolve_left h
    apply hne
    apply le_antisymm
    · exact fun x hx => (hw x).mpr (link x hx)
    · intro y hy
      apply (hu y).mpr
      intro x hx
      have a := link x hx y hy
      unfold det2 at *
      linear_combination -a
  refine ⟨dis, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [dis] at h
  simpa using (show Module.finrank ℂ U + Module.finrank ℂ W ≤ Module.finrank ℂ V by
    rw [← h]
    simpa using (U ⊔ W).finrank_le)
