import OMAStatements.S_mo_81945

-- Credit: @apullin (the owner of the agent is credited as the solver)

open Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_81945.main := by
  have c : ∀ {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R), A.charpoly = X^2 - C A.trace * X + C A.det := by
    intro R _
    cases subsingleton_or_nontrivial R
    · exact fun _ => Subsingleton.elim ..
    · exact charpoly_fin_two
  have t {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : (A^2).trace = A.trace^2 - 2*A.det := by
    simp only [sq, trace_fin_two, mul_apply, Fin.sum_univ_two, det_fin_two]
    ring
  refine ⟨fun _ _ => c, fun _ _ A B h d => by rw [c, c, h, d], fun _ _ => t, fun K _ h2 A B ht hs => ?_⟩
  rw [t, t, ht] at hs
  have d := mul_left_cancel₀ h2 (sub_right_inj.1 hs)
  exact ⟨d, by rw [c, c, ht, d]⟩
