import OMAStatements.S_mo_321475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321475.main := by
  intro G A _ _
  constructor
  · intro f hf
    refine ⟨fun x => f x 1, ?_⟩
    intro g x
    simpa using (eq_sub_iff_add_eq.mpr (hf x g 1).symm)
  · intro c hc
    refine ⟨fun g x => c x g 1, ?_⟩
    intro g h x
    have H := hc x g h 1
    rw [one_mul] at H
    dsimp
    apply sub_eq_zero.mp
    convert H using 1
    abel
