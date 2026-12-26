import OMAStatements.S_mo_409137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409137.main := by
  intro α deg
  refine ⟨fun c' => ⟨fun x y h => add_right_cancel h, fun c => map_add deg c c', fun c'' => add_comm _ _⟩, ?_⟩
  intro a b hab
  have h1 : ∀ x : α, deg (Finsupp.single x 1) = 1 := by
    intro x
    change (Finsupp.single x 1).sum (fun _ n => n) = 1
    exact Finsupp.sum_single_index rfl
  refine ⟨by rw [h1, h1, map_zero], ?_⟩
  intro c _ h
  have h2 := DFunLike.congr_fun h a
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] at h2
  omega
