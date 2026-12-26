import OMAStatements.S_mo_468371
import Mathlib

open OMA.S_mo_468371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  rintro ⟨h, _⟩
  have h1 := congrFun (h (fun p => p.1) differentiable_fst) (0, 0)
  simp [U, V, dx, dy] at h1
  norm_num at h1
