import OMAStatements.S_mo_490379
open Polynomial OMA.S_mo_490379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490379.main) := by
  intro h
  obtain ⟨R, _, _, c⟩ := h (X + C 1) (C 2 * X) (natDegree_X_add_C 1).ge
    (natDegree_C_mul_X 2 two_ne_zero).ge
  simpa [realize, eval₂_mul_X, ← one_add_one_eq_two] using c 0
