import OMAStatements.S_arxiv_2511_12584

open OMA.S_arxiv_2511_12584
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_12584.main := by
  intro k _ p _ _ f g
  rw [derivative_add, derivative_comp, derivative_X_pow, CharP.cast_eq_zero k p,
    map_zero, zero_mul, zero_mul, add_zero]
