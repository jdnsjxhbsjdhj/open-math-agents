import OMAStatements.S_mo_500872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500872.main := by
  intro p hp R _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι S x
    exact map_prod (frobenius R p) x S
  · intro a b
    exact map_add (frobenius R p) a b
  · intro _ a b hab
    exact (frobenius_inj R p) hab
  · intro f
    rw [Polynomial.derivative_pow]
    rw [CharP.cast_eq_zero R p, map_zero, zero_mul, zero_mul]
