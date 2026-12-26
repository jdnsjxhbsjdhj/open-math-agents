import OMAStatements.S_mo_260422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260422.main := by
  refine ⟨?_, fun a1 a0 b1 b0 c1 c0 h1 h0 => by omega⟩
  intro k _ Em1 E0 _ _ _ _ _ _ d
  have h1 := LinearMap.finrank_range_add_finrank_ker d
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
  refine ⟨by omega, by omega, ?_⟩
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · intro h
    have h3 : Module.finrank k (LinearMap.range d) = Module.finrank k E0 := by
      rw [h, finrank_top]
    omega
