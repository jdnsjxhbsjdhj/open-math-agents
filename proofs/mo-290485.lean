import OMAStatements.S_mo_290485
import Mathlib

namespace OMA.P_mo_290485

open OMA.S_mo_290485

end OMA.P_mo_290485

open OMA.P_mo_290485 OMA.S_mo_290485 in
theorem OMA.solution : type_of% @OMA.S_mo_290485.main := by
  intro A₁ A₂ A₃ d
  refine ⟨by unfold totalArea area0; ring, by unfold area0; ring, ?_, ?_,
    by norm_num [area0], by norm_num [area0], by norm_num [area0, totalArea],
    ?_, ?_, ?_⟩
  · intro h2 hm
    unfold totalArea area0
    have h1 : A₂ < A₁ := lt_of_lt_of_le hm (min_le_left _ _)
    have h3 : A₂ < A₃ := lt_of_lt_of_le hm (min_le_right _ _)
    linarith
  · unfold area0; constructor <;> intro h <;> linarith
  · intro heq; subst heq
    constructor
    · unfold area0; constructor <;> intro h <;> linarith
    · unfold totalArea area0; ring
  · have h1 := LinearMap.finrank_range_add_finrank_ker d
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
    have hd : Module.finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
    omega
  · intro hr
    have h1 := LinearMap.finrank_range_add_finrank_ker d
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
    have hd : Module.finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
    omega
