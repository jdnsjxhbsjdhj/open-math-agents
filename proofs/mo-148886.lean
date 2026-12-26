import OMAStatements.S_mo_148886
import Mathlib

namespace OMA.P_mo_148886

open OMA.S_mo_148886

end OMA.P_mo_148886

open OMA.P_mo_148886 OMA.S_mo_148886 in
theorem OMA.solution : type_of% @OMA.S_mo_148886.main := by
  intro x y z w e v
  refine ⟨by norm_num, ⟨by norm_num [amp], by norm_num [amp]⟩,
    by unfold WellFormed; decide, by decide, ?_,
    ⟨by unfold WellFormed; decide, by norm_num [amp], by unfold AllDiv; decide⟩,
    ⟨by unfold WellFormed; decide, by norm_num [amp], by unfold AllDiv; decide⟩,
    ⟨by unfold WellFormed; decide, by norm_num [amp], by unfold AllDiv; decide⟩,
    ⟨by unfold WellFormed; decide, by norm_num [amp], by unfold AllDiv; decide⟩,
    ⟨by unfold WellFormed; decide, by norm_num [amp], by unfold AllDiv; decide⟩, ?_⟩
  · constructor
    · rintro ⟨hx, hy, hz, hw⟩
      refine ⟨by linear_combination hx / 2, ?_, ?_, ?_⟩
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left (by norm_num))
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (by norm_num))
      · exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hw).resolve_left (by norm_num))
    · rintro ⟨rfl, rfl, rfl, rfl⟩; simp
  · intro he
    constructor
    · intro h i
      have hne : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := he i; omega)
      have hp : v i ^ (e i - 1) = 0 := (mul_eq_zero.mp (h i)).resolve_left hne
      exact eq_zero_of_pow_eq_zero hp
    · intro h i
      rw [h i, zero_pow (by have := he i; omega), mul_zero]
