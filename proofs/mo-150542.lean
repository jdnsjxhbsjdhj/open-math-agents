import OMAStatements.S_mo_150542
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_150542

theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r
    unfold icoT icoH icoF
    ring
  · intro K _ r hF
    rw [icoJ, sub_div' (pow_ne_zero 5 hF)]
    congr 1
    unfold icoT icoH icoF
    ring
  · intro K _ r hr
    constructor
    · rw [inv_neg, inv_inv]
      ring
    · intro hF
      have hf : icoF (-r⁻¹) = icoF r / r ^ 12 := by
        unfold icoF
        field_simp <;> ring
      have hh : icoH (-r⁻¹) = icoH r / r ^ 20 := by
        unfold icoH
        field_simp <;> ring
      rw [hf]
      refine ⟨div_ne_zero hF (pow_ne_zero 12 hr), ?_⟩
      unfold icoJ
      rw [hf, hh]
      field_simp
  · intro R _ r
    unfold octH octT octF
    ring
  · intro K _ r hF
    constructor
    · rw [octJ, div_sub' (pow_ne_zero 4 hF)]
      congr 1
      unfold octH octT octF
      ring
    · intro hr
      have hf : octF r⁻¹ = -(octF r / r ^ 6) := by
        unfold octF
        field_simp <;> ring
      have hh : octH r⁻¹ = octH r / r ^ 8 := by
        unfold octH
        field_simp <;> ring
      rw [hf]
      refine ⟨neg_ne_zero.mpr (div_ne_zero hF (pow_ne_zero 6 hr)), ?_⟩
      unfold octJ
      rw [hf, hh]
      field_simp
  · intro R _ x
    ring
  · intro K _ x h0 h1
    have hd := mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
    unfold lamJ
    refine ⟨?_, ?_, ?_⟩
    · rw [div_sub' hd]
      congr 1
      ring
    · congr 1 <;> ring
    · have hi : x⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr h1)
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h0)) (pow_ne_zero 2 hi)) hd]
      field_simp <;> ring
