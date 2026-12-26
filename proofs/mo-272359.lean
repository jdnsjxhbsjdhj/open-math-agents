import OMAStatements.S_mo_272359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272359.main := by
  intro a b c d hdet hc
  dsimp only
  intro z hcz
  have hprod : (-c * ((a * z + b) / (c * z + d)) + a) * (c * z + d) = 1 := by
    field_simp
    linear_combination hdet
  have hnum_ne : -c * ((a * z + b) / (c * z + d)) + a ≠ 0 :=
    left_ne_zero_of_mul_eq_one hprod
  have hinv_den : (-c * ((a * z + b) / (c * z + d)) + a)⁻¹ = c * z + d :=
    (eq_inv_of_mul_eq_one_right hprod).symm
  have hinv : (d * ((a * z + b) / (c * z + d)) - b) /
      (-c * ((a * z + b) / (c * z + d)) + a) = z := by
    rw [div_eq_mul_inv, hinv_den]
    calc (d * ((a * z + b) / (c * z + d)) - b) * (c * z + d)
        = d * ((a * z + b) / (c * z + d) * (c * z + d)) - b * (c * z + d) := by ring
      _ = d * (a * z + b) - b * (c * z + d) := by rw [div_mul_cancel₀ _ hcz]
      _ = z := by linear_combination z * hdet
  have hnorm_prod : ‖-c * ((a * z + b) / (c * z + d)) + a‖ * ‖c * z + d‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  have hpos1 : 0 < ‖c * z + d‖ := norm_pos_iff.mpr hcz
  have hpos2 : 0 < ‖-c * ((a * z + b) / (c * z + d)) + a‖ := norm_pos_iff.mpr hnum_ne
  refine ⟨hprod, hinv, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h1; rw [h1, mul_one] at hnorm_prod; exact hnorm_prod
    · intro h2; rw [h2, one_mul] at hnorm_prod; exact hnorm_prod
  · constructor
    · intro h1; nlinarith [hnorm_prod, hpos1, hpos2]
    · intro h2; nlinarith [hnorm_prod, hpos1, hpos2]
  · rw [← norm_mul]; congr 1; field_simp [hc]; ring
  · rw [← norm_mul, ← norm_neg]; congr 1; field_simp [hc]; ring
