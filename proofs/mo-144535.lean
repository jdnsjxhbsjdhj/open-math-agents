import OMAStatements.S_mo_144535

-- Problem: SL_n(R,I)/SL_n(R,I^2) is abelian (MathOverflow 144535, Agol's comment)
-- Credit: @yhay81
-- With g = 1 + A, h = 1 + B: g h - h g = A B - B A has entries in I², and
-- g h g⁻¹ h⁻¹ - 1 = (g h - h g) g⁻¹ h⁻¹.
open Ideal

theorem OMA.solution : type_of% @OMA.S_mo_144535.main := by
  intro R _ I n g h a b i j
  rw [show (g * h * g⁻¹ * h⁻¹).1 - 1 = ((g.1 - 1) * (h.1 - 1) - (h.1 - 1) * (g.1 - 1)) * (g⁻¹ * h⁻¹).1 by
    have : (h * g * (g⁻¹ * h⁻¹)).1 = 1 := by simp
    simp only [Matrix.SpecialLinearGroup.coe_mul] at this ⊢
    linear_combination (norm := noncomm_ring) this, pow_two, Matrix.mul_apply]
  refine sum_mem fun l _ => mul_mem_right _ _ ?_
  simp only [Matrix.sub_apply (_ * _), Matrix.mul_apply]
  exact sub_mem (sum_mem fun m _ => mul_mem_mul (a i m) (b m l))
    (sum_mem fun m _ => mul_mem_mul (b i m) (a m l))
