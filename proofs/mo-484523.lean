import OMAStatements.S_mo_484523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ e₁ e₂ e₃ x y hx1 hx2 hx3 sq hy
    refine ⟨?_, ?_⟩
    · rw [QuotientGroup.eq_one_iff]
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero] at hy
        exact mul_ne_zero (mul_ne_zero hx1 hx2) hx3 hy.symm
      refine ⟨Units.mk0 y hy0, ?_⟩
      ext
      exact hy
    · intro q
      refine QuotientGroup.induction_on q fun u ↦ ?_
      change QuotientGroup.mk (u ^ 2) = (1 : Kˣ ⧸ sq.range)
      rw [QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
  · intro G _ μ
    refine ⟨{
      toFun := fun p ↦ (p.1.1, p.1.2.1)
      invFun := fun g ↦ ⟨(g.1, g.2, (g.1 * g.2)⁻¹), mul_inv_cancel (g.1 * g.2)⟩
      left_inv := fun ⟨⟨a, b, c⟩, h⟩ ↦ by
        apply Subtype.ext
        change (a, b, (a * b)⁻¹) = (a, b, c)
        refine Prod.ext rfl (Prod.ext rfl ?_)
        exact (eq_inv_of_mul_eq_one_right h).symm
      right_inv := fun ⟨a, b⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
    }⟩
  · intro K _ e₁ e₂ e₃ h12 h13 h23
    exact pow_ne_zero 2
      (mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13))
        (sub_ne_zero.mpr h23))
