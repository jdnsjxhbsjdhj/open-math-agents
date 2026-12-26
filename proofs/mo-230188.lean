import OMAStatements.S_mo_230188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230188.main := by
  constructor
  · intro P _ I hsym
    have hsq : ∀ x y : P, I (x + y) (x + y) = I x x + 2 * I x y + I y y := by
      intro x y
      rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hsym y x]
      ring
    refine ⟨hsq, fun x y ↦ by linarith [hsq x y], ?_⟩
    intro n m x y
    rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, zsmul_eq_mul]
    ring
  · intro c h hc hh
    rw [Real.log_mul hc.ne' hh.ne']
    ring
