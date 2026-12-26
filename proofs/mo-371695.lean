import OMAStatements.S_mo_371695
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371695.main := by
  have hnorm : ∀ (p : ℝ) (z : ℂ), 0 < p → ‖(p : ℂ) ^ z‖ = p ^ z.re ∧ ‖(p : ℂ) ^ z‖ ^ 2 = p ^ (2 * z.re) := by
    intro p z hp
    have h1 : ‖(p : ℂ) ^ z‖ = p ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hp z
    refine ⟨h1, ?_⟩
    rw [h1, ← Real.rpow_natCast (p ^ z.re) 2, ← Real.rpow_mul hp.le]
    congr 1; ring
  refine ⟨hnorm, ?_, ?_⟩
  · intro p z hp hp1
    rw [(hnorm p z hp).2]
    constructor
    · intro heq
      have hlog : Real.log (p ^ (2 * z.re)) = Real.log p := congrArg Real.log heq
      rw [Real.log_rpow hp] at hlog
      have hlp : Real.log p ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp hp1
      have : 2 * z.re = 1 := by
        have h : (2 * z.re - 1) * Real.log p = 0 := by linarith
        linarith [(mul_eq_zero.mp h).resolve_right hlp]
      linarith
    · intro hre
      rw [hre]; norm_num
  · intro p z hp hre
    rw [(hnorm p z hp).2, hre]; norm_num
