import OMAStatements.S_mo_304445

/-!
The statement is false. By the chain rule, the derivative of `s ↦ 2 ζ(2s)` at `0` is
`4 ζ'(0) = -2 log(2π)` (Mathlib's `deriv_riemannZeta_zero`), so the left side equals
`exp(2 log(2π)) = (2π)^2`, which is not `2π` since `π > 3`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  simp [deriv_comp_mul_left, deriv_riemannZeta_zero]
  ring_nf
  simp [← Complex.cpow_def_of_ne_zero]
  norm_cast
  nlinarith [Real.pi_gt_three]
