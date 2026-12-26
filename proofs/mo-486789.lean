import OMAStatements.S_mo_486789

open OMA.S_mo_486789 Real

-- b = 1, f = 0, L = 2 pi: at a critical point x of w (Rolle), the test function sin (y - x) forces w x = 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486789.main) := fun h => by
  have hc (c : ℝ) : SmoothCircle (2 * π) (fun _ => c) := ⟨contDiff_const, fun _ => rfl⟩
  obtain ⟨w, hw, hp, he⟩ := h _ two_pi_pos _ _ (hc 1) (hc 0)
  obtain ⟨x, -, hx⟩ := exists_deriv_eq_zero two_pi_pos hw.1.continuous.continuousOn (by simpa using (hw.2 0).symm)
  have := he (fun y => sin (y - x)) ⟨by fun_prop, fun y => by simp [add_sub_right_comm]⟩ x
  rw [show deriv (fun y => sin (y - x)) = fun y => cos (y - x) from funext fun y => by simp, deriv_fun_mul (hw.1.differentiable (by simp) x) (by fun_prop)] at this
  simp [hx, (hp x).ne] at this
