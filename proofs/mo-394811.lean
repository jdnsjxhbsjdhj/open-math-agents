import OMAStatements.S_mo_394811

-- Problem: mo-394811
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_394811 Filter Topology

private lemma weber_first {x : ℝ} (hx : 0 < x) :
    deriv F0 x = x * Real.log x - x := by
  have h := hasDerivAt_pow 2 x
  have hd := ((h.div_const 2).fun_mul (Real.hasDerivAt_log hx.ne')).sub
    ((h.const_mul 3).div_const 4)
  refine hd.deriv.trans ?_
  norm_num
  field_simp
  ring

private lemma weber_second {x : ℝ} (hx : 0 < x) :
    deriv (deriv F0) x = Real.log x := by
  have h : deriv F0 =ᶠ[𝓝 x] fun y => y * Real.log y - y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using weber_first hy
  rw [h.deriv_eq]
  have hi := hasDerivAt_id' x
  refine ((hi.fun_mul (Real.hasDerivAt_log hx.ne')).sub hi).deriv.trans ?_
  simp [hx.ne']

private lemma weber_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    iteratedDeriv (n + 2) F0 x = iteratedDeriv n Real.log x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds hx] with y hy using weber_second hy

private lemma weber_genus_two :
    F2 = fun x => (1 / 240) * deriv (deriv Real.log) x := by
  funext x
  rw [show deriv Real.log = fun y => y⁻¹ from funext Real.deriv_log, deriv_inv]
  simp [F2, zpow_neg]

theorem OMA.solution : type_of% @OMA.S_mo_394811.main := by
  intro x hx
  unfold F1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_zero] using weber_shift hx 0
  · rw [weber_shift hx 2, iteratedDeriv_const_mul_field]
    ring
  · rw [weber_shift hx 4, weber_genus_two, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field]
    rw [show iteratedDeriv 4 Real.log = iteratedDeriv 2 (deriv (deriv Real.log)) by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']]
    ring
