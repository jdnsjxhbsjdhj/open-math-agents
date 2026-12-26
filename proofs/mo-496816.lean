import OMAStatements.S_mo_496816
import Mathlib

open OMA.S_mo_496816 Real Set in
theorem OMA.solution : type_of% @OMA.S_mo_496816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r₀ t hk hr T
    have e : 2 * k * T = r₀^2 := by simp only [T]; field_simp
    refine ⟨by positivity, by simp [cylRad, e], fun ht => ?_⟩
    have hp : 0 < r₀^2 - 2 * k * t := by rw [sub_pos, ← e]; gcongr
    exact ⟨sqrt_pos.2 hp, ((((hasDerivAt_id t).const_mul (2*k)).const_sub (r₀^2)).sqrt
      hp.ne').congr_deriv (by simp only [id, cylRad]; field_simp)⟩
  · intro r k t hk ht h
    have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => r s ^ 2 + 2 * k * s)
        (2 * r s * deriv r s + 2 * k) s := fun s hs =>
      (((h s hs).1.hasDerivAt.pow 2).add ((hasDerivAt_id s).const_mul (2*k))).congr_deriv (by simp)
    have m := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs' := interior_subset hs
        rw [(hd s hs').deriv]
        obtain ⟨_, hpos, hle⟩ := h s hs'
        have := mul_le_mul_of_nonneg_left hle hpos.le
        have e : r s * (-k / r s) = -k := by field_simp
        nlinarith) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    simp only [mul_zero, add_zero] at m
    refine ⟨by linarith, ?_⟩
    have := (h t (right_mem_Icc.2 ht)).2.1
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [pow_pos this 2]
  · intro c z hc
    have d1 : ∀ u, HasDerivAt (catenoid c) (sinh (u / c)) u := fun u =>
      ((((hasDerivAt_id u).div_const c).cosh).const_mul c).congr_deriv (by simp only [id]; field_simp)
    have e : deriv (catenoid c) = fun u => sinh (u / c) := funext fun u => (d1 u).deriv
    have h2 : HasDerivAt (fun u : ℝ => deriv (catenoid c) u) (cosh (z / c) / c) z := by
      rw [e]
      exact (((hasDerivAt_id z).div_const c).sinh).congr_deriv (by simp only [id]; ring)
    refine ⟨d1 z, h2, ?_, ?_, by simp only [catenoid, neg_div, cosh_neg]⟩
    · rw [h2.deriv, e]
      simp only [catenoid]
      have := cosh_sq (z / c)
      field_simp
      linarith
    · have := mul_lt_mul_of_pos_left
        ((self_lt_sinh_iff.2 (by positivity : (0:ℝ) < 1 / c)).trans (sinh_lt_cosh _)) hc
      rwa [mul_one_div_cancel hc.ne'] at this
  · intro ε hε
    have e : deriv (neckProf ε) = fun z => 6 * ε * z * (1 - z^2)^2 := funext fun z =>
      ((((((hasDerivAt_pow 2 z).const_sub 1).pow 3).const_mul ε).const_sub 1).congr_deriv
        (by push_cast; ring) : HasDerivAt (neckProf ε) (6 * ε * z * (1 - z^2)^2) z).deriv
    have h2 : deriv (fun s : ℝ => deriv (neckProf ε) s) 0 = 6 * ε := by
      rw [e]
      exact (((hasDerivAt_id (0:ℝ)).const_mul (6*ε)).mul
        (((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).pow 2)).deriv.trans (by simp)
    exact ⟨by simp [neckProf], by simp [neckProf], by simp [e], by simp [e], h2,
      by rw [h2]; positivity⟩
