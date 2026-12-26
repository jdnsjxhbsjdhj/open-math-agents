import OMAStatements.S_mo_364681
import Mathlib

-- Problem: mo-364681
-- Upstream: https://mathoverflow.net/questions/364681
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  intro a b u v ha hab huv
  have hb := ha.trans hab
  have hd := sub_pos.mpr hab
  constructor
  · let K := (u - v) * a * b / (b - a)
    have hK : 0 < K := div_pos (mul_pos (mul_pos (sub_pos.mpr huv) ha) hb) hd
    let F := OMA.S_mo_364681.radialPotential a b u v
    have dF (x : ℝ) (hx : 0 < x) : deriv F x = -K / x ^ 2 := by
      have h := ((hasDerivAt_const x ((u - v) * a * b)).div
        ((hasDerivAt_id' x).const_mul (b - a)) (mul_pos hd hx).ne').const_add
          ((v * b - u * a) / (b - a))
      rw [show deriv F x = _ from h.deriv]
      simp only [K]
      field_simp
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_364681.radialPotential
      field_simp
      ring
    · unfold OMA.S_mo_364681.radialPotential
      field_simp
      ring
    · intro x hx
      rw [dF x hx]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hK) (pow_pos hx _)
    · intro x hx
      have he : deriv F =ᶠ[nhds x] (fun y => -K / y ^ 2) :=
        Filter.eventually_of_mem (lt_mem_nhds hx) fun y hy => dF y hy
      have h := (hasDerivAt_const x (-K)).div ((hasDerivAt_id' x).pow 2)
        (pow_pos hx 2).ne'
      change deriv (deriv F) x + 2 / x * deriv F x = 0
      rw [he.deriv_eq, dF x hx, show deriv (fun y => -K / y ^ 2) x = _ from h.deriv]
      simp only [Pi.pow_apply]
      field_simp
      ring
  · intro w hw hw' eq wa wb x hx
    obtain ⟨t, ht, hzero⟩ := exists_deriv_eq_zero hab
      (fun y hy => (hw y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (wa.trans wb.symm)
    let g := fun y : ℝ => y ^ 2 * deriv w y
    have dg (y : ℝ) (hy : 0 < y) : HasDerivAt g 0 y := by
      have h := ((hasDerivAt_id' y).pow 2).mul (hw' y hy).hasDerivAt
      apply HasDerivAt.congr_deriv h
      simp only [Pi.pow_apply]
      have e := eq y hy
      field_simp at e
      linear_combination y * e
    have dw (y : ℝ) (hy : 0 < y) : deriv w y = 0 := by
      have h := isOpen_Ioi.is_const_of_deriv_eq_zero (f := g)
        isPreconnected_Ioi (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (dg z hz).deriv) (Set.mem_Ioi.mpr hy)
        (Set.mem_Ioi.mpr (ha.trans ht.1))
      simpa [g, hzero, hy.ne'] using h
    exact (isOpen_Ioi.is_const_of_deriv_eq_zero (f := w) isPreconnected_Ioi
      (fun z hz => (hw z hz).differentiableWithinAt) (fun z hz => dw z hz)
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr ha)).trans wa
