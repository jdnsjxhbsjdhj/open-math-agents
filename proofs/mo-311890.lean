import OMAStatements.S_mo_311890
import Mathlib

open Filter Topology OMA.S_mo_311890 in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  have hc : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  have hd1 : ∀ x, HasDerivAt Q (-Real.sinh x / Real.cosh x ^ 2) x := by
    intro x
    exact (Real.hasDerivAt_cosh x).inv (hc x)
  have hderiv : deriv Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
    funext fun x => (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x => -Real.sinh x / Real.cosh x ^ 2)
      ((2 * Real.sinh x ^ 2 - Real.cosh x ^ 2) / Real.cosh x ^ 3) x := by
    intro x
    have h := ((Real.hasDerivAt_sinh x).neg).div ((Real.hasDerivAt_cosh x).pow 2)
      (pow_ne_zero 2 (hc x))
    refine HasDerivAt.congr_deriv h ?_
    have := hc x
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.pow_apply, Pi.neg_apply]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv hc
  · intro x
    rw [hderiv, (hd2 x).deriv]
    simp only [Q]
    rw [Real.sinh_sq]
    have := hc x
    field_simp
    ring
  · rw [hderiv]; simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · have h1 : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_)
        (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      rw [Real.cosh_eq]
      have := Real.exp_pos (-x)
      linarith
    exact tendsto_inv_atTop_zero.comp h1
