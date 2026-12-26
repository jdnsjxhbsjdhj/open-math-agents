import OMAStatements.S_mo_321704
import Mathlib

open OMA.S_mo_321704

theorem OMA.solution : type_of% @OMA.S_mo_321704.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Frobenius indicial roots at z = 0 and z = 1
    intro ρ γ δ
    constructor
    · rw [show ρ * (ρ - 1) + γ * ρ = ρ * (ρ - (1 - γ)) by ring, mul_eq_zero, sub_eq_zero]
    · rw [show ρ * (ρ - 1) + δ * ρ = ρ * (ρ - (1 - δ)) by ring, mul_eq_zero, sub_eq_zero]
  · -- (2) Irregular-singularity exponential characteristic roots at infinity
    intro μ p
    rw [show μ ^ 2 + 4 * p * μ = μ * (μ - (-4 * p)) by ring, mul_eq_zero, sub_eq_zero]
  · -- (3) Constant solution y = 1 for alpha = sigma = 0
    intro p γ δ z _ _; simp [cheQ]
  · -- (4) Degeneration at p = 0 to Gauss hypergeometric equation
    intro γ δ σ z hz0 hz1
    have hzm : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    unfold cheCoeff cheQ
    constructor <;> field_simp [hz0, hzm] <;> ring
  · -- (5) Exact Abel-Wronskian formula satisfies W' + cheCoeff * W = 0 on (1, infty)
    intro p γ δ C z hz1
    have hz0 : 0 < z := by linarith
    have hzm : 0 < z - 1 := by linarith
    have hd_exp : HasDerivAt (fun s => C * Real.exp (-4 * p * s))
        (-4 * p * (C * Real.exp (-4 * p * z))) z := by
      have hl : HasDerivAt (fun s => -4 * p * s) (-4 * p) z :=
        ((hasDerivAt_id z).const_mul (-4 * p)).congr_deriv (mul_one _)
      exact (hl.exp.const_mul C).congr_deriv (by ring)
    have hd_z : HasDerivAt (fun s => s ^ (-γ)) ((-γ / z) * z ^ (-γ)) z := by
      have h := Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hz0.ne')
      refine h.congr_deriv ?_
      rw [Real.rpow_sub hz0, Real.rpow_one]
      field_simp [hz0.ne']
    have hd_zm : HasDerivAt (fun s => (s - 1) ^ (-δ)) ((-δ / (z - 1)) * (z - 1) ^ (-δ)) z := by
      have hs : HasDerivAt (fun s : ℝ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
      have h := (Real.hasDerivAt_rpow_const (p := -δ) (Or.inl hzm.ne')).comp z hs
      refine h.congr_deriv ?_
      rw [Real.rpow_sub hzm, Real.rpow_one]
      field_simp [hzm.ne']
    have hdW : HasDerivAt (cheWronsk p γ δ C) (-(cheCoeff p γ δ z * cheWronsk p γ δ C z)) z := by
      have h := (hd_exp.mul hd_z).mul hd_zm
      unfold cheWronsk cheCoeff
      refine h.congr_deriv ?_
      simp only [Pi.mul_apply]
      ring
    rw [hdW.deriv]; ring
  · -- (6) Wronskian ODE from any two CHE solutions
    intro p α σ γ δ z y1 y1' y1'' y2 y2' y2'' h1 h2
    linear_combination y1 * h2 - y2 * h1
