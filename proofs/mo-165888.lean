import OMAStatements.S_mo_165888
import Mathlib

open OMA.S_mo_165888

theorem OMA.solution : type_of% @OMA.S_mo_165888.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Cartan magic formula for Liouville vector field
    intro V _ d iZ θ h0 h1
    exact ⟨by rw [h0, map_zero, zero_add, h1], by rw [h1]⟩
  · -- (2a) Symplectization scaling d/dr (e^r alpha) = e^r alpha
    intro r α
    exact ⟨by simp [((Real.hasDerivAt_exp r).mul_const α).deriv], Real.exp_pos r⟩
  · -- (2b)-(4) Quadratic Hamiltonian, action positivity, and conical condition
    intro ρ α c
    have hdH : ∀ s : ℝ, deriv (fun t : ℝ => t ^ 2) s = 2 * s := fun s => by
      simp [(hasDerivAt_pow 2 s).deriv]
    have hd2H : deriv (deriv (fun t : ℝ => t ^ 2)) ρ = 2 := by
      have hfn : deriv (fun t : ℝ => t ^ 2) = fun s => 2 * s := funext hdH
      rw [hfn]; simp [((hasDerivAt_id' ρ).const_mul 2).deriv]
    have hdHc : deriv (fun t : ℝ => t ^ 2 + c * t) ρ = 2 * ρ + c := by
      have h1 := hasDerivAt_pow 2 ρ
      have h2 := (hasDerivAt_id' ρ).const_mul c
      rw [(h1.fun_add h2).deriv]; ring
    refine ⟨⟨hdH ρ, hd2H, by ring⟩, fun hρ => ?_, fun hρ => mul_eq_zero_iff_left hρ.ne'⟩
    rw [hdHc]
    exact ⟨by nlinarith, rfl⟩
  · -- (4b) Slope 2 * rho -> +infty
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
