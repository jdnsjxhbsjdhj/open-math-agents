import OMAStatements.S_mo_450479
import Mathlib

open OMA.S_mo_450479

theorem OMA.solution : type_of% @OMA.S_mo_450479.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Tangent weak-form and normal projection
    intro L u dtU lapU φ gradSq hnorm hpde htan
    rw [hpde]
    exact ⟨by rw [smul_dotProduct, htan, smul_eq_mul, mul_zero],
      by rw [dotProduct_smul, hnorm, smul_eq_mul, mul_one]⟩
  · -- (1b) Radial defect equation for w = |u|^2 - 1
    intro L u dtU lapU gradSq hpde
    rw [hpde, dotProduct_smul, smul_eq_mul]
    ring
  · -- (2) Dirichlet energy dissipation identity
    intro L u dtU uxx g horth hpde
    have heq : uxx ⬝ᵥ dtU = dtU ⬝ᵥ dtU := by
      have huxx : uxx = dtU - g • u := eq_sub_of_add_eq hpde.symm
      rw [huxx, sub_dotProduct, smul_dotProduct, horth, smul_eq_mul, mul_zero, sub_zero]
    exact ⟨heq, by rw [heq]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (dtU i)⟩
  · -- (3) Parabolic energy scaling lam^{2-n}
    intro n lam hlam
    refine ⟨?_, fun hn => by subst hn; simp⟩
    have h := zpow_add₀ hlam.ne' 2 (-(n : ℤ))
    have h2 : lam ^ (2 : ℤ) = lam ^ (2 : ℕ) := by norm_cast
    rw [← h2, ← h]; congr 1
  · -- (4) Chain rule for time rescaling f(lam^2 t)
    intro f lam t hf
    have hlin : HasDerivAt (fun s : ℝ => lam ^ 2 * s) (lam ^ 2) t := by
      simpa using (hasDerivAt_id' t).const_mul (lam ^ 2)
    have hcomp : HasDerivAt (fun s => f (lam ^ 2 * s)) (deriv f (lam ^ 2 * t) * lam ^ 2) t :=
      hf.hasDerivAt.comp t hlin
    rw [hcomp.deriv, mul_comm]
