import OMAStatements.S_mo_72522
import Mathlib

open OMA.S_mo_72522 in
theorem OMA.solution : type_of% @OMA.S_mo_72522.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pants decomposition counts
    intros; omega
  · -- (2) twist-matrix identities: reduce to entries, then compute
    intros
    simp only [← Matrix.ext_iff, Matrix.det_fin_two, Matrix.mul_apply]
    simp [twistMat, ← Real.exp_add]
    ring_nf
    trivial
  · -- (3) trace = 2 cosh(l/2); cosh is injective on [0, ∞)
    intro a b ha hb
    have t (l : ℝ) : Matrix.trace (twistMat l) = 2 * Real.cosh (l / 2) := by
      simp [Matrix.trace, Matrix.diag, twistMat, Real.cosh_eq]; ring
    simp [t, ha.ne', Real.cosh_injOn.eq_iff (half_pos ha).le (half_pos hb).le]
  · -- (4) one-sided derivative extension on each side of 0, glued together
    intro f L c d l
    simpa using (hasDerivWithinAt_Iic_of_tendsto_deriv (fun x h => h.differentiableWithinAt)
      c.continuousWithinAt (nhdsLT_le_nhdsNE 0 d) (l.mono_left (nhdsLT_le_nhdsNE 0))).union
      (hasDerivWithinAt_Ici_of_tendsto_deriv (fun x h => h.differentiableWithinAt)
      c.continuousWithinAt (nhdsGT_le_nhdsNE 0 d) (l.mono_left (nhdsGT_le_nhdsNE 0)))
