import OMAReductions.R_mo_273976_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of mo-273976.R1.H2.R2.H1.R1.H1

For `exp = 2`, the bound `divisor * (2 * exp * divisor + 1) ≤ 2 ^ exp - 1 = 3` contradicts
`divisor ≥ 2` for any prime `divisor`.
-/

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H1_R1.H1 := by
  intro exp divisor factor _ hexp hpd _ _ _ _ hbound _
  subst exp
  norm_num at hbound
  nlinarith [hpd.two_le]
