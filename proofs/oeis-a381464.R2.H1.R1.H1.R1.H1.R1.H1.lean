-- Source: https://oeis.org/A381464
-- Credit: Sudharsan Rajendiran

import OMAReductions.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1

namespace OeisA381464H1

private def noSol (q : ℕ) : Bool :=
  let v := 4 * q * (q + 1) ^ 2 + 1
  let r := Nat.sqrt v
  r * r < v && v < (r + 1) * (r + 1)

private lemma all_noSol : (List.range 301).all (fun q => q < 2 || noSol q) = true := by
  decide +kernel

end OeisA381464H1

open OeisA381464H1

theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro q t hq300 hq2 heq
  exfalso
  have hrow := List.all_eq_true.mp all_noSol q (List.mem_range.mpr (by omega))
  simp only [show ¬ q < 2 by omega, decide_false, Bool.false_or, noSol,
    Bool.and_eq_true, decide_eq_true_eq] at hrow
  have hsq : (2 * t + 1) * (2 * t + 1) = 4 * q * (q + 1) ^ 2 + 1 := by
    have : 4 * (t * (t + 1)) = 4 * (q * (q + 1) ^ 2) := congrArg (4 * ·) heq
    linarith
  set r := Nat.sqrt (4 * q * (q + 1) ^ 2 + 1)
  have hlt1 : r * r < (2 * t + 1) * (2 * t + 1) := hsq ▸ hrow.1
  have hlt2 : (2 * t + 1) * (2 * t + 1) < (r + 1) * (r + 1) := hsq ▸ hrow.2
  by_cases hle : 2 * t + 1 ≤ r
  · have := Nat.mul_le_mul hle hle; omega
  · have hge : r + 1 ≤ 2 * t + 1 := by omega
    have := Nat.mul_le_mul hge hge; omega
