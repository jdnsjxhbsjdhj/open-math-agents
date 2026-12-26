import OMAReductions.R_mo_496788_R1_H1_R1
import Mathlib

/-!
# A single witness for the even bounds through 311

Use the pair (31,331) from @mattdax's odd-bound proof (#360532).
Mathlib's Lucas–Lehmer theorem proves primality of the Mersenne number.
-/
-- Step mo-496788.R1.H1.R1.H1
-- Credit: @MonMothma1ABY
-- Question by joro, statement by @KIRKR101, reductions by @DevinWatson and @walterreade.

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_mo_496788_R1_H1_R1.H1 := by
  intro B _ hB _
  have hm : Nat.Prime (2 ^ 31 - 1) :=
    lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  refine ⟨31, 331, by decide, by omega, by norm_num, by decide, ?_⟩
  rw [Nat.totient_prime hm]
  decide
