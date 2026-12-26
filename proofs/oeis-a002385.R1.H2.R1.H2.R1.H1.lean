import OMAReductions.R_oeis_a002385_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a002385.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a002385.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ p : ℕ, 100 ≤ p → p ≤ 400 → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →     Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →     (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →     (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

namespace PrimeIndexDigits

private theorem noGap (p : ℕ) (hl : 100 ≤ p) (hu : p ≤ 400) : ¬ (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 := by
  intro h
  have hlen : (Nat.digits 10 p).length ≤ 3 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr (by norm_num; omega)
  have hshort : (Nat.digits 10 p.primeCounting).length ≤ 1 := by omega
  have hlt : p.primeCounting < 10 :=
    (Nat.digits_length_le_iff (k := 1) (by decide : 1 < 10) p.primeCounting).mp hshort
  have hlow : 10 ≤ p.primeCounting :=
    le_trans (show 10 ≤ Nat.primeCounting 30 by decide +kernel)
      (Nat.monotone_primeCounting (by omega : 30 ≤ p))
  exact (not_lt_of_ge hlow) hlt

end PrimeIndexDigits

theorem OMA.solution : OMA.R_oeis_a002385_R1_H2_R1_H2_R1.H1 := by
  intro p hl hu _ _ _ _ _ h
  exact PrimeIndexDigits.noGap p hl hu h

