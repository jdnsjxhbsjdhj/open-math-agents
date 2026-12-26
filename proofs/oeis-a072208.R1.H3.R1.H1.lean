import OMAReductions.R_oeis_a072208_R1_H3_R1

-- Step oeis-a072208.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a072208.R1.H3.R1
-- Credit: @MonMothma1ABY
-- Source: Shyam Sunder Gupta, OEIS A072208. Statement by @Dugongue.
-- The window is from @julianibarz's reduction, and @walterreade split
-- the tail at 11000 (receipt 134230). The recursive block count and
-- interval check adapt @ierdnadev-cmd's PR #292649 for the earlier range
-- (blob a16b07bd9701de03ed3e0bb40f2a70204af493ed), which in turn uses
-- @julianibarz's split at powers of ten in proofs/oeis-a072208.R1.H2.lean.

namespace FactorialWindow
open Nat OMA.R_oeis_a072208_R1

/-- Count eights in the lowest 2^d decimal digits by halving the window. -/
private def eights (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => cond (Nat.beq (Nat.mod n 10) 8) 1 0)
    (fun j r n => Nat.add (r (Nat.mod n (Nat.pow 10 (Nat.pow 2 j))))
      (r (Nat.div n (Nat.pow 10 (Nat.pow 2 j))))) d

private lemma eights_le (d n : ℕ) : eights d n ≤ (digits 10 n).count 8 := by
  induction d generalizing n with
  | zero =>
    have h := count_eights_split n 1
    change cond (Nat.beq (n % 10) 8) 1 0 ≤ _
    cases e : Nat.beq (n % 10) 8
    · exact Nat.zero_le _
    · rw [h, pow_one, Nat.eq_of_beq_eq_true e]
      simp
  | succ d ih =>
    rw [count_eights_split n (2 ^ d)]
    exact Nat.add_le_add (ih _) (ih _)

private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k =>
    Nat.ble 75 (eights 10 (k ! / 10 ^ (k / 4) % 10 ^ 1024)) && check n (k + 1)

private lemma checked : ∀ n k, check n k → ∀ j, k ≤ j → j < k + n →
    75 ≤ (digits 10 (j ! / 10 ^ (j / 4) % 10 ^ 1024)).count 8
  | 0, _, _, _, _, _ => by omega
  | n + 1, k, h, j, a, b => by
    simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
    rcases a.eq_or_lt with rfl | a
    · exact h.1.trans (eights_le _ _)
    · exact checked n (k + 1) h.2 j a (by omega)

-- Eleven disjoint blocks of 91 indices cover 10000 through 11000 inclusive.
set_option maxHeartbeats 4000000 in
private lemma certificates (i : ℕ) (h : i < 11) : check 91 (10000 + 91 * i) := by
  interval_cases i <;> decide +kernel

lemma lower {k : ℕ} (a : 10000 ≤ k) (b : k ≤ 11000) :
    75 ≤ (digits 10 (k ! / 10 ^ (k / 4) % 10 ^ 1024)).count 8 :=
  checked _ _ (certificates ((k - 10000) / 91) (by omega)) k (by omega) (by omega)

end FactorialWindow

theorem OMA.solution : OMA.R_oeis_a072208_R1_H3_R1.H1 := by
  intro k a b h
  have := FactorialWindow.lower a b
  omega
