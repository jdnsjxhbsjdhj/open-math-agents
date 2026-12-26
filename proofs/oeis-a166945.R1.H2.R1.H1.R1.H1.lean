import OMAReductions.R_oeis_a166945_R1_H2_R1_H1_R1

-- Step oeis-a166945.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a166945.R1.H2.R1.H1.R1
-- Credit: @erubboli

/-!
A single pass through A166944. The record at index 141 is enough to
exclude every index from 201 to 500 except 315. The same pass checks
the fundamental point at 312. We do not need to assume that 315 itself
is a record.
-/

open OMA.S_oeis_a166945
open OMA.R_oeis_a166945_R1_H2_R1 (recurrence)

namespace RecordWindow

/-- Start at index n with v equal to the previous term. -/
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, n, v =>
    let d := Nat.gcd (if Even n then n else n-2) v
    decide ((n = 141 → d = 139) ∧ (n = 312 → v+d = 624) ∧
      (200 < n → n ≠ 315 → d ≤ 139)) && scan len (n+1) (v+d)

private theorem scan_spec (len n : ℕ) (hn : 2 ≤ n) (h : scan len n (a (n-1)) = true) :
    ∀ j, n ≤ j → j < n+len →
      (j = 141 → diff j = 139) ∧ (j = 312 → a j = 624) ∧
        (200 < j → j ≠ 315 → diff j ≤ 139) := by
  induction len generalizing n with
  | zero => omega
  | succ len ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j hj hi
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa only [diff,recurrence hn,Nat.add_sub_cancel_left] using h.1
    · have step : scan len (n+1) (a (n+1-1)) = true := by
        rw [Nat.add_sub_cancel,recurrence hn]
        exact h.2
      exact ih (n+1) (by omega) step j hlt (by omega)

set_option maxRecDepth 5000 in
private theorem checked : scan 499 2 2 = true := by decide +kernel

theorem fundamental (n : ℕ) (lo : 200 < n) (hi : n ≤ 500)
    (record : ∀ k, 2 ≤ k → k < n → diff k < diff n) :
    ∃ m : ℕ, 6 ∣ m ∧ a m = 2*m ∧ n = m+3 := by
  have cert := scan_spec 499 2 le_rfl checked
  have anchor := (cert 141 (by decide) (by decide)).1 rfl
  have h := record 141 (by decide) (by omega)
  have h315 : n = 315 := by
    by_contra hne
    have bound := (cert n (by omega) (by omega)).2.2 lo hne
    omega
  exact ⟨312,by decide,(cert 312 (by decide) (by decide)).2.1 rfl,h315⟩

end RecordWindow

theorem OMA.solution : OMA.R_oeis_a166945_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi record _
  exact RecordWindow.fundamental n lo hi record
