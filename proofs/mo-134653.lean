import OMAStatements.S_mo_134653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 recu
  -- The recurrence lets us move one step from n to m without changing the difference.
  have add (m n : ℕ) : u (m + 1) * u (n + 1) - u m * u n = u (m + n + 2) := by
    induction n generalizing m with
    | zero => simp [recu, h0, h1, mul_comm]
    | succ n ih =>
      rw [Nat.add_succ m n, ← Nat.succ_add m n, ← ih (m + 1), recu m, recu n]
      ring
  rintro (_ | k) hk
  · omega
  rw [Nat.succ_sub_one, sq, sq, add, show 2 * (k + 1) = k + k + 2 by omega]
