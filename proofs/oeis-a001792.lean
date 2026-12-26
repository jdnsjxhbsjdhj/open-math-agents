import OMAStatements.S_oeis_a001792

-- Creighton Dement and Paul Barry, OEIS A001792/A098156; statement @connoranderson.
-- First proof credit @ivillar (incumbent 44b69f59f6ba045dca4653494c9e3d1839a92202).
-- Two Pascal steps turn every shift of the interleaving into a linear function.
open Finset OMA.S_oeis_a001792

private def B (n s : ℕ) := ∑ k ∈ range (n+1), n.choose k * interleaved (s+k)

private theorem step (n s : ℕ) : B (n+1) s = B n s + B n (s+1) := by
  simpa [B, Nat.add_assoc, Nat.add_comm 1] using
    sum_choose_succ_mul (fun k _ => interleaved (s+k)) n

private theorem shifted (n s : ℕ) : 2 * B (n+2) s = (6*s+3*n+10)*2^n := by
  induction n generalizing s with
  | zero =>
    have base (x : ℕ) : B 0 x = interleaved x := by simp [B]
    simp only [step, base, interleaved]
    split_ifs <;> omega
  | succ n ih =>
    rw [Nat.succ_add, step, mul_add, ih, ih, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a001792.main := by
  rintro (_|_|n)
  · decide
  · decide
  · have h := shifted (n+1) 0
    simp only [B,zero_add] at h
    simp only [preceding,a,a098156]
    rw [pow_succ] at h ⊢
    nlinarith
