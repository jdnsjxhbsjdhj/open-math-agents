import OMAReductions.R_oeis_a103469_R1_H2_R2

-- Proof of OMA.R_oeis_a103469_R1_H2_R2.H1:
-- For every n > 3, #{v : Fin n | step (v+1) ≤ n} = n/2 + (((n-1)/3)+1)/2.
-- Count the indices below m first (odd k qualify while k < 2n, even k iff k < (n-1)/3),
-- by induction on m with n fixed, then take m = n.

theorem OMA.solution : OMA.R_oeis_a103469_R1_H2_R2.H1 := by
  open OMA.S_oeis_a103469 Finset in
  intro n _
  have h (m) : ∑ k ∈ range m, (if step (k + 1) ≤ n then 1 else 0) =
      min (m / 2) n + (min m ((n - 1) / 3) + 1) / 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      simp only [step, Nat.even_iff]
      split_ifs <;> omega
  simp only [sum_range] at h
  rw [card_filter, h]
  omega
