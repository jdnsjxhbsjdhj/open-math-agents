import OMAReductions.R_oeis_a002385_R3_H1_R1

-- Step oeis-a002385.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a002385.R3.H1.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, 100 ≤ p → p ≤ 400 → (Nat.digits 10 p).length < 1500 →     (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →     ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

-- For 100 ≤ p ≤ 400 the index π(p) lies in [25, 78]; no number there is a palindromic prime.
theorem OMA.solution : OMA.R_oeis_a002385_R3_H1_R1.H1 := by
  intro p hl hu _ _ ⟨_, hq⟩
  have h1 : 25 ≤ p.primeCounting :=
    le_trans (show 25 ≤ Nat.primeCounting 100 by decide +kernel) (Nat.monotone_primeCounting hl)
  have h2 : p.primeCounting ≤ 78 :=
    le_trans (Nat.monotone_primeCounting hu) (show Nat.primeCounting 400 ≤ 78 by decide +kernel)
  obtain ⟨hqp, hqpal⟩ := hq
  rw [List.Palindrome.iff_reverse_eq] at hqpal
  generalize p.primeCounting = q at *
  interval_cases q <;> (revert hqp hqpal; norm_num)
