import OMAStatements.S_oeis_a000232

-- First proof: @SSmurf (#41926). Lean statement: @luciusacarr (#36126).
open OMA.S_oeis_a000232 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000232.main := by
  intro h n p
  -- Taking differences switches the parity of the whole tail just once.
  have q (m k : ℕ) (b : 1 ≤ k) : Odd (T m k) ↔ (k = 1 ↔ m ≠ 0) := by
    induction m generalizing k with
    | zero =>
      rw [T, Int.odd_coe_nat, (Nat.prime_nth_prime _).odd_iff]
      have e := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).lt_iff_lt
        (a := 0) (b := k - 1)
      rw [Nat.nth_prime_zero_eq_two] at e
      omega
    | succ m f =>
      rw [T, odd_abs, Int.odd_sub, ← Int.not_odd_iff_even, f (k+1) (by omega), f k b]
      omega
  obtain _ | n := n
  · omega
  obtain ⟨c, hc⟩ := (q (n+1) 1 le_rfl).2 (by simp)
  have o : 0 ≤ T (n+1) 1 := abs_nonneg _
  by_contra e
  have l := Nat.sInf_le (s := {k : ℕ | 1 ≤ k ∧ 2 < T (n+1) k}) (m := 1) ⟨le_rfl, by omega⟩
  specialize h (n+1) p
  unfold a at h
  omega
