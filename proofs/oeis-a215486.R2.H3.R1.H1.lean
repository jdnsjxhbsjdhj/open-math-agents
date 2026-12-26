import OMAReductions.R_oeis_a215486_R2_H3_R1

-- Step oeis-a215486.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a215486.R2.H3.R1
-- H1 := ∀ n : ℕ, 400 < n → n ≤ 700 → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 2 →     (n - 1) % Nat.totient n ≠ 0
-- Proof: kernel check over 400 < n ≤ 700 that either φ(n) ∤ n - 1 or φ(n) = n - 1 (then n is prime).

theorem OMA.solution : OMA.R_oeis_a215486_R2_H3_R1.H1 := by
  have key : ∀ n, n < 701 → 400 < n → n % 2 = 1 → n % 3 = 2 →
      (n - 1) % Nat.totient n ≠ 0 ∨ Nat.totient n = n - 1 := by
    decide +kernel
  intro n h1 h2 ho hp _ h3
  rcases key n (by omega) h1 (Nat.odd_iff.mp ho) h3 with h | h
  · exact h
  · exact absurd ((Nat.totient_eq_iff_prime (by omega)).mp h) hp
