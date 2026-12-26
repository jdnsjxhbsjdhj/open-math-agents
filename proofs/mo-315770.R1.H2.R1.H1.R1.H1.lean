import OMAReductions.R_mo_315770_R1_H2_R1_H1_R1

-- Step mo-315770.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-315770.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → (∀ p k : ℕ, p.Prime → n ≠ p ^ k) →     (∀ p : ℕ, p.Prime → (p ^ (n + 1).factorization p) ^ 2 ≤ n + 1) → ¬ Squarefree n →     (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ n = p ^ 2 * r) →     ∃ d₀ ∈ n.divisors, ∃ p a : ℕ, p.Prime ∧ p ^ a ∣ d₀ + 1 ∧       ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1
-- Every n in 1..300 has such a witness (the extra hypotheses are not needed); checked by decide +kernel.

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_mo_315770_R1_H2_R1_H1_R1.H1 := by
  have key : ∀ n < 301, 0 < n → ∃ d₀ ∈ n.divisors, ∃ p < 140, p.Prime ∧ ∃ a < 5,
      p ^ a ∣ d₀ + 1 ∧ ∀ d ∈ n.divisors, d ≠ d₀ → ¬ p ^ a ∣ d + 1 := by
    decide +kernel
  intro n h0 h300 _ _ _ _
  obtain ⟨d₀, hd, p, -, hp, a, -, h1, h2⟩ := key n (by omega) h0
  exact ⟨d₀, hd, p, a, hp, h1, h2⟩
