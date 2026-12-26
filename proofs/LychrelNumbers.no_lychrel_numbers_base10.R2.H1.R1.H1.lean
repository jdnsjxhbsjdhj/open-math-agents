import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1

-- Step LychrelNumbers.no_lychrel_numbers_base10.R2.H1.R1.H1: hypothesis H1 of reduction LychrelNumbers.no_lychrel_numbers_base10.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → 11 ∣ n → IsPalindrome10 n →     (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →     ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] (lychrelStep n))

-- Only n = 55, 66, 77, 88, 99 satisfy the hypotheses; each reaches a palindrome
-- within 6 reverse-and-add steps. Checked as a bounded table by the kernel.
theorem OMA.solution : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H1_R1.H1 := by
  have key : ∀ n < 301, n % 11 = 0 → LychrelNumbers.rev10 n = n →
      (∃ d ∈ List.zipWith (· + ·) (Nat.digits 10 n) (Nat.digits 10 n).reverse, 10 ≤ d) →
      ∃ k < 8, LychrelNumbers.rev10 (LychrelNumbers.lychrelStep^[k] (LychrelNumbers.lychrelStep n))
        = LychrelNumbers.lychrelStep^[k] (LychrelNumbers.lychrelStep n) := by
    decide +kernel
  intro n _ hn h11 hp hd
  obtain ⟨k, -, hk⟩ := key n (by omega) (by omega) hp hd
  exact ⟨k, hk⟩
