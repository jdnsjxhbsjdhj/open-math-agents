import OMAReductions.R_oeis_a259504_R1_H2_R1

-- Step oeis-a259504.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

open ArithmeticFunction

private lemma prime_1051 : Nat.Prime 1051 := by decide +kernel
private lemma prime_31 : Nat.Prime 31 := by decide +kernel
private lemma prime_113 : Nat.Prime 113 := by decide +kernel
private lemma prime_3 : Nat.Prime 3 := by decide +kernel
private lemma prime_467 : Nat.Prime 467 := by decide +kernel

private lemma card_3503 : cardFactors 3503 = 2 := by
  rw [show (3503 : ℕ) = 31 * 113 by norm_num,
      cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime prime_31, cardFactors_apply_prime prime_113]

private lemma card_1401 : cardFactors 1401 = 2 := by
  rw [show (1401 : ℕ) = 3 * 467 by norm_num,
      cardFactors_mul (by norm_num) (by norm_num),
      cardFactors_apply_prime prime_3, cardFactors_apply_prime prime_467]

theorem OMA.solution : OMA.R_oeis_a259504_R1_H2_R1.H1 := by
  intro B hB
  refine ⟨{350}, fun _ => (1 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact ⟨by omega, by norm_num⟩
  · simp only [Finset.sum_singleton]
    rw [show 3 * 350 + 1 = 1051 by norm_num, if_pos prime_1051]
    norm_num
  · simp only [Finset.sum_singleton]
    rw [show 10 * 350 + 3 = 3503 by norm_num, if_pos card_3503]
    norm_num
  · simp only [Finset.sum_singleton]
    rw [show 4 * 350 + 1 = 1401 by norm_num, if_pos card_1401]
    norm_num
