import OMAReductions.R_Erdos249_erdos_249_R1_H2_R2

-- Step Erdos249.erdos_249.R1.H2.R2.H1: hypothesis H1 of reduction Erdos249.erdos_249.R1.H2.R2
-- Credit: @derek1403
-- Induction on k, using P(m+1) = 2 P(m) + f(m+1) for P(m) = sum_{n <= m} f n 2^(m-n),
-- and the same one-step recursion for the reindexed tail block.

open scoped Nat in
theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos249_erdos_249_R1_H2_R2.H1
  have step : ∀ (f : ℕ → ℕ) (m : ℕ), (∑ n ∈ Finset.range (m + 1 + 1), f n * 2 ^ (m + 1 - n)) =
      2 * (∑ n ∈ Finset.range (m + 1), f n * 2 ^ (m - n)) + f (m + 1) := by
    intro f m
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ]
    ring
  have tail : ∀ (g : ℕ → ℕ) (k : ℕ), (∑ i ∈ Finset.range (k + 1), g i * 2 ^ (k + 1 - 1 - i)) =
      2 * (∑ i ∈ Finset.range k, g i * 2 ^ (k - 1 - i)) + g k := by
    intro g k
    rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, pow_succ]
    ring
  intro a k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) + 1 = (a + k) + 1 + 1 by omega, show a + (k + 1) = a + k + 1 by omega,
      step, ih, tail (fun i => φ (a + 1 + i)) k, pow_succ]
    rw [show a + 1 + k = a + k + 1 by omega]
    ring
