import OMAReductions.R_oeis_a064807_R1_H3_R2_H1_R1

-- Credit: @remuonageru

open Finset ArithmeticFunction

private lemma block_bound (n a b : ℕ) (ha : 0 < a) :
    (∑ d ∈ Ico a b, n / d) ≤ (b-a) * (n / a) := by
  calc
    _ ≤ ∑ _d ∈ Ico a b, n / a := by
      refine sum_le_sum fun d hd => (Nat.le_div_iff_mul_le ha).mpr ?_
      exact (Nat.mul_le_mul_left _ (mem_Ico.mp hd).1).trans (Nat.div_mul_le_self n d)
    _ = _ := by rw [sum_const, Nat.card_Ico, smul_eq_mul]

/-- Each full dyadic block contributes at most n. -/
private lemma dyadic_bound (n k : ℕ) :
    (∑ d ∈ Ico 1 (2^k), n / d) ≤ k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 < (2:ℕ)^k := by positivity
    have hb : 2^k ≤ (2:ℕ)^(k+1) := by rw [pow_succ]; omega
    have h := block_bound n (2^k) (2^(k+1)) ha
    rw [show (2:ℕ)^(k+1) - 2^k = 2^k by rw [pow_succ]; omega] at h
    rw [← sum_Ico_consecutive _ (show 1 ≤ 2^k from ha) hb, Nat.succ_mul]
    exact Nat.add_le_add ih (h.trans (Nat.mul_div_le n _))

/-- Complementary divisors form a sub-sum of the first eight blocks
and the short interval from 256 through 300. -/
private lemma sigma_bound (n : ℕ) (hn : 0 < n) (hmax : n ≤ 300) :
    sigma 1 n < 9*n := by
  have sub : n.divisors ⊆ Ico 1 301 := by
    intro d hd
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      lt_of_le_of_lt (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1) (by omega)⟩
  rw [sigma_one_apply, ← Nat.sum_div_divisors n (fun d => d)]
  refine lt_of_le_of_lt (sum_le_sum_of_subset sub) ?_
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 256) (by decide : 256 ≤ 301)]
  have h₁ : (∑ d ∈ Ico 1 256, n / d) ≤ 8*n := dyadic_bound n 8
  have h₂ := block_bound n 256 301 (by decide)
  omega

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H1_R1.H1 := by
  intro n j hmax hn hj h
  have hlt := sigma_bound n hn hmax
  have hle := Nat.mul_le_mul_left n (show 9 ≤ 9*j by omega)
  rw [h] at hlt
  omega
