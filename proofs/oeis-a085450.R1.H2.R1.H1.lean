import OMAReductions.R_oeis_a085450_R1_H2_R1
import Mathlib

open OMA.S_oeis_a085450

private lemma nth_prime_eq {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma pr_1 : pr 1 = 2 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_2 : pr 2 = 3 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_3 : pr 3 = 5 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_4 : pr 4 = 7 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_5 : pr 5 = 11 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_6 : pr 6 = 13 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_7 : pr 7 = 17 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_8 : pr 8 = 19 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_9 : pr 9 = 23 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_10 : pr 10 = 29 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_11 : pr 11 = 31 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_12 : pr 12 = 37 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_13 : pr 13 = 41 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_14 : pr 14 = 43 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_15 : pr 15 = 47 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_16 : pr 16 = 53 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_17 : pr 17 = 59 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_18 : pr 18 = 61 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_19 : pr 19 = 67 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_20 : pr 20 = 71 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_21 : pr 21 = 73 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_22 : pr 22 = 79 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_23 : pr 23 = 83 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_24 : pr 24 = 89 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)
private lemma pr_25 : pr 25 = 97 := nth_prime_eq (by norm_num) (by simp only [Nat.count_succ, Nat.count_zero]; norm_num)

private lemma pow20_coprime_mod25 (a : ℕ) (ha : a % 5 ≠ 0) : a ^ 20 % 25 = 1 := by
  have hdec : ∀ r ∈ Finset.range 25, r % 5 ≠ 0 → r ^ 20 % 25 = 1 := by decide
  have hmod5 : (a % 25) % 5 ≠ 0 := by omega
  rw [Nat.pow_mod]
  exact hdec (a % 25) (Finset.mem_range.mpr (Nat.mod_lt a (by decide))) hmod5

private lemma pow_period20_coprime (a : ℕ) (ha : a % 5 ≠ 0) :
    ∀ q r : ℕ, a ^ (20 * q + r) % 25 = a ^ r % 25
  | 0, r => by simp
  | q + 1, r => by
    have heq : 20 * (q + 1) + r = (20 * q + r) + 20 := by omega
    rw [heq, pow_add, Nat.mul_mod, pow20_coprime_mod25 a ha, mul_one, Nat.mod_mod,
        pow_period20_coprime a ha q r]

private lemma prime25_pow_shift (p n : ℕ) (hn : 2 ≤ n) (hp : p = 5 ∨ p % 5 ≠ 0) :
    p ^ n % 25 = p ^ (n % 20 + 20) % 25 := by
  rcases hp with rfl | hcop
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 2 := ⟨n - 2, by omega⟩
    have h1 : 5 ^ (t + 2) % 25 = 0 := by
      rw [pow_add, Nat.mul_mod]
      norm_num
    obtain ⟨u, hu⟩ : ∃ u : ℕ, (t + 2) % 20 + 20 = u + 2 := ⟨(t + 2) % 20 + 18, by omega⟩
    have h2 : 5 ^ ((t + 2) % 20 + 20) % 25 = 0 := by
      rw [hu, pow_add, Nat.mul_mod]
      norm_num
    omega
  · have hn_eq : n = 20 * (n / 20) + n % 20 := (Nat.div_add_mod n 20).symm
    have hleft : p ^ n % 25 = p ^ (n % 20) % 25 := by
      conv_lhs => rw [hn_eq]
      exact pow_period20_coprime p hcop (n / 20) (n % 20)
    have hright : p ^ (n % 20 + 20) % 25 = p ^ (n % 20) % 25 := by
      have heq : n % 20 + 20 = 20 * 1 + n % 20 := by omega
      rw [heq]
      exact pow_period20_coprime p hcop 1 (n % 20)
    omega

theorem OMA.solution : OMA.R_oeis_a085450_R1_H2_R1.H1 := by
  intro n hn hmem
  have hicc : (Finset.Icc 1 25 : Finset ℕ) =
      ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25} : Finset ℕ) := by decide
  have hexp : (∑ k ∈ Finset.Icc 1 25, pr k ^ n) % 25 =
      (∑ k ∈ Finset.Icc 1 25, pr k ^ (n % 20 + 20)) % 25 := by
    rw [hicc]
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    refine congrArg (· % 25) (Finset.sum_congr rfl fun k hk => ?_)
    have hpk : pr k = 5 ∨ (pr k) % 5 ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals (simp only [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]; decide)
    exact prime25_pow_shift (pr k) n (by omega) hpk
  apply Nat.dvd_of_mod_eq_zero
  rw [hexp, hicc]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h3 | h5 | h7 | h11 | h15 | h19
  · rw [h3]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
  · rw [h5]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
  · rw [h7]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
  · rw [h11]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
  · rw [h15]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
  · rw [h19]; simp [pr_1, pr_2, pr_3, pr_4, pr_5, pr_6, pr_7, pr_8, pr_9, pr_10, pr_11, pr_12, pr_13, pr_14, pr_15, pr_16, pr_17, pr_18, pr_19, pr_20, pr_21, pr_22, pr_23, pr_24, pr_25]
