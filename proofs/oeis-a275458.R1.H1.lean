import OMAReductions.R_oeis_a275458_R1

section

open Finset Nat

def A2P (d a n : ℕ) : ℕ := ∏ k ∈ range n, (d * k + a)

lemma A2P_succ (d a n : ℕ) : A2P d a (n + 1) = A2P d a n * (d * n + a) := prod_range_succ _ _

@[simp] lemma A2P_ne (d a n : ℕ) (h : 0 < a) : A2P d a n ≠ 0 := (prod_pos fun k _ => by omega).ne'

@[simp] lemma A2F (n : ℕ) : n ! ≠ 0 := factorial_ne_zero n

lemma A2cnt {q c a r n : ℕ} (hc : Coprime c q) (hr : r < q) (h : q ∣ c * r + a) :
    #{k ∈ range n | q ∣ c * k + a} = n / q + if r < n % q then 1 else 0 := by
  rw [← mod_eq_of_lt hr, ← count_modEq_card n (by omega), count_eq_card_filter_range]
  exact congr_arg _ (filter_congr fun k _ => ⟨fun hk => ModEq.cancel_left_of_coprime hc.symm
    (ModEq.add_right_cancel' a ((modEq_zero_iff_dvd.2 hk).trans (modEq_zero_iff_dvd.2 h).symm)),
    fun hk => (((hk.mul_left c).add_right a).dvd_iff dvd_rfl).2 h⟩)

lemma A2perq (n : ℕ) {q : ℕ} (hc : Coprime 3 q) :
    #{k ∈ range n | q ∣ 3 * k + 2} + 2 * (n / q) ≤
      #{k ∈ range n | q ∣ 9 * k + 4} + #{k ∈ range n | q ∣ 9 * k + 5} +
        #{k ∈ range n | q ∣ 9 * k + 7} := by
  obtain ⟨r4, r5, r7, r6, t4, t5, t7, t6, d4, d5, d7, d6, h4, h5, h7, h6, h⟩ :
      ∃ r4 r5 r7 r6 t4 t5 t7 t6, 9 * r4 + 4 = q * t4 ∧ 9 * r5 + 5 = q * t5 ∧ 9 * r7 + 7 = q * t7 ∧
        3 * r6 + 2 = q * t6 ∧ r4 < q ∧ r5 < q ∧ r7 < q ∧ r6 < q ∧ (r4 ≤ r6 ∨ r5 ≤ r6 ∨ r7 ≤ r6) := by
    have := hc.eq_one_of_dvd
    obtain ⟨m, h | h | h | h | h | h⟩ : ∃ m, q = 9 * m + 1 ∨ q = 9 * m + 2 ∨ q = 9 * m + 4 ∨
      q = 9 * m + 5 ∨ q = 9 * m + 7 ∨ q = 9 * m + 8 := ⟨q / 9, by omega⟩
    · exact ⟨4 * m, 5 * m, 7 * m, 6 * m, 4, 5, 7, 2, by omega⟩
    · exact ⟨2 * m, 7 * m + 1, 8 * m + 1, 3 * m, 2, 7, 8, 1, by omega⟩
    · exact ⟨m, 8 * m + 3, 4 * m + 1, 6 * m + 2, 1, 8, 4, 2, by omega⟩
    · exact ⟨8 * m + 4, m, 5 * m + 2, 3 * m + 1, 8, 1, 5, 1, by omega⟩
    · exact ⟨7 * m + 5, 2 * m + 1, m, 6 * m + 4, 7, 2, 1, 2, by omega⟩
    · exact ⟨5 * m + 4, 4 * m + 3, 2 * m + 1, 3 * m + 2, 5, 4, 2, 1, by omega⟩
  have h9 : Coprime 9 q := hc.mul_left hc
  rw [A2cnt hc h6 ⟨_, d6⟩, A2cnt h9 h4 ⟨_, d4⟩, A2cnt h9 h5 ⟨_, d5⟩, A2cnt h9 h7 ⟨_, d7⟩]
  split_ifs <;> omega

lemma A2fac {p : ℕ} (hp : p.Prime) (d a n : ℕ) (h : d ≤ 9 ∧ 0 < a ∧ a ≤ 8) :
    (A2P d a n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8), #{k ∈ range n | p ^ j ∣ d * k + a} := by
  rw [A2P, factorization_prod fun k _ => by omega, Finsupp.finsetSum_apply]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  have := Nat.mul_le_mul_right k h.1
  have := Nat.lt_pow_self (n := 9 * n + 8) hp.one_lt
  rw [factorization_eq_card_pow_dvd_of_lt (b := 9 * n + 8) hp (by omega) (by omega), card_filter]

lemma A2dvd (n : ℕ) : A2P 3 2 n * n ! ^ 2 ∣ 3 ^ n * A2P 9 4 n * A2P 9 5 n * A2P 9 7 n := by
  rw [← factorization_prime_le_iff_dvd (by simp) (by simp)]
  intro p hp
  have := Fact.mk hp
  simp
  by_cases h : 3 = p
  · subst h
    have := sub_one_mul_padicValNat_factorial (p := 3) n
    rw [← factorization_def _ hp] at this
    have := factorization_eq_zero_of_not_dvd (p := 3) (n := A2P 3 2 n) fun h => by
      obtain ⟨k, -, hk⟩ := hp.prime.exists_mem_finset_dvd h; omega
    rw [hp.factorization_self]
    omega
  · have := A2fac hp 3 2 n (by norm_num)
    have := A2fac hp 9 4 n (by norm_num)
    have := A2fac hp 9 5 n (by norm_num)
    have := A2fac hp 9 7 n (by norm_num)
    have := (factorization_def _ hp).trans
      (padicValNat_factorial (n := n) (b := 9 * n + 8) (by have := log_le_self p n; omega))
    have := sum_le_sum fun j (_ : j ∈ Ico 1 (9 * n + 8)) =>
      A2perq n (((coprime_primes prime_three hp).2 h).pow_right j)
    simp only [sum_add_distrib, ← mul_sum] at this
    omega

theorem OMA.solution : OMA.R_oeis_a275458_R1.H1 := by
  intro b hb0 hrec n
  have key : ∀ n, ((A2P 3 2 n * n ! ^ 2 : ℕ) : ℚ) * b n =
      (3 ^ n * A2P 9 4 n * A2P 9 5 n * A2P 9 7 n : ℕ) := by
    intro n
    induction n with
    | zero => simp [A2P, hb0]
    | succ m ih =>
      simp only [A2P_succ, factorial_succ]
      push_cast at *
      linear_combination (A2P 3 2 m * m ! ^ 2 : ℚ) * hrec m +
        3 * (9 * m + 4 : ℚ) * (9 * m + 5) * (9 * m + 7) * ih
  obtain ⟨c, hc⟩ := A2dvd n
  have := key n
  rw [hc] at this
  push_cast at this
  exact ⟨c, by exact_mod_cast (mul_left_cancel₀ (by simp) this).symm⟩

end
