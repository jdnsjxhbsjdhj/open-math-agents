import OMAStatements.S_oeis_a073825

/-!
Reduction `oeis-a073825.R1` of the conjecture that `S(n) = ∑_{k=1}^n k^k` is prime
for infinitely many `n`.

We prove:
1. `pow_self_mod_two`: for `k ≥ 1`, `k ^ k % 2 = k % 2`.
2. `sum_pow_self_even_of_mod4`: whenever `n % 4 = 0` or `n % 4 = 3`, `S(n)` is even;
   combined with `S(n) ≥ 3` for `n ≥ 2`, this rules out primality of `S(n)` for
   all `n ≥ 3` with `n % 4 ∈ {0, 3}`.
3. Concrete base witnesses `S(2) = 5` and `S(5) = 3413` are prime, discharging `M < 5`.

This splits the remaining conjecture into:
* `H1`: medium range `5 ≤ M < 100` restricted to `n % 4 = 1 ∨ n % 4 = 2`;
* `H2`: asymptotic regime `100 ≤ M` restricted to `n % 4 = 1 ∨ n % 4 = 2`.
-/

namespace OMA.R_oeis_a073825_R1

open Finset

private def S (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k ^ k

private lemma S_succ (n : ℕ) : S (n + 1) = S n + (n + 1) ^ (n + 1) := by
  unfold S
  have : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [this, sum_insert (by simp)]
  omega

private lemma pow_self_mod_two {k : ℕ} (hk : 1 ≤ k) : k ^ k % 2 = k % 2 := by
  rw [Nat.pow_mod]
  have hlt : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 2
  · rw [zero_pow (by omega)]; norm_num
  · simp

private lemma S_mod_two (n : ℕ) : S n % 2 = (n * (n + 1) / 2) % 2 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, Nat.add_mod, ih, pow_self_mod_two (by omega)]
    have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have hev : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      rcases hev with ⟨q, hq⟩
      have h1 : (n + 1) * (n + 2) = 2 * (q + (n + 1)) := by linarith
      rw [h1, hq]
      omega
    rw [show n + 1 + 1 = n + 2 by omega, htri, Nat.add_mod]
    simp [Nat.mod_mod]

private lemma S_even_imp_not_prime {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 0 ∨ n % 4 = 3) :
    ¬ (S n).Prime := by
  have hev : S n % 2 = 0 := by
    rw [S_mod_two]
    have hq : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    rcases hmod with h0 | h3
    · rw [h0] at hq
      have h0q : n = 4 * (n / 4) := by omega
      rw [h0q]
      have hmul : 4 * (n / 4) * (4 * (n / 4) + 1) = 2 * (2 * ((n / 4) * (4 * (n / 4) + 1))) := by ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
      simp
    · rw [h3] at hq
      rw [hq]
      have hmul : (4 * (n / 4) + 3) * (4 * (n / 4) + 3 + 1) = 2 * (2 * ((4 * (n / 4) + 3) * (n / 4 + 1))) := by ring
      rw [hmul, Nat.mul_div_right _ (by norm_num)]
      simp
  have hgt : 2 < S n := by
    have h3 : 3 ≤ S 3 := by
      have : S 3 = 32 := by decide
      omega
    have hmono : Monotone S := by
      apply monotone_nat_of_le_succ
      intro m; rw [S_succ]; omega
    exact lt_of_lt_of_le (by norm_num) (le_trans h3 (hmono hn))
  intro hp
  have h2dvd : 2 ∣ S n := Nat.dvd_of_mod_eq_zero hev
  have heq : 2 = S n := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h2dvd
  omega

private lemma S_five_prime : (S 5).Prime := by
  have h : S 5 = 3413 := by decide
  rw [h]
  norm_num

/-- Medium range `5 ≤ M < 100`, restricted to `n % 4 ∈ {1, 2}`. -/
def H1 : Prop :=
  ∀ M : ℕ, 5 ≤ M → M < 100 →
    ∃ n : ℕ, M < n ∧ (n % 4 = 1 ∨ n % 4 = 2) ∧ (S n).Prime

/-- Asymptotic regime `100 ≤ M`, restricted to `n % 4 ∈ {1, 2}`. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M →
    ∃ n : ℕ, M < n ∧ (n % 4 = 1 ∨ n % 4 = 2) ∧ (S n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073825.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt5 : M < 5
  · exact ⟨5, S_five_prime, hlt5⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨n, hMn, _, hpn⟩
      exact ⟨n, hpn, hMn⟩
    · rcases h2 M (by omega) with ⟨n, hMn, _, hpn⟩
      exact ⟨n, hpn, hMn⟩

end OMA.R_oeis_a073825_R1
