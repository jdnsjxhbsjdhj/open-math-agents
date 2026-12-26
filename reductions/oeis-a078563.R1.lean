import OMAStatements.S_oeis_a078563

/-!
Reduction `oeis-a078563.R1` of OEIS A078563 (every positive integer `n` occurs as
a ratio `g(k) / g(k - 1)` of consecutive prime gaps).

We prove directly:
1. For every `k ≥ 2`, `g k` is positive and even (since `p_{k-1} ≥ 3` and `p_k` are odd primes).
2. Base cases:
   * `n = 1` is witnessed by `k = 3` (`g 3 = 7 - 5 = 2 = 1 * (5 - 3) = 1 * g 2`).
   * `n = 2` is witnessed by `k = 4` (`g 4 = 11 - 7 = 4 = 2 * (7 - 5) = 2 * g 3`).
3. For every `n ≥ 3`, any solution `k ≥ 2` must satisfy `k ≥ 3` (since `g 1 = 1` and `g 2 = 2`).

This splits the remaining conjecture into:
* `H1`: even ratios `n = 2 * m` (`m ≥ 2`), with `Even (g k)` and `Even (g (k - 1))`;
* `H2`: odd ratios `n = 2 * m + 1` (`m ≥ 1`), with `Even (g k)` and `Even (g (k - 1))`.
-/

namespace OMA.R_oeis_a078563_R1

open OMA.S_oeis_a078563

private lemma nth_prime_ge_three {j : ℕ} (hj : 1 ≤ j) : 3 ≤ Nat.nth Nat.Prime j := by
  have h1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
  rw [← h1]
  exact (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone hj

private lemma g_even_pos {k : ℕ} (hk : 2 ≤ k) : Even (g k) ∧ 2 ≤ g k := by
  unfold g
  have hlt : Nat.nth Nat.Prime (k - 1) < Nat.nth Nat.Prime k :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have hp1 : (Nat.nth Nat.Prime (k - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k - 1)
  have hp2 : (Nat.nth Nat.Prime k).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
  have ho1 : Odd (Nat.nth Nat.Prime (k - 1)) :=
    hp1.odd_of_ne_two (by have := nth_prime_ge_three (by omega : 1 ≤ k - 1); omega)
  have ho2 : Odd (Nat.nth Nat.Prime k) :=
    hp2.odd_of_ne_two (by have := nth_prime_ge_three (by omega : 1 ≤ k); omega)
  rcases ho1 with ⟨a, ha⟩
  rcases ho2 with ⟨b, hb⟩
  exact ⟨⟨b - a, by omega⟩, by omega⟩

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 7)
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rwa [hc] at h

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 11)
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rwa [hc] at h

private lemma base_n1 : 2 ≤ 3 ∧ g 3 = 1 * g (3 - 1) := by
  refine ⟨by norm_num, ?_⟩
  unfold g
  simp [Nat.nth_prime_two_eq_five, nth_prime_3, Nat.nth_prime_one_eq_three]

private lemma base_n2 : 2 ≤ 4 ∧ g 4 = 2 * g (4 - 1) := by
  refine ⟨by norm_num, ?_⟩
  unfold g
  simp [Nat.nth_prime_two_eq_five, nth_prime_3, nth_prime_4]

/-- Even ratios `n = 2 * m` for `m ≥ 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ k : ℕ, 3 ≤ k ∧ Even (g k) ∧ Even (g (k - 1)) ∧ g k = (2 * m) * g (k - 1)

/-- Odd ratios `n = 2 * m + 1` for `m ≥ 1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, 3 ≤ k ∧ Even (g k) ∧ Even (g (k - 1)) ∧ g k = (2 * m + 1) * g (k - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078563.main := by
  intro h1 h2 n hn
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨3, base_n1⟩
  · by_cases hn2 : n = 2
    · subst hn2; exact ⟨4, base_n2⟩
    · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rcases h1 m (by omega) with ⟨k, hk, _, _, heq⟩
        exact ⟨k, by omega, by rwa [show n = 2 * m by omega]⟩
      · rcases h2 m (by omega) with ⟨k, hk, _, _, heq⟩
        exact ⟨k, by omega, by rwa [show n = 2 * m + 1 by omega]⟩

end OMA.R_oeis_a078563_R1
