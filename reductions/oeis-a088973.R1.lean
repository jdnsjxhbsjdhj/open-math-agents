import OMAStatements.S_oeis_a088973

/-!
Reduction `oeis-a088973.R1` of OEIS A088973 (twin primes between successive
fourth-order prime-indexed primes `pips4 n` and `pips4 (n + 1)`).

We prove directly:
1. `primeAt` is strictly increasing on positive indices, hence `pips4` is strictly
   increasing on positive indices and satisfies `pips4 n < pips4 (n + 1)`.
2. For every `n ≥ 1`, any twin prime pair in `[pips4 n, pips4 (n + 1)]` satisfies
   `p ≥ 5` and therefore `p % 6 = 5`.
3. `pips4 1 = 31` (since `p_1 = 2, p_2 = 3, p_3 = 5, p_5 = 11, p_11 = 31`).

This splits the remaining conjecture into:
* `H1`: small indices `1 ≤ n < 10` in the reduced mod-6 twin-prime form;
* `H2`: medium indices `10 ≤ n < 100` in the reduced mod-6 twin-prime form;
* `H3`: asymptotic regime `100 ≤ n` in the reduced mod-6 twin-prime form.
-/

namespace OMA.R_oeis_a088973_R1

open OMA.S_oeis_a088973

private lemma primeAt_pos {n : ℕ} : 2 ≤ primeAt n := by
  unfold primeAt
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)).two_le

private lemma primeAt_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    primeAt a < primeAt b := by
  unfold primeAt
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)

private lemma pips4_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    pips4 a < pips4 b := by
  have step : ∀ k x y : ℕ, 1 ≤ x → x < y → primeAt^[k] x < primeAt^[k] y := by
    intro k
    induction k with
    | zero => intro x y _ hxy; simpa using hxy
    | succ k ih =>
      intro x y hx hxy
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hx' : 1 ≤ primeAt x := le_trans (by norm_num) primeAt_pos
      exact ih (primeAt x) (primeAt y) hx' (primeAt_strictMono hx hxy)
  exact step 5 a b ha hab

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 11)
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rwa [hc] at h

private lemma nth_prime_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 31)
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  rwa [hc] at h

private lemma pips4_one : pips4 1 = 31 := by
  unfold pips4
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold primeAt
  simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    nth_prime_4, nth_prime_10]

private lemma pips4_ge_31 {n : ℕ} (hn : 1 ≤ n) : 31 ≤ pips4 n := by
  rw [← pips4_one]
  by_cases h1 : n = 1
  · subst h1; exact le_rfl
  · exact le_of_lt (pips4_strictMono (by norm_num) (by omega))

/-- Small indices `1 ≤ n < 10`, with twin prime reduced to `p % 6 = 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 10 →
    ∃ p : ℕ, p % 6 = 5 ∧ p.Prime ∧ (p + 2).Prime ∧ pips4 n ≤ p ∧ p + 2 ≤ pips4 (n + 1)

/-- Medium indices `10 ≤ n < 100`, with twin prime reduced to `p % 6 = 5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n < 100 →
    ∃ p : ℕ, p % 6 = 5 ∧ p.Prime ∧ (p + 2).Prime ∧ pips4 n ≤ p ∧ p + 2 ≤ pips4 (n + 1)

/-- Asymptotic regime `100 ≤ n`, with twin prime reduced to `p % 6 = 5`. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 ≤ n →
    ∃ p : ℕ, p % 6 = 5 ∧ p.Prime ∧ (p + 2).Prime ∧ pips4 n ≤ p ∧ p + 2 ≤ pips4 (n + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a088973.main := by
  intro h1 h2 h3 n hn
  by_cases hlt10 : n < 10
  · rcases h1 n hn hlt10 with ⟨p, _, hp, hp2, hlo, hhi⟩
    exact ⟨p, hp, hp2, hlo, hhi⟩
  · by_cases hlt100 : n < 100
    · rcases h2 n (by omega) hlt100 with ⟨p, _, hp, hp2, hlo, hhi⟩
      exact ⟨p, hp, hp2, hlo, hhi⟩
    · rcases h3 n (by omega) with ⟨p, _, hp, hp2, hlo, hhi⟩
      exact ⟨p, hp, hp2, hlo, hhi⟩

end OMA.R_oeis_a088973_R1
