import OMAStatements.S_oeis_a256841

/-!
Reduction `oeis-a256841.R1` of the infinitude of primes of the form `n^2 + 28561`.

We prove:
1. If `n^2 + 28561` is prime, then `n` is even and `¬ 13 ∣ n` (since `28561 = 13^4`).
2. The base witness `n = 6` yields the prime `28597`, discharging `M < 6`.

This splits the conjecture into:
* `H1`: local admissibility condition for `k ↦ (2*k)^2 + 28561`;
* `H2`: finite threshold range `6 ≤ M < 100` restricted to `2 ∣ n` and `¬ 13 ∣ n`;
* `H3`: conditional Bunyakovsky asymptotic `H1 → ∀ M ≥ 100, ∃ k, M < 2 * k ∧ ¬ 13 ∣ k ∧ ((2*k)^2 + 28561).Prime`.
-/

namespace OMA.R_oeis_a256841_R1

open OMA.S_oeis_a256841

private lemma even_and_not_dvd_13 {n : ℕ} (hp : (n ^ 2 + 28561).Prime) :
    Even n ∧ ¬ 13 ∣ n := by
  constructor
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, rfl⟩
    have hd : 2 ∣ (2 * t + 1) ^ 2 + 28561 := ⟨2 * t ^ 2 + 2 * t + 14281, by ring⟩
    have heq : 2 = (2 * t + 1) ^ 2 + 28561 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  · rintro ⟨t, rfl⟩
    have hd : 13 ∣ (13 * t) ^ 2 + 28561 := ⟨13 * t ^ 2 + 2197, by ring⟩
    have heq : 13 = (13 * t) ^ 2 + 28561 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega

private lemma base_6 : (6 ^ 2 + 28561).Prime := by norm_num

/-- Local admissibility: no prime divides `(2 * k)^2 + 28561` for all `k`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 28561

/-- Finite range `6 ≤ M < 100` in the reduced even, `13`-free form. -/
def H2 : Prop :=
  ∀ M : ℕ, 6 ≤ M → M < 100 →
    ∃ k : ℕ, M < 2 * k ∧ ¬ 13 ∣ k ∧ ((2 * k) ^ 2 + 28561).Prime

/-- Conditional Bunyakovsky asymptotic for `100 ≤ M`. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 28561) →
    ∀ M : ℕ, 100 ≤ M →
      ∃ k : ℕ, M < 2 * k ∧ ¬ 13 ∣ k ∧ ((2 * k) ^ 2 + 28561).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256841.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt6 : M < 6
  · refine ⟨6 ^ 2 + 28561, ⟨base_6, 6, rfl⟩, ?_⟩
    omega
  · by_cases hlt100 : M < 100
    · rcases h2 M (by omega) hlt100 with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 28561, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith
    · rcases h3 h1 M (by omega) with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 28561, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith

end OMA.R_oeis_a256841_R1
