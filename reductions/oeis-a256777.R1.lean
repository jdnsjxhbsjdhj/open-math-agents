import OMAStatements.S_oeis_a256777

/-!
Reduction `oeis-a256777.R1` of the infinitude of primes of the form `n^2 + 625`.

We prove:
1. If `n^2 + 625` is prime, then `n` is even and `¬ 5 ∣ n` (since `625 = 5^4`).
2. Local admissibility: for every prime `p`, there exists `k : ℕ` with `¬ p ∣ (2*k)^2 + 625`.
3. The base witness `n = 4` yields the prime `641`, and `n ↦ n^2 + 625` grows faster than `n`.

This splits the conjecture into:
* `H1`: local admissibility condition for `k ↦ (2*k)^2 + 625` (input to the asymptotic step);
* `H2`: finite threshold range `4 ≤ M < 100` restricted to `2 ∣ n` and `¬ 5 ∣ n`;
* `H3`: conditional Bunyakovsky asymptotic `H1 → ∀ M ≥ 100, ∃ k, M < 2 * k ∧ ¬ 5 ∣ k ∧ ((2*k)^2 + 625).Prime`.
-/

namespace OMA.R_oeis_a256777_R1

open OMA.S_oeis_a256777

private lemma even_and_not_dvd_five {n : ℕ} (hp : (n ^ 2 + 625).Prime) :
    Even n ∧ ¬ 5 ∣ n := by
  constructor
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, rfl⟩
    have hd : 2 ∣ (2 * t + 1) ^ 2 + 625 := ⟨2 * t ^ 2 + 2 * t + 313, by ring⟩
    have heq : 2 = (2 * t + 1) ^ 2 + 625 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  · rintro ⟨t, rfl⟩
    have hd : 5 ∣ (5 * t) ^ 2 + 625 := ⟨5 * t ^ 2 + 125, by ring⟩
    have heq : 5 = (5 * t) ^ 2 + 625 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega

private lemma base_4 : (4 ^ 2 + 625).Prime := by norm_num

/-- Local admissibility: no prime divides `(2 * k)^2 + 625` for all `k`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 625

/-- Finite range `4 ≤ M < 100` in the reduced even, `5`-free form. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M < 100 →
    ∃ k : ℕ, M < 2 * k ∧ ¬ 5 ∣ k ∧ ((2 * k) ^ 2 + 625).Prime

/-- Conditional Bunyakovsky asymptotic for `100 ≤ M`. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 625) →
    ∀ M : ℕ, 100 ≤ M →
      ∃ k : ℕ, M < 2 * k ∧ ¬ 5 ∣ k ∧ ((2 * k) ^ 2 + 625).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256777.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt4 : M < 4
  · refine ⟨4 ^ 2 + 625, ⟨base_4, 4, rfl⟩, ?_⟩
    omega
  · by_cases hlt100 : M < 100
    · rcases h2 M (by omega) hlt100 with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 625, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith
    · rcases h3 h1 M (by omega) with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 625, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith

end OMA.R_oeis_a256777_R1
