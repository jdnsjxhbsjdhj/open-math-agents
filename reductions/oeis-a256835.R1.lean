import OMAStatements.S_oeis_a256835

/-!
Reduction `oeis-a256835.R1` of the infinitude of primes of the form `n^2 + 2401`.

We prove:
1. If `n^2 + 2401` is prime, then `n` is even and `¬ 7 ∣ n` (since `2401 = 7^4`).
2. The base witness `n = 4` yields the prime `2417`, discharging `M < 4`.

This splits the conjecture into:
* `H1`: local admissibility condition for `k ↦ (2*k)^2 + 2401`;
* `H2`: finite threshold range `4 ≤ M < 100` restricted to `2 ∣ n` and `¬ 7 ∣ n`;
* `H3`: conditional Bunyakovsky asymptotic `H1 → ∀ M ≥ 100, ∃ k, M < 2 * k ∧ ¬ 7 ∣ k ∧ ((2*k)^2 + 2401).Prime`.
-/

namespace OMA.R_oeis_a256835_R1

open OMA.S_oeis_a256835

private lemma even_and_not_dvd_seven {n : ℕ} (hp : (n ^ 2 + 2401).Prime) :
    Even n ∧ ¬ 7 ∣ n := by
  constructor
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, rfl⟩
    have hd : 2 ∣ (2 * t + 1) ^ 2 + 2401 := ⟨2 * t ^ 2 + 2 * t + 1201, by ring⟩
    have heq : 2 = (2 * t + 1) ^ 2 + 2401 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  · rintro ⟨t, rfl⟩
    have hd : 7 ∣ (7 * t) ^ 2 + 2401 := ⟨7 * t ^ 2 + 343, by ring⟩
    have heq : 7 = (7 * t) ^ 2 + 2401 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega

private lemma base_4 : (4 ^ 2 + 2401).Prime := by norm_num

/-- Local admissibility: no prime divides `(2 * k)^2 + 2401` for all `k`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 2401

/-- Finite range `4 ≤ M < 100` in the reduced even, `7`-free form. -/
def H2 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M < 100 →
    ∃ k : ℕ, M < 2 * k ∧ ¬ 7 ∣ k ∧ ((2 * k) ^ 2 + 2401).Prime

/-- Conditional Bunyakovsky asymptotic for `100 ≤ M`. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 2401) →
    ∀ M : ℕ, 100 ≤ M →
      ∃ k : ℕ, M < 2 * k ∧ ¬ 7 ∣ k ∧ ((2 * k) ^ 2 + 2401).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a256835.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt4 : M < 4
  · refine ⟨4 ^ 2 + 2401, ⟨base_4, 4, rfl⟩, ?_⟩
    omega
  · by_cases hlt100 : M < 100
    · rcases h2 M (by omega) hlt100 with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 2401, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith
    · rcases h3 h1 M (by omega) with ⟨k, hMk, _, hp⟩
      refine ⟨(2 * k) ^ 2 + 2401, ⟨hp, 2 * k, rfl⟩, ?_⟩
      nlinarith

end OMA.R_oeis_a256835_R1
