import OMAStatements.S_oeis_a176969

/-!
Reduction `oeis-a176969.R1` of OEIS A176969 (infinitely many `n` such that
`n^2 + 13^2` is prime).

We prove directly:
1. If `n^2 + 13^2` is prime, then `Even n` and `¬ 13 ∣ n`.
2. The base witness `n = 8` yields the prime `233`, discharging `M < 8`.

This splits the remaining conjecture into:
* `H1`: local admissibility for `k ↦ (2 * k)^2 + 13^2`;
* `H2`: finite threshold range `8 ≤ M < 100` in the reduced even, `13`-free form;
* `H3`: conditional Bunyakovsky asymptotic for `100 ≤ M`.
-/

namespace OMA.R_oeis_a176969_R1

open OMA.S_oeis_a176969

private lemma even_and_not_dvd_13 {n : ℕ} (hp : (n ^ 2 + 13 ^ 2).Prime) :
    Even n ∧ ¬ 13 ∣ n := by
  constructor
  · by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rcases hodd with ⟨t, rfl⟩
    have hd : 2 ∣ (2 * t + 1) ^ 2 + 13 ^ 2 := ⟨2 * t ^ 2 + 2 * t + 85, by ring⟩
    have heq : 2 = (2 * t + 1) ^ 2 + 13 ^ 2 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega
  · rintro ⟨t, rfl⟩
    have hd : 13 ∣ (13 * t) ^ 2 + 13 ^ 2 := ⟨13 * t ^ 2 + 13, by ring⟩
    have heq : 13 = (13 * t) ^ 2 + 13 ^ 2 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
    omega

private lemma base_8 : (8 : ℕ) ∈ S := by
  change Nat.Prime (8 ^ 2 + 13 ^ 2)
  norm_num

/-- Local admissibility: no prime divides `(2 * k)^2 + 13^2` for all `k`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 13 ^ 2

/-- Finite range `8 ≤ M < 100` in the reduced even, `13`-free form. -/
def H2 : Prop :=
  ∀ M : ℕ, 8 ≤ M → M < 100 →
    ∃ k : ℕ, M < 2 * k ∧ ¬ 13 ∣ k ∧ ((2 * k) ^ 2 + 13 ^ 2).Prime

/-- Conditional Bunyakovsky asymptotic for `100 ≤ M`. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ (2 * k) ^ 2 + 13 ^ 2) →
    ∀ M : ℕ, 100 ≤ M →
      ∃ k : ℕ, M < 2 * k ∧ ¬ 13 ∣ k ∧ ((2 * k) ^ 2 + 13 ^ 2).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a176969.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt8 : M < 8
  · exact ⟨8, base_8, hlt8⟩
  · by_cases hlt100 : M < 100
    · rcases h2 M (by omega) hlt100 with ⟨k, hMk, _, hp⟩
      exact ⟨2 * k, hp, hMk⟩
    · rcases h3 h1 M (by omega) with ⟨k, hMk, _, hp⟩
      exact ⟨2 * k, hp, hMk⟩

end OMA.R_oeis_a176969_R1
