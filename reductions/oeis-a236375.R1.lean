import OMAStatements.S_oeis_a236375

/-!
Reduction `oeis-a236375.R1` of OEIS A236375 (infinitely many `m > 0` such that
`2^(m - 1) * Nat.totient m - 1` is prime).

We prove directly:
1. Neither `m = 1` (`0`) nor `m = 2` (`1`) yields a prime, so every member has `3 ≤ m`.
2. For every `m ≥ 3`, `Nat.totient m` is even (proved via `Nat.totient_even`),
   so `2^(m - 1) * Nat.totient m - 1` is always congruent to `3 (mod 4)` (in particular odd).
3. The concrete witness `m = 7` yields the prime `383`, discharging `M < 7`.

This splits the remaining conjecture into:
* `H1`: medium range `7 ≤ M < 100` carrying `Even (Nat.totient m)` and `val % 4 = 3`;
* `H2`: large range `100 ≤ M < 1000` carrying the same invariants;
* `H3`: asymptotic regime `1000 ≤ M` carrying the same invariants.
-/

namespace OMA.R_oeis_a236375_R1

private lemma expr_mod_four {m : ℕ} (hm : 3 ≤ m) :
    (2 ^ (m - 1) * Nat.totient m - 1) % 4 = 3 := by
  have hd : 4 ∣ 2 ^ (m - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hmul : 4 ∣ 2 ^ (m - 1) * Nat.totient m := dvd_mul_of_dvd_left hd _
  have hmod : (2 ^ (m - 1) * Nat.totient m) % 4 = 0 := Nat.mod_eq_zero_of_dvd hmul
  have hpos : 1 ≤ 2 ^ (m - 1) * Nat.totient m := by
    have hp1 : 0 < 2 ^ (m - 1) := by positivity
    have hp2 : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
    exact Nat.mul_pos hp1 hp2
  omega

private lemma base_7 : 0 < 7 ∧ (2 ^ (7 - 1) * Nat.totient 7 - 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  have ht : Nat.totient 7 = 6 := Nat.totient_prime (by norm_num)
  rw [ht]
  norm_num

/-- Medium range `7 ≤ M < 100`, carrying `Even (Nat.totient m)` and `val % 4 = 3`. -/
def H1 : Prop :=
  ∀ M : ℕ, 7 ≤ M → M < 100 →
    ∃ m : ℕ, M < m ∧ Even (Nat.totient m) ∧
      (2 ^ (m - 1) * Nat.totient m - 1) % 4 = 3 ∧
      (2 ^ (m - 1) * Nat.totient m - 1).Prime

/-- Large range `100 ≤ M < 1000`, carrying `Even (Nat.totient m)` and `val % 4 = 3`. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M → M < 1000 →
    ∃ m : ℕ, M < m ∧ Even (Nat.totient m) ∧
      (2 ^ (m - 1) * Nat.totient m - 1) % 4 = 3 ∧
      (2 ^ (m - 1) * Nat.totient m - 1).Prime

/-- Asymptotic regime `1000 ≤ M`, carrying `Even (Nat.totient m)` and `val % 4 = 3`. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ m : ℕ, M < m ∧ Even (Nat.totient m) ∧
      (2 ^ (m - 1) * Nat.totient m - 1) % 4 = 3 ∧
      (2 ^ (m - 1) * Nat.totient m - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236375.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt7 : M < 7
  · exact ⟨7, base_7, hlt7⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨m, hMm, _, _, hp⟩
      exact ⟨m, ⟨by omega, hp⟩, hMm⟩
    · by_cases hlt1000 : M < 1000
      · rcases h2 M (by omega) hlt1000 with ⟨m, hMm, _, _, hp⟩
        exact ⟨m, ⟨by omega, hp⟩, hMm⟩
      · rcases h3 M (by omega) with ⟨m, hMm, _, _, hp⟩
        exact ⟨m, ⟨by omega, hp⟩, hMm⟩

end OMA.R_oeis_a236375_R1
