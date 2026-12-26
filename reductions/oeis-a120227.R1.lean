import OMAStatements.S_oeis_a120227

/-!
Reduction `oeis-a120227.R1` of OEIS A120227 (infinitely many `k` with both
`5 + k` and `5 * k + 1` prime).

We prove directly:
1. For every `k ≥ 1` in `S`, `k % 6 = 0 ∨ k % 6 = 2`:
   * odd `k` makes `5 + k` even and `> 2`;
   * `k % 3 = 1` makes `3 ∣ 5 + k` and `5 + k > 3`.
2. The base witness `k = 8` gives primes `13` and `41`, discharging `M < 8`.

This splits the remaining conjecture into:
* `H1`: local admissibility of `(5 + k, 5 * k + 1)` over `k % 6 ∈ {0, 2}`;
* `H2`: finite threshold range `8 ≤ M < 100` in the reduced mod-6 form;
* `H3`: conditional Dickson asymptotic for `100 ≤ M` in the reduced mod-6 form.
-/

namespace OMA.R_oeis_a120227_R1

open OMA.S_oeis_a120227

private lemma mod_six_of_mem {k : ℕ} (hk : 1 ≤ k) (hm : k ∈ S) :
    k % 6 = 0 ∨ k % 6 = 2 := by
  rcases hm with ⟨hp1, hp2⟩
  have h2 : ¬ 2 ∣ 5 + k := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp1).mp h; omega
  have h3 : ¬ 3 ∣ 5 + k := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp1).mp h; omega
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  omega

private lemma base_8 : (8 : ℕ) ∈ S := by
  refine ⟨by norm_num, by norm_num⟩

/-- Local admissibility: for every prime `p`, some `k` with `k % 6 ∈ {0, 2}` avoids `p`
dividing either `5 + k` or `5 * k + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, (k % 6 = 0 ∨ k % 6 = 2) ∧ ¬ p ∣ 5 + k ∧ ¬ p ∣ 5 * k + 1

/-- Finite threshold range `8 ≤ M < 100` in the reduced mod-6 form. -/
def H2 : Prop :=
  ∀ M : ℕ, 8 ≤ M → M < 100 →
    ∃ k : ℕ, M < k ∧ (k % 6 = 0 ∨ k % 6 = 2) ∧ (5 + k).Prime ∧ (5 * k + 1).Prime

/-- Conditional Dickson asymptotic for `100 ≤ M` in the reduced mod-6 form. -/
def H3 : Prop :=
  (∀ p : ℕ, p.Prime → ∃ k : ℕ, (k % 6 = 0 ∨ k % 6 = 2) ∧ ¬ p ∣ 5 + k ∧ ¬ p ∣ 5 * k + 1) →
    ∀ M : ℕ, 100 ≤ M →
      ∃ k : ℕ, M < k ∧ (k % 6 = 0 ∨ k % 6 = 2) ∧ (5 + k).Prime ∧ (5 * k + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a120227.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt8 : M < 8
  · exact ⟨8, base_8, hlt8⟩
  · by_cases hlt100 : M < 100
    · rcases h2 M (by omega) hlt100 with ⟨k, hMk, _, hp1, hp2⟩
      exact ⟨k, ⟨hp1, hp2⟩, hMk⟩
    · rcases h3 h1 M (by omega) with ⟨k, hMk, _, hp1, hp2⟩
      exact ⟨k, ⟨hp1, hp2⟩, hMk⟩

end OMA.R_oeis_a120227_R1
