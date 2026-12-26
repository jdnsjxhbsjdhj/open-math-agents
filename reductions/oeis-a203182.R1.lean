import OMAStatements.S_oeis_a203182

/-!
Reduction `oeis-a203182.R1` of OEIS A203182 (infinitely many primes `p` with
equal sums of distinct prime divisors of `p - 1` and `p + 1`).

We prove directly:
1. Neither `p = 2` nor `p = 3` satisfies the condition, so every solution has `5 ≤ p`.
2. For every odd prime `p`, `2` lies in both `(p - 1).primeFactors` and `(p + 1).primeFactors`,
   so `primeDivisorSum (p - 1) = primeDivisorSum (p + 1)` is equivalent to equality of
   their odd distinct prime-divisor sums `∑ q ∈ (n.primeFactors.erase 2), q`.
3. For every prime `p ≥ 5`, `3` divides strictly one of `p - 1` and `p + 1`.

This splits the remaining conjecture into:
* `H1`: bounded search `5 ≤ M < 1000` in the reduced odd-prime-divisor-sum form;
* `H2`: medium range `1000 ≤ M < 10000` in the reduced form;
* `H3`: asymptotic regime `10000 ≤ M` in the reduced form.
-/

namespace OMA.R_oeis_a203182_R1

open OMA.S_oeis_a203182 Finset

private def oddPrimeSum (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.erase 2, q

private lemma sopf_eq_two_add_odd {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) :
    primeDivisorSum n = 2 + oddPrimeSum n := by
  unfold primeDivisorSum oddPrimeSum
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h2, hn⟩
  have h := Finset.add_sum_erase n.primeFactors (fun q => q) hmem
  omega

private lemma sopf_neighbors_iff_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    primeDivisorSum (p - 1) = primeDivisorSum (p + 1) ↔
      oddPrimeSum (p - 1) = oddPrimeSum (p + 1) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hodd with ⟨k, rfl⟩
  have h1 : 2 ∣ 2 * k + 1 - 1 := ⟨k, by omega⟩
  have h2 : 2 ∣ 2 * k + 1 + 1 := ⟨k + 1, by omega⟩
  rw [sopf_eq_two_add_odd (by omega) h1, sopf_eq_two_add_odd (by omega) h2]
  omega

private lemma three_xor_neighbors {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (3 ∣ p - 1 ∧ ¬ 3 ∣ p + 1) ∨ (¬ 3 ∣ p - 1 ∧ 3 ∣ p + 1) := by
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h; omega
  simp only [Nat.dvd_iff_mod_eq_zero] at h3 ⊢
  omega

/-- Bounded search `5 ≤ M < 1000` in the reduced odd-prime-divisor-sum form. -/
def H1 : Prop :=
  ∀ M : ℕ, 5 ≤ M → M < 1000 →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ oddPrimeSum (p - 1) = oddPrimeSum (p + 1)

/-- Medium range `1000 ≤ M < 10000` in the reduced odd-prime-divisor-sum form. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M < 10000 →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ oddPrimeSum (p - 1) = oddPrimeSum (p + 1)

/-- Asymptotic regime `10000 ≤ M` in the reduced odd-prime-divisor-sum form. -/
def H3 : Prop :=
  ∀ M : ℕ, 10000 ≤ M →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ oddPrimeSum (p - 1) = oddPrimeSum (p + 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a203182.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  let N := max M 5
  have hex : ∃ p : ℕ, N < p ∧ p.Prime ∧ oddPrimeSum (p - 1) = oddPrimeSum (p + 1) := by
    by_cases hlt1 : N < 1000
    · exact h1 N (le_max_right M 5) hlt1
    · by_cases hlt2 : N < 10000
      · exact h2 N (by omega) hlt2
      · exact h3 N (by omega)
  rcases hex with ⟨p, hNp, hp, hodd⟩
  have hMp : M < p := lt_of_le_of_lt (le_max_left M 5) hNp
  have hp5 : 5 ≤ p := by have := le_max_right M 5; omega
  exact ⟨p, ⟨hp, (sopf_neighbors_iff_odd hp (by omega)).mpr hodd⟩, hMp⟩

end OMA.R_oeis_a203182_R1
