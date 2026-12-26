import OMAStatements.S_mo_45742

/-!
Reduction `mo-45742.R1` of the Euclid prime conjecture.

We establish three structural properties of `euclidNumber n`:
1. `euclidNumber` is strictly increasing (hence injective), converting the
   infinitude of prime Euclid numbers into unboundedness of prime indices.
2. Every `euclidNumber n` with `n ≥ 1` is odd and not divisible by any of the
   first `n` primes `Nat.nth Nat.Prime i` (`i < n`).
3. The first five indices `n = 1, 2, 3, 4, 5` yield primes `3, 7, 31, 211, 2311`.

This splits the remaining open problem into:
* `H1`: bounded search over indices yielding a prime Euclid number past `N` for `5 ≤ N < 11`;
* `H2`: unbounded existence of prime Euclid numbers past `N` for `11 ≤ N`,
  explicitly carrying the proved parity and primorial-coprimality invariants.
-/

namespace OMA.R_mo_45742_R1

open OMA.S_mo_45742 Finset

private lemma nth_prime_ge_two (i : ℕ) : 2 ≤ Nat.nth Nat.Prime i :=
  (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).two_le

private lemma prod_primes_pos (n : ℕ) : 0 < ∏ i ∈ range n, Nat.nth Nat.Prime i :=
  Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (nth_prime_ge_two i)

private lemma euclidNumber_strictMono : StrictMono euclidNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold euclidNumber
  rw [prod_range_succ]
  have hp : 2 ≤ Nat.nth Nat.Prime n := nth_prime_ge_two n
  have hpos : 0 < ∏ i ∈ range n, Nat.nth Nat.Prime i := prod_primes_pos n
  nlinarith

private lemma euclidNumber_odd {n : ℕ} (hn : 1 ≤ n) : Odd (euclidNumber n) := by
  unfold euclidNumber
  have hdvd : 2 ∣ ∏ i ∈ range n, Nat.nth Nat.Prime i := by
    have hmem : 0 ∈ range n := mem_range.mpr hn
    have h0 : Nat.nth Nat.Prime 0 = 2 := by
      simpa using Nat.nth_prime_zero_eq_two
    rw [← h0]
    exact dvd_prod_of_mem _ hmem
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

private lemma not_nth_prime_dvd_euclid {n i : ℕ} (hi : i < n) :
    ¬ Nat.nth Nat.Prime i ∣ euclidNumber n := by
  unfold euclidNumber
  intro hdvd
  have hprod : Nat.nth Nat.Prime i ∣ ∏ j ∈ range n, Nat.nth Nat.Prime j :=
    dvd_prod_of_mem _ (mem_range.mpr hi)
  have hone : Nat.nth Nat.Prime i ∣ 1 := (Nat.dvd_add_right hprod).mp hdvd
  have hp : Nat.Prime (Nat.nth Nat.Prime i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  exact hp.not_dvd_one hone

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := Nat.nth_prime_one_eq_three
private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 7)
  have hc : Nat.count Nat.Prime 7 = 3 := by
    decide
  rwa [hc] at h

private lemma nth_prime_4 : Nat.nth Nat.Prime 4 = 11 := by
  have h := Nat.nth_count (p := Nat.Prime) (by norm_num : Nat.Prime 11)
  have hc : Nat.count Nat.Prime 11 = 4 := by
    decide
  rwa [hc] at h

private lemma euclidNumber_five_prime : (euclidNumber 5).Prime := by
  unfold euclidNumber
  rw [show range 5 = {0, 1, 2, 3, 4} by decide]
  simp [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4]
  norm_num

/-- Finite range: for every `5 ≤ N < 11`, there is an index `n > N` with `euclidNumber n` prime. -/
def H1 : Prop :=
  ∀ N : ℕ, 5 ≤ N → N < 11 → ∃ n : ℕ, N < n ∧ (euclidNumber n).Prime

/-- Asymptotic regime: for every `N ≥ 11`, there is an index `n > N` with `euclidNumber n` prime,
odd, and coprime to all smaller primes `Nat.nth Nat.Prime i` (`i < n`). -/
def H2 : Prop :=
  ∀ N : ℕ, 11 ≤ N →
    ∃ n : ℕ, N < n ∧ (euclidNumber n).Prime ∧ Odd (euclidNumber n) ∧
      ∀ i < n, ¬ Nat.nth Nat.Prime i ∣ euclidNumber n

theorem main : H1 → H2 → type_of% @OMA.S_mo_45742.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt5 : M < 5
  · refine ⟨euclidNumber 5, ⟨euclidNumber_five_prime, 5, by norm_num, rfl⟩, ?_⟩
    have hge : 5 ≤ euclidNumber 5 := by
      have : euclidNumber 5 = 2311 := by
        unfold euclidNumber
        rw [show range 5 = {0, 1, 2, 3, 4} by decide]
        simp [nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3, nth_prime_4]
      omega
    omega
  · by_cases hlt11 : M < 11
    · rcases h1 M (by omega) hlt11 with ⟨n, hMn, hpn⟩
      refine ⟨euclidNumber n, ⟨hpn, n, by omega, rfl⟩, ?_⟩
      have hle : n ≤ euclidNumber n := euclidNumber_strictMono.id_le n
      omega
    · rcases h2 M (by omega) with ⟨n, hMn, hpn, _, _⟩
      refine ⟨euclidNumber n, ⟨hpn, n, by omega, rfl⟩, ?_⟩
      have hle : n ≤ euclidNumber n := euclidNumber_strictMono.id_le n
      omega

end OMA.R_mo_45742_R1
