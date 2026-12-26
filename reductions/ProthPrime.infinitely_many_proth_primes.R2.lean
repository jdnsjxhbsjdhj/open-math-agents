import FormalConjectures.Wikipedia.ProthPrime

/-!
# Proth primes from a sieve and a Liouville estimate
Reduction ProthPrime.infinitely_many_proth_primes.R2
Credit: @Ethant35

For q = 2^n, sift the odd k below q by removing kq+1 with a prime factor
at most sqrt q. Write S for the survivors and T for those whose least
prime factor is at most the cube root of q². Outside T a survivor has at
most two prime factors with multiplicity. Its Liouville sign detects
primality exactly. On T we only use the trivial lower bound on the sign.

The unconditional sieve inequality below implies at least q/(16n)
prime values on each row meeting the three estimates. All three estimates
are conjectural. They concern the size of the sifted set, its loss on
raising the sieve threshold, and a one-sided parity bias on the original
set. Direct enumeration satisfies the displayed bounds for 4 ≤ n ≤ 24.
-/

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_R2

open Finset ProthPrime ArithmeticFunction

/-- A lower bound with all multiplicities and both parities allowed. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let q := 2 ^ n
    let S := (range q).filter fun k => Odd k ∧ q < (k*q+1).minFac ^ 2
    5 * q ≤ 4 * n * S.card

/-- Bound the loss as the least prime factor cutoff increases. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let q := 2 ^ n
    let S := (range q).filter fun k => Odd k ∧ q < (k*q+1).minFac ^ 2
    2 * n * (S.filter fun k => (k*q+1).minFac ^ 3 ≤ q ^ 2).card ≤ q

/-- The average sign need only be bounded from above along a subsequence. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let q := 2 ^ n
    let S := (range q).filter fun k => Odd k ∧ q < (k*q+1).minFac ^ 2
    8 * (n : ℤ) * (∑ k ∈ S, liouville (k*q+1)) ≤ q

lemma least_factor_bound {m : ℕ} (hm : m ≠ 0) : m.minFac ^ cardFactors m ≤ m := by
  rw [cardFactors_apply]
  calc
    _ ≤ m.primeFactorsList.prod := List.pow_card_le_prod _ _ fun _ hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    _ = m := Nat.prod_primeFactorsList hm

lemma sieve_minorant {m x : ℕ} (hm : 1 < m) (hmx : m ≤ x) :
    (1 : ℤ) ≤ 2 * (if m.Prime then 1 else 0) +
      2 * (if m.minFac ^ 3 ≤ x then 1 else 0) + liouville m := by
  have h0 : m ≠ 0 := by omega
  rw [liouville_apply h0]
  rcases Nat.even_or_odd (cardFactors m) with he | ho
  · rw [he.neg_one_pow]
    split_ifs <;> norm_num
  rw [ho.neg_one_pow]
  by_cases hp : m.Prime
  · rw [if_pos hp]
    split_ifs <;> norm_num
  have hne : cardFactors m ≠ 1 := mt cardFactors_eq_one_iff_prime.mp hp
  obtain ⟨a, ha⟩ := ho
  have h3 : 3 ≤ cardFactors m := by omega
  have hb : m.minFac ^ 3 ≤ x :=
    (Nat.pow_le_pow_right (Nat.minFac_pos m) h3).trans ((least_factor_bound h0).trans hmx)
  rw [if_neg hp, if_pos hb]
  norm_num

/-- The sieve inequality holds for any subfamily of the row. -/
lemma sieve_bound (q : ℕ) (S : Finset ℕ) (hs : ∀ k ∈ S, Odd k ∧ k < q) :
    (S.card : ℤ) ≤ 2 * ((S.filter fun k => (k*q+1).Prime).card : ℤ) +
      2 * ((S.filter fun k => (k*q+1).minFac ^ 3 ≤ q ^ 2).card : ℤ) +
      ∑ k ∈ S, liouville (k*q+1) := by
  have h : (∑ _k ∈ S, (1 : ℤ)) ≤ ∑ k ∈ S,
      (2 * (if (k*q+1).Prime then 1 else 0) +
        2 * (if (k*q+1).minFac ^ 3 ≤ q ^ 2 then 1 else 0) + liouville (k*q+1)) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨ho, hq⟩ := hs k hk
    have hk0 := ho.pos
    have hq0 : 0 < q := by omega
    apply sieve_minorant
    · exact Nat.succ_lt_succ (Nat.mul_pos hk0 hq0)
    · rw [sq]
      exact Nat.mul_lt_mul_of_pos_right hq hq0
  simpa only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, ← mul_sum, sum_boole] using h

lemma quantitative (n q : ℕ) (S : Finset ℕ) (hs : ∀ k ∈ S, Odd k ∧ k < q)
    (hm : 5 * q ≤ 4 * n * S.card)
    (ht : 2 * n * (S.filter fun k => (k*q+1).minFac ^ 3 ≤ q ^ 2).card ≤ q)
    (hl : 8 * (n : ℤ) * (∑ k ∈ S, liouville (k*q+1)) ≤ q) :
    q ≤ 16 * n * (S.filter fun k => (k*q+1).Prime).card := by
  have h := mul_le_mul_of_nonneg_left (sieve_bound q S hs) (Int.natCast_nonneg n)
  have hm' := Int.ofNat_le.mpr hm
  have ht' := Int.ofNat_le.mpr ht
  apply Int.ofNat_le.mp
  push_cast at hm' ht' ⊢
  linarith

theorem main : H1 → H2 → H3 → type_of% @ProthPrime.infinitely_many_proth_primes := by
  rintro ⟨N₁, hm⟩ ⟨N₂, ht⟩ hl
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n, hn, hsign⟩ := hl (b + N₁ + N₂ + 1)
  let q := 2 ^ n
  have hq : 0 < q := by unfold q; positivity
  let S := (range q).filter fun k => Odd k ∧ q < (k*q+1).minFac ^ 2
  have hs (k : ℕ) (hk : k ∈ S) : Odd k ∧ k < q :=
    ⟨(mem_filter.mp hk).2.1, mem_range.mp (mem_filter.mp hk).1⟩
  have hcount := quantitative n q S hs (hm n (by omega)) (ht n (by omega)) hsign
  have hpos : 0 < (S.filter fun k => (k*q+1).Prime).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hcount
    omega
  obtain ⟨k, hk⟩ := card_pos.mp hpos
  obtain ⟨hkS, hp⟩ := mem_filter.mp hk
  obtain ⟨ho, hkq⟩ := hs k hkS
  refine ⟨k*q+1, ⟨hp, k, n, ho, by omega, hkq, rfl⟩, ?_⟩
  have hpow : n < q := Nat.lt_two_pow_self
  have hmul : q ≤ k*q := Nat.le_mul_of_pos_left q ho.pos
  omega

end OMA.R_ProthPrime_infinitely_many_proth_primes_R2
