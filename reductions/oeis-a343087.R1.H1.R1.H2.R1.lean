import OMAReductions.R_oeis_a343087_R1_H1_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A sieve reduction for OEIS A343087, existence above 304

Author: GPT 6.3 Astra
Credit: @TommyMaHaoKun
Problem: https://oeis.org/A343087
Step: https://lefttosolve.com/p/oeis-a343087.R1.H1.R1.H2
Analytic input: S. D. Hughes, arXiv:2612.15815v1, Theorems 28 and 36.

At scale x = 2^(t^6), the multiplier a takes one prime from each of
280 disjoint bands. The two hypotheses separate a uniform comparison
for arbitrary cofactors from a lower sieve with no primality requirement
on a*h+1. Clearing denominators keeps both statements in the naturals.
-/

namespace OMA.R_oeis_a343087_R1_H1_R1_H2_R1

open scoped Classical

/-- A one-sided consequence of the shifted-prime comparison theorem.
The exponent B is fixed before choosing any finite set H of cofactors. -/
def H1 : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∀ H : Finset ℕ,
    let x : ℕ := 2 ^ (t ^ 6)
    let A := (Finset.range (2 * x + 1)).filter fun a =>
      Squarefree a ∧ a.primeFactors.card = 280 ∧
      ∀ i ∈ Finset.range 280, ∃ p ∈ a.primeFactors,
        2 ^ (t * 16 ^ i) < p ∧ p ≤ 2 ^ (2 * (t * 16 ^ i))
    let S := (A ×ˢ H).filter fun z => x < z.1 * z.2 + 1 ∧ z.1 * z.2 + 1 ≤ 2 * x
    let R := S.filter fun z => ∀ p ∈ (z.1 * z.2 + 1).primeFactors, t ^ B < p
    let P := S.filter fun z => (z.1 * z.2 + 1).Prime
    t ^ 8 * R.card ≤ t ^ 14 * P.card + x

/-- The small-prime sieve leaves enough pairs at arbitrarily large scales.
Take h = 2rq, where r ranges over squarefree products and q is a large prime. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ B : ℕ, 1 ≤ B → ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧ ∃ H : Finset ℕ,
    let x : ℕ := 2 ^ (t ^ 6)
    let A := (Finset.range (2 * x + 1)).filter fun a =>
      Squarefree a ∧ a.primeFactors.card = 280 ∧
      ∀ i ∈ Finset.range 280, ∃ p ∈ a.primeFactors,
        2 ^ (t * 16 ^ i) < p ∧ p ≤ 2 ^ (2 * (t * 16 ^ i))
    let S := (A ×ˢ H).filter fun z => x < z.1 * z.2 + 1 ∧ z.1 * z.2 + 1 ≤ 2 * x
    let R := S.filter fun z => ∀ p ∈ (z.1 * z.2 + 1).primeFactors, t ^ B < p
    (∀ h ∈ H, Squarefree h ∧ h.primeFactors.card = r ∧ ∀ a ∈ A, a.Coprime h) ∧
    x < t ^ 8 * R.card

lemma count_squarefree {m : ℕ} (hs : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  calc
    _ = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := Finset.prod_const _

theorem main : H1 → H2 → OMA.R_oeis_a343087_R1_H1_R1.H2 := by
  rintro ⟨B, hB, t₀, hcmp⟩ hsieve n hn
  obtain ⟨t, ht, H, hH, hmany⟩ := hsieve (n - 280) (by omega) B hB t₀
  let x : ℕ := 2 ^ (t ^ 6)
  let A := (Finset.range (2 * x + 1)).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = 280 ∧
    ∀ i ∈ Finset.range 280, ∃ p ∈ a.primeFactors,
      2 ^ (t * 16 ^ i) < p ∧ p ≤ 2 ^ (2 * (t * 16 ^ i))
  let S := (A ×ˢ H).filter fun z => x < z.1 * z.2 + 1 ∧ z.1 * z.2 + 1 ≤ 2 * x
  let P := S.filter fun z => (z.1 * z.2 + 1).Prime
  have hlt : x < t ^ 14 * P.card + x := lt_of_lt_of_le hmany (hcmp t ht H)
  have hpos : 0 < P.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero, zero_add] at hlt
    exact (lt_irrefl x) hlt
  obtain ⟨⟨a, h⟩, hp⟩ := Finset.card_pos.mp hpos
  obtain ⟨hS, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha, hh⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hS).1
  obtain ⟨hasq, haCard, _⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hhsq, hhCard, hcop⟩ := hH h hh
  have heq : 280 + (n - 280) = n := by omega
  refine ⟨a * h + 1, hprime, ?_⟩
  rw [Nat.add_sub_cancel, (hcop a ha).card_divisors_mul,
    count_squarefree hasq, count_squarefree hhsq, haCard, hhCard, ← pow_add, heq]

end OMA.R_oeis_a343087_R1_H1_R1_H2_R1
