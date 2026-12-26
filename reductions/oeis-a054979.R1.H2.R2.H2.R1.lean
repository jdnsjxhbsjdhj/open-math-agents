import OMAReductions.R_oeis_a054979_R1_H2_R2
import Mathlib

/-! Write the exponent of 2 as 2^s*m with m odd. Its local exponential-divisor
sum modulo 3 is (s+2) times the number of divisors of m. This settles all
s congruent to 1 modulo 3, and every m whose divisor count is divisible by 3.
The two residual problems concern the other two congruence classes of s. -/

namespace OMA.R_oeis_a054979_R1_H2_R2_H2_R1
open OMA.S_oeis_a054979

open Finset

theorem odd_divisors_of_scaled (s m : ℕ) (hm : Odd m) :
    ((2^s*m).divisors.filter Odd) = m.divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, ho⟩
    exact ⟨(ho.coprime_two_right.pow_right s).dvd_of_dvd_mul_left hd, hm.pos.ne'⟩
  · rintro ⟨hd, _⟩
    obtain ⟨b, hb⟩ := hd
    exact ⟨⟨(show d ∣ m from ⟨b,hb⟩).trans (dvd_mul_left _ _),
      mul_ne_zero (pow_ne_zero _ (by decide)) hm.pos.ne'⟩, (Nat.odd_mul.mp (hb ▸ hm)).1⟩

/-- Exact residue of the local exponential-divisor sum for a base -1 modulo 3. -/
theorem local_mod_three (p s m : ℕ) (hp : p ≡ 2 [MOD 3]) (hm : Odd m) :
    (∑ d ∈ (2^s*m).divisors, p^d) ≡ (s+2)*m.divisors.card [MOD 3] := by
  classical
  have hp' : (p : ZMod 3) = -1 := by
    have e := (ZMod.natCast_eq_natCast_iff p 2 3).2 hp
    exact e.trans (by decide)
  have hcard : (2^s*m).divisors.card = (s+1)*m.divisors.card := by
    rw [(hm.coprime_two_left.pow_left s).card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two]
    simp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  push_cast
  rw [hp']
  have hval (d : ℕ) : (-1 : ZMod 3)^d = 1 + (if Odd d then 1 else 0) := by
    rcases Nat.even_or_odd d with h | h
    · simp [h.neg_one_pow, h]
    · rw [h.neg_one_pow, if_pos h]
      decide
  simp_rw [hval]
  rw [Finset.sum_add_distrib, Finset.sum_boole, odd_divisors_of_scaled s m hm]
  simp [hcard]
  ring

theorem three_from_local (k p s m : ℕ) (hp : p ≡ 2 [MOD 3]) (hk : OMA.S_oeis_a054979.IsEPerfect k)
    (hm : Odd m) (ha : k.factorization p = 2^s*m)
    (h : 3 ∣ (s+2)*m.divisors.card) : 3 ∣ k := by
  have hmem : p ∈ k.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hm.pos.ne'
  have hd : 3 ∣ ∑ d ∈ (k.factorization p).divisors, p^d := by
    rw [ha, ← Nat.modEq_zero_iff_dvd]
    exact (local_mod_three p s m hp hm).trans (Nat.modEq_zero_iff_dvd.mpr h)
  have hsig : 3 ∣ OMA.S_oeis_a054979.sigmaE k :=
    hd.trans (Finset.dvd_prod_of_mem (fun p => ∑ d ∈ (k.factorization p).divisors, p^d) hmem)
  rw [hk.2] at hsig
  exact (Nat.prime_three.dvd_mul.mp hsig).resolve_left (by decide)

open OMA.S_oeis_a054979

theorem local_mod_three_one (p a : ℕ) (hp : p ≡ 1 [MOD 3]) :
    (∑ d ∈ a.divisors, p^d) ≡ a.divisors.card [MOD 3] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  have h : (p : ZMod 3) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 3).2 hp
  simp [Nat.cast_sum, h]
private theorem three_from_one (k p : ℕ) (hk : IsEPerfect k) (hmem : p ∈ k.primeFactors)
    (hp : p ≡ 1 [MOD 3]) (h : 3 ∣ (k.factorization p).divisors.card) : 3 ∣ k := by
  have hd : 3 ∣ ∑ d ∈ (k.factorization p).divisors, p^d :=
    Nat.modEq_zero_iff_dvd.mp ((local_mod_three_one p _ hp).trans (Nat.modEq_zero_iff_dvd.mpr h))
  have hd' : 3 ∣ sigmaE k := hd.trans
    (Finset.dvd_prod_of_mem (fun p => ∑ d ∈ (k.factorization p).divisors, p^d) hmem)
  rw [hk.2] at hd'
  exact (Nat.prime_three.dvd_mul.mp hd').resolve_left (by decide)

def H1 : Prop := ∀ k s m : ℕ, IsEPerfect k → 203 ≤ k.factorization 2 →
    (∀ p ∈ k.primeFactors, p ≡ 1 [MOD 3] → ¬ 3 ∣ (k.factorization p).divisors.card) →
    (∀ p i u : ℕ, p ≡ 2 [MOD 3] → Odd u → k.factorization p = 2^i*u →
      ¬ 3 ∣ (i+2)*u.divisors.card) →
    Odd m → k.factorization 2 = 2^s*m → ¬ 3 ∣ m.divisors.card → s % 3 = 0 → 3 ∣ k

def H2 : Prop := ∀ k s m : ℕ, IsEPerfect k → 203 ≤ k.factorization 2 →
    (∀ p ∈ k.primeFactors, p ≡ 1 [MOD 3] → ¬ 3 ∣ (k.factorization p).divisors.card) →
    (∀ p i u : ℕ, p ≡ 2 [MOD 3] → Odd u → k.factorization p = 2^i*u →
      ¬ 3 ∣ (i+2)*u.divisors.card) →
    Odd m → k.factorization 2 = 2^s*m → ¬ 3 ∣ m.divisors.card → s % 3 = 2 → 3 ∣ k

theorem main : H1 → H2 → OMA.R_oeis_a054979_R1_H2_R2.H2 := by
  intro h₀ h₂ k hk hlarge
  by_cases hd : 3 ∣ k
  · exact hd
  have h₁ : ∀ p ∈ k.primeFactors, p ≡ 1 [MOD 3] → ¬ 3 ∣ (k.factorization p).divisors.card :=
    fun p hmem hp h => hd (three_from_one k p hk hmem hp h)
  have hminus : ∀ p i u : ℕ, p ≡ 2 [MOD 3] → Odd u → k.factorization p = 2^i*u →
      ¬ 3 ∣ (i+2)*u.divisors.card :=
    fun p i u hp hu he h => hd (three_from_local k p i u hp hk hu he h)
  obtain ⟨s,m,hm,ha⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k.factorization 2 ≠ 0)
  by_cases hc : 3 ∣ m.divisors.card
  · exact three_from_local k 2 s m (Nat.ModEq.refl _) hk hm ha (dvd_mul_of_dvd_right hc _)
  rcases (show s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 by omega) with h | h | h
  · exact h₀ k s m hk hlarge h₁ hminus hm ha hc h
  · exact three_from_local k 2 s m (Nat.ModEq.refl _) hk hm ha (dvd_mul_of_dvd_left (by omega : 3 ∣ s+2) _)
  · exact h₂ k s m hk hlarge h₁ hminus hm ha hc h

end OMA.R_oeis_a054979_R1_H2_R2_H2_R1


