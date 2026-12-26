import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1 of step mo-342609.R1.H1.R1.H1.R2.H2
-- Credit: @bigdegenenergy
-- The step asks that no odd square u, prime to 3, with at least five prime factors inside the
-- window, satisfies sigma(u) = u + phi(u).
-- Proved here (mod 3 obstruction): if every prime factor p of the square u has p % 3 = 2, then
-- each exponent e is even and at least 2, so sigma(p^e) = 1 + p + ... + p^e is 1 mod 3,
-- p^e is 1 mod 3 and phi(p^e) = p^(e-1) (p - 1) is 2 mod 3. Hence sigma(u) % 3 = 1,
-- u % 3 = 1 and phi(u) % 3 = 2^k % 3, which is not 0, so sigma(u) and u + phi(u) differ mod 3.
-- So a solution has a prime factor p with p % 3 = 1.
-- Left: such squares with 5 dividing u (H1) and with 5 not dividing u (H2).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1

open ArithmeticFunction Finset

/-- Window squares with a prime factor 1 mod 3, divisible by 5. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

/-- Window squares with a prime factor 1 mod 3, prime to 5. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → ¬ 5 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  sigma 1 u ≠ u + u.totient

lemma pow_even_mod {p : ℕ} (hp : p % 3 = 2) (m : ℕ) : p ^ (2 * m) % 3 = 1 := by
  have h : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp]
  rw [pow_mul, Nat.pow_mod, h, one_pow]
  norm_num

lemma pow_odd_mod {p : ℕ} (hp : p % 3 = 2) (m : ℕ) : p ^ (2 * m + 1) % 3 = 2 := by
  rw [pow_succ, Nat.mul_mod, pow_even_mod hp, hp]

lemma geom_mod {p : ℕ} (hp : p % 3 = 2) : ∀ m : ℕ, (∑ j ∈ range (2 * m + 1), p ^ j) % 3 = 1
  | 0 => by simp
  | m + 1 => by
    have h1 := geom_mod hp m
    have h2 := pow_odd_mod hp m
    have h3 : p ^ (2 * m + 1 + 1) % 3 = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      exact pow_even_mod hp _
    have h4 : p ^ (2 * m + 2) % 3 = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring]
      exact pow_even_mod hp _
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    omega

lemma tot_mod {p : ℕ} (hp : p % 3 = 2) {m : ℕ} (hm : 1 ≤ m) :
    (p ^ (2 * m - 1) * (p - 1)) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hp1 : (p - 1) % 3 = 1 := by omega
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.mul_mod, pow_odd_mod hp, hp1]

lemma mod3 {u : ℕ} (hu : u ≠ 0) (hsq : IsSquare u) (hall : ∀ p ∈ u.primeFactors, p % 3 = 2) :
    sigma 1 u ≠ u + u.totient := by
  have hev : ∀ p ∈ u.primeFactors, ∃ m, 1 ≤ m ∧ u.factorization p = 2 * m := by
    intro p hp
    obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hu
      (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨r.factorization p, ?_, ?_⟩
    · rw [hr, Nat.factorization_mul hr0 hr0] at hpos
      simp only [Finsupp.add_apply] at hpos
      omega
    · rw [hr, Nat.factorization_mul hr0 hr0]
      simp only [Finsupp.add_apply]
      ring
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hsm : sigma 1 u % 3 = 1 := by
    rw [hs, Finset.prod_nat_mod]
    rw [Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    intro p hp
    obtain ⟨m, _, he⟩ := hev p hp
    rw [he, sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    exact geom_mod (hall p hp) m
  have hum : u % 3 = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization hu, Finset.prod_nat_mod]
    rw [Finset.prod_congr rfl (g := fun _ => 1)]
    · simp
    intro p hp
    obtain ⟨m, _, he⟩ := hev p hp
    rw [he]
    exact pow_even_mod (hall p hp) m
  have htm : u.totient % 3 = 2 ^ u.primeFactors.card % 3 := by
    rw [Nat.totient_eq_prod_factorization hu, Finsupp.prod, Nat.support_factorization,
      Finset.prod_nat_mod]
    rw [Finset.prod_congr rfl (g := fun _ => 2)]
    · simp
    intro p hp
    obtain ⟨m, hm, he⟩ := hev p hp
    rw [he]
    exact tot_mod (hall p hp) hm
  have hnz : 2 ^ u.primeFactors.card % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ 2 ^ u.primeFactors.card := Nat.dvd_of_mod_eq_zero h
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  intro h
  rw [h] at hsm
  omega

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 u hodd hsq h3 hc hup hlow
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  by_cases hex : ∃ p ∈ u.primeFactors, p % 3 = 1
  · by_cases h5 : 5 ∣ u
    · exact h1 u hodd hsq h3 hc hex h5 hup hlow
    · exact h2 u hodd hsq h3 hc hex h5 hup hlow
  · apply mod3 hu0 hsq
    intro p hp
    push_neg at hex
    have hne := hex p hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h0 : p % 3 ≠ 0 := by
      intro h
      exact h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hdvd)
    omega

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1
