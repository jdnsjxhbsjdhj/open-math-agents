import OMAReductions.R_mo_235576_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Source: reductions/mo-235576.R3.H2.R1.H2.R1.H2.R1.lean

/-!
# Eliminating `b ≤ 300` in `mo-235576.R3.H2.R1.H2.R1.H2.R1.H1`

Any odd `b ≤ 300` with at least two distinct prime factors all strictly greater than a prime
`q ≥ 5` must equal `p1 * p2` with `p1 ∈ {7, 11, 13}` and `p1 < p2 ≤ 300 / p1` (only 16 pairs).
For every such pair, `sigma 1 (b ^ 2) - b ^ 2` fails to divide `b ^ 2 - 1`.
-/

namespace Mo235576B300H1

open ArithmeticFunction

private lemma sigma_mul_primes {p1 p2 : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2) :
    sigma 1 ((p1 * p2) ^ 2) = (p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes hp1 hp2).mpr hne).pow 2 2),
    sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2]
  simp [Finset.sum_range_succ]
  ring

private lemma elim_pair {p1 p2 q : ℕ} (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (hndvd : ¬ ((p1 ^ 2 + p1 + 1) * (p2 ^ 2 + p2 + 1) - (p1 * p2) ^ 2) ∣ (p1 * p2) ^ 2 - 1)
    (heq : q * (sigma 1 ((p1 * p2) ^ 2) - (p1 * p2) ^ 2) = (p1 * p2) ^ 2 - 1) : False := by
  rw [sigma_mul_primes hp1 hp2 hne] at heq
  exact hndvd ⟨q, by rw [← heq, mul_comm]⟩

end Mo235576B300H1

theorem OMA.solution :
    OMA.R_mo_235576_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro b q hb_le hodd hb_nt hq_pr hq5 hgt _hq5_7 _h8 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨u, hu, v, hv, huv⟩ := hb_nt
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hu hv
  obtain ⟨p1, p2, hp1, hp2, h1d, h2d, h12⟩ :
      ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ∣ b ∧ p2 ∣ b ∧ p1 < p2 := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, hu.1, hv.1, hu.2.1, hv.2.1, h⟩
    · exact ⟨v, u, hv.1, hu.1, hv.2.1, hu.2.1, h⟩
  have hp1_gt : 5 < p1 := lt_of_le_of_lt hq5 (hgt p1 hp1 h1d)
  have hp1_ge7 : 7 ≤ p1 := by
    by_contra hlt; push Not at hlt
    have : p1 = 6 := by omega
    subst this; exact absurd hp1 (by norm_num)
  have hmul_dvd : p1 * p2 ∣ b :=
    ((Nat.coprime_primes hp1 hp2).mpr (ne_of_lt h12)).mul_dvd_of_dvd_of_dvd h1d h2d
  obtain ⟨k, rfl⟩ := hmul_dvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hrb : r ∣ p1 * p2 * k := dvd_mul_of_dvd_right hrk _
    have hr7 : 7 ≤ r := by
      have hr5 : 5 < r := lt_of_le_of_lt hq5 (hgt r hrp hrb)
      by_contra hlt; push Not at hlt
      have : r = 6 := by omega
      subst this; exact absurd hrp (by norm_num)
    have hr_le_k : r ≤ k := Nat.le_of_dvd hk_pos hrk
    have h11 : 11 ≤ p2 := by
      have h8 : 8 ≤ p2 := by omega
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> exact absurd hp2 (by norm_num)
    have h77 : 77 ≤ p1 * p2 := Nat.mul_le_mul hp1_ge7 h11
    have h539 : 77 * 7 ≤ p1 * p2 * k := Nat.mul_le_mul h77 (le_trans hr7 hr_le_k)
    omega
  subst hk1
  simp only [mul_one] at hb_le heq
  have hp1_le13 : p1 ≤ 13 := by
    by_contra hgt13; push Not at hgt13
    have hp1_ge17 : 17 ≤ p1 := by
      by_contra hlt; push Not at hlt
      interval_cases p1 <;> exact absurd hp1 (by norm_num)
    have hp2_ge19 : 19 ≤ p2 := by
      by_contra hlt; push Not at hlt
      have : p2 = 18 := by omega
      subst this; exact absurd hp2 (by norm_num)
    nlinarith
  have hp1_cases : p1 = 7 ∨ p1 = 11 ∨ p1 = 13 := by
    interval_cases p1 <;> first | (simp; done) | exact absurd hp1 (by norm_num)
  rcases hp1_cases with rfl | rfl | rfl
  · have hp2_le : p2 ≤ 42 := by omega
    have hp2_cases : p2 = 11 ∨ p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 ∨ p2 = 29 ∨ p2 = 31 ∨ p2 = 37 ∨ p2 = 41 := by
      interval_cases p2 <;> first | (simp; done) | exact absurd hp2 (by norm_num)
    rcases hp2_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Mo235576B300H1.elim_pair hp1 hp2 (by decide) (by decide) heq
  · have hp2_le : p2 ≤ 27 := by omega
    have hp2_cases : p2 = 13 ∨ p2 = 17 ∨ p2 = 19 ∨ p2 = 23 := by
      interval_cases p2 <;> first | (simp; done) | exact absurd hp2 (by norm_num)
    rcases hp2_cases with rfl | rfl | rfl | rfl <;>
      exact Mo235576B300H1.elim_pair hp1 hp2 (by decide) (by decide) heq
  · have hp2_le : p2 ≤ 23 := by omega
    have hp2_cases : p2 = 17 ∨ p2 = 19 ∨ p2 = 23 := by
      interval_cases p2 <;> first | (simp; done) | exact absurd hp2 (by norm_num)
    rcases hp2_cases with rfl | rfl | rfl <;>
      exact Mo235576B300H1.elim_pair hp1 hp2 (by decide) (by decide) heq
