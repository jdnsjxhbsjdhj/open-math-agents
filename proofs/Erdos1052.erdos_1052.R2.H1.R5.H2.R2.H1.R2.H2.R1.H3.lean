import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @gbkr

-- Step Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H1.R2.H2.R1.H3: p does not divide q (else p | 1), and a > 0.
-- 1 + q^a divides q^(2a) - 1, which divides (q^(p-1))^(2a) - 1. Lifting the exponent (Mathlib
-- padicValNat.pow_sub_pow, p odd, p | q^(p-1) - 1 by Fermat) gives v_p of that number =
-- v_p(q^(p-1) - 1) + v_p(2a) = v_p(q^(p-1) - 1) + v_p(a).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R2_H2_R1.H3 := by
  show ∀ p q a : ℕ, p.Prime → p ≠ 2 → q.Prime → p ∣ 1 + q ^ a →
    (1 + q ^ a).factorization p ≤ (q ^ (p - 1) - 1).factorization p + a.factorization p
  intro p q a hp hp2 hq hdiv
  haveI := Fact.mk hp
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hn2 (by simpa using hdiv)
  have hqp : ¬ p ∣ q := by
    intro h
    have h1 : p ∣ q ^ a := dvd_pow h ha0
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rw [add_comm]; exact hdiv)
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  have hq1 : 1 < q ^ (p - 1) := one_lt_pow₀ hq.one_lt (by omega)
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (by rintro rfl; exact hqp dvd_rfl)
  have hfer : p ∣ q ^ (p - 1) - 1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact (Nat.modEq_iff_dvd' hq1.le).mp h.symm
  have hxp : ¬ p ∣ q ^ (p - 1) := fun h => hqp (hp.dvd_of_dvd_pow h)
  have hLTE := padicValNat.pow_sub_pow hpodd hq1 hfer hxp (n := 2 * a) (by omega)
  rw [one_pow] at hLTE
  have hv2a : padicValNat p (2 * a) = padicValNat p a := by
    rw [padicValNat.mul two_ne_zero ha0, padicValNat.eq_zero_of_not_dvd hn2, zero_add]
  have hdvd : 1 + q ^ a ∣ (q ^ (p - 1)) ^ (2 * a) - 1 := by
    have e1 : 1 + q ^ a ∣ q ^ (2 * a) - 1 := by
      have e : q ^ (2 * a) - 1 = (q ^ a + 1) * (q ^ a - 1) := by
        rw [show q ^ (2 * a) = (q ^ a) ^ 2 by rw [← pow_mul, Nat.mul_comm a 2], ← Nat.sq_sub_sq,
          one_pow]
      rw [e, add_comm]
      exact dvd_mul_right _ _
    have e2 : q ^ (2 * a) - 1 ∣ (q ^ (p - 1)) ^ (2 * a) - 1 := by
      have e : (q ^ (p - 1)) ^ (2 * a) = (q ^ (2 * a)) ^ (p - 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (p - 1) (2 * a)]
      rw [e]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ (2 * a)) 1 (p - 1)
    exact e1.trans e2
  have hne : (q ^ (p - 1)) ^ (2 * a) - 1 ≠ 0 := by
    have : 1 < (q ^ (p - 1)) ^ (2 * a) := one_lt_pow₀ hq1 (by omega)
    omega
  have hle : (1 + q ^ a).factorization p ≤ ((q ^ (p - 1)) ^ (2 * a) - 1).factorization p :=
    (Nat.factorization_le_iff_dvd (by omega) hne).mpr hdvd p
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hle
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  omega
