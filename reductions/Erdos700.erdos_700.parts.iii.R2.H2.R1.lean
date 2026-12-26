import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2

namespace OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1

open Finset

private theorem saving (n j d : ℕ) (hj : 1 < j) (hjn : j ≤ n / 2) (hd : 0 < d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d →
      (n.choose j).factorization p + d.factorization p ≤ n.factorization p) :
    Erdos700.f n * d ≤ n := by
  have hn : 0 < n := by omega
  have hg := Nat.gcd_pos_of_pos_left (n.choose j) hn
  apply le_trans (Nat.mul_le_mul_right d (Erdos700.f_le n j hj hjn))
  apply Nat.le_of_dvd hn
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos hg hd).ne' hn.ne').mp
  rw [Nat.factorization_mul hg.ne' hd.ne']
  intro p
  rw [Finsupp.add_apply]
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · exact le_trans (Nat.add_le_add_right
        (Nat.factorization_le_factorization_of_dvd_right (Nat.gcd_dvd_right _ _)
          hg.ne' (Nat.choose_pos (show j ≤ n by omega)).ne') _) (h p hp hpd)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd, add_zero]
      exact Nat.factorization_le_factorization_of_dvd_right (Nat.gcd_dvd_left _ _) hg.ne' hn.ne'
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Local valuation formula for a prime power dividing n. This follows by
multiplying the binomial coefficient by p^a and applying Lucas to
choose (n-1) (p^a-1), whose lower a digits match those of n-1. -/
def H1 : Prop :=
  ∀ n p a : ℕ, 0 < n → p.Prime → p ^ a ∣ n →
    (n.choose (p ^ a)).factorization p + a = n.factorization p

/-- In the remaining smooth case, find a single split n = j + (n-j)
with few carries simultaneously at primes dividing a large weight d.
Only the primes in d impose constraints, and carries are allowed. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n →
    (∀ p a : ℕ, a ≠ 0 → p.Prime → p ^ a ∣ n → p ^ a < n → p ^ a < Nat.log 2 n ^ k) →
    ∃ j d : ℕ, 1 < j ∧ j ≤ n / 2 ∧ 0 < d ∧ Nat.log 2 n ^ k ≤ C * d ∧
      ∀ p : ℕ, p.Prime → p ∣ d →
        #{i ∈ Ico 1 (Nat.log p n + 1) | p ^ i ≤ j % p ^ i + (n-j) % p ^ i} +
          d.factorization p ≤ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R2.H2 := by
  intro localVal smooth k
  obtain ⟨C, hC⟩ := smooth k
  refine ⟨C + 1, ?_⟩
  intro n hnp hn
  by_cases hs : ∀ p a : ℕ, a ≠ 0 → p.Prime → p ^ a ∣ n → p ^ a < n → p ^ a < Nat.log 2 n ^ k
  · obtain ⟨j,d,hj,hjn,hd,hw,hcarry⟩ := hC n hnp hn hs
    have hb : Erdos700.f n * d ≤ n := by
      apply saving n j d hj hjn hd
      intro p hp hpd
      rw [Nat.factorization_choose hp (show j ≤ n by omega) (Nat.lt_succ_self (Nat.log p n))]
      exact hcarry p hp hpd
    calc
      _ ≤ Erdos700.f n * (C * d) := Nat.mul_le_mul_left _ hw
      _ = C * (Erdos700.f n * d) := by ring
      _ ≤ (C + 1) * n := Nat.mul_le_mul (by omega) hb
  · push Not at hs
    obtain ⟨p,a,ha,hp,hd,hlt,hw⟩ := hs
    have hj := one_lt_pow₀ hp.one_lt ha
    have hjn : p ^ a ≤ n / 2 := by
      obtain ⟨m,hm⟩ := hd
      have hm2 : 2 ≤ m := by
        by_contra! h
        interval_cases m <;> simp_all only [mul_zero, mul_one] <;> omega
      have hmul := Nat.mul_le_mul_left (p ^ a) hm2
      omega
    have hb : Erdos700.f n * p ^ a ≤ n := by
      apply saving n _ _ hj hjn (by omega)
      intro q hq hqd
      have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
      subst q
      rw [Nat.factorization_pow, Nat.Prime.factorization hp]
      simpa using (localVal n p a (by omega) hp hd).le
    exact ((Nat.mul_le_mul_left _ hw).trans hb).trans (by nlinarith)

end OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1
