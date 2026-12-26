import OMAReductions.R_Erdos396_erdos_396_R35

namespace OMA.R_Erdos396_erdos_396_R35_H2_R1

/-- Finite local problem. Take high powers of the small primes via a factorial power.
Then n-i is congruent to -(k+2+i), fixing its valuation for 0 ≤ i ≤ k.
Meanwhile the first summand ends in digits p-1 and the second is congruent
to -(2k+3), so all sufficiently high positions up to the chosen power carry. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (2 * k + 1).factorial ^ (4 * (k + 2) ^ 2) ∣ n + k + 2 →
    ∀ p : ℕ, p.Prime → p ≤ 2 * k + 1 →
      2 * (n.descFactorial (k + 1)).factorization p ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun i =>
          p ^ i ≤ (n + k + 1) % p ^ i + (2 * n - (n + k + 1)) % p ^ i).card

/-- Find a multiple of that factorial power whose shifted window has enough carries at
its large prime factors. Only those primes dividing the window matter. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (2 * k + 1).factorial ^ (4 * (k + 2) ^ 2) ∣ n + k + 2 ∧
    ∀ p : ℕ, p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      2 * (n.descFactorial (k + 1)).factorization p ≤
        ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter fun i =>
          p ^ i ≤ (n + k + 1) % p ^ i + (2 * n - (n + k + 1)) % p ^ i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R35.H2 := by
  intro localBound search k
  obtain ⟨n, hn, hm, large⟩ := search k
  have hd : n.descFactorial (k + 1) ≠ 0 :=
    (Nat.descFactorial_pos.mpr hn).ne'
  have hle : n + k + 1 ≤ 2 * n := by omega
  have hc := (Nat.choose_pos hle).ne'
  have bound (p : ℕ) (hp : p.Prime) (hdiv : p ∣ n.descFactorial (k + 1)) :
      2 * (n.descFactorial (k + 1)).factorization p ≤
        ((2 * n).choose (n + k + 1)).factorization p := by
    rw [Nat.factorization_choose hp hle (Nat.lt_succ_self _)]
    rcases le_or_gt p (2 * k + 1) with h | h
    · exact localBound k n hn hm p hp h
    · exact large p hp h hdiv
  refine ⟨n, hn, dvd_mul_of_dvd_left ?_ _, ?_⟩
  · apply (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hc).mp
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p.Prime
    · by_cases hdiv : p ∣ n.descFactorial (k + 1)
      · exact bound p hp hdiv
      · rw [Nat.factorization_eq_zero_of_not_dvd hdiv, mul_zero]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
      exact Nat.zero_le _
  · intro p hp _ hdiv
    apply (hp.pow_dvd_iff_le_factorization hc).mpr
    have := hp.factorization_pos_of_dvd hd hdiv
    exact le_trans (by omega) (bound p hp hdiv)

end OMA.R_Erdos396_erdos_396_R35_H2_R1
