import OMAReductions.R_Erdos396_erdos_396_R48

namespace OMA.R_Erdos396_erdos_396_R48_H2_R1

private theorem growth (n : ℕ) : 4 ^ n ≤ (n + 1) * n.centralBinom := by
  by_cases h : 4 ≤ n
  · exact (Nat.four_pow_lt_mul_centralBinom n h).le.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ n))
  · interval_cases n <;> decide

/-- For small primes the progression forces k+1 trailing digits equal to p-1.
The valuations of n, ..., n-k then agree with those of 1, ..., k+1,
whose total is at most k+1 by Legendre's formula. -/
def H1 : Prop :=
  ∀ k B n p : ℕ, k < B → k < n → B.factorial ^ (k + 1) ∣ n + 1 →
    p.Prime → p ≤ B → padicValNat p (n.descFactorial (k + 1)) ≤
      ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i : ℕ => p ^ i ≤ n % p ^ i + n % p ^ i)).card

/-- Find a point on the progression controlling only primes above a freely
chosen cutoff. Each such prime divides at most one term of the block. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, k < B ∧ k < n ∧ B.factorial ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p →
      padicValNat p (n.descFactorial (k + 1)) ≤
      ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i : ℕ => p ^ i ≤ n % p ^ i + n % p ^ i)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R48.H2 := by
  intro small large k
  obtain ⟨B, n, hB, hn, hm, hl⟩ := large k
  have hd : n.descFactorial (k + 1) ∣ n.centralBinom := by
    apply (Nat.factorization_le_iff_dvd
      (Nat.descFactorial_pos.mpr hn).ne' (Nat.centralBinom_ne_zero n)).mp
    intro p
    by_cases hp : p.Prime
    · letI : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        Nat.centralBinom_eq_two_mul_choose, two_mul, padicValNat_choose' (Nat.lt_succ_self _)]
      rcases le_or_gt p B with h | h
      · exact small k B n p hB hn hm hp h
      · exact hl p hp h
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  obtain ⟨q, hq⟩ := hd
  refine ⟨n, q, hn, hq, (growth n).trans ?_⟩
  rw [hq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n _))

end OMA.R_Erdos396_erdos_396_R48_H2_R1
