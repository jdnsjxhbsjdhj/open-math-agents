import OMAReductions.R_Erdos1142_erdos_1142_R1

namespace OMA.R_Erdos1142_erdos_1142_R1_H2_R1

/-- Every positive power has an earlier or equal representative in the first
p − 1 positions, by Fermat for odd primes and constancy for 2. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ, 1 ≤ k →
    ∃ j : ℕ, 1 ≤ j ∧ j < p ∧ j ≤ k ∧ Nat.ModEq p (2 ^ j) (2 ^ k)

/-- Sieve noncoverage. For each prime p, delete the progressions 2^j mod p
starting at 2^j + p² for 1 ≤ j < p. The cutoff preserves prime differences.
Only primes up to the square root of the candidate can delete it. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ∀ p : ℕ, Nat.Prime p → ∀ j : ℕ, 1 ≤ j → j < p →
      2 ^ j + p ^ 2 ≤ 4290 * m + 2145 →
      ¬ Nat.ModEq p (2 ^ j) (4290 * m + 2145)

/-- The powers of two cycle through 1, 2, 4, 8 modulo 15. -/
def H3 : Prop :=
  ∀ k : ℕ, 2 ^ k % 15 ≠ 14

theorem main : H1 → H2 → H3 → OMA.R_Erdos1142_erdos_1142_R1.H2 := by
  intro period sieve unit N
  obtain ⟨m, hm, avoid⟩ := sieve N
  refine ⟨m, hm, ?_⟩
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hpow : 2 ^ k ≤ 4290 * m + 2144 :=
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2).trans
      (Nat.pow_log_le_self 2 (by omega))
  let d := 4290 * m + 2145 - 2 ^ k
  change Nat.Prime d
  have hd : 0 < d := by unfold d; omega
  have hne : d ≠ 1 := by
    have := unit k
    unfold d
    omega
  by_contra hc
  have hp := Nat.minFac_prime hne
  obtain ⟨j, hj, hjp, hjk, heq⟩ := period _ hp k hk1
  have hs := Nat.minFac_sq_le_self hd hc
  have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hjk
  apply avoid _ hp j hj hjp (by unfold d at *; omega)
  exact heq.trans ((Nat.modEq_iff_dvd' (by omega : 2 ^ k ≤ 4290 * m + 2145)).mpr
    (Nat.minFac_dvd d))

end OMA.R_Erdos1142_erdos_1142_R1_H2_R1
