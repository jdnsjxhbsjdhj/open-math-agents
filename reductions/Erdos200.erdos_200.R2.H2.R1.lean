import OMAReductions.R_Erdos200_erdos_200_R2

/-!
Use the middle third to force the small primes into the step. The final
third then starts beyond the entire sieving range. The remaining conjectural
sieve statement concerns only steps divisible by the small primes.
-/

namespace OMA.R_Erdos200_erdos_200_R2_H2_R1

/-- Each prime up to k sees a complete residue system unless it divides d.
The resulting primorial exceeds 2^k eventually by the prime number theorem. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k a d : ℕ, K ≤ k → k < a → 0 < d →
    (∀ i : ℕ, i < k → Nat.Prime (a + i * d)) →
    2 ^ k ≤ d ∧ ∀ p : ℕ, p.Prime → p ≤ k → p ∣ d

/-- Uniform covering by the residue classes from primes in (k, 2^k].
Only the start and step are bounded, and primality of terms is not assumed. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ K : ℕ, ∀ k a d : ℕ, K ≤ k →
    2 ^ k < a → a ≤ 2 ^ (C * k) → 0 < d → d ≤ 2 ^ (C * k) →
    (∀ p : ℕ, p.Prime → p ≤ k → p ∣ d ∧ ¬ p ∣ a) →
    ∃ i p : ℕ, i < k ∧ p.Prime ∧ k < p ∧ p ≤ 2 ^ k ∧ p ∣ a + i * d

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R2.H2 := by
  rintro ⟨A, hA⟩ hB m hm
  obtain ⟨B, hB⟩ := hB (5 * m) (by omega)
  refine ⟨2 ^ (m * (3 * (A + B + 1))), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) hn)
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mp
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hm]
  unfold Erdos200.longestPrimeArithmeticProgressions
  apply csSup_le'
  rintro l ⟨s, hs, hap, hp⟩
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [Nat.mul_comm]
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  by_cases hl : l ≤ 3 * (A + B + 1)
  · exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left m hl)) hn
  by_contra! hbad
  let k := l / 3
  have hk : 0 < k := by omega
  obtain ⟨a, d, he⟩ := hap.eq
  have mem : ∀ j : ℕ, j < l → a + j * d ∈ s := by
    intro j hj
    rw [he]
    exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
  have ha : 1 ≤ a := by simpa using (hs (mem 0 (by omega))).1
  have hd : 0 < d := by
    by_contra! hz
    have hd0 : d = 0 := by omega
    have hsingle : s = {a} := by
      apply Set.Subset.antisymm
      · rw [he]
        rintro x ⟨j, _, rfl⟩
        simp [hd0]
      · exact Set.singleton_subset_iff.mpr (by simpa using mem 0 (by omega))
    have hlen := hap.congr (Set.IsAPOfLength.one.mpr ⟨a, hsingle⟩)
    have : l = 1 := by exact_mod_cast hlen
    omega
  have block : ∀ j i : ℕ, j + i < l → Nat.Prime (a + j * d + i * d) := by
    intro j i hi
    simpa only [add_mul, add_assoc] using hp _ (mem (j + i) hi)
  have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k hd
  obtain ⟨hlarge, hdiv⟩ := hA k (a + k * d) d (by omega) (by omega) hd
    (fun i hi => block k i (by omega))
  have hbound : n ≤ 2 ^ (5 * m * k) := by
    apply le_trans hbad.le
    apply Nat.pow_le_pow_right (by decide)
    rw [show 5 * m * k = m * (5 * k) by ring]
    exact Nat.mul_le_mul_left m (by omega)
  have hstart := le_trans (hs (mem (2 * k) (by omega))).2 hbound
  have hstep : d ≤ 2 * k * d := Nat.le_mul_of_pos_left d (by omega)
  obtain ⟨i, p, hi, hprime, _, hsmall, hdvd⟩ :=
    hB k (a + 2 * k * d) d (by omega) (by omega) hstart hd (by omega) (by
      intro q hq hqk
      refine ⟨hdiv q hq hqk, fun hqa => ?_⟩
      have eq := (Nat.dvd_prime_two_le (hp _ (mem (2 * k) (by omega))) hq.two_le).mp hqa
      have : k ≤ 2 * k * d := le_trans (by omega : k ≤ 2 * k) (Nat.le_mul_of_pos_right _ hd)
      omega)
  have heq := (Nat.dvd_prime_two_le (block (2 * k) i (by omega)) hprime.two_le).mp hdvd
  omega

end OMA.R_Erdos200_erdos_200_R2_H2_R1
