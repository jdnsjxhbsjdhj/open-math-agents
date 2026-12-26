import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R2

/-- Kummer's criterion, in the direction needed for the sieve. -/
def H1 : Prop :=
  ∀ n k p : ℕ, k ≤ n → p.Prime →
    (∀ a : ℕ, 1 ≤ a → k % (p ^ a) + (n - k) % (p ^ a) < p ^ a) →
    ¬ p ∣ Nat.choose n k

/-- Arbitrarily large lengths admit a carry-free window meeting the divisors of k!.
No restriction is imposed on how many divisors it contains. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k n d : ℕ, B ≤ k ∧ 2 * k ≤ n ∧ n - k < d ∧ d ≤ n ∧
    d ∣ Nat.factorial k ∧
    ∀ p : ℕ, p.Prime → p ≤ k →
      ∀ a : ℕ, 1 ≤ a → k % (p ^ a) + (n - k) % (p ^ a) < p ^ a

/-- A separate sparsity conjecture corresponding to part (ii). Beyond a fixed
length any two factorial divisors in a carry-free window coincide. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → 2 * k ≤ n →
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∀ a : ℕ, 1 ≤ a → k % (p ^ a) + (n - k) % (p ^ a) < p ^ a) →
    ∀ d e : ℕ, n - k < d → d ≤ n → d ∣ Nat.factorial k →
      n - k < e → e ≤ n → e ∣ Nat.factorial k → d = e

theorem main : H1 → H2 → H3 → OMA.R_Erdos1093_erdos_1093_parts_i_R1.H2 := by
  intro kummer hits sparse B
  obtain ⟨K, hs⟩ := sparse
  obtain ⟨k, n, d, hb, hn, hd, hdn, hdf, hc⟩ := hits (max B K)
  have rough : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p := by
    intro p hp hpdiv
    exact lt_of_not_ge fun h => kummer n k p (by omega) hp (hc p hp h) hpdiv
  refine ⟨k, n, n - d, by omega, by omega, hn, by omega, ?_, ?_, rough⟩
  · intro p hp hpd
    rw [show n - (n - d) = d by omega] at hpd
    exact hp.dvd_factorial.mp (dvd_trans hpd hdf)
  · intro i hi hne
    by_contra h
    have cop : Nat.Coprime (n - i) (Nat.choose n k) := by
      apply Nat.coprime_of_dvd
      intro p hp hpi hpc
      exact h ⟨p, hp, rough p hp hpc, hpi⟩
    have div : n - i ∣ Nat.factorial k * Nat.choose n k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact Finset.dvd_prod_of_mem (fun j : ℕ => n - j) (Finset.mem_range.mpr hi)
    have hf : n - i ∣ Nat.factorial k := cop.dvd_of_dvd_mul_right div
    have he := hs k n (by omega) hn hc d (n - i) hd hdn hdf (by omega) (by omega) hf
    omega

end OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R2
