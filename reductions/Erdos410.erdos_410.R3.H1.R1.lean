import OMAReductions.R_Erdos410_erdos_410_R3

namespace OMA.R_Erdos410_erdos_410_R3_H1_R1

open ArithmeticFunction

/-- Open distribution question for the squarefree part of each iterate.
For each prime p, the number of distinct primes congruent to -1 modulo p
in that part tends to infinity. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℕ, p.Prime → ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ S : Finset ℕ, r ≤ S.card ∧ S ⊆ ((sigma 1)^[k] n).primeFactors ∧
      ∀ q ∈ S, Odd (((sigma 1)^[k] n).factorization q) ∧ p ∣ q + 1

/-- Local contribution from an odd exponent. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → Odd e → q + 1 ∣ sigma 1 (q ^ e)

theorem local_contribution : H2 := by
  rintro q e hq ⟨t, rfl⟩
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [Finset.sum_range_succ, Nat.add_comm]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    apply dvd_add ih
    refine ⟨q ^ (2 * t + 1 + 1), ?_⟩
    rw [pow_succ q (2 * t + 1 + 1)]
    ring

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R3.H1 := by
  intro h1 h2 n hn m
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p r hp =>
    intro _
    obtain ⟨K, hK⟩ := h1 n hn p hp r
    refine ⟨K + 1, ?_⟩
    rintro (_ | k) hk
    · omega
    obtain ⟨S, hr, hs, hq⟩ := hK k (by omega)
    have hx := R_Erdos410_erdos_410_R3.iterate_pos (n := n) (by omega) k
    rw [Function.iterate_succ_apply', isMultiplicative_sigma.multiplicative_factorization _ hx.ne']
    apply (pow_dvd_pow p hr).trans
    rw [← Finset.prod_const]
    rw [Finsupp.prod, Nat.support_factorization]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    refine Finset.prod_dvd_prod_of_dvd _ _ ?_
    intro q h
    exact (hq q h).2.trans (h2 q _ (Nat.prime_of_mem_primeFactors (hs h)) (hq q h).1)
  | coprime a b ha hb hab ia ib =>
    intro _
    obtain ⟨A, hA⟩ := ia (by omega)
    obtain ⟨B, hB⟩ := ib (by omega)
    exact ⟨max A B, fun k hk => hab.mul_dvd_of_dvd_of_dvd
      (hA k (le_trans (le_max_left _ _) hk)) (hB k (le_trans (le_max_right _ _) hk))⟩

end OMA.R_Erdos410_erdos_410_R3_H1_R1
