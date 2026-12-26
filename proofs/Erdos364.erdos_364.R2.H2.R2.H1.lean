import OMAReductions.R_Erdos364_erdos_364_R2_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R2_H2_R2.H1 := by
  intro n hn
  by_cases h : n = 0
  · exact ⟨0, 1, by simp [h]⟩
  -- Remove a single cube at each prime of odd valuation.
  let e := n.factorization
  refine ⟨∏ p ∈ n.primeFactors, p ^ ((e p - 3 * (e p % 2)) / 2),
          ∏ p ∈ n.primeFactors, p ^ (e p % 2), ?_⟩
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine (show n = ∏ p ∈ n.primeFactors, p ^ e p from
    (Nat.prod_factorization_pow_eq_self h).symm).trans (prod_congr rfl ?_)
  intro p hp
  have he : 2 ≤ e p :=
    ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization h).mp (hn p hp)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega
