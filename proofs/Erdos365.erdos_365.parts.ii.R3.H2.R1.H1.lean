import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3_H2_R1

open Finset Nat

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1.H1 := by
  intro n hn h₀ h₁
  let m := n * (n + 1)
  have hm : m ≠ 0 := by unfold m; positivity
  have powerful : Powerful m := by
    intro p hp
    have pp := prime_of_mem_primeFactors hp
    rcases pp.dvd_mul.mp (dvd_of_mem_primeFactors hp) with h | h
    · exact dvd_mul_of_dvd_left (h₀ p (mem_primeFactors.mpr ⟨pp, h, hn.ne'⟩)) _
    · exact dvd_mul_of_dvd_right (h₁ p (mem_primeFactors.mpr ⟨pp, h, by omega⟩)) _
  -- Every odd valuation is at least three. Use each such prime just once in d.
  let e := m.factorization
  refine ⟨∏ p ∈ m.primeFactors.filter (fun p => e p % 2 = 1), p,
          ∏ p ∈ m.primeFactors, p ^ ((e p - 3 * (e p % 2)) / 2), ?_, ?_, ?_⟩
  · have prime (p : ℕ) (hp : p ∈ m.primeFactors.filter (fun p => e p % 2 = 1)) : p.Prime :=
      prime_of_mem_primeFactors (mem_filter.mp hp).1
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
      fun p hp => (prime p hp).squarefree
    exact coprime_iff_isRelPrime.mp ((coprime_primes (prime p hp) (prime q hq)).mpr hne)
  · exact prod_pos fun p hp => pow_pos (prime_of_mem_primeFactors hp).pos _
  rw [prod_filter, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine (show m = ∏ p ∈ m.primeFactors, p ^ e p from
    (prod_factorization_pow_eq_self hm).symm).trans (prod_congr rfl ?_)
  intro p hp
  have he : 2 ≤ e p :=
    ((prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hm).mp (powerful p hp)
  have h : (if e p % 2 = 1 then p else 1) = p ^ (e p % 2) := by
    rcases Nat.mod_two_eq_zero_or_one (e p) with h | h <;> simp [h]
  rw [h, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega
