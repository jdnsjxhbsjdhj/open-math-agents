import OMAReductions.R_Erdos647_erdos_647_R2_H3_R1

namespace OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R1

open ArithmeticFunction.sigma

/-- Trial division up to b (exclusive) bounds the number of remaining
prime factors, counted with multiplicity, by r when u < b^(r+1). -/
def H1 : Prop :=
  ∀ u b r : ℕ, 0 < u → 2 ≤ b → u < b ^ (r+1) →
    (∀ p : ℕ, p.Prime → p ∣ u → b ≤ p) → σ 0 u ≤ 2 ^ r

theorem roughBound : H1 := by
  intro u b r hu hb size rough
  let s := u.primeFactors
  let w := ∑ p ∈ s, u.factorization p
  have lower : b ^ w ≤ u := by
    calc
      b ^ w = ∏ p ∈ s, b ^ u.factorization p := (Finset.prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ p ∈ s, p ^ u.factorization p := by
        refine Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left ?_ _
        exact rough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      _ = u := (Nat.prod_primeFactors_pow_factorization hu.ne').symm
  have wr : w ≤ r := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < b) h)) (lower.trans_lt size)
  rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hu.ne']
  calc
    _ ≤ ∏ p ∈ s, 2 ^ u.factorization p :=
      Finset.prod_le_prod' fun p _ => (u.factorization p).lt_two_pow_self
    _ = 2 ^ w := Finset.prod_pow_eq_pow_sum ..
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) wr

/-- Extract complete powers of selected primes. The cofactor need only
pass trial division, and may be composite. -/
def H2 : Prop :=
  ∃ t : ℕ, 0 < t ∧
    (∀ k ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24} : Finset ℕ),
      Nat.Prime ((720720 / k) * t - 1)) ∧
    ∀ k : ℕ, 0 < k → k ≤ 720720*t →
      k ∉ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24} : Finset ℕ) →
      (k+3)^8 ≤ 45197^8*(720720*t-k) →
      (∀ A B C u : ℕ, A*B = 780296143507862696557498656000 → C ∣ 720720 →
        C*u = 720720*t-k → A.Coprime B → A.Coprime u → C.Coprime B → C.Coprime u →
        (k+3)^6 * (C*B) ≤ (σ 0 (C*B))^6 * (720720*t-k)) →
      ∃ (S : Finset ℕ) (e : ℕ → ℕ) (u b r : ℕ),
          (∀ p ∈ S, Nat.Prime p) ∧
          (∏ p ∈ S, p ^ e p) * u = 720720*t-k ∧
          Nat.Coprime (∏ p ∈ S, p ^ e p) u ∧
          0 < u ∧ 2 ≤ b ∧ u < b ^ (r+1) ∧
          (∀ p : ℕ, p.Prime → p ∣ u → b ≤ p) ∧
          (∏ p ∈ S, (e p + 1)) * 2 ^ r ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R2_H3_R1.H2 := by
  rintro bound ⟨t, ht, primes, checks⟩
  refine ⟨t, ht, primes, ?_⟩
  intro k pos le outside old sharp
  obtain ⟨S, e, u, b, r, hp, split, cop, hu, hb, size, rough, cost⟩ :=
    checks k pos le outside old sharp
  have count : σ 0 (∏ p ∈ S, p ^ e p) = ∏ p ∈ S, (e p + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun p => p ^ e p)]
    · exact Finset.prod_congr rfl fun p h =>
        ArithmeticFunction.sigma_zero_apply_prime_pow (hp p h)
    · intro p h q g ne
      exact (((Nat.coprime_primes (hp p h) (hp q g)).2 ne).pow_left _).pow_right _
  rw [← split, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop, count]
  exact (Nat.mul_le_mul_left _ (bound u b r hu hb size rough)).trans cost

end OMA.R_Erdos647_erdos_647_R2_H3_R1_H2_R1
