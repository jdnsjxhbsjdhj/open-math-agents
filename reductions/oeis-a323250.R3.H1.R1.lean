import OMAReductions.R_oeis_a323250_R3

namespace OMA.R_oeis_a323250_R3_H1_R1

/-- No positive power of an odd prime is the root of a square solution. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 3 ≤ p → 0 < e →
  ¬ (((p ^ e) ^ 2) ^ 3 ≡ ((p ^ e) ^ 2).divisors.card
    [MOD ∑ d ∈ ((p ^ e) ^ 2).divisors, d])

/-- The valuation conditions for roots coprime to 3 with multiple prime factors. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ 3 ∣ n →
  (¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p ^ e) →
  (∀ p ∈ n.primeFactors, p % 3 = 1 → ¬ 3 ∣ 2 * n.factorization p + 1) →
  (∀ l : ℕ, l.Prime →
    (∑ p ∈ n.primeFactors.filter (fun p => p % l = 1 % l),
      (2 * n.factorization p + 1).factorization l) ≤ 6 * n.factorization l) →
  ¬ ((n ^ 2) ^ 3 ≡ (n ^ 2).divisors.card [MOD ∑ d ∈ (n ^ 2).divisors, d])

theorem main : H1 → H2 → OMA.R_oeis_a323250_R3.H1 := by
  intro primePower other n hn hodd hthree hlocal hbound
  by_cases h : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ n = p ^ e
  · obtain ⟨p, e, hp, he, rfl⟩ := h
    have hmod := Nat.odd_iff.mp ((Nat.odd_pow_iff he.ne').mp hodd)
    have htwo := hp.two_le
    exact primePower p e hp (by omega) he
  · exact other n hn hodd hthree h hlocal hbound

end OMA.R_oeis_a323250_R3_H1_R1
