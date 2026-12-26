import OMAReductions.R_oeis_a323250_R3

namespace OMA.R_oeis_a323250_R3_H2_R1

/-- The ternary congruence excludes small cofactors and every cofactor whose
cube is no greater than the ternary prime power in the root. -/
def H1 : Prop := ∀ a m : ℕ, 0 < a → 0 < m → Odd m → ¬ 3 ∣ m →
  (m ≤ 34 ∨ m ^ 3 ≤ 3 ^ a) →
  ¬ (m ^ 6 ≡ 27 * (2 * a + 1) * (m ^ 2).divisors.card
    [MOD ∑ j ∈ Finset.range (2 * a + 1), 3 ^ j])

/-- Cofactors above 34 whose cubes exceed the ternary prime power in the root. -/
def H2 : Prop := ∀ a m : ℕ, 0 < a → 0 < m → Odd m → ¬ 3 ∣ m →
  34 < m → 3 ^ a < m ^ 3 →
  (m ^ 6 ≡ 27 * (2 * a + 1) * (m ^ 2).divisors.card
    [MOD ∑ j ∈ Finset.range (2 * a + 1), 3 ^ j]) →
  (∀ l : ℕ, l.Prime →
    (∑ p ∈ (3 ^ a * m).primeFactors.filter (fun p => p % l = 1 % l),
      (2 * (3 ^ a * m).factorization p + 1).factorization l) ≤ 6 * (3 ^ a * m).factorization l) →
  ¬ (((3 ^ a * m) ^ 2) ^ 3 ≡ ((3 ^ a * m) ^ 2).divisors.card
    [MOD ∑ d ∈ ((3 ^ a * m) ^ 2).divisors, d])

theorem main : H1 → H2 → OMA.R_oeis_a323250_R3.H2 := by
  intro small rest a m ha hm ho hm3 hc hv
  by_cases h : m ≤ 34 ∨ m ^ 3 ≤ 3 ^ a
  · exact (small a m ha hm ho hm3 h hc).elim
  · exact rest a m ha hm ho hm3 (lt_of_not_ge fun hm => h (Or.inl hm))
      (lt_of_not_ge fun ha => h (Or.inr ha)) hc hv

end OMA.R_oeis_a323250_R3_H2_R1
