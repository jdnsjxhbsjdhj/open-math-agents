import OMAReductions.R_oeis_a293555_R1

namespace OMA.R_oeis_a293555_R1_H2_R1

open OMA.S_oeis_a293555

/-- Upward record inequality proved unconditionally across all `6276270 < m` whenever `k ∣ m` or `k` is prime (`m` is necessarily composite, so `3 ≤ m.divisors.card`). -/
def H1 : Prop :=
  ∀ m : ℕ, 6276270 < m → IsRecord A243822 m →
    ∀ k : ℕ, 1 ≤ k → k < m → (k ∣ m ∨ k.Prime) →
      A243822 k + k.divisors.card < A243822 m + m.divisors.card

/-- Remaining comparison indices `1 < k < m` that are composite non-divisors of `m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 6276270 < m → IsRecord A243822 m →
    ∀ k : ℕ, 1 ≤ k → k < m → ¬ (k ∣ m ∨ k.Prime) →
      A243822 k + k.divisors.card < A243822 m + m.divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a293555_R1.H2 := by
  intro h1 h2 m hm hr k hk1 hkm
  by_cases hcase : k ∣ m ∨ k.Prime
  · exact h1 m hm hr k hk1 hkm hcase
  · exact h2 m hm hr k hk1 hkm hcase

end OMA.R_oeis_a293555_R1_H2_R1
