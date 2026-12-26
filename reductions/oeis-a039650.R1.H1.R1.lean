import OMAReductions.R_oeis_a039650_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a039650_R1_H1_R1

open OMA.S_oeis_a039650
open Function Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 4 = 1 → (∀ a : ℕ, p ≠ 2^(2^a)+1) →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = p →
      (∀ j < k, (phiPlusOne^[j]) n ≠ p) → k ≤ B

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 1 → (∀ a : ℕ, p ≠ 2^(2^a)+1) →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = p →
      (∀ j < k, (phiPlusOne^[j]) n ≠ p) → k ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a039650_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a039650_R1_H1_R1
