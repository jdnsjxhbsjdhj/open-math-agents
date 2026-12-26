import OMAReductions.R_oeis_a261304_R1

/-!
Split H2 at s = 300.
-/

namespace OMA.R_oeis_a261304_R1_H2_R1

open OMA.S_oeis_a261304 (a)

def H1 : Prop :=
  ∀ s n : ℕ, s ≤ 300 → 1 ≤ s → s < n → a s = 0 → (∀ m, s < m → m ≤ n → 0 < a m) →
    1 < Nat.gcd (a n) (4 * n + 3) → 0 < a (n + 1) →
    20 * s + 19 ≤ 4 * a (n + 1) + (4 * (n + 1) + 3) + (4 * s + 3)

def H2 : Prop :=
  ∀ s n : ℕ, 300 < s → 1 ≤ s → s < n → a s = 0 → (∀ m, s < m → m ≤ n → 0 < a m) →
    1 < Nat.gcd (a n) (4 * n + 3) → 0 < a (n + 1) →
    20 * s + 19 ≤ 4 * a (n + 1) + (4 * (n + 1) + 3) + (4 * s + 3)

theorem main : H1 → H2 → OMA.R_oeis_a261304_R1.H2 := by
  intro h1 h2 s n
  by_cases hle : s ≤ 300
  · exact h1 s n hle
  · exact h2 s n (by omega)

end OMA.R_oeis_a261304_R1_H2_R1
