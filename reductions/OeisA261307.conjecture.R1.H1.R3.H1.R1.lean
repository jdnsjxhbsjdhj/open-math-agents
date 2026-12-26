import OMAReductions.R_OeisA261307_conjecture_R1_H1_R3

/-!
Split H1 at m0 = 300.
-/

namespace OMA.R_OeisA261307_conjecture_R1_H1_R3_H1_R1

open OeisA261307

def H1 : Prop :=
  ∀ m0 m : ℕ, m0 ≤ 300 → 3 ≤ m0 → a (m0 - 1) = 0 → m0 ≤ m → (∀ j, m0 ≤ j → j < m → a j ≠ 0) →
      a (m - 1) ≠ 0 → 1 < Nat.gcd (a (m - 1)) (7*(m - 1) + 6) →
        Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
          9*(a m0 - a m) + 9*(Nat.sqrt (56*m0 - 1)) + 9 ≤ 7*m0

def H2 : Prop :=
  ∀ m0 m : ℕ, 300 < m0 → 3 ≤ m0 → a (m0 - 1) = 0 → m0 ≤ m → (∀ j, m0 ≤ j → j < m → a j ≠ 0) →
      a (m - 1) ≠ 0 → 1 < Nat.gcd (a (m - 1)) (7*(m - 1) + 6) →
        Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
          9*(a m0 - a m) + 9*(Nat.sqrt (56*m0 - 1)) + 9 ≤ 7*m0

theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1_H1_R3.H1 := by
  intro h1 h2 m0 m
  by_cases hle : m0 ≤ 300
  · exact h1 m0 m hle
  · exact h2 m0 m (by omega)

end OMA.R_OeisA261307_conjecture_R1_H1_R3_H1_R1
