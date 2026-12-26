import OMAReductions.R_oeis_a137051_R1_H2_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_oeis_a137051_R1_H2_R1_H2_R1

open OMA.S_oeis_a137051

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=95441 → ¬ UsesDigits (r^4)

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → 10^12 ≤ r → UsesDigits (r^2) →
    4 ≤ (Nat.digits 10 (r^2)).toFinset.card →
    r^2%100000=95441 → ¬ UsesDigits (r^4)

theorem main : H1 → H2 → OMA.R_oeis_a137051_R1_H2_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a137051_R1_H2_R1_H2_R1
