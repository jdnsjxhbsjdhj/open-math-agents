import OMAReductions.R_oeis_a024451_R1_H3_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a024451_R1_H3_R1_H1_R1

open OMA.S_oeis_a024451 (a)

def H1 : Prop :=
  ∀ r n : ℕ, r ≤ 300 → r.Prime → 1200 < r → r ≤ 1000000 → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

def H2 : Prop :=
  ∀ r n : ℕ, 300 < r → r.Prime → 1200 < r → r ≤ 1000000 → 1 ≤ n →
    n < Nat.count Nat.Prime r → ¬ r*r ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1_H3_R1.H1 := by
  intro h1 h2 r n
  by_cases hle : r ≤ 300
  · exact h1 r n hle
  · exact h2 r n (by omega)

end OMA.R_oeis_a024451_R1_H3_R1_H1_R1
