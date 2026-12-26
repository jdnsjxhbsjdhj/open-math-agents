import OMAReductions.R_oeis_a024451_R1_H2_R1

/-!
Split H4 at r = 300.
-/

namespace OMA.R_oeis_a024451_R1_H2_R1_H4_R1

open OMA.S_oeis_a024451 (a)

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1_H2_R1.H4 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a024451_R1_H2_R1_H4_R1
