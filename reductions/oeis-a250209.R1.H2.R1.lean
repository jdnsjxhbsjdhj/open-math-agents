import OMAReductions.R_oeis_a250209_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_oeis_a250209_R1_H2_R1

def H1 : Prop :=
  ∀ r u : ℕ, r ≤ 300 → 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))

def H2 : Prop :=
  ∀ r u : ℕ, 300 < r → 3 ≤ r → Odd u → 3 ≤ u → 25 ≤ 2 ^ r * u →
    ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * (2 ^ r * u))

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1.H2 := by
  intro h1 h2 r u
  by_cases hle : r ≤ 300
  · exact h1 r u hle
  · exact h2 r u (by omega)

end OMA.R_oeis_a250209_R1_H2_R1
