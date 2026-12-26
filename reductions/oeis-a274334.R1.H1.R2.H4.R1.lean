import OMAReductions.R_oeis_a274334_R1_H1_R2

/-!
Split H4 at p = 300.
-/

namespace OMA.R_oeis_a274334_R1_H1_R2_H4_R1

open OMA.S_oeis_a274334

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1000000 ≤ p →
    (∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → a + b + c = p →
      3 * ((a + b) * (b + c) * (c + a)) ≠ m ^ 3) →
    IsTerm p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1000000 ≤ p →
    (∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → a + b + c = p →
      3 * ((a + b) * (b + c) * (c + a)) ≠ m ^ 3) →
    IsTerm p

theorem main : H1 → H2 → OMA.R_oeis_a274334_R1_H1_R2.H4 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a274334_R1_H1_R2_H4_R1
