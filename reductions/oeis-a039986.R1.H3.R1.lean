import OMAReductions.R_oeis_a039986_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a039986_R1_H3_R1

open OMA.S_oeis_a039986

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

theorem main : H1 → H2 → OMA.R_oeis_a039986_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a039986_R1_H3_R1
