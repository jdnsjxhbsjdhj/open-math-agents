import OMAReductions.R_oeis_a326381_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a326381_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p) → (p = 31 ∨ p = 8191)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p) → (p = 31 ∨ p = 8191)

theorem main : H1 → H2 → OMA.R_oeis_a326381_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a326381_R1_H1_R1
