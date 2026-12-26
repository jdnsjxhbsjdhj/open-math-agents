import OMAReductions.R_oeis_a372891_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a372891_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 97 ≤ p → p % 24 = 13 →
    (p % 17 = 1 ∨ p % 17 = 2 ∨ p % 17 = 4 ∨ p % 17 = 8) →
    jacobiSym (p : ℤ) 257 = 1 → jacobiSym (p : ℤ) 65537 = 1 →
    jacobiSym (p : ℤ) 4294967297 = 1 →
    ¬ (∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 97 ≤ p → p % 24 = 13 →
    (p % 17 = 1 ∨ p % 17 = 2 ∨ p % 17 = 4 ∨ p % 17 = 8) →
    jacobiSym (p : ℤ) 257 = 1 → jacobiSym (p : ℤ) 65537 = 1 →
    jacobiSym (p : ℤ) 4294967297 = 1 →
    ¬ (∀ i ≥ 2, IsSquare (Nat.fermatNumber i : ZMod p))

theorem main : H1 → H2 → OMA.R_oeis_a372891_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a372891_R1_H1_R1_H1_R1
