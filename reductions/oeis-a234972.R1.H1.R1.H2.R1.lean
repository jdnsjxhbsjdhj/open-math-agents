import OMAReductions.R_oeis_a234972_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a234972_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 → q % 8 = 7 →
    ¬ IsSquare (q : ZMod 31) →
    (¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a+b = 2*r) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 → q % 8 = 7 →
    ¬ IsSquare (q : ZMod 31) →
    (¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a+b = 2*r) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a234972_R1_H1_R1.H2 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a234972_R1_H1_R1_H2_R1
