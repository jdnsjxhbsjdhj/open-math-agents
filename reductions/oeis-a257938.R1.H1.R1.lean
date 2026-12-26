import OMAReductions.R_oeis_a257938_R1

/-!
Split H1 at m = 0.
-/

namespace OMA.R_oeis_a257938_R1_H1_R1

open Finset OMA.S_oeis_a257938

def H1 : Prop :=
  ∀ m : ℤ, m ≤ 0 → m ≠ 0 → ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧
    p.Prime ∧ q.Prime ∧ (((p : ℤ) + m) * ((q : ℤ) + m) - m).toNat.Prime

def H2 : Prop :=
  ∀ m : ℤ, 0 < m → m ≠ 0 → ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧
    p.Prime ∧ q.Prime ∧ (((p : ℤ) + m) * ((q : ℤ) + m) - m).toNat.Prime

theorem main : H1 → H2 → OMA.R_oeis_a257938_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 0
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a257938_R1_H1_R1
