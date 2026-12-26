import OMAReductions.R_oeis_a168147_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a168147_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 0 < a →
    Irreducible ((C (a : ℚ)) * X ^ 3 + C (b : ℚ)) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ¬ q ∣ a * n ^ 3 + b) →
    {n : ℕ | (a * n ^ 3 + b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a168147_R1.H1 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a168147_R1_H1_R1
