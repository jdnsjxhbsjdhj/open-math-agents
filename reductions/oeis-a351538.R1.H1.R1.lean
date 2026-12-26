import OMAReductions.R_oeis_a351538_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a351538_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → OMA.S_oeis_a351538.InSeq k → (k / 2).primeFactors.card = 2 →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → OMA.S_oeis_a351538.InSeq k → (k / 2).primeFactors.card = 2 →
    ¬ IsSquare (k / 2) → ¬ Squarefree (k / 2) → OMA.S_oeis_a351538.A351555 k ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a351538_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a351538_R1_H1_R1
