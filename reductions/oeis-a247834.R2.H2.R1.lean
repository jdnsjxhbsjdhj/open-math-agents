import OMAReductions.R_oeis_a247834_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a247834_R2_H2_R1

open Finset OMA.S_oeis_a247834

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → 5 ≤ p → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

theorem main : H1 → H2 → OMA.R_oeis_a247834_R2.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a247834_R2_H2_R1
