import OMAReductions.R_oeis_a006370_R1_H4_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1

open Finset OMA.S_oeis_a006370

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 0 < k → collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < 31

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 0 < k → collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < 31

theorem main : H1 → H2 → OMA.R_oeis_a006370_R1_H4_R1_H2_R2.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1
