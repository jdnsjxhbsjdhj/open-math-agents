import OMAReductions.R_oeis_a356037_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a356037_R2_H2_R1

open Finset OMA.S_oeis_a356037

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → 7023 ≤ k → k.choose 3 + 25000000 < n → n < (k+1).choose 3 + 343868 →
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → 7023 ≤ k → k.choose 3 + 25000000 < n → n < (k+1).choose 3 + 343868 →
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n

theorem main : H1 → H2 → OMA.R_oeis_a356037_R2.H2 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_oeis_a356037_R2_H2_R1
