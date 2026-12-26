import OMAReductions.R_mo_369515_R1

/-!
Split H1 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_mo_369515_R1_H1_R1

open OMA.S_mo_369515
open Polynomial (X)

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → Even n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Even n →
    (UniqueFactorizationMonoid.normalizedFactors (M n).charpoly).toFinset.card = n + 1

theorem main : H1 → H2 → OMA.R_mo_369515_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_369515_R1_H1_R1
