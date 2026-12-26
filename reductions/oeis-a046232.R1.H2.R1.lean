import OMAReductions.R_oeis_a046232_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a046232_R1_H2_R1

open OMA.S_oeis_a046232
open PowerSeries in

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 4 = 3 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) → False

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 4 = 3 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) → False

theorem main : H1 → H2 → OMA.R_oeis_a046232_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a046232_R1_H2_R1
