import OMAReductions.R_oeis_a046232_R1

/-!
Split H1 interval 1 < k at k = 301.
-/

namespace OMA.R_oeis_a046232_R1_H1_R1

open OMA.S_oeis_a046232
open PowerSeries in

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → k % 4 = 1 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
    ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → k % 4 = 1 →
    (Nat.digits 4 (k ^ 3)).reverse = Nat.digits 4 (k ^ 3) →
    ∃ n : ℕ, 0 < n ∧ k = 4 ^ n + 1

theorem main : H1 → H2 → OMA.R_oeis_a046232_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a046232_R1_H1_R1
