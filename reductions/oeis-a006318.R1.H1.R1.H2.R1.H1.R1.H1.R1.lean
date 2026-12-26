import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1

/-!
Split H1 interval 37 ≤ n at n = 337.
-/

namespace OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Polynomial OMA.S_oeis_a006318

def H1 : Prop :=
  ∀ n : ℕ, 37 ≤ n → n ≤ 337 → n.Prime → (2 * n - 1).Prime →
    (schroder n : ZMod (2 * n - 1)) = 0 → (schroder (n - 1) : ZMod (2 * n - 1)) ≠ 0 →
    ¬ schroderPoly (2 * n - 1) (n - 1) ∣ (X ^ (2 * n - 2) - 1 : (ZMod (2 * n - 1))[X])

def H2 : Prop :=
  ∀ n : ℕ, 337 < n → n.Prime → (2 * n - 1).Prime →
    (schroder n : ZMod (2 * n - 1)) = 0 → (schroder (n - 1) : ZMod (2 * n - 1)) ≠ 0 →
    ¬ schroderPoly (2 * n - 1) (n - 1) ∣ (X ^ (2 * n - 2) - 1 : (ZMod (2 * n - 1))[X])

theorem main : H1 → H2 → OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 337
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H1_R1_H1_R1
