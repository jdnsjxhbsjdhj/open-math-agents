import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1
