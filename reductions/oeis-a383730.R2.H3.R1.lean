import OMAReductions.R_oeis_a383730_R2

/-!
Split H3 at z = 0.
-/

namespace OMA.R_oeis_a383730_R2_H3_R1

open OMA.S_oeis_a383730

def H1 : Prop :=
  ∀ z : ℤ, z ≤ 0 → z ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z →
    (0 < z * (-1)^n → t (n+2) = t (n+1) + 1) ∧
    (z * (-1)^n < 0 → t (n+4) = t (n+3) + 1)

def H2 : Prop :=
  ∀ z : ℤ, 0 < z → z ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, a (n+2) = z →
    (0 < z * (-1)^n → t (n+2) = t (n+1) + 1) ∧
    (z * (-1)^n < 0 → t (n+4) = t (n+3) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a383730_R2.H3 := by
  intro h1 h2 z
  by_cases hle : z ≤ 0
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_oeis_a383730_R2_H3_R1
