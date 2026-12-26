import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2

/-!
Split tail 8 ≤ K at K = 308.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1

open Filter

def H1 : Prop :=
  ∀ K : ℕ, 8 ≤ K → K ≤ 308 → ∃ D : ℕ, 0 < D ∧ ∀ x y : ℤ,
    ∃ (a : ℤ) (A B : ℕ) (c : ℤ), |a| < (A : ℤ) ∧ 0 < B ∧
      (2 * (K : ℤ)^2 * A * B * (|a*x + B*y - c*D| + A + B) ≤ D ∨
       2 * (K : ℤ)^2 * A * B * (|a*y + B*x - c*D| + A + B) ≤ D)

/-- A strip of width 2/K cannot cross to a different integer in a half cell. -/

def H2 : Prop :=
  ∀ K : ℕ, 308 < K → ∃ D : ℕ, 0 < D ∧ ∀ x y : ℤ,
    ∃ (a : ℤ) (A B : ℕ) (c : ℤ), |a| < (A : ℤ) ∧ 0 < B ∧
      (2 * (K : ℤ)^2 * A * B * (|a*x + B*y - c*D| + A + B) ≤ D ∨
       2 * (K : ℤ)^2 * A * B * (|a*y + B*x - c*D| + A + B) ≤ D)

/-- A strip of width 2/K cannot cross to a different integer in a half cell. -/

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 308
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2_H2_R1
