import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1

/-!
Split H2 at d = 0.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1

open NumberField Polynomial
open QuadraticAlgebra in
open QuadraticAlgebra in
open QuadraticAlgebra in

def H1 : Prop :=
  ∀ d : ℤ, d ≤ 0 → 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ a b : ℤ, a^2 - d*b^2 = 1 → b ≠ 0 → ∀ B : ℕ, ∃ k p : ℕ,
    B < p ∧ k+1 < p ∧ p.Prime ∧ (p : ℤ)^2 ∣ (Chebyshev.S ℤ (k : ℤ)).eval (2*a)

def H2 : Prop :=
  ∀ d : ℤ, 0 < d → 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ a b : ℤ, a^2 - d*b^2 = 1 → b ≠ 0 → ∀ B : ℕ, ∃ k p : ℕ,
    B < p ∧ k+1 < p ∧ p.Prime ∧ (p : ℤ)^2 ∣ (Chebyshev.S ℤ (k : ℤ)).eval (2*a)

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 0
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1_H2_R1
