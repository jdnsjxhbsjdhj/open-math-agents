import OMAReductions.R_aist_real_grothendieck_constant_R3

/-!
Split H2 at r = 300.
-/

namespace OMA.R_aist_real_grothendieck_constant_R3_H2_R1

open OMA.S_aist_real_grothendieck_constant
open scoped BigOperators

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧ (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        (1773 / 1000 - 1 / ((r + 1 : ℕ) : ℝ)) * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧ (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        (1773 / 1000 - 1 / ((r + 1 : ℕ) : ℝ)) * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

theorem main : H1 → H2 → OMA.R_aist_real_grothendieck_constant_R3.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_aist_real_grothendieck_constant_R3_H2_R1
