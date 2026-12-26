import OMAReductions.R_mo_432432_R2

/-!
Split H2 at z = 0.
-/

namespace OMA.R_mo_432432_R2_H2_R1

def H1 : Prop :=
  ∀ z : ℤ, z ≤ 0 → z < -24 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1) →
    z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23

def H2 : Prop :=
  ∀ z : ℤ, 0 < z → z < -24 →
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ z ^ 3 + 1 → (p : ℤ) ^ 2 ∣ z ^ 3 + 1) →
    z = -1 ∨ z = 0 ∨ z = 2 ∨ z = 23

theorem main : H1 → H2 → OMA.R_mo_432432_R2.H2 := by
  intro h1 h2 z
  by_cases hle : z ≤ 0
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_mo_432432_R2_H2_R1
