import OMAReductions.R_oeis_a141399_R1

/-!
Split H2 at D = 300.
-/

namespace OMA.R_oeis_a141399_R1_H2_R1

open OMA.S_oeis_a141399
open Pell

def H1 : Prop :=
  ∀ D : ℕ, D ≤ 300 → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

def H2 : Prop :=
  ∀ D : ℕ, 300 < D → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

theorem main : H1 → H2 → OMA.R_oeis_a141399_R1.H2 := by
  intro h1 h2 D
  by_cases hle : D ≤ 300
  · exact h1 D hle
  · exact h2 D (by omega)

end OMA.R_oeis_a141399_R1_H2_R1
