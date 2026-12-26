import OMAReductions.R_oeis_a089026_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a089026_R1_H2_R1

open OMA.S_oeis_a089026

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3 < p → ∀ r : ℕ, 0 < r → p^2 ∣ wolstenholme r →
    ∀ j : ℕ, j < p → ¬p^3 ∣ wolstenholme (r*p+j)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3 < p → ∀ r : ℕ, 0 < r → p^2 ∣ wolstenholme r →
    ∀ j : ℕ, j < p → ¬p^3 ∣ wolstenholme (r*p+j)

theorem main : H1 → H2 → OMA.R_oeis_a089026_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a089026_R1_H2_R1
