import OMAReductions.R_oeis_a383131_R1_H3_R1

/-!
Split H2 at t = 0.
-/

namespace OMA.R_oeis_a383131_R1_H3_R1_H2_R1

open OMA.S_oeis_a383131 OMA.R_oeis_a383131_R1
open Function

def H1 : Prop :=
  ∀ t : ℤ, t ≤ 0 → t < -128 → (t < -896 ∨ -768 ≤ t) →
    (∀ a : ℕ, 27*t+25 ≠ (4 : ℤ)^a ∧ 27*t+25 ≠ -2*(4 : ℤ)^a) →
    ∃ k : ℕ, f^[k] (16*t+15) = 1

def H2 : Prop :=
  ∀ t : ℤ, 0 < t → t < -128 → (t < -896 ∨ -768 ≤ t) →
    (∀ a : ℕ, 27*t+25 ≠ (4 : ℤ)^a ∧ 27*t+25 ≠ -2*(4 : ℤ)^a) →
    ∃ k : ℕ, f^[k] (16*t+15) = 1

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1_H3_R1.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 0
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_oeis_a383131_R1_H3_R1_H2_R1
