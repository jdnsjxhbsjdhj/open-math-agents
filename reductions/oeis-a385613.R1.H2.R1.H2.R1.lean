import OMAReductions.R_oeis_a385613_R1_H2_R1

/-!
Split tail 256 < u at u = 556.
-/

namespace OMA.R_oeis_a385613_R1_H2_R1_H2_R1

open OMA.S_oeis_a385613 Function

def H1 : Prop :=
  ∀ u : ℕ, 256 < u → u ≤ 556 → (3*u+2).Prime → (u % 6 = 1 ∨ u % 6 = 5) →
    ∃ k : ℕ, let y := f^[k] ((u^2 + u + (u+1)/3) / 3); y ≤ 3*u+2 ∨ y = 122827

def H2 : Prop :=
  ∀ u : ℕ, 556 < u → (3*u+2).Prime → (u % 6 = 1 ∨ u % 6 = 5) →
    ∃ k : ℕ, let y := f^[k] ((u^2 + u + (u+1)/3) / 3); y ≤ 3*u+2 ∨ y = 122827

theorem main : H1 → H2 → OMA.R_oeis_a385613_R1_H2_R1.H2 := by
  intro h1 h2 u hlo
  by_cases hle : u ≤ 556
  · exact h1 u hlo hle
  · exact h2 u (by omega)

end OMA.R_oeis_a385613_R1_H2_R1_H2_R1
