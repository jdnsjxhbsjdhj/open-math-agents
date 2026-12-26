import OMAReductions.R_oeis_a339624_R1_H2_R2

/-!
Split H2 at x = 300.
-/

namespace OMA.R_oeis_a339624_R1_H2_R2_H2_R1

open OMA.S_oeis_a339624

def H1 : Prop :=
  ∀ x e : ℕ, x ≤ 300 → 1 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ Pal (x ^ e)

def H2 : Prop :=
  ∀ x e : ℕ, 300 < x → 1 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ Pal (x ^ e)

theorem main : H1 → H2 → OMA.R_oeis_a339624_R1_H2_R2.H2 := by
  intro h1 h2 x e
  by_cases hle : x ≤ 300
  · exact h1 x e hle
  · exact h2 x e (by omega)

end OMA.R_oeis_a339624_R1_H2_R2_H2_R1
