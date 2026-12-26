import OMAReductions.R_oeis_a339624_R1_H2_R2

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a339624_R1_H2_R2_H1_R1

open OMA.S_oeis_a339624

def H1 : Prop :=
  ∀ x p : ℕ, x ≤ 300 → 1 < x → p.Prime → 5 ≤ p →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ Pal (x ^ p)

def H2 : Prop :=
  ∀ x p : ℕ, 300 < x → 1 < x → p.Prime → 5 ≤ p →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ Pal (x ^ p)

theorem main : H1 → H2 → OMA.R_oeis_a339624_R1_H2_R2.H1 := by
  intro h1 h2 x p
  by_cases hle : x ≤ 300
  · exact h1 x p hle
  · exact h2 x p (by omega)

end OMA.R_oeis_a339624_R1_H2_R2_H1_R1
