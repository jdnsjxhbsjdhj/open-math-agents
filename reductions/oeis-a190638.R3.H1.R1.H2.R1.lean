import OMAReductions.R_oeis_a190638_R3_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a190638_R3_H1_R1_H2_R1

open OMA.S_oeis_a190638

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 5 ≤ e → p^e ∣ 2^(p-1)-1 →
    (2*p^e-1).minFac ^ 2 * p < 2*p^e → isTerm (p^e) → p^e % 3 = 2

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 5 ≤ e → p^e ∣ 2^(p-1)-1 →
    (2*p^e-1).minFac ^ 2 * p < 2*p^e → isTerm (p^e) → p^e % 3 = 2

theorem main : H1 → H2 → OMA.R_oeis_a190638_R3_H1_R1.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_oeis_a190638_R3_H1_R1_H2_R1
