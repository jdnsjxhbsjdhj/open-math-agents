import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → 2 ≤ e →
    ¬ (OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD (p ^ e) ^ 3])

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 5 ≤ p → 2 ≤ e →
    ¬ (OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD (p ^ e) ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1
