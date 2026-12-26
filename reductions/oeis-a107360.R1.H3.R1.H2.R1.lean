import OMAReductions.R_oeis_a107360_R1_H3_R1

/-!
Split tail 6 ≤ p at p = 306.
-/

namespace OMA.R_oeis_a107360_R1_H3_R1_H2_R1

open OMA.S_oeis_a107360

def H1 : Prop :=
  ∀ p : ℕ, 6 ≤ p → p ≤ 306 → p.Prime → p % 3 = 2 → ¬ (2*p+1).Prime → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

def H2 : Prop :=
  ∀ p : ℕ, 306 < p → p.Prime → p % 3 = 2 → ¬ (2*p+1).Prime → ¬ NA p →
    ∃ q : ℕ, q.Prime ∧ 2*p+1 < q ∧ 2*p ∣ q-1 ∧
      q*q ≤ 2^p-1 ∧ orderOf (4 : ZMod q) = p

theorem main : H1 → H2 → OMA.R_oeis_a107360_R1_H3_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 306
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a107360_R1_H3_R1_H2_R1
