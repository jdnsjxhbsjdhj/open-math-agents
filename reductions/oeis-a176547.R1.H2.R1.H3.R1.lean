import OMAReductions.R_oeis_a176547_R1_H2_R1

/-!
Split H3 interval 1000 < p at p = 38616958.
-/

namespace OMA.R_oeis_a176547_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 38616958 → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

def H2 : Prop :=
  ∀ p : ℕ, 38616958 < p → p ≤ 77232917 → p.Prime → p % 36 = 1 → (mersenne p).Prime →
    p = 44497 ∨ p = 132049 ∨ p = 13466917 ∨ p = 42643801

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1_H2_R1.H3 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 38616958
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a176547_R1_H2_R1_H3_R1
