import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 18460727000 ≤ p → p ≤ 4439999999999 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 652

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 18460727000 ≤ p → p ≤ 4439999999999 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ p + 652

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H2_R1
