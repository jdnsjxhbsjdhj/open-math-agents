import OMAReductions.R_oeis_a117825_R1

/-!
Split H2 at h = 300.
-/

namespace OMA.R_oeis_a117825_R1_H2_R1

def H1 : Prop :=
  ∀ h : ℕ, h ≤ 300 → OMA.S_oeis_a117825.IsHighlyComposite h →
    OMA.S_oeis_a117825.dist h < (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h}) ^ 2

def H2 : Prop :=
  ∀ h : ℕ, 300 < h → OMA.S_oeis_a117825.IsHighlyComposite h →
    OMA.S_oeis_a117825.dist h < (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ h}) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a117825_R1.H2 := by
  intro h1 h2 h
  by_cases hle : h ≤ 300
  · exact h1 h hle
  · exact h2 h (by omega)

end OMA.R_oeis_a117825_R1_H2_R1
