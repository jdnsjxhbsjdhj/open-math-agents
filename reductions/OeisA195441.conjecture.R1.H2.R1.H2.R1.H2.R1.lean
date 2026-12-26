import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 0 < u at u = 300.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u : ℕ, 0 < u → u ≤ 300 → (113573460*u+1).Prime → (56786730*u+1).Prime → (37857820*u+1).Prime →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 113573460*u ∧ p ≤ (p.digits (113573460*u-1)).sum

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → (113573460*u+1).Prime → (56786730*u+1).Prime → (37857820*u+1).Prime →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 113573460*u ∧ p ≤ (p.digits (113573460*u-1)).sum

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 u hlo
  by_cases hle : u ≤ 300
  · exact h1 u hlo hle
  · exact h2 u (by omega)

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H2_R1
