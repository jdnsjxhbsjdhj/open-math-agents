import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3_H2_R1

/-!
Split H1 at C = 300.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1_H1_R1

open Filter Nat

def H1 : Prop :=
  ∀ C T : ℕ, C ≤ 300 → ∀ᶠ y : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d:ℝ) ≤ C * Real.log y →
    ∃ W r : ℕ, 0 < W ∧ 8*W ≤ y ∧ (∀ p : ℕ, p.Prime → p ≤ T → p ∣ W) ∧
      r < W ∧ r.Coprime W ∧ (r+d).Coprime W ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W

def H2 : Prop :=
  ∀ C T : ℕ, 300 < C → ∀ᶠ y : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → (d:ℝ) ≤ C * Real.log y →
    ∃ W r : ℕ, 0 < W ∧ 8*W ≤ y ∧ (∀ p : ℕ, p.Prime → p ≤ T → p ∣ W) ∧
      r < W ∧ r.Coprime W ∧ (r+d).Coprime W ∧
      ∀ j : ℕ, 0 < j → j < d → ¬ (r+j).Coprime W

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1.H1 := by
  intro h1 h2 C T
  by_cases hle : C ≤ 300
  · exact h1 C T hle
  · exact h2 C T (by omega)

end OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1_H1_R1
