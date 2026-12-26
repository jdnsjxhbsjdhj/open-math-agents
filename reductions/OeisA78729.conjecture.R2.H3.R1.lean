import OMAReductions.R_OeisA78729_conjecture_R2

/-!
Split H3 interval 50 ≤ m at m = 350.
-/

namespace OMA.R_OeisA78729_conjecture_R2_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 50 ≤ m → m ≤ 350 → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 350 < m → ∃ x : ℕ, m + 1 < x ∧
    (1 + x * ∏ j ∈ Finset.range m, (x^2 - (j + 1)^2)).Prime

theorem main : H1 → H2 → OMA.R_OeisA78729_conjecture_R2.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 350
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA78729_conjecture_R2_H3_R1
