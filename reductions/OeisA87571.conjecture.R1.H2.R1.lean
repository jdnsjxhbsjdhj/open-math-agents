import OMAReductions.R_OeisA87571_conjecture_R1

/-!
Split tail 380 < M at M = 680.
-/

namespace OMA.R_OeisA87571_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 380 < M → M ≤ 680 → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

def H2 : Prop :=
  ∀ M : ℕ, 680 < M → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA87571_conjecture_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 680
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_OeisA87571_conjecture_R1_H2_R1
