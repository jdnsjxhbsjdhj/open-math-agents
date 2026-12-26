import OMAReductions.R_OeisA120424_conjecture2_R1

/-!
Split H1 at M = 300.
-/

namespace OMA.R_OeisA120424_conjecture2_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 300 → M ≤ 14 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → M ≤ 14 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture2_R1.H1 := by
  intro h1 h2 M
  by_cases hle : M ≤ 300
  · exact h1 M hle
  · exact h2 M (by omega)

end OMA.R_OeisA120424_conjecture2_R1_H1_R1
