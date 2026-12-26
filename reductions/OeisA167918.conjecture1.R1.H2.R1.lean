import OMAReductions.R_OeisA167918_conjecture1_R1

/-!
Split tail 2940 < M at M = 3940.
-/

namespace OMA.R_OeisA167918_conjecture1_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 2940 < M → M ≤ 3940 → ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

def H2 : Prop :=
  ∀ M : ℕ, 3940 < M → ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture1_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 3940
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_OeisA167918_conjecture1_R1_H2_R1
