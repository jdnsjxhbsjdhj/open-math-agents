import OMAReductions.R_OeisA230241_conjecture_R2

/-!
Split H1 interval 6 < n at n = 306.
-/

namespace OMA.R_OeisA230241_conjecture_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 306 → n % 3 = 0 → ¬ (6 * n - 43).Prime → 0 < OeisA230241.a n

def H2 : Prop :=
  ∀ n : ℕ, 306 < n → n % 3 = 0 → ¬ (6 * n - 43).Prime → 0 < OeisA230241.a n

theorem main : H1 → H2 → OMA.R_OeisA230241_conjecture_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 306
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA230241_conjecture_R2_H1_R1
