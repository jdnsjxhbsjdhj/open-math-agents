import OMAReductions.R_oeis_a005843_R2

/-!
Split tail 51 < n at n = 351.
-/

namespace OMA.R_oeis_a005843_R2_H2_R1

open OMA.S_oeis_a005843

def H1 : Prop :=
  ∀ n : ℕ, 51 < n → n ≤ 351 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Goldbach for `n > 2` assembled from the finite range and the tail. -/

def H2 : Prop :=
  ∀ n : ℕ, 351 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Goldbach for `n > 2` assembled from the finite range and the tail. -/

theorem main : H1 → H2 → OMA.R_oeis_a005843_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 351
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005843_R2_H2_R1
