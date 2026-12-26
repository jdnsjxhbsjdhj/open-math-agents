import OMAReductions.R_mse_2161989_R3

/-!
Split tail 46 < s at s = 346.
-/

namespace OMA.R_mse_2161989_R3_H2_R1

open OMA.S_mse_2161989 (f)

def H1 : Prop :=
  ∀ s : ℕ, 46 < s → s ≤ 346 → ¬ s.Prime → ¬ IsSquare s →
    (¬ ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

/-- A short solution bounds the infimum by 6, whereas the infimum for 13 exceeds 6. -/

def H2 : Prop :=
  ∀ s : ℕ, 346 < s → ¬ s.Prime → ¬ IsSquare s →
    (¬ ∃ b : ℕ, 0 < b ∧ b ≤ 6 ∧ IsSquare (s * b ^ 2 + 1)) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

/-- A short solution bounds the infimum by 6, whereas the infimum for 13 exceeds 6. -/

theorem main : H1 → H2 → OMA.R_mse_2161989_R3.H2 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 346
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_mse_2161989_R3_H2_R1
