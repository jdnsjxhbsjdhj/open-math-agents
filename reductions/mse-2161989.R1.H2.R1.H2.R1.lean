import OMAReductions.R_mse_2161989_R1_H2_R1

/-!
Split tail 46 < s at s = 346.
-/

namespace OMA.R_mse_2161989_R1_H2_R1_H2_R1

open OMA.S_mse_2161989

def H1 : Prop :=
  ∀ s : ℕ, 46 < s → s ≤ 346 → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t^2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p)^2 + 1 = a * a ∧
        2 * a < t ∧ t ∣ 2 * a * f p)) →
    (∀ p t : ℕ, p.Prime → s = p * t^2 →
      3 + 4 * p * (f p)^2 < t →
      ¬ t ∣ (3 + 4 * p * (f p)^2) * f p) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

def H2 : Prop :=
  ∀ s : ℕ, 346 < s → ¬ s.Prime → ¬ IsSquare s →
    (∀ p t : ℕ, p.Prime → 1 < t → s = p * t^2 →
      ¬ (t ∣ f p ∨ ∃ a : ℕ, p * (f p)^2 + 1 = a * a ∧
        2 * a < t ∧ t ∣ 2 * a * f p)) →
    (∀ p t : ℕ, p.Prime → s = p * t^2 →
      3 + 4 * p * (f p)^2 < t →
      ¬ t ∣ (3 + 4 * p * (f p)^2) * f p) →
    ∃ p : ℕ, p.Prime ∧ p < s ∧ f s < f p

theorem main : H1 → H2 → OMA.R_mse_2161989_R1_H2_R1.H2 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 346
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_mse_2161989_R1_H2_R1_H2_R1
