import OMAReductions.R_mse_3206134_R2_H2_R1

/-!
Split H2 at length = 300.
-/

namespace OMA.R_mse_3206134_R2_H2_R1_H2_R1

open Finset OMA.S_mse_3206134

def H1 : Prop :=
  ∀ length step : ℕ, length ≤ 300 → 21 ≤ length → length ≤ 40 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

def H2 : Prop :=
  ∀ length step : ℕ, 300 < length → 21 ≤ length → length ≤ 40 → 0 < step → ∀ first : ℕ, 0 < first →
    4 * first ≤ ((length - 1) * step - 1) ^ 2 →
    ¬ IsPalindrome (∏ index ∈ range length, (first + index * step))

theorem main : H1 → H2 → OMA.R_mse_3206134_R2_H2_R1.H2 := by
  intro h1 h2 length step
  by_cases hle : length ≤ 300
  · exact h1 length step hle
  · exact h2 length step (by omega)

end OMA.R_mse_3206134_R2_H2_R1_H2_R1
