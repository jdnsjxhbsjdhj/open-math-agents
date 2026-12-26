import OMAReductions.R_oeis_a394782_R1

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a394782_R1_H2_R1

open OMA.S_oeis_a394782

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → ∃ d : ℕ, d ∣ primorial (pr (n + 1)) ∧ d < pr (n + 1) ∧
    (primorial (pr (n + 1)) / d + d).Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∃ d : ℕ, d ∣ primorial (pr (n + 1)) ∧ d < pr (n + 1) ∧
    (primorial (pr (n + 1)) / d + d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a394782_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a394782_R1_H2_R1
