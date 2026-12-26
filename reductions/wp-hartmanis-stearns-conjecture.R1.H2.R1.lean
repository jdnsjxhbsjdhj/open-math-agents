import OMAReductions.R_wp_hartmanis_stearns_conjecture_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_wp_hartmanis_stearns_conjecture_R1_H2_R1

open OMA.S_wp_hartmanis_stearns_conjecture
open scoped BigOperators

def H1 : Prop :=
  ∀ (b : ℕ), b ≤ 300 → 2 ≤ b → ∀ (x : ℝ) (w : ℕ → Fin b),
    (¬ ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n) →
    ∀ (k : ℕ), 2 ≤ k →
    (∃ (s g : ℕ) (M : Machine k s g (Fin b)) (C : ℕ) (t : ℕ → ℕ),
      StrictMono t ∧ t 0 ≤ C ∧ (∀ n, t (n + 1) ≤ t n + C) ∧
      (∀ n, M.output (t n) = some (w n)) ∧
      (∀ m, (M.output m).isSome → m ∈ Set.range t)) →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

def H2 : Prop :=
  ∀ (b : ℕ), 300 < b → 2 ≤ b → ∀ (x : ℝ) (w : ℕ → Fin b),
    (¬ ∃ N P : ℕ, 0 < P ∧ ∀ n : ℕ, N ≤ n → w (n + P) = w n) →
    ∀ (k : ℕ), 2 ≤ k →
    (∃ (s g : ℕ) (M : Machine k s g (Fin b)) (C : ℕ) (t : ℕ → ℕ),
      StrictMono t ∧ t 0 ≤ C ∧ (∀ n, t (n + 1) ≤ t n + C) ∧
      (∀ n, M.output (t n) = some (w n)) ∧
      (∀ m, (M.output m).isSome → m ∈ Set.range t)) →
    Int.fract x = ∑' n : ℕ, ((w n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) →
    (∃ q : ℚ, (q : ℝ) = x) ∨ Transcendental ℚ x

theorem main : H1 → H2 → OMA.R_wp_hartmanis_stearns_conjecture_R1.H2 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_wp_hartmanis_stearns_conjecture_R1_H2_R1
