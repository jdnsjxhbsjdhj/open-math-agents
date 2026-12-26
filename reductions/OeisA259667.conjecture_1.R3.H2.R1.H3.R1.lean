import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1

/-!
Split H3 at v = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ v w : ℕ, v ≤ 300 → 2 ≤ v → v < 4 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

def H2 : Prop :=
  ∀ v w : ℕ, 300 < v → 2 ≤ v → v < 4 → w % 3 = 2 →
    (∀ i : ℕ, i < 9 →
      ((2 * 4 ^ (3 ^ v * (w % 3 ^ 9)) - 1) / 3 ^ (v + 1) % 3 ^ 9) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 10 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3_H2_R1.H3 := by
  intro h1 h2 v w
  by_cases hle : v ≤ 300
  · exact h1 v w hle
  · exact h2 v w (by omega)

end OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H3_R1
