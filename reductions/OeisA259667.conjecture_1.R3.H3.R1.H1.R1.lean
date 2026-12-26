import OMAReductions.R_OeisA259667_conjecture_1_R3_H3_R1

/-!
Split H1 at v = 300.
-/

namespace OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ v w : ℕ, v ≤ 300 → 4 ≤ v → v < 8 → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 5 → (113 * w % 243) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

def H2 : Prop :=
  ∀ v w : ℕ, 300 < v → 4 ≤ v → v < 8 → w % 3 ≠ 0 →
    (∀ i : ℕ, i < 5 → (113 * w % 243) / 3 ^ i % 3 ≠ 2) →
    ∃ j : ℕ, v + 6 ≤ j ∧ (2 * 4 ^ (3 ^ v * w) - 1) / 3 ^ j % 3 = 2

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R3_H3_R1.H1 := by
  intro h1 h2 v w
  by_cases hle : v ≤ 300
  · exact h1 v w hle
  · exact h2 v w (by omega)

end OMA.R_OeisA259667_conjecture_1_R3_H3_R1_H1_R1
