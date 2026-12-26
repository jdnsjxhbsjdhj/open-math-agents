import OMAReductions.R_OeisA105210_conjecture_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_OeisA105210_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ M : ℕ, ∀ S : ℕ,
    (∃ A₀ : Finset ℕ,
      (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
      M ≤ A₀.card ∧
      (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))) →
    ∀ B : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ S) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k → ∀ m ≤ B,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ M : ℕ, ∀ S : ℕ,
    (∃ A₀ : Finset ℕ,
      (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
      M ≤ A₀.card ∧
      (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))) →
    ∀ B : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ S) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k → ∀ m ≤ B,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_OeisA105210_conjecture_R1_H2_R1
