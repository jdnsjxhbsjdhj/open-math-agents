import OMAReductions.R_Green16_zhao_question_R1_H2_R1

/-!
Split H1 at j = 300.
-/

namespace OMA.R_Green16_zhao_question_R1_H2_R1_H1_R1

open Finset Green16

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A D : Finset ℕ,
    A.Nonempty ∧ A ⊆ Icc 1 N ∧
    (∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) ∧
    (∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) ∧
    N ^ (j+1) * (A.card ^ 2 - 2*D.card) ^ (3*(j+1)) ≤
      (A.card ^ 2) ^ (3*(j+1)) * N ^ 3

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ A D : Finset ℕ,
    A.Nonempty ∧ A ⊆ Icc 1 N ∧
    (∀ t ∈ D, ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t) ∧
    (∀ d e f : ℤ, (d = 0 ∨ d.natAbs ∈ D) → (e = 0 ∨ e.natAbs ∈ D) →
      (f = 0 ∨ f.natAbs ∈ D) → d + 2*e = 3*f → d = e) ∧
    N ^ (j+1) * (A.card ^ 2 - 2*D.card) ^ (3*(j+1)) ≤
      (A.card ^ 2) ^ (3*(j+1)) * N ^ 3

theorem main : H1 → H2 → OMA.R_Green16_zhao_question_R1_H2_R1.H1 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_Green16_zhao_question_R1_H2_R1_H1_R1
