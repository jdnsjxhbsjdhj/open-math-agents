import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1_H2_R1

/-!
Split H3 at d = 300.
-/

namespace OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1

open Filter

def H1 : Prop :=
  ∀ d r : ℕ, d ≤ 300 → 1 ≤ d → (∃ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n)) →
    ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ ((r + 1 : ℕ) : ℝ) * n)

def H2 : Prop :=
  ∀ d r : ℕ, 300 < d → 1 ≤ d → (∃ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ (r : ℝ) * n)) →
    ∀ᶠ n : ℕ in atTop, (
    ∃ b ∈ ({b | ∃ k : ℕ, ∃ a : ℕ → ℕ, StrictMono a ∧ n < a 0 ∧ a (k - 1) = b ∧
        ∏ i < k, a i = Nat.factorial n}), (d : ℝ) * (((b : ℝ) - 2 * n) * Real.log n) ≤ ((r + 1 : ℕ) : ℝ) * n)

theorem main : H1 → H2 → OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 d r
  by_cases hle : d ≤ 300
  · exact h1 d r hle
  · exact h2 d r (by omega)

end OMA.R_Erdos390_erdos_390_R1_H2_R1_H2_R1_H3_R1
