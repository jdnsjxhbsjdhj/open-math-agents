import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H1_R1

def H1 : Prop :=
  ∀ m n k : ℕ, m ≤ 300 → 3 ≤ m → 3 ≤ n → 3 ≤ k → (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ m + b ^ n = c ^ k ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime}.Finite

def H2 : Prop :=
  ∀ m n k : ℕ, 300 < m → 3 ≤ m → 3 ≤ n → 3 ≤ k → (1 / m : ℝ) + 1 / n + 1 / k < 1 →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ m + b ^ n = c ^ k ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime}.Finite

theorem main : H1 → H2 → OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1.H1 := by
  intro h1 h2 m n k
  by_cases h : m ≤ 300
  · exact h1 m n k h
  · exact h2 m n k (Nat.lt_of_not_ge h)

end OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H1_R1
