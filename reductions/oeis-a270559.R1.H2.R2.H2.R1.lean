import OMAReductions.R_oeis_a270559_R1_H2_R2

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a270559_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

/-- `8m + 1 = a^2 + 2b^2` with `a ≥ 3` gives `m = y^2 + z(z+1)/2` with `z > 0`. -/

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

/-- `8m + 1 = a^2 + 2b^2` with `a ≥ 3` gives `m = y^2 + z(z+1)/2` with `z > 0`. -/

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a270559_R1_H2_R2_H2_R1
