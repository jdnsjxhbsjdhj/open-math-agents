import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1

open Polynomial OeisA115257

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1
