import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H1_R1

open Polynomial OeisA115257

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree →
    Odd g.natDegree → g ∣ polyP n →
    ∀ t : ℝ, 0 < t → (g.map (algebraMap ℚ ℝ)).eval (-t) = 0 →
      1 + 1 / (32:ℝ)^g.natDegree ≤ 16*t

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree →
    Odd g.natDegree → g ∣ polyP n →
    ∀ t : ℝ, 0 < t → (g.map (algebraMap ℚ ℝ)).eval (-t) = 0 →
      1 + 1 / (32:ℝ)^g.natDegree ≤ 16*t

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H1_R1
