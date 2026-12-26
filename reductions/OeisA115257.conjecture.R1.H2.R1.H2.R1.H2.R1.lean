import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

def H1 : Prop :=
  ∀ r m : ℕ, r ≤ 300 → 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 5 ≤ g.natDegree → g.natDegree ≤ m →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

def H2 : Prop :=
  ∀ r m : ℕ, 300 < r → 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 5 ≤ g.natDegree → g.natDegree ≤ m →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r m
  by_cases hle : r ≤ 300
  · exact h1 r m hle
  · exact h2 r m (by omega)

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1
