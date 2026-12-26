import OMAReductions.R_arxiv_2510_00020_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_arxiv_2510_00020_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 37 ≤ p →
    ∀ Q : Polynomial ℤ, Q.Monic →
      ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 : Polynomial ℤ) =
        (p : Polynomial ℤ) * Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.X + 1) ^
            OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q →
      Irreducible Q

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 37 ≤ p →
    ∀ Q : Polynomial ℤ, Q.Monic →
      ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 : Polynomial ℤ) =
        (p : Polynomial ℤ) * Polynomial.X * (Polynomial.X + 1) *
          (Polynomial.X ^ 2 + Polynomial.X + 1) ^
            OMA.S_arxiv_2510_00020.cyclotomicMultiplicity p * Q →
      Irreducible Q

theorem main : H1 → H2 → OMA.R_arxiv_2510_00020_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_arxiv_2510_00020_R1_H2_R1
