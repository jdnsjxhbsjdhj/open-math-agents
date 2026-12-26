import OMAReductions.R_oeis_a120355_R1

/-!
Split tail 5 < n at n = 305.
-/

namespace OMA.R_oeis_a120355_R1_H2_R1

open Nat
open OMA.S_oeis_a120355 (a eCF gpf)

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → ∀ d : ℕ, 0 < d → eCF.dens n = (d : ℝ) →
    ∀ p : ℕ, p.Prime → p ∣ d → gpf d / p < d.factorization p →
      (p - 1) * d.factorization p + (p.digits (gpf d)).sum ≤ gpf d

theorem main : H1 → H2 → OMA.R_oeis_a120355_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a120355_R1_H2_R1
