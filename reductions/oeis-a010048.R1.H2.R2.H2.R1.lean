import OMAReductions.R_oeis_a010048_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a010048_R1_H2_R2_H2_R1

open Polynomial Finset OMA.S_oeis_a010048

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 4 ≤ n → ∀ f g : ℤ[X],
    (∑ k ∈ Finset.range (n + 1), C (fibonomial n k : ℤ) * X ^ k) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 4 ≤ n → ∀ f g : ℤ[X],
    (∑ k ∈ Finset.range (n + 1), C (fibonomial n k : ℤ) * X ^ k) = f * g →
    2 ≤ f.natDegree → 2 ≤ g.natDegree → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a010048_R1_H2_R2_H2_R1
