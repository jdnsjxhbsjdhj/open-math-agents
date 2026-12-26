import OMAReductions.R_mo_499945_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_mo_499945_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ q : Fin k → ℝ[X], Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ q : Fin k → ℝ[X], Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

theorem main : H1 → H2 → OMA.R_mo_499945_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mo_499945_R1_H1_R1
