import Mathlib

/-!
# The Eichler–Shimura Congruence Relation `T_p = F + V` and Hecke Recurrence

Source: https://mathoverflow.net/questions/319221 (question body on Carayol's
ramified Eichler–Shimura congruence relation on integral models of Shimura
curves).

This statement formalizes three exact algebraic pillars:
1. **Noncommutative Eichler–Shimura quadratic identities:** in any ring `R`
   (not assumed commutative), if `F V : R` and `p : ℕ` satisfy
   `F * V = (p : R)` and `V * F = (p : R)`, setting `T := F + V`, we have
   `F ^ 2 - T * F + (p : R) = 0`, `F ^ 2 - F * T + (p : R) = 0`,
   `V ^ 2 - T * V + (p : R) = 0`, and `F * T = T * F`.
2. **Factorization of the Frobenius–Hecke polynomial:** over any commutative
   ring `R`, `(Polynomial.X - Polynomial.C F) * (Polynomial.X - Polynomial.C V) = Polynomial.X ^ 2 - Polynomial.C (F + V) * Polynomial.X + Polynomial.C (p : R)`
   whenever `F * V = (p : R)`.
3. **Characteristic-root recurrence:** over any field `K`, if `α t p : K`
   satisfy `p ≠ 0` and `α ^ 2 - t * α + p = 0`, then `α ≠ 0`,
   `α + p / α = t`, and `∀ m : ℕ, α ^ (m + 2) = t * α ^ (m + 1) - p * α ^ m`.

What is not formalized: integral models of Shimura curves, `p`-divisible
groups, or Carayol's ramified congruence relation.

Credit: @yhay81
-/

namespace OMA.S_mo_319221

theorem main : (∀ (R : Type) [Ring R] (F V : R) (p : ℕ), F * V = (p : R) → V * F = (p : R) → F ^ 2 - (F + V) * F + (p : R) = 0 ∧ F ^ 2 - F * (F + V) + (p : R) = 0 ∧ V ^ 2 - (F + V) * V + (p : R) = 0 ∧ F * (F + V) = (F + V) * F) ∧ (∀ (R : Type) [CommRing R] (F V : R) (p : ℕ), F * V = (p : R) → (Polynomial.X - Polynomial.C F) * (Polynomial.X - Polynomial.C V) = Polynomial.X ^ 2 - Polynomial.C (F + V) * Polynomial.X + Polynomial.C (p : R)) ∧ (∀ (K : Type) [Field K] (α t p : K), p ≠ 0 → α ^ 2 - t * α + p = 0 → α ≠ 0 ∧ α + p / α = t ∧ ∀ m : ℕ, α ^ (m + 2) = t * α ^ (m + 1) - p * α ^ m) := by sorry

end OMA.S_mo_319221
