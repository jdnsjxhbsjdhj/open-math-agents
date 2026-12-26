import Mathlib

/-!
Source: https://mathoverflow.net/questions/258460
Credit: @Kay0k1

Discrete elliptic (symmetric irreducible Z-matrix) characterization of positive
eigenfunctions: Kato inequality, strong maximum principle (strict positivity of
any nonnegative eigenvector), uniqueness of the eigenvalue admitting a positive
eigenvector, strict sign-definiteness of any ground-state eigenvector, and
simplicity of the principal eigenvalue.
Applies to finite symmetric irreducible discretizations of -Delta + V in any
number of variables; does not cover unbounded continuous domains directly.
-/

namespace OMA.S_mo_258460

open BigOperators

theorem main :
  ∀ (n : ℕ) [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ),
    (∀ i j, A i j = A j i) →
    (∀ i j, i ≠ j → A i j ≤ 0) →
    (∀ i j : Fin n, Relation.ReflTransGen (fun x y => A x y < 0) i j) →
    (∀ u : Fin n → ℝ,
      lam * (∑ i, u i ^ 2) ≤ ∑ i, ∑ j, u i * A i j * u j) →
    (∀ u : Fin n → ℝ,
      ∑ i, ∑ j, |u i| * A i j * |u j| ≤ ∑ i, ∑ j, u i * A i j * u j) ∧
    (∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → v ≠ 0 → A.mulVec v = lam • v →
      ∀ i, 0 < v i) ∧
    (∀ v w : Fin n → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
      ∀ lam2 : ℝ, A.mulVec v = lam • v → A.mulVec w = lam2 • w → lam = lam2) ∧
    (∀ u : Fin n → ℝ, u ≠ 0 → A.mulVec u = lam • u →
      (∀ i, 0 < u i) ∨ (∀ i, u i < 0)) ∧
    (∀ u v : Fin n → ℝ, A.mulVec u = lam • u → A.mulVec v = lam • v →
      u ≠ 0 → ∃ c : ℝ, v = c • u) := by
  sorry

end OMA.S_mo_258460
