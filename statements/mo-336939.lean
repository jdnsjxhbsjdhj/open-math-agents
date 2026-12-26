import Mathlib

open Function

/- The minimal resolution of the du Val singularity of type A_n, that is of x y = z^(n+1), is locally isomorphic to the affine plane: it is covered by n+1 charts, each a copy of C^2. The statement gives the chart maps to the singular surface, their gluing, surjectivity, injectivity off the exceptional locus, and the fact that the origin is the only singular point of the surface. -/
namespace OMA.S_mo_336939

def surface (n : ℕ) : Set (ℂ × ℂ × ℂ) := {P | P.1 * P.2.1 = P.2.2 ^ (n + 1)}

def chart (n i : ℕ) (q : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (q.1 ^ (i + 1) * q.2 ^ i, q.1 ^ (n - i) * q.2 ^ (n + 1 - i), q.1 * q.2)

theorem main : ∀ n : ℕ,
    (∀ i ≤ n, ∀ q, chart n i q ∈ surface n) ∧
    (∀ i < n, ∀ u v : ℂ, v ≠ 0 → chart n (i + 1) (v⁻¹, u * v ^ 2) = chart n i (u, v)) ∧
    (∀ P ∈ surface n, ∃ i ≤ n, ∃ q, chart n i q = P) ∧
    (∀ i ≤ n, Set.InjOn (chart n i) {q | q.1 * q.2 ≠ 0}) ∧
    (1 ≤ n → ∀ P ∈ surface n,
      ((P.2.1 = 0 ∧ P.1 = 0 ∧ ((n : ℂ) + 1) * P.2.2 ^ n = 0) ↔ P = (0, 0, 0))) := by
  sorry

end OMA.S_mo_336939
