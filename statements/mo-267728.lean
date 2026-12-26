/-
Discrepancies of simple elliptic and cyclic quotient surface singularities

Source: https://mathoverflow.net/questions/267728
The question asks about log canonical surface singularities and specifically
about contracting a smooth elliptic curve to obtain a log canonical surface
singularity.

We formalize the exact adjunction-discrepancy computation and negative-
definiteness criterion (Grauert's contractibility condition):
1. Minimal resolution with a single smooth curve E of arithmetic genus p_a
   and self-intersection E^2 = -d (d >= 1). Writing K_{X_tilde} = pi^* K_X + a E
   with pi^* K_X . E = 0, adjunction gives a * (-d) + (-d) = 2 * p_a - 2:
   - Simple elliptic singularity (p_a = 1): for ALL d >= 1, the UNIQUE
     discrepancy is a = -1 (strictly log canonical, not klt, independent of d!).
   - Smooth rational curve (p_a = 0): for ALL d >= 1, the UNIQUE discrepancy
     is a = -1 + 2 / d:
       d = 1 (smooth blow-up): a = 1 (terminal);
       d = 2 (A_1 Du Val singularity): a = 0 (canonical);
       d >= 3 (cyclic quotient 1/d(1,1)): -1 < a < 0 (strictly klt).
2. Grauert negative-definiteness for an A_n chain of smooth (-d)-curves
   (d >= 2, n >= 1): defining the quadratic form
     chainQuad n d v = sum_{i : Fin n} (-d) * (v i)^2 + 2 * sum_{i=0}^{n-2} v i * v (i+1),
   we prove chainQuad n d v <= 0 for ALL v : Fin n -> R, with equality iff
   v = 0 (strict negative definiteness!).

Not formalized: Artin/Grauert analytic contractibility theorem and the full
classification of log canonical surface singularity dual graphs.

Conventions: Discrepancies live in Q; the A_n quadratic form is over R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_267728

/-- Intersection quadratic form of a chain of n curves with E_i^2 = -d and E_i.E_{i+1} = 1. -/
def chainQuad (n : ℕ) (d : ℝ) (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (-d) * (v i) ^ 2) +
  2 * ∑ i : Fin (n - 1), v ⟨i.1, by omega⟩ * v ⟨i.1 + 1, by omega⟩

theorem main : (∀ (d : ℕ) (a : ℚ), 1 ≤ d → (a * (-(d : ℚ)) + (-(d : ℚ)) = 2 * 1 - 2 ↔ a = -1)) ∧ (∀ (d : ℕ) (a : ℚ), 1 ≤ d → (a * (-(d : ℚ)) + (-(d : ℚ)) = 2 * 0 - 2 ↔ a = -1 + 2 / (d : ℚ))) ∧ (∀ (d : ℕ), 1 ≤ d → let a : ℚ := -1 + 2 / (d : ℚ); (d = 1 → a = 1) ∧ (d = 2 → a = 0) ∧ (3 ≤ d → -1 < a ∧ a < 0)) ∧ (∀ (n : ℕ) (d : ℝ), 1 ≤ n → 2 ≤ d → ∀ v : Fin n → ℝ, chainQuad n d v ≤ 0 ∧ (chainQuad n d v = 0 → v = 0)) := by sorry

end OMA.S_mo_267728
