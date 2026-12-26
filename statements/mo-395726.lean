import Mathlib

namespace OMA.S_mo_395726

/-!
# Compact Riemann surfaces: Riemann-Hurwitz formula, lifted triangulations, and finite ramification

Source: https://mathoverflow.net/q/395726 (question body recalls lifting a finite triangulation
Delta_1, ..., Delta_k of the Riemann sphere along a meromorphic function f : X -> P^1 whose branch
values are vertices, noting that a compact Riemann surface has finitely many ramification points).

Formalized here are the exact topological and combinatorial triangulation-lifting identities:
(1) exact Riemann-Hurwitz identity for a degree-d branched cover X -> P^1: if 2 - 2g = 2d - R
    then R = 2d + 2g - 2 (hence R is always even, and for d >= 2 we have R >= 2, so every
    non-constant cover of degree >= 2 is ramified);
(2) exact lifted triangulation Euler characteristic: if (V, E, F) is a sphere triangulation
    (V - E + F = 2 and 3*F = 2*E), then lifting along a degree-d branched cover with total
    ramification R yields (V', E', F') = (d*V - R, d*E, d*F) satisfying 3*F' = 2*E' and
    V' - E' + F' = 2*d - R (matching 2 - 2g!);
(3) exact local fiber multiplicity conservation: if a fiber of cardinality k has multiplicities
    e_i >= 1 summing to d, then sum_i (e_i - 1) = d - k, so k <= d with equality iff every e_i = 1
    (unramified fiber);
(4) exact compactness finiteness principle: any closed discrete subset S of a compact topological
    space X is finite (explaining finiteness of the ramification locus of a non-constant
    meromorphic map on a compact Riemann surface).

Not formalized: constructing non-constant meromorphic functions on Riemann surfaces without
integration (the open/methodological question asked in the post) or Rado's triangulation theorem.

Credit: @yhay81
-/

universe u

theorem main : (∀ (g d R : ℤ), 2 - 2 * g = 2 * d - R → 0 ≤ g → R = 2 * d + 2 * g - 2 ∧ Even R ∧ (2 ≤ d → 2 ≤ R)) ∧ (∀ (V E F d R : ℤ), V - E + F = 2 → 3 * F = 2 * E → let V' := d * V - R; let E' := d * E; let F' := d * F; 3 * F' = 2 * E' ∧ V' - E' + F' = 2 * d - R) ∧ (∀ (k d : ℕ) (e : Fin k → ℕ), (∀ i, 1 ≤ e i) → (∑ i : Fin k, e i) = d → (∑ i : Fin k, (e i - 1)) = d - k ∧ k ≤ d ∧ (k = d ↔ ∀ i, e i = 1)) ∧ (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] (S : Set X), IsClosed S → IsDiscrete S → S.Finite) := by sorry

end OMA.S_mo_395726
