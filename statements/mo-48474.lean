/-
Transverse signed intersection cancellation vs algebraic positivity (Hironaka Moishezon 3-fold)

Source: https://mathoverflow.net/questions/48474
Discussing Hartshorne Appendix B, §3 Example 2 (Hironaka's compact complex
Moishezon 3-fold X containing an irreducible curve C homologically equivalent
to 0), the question asks why a smooth C^∞ surface intersecting C transversely
does not contradict Poincaré duality. A comment gives the exact answer:
transverse C^∞ intersection numbers are sums of local signs ±1, which can
cancel to 0, unlike algebraic intersections of effective cycles.

We formalize the exact combinatorial and intersection-theoretic dichotomy:
1. Transverse C^∞ signed intersection cancellation:
   For ANY finite set ι and ANY local orientation sign assignment s : ι → ℤ
   with ∀ i, s i = 1 ∨ s i = -1:
   ∑ i, s i = 0 ↔ (univ.filter (s · = 1)).card = (univ.filter (s · = -1)).card!
   In particular, ∑ i, s i = 0 forces the total number of intersection points
   Fintype.card ι to be even, and a 2-point transverse intersection with signs
   (+1, -1) gives exact algebraic sum 0 despite 2 nonempty transverse points!
2. Algebraic positivity (no cancellation for effective intersections!):
   For ANY nonempty finite set ι and ANY local intersection multiplicities
   w : ι → ℕ with ∀ i, 1 ≤ w i:
   ∑ i, (w i : ℤ) ≥ (Fintype.card ι : ℤ) ≥ 1, hence ∑ i, (w i : ℤ) ≠ 0!
3. Non-projectivity criterion:
   If a curve class C satisfies C · H = 0 for a cohomology class H (such as
   when [C] = 0 in H_2(X, ℤ)), then H cannot satisfy the ample positivity
   property (∀ effective nonzero curves C, H · C ≥ 1)!

Not formalized: Hironaka's explicit local blowing-up construction of the
non-projective Moishezon 3-fold X or C^∞ Poincaré duality on oriented manifolds.

Conventions: Intersection counts over Finset / Fintype; signs and numbers over ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_48474

theorem main : (∀ (m : ℕ) (s : Fin m → ℤ), (∀ i, s i = 1 ∨ s i = -1) → ((∑ i : Fin m, s i = 0) ↔ (Finset.univ.filter (fun i => s i = 1)).card = (Finset.univ.filter (fun i => s i = -1)).card) ∧ (∑ i : Fin m, s i = 0 → Even m)) ∧ (let s2 : Fin 2 → ℤ := ![1, -1]; (∀ i, s2 i = 1 ∨ s2 i = -1) ∧ (∑ i : Fin 2, s2 i = 0)) ∧ (∀ (m : ℕ) (w : Fin m → ℕ), 1 ≤ m → (∀ i, 1 ≤ w i) → (m : ℤ) ≤ ∑ i : Fin m, (w i : ℤ) ∧ 0 < ∑ i : Fin m, (w i : ℤ)) ∧ (∀ (pair : ℤ → ℤ → ℤ) (C : ℤ), (∀ H : ℤ, pair 0 H = 0) → C = 0 → ¬ ∃ H : ℤ, 1 ≤ pair C H) := by sorry

end OMA.S_mo_48474
