import Mathlib

namespace OMA.S_mo_110563

/-!
# Kasparov Dirac operator: bounded transform F = D(1+D^2)^{-1/2} and Hodge Laplacian positivity

Source: https://mathoverflow.net/q/110563 (question body recalls Kasparov's 1988 construction of
the Dirac element in K-homology from D = d + d* and its bounded transform
F = D(1 + D^2)^{-1/2} on L^2 forms of a Riemannian manifold X).

Formalized here are the exact spectral-function and algebraic Hodge-Dirac identities:
(1) exact bounded-transform function f(x) = x / sqrt(1 + x^2) on R: oddness f(-x) = -f(x),
    f(0) = 0, strict contraction |f(x)| < 1, exact Fredholm defect 1 - f(x)^2 = 1 / (1 + x^2),
    strict positivity of the derivative f'(x) = (1 + x^2)^{-3/2}, strict monotonicity, and exact
    surjection onto (-1, 1) with inverse x = y / sqrt(1 - y^2);
(2) exact algebraic Hodge-Dirac identities in any associative ring A: if d^2 = 0 and ds^2 = 0,
    then for D = d + ds, D^2 = d * ds + ds * d (the Hodge Laplacian), and D^2 commutes with
    both d and ds;
(3) exact Hodge-Laplacian positivity and harmonic characterization on any real inner-product
    space E: if ds is the adjoint of d (inner (d u) v = inner u (ds v)) with d^2 = 0, then
    inner (d (ds u) + ds (d u)) u = ||ds u||^2 + ||d u||^2 >= 0, with equality iff d u = 0
    and ds u = 0.

Not formalized: equivariant KK-theory, Morita equivalence of C_tau(X) with C_0(X) for spin^c
structures, or functional calculus for unbounded self-adjoint operators on L^2 forms.

Credit: @yhay81
-/

universe u v

noncomputable def kasparovF (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

theorem main : (∀ x : ℝ, kasparovF (-x) = -kasparovF x ∧ kasparovF 0 = 0 ∧ |kasparovF x| < 1 ∧ 1 - (kasparovF x) ^ 2 = 1 / (1 + x ^ 2)) ∧ (∀ x : ℝ, HasDerivAt kasparovF (1 / (Real.sqrt (1 + x ^ 2)) ^ 3) x ∧ 0 < 1 / (Real.sqrt (1 + x ^ 2)) ^ 3) ∧ StrictMono kasparovF ∧ (∀ y : ℝ, |y| < 1 → kasparovF (y / Real.sqrt (1 - y ^ 2)) = y) ∧ (∀ (A : Type u) [Ring A] (d ds : A), d * d = 0 → ds * ds = 0 → let D := d + ds; D * D = d * ds + ds * d ∧ (D * D) * d = d * (D * D) ∧ (D * D) * ds = ds * (D * D)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d ds : E →ₗ[ℝ] E), (∀ u v : E, inner ℝ (d u) v = inner ℝ u (ds v)) → ∀ u : E, inner ℝ (d (ds u) + ds (d u)) u = ‖ds u‖ ^ 2 + ‖d u‖ ^ 2 ∧ 0 ≤ inner ℝ (d (ds u) + ds (d u)) u ∧ (inner ℝ (d (ds u) + ds (d u)) u = 0 ↔ d u = 0 ∧ ds u = 0)) := by sorry

end OMA.S_mo_110563
