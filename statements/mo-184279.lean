import Mathlib

/-!
# Quantizing the nilpotent cone of sl(2, R): the oscillator modules

Source: https://mathoverflow.net/questions/184279

The nilpotent cone of sl(2, R) is parametrised by the quadratic symbols x ^ 2, xi ^ 2, x * xi
(they satisfy (x * xi) ^ 2 = x ^ 2 * xi ^ 2). Quantizing them by x -> multiplication by X and
xi -> d / dX (Weyl ordering for the mixed symbol) gives, up to the scalings e = P / 2,
f = - Q / 2, h = R / 2, the operators
  P = X ^ 2,  Q = (d / dX) ^ 2,  R = 2 X d / dX + 1
on polynomials, the Fock model of the oscillator (Weil) representation, where after the Cayley
transform h is the generator of the maximal compact subgroup.

We prove: P, Q, R satisfy the sl(2) relations [R, P] = 4 P, [R, Q] = - 4 Q, [Q, P] = 2 R;
the Casimir element 4 (h ^ 2 + 2 e f + 2 f e) = R ^ 2 - 2 (P Q + Q P) acts by the scalar - 3,
which is the unipotent infinitesimal character rho / 2 attached to the minimal (cone) orbit;
the weights are R X ^ n = (2 n + 1) X ^ n, with lowest weight vectors 1 and X killed by Q;
and every nonzero subspace invariant under P, Q, R contains all even monomials or all odd
monomials. Hence the quantized cone splits into exactly two irreducible lowest weight modules,
the even and odd oscillator modules, with lowest weights 1 / 2 and 3 / 2 for h.
-/

namespace OMA.S_mo_184279

/-- Quantization of the symbol x ^ 2. -/
noncomputable def P (p : Polynomial ℚ) : Polynomial ℚ := Polynomial.X ^ 2 * p

/-- Quantization of the symbol xi ^ 2. -/
noncomputable def Q (p : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.derivative (Polynomial.derivative p)

/-- Weyl quantization of the symbol 2 x xi. -/
noncomputable def R (p : Polynomial ℚ) : Polynomial ℚ :=
  2 * Polynomial.X * Polynomial.derivative p + p

theorem main :
    (∀ p, R (P p) - P (R p) = 4 * P p) ∧
    (∀ p, R (Q p) - Q (R p) = -(4 * Q p)) ∧
    (∀ p, Q (P p) - P (Q p) = 2 * R p) ∧
    (∀ p, R (R p) - 2 * (P (Q p) + Q (P p)) = -(3 * p)) ∧
    (∀ n : ℕ, R (Polynomial.X ^ n) = Polynomial.C (2 * (n : ℚ) + 1) * Polynomial.X ^ n) ∧
    (∀ n : ℕ, P (Polynomial.X ^ n) = Polynomial.X ^ (n + 2)) ∧
    (∀ n : ℕ, Q (Polynomial.X ^ (n + 2)) =
      Polynomial.C (((n : ℚ) + 2) * ((n : ℚ) + 1)) * Polynomial.X ^ n) ∧
    Q 1 = 0 ∧ Q Polynomial.X = 0 ∧
    (∀ W : Submodule ℚ (Polynomial ℚ),
      (∀ p ∈ W, P p ∈ W) → (∀ p ∈ W, Q p ∈ W) → (∀ p ∈ W, R p ∈ W) → W ≠ ⊥ →
      (∀ k : ℕ, Polynomial.X ^ (2 * k) ∈ W) ∨ (∀ k : ℕ, Polynomial.X ^ (2 * k + 1) ∈ W)) := by
  sorry

end OMA.S_mo_184279
