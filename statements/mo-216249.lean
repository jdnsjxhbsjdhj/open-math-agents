import Mathlib

/-!
# The maps psi and eta for a double cover: invariant and anti-invariant deformations

Source: https://mathoverflow.net/questions/216249
Credit: @Kay0k1

We treat the basic case of the post where f : X -> Y is a double cover of curves, branched over a
reduced divisor B = (b = 0), locally X = Spec A with A = K[y][w] / (w^2 - b(y)), char K not 2.
Elements of A are written u + v w with u, v in K[y], i.e. as pairs (u, v), with product
(u, v) (u2, v2) = (u u2 + b v v2, u v2 + v u2). Here f_* O_X = O_Y + E with E = K[y] w.

Tangent sheaf. By the Jacobian presentation, a K-derivation D of A is the same as the pair
(alpha, beta) = (D y, D w) in A x A with 2 w beta = b'(y) alpha in A; these pairs form TX b.
The derivative df : T_X -> f^* T_Y = A d/dy is D |-> alpha. The covering involution sigma
(w |-> -w) acts on derivations by (alpha, beta) |-> (sigma alpha, -sigma beta).

Theorem main (b coprime to b', 2 nonzero in K):
1. every D in TX splits uniquely as an invariant plus an anti-invariant element of TX;
2. invariant D are exactly those with alpha = (alpha0, 0), and alpha0 runs bijectively over the
   multiples of b: the invariant part of f_* T_X is T_Y(-log B);
3. anti-invariant D are exactly those with alpha = (0, alpha1), and alpha1 runs bijectively over
   K[y]: the anti-invariant part of f_* T_X is T_Y tensor E, and df maps it identically onto the
   E-summand T_Y tensor E of f_* f^* T_Y = T_Y + T_Y tensor E;
4. the image of df consists of the (u, v) with b dividing u, so two elements of f^* T_Y agree
   modulo df(T_X) iff their O_Y-components agree modulo b: f_* N_f = O_B.

Consequently f_* T_X -> f_* f^* T_Y is the sum of the inclusion T_Y(-log B) -> T_Y and the identity
of T_Y tensor E, so on H^1 the E-component of eta is an isomorphism on anti-invariant deformations
and zero on invariant ones; the first order deformations of X with eta in H^1(Y, T_Y) are exactly
the involution-invariant ones (deformations of the pair (Y, B)), and ker psi consists of the
invariant deformations that move only the branch divisor.
-/

namespace OMA.S_mo_216249

open Polynomial

variable {K : Type} [Field K]

/-- Product in A = K[y][w] / (w^2 - b), elements u + v w written as (u, v). -/
noncomputable def mulA (b : K[X]) (x z : K[X] × K[X]) : K[X] × K[X] :=
  (x.1 * z.1 + b * x.2 * z.2, x.1 * z.2 + x.2 * z.1)

/-- Derivations of A: pairs (alpha, beta) = (D y, D w) with 2 w beta = b' alpha in A. -/
def TX (b : K[X]) : Set ((K[X] × K[X]) × (K[X] × K[X])) :=
  {D | mulA b ((0 : K[X]), (2 : K[X])) D.2 = mulA b (derivative b, (0 : K[X])) D.1}

/-- The covering involution acting on derivations. -/
noncomputable def sig (D : (K[X] × K[X]) × (K[X] × K[X])) : (K[X] × K[X]) × (K[X] × K[X]) :=
  ((D.1.1, -D.1.2), (-D.2.1, D.2.2))

theorem main : ∀ (K : Type) [Field K] (b : K[X]), (2 : K) ≠ 0 → IsCoprime b (derivative b) →
    (∀ D ∈ TX b, ∃! P : ((K[X] × K[X]) × (K[X] × K[X])) × ((K[X] × K[X]) × (K[X] × K[X])),
        P.1 ∈ TX b ∧ P.2 ∈ TX b ∧ sig P.1 = P.1 ∧ sig P.2 = -P.2 ∧ D = P.1 + P.2) ∧
    (∀ D ∈ TX b, sig D = D → D.1.2 = 0 ∧ b ∣ D.1.1) ∧
    (∀ a0 : K[X], b ∣ a0 → ∃! D, D ∈ TX b ∧ sig D = D ∧ D.1.1 = a0) ∧
    (∀ D ∈ TX b, sig D = -D → D.1.1 = 0) ∧
    (∀ a1 : K[X], ∃! D, D ∈ TX b ∧ sig D = -D ∧ D.1.2 = a1) ∧
    (∀ x y : K[X] × K[X], (∃ D ∈ TX b, D.1 = x - y) ↔ b ∣ x.1 - y.1) := by
  sorry

end OMA.S_mo_216249
