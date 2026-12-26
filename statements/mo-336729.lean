import Mathlib

/-!
# A picture of the moduli stack of rank two vector bundles on the projective line

Source: https://mathoverflow.net/questions/336729

The post asks how to represent an algebraic stack graphically, for example the moduli stack of vector bundles of fixed rank and
Chern class on a scheme `S`. This file computes the data of such a picture for `S = ℙ^1` over a field `K` and rank two.

`ℙ^1` is covered by two affine lines with coordinates `t` and `t⁻¹`. A vector bundle is trivial on both of them, so it is given
by a transition matrix `G` in `GL_2(K[t, t⁻¹])`. A morphism from `G` to `G'` is a pair of matrices `P` over `K[t]` and `Q` over
`K[t⁻¹]` with `Q G = G' P`. The matrix `D a b` with diagonal entries `t ^ a`, `t ^ b` is the sum of two line bundles, of degrees
`-a` and `-b`.

`main` states:
1. The points of the stack: each bundle is isomorphic to `D a b` for exactly one pair `a ≥ b`. So for fixed degree the picture
   is a discrete sequence of points, numbered by `a - b ≥ 0`.
2. Each point carries its automorphism group: `GL_2(K)` if `a = b`, and for `a > b` the group of triangular matrices with two
   nonzero constants and a polynomial of degree at most `a - b`, which has dimension `a - b + 3`. (`Q` is determined by `P`.)
3. How the points hang together: for `1 ≤ j` and `2 j ≤ a - b` there is a family of bundles over the affine line, with
   coordinate `s`, whose member at `s = 0` is `D a b` and whose members at all `s ≠ 0` are isomorphic to `D (a - j) (b + j)`.
   So each point lies in the closure of every point of the same degree with a smaller difference `a - b` of the same parity.
-/

namespace OMA.S_mo_336729

open scoped LaurentPolynomial Polynomial

/-- Functions on the first chart. -/
noncomputable def pos (K : Type) [Field K] : K[X] →+* K[T;T⁻¹] := Polynomial.toLaurent

/-- Functions on the second chart: a polynomial evaluated at `t⁻¹`. -/
noncomputable def neg (K : Type) [Field K] : K[X] →+* K[T;T⁻¹] :=
  (LaurentPolynomial.invert (R := K) : K[T;T⁻¹] →+* K[T;T⁻¹]).comp Polynomial.toLaurent

/-- Two by two matrices. -/
abbrev M2 (R : Type) := Matrix (Fin 2) (Fin 2) R

/-- `(P, Q)` is a morphism between the bundles with transition matrices `G` and `G'`. -/
def IsHom {K : Type} [Field K] (G G' : M2 K[T;T⁻¹]) (P Q : M2 K[X]) : Prop :=
  Q.map (neg K) * G = G' * P.map (pos K)

/-- Isomorphism of bundles. -/
def Iso {K : Type} [Field K] (G G' : M2 K[T;T⁻¹]) : Prop :=
  ∃ P Q : M2 K[X], IsUnit P ∧ IsUnit Q ∧ IsHom G G' P Q

/-- The sum of two line bundles. -/
noncomputable def D (K : Type) [Field K] (a b : ℤ) : M2 K[T;T⁻¹] :=
  !![LaurentPolynomial.T a, 0; 0, LaurentPolynomial.T b]

/-- A family of bundles with parameter `s`. -/
noncomputable def fam {K : Type} [Field K] (a b j : ℤ) (s : K) : M2 K[T;T⁻¹] :=
  !![LaurentPolynomial.T a, LaurentPolynomial.C s * LaurentPolynomial.T (a - j); 0, LaurentPolynomial.T b]

theorem main : ∀ (K : Type) [Field K],
    -- the points
    (∀ G : M2 K[T;T⁻¹], IsUnit G → ∃! ab : ℤ × ℤ, ab.2 ≤ ab.1 ∧ Iso G (D K ab.1 ab.2)) ∧
    -- the automorphism groups
    (∀ (G G' : M2 K[T;T⁻¹]) (P Q Q' : M2 K[X]), IsUnit G → IsHom G G' P Q → IsHom G G' P Q' → Q = Q') ∧
    (∀ (a : ℤ) (P : M2 K[X]), (IsUnit P ∧ ∃ Q, IsUnit Q ∧ IsHom (D K a a) (D K a a) P Q) ↔
      ∃ M : M2 K, IsUnit M ∧ P = M.map Polynomial.C) ∧
    (∀ (a b : ℤ) (P : M2 K[X]), b < a → ((IsUnit P ∧ ∃ Q, IsUnit Q ∧ IsHom (D K a b) (D K a b) P Q) ↔
      ∃ (α β : K) (f : K[X]), α ≠ 0 ∧ β ≠ 0 ∧ (f.natDegree : ℤ) ≤ a - b ∧ P = !![Polynomial.C α, 0; f, Polynomial.C β])) ∧
    -- the specializations
    (∀ a b j : ℤ, 1 ≤ j → 2 * j ≤ a - b → fam a b j (0 : K) = D K a b ∧
      ∀ s : K, IsUnit (fam a b j s) ∧ (s ≠ 0 → Iso (fam a b j s) (D K (a - j) (b + j)))) := by
  sorry

end OMA.S_mo_336729
