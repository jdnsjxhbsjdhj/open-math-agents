import Mathlib

/-!
# Invertible elements along a chain of Legendrian surgeries

Source: https://mathoverflow.net/questions/330659

The post lists the degree zero symplectic cohomology rings of Weinstein 4-manifolds M_0, M_1,
M_2, M_3, each obtained from the previous one by attaching a 2-handle,

  R0 = K[x^+-1, y^+-1],  R1 = K[x, y, (xy-1)^-1],  R2 = K[x,y,z]/(x+y+xyz-1),  R3 = K[x],

and observes that Legendrian surgery seems to kill invertible elements. The statement takes
these four rings from the post, over an arbitrary field K, and proves

1. the invertible elements of R0 are exactly c x^m y^n with c nonzero, and (c, m, n) is unique;
2. the invertible elements of R1 are exactly c (xy-1)^n with c nonzero, and (c, n) is unique;
3. the invertible elements of R2 and of R3 are exactly the nonzero constants;
4. there are injective K-algebra maps R2 -> R1 -> R0, in the direction of the Viterbo restriction
   maps, given by x to x, y to (1-x)/(1-xy), z to -y and by x to x, y to (1+y)/x. They embed each
   group of units in the previous one, and exhibit what each surgery kills: x is not invertible
   in R1 but its image in R0 is, and 1+xz is not invertible in R2 but its image in R1 is;
5. the general mechanism: along an injective map of K-algebras A -> B the units of A embed in the
   units of B; hence if B has only constant units, so has A. So a handle attachment
   whose restriction map on SH^0 is injective cannot create new invertible elements, and
   injectivity cannot be dropped at the level of algebra: K[x^+-1] maps onto K.

Scope: the computations of SH^0 are quoted from the post, not proved. The maps of item 4 are
algebra maps; that they are the geometric Viterbo maps is not claimed. No restriction map out of
R3 is constructed, and the question for general Weinstein manifolds is not settled.
-/

open MvPolynomial

namespace OMA.S_mo_330659

/-- Laurent polynomials in x and y: x is C (T 1) and y is T 1. -/
abbrev R0 (K : Type) [Field K] : Type := LaurentPolynomial (LaurentPolynomial K)

/-- The ring K[x, y, (xy-1)^-1]. -/
abbrev R1 (K : Type) [Field K] : Type :=
  Localization.Away (X 0 * X 1 - 1 : MvPolynomial (Fin 2) K)

/-- The ring K[x,y,z]/(x+y+xyz-1). -/
abbrev R2 (K : Type) [Field K] : Type :=
  MvPolynomial (Fin 3) K ⧸ Ideal.span {(X 0 + X 1 + X 0 * X 1 * X 2 - 1 : MvPolynomial (Fin 3) K)}

/-- The ring K[x]. -/
abbrev R3 (K : Type) [Field K] : Type := Polynomial K

/-- The monomial x^m y^n in R0. -/
noncomputable def mon (K : Type) [Field K] (m n : ℤ) : R0 K :=
  LaurentPolynomial.C (LaurentPolynomial.T m) * LaurentPolynomial.T n

/-- The coordinates of R1. -/
noncomputable def v1 (K : Type) [Field K] (i : Fin 2) : R1 K := algebraMap (MvPolynomial (Fin 2) K) _ (X i)

/-- The coordinates of R2. -/
noncomputable def v2 (K : Type) [Field K] (i : Fin 3) : R2 K := Ideal.Quotient.mk _ (X i)

theorem main : ∀ (K : Type) [Field K],
    ((∀ u : R0 K, IsUnit u ↔ ∃ (c : K) (m n : ℤ), c ≠ 0 ∧ u = c • mon K m n) ∧
      (∀ (c c' : K) (m m' n n' : ℤ), c ≠ 0 → c • mon K m n = c' • mon K m' n' →
        c = c' ∧ m = m' ∧ n = n')) ∧
    (∃ w : (R1 K)ˣ, (w : R1 K) = v1 K 0 * v1 K 1 - 1 ∧
      (∀ u : R1 K, IsUnit u ↔ ∃ (c : K) (n : ℤ), c ≠ 0 ∧ u = c • ((w ^ n : (R1 K)ˣ) : R1 K)) ∧
      (∀ (c c' : K) (n n' : ℤ), c ≠ 0 →
        c • ((w ^ n : (R1 K)ˣ) : R1 K) = c' • ((w ^ n' : (R1 K)ˣ) : R1 K) → c = c' ∧ n = n')) ∧
    ((∀ u : R2 K, IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R2 K) c) ∧
      (∀ u : R3 K, IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R3 K) c)) ∧
    (∃ (f : R2 K →ₐ[K] R1 K) (g : R1 K →ₐ[K] R0 K),
      Function.Injective f ∧ Function.Injective g ∧
      f (v2 K 0) = v1 K 0 ∧ f (v2 K 2) = -v1 K 1 ∧
      f (v2 K 1) * (1 - v1 K 0 * v1 K 1) = 1 - v1 K 0 ∧
      g (v1 K 0) = mon K 1 0 ∧ g (v1 K 1) = (1 + mon K 0 1) * mon K (-1) 0 ∧
      (¬ IsUnit (v1 K 0) ∧ IsUnit (g (v1 K 0))) ∧
      (¬ IsUnit (1 + v2 K 0 * v2 K 2) ∧ IsUnit (f (1 + v2 K 0 * v2 K 2)))) ∧
    ((∀ (A B : Type) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (r : A →ₐ[K] B),
      Function.Injective r →
        Function.Injective (Units.map (r : A →* B)) ∧
        ((∀ u : B, IsUnit u → ∃ c : K, u = algebraMap K B c) →
          ∀ u : A, IsUnit u → ∃ c : K, u = algebraMap K A c)) ∧
      (∃ r : LaurentPolynomial K →ₐ[K] K, Function.Surjective r ∧
        ∃ u : LaurentPolynomial K, IsUnit u ∧ ∀ c : K, u ≠ algebraMap K _ c)) := by
  sorry

end OMA.S_mo_330659
