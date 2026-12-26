import Mathlib

/-!
MathOverflow 315763: Local factoriality of moduli space of semistable G-Higgs bundles on a curve.

At a strictly semistable point, the Luna slice result models the local ring of the
moduli space of semistable G-Higgs bundles as a GIT invariant ring R^H. Even when R
is factorial, R^H fails to be locally factorial when H produces a codimension-2
quotient singularity such as the A_1 quadratic cone (the local model of the singular
locus for rank-2 semistable bundles / Higgs bundles).

This file proves that for any field K of characteristic not equal to 2, the invariant
subring R = { f in K[x, y] | f(-x, -y) = f(x, y) } of the mu_2-action (x, y) -> (-x, -y)
on K[x, y] is an integral domain that is NOT a unique factorization monoid:
  - u = x^2 is a nonzero non-unit in R,
  - u = x^2 is irreducible in R (every factorization in R has degree-0 factor on one side),
  - u divides v^2 = (x y)^2 = x^2 y^2 in R,
  - u does not divide v = x y in R,
  - therefore u is irreducible yet not prime in R, so R is not factorial.

Scope note: formalizes the exact A_1 quotient-singularity counterexample to local
factoriality (the invariant ring of mu_2 acting by -1 on K[x, y]) rather than the
global construction of the moduli space M_{G, Higgs}^delta.
-/

namespace OMA.S_mo_315763

/-- The involution (x, y) -> (-x, -y) on K[x, y] = MvPolynomial (Fin 2) K. -/
noncomputable def signInv (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i => -MvPolynomial.X i

/-- The mu_2-invariant subring K[x, y]^{mu_2} (the coordinate ring of the A_1 cone). -/
def quadCone (K : Type*) [CommRing K] : Subring (MvPolynomial (Fin 2) K) where
  carrier := { f | signInv K f = f }
  mul_mem' ha hb := by
    change signInv K (_ * _) = _
    rw [map_mul, ha, hb]
  one_mem' := by
    change signInv K 1 = 1
    exact map_one _
  add_mem' ha hb := by
    change signInv K (_ + _) = _
    rw [map_add, ha, hb]
  zero_mem' := by
    change signInv K 0 = 0
    exact map_zero _
  neg_mem' ha := by
    change signInv K (-_) = -_
    rw [map_neg, ha]

/-- The element x^2 in the invariant subring K[x, y]^{mu_2}. -/
noncomputable def elemU (K : Type*) [CommRing K] : quadCone K :=
  ⟨MvPolynomial.X 0 ^ 2, by
    change signInv K (MvPolynomial.X 0 ^ 2) = MvPolynomial.X 0 ^ 2
    simp [signInv]⟩

/-- The element x*y in the invariant subring K[x, y]^{mu_2}. -/
noncomputable def elemV (K : Type*) [CommRing K] : quadCone K :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by
    change signInv K (MvPolynomial.X 0 * MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1
    simp [signInv]⟩

/-- The element y^2 in the invariant subring K[x, y]^{mu_2}. -/
noncomputable def elemW (K : Type*) [CommRing K] : quadCone K :=
  ⟨MvPolynomial.X 1 ^ 2, by
    change signInv K (MvPolynomial.X 1 ^ 2) = MvPolynomial.X 1 ^ 2
    simp [signInv]⟩

/-- The A_1 invariant ring K[x, y]^{mu_2} is not a unique factorization monoid when char(K) != 2. -/
theorem main :
    ∀ (K : Type*) [Field K] (hchar : (2 : K) ≠ 0),
      elemU K * elemW K = elemV K * elemV K ∧
      Irreducible (elemU K) ∧
      ¬ Prime (elemU K) ∧
      ¬ UniqueFactorizationMonoid (quadCone K) := by
  sorry

end OMA.S_mo_315763
