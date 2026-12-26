import Mathlib

/-!
MO-414720: Equivariant Steenrod algebra.
Formalizes the algebraic core of the mod-2 Steenrod action on the Borel cohomology
H*(B(C_2)^k; F_2) = F_2[x_1, ..., x_k] for the elementary abelian 2-group (C_2)^k:
1. The total Steenrod square Sq is the F_2-algebra endomorphism sending x_i |-> x_i + x_i^2.
2. Naturality on all 2^k characters: for every linear form ell = sum c_i x_i over F_2,
   Sq(ell) = ell + ell^2.
3. Monomial Cartan formula: Sq(prod x_i^{e_i}) = prod (x_i + x_i^2)^{e_i}.
4. The Bockstein / Sq^1 derivation D(f) = sum x_i^2 * (df/dx_i) is a derivation over F_2,
   satisfies D(ell) = ell^2 on every linear form, and is square-zero: D(D(f)) = 0.
5. The character group Hom((C_2)^k, F_2) has cardinality 2^k.
-/

namespace OMA.S_mo_414720

/-- Polynomial model of H*(B(C_2)^k; F_2). -/
abbrev BorelRing (k : ℕ) := MvPolynomial (Fin k) (ZMod 2)

/-- The total Steenrod square Sq : F_2[x_1, ..., x_k] -> F_2[x_1, ..., x_k],
    sending each generator x_i to x_i + x_i^2. -/
noncomputable def totalSq (k : ℕ) : BorelRing k →ₐ[ZMod 2] BorelRing k :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + (MvPolynomial.X i) ^ 2

/-- Linear form (first Stiefel-Whitney class) associated to a character c : Fin k -> ZMod 2. -/
noncomputable def linearClass (k : ℕ) (c : Fin k → ZMod 2) : BorelRing k :=
  ∑ i : Fin k, MvPolynomial.C (c i) * MvPolynomial.X i

/-- The Sq^1 (Bockstein) derivation on F_2[x_1, ..., x_k]: D(f) = sum x_i^2 * df/dx_i. -/
noncomputable def sqOne (k : ℕ) : Derivation (ZMod 2) (BorelRing k) (BorelRing k) :=
  ∑ i : Fin k, ((MvPolynomial.X i : BorelRing k) ^ 2) •
    (MvPolynomial.pderiv i : Derivation (ZMod 2) (BorelRing k) (BorelRing k))

theorem main :
    ∀ (k : ℕ),
      (∀ i : Fin k, totalSq k (MvPolynomial.X i) =
        MvPolynomial.X i + (MvPolynomial.X i) ^ 2) ∧
      (∀ c : Fin k → ZMod 2,
        totalSq k (linearClass k c) = linearClass k c + (linearClass k c) ^ 2) ∧
      (∀ f g : BorelRing k,
        totalSq k (f * g) = totalSq k f * totalSq k g) ∧
      (∀ c : Fin k → ZMod 2,
        sqOne k (linearClass k c) = (linearClass k c) ^ 2) ∧
      (∀ f : BorelRing k,
        sqOne k (sqOne k f) = 0) ∧
      Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
  sorry

end OMA.S_mo_414720
