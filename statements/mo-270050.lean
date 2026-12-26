/-
Embedding the blow-up Bl_Z(X) into P_X(E*) via Rees algebra surjection

Source: https://mathoverflow.net/questions/270050
The question notes that if E is a vector bundle admitting a surjection E -> J_Z
onto the ideal sheaf of a subvariety Z in X, there is a natural closed embedding
Bl_Z X -> P_X(E*), and asks about constructions. A comment notes the same
works for arbitrary codimension.

We formalize the exact affine-local algebraic theorem underlying the closed
immersion Bl_Z X = Proj(Rees J_Z) -> Proj(Sym E) = P_X(E*) for ANY commutative
ring R, ANY ideal I of R, and ANY surjection phi : E ->ₗ[R] I:
1. Define the Rees algebra reesAlg I as the R-subalgebra of Polynomial R
   consisting of polynomials p such that for every n : Nat, p.coeff n in I^n
   (isomorphic to the graded algebra ⊕_{n>=0} I^n * t^n).
2. Given any R-linear map phi : E ->ₗ[R] I, SymmetricAlgebra.lift yields the
   canonical R-algebra homomorphism reesLift phi : SymmetricAlgebra R E ->ₐ[R]
   reesAlg I sending ι(v) to phi(v) * X.
3. Exact closed-immersion theorem: if Function.Surjective phi, then
   Function.Surjective (reesLift phi), hence reesAlg I is isomorphic as an
   R-algebra to SymmetricAlgebra R E / RingHom.ker (reesLift phi)
   (via Ideal.quotientKerAlgEquivOfSurjective).
4. Universal blow-up equation for Bl_0(A^2) inside A^2 x P^1:
   for R = Q[x, y], I = (x, y), and phi : R x R ->ₗ[R] I sending (a, b) ↦ a*x + b*y,
   phi is surjective, reesLift phi is surjective, and the Koszul relation
   y * ι(1, 0) - x * ι(0, 1) lies in RingHom.ker (reesLift phi) (giving the
   classical defining equation x * v - y * u = 0 of Bl_0(A^2)).

Not formalized: taking relative Proj to pass from the graded algebra surjection
to the closed immersion of schemes Bl_Z X -> P_X(E*).

Conventions: Explicit universes u, v; SymmetricAlgebra from Mathlib.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_270050

universe u v

/-- The Rees algebra ⊕_{n>=0} I^n * X^n realized as an R-subalgebra of R[X]. -/
def reesAlg {R : Type u} [CommRing R] (I : Ideal R) : Subalgebra R (Polynomial R) where
  carrier := { p : Polynomial R | ∀ n : ℕ, p.coeff n ∈ I ^ n }
  mul_mem' := by
    intro p q hp hq n
    rw [Polynomial.coeff_mul]
    apply Ideal.sum_mem
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, pow_add]
    exact Ideal.mul_mem_mul (hp x.1) (hq x.2)
  one_mem' := by
    intro n
    by_cases h : n = 0
    · subst h; simp
    · simp [Polynomial.coeff_one, h]
  add_mem' := fun hp hq n => by
    rw [Polynomial.coeff_add]; exact Ideal.add_mem _ (hp n) (hq n)
  zero_mem' := fun n => by simp
  algebraMap_mem' := fun r n => by
    by_cases h : n = 0
    · subst h; simp
    · simp [Polynomial.algebraMap_eq, Polynomial.coeff_C, h]

/-- Canonical degree-1 linear map E -> reesAlg I induced by phi : E ->ₗ[R] I. -/
noncomputable def deg1Map {R : Type u} [CommRing R] {I : Ideal R} {E : Type v}
    [AddCommGroup E] [Module R E] (φ : E →ₗ[R] I) : E →ₗ[R] reesAlg I where
  toFun v :=
    ⟨Polynomial.C (φ v).val * Polynomial.X, fun n => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
      split_ifs with h
      · subst h; simp
      · simp⟩
  map_add' u v := Subtype.ext (by simp [map_add, add_mul])
  map_smul' r v := Subtype.ext (by
    simp only [map_smul, SetLike.val_smul, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc]
    rw [Algebra.smul_def, Polynomial.algebraMap_eq])

/-- Induced R-algebra homomorphism Sym_R(E) ->ₐ[R] Rees(I). -/
noncomputable def reesLift {R : Type u} [CommRing R] {I : Ideal R} {E : Type v}
    [AddCommGroup E] [Module R E] (φ : E →ₗ[R] I) :
    SymmetricAlgebra R E →ₐ[R] reesAlg I :=
  SymmetricAlgebra.lift (deg1Map φ)

/-- Maximal ideal (x, y) in Q[x, y]. -/
noncomputable def idealXY : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Standard surjection Q[x, y]^2 -> (x, y) sending (a, b) to a * x + b * y. -/
noncomputable def surjXY : (MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) →ₗ[MvPolynomial (Fin 2) ℚ] idealXY where
  toFun p := ⟨p.1 * MvPolynomial.X 0 + p.2 * MvPolynomial.X 1,
    Ideal.add_mem _
      (Ideal.mul_mem_left _ p.1 (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ p.2 (Ideal.subset_span (by simp)))⟩
  map_add' p q := Subtype.ext (by simp; ring)
  map_smul' r p := Subtype.ext (by simp; ring)

theorem main : (∀ (R : Type u) [CommRing R] (I : Ideal R) (E : Type v) [AddCommGroup E] [Module R E] (φ : E →ₗ[R] I), Function.Surjective φ → Function.Surjective (reesLift φ) ∧ Nonempty ((SymmetricAlgebra R E ⧸ RingHom.ker (reesLift φ).toRingHom) ≃ₐ[R] reesAlg I)) ∧ (Function.Surjective surjXY ∧ Function.Surjective (reesLift surjXY) ∧ (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) • SymmetricAlgebra.ι (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) (1, 0) - (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) • SymmetricAlgebra.ι (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) (0, 1) ∈ RingHom.ker (reesLift surjXY).toRingHom) := by sorry

end OMA.S_mo_270050
