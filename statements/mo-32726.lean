import Mathlib

/- Algebraic core of Frobenius upper shriek on dualizing complexes for F-finite
fields and the affine line in characteristic p (mo-32726).
For a commutative ring R of characteristic p > 0, let F_* R denote R viewed as
an R-module via the absolute Frobenius endomorphism frobenius R p : x -> x^p.
The upper shriek of R along Frobenius is F^! R = Hom_R(F_* R, R), which is
naturally an F_* R-module via (a • phi)(x) = phi(a * x).
We prove:
1. (F-finite field case) For any prime p and any field k of characteristic p
   that is F-finite (finite-dimensional over itself via frobenius k p), there
   is an F_* k-linear isomorphism Hom_k(F_* k, k) ≃ₗ[F_* k] F_* k. This holds
   for all F-finite fields, including imperfect ones such as F_p(t).
2. (Affine line A^1_k, Cartier-trace duality) For any prime p and any
   commutative ring k of characteristic p, let P = k[X] viewed as a module over
   itself via the relative p-th power embedding X |-> X^p (i.e. over k[X^p]).
   The Cartier trace functional T(f) = sum_n f.coeff(n*p + (p-1)) * X^n is
   k[X^p]-linear (T(g(X^p) * f(X)) = g(X) * T(f(X))) and induces a faithful
   nondegenerate pairing: for every nonzero f in k[X], there exists g in k[X]
   (in fact g = X^j for some j < p) such that T(f * g) != 0, and every
   k[X^p]-linear functional phi : k[X] -> k[X] is uniquely of the form
   g |-> T(f * g) for a unique f in k[X].
Does not formalize general F-finite schemes, derived categories, or arbitrary
dualizing complexes omega_X^bullet. -/
namespace OMA.S_mo_32726

/-- For any field k of char p, k regarded as a k-algebra via frobenius k p. -/
def FPush (k : Type*) [CommSemiring k] (p : ℕ) [ExpChar k p] : Type _ := k

/-- Commutative ring structure on FPush k p inherited from k. -/
instance instCommRingFPush (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p] :
    CommRing (FPush k p) :=
  inferInstanceAs (CommRing k)

/-- Field structure on FPush k p inherited from k. -/
instance instFieldFPush (k : Type*) [Field k] (p : ℕ) [ExpChar k p] :
    Field (FPush k p) :=
  inferInstanceAs (Field k)

/-- Algebra structure making FPush k p into F_* k via x |-> x^p. -/
instance instAlgebraFPush (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p] :
    Algebra k (FPush k p) :=
  (frobenius k p).toAlgebra

/-- The F_* k-module structure on Hom_k(F_* k, k) given by (a • φ)(x) = φ(a * x). -/
def frobUpperShriekModule (k : Type*) [CommRing k] (p : ℕ) [ExpChar k p] :
    Module (FPush k p) (FPush k p →ₗ[k] k) where
  smul a φ :=
    { toFun := fun x => φ (a * x)
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        have hcomm : a * ((algebraMap k (FPush k p) r) * x) =
            (algebraMap k (FPush k p) r) * (a * x) := by ring
        rw [hcomm, ← Algebra.smul_def, map_smul, smul_eq_mul]; rfl }
  one_smul φ := by ext x; show φ (1 * x) = φ x; simp
  mul_smul a b φ := by ext x; show φ ((a * b) * x) = φ (b * (a * x)); congr 1; ring
  smul_zero a := by ext x; show (0 : FPush k p →ₗ[k] k) (a * x) = 0; simp
  smul_add a φ ψ := by ext x; show (φ + ψ) (a * x) = φ (a * x) + ψ (a * x); simp
  add_smul a b φ := by ext x; show φ ((a + b) * x) = φ (a * x) + φ (b * x); simp [add_mul]
  zero_smul φ := by ext x; show φ (0 * x) = 0; simp

/-- The Cartier trace operator T_p : k[X] -> k[X] extracting coefficients of degree ≡ p-1 (mod p). -/
noncomputable def cartierTrace {k : Type*} [CommRing k] (p : ℕ) (f : Polynomial k) :
    Polynomial k :=
  ∑ n ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff (n * p + (p - 1))) * Polynomial.X ^ n

/-- The relative Frobenius ring endomorphism k[X] -> k[X] sending X to X^p (fixing k). -/
noncomputable def expandP (k : Type*) [CommRing k] (p : ℕ) :
    Polynomial k →+* Polynomial k :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ p)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ExpChar k p]
        [Module.Finite k (FPush k p)],
        letI : Module (FPush k p) (FPush k p →ₗ[k] k) := frobUpperShriekModule k p
        Nonempty ((FPush k p →ₗ[k] k) ≃ₗ[FPush k p] FPush k p)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (f g : Polynomial k),
        cartierTrace p (expandP k p g * f) = g * cartierTrace p f) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (f : Polynomial k),
        (∀ j < p, cartierTrace p (f * Polynomial.X ^ j) = 0) → f = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] (φ : Polynomial k →ₗ[k] Polynomial k),
        (∀ g h : Polynomial k, φ (expandP k p g * h) = g * φ h) →
        ∃! f : Polynomial k, ∀ h : Polynomial k, φ h = cartierTrace p (f * h)) := by
  sorry

end OMA.S_mo_32726
