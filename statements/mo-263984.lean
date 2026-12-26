import Mathlib

/-
MathOverflow 263984: the ring structure of KK_*(A, A) for a separable C*-algebra A, computations
and its use in classification.

For A in the bootstrap class the Universal Coefficient Theorem (quoted, not formalized) identifies
KK_*(A, A) with graded endomorphisms of a two periodic complex of free abelian groups whose
homology is K_*(A), taken up to chain homotopy, with the Kasparov product given by composition.
This statement works entirely in that algebraic model.

Encoding: (C0, C1, d0, d1) is a two periodic complex of projective modules with projective
boundaries (automatic for free abelian groups), H d e is its homology, IsChain and Null describe
even endomorphisms and the null homotopic ones, ZeroH those inducing zero on homology.

Proved scope. First, every graded endomorphism of the homology lifts to a chain map (surjectivity
of the Universal Coefficient map). Second, the composite of two even chain maps that vanish on
homology is null homotopic: the Ext ideal has square zero. Third, a chain map that is bijective on
homology is a homotopy equivalence, so KK equivalence is detected by K theory. Fourth, the model
of the Cuntz algebra O_(n+1), with d0 zero and d1 multiplication by n: K_0 is Z/n and K_1 is zero,
even and odd endomorphism groups are both Z/n, and two odd classes multiply to zero, so KK_* is
the exterior algebra over Z/n on one odd generator.

Caveats: KK theory of C*-algebras, the Universal Coefficient Theorem, and the identification of the
Kasparov product with composition are not formalized; the square zero statement is proved for even
degree classes in the general case (odd degrees follow by shifting the complex, not formalized).
-/
namespace OMA.S_mo_263984

variable {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

abbrev H (d : A →ₗ[R] B) (e : B →ₗ[R] A) :=
  LinearMap.ker d ⧸ (LinearMap.range e).comap (LinearMap.ker d).subtype

def IsChain (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (f0 : A →ₗ[R] A) (f1 : B →ₗ[R] B) : Prop :=
  d0 ∘ₗ f0 = f1 ∘ₗ d0 ∧ d1 ∘ₗ f1 = f0 ∘ₗ d1

def Null (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (f0 : A →ₗ[R] A) (f1 : B →ₗ[R] B) : Prop :=
  ∃ (s0 : A →ₗ[R] B) (s1 : B →ₗ[R] A), f0 = d1 ∘ₗ s0 + s1 ∘ₗ d0 ∧ f1 = d0 ∘ₗ s1 + s0 ∘ₗ d1

def ZeroH (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (f0 : A →ₗ[R] A) (f1 : B →ₗ[R] B) : Prop :=
  (∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1) ∧ (∀ z, d1 z = 0 → f1 z ∈ LinearMap.range d0)

def OddChain (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (g0 : A →ₗ[R] B) (g1 : B →ₗ[R] A) : Prop :=
  d1 ∘ₗ g0 = -(g1 ∘ₗ d0) ∧ d0 ∘ₗ g1 = -(g0 ∘ₗ d1)

def OddNull (d0 : A →ₗ[R] B) (d1 : B →ₗ[R] A) (g0 : A →ₗ[R] B) (g1 : B →ₗ[R] A) : Prop :=
  ∃ (h0 : A →ₗ[R] A) (h1 : B →ₗ[R] B), g0 = d0 ∘ₗ h0 - h1 ∘ₗ d0 ∧ g1 = d1 ∘ₗ h1 - h0 ∘ₗ d1

theorem main : (∀ (R C0 C1 : Type) [CommRing R] [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
      [Module R C1] [Module.Projective R C0] [Module.Projective R C1]
      (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C0), d1 ∘ₗ d0 = 0 → d0 ∘ₗ d1 = 0 →
      Module.Projective R (LinearMap.range d0) → Module.Projective R (LinearMap.range d1) →
      (∀ (p0 : H d0 d1 →ₗ[R] H d0 d1) (p1 : H d1 d0 →ₗ[R] H d1 d0),
        ∃ f0 f1, IsChain d0 d1 f0 f1 ∧
          (∀ z : LinearMap.ker d0, ∃ h : f0 z ∈ LinearMap.ker d0,
            (Submodule.Quotient.mk ⟨f0 z, h⟩ : H d0 d1) = p0 (Submodule.Quotient.mk z)) ∧
          (∀ z : LinearMap.ker d1, ∃ h : f1 z ∈ LinearMap.ker d1,
            (Submodule.Quotient.mk ⟨f1 z, h⟩ : H d1 d0) = p1 (Submodule.Quotient.mk z))) ∧
      (∀ f0 f1 g0 g1, IsChain d0 d1 f0 f1 → IsChain d0 d1 g0 g1 →
        ZeroH d0 d1 f0 f1 → ZeroH d0 d1 g0 g1 → Null d0 d1 (g0 ∘ₗ f0) (g1 ∘ₗ f1)) ∧
      (∀ f0 f1, IsChain d0 d1 f0 f1 →
        (∀ z, d0 z = 0 → f0 z ∈ LinearMap.range d1 → z ∈ LinearMap.range d1) →
        (∀ w, d0 w = 0 → ∃ z, d0 z = 0 ∧ f0 z - w ∈ LinearMap.range d1) →
        (∀ z, d1 z = 0 → f1 z ∈ LinearMap.range d0 → z ∈ LinearMap.range d0) →
        (∀ w, d1 w = 0 → ∃ z, d1 z = 0 ∧ f1 z - w ∈ LinearMap.range d0) →
        ∃ g0 g1, IsChain d0 d1 g0 g1 ∧
          Null d0 d1 (f0 ∘ₗ g0 - LinearMap.id) (f1 ∘ₗ g1 - LinearMap.id) ∧
          Null d0 d1 (g0 ∘ₗ f0 - LinearMap.id) (g1 ∘ₗ f1 - LinearMap.id))) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ d0 d1 : ℤ →ₗ[ℤ] ℤ, d0 = 0 → d1 = (n : ℤ) • LinearMap.id →
      Nonempty (H d0 d1 ≃+ ZMod n) ∧ Subsingleton (H d1 d0) ∧
      (∀ f0 f1 : ℤ →ₗ[ℤ] ℤ, IsChain d0 d1 f0 f1 ↔ f0 = f1) ∧
      (∀ f : ℤ →ₗ[ℤ] ℤ, Null d0 d1 f f ↔ (n : ℤ) ∣ f 1) ∧
      (∀ g0 g1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 ↔ g0 = 0) ∧
      (∀ g1 : ℤ →ₗ[ℤ] ℤ, OddNull d0 d1 0 g1 ↔ (n : ℤ) ∣ g1 1) ∧
      (∀ g0 g1 k0 k1 : ℤ →ₗ[ℤ] ℤ, OddChain d0 d1 g0 g1 → OddChain d0 d1 k0 k1 →
        g1 ∘ₗ k0 = 0 ∧ g0 ∘ₗ k1 = 0)) := by
  sorry

end OMA.S_mo_263984
