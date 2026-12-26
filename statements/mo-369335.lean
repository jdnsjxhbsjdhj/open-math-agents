import Mathlib

/-!
# Openness, irreducible components and tangent spaces for Hilbert schemes

Source: https://mathoverflow.net/questions/369335
Credit: @Kay0k1

The post asks how one justifies that certain loci in a Hilbert scheme are open, that they are dense in an
irreducible component, that such a component is irreducible, and that the locus is non-singular. One of
its examples is the locus of 8-tuples of distinct points in `ℙ⁴`, in a component of dimension 32.

The theorem collects the general steps and carries out the tangent space computation in this example.
1. If a family over an irreducible base `P` maps to `H` with open image, then the closure of the image is an
   irreducible component, and it is the only component meeting the image.
2. If `p : E → B` is a open surjection onto an irreducible space with irreducible fibres,
   then `E` is irreducible. This applies to a plane cubic together with a point.
3. For a finite and finitely presented algebra over `A`, that is, a family of finite schemes, the points
   of `Spec A` over which the family is étale form an open set.
4. For `n` distinct rational points in affine `d`-space over a field with ideal `I` in the polynomial ring
   `S`, the tangent space `Hom_S(I, S / I)` of the Hilbert scheme has dimension `n * d`. For 8 points in
   dimension 4 this is 32.
-/

namespace OMA.S_mo_369335

open MvPolynomial

/-- The ideal of a finite family of points in affine space. -/
noncomputable def pointsIdeal {n d : ℕ} {k : Type} [Field k] (a : Fin n → Fin d → k) :
    Ideal (MvPolynomial (Fin d) k) :=
  ⨅ i, RingHom.ker (eval (a i))

/-- The tangent space `Hom_S(I, S / I)` of the Hilbert scheme at the subscheme with ideal `I`. -/
abbrev Tangent {d : ℕ} {k : Type} [Field k] (I : Ideal (MvPolynomial (Fin d) k)) : Type :=
  I →ₗ[MvPolynomial (Fin d) k] (MvPolynomial (Fin d) k ⧸ I)

theorem main : (∀ (P H : Type) [TopologicalSpace P] [TopologicalSpace H] [IrreducibleSpace P]
      (f : P → H), Continuous f → IsOpen (Set.range f) →
      closure (Set.range f) ∈ irreducibleComponents H ∧
      ∀ Z ∈ irreducibleComponents H, (Z ∩ Set.range f).Nonempty → Z = closure (Set.range f)) ∧
    (∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] [IrreducibleSpace B] (p : E → B),
      IsOpenMap p → Function.Surjective p → (∀ b, IsIrreducible (p ⁻¹' {b})) →
      IrreducibleSpace E) ∧
    (∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Module.Finite A R]
      [Algebra.FinitePresentation A R],
      IsOpen {x : PrimeSpectrum A | ∀ y : PrimeSpectrum R,
        PrimeSpectrum.comap (algebraMap A R) y = x → y ∈ Algebra.etaleLocus A R}) ∧
    (∀ (k : Type) [Field k] (n d : ℕ) (a : Fin n → Fin d → k), Function.Injective a →
      Module.finrank k (Tangent (pointsIdeal a)) = n * d) ∧
    ∀ (k : Type) [Field k] (a : Fin 8 → Fin 4 → k), Function.Injective a →
      Module.finrank k (Tangent (pointsIdeal a)) = 32 := by
  sorry

end OMA.S_mo_369335
