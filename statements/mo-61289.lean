import Mathlib

/- Cohomological flatness in degree 0 over an Artinian type local ring, proved with idempotent lifting and no coherent cohomology. A is a local ring with nilpotent maximal ideal and residue field K. The global functions of a flat A scheme with a finite affine cover form the equalizer H of two maps r and s of flat A algebras R and S, where R is the product of the rings of the cover and S the product of the rings of the overlaps. Assume that the global functions of the special fibre are spanned over K by idempotents, as happens for a proper reduced special fibre over an algebraically closed residue field. Then H is flat over A, and for every A module M the natural map from M tensor H to the kernel of the difference of r and s on M tensor R is bijective. So formation of global functions commutes with every base change. The reduction from a general noetherian base to this local case is not part of the statement. -/
namespace OMA.S_mo_61289

open TensorProduct IsLocalRing

universe u

theorem main :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A],
      IsNilpotent (maximalIdeal A) →
    ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
      [Module.Flat A R] [Module.Flat A S] (r s : R →ₐ[A] S),
      (∀ x : ResidueField A ⊗[A] R,
        Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) r x =
          Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) s x →
        x ∈ Submodule.span (ResidueField A)
          {e : ResidueField A ⊗[A] R | IsIdempotentElem e ∧
            Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) r e =
              Algebra.TensorProduct.map (AlgHom.id A (ResidueField A)) s e}) →
    Module.Flat A (LinearMap.ker (r.toLinearMap - s.toLinearMap)) ∧
    ∀ (M : Type u) [AddCommGroup M] [Module A M],
      Function.Injective
        (LinearMap.lTensor M (LinearMap.ker (r.toLinearMap - s.toLinearMap)).subtype) ∧
      LinearMap.range
          (LinearMap.lTensor M (LinearMap.ker (r.toLinearMap - s.toLinearMap)).subtype) =
        LinearMap.ker (LinearMap.lTensor M (r.toLinearMap - s.toLinearMap)) := by
  sorry

end OMA.S_mo_61289
