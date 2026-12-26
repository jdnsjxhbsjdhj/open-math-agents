import Mathlib

namespace OMA.S_mo_249992

open scoped TensorProduct

/- Pull back a locally constant function along the map on spectra induced by a ring map. -/
noncomputable def pb {R S M : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c : LocallyConstant (PrimeSpectrum R) M) : LocallyConstant (PrimeSpectrum S) M :=
  ⟨fun x => c (PrimeSpectrum.comap f x),
    c.isLocallyConstant.comp_continuous (PrimeSpectrum.continuous_comap f)⟩

section
variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A]

/- The three projections of the triple fibre product of Spec A over Spec K. -/
noncomputable def p12 : A ⊗[K] A →+* A ⊗[K] (A ⊗[K] A) :=
  (Algebra.TensorProduct.map (AlgHom.id K A)
    (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A)).toRingHom

noncomputable def p13 : A ⊗[K] A →+* A ⊗[K] (A ⊗[K] A) :=
  (Algebra.TensorProduct.map (AlgHom.id K A)
    (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A)).toRingHom

noncomputable def p23 : A ⊗[K] A →+* A ⊗[K] (A ⊗[K] A) :=
  (Algebra.TensorProduct.includeRight : A ⊗[K] A →ₐ[K] A ⊗[K] (A ⊗[K] A)).toRingHom

/- Cech 1-cocycles of the cover Spec A of Spec K with constant coefficients M. -/
def IsCocycle {M : Type} [AddCommGroup M] (c : LocallyConstant (PrimeSpectrum (A ⊗[K] A)) M) : Prop :=
  pb (p12 K A) c + pb (p23 K A) c = pb (p13 K A) c

def IsCoboundary {M : Type} [AddCommGroup M] (c : LocallyConstant (PrimeSpectrum (A ⊗[K] A)) M) : Prop :=
  ∃ b : LocallyConstant (PrimeSpectrum A) M,
    c = pb (Algebra.TensorProduct.includeRight : A →ₐ[K] A ⊗[K] A).toRingHom b
      - pb (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] A).toRingHom b
end

theorem main :
    (∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (_s : A →ₐ[K] K)
        (M : Type) [AddCommGroup M] (c : LocallyConstant (PrimeSpectrum (A ⊗[K] A)) M),
        IsCocycle K A c → IsCoboundary K A c) ∧
    (∀ (K L : Type) [Field K] [Field L] [Finite K] [Algebra K L] [FiniteDimensional K L],
        1 < Module.finrank K L →
        IsEmpty (L →ₐ[K] K) ∧
        ∃ c : LocallyConstant (PrimeSpectrum (L ⊗[K] L)) (ZMod (Module.finrank K L)),
          IsCocycle K L c ∧ ¬ IsCoboundary K L c) ∧
    (∀ (p l : ℕ) [Fact p.Prime], l ≠ 0 → Module.finrank (ZMod p) (GaloisField p l) = l) := by
  sorry

end OMA.S_mo_249992
