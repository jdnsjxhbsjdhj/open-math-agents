import Mathlib

/-!
# When does relative Ext commute with base change?

Source: https://mathoverflow.net/questions/505947

For a proper morphism to Y and sheaves flat over Y, the relative Ext sheaves are locally the
cohomology of a complex of finite free modules on Y whose fibre at y computes Ext on the fibre.
The post asks whether constancy of the fibre dimension over an integral base gives base change.

The statement answers this for the complex, at a local ring R of an integral base: if the middle
cohomology has the same dimension at the closed point and at the generic point, then it is free of
that rank and commutes with every base change A over R. No noetherian hypothesis is used.
-/

open TensorProduct

namespace OMA.S_mo_505947

/-- Middle cohomology of a pair of linear maps. -/
abbrev Coh {R U V W : Type} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (d : U →ₗ[R] V) (e : V →ₗ[R] W) : Type :=
  ↥(LinearMap.ker e) ⧸ Submodule.comap (LinearMap.ker e).subtype (LinearMap.range d)

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (a b c : ℕ)
    (d : (Fin a → R) →ₗ[R] (Fin b → R)) (e : (Fin b → R) →ₗ[R] (Fin c → R))
    (hed : e ∘ₗ d = 0)
    (hconst : Module.finrank (IsLocalRing.ResidueField R)
        (Coh (d.baseChange (IsLocalRing.ResidueField R))
          (e.baseChange (IsLocalRing.ResidueField R))) =
      Module.finrank (FractionRing R)
        (Coh (d.baseChange (FractionRing R)) (e.baseChange (FractionRing R)))),
    Module.Free R (Coh d e) ∧
    Module.finrank R (Coh d e) = Module.finrank (IsLocalRing.ResidueField R)
      (Coh (d.baseChange (IsLocalRing.ResidueField R))
        (e.baseChange (IsLocalRing.ResidueField R))) ∧
    ∀ (A : Type) [CommRing A] [Algebra R A],
      ∃ φ : A ⊗[R] Coh d e ≃ₗ[A] Coh (d.baseChange A) (e.baseChange A),
        ∀ (z : LinearMap.ker e) (h : (1 : A) ⊗ₜ[R] (z : Fin b → R) ∈ LinearMap.ker (e.baseChange A)),
          φ (1 ⊗ₜ Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨(1 : A) ⊗ₜ (z : Fin b → R), h⟩ := by
  sorry

end OMA.S_mo_505947
