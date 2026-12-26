import Mathlib

/-!
# Duality of the generic Hitchin fibres for SL(n) and PGL(n) over a framed Riemann surface, on the level of lattices

Source: https://mathoverflow.net/questions/269640

The question asks for progress on the SYZ conjecture and for results on the Hausel-Thaddeus interpretation in the context of
a framed Riemann surface (Σ, D). The interpretation says that the SL(n) and PGL(n) Hitchin systems are fibred over the same
base by dual tori. `main` proves this duality for the generic fibres as real tori, with the marked points D as input.

A generic point of the base gives a spectral curve Σ' → Σ of degree n. Let L and L' be the first homology lattices of Σ and
Σ' with their unimodular intersection forms, `push` and `pull` the push-forward and the pull-back (transfer) of cycles.
The SL(n) fibre is the Prym variety, the torus whose homology lattice is `Prym`, the kernel of `push`. As a real torus it is
the group of homomorphisms from the dual lattice to ℝ/ℤ. The dual torus of SYZ, the space of flat U(1) connections on the
fibre, is the group of homomorphisms from `Prym` to ℝ/ℤ.

`main` states: (1) if the spectral cover is totally ramified over a point of D, which means that the loop c around the point
permutes the sheets transitively, then `push` is surjective; (2) if `push` is surjective, then the polarization of the Prym
lattice is injective with cokernel L/nL, and the induced map from the SL(n) fibre to its dual is surjective with kernel the
group of characters of L of order dividing n, that is H^1(Σ, ℤ/n). So the dual torus is the quotient of the SL(n) fibre by
this group, which is the PGL(n) fibre.
-/

namespace OMA.S_mo_269640

/-- The homology lattices of a cover of degree `n`, with unimodular pairings, push-forward and pull-back. -/
structure SpectralCover (n : ℕ) (L L' : Type) [AddCommGroup L] [AddCommGroup L'] where
  /-- intersection form of the base curve -/
  form : L →ₗ[ℤ] L →ₗ[ℤ] ℤ
  /-- intersection form of the spectral curve -/
  form' : L' →ₗ[ℤ] L' →ₗ[ℤ] ℤ
  unimodular : Function.Bijective form
  unimodular' : Function.Bijective form'
  push : L' →ₗ[ℤ] L
  pull : L →ₗ[ℤ] L'
  adjoint : ∀ x y, form' (pull x) y = form x (push y)
  push_pull : ∀ x, push (pull x) = (n : ℤ) • x

variable {n : ℕ} {L L' : Type} [AddCommGroup L] [AddCommGroup L']

/-- The homology lattice of the Prym variety. -/
def SpectralCover.Prym (S : SpectralCover n L L') : Submodule ℤ L' := LinearMap.ker S.push

/-- The polarization of the Prym lattice, the restriction of the intersection form. -/
def SpectralCover.polarization (S : SpectralCover n L L') : S.Prym →ₗ[ℤ] (S.Prym →ₗ[ℤ] ℤ) :=
  (LinearMap.lcomp ℤ ℤ S.Prym.subtype) ∘ₗ S.form' ∘ₗ S.Prym.subtype

/-- The generic `SL(n)` fibre as a real torus, with homology lattice `Prym`. -/
abbrev SpectralCover.SLFibre (S : SpectralCover n L L') : Type := (S.Prym →ₗ[ℤ] ℤ) →+ UnitAddCircle

/-- The dual torus: flat `U(1)` connections on the `SL(n)` fibre. -/
abbrev SpectralCover.DualFibre (S : SpectralCover n L L') : Type := S.Prym →+ UnitAddCircle

/-- The map from the `SL(n)` fibre to its dual given by the polarization. -/
def SpectralCover.toDual (S : SpectralCover n L L') : S.SLFibre →+ S.DualFibre where
  toFun χ := χ.comp S.polarization.toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

theorem main : ∀ (n : ℕ), 0 < n → ∀ (L L' : Type) [AddCommGroup L] [AddCommGroup L'] [Module.Free ℤ L]
    [Module.Finite ℤ L] (S : SpectralCover n L L'),
    (∀ (F : Type) [Group F] (H : Subgroup F) (a : H →* Multiplicative L') (b : F →* Multiplicative L) (c : F),
      Function.Surjective b → (∀ h : H, S.push (a h).toAdd = (b h).toAdd) → b c = 1 →
      (∀ g : F, ∃ k : ℤ, c ^ k * g ∈ H) → Function.Surjective S.push) ∧
    (Function.Surjective S.push →
      Function.Injective S.polarization ∧
      Nonempty (((S.Prym →ₗ[ℤ] ℤ) ⧸ LinearMap.range S.polarization) ≃ₗ[ℤ]
        (L ⧸ LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L)))) ∧
      Function.Surjective S.toDual ∧
      Nonempty (S.toDual.ker ≃+ (nsmulAddMonoidHom n : (L →+ UnitAddCircle) →+ (L →+ UnitAddCircle)).ker)) := by
  sorry

end OMA.S_mo_269640
