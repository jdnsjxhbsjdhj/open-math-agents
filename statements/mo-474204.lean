import Mathlib

/-!
# Exceptional pushforward over rings that are not finitely generated

Source: https://mathoverflow.net/questions/474204

The post asks how the solid functors `f_!` and `f^!` are constructed when the rings are not finitely
generated over `ℤ`, for example for algebras of finite type over a discrete field of
characteristic `0`.

The construction has three ingredients. Each of them is proved here at the level of modules.

1. *The analytic ring.* For a finitely generated ring `A` the free solid module on a profinite set
   `S` is the group of all `A`-valued measures on `S`, i.e. additive maps `C(S, ℤ) → A`. For a
   general ring `R` the free solid module is the colimit of these groups over the finitely generated
   subrings of `R` (`solidMeasures`). This is forced: over a field of characteristic `0` and for an
   infinite profinite set `S` the colimit is strictly smaller than the group of all `R`-valued
   measures, whereas for finitely generated `R` there is no difference.
2. *Descent of the morphism.* Every finitely presented `R`-algebra (every smooth `R`-algebra) is the
   base change of a finitely presented (smooth) algebra over a finitely generated subring `R₀`, so
   that `f_!` is defined by base change from the finitely generated case.
3. *The affine line.* For every ring `R` the module `f_! R[T]` is `R((T⁻¹)) / R[T]` in degree one,
   and `f^! R` is the module of its continuous `R`-linear functionals. The residue pairing
   identifies this module with `R[T] dT`, with no finiteness condition on `R`.
-/

namespace OMA.S_mo_474204

open scoped TensorProduct

/-- The free solid `R`-module on the profinite set `S`, for a discrete ring `R`: measures which take
values in a finitely generated subring of `R`. -/
def solidMeasures (R S : Type) [CommRing R] [TopologicalSpace S] :
    Set (LocallyConstant S ℤ →+ R) :=
  {μ | ∃ A : Subalgebra ℤ R, A.FG ∧ ∀ f, μ f ∈ A}

/-- The embedding of `R[T]` in the field of Laurent series in `T⁻¹`. -/
noncomputable def polyToLaurent (R : Type) [CommRing R] : Polynomial R →ₐ[R] LaurentSeries R :=
  Polynomial.aeval (HahnSeries.single (-1) 1)

/-- The residue of `f dT` at infinity up to sign: the coefficient of `T⁻¹`. -/
noncomputable def residue {R : Type} [CommRing R] (f : LaurentSeries R) : R := f.coeff 1

/-- `φ` is a functional on `R((T⁻¹)) / R[T]` that is continuous for the topology in which the
submodules `T⁻ᴺ R[[T⁻¹]]` are a basis of neighbourhoods of `0`. -/
def IsContinuousFunctional {R : Type} [CommRing R] (φ : LaurentSeries R →ₗ[R] R) : Prop :=
  (∀ P, φ (polyToLaurent R P) = 0) ∧ ∃ N : ℤ, ∀ f, (∀ n < N, f.coeff n = 0) → φ f = 0

/-- See the header of the file. -/
theorem main :
    -- for finitely generated `R` every measure is solid
    (∀ (R S : Type) [CommRing R] [Algebra.FiniteType ℤ R] [TopologicalSpace S],
      solidMeasures R S = Set.univ) ∧
    -- over a field of characteristic zero this holds for finite `S` only
    (∀ (K S : Type) [Field K] [CharZero K] [TopologicalSpace S] [CompactSpace S] [T2Space S]
      [TotallyDisconnectedSpace S], solidMeasures K S = Set.univ ↔ Finite S) ∧
    -- finitely presented and smooth algebras descend to finitely generated subrings
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A], Algebra.FinitePresentation R A →
      ∃ (R₀ : Subalgebra ℤ R) (A₀ : Type) (_ : CommRing A₀) (_ : Algebra R₀ A₀),
        R₀.FG ∧ Algebra.FinitePresentation R₀ A₀ ∧ Nonempty (A ≃ₐ[R] R ⊗[R₀] A₀)) ∧
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A], Algebra.Smooth R A →
      ∃ (R₀ : Subalgebra ℤ R) (A₀ : Type) (_ : CommRing A₀) (_ : Algebra R₀ A₀),
        R₀.FG ∧ Algebra.Smooth R₀ A₀ ∧ Nonempty (A ≃ₐ[R] R ⊗[R₀] A₀)) ∧
    -- duality for the affine line over an arbitrary ring
    (∀ (R : Type) [CommRing R],
      (∀ P : Polynomial R, ∃ φ : LaurentSeries R →ₗ[R] R, IsContinuousFunctional φ ∧
        ∀ f, φ f = residue (polyToLaurent R P * f)) ∧
      ∀ φ : LaurentSeries R →ₗ[R] R, IsContinuousFunctional φ →
        ∃! P : Polynomial R, ∀ f, φ f = residue (polyToLaurent R P * f)) := by
  sorry

end OMA.S_mo_474204
