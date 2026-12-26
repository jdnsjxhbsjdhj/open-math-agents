import Mathlib

/-!
# Commutative Tachikawa conjecture for dualizing complexes

Source: https://arxiv.org/abs/math/0208172
(Luchezar L. Avramov, Ragnar-Olaf Buchweitz, and Liana M. Şega, Extensions of a dualizing
complex by its ring: commutative versions of a conjecture of Tachikawa, J. Pure Appl. Algebra
201 (2005), 218-239)
Credit: @TurtlesMaster1

Let `(R, 𝔪, k)` be a commutative Noetherian local ring admitting a dualizing complex `D^R` in the
bounded derived category `D(R) = DerivedCategory (ModuleCat R)` (cohomological grading, where
homological degree `i` corresponds to cohomological degree `-i`).

A complex `D ∈ D(R)` is a dualizing complex if:
1. `D` has bounded, finitely generated cohomology modules `H^i(D)`,
2. `D` has finite injective dimension (`∃ N, ∀ M, ∀ i > N, Hom_{D(R)}(M[0], D[i]) = 0`), and
3. the canonical map `R → RHom_R(D, D)` is a quasi-isomorphism, equivalently
   `Hom_{D(R)}(D, D[n]) = 0` for all `n ≠ 0` and `r ↦ r • 𝟙 D` is a bijection `R ≃ End_{D(R)}(D)`.

In cohomological grading, the Avramov-Buchweitz-Şega normalization (lowest nonvanishing homology
in degree `0`, equivalently `Ext^i_R(k, D^R) = 0` for `i < depth R` and
`Ext^{depth R}_R(k, D^R) ≅ k`) is precisely `H^0(D^R) ≠ 0` and `H^i(D^R) = 0` for all `i > 0`.

The commutative Tachikawa conjecture asserts that if `Ext^n_R(D^R, R) = Hom_{D(R)}(D^R, R[n]) = 0`
for every `n > 0`, then `R` is Gorenstein, i.e., `R` has finite injective dimension as an
`R`-module.
-/

namespace OMA.S_commutative_tachikawa_dualizing_conjecture

open CategoryTheory

noncomputable local instance instHasDC (R : Type) [CommRing R] :
    HasDerivedCategory (ModuleCat.{0} R) :=
  HasDerivedCategory.standard (ModuleCat.{0} R)

/-- Embed an `R`-module `M` in degree `0` of `DerivedCategory (ModuleCat R)`. -/
noncomputable def modObj (R : Type) [CommRing R] (M : ModuleCat.{0} R) :
    DerivedCategory (ModuleCat.{0} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} R) 0).obj M

/-- The ring `R` viewed as a complex concentrated in degree `0` of `D(R)`. -/
noncomputable def ringObj (R : Type) [CommRing R] : DerivedCategory (ModuleCat.{0} R) :=
  modObj R (ModuleCat.of R R)

/-- `D ∈ D(R)` has finite injective dimension: `Ext^i_R(M, D) = Hom_{D(R)}(M[0], D[i]) = 0` for
all `R`-modules `M` and all sufficiently large `i`. -/
def HasFiniteInjDim (R : Type) [CommRing R] (D : DerivedCategory (ModuleCat.{0} R)) : Prop :=
  ∃ N : ℤ, ∀ (M : ModuleCat.{0} R) (i : ℤ), N < i → Subsingleton (modObj R M ⟶ D⟦i⟧)

/-- `D ∈ D(R)` is a dualizing complex over the commutative Noetherian local ring `R`. -/
def IsDualizingComplex (R : Type) [CommRing R] (D : DerivedCategory (ModuleCat.{0} R)) : Prop :=
  (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) →
    Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj D)) ∧
  (∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj D)) ∧
  HasFiniteInjDim R D ∧
  (∀ n : ℤ, n ≠ 0 → Subsingleton (D ⟶ D⟦n⟧)) ∧
  Function.Bijective (fun r : R => (r • 𝟙 D : D ⟶ D))

/-- Avramov-Buchweitz-Şega normalization in cohomological grading: `H^0(D) ≠ 0` and `H^i(D) = 0`
for all `i > 0` (equivalently lowest nonvanishing homology in degree `0`). -/
def IsABSNormalized (R : Type) [CommRing R] (D : DerivedCategory (ModuleCat.{0} R)) : Prop :=
  Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) 0).obj D) ∧
  ∀ i : ℤ, 0 < i → Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj D)

/-- Commutative Tachikawa conjecture (Avramov, Buchweitz, and Şega, 2002): if `D` is an
ABS-normalized dualizing complex of a commutative Noetherian local ring `R` with
`Ext^n_R(D, R) = 0` for all `n > 0`, then `R` is Gorenstein (has finite injective dimension). -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
      ∀ D : DerivedCategory (ModuleCat.{0} R),
        IsDualizingComplex R D →
        IsABSNormalized R D →
        (∀ n : ℤ, 0 < n → Subsingleton (D ⟶ (ringObj R)⟦n⟧)) →
        HasFiniteInjDim R (ringObj R) := by
  sorry

end OMA.S_commutative_tachikawa_dualizing_conjecture
