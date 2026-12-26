import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic

open CategoryTheory
open scoped TensorProduct

/-!
# MathOverflow 124209: Regular subscheme of a projective limit of schemes

Source: https://mathoverflow.net/questions/124209

Let `S` be the projective (cofiltered) limit of a system of schemes `S_i`, where `S` and all
`S_i` are separated, regular, excellent, and of finite Krull dimension, in the
equicharacteristic setting with affine and dominant connecting morphisms. Given a closed
regular subscheme `Z` of `S` (which descends to a closed subscheme `Z_i` of some `S_i` by
EGA IV.3, Theorem 8.8.2, for quasi-compact `S_i`), this asks whether `Z_i` can always be
chosen to be regular.
-/

namespace OMA.S_mo_124209

/-- A commutative ring `R` is catenary (EGA IV.1, 5.6.1; Stacks Tag 0070) if for every pair of
prime ideals `p ≤ q` of `R` there is a natural number `n` bounding the length of every strictly
increasing chain of prime ideals from `p` to `q` and equal to the length of every saturated
strictly increasing chain of prime ideals from `p` to `q`. -/
def IsCatenaryRing (R : Type*) [CommRing R] : Prop :=
  ∀ p q : PrimeSpectrum R, p.asIdeal ≤ q.asIdeal →
    ∃ n : ℕ,
      (∀ (m : ℕ) (c : Fin (m + 1) → PrimeSpectrum R),
        c 0 = p → c (Fin.last m) = q →
        (∀ k : Fin m, (c k.castSucc).asIdeal < (c k.succ).asIdeal) → m ≤ n) ∧
      (∀ (m : ℕ) (c : Fin (m + 1) → PrimeSpectrum R),
        c 0 = p → c (Fin.last m) = q →
        (∀ k : Fin m, (c k.castSucc).asIdeal < (c k.succ).asIdeal) →
        (∀ k : Fin m, ¬ ∃ r : PrimeSpectrum R,
          (c k.castSucc).asIdeal < r.asIdeal ∧ r.asIdeal < (c k.succ).asIdeal) →
        m = n)

/-- A commutative ring `R` is universally catenary (EGA IV.1, 5.6.2) if every finitely
generated `R`-algebra is catenary. -/
def IsUniversallyCatenaryRing (R : Type) [CommRing R] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsCatenaryRing A

/-- An algebra `A` over a field `K` is geometrically regular (EGA IV.2, 6.7.1; Stacks Tag 0382)
if `L ⊗[K] A` is a regular Noetherian ring for every finite field extension `L` of `K`. -/
def IsGeometricallyRegularOver (K : Type) [Field K]
    (A : Type) [CommRing A] [Algebra K A] : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L], Module.Finite K L → IsRegularRing (L ⊗[K] A)

/-- An `R`-algebra `S` defines a regular ring homomorphism `R → S` (EGA IV.2, 6.8.1;
Stacks Tag 07R6) if `S` is flat over `R` and all formal/prime fibers `κ(p) ⊗[R] S` are
geometrically regular over `κ(p)`. -/
def IsRegularAlgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  Module.Flat R S ∧
    ∀ (p : Ideal R) [p.IsPrime],
      IsGeometricallyRegularOver p.ResidueField (p.ResidueField ⊗[R] S)

/-- A commutative ring `R` is a G-ring (EGA IV.2, 7.3.13; Stacks Tag 07P2) if it is Noetherian
and for every prime ideal `p` of `R` the canonical map from `R_p` to its maximal-ideal-adic
completion is a regular ring homomorphism. -/
def IsGRing (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsPrime],
      IsRegularAlgebra (Localization.AtPrime p)
        (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p))

/-- The regular locus of `Spec R`, consisting of all prime ideals `p` at which `R_p` is a
regular local ring. -/
def RegularLocus (R : Type) [CommRing R] : Set (PrimeSpectrum R) :=
  {p | IsRegularLocalRing (Localization.AtPrime p.asIdeal)}

/-- A commutative ring `R` is J-2 (Matsumura, Section 32; Stacks Tag 07P7) if every finitely
generated `R`-algebra has Zariski-open regular locus. -/
def IsJ2Ring (R : Type) [CommRing R] : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A], Algebra.FiniteType R A → IsOpen (RegularLocus A)

/-- A commutative ring `R` is excellent (EGA IV.2, 7.8.2; Stacks Tag 07QS) if it is Noetherian,
universally catenary, a G-ring, and J-2. -/
def IsExcellentRing (R : Type) [CommRing R] : Prop :=
  IsNoetherianRing R ∧ IsUniversallyCatenaryRing R ∧ IsGRing R ∧ IsJ2Ring R

/-- A scheme `X` is regular (EGA IV.2, 5.8.1; Stacks Tag 01OF) if it is locally Noetherian and
every stalk of its structure sheaf is a regular local ring. -/
def IsRegularScheme (X : AlgebraicGeometry.Scheme.{0}) : Prop :=
  AlgebraicGeometry.IsLocallyNoetherian X ∧
    ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A scheme `X` is excellent (EGA IV.2, 7.8.5) if it is locally Noetherian and admits a
covering by affine open subsets whose coordinate rings are excellent. -/
def IsExcellentScheme (X : AlgebraicGeometry.Scheme.{0}) : Prop :=
  AlgebraicGeometry.IsLocallyNoetherian X ∧
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      AlgebraicGeometry.IsAffineOpen U ∧ IsExcellentRing (X.presheaf.obj (Opposite.op U))

/-- Whether, for every cofiltered projective system of quasi-compact separated regular excellent
finite-Krull-dimensional equicharacteristic schemes `S_i` with affine dominant transition
morphisms whose limit `S` is also quasi-compact separated regular excellent of finite Krull
dimension, every closed regular subscheme `Z` of `S` is the pullback of a closed regular
subscheme `Z_i` of some `S_i`. -/
theorem main :
    ∀ (I : Type) [CategoryTheory.SmallCategory I] [CategoryTheory.IsCofiltered I]
      (D : I ⥤ AlgebraicGeometry.Scheme.{0})
      (c : CategoryTheory.Limits.Cone D),
      Nonempty (CategoryTheory.Limits.IsLimit c) →
      (AlgebraicGeometry.Scheme.IsSeparated c.pt ∧ CompactSpace c.pt ∧
        IsRegularScheme c.pt ∧ IsExcellentScheme c.pt ∧ topologicalKrullDim c.pt < ⊤) →
      (∀ i : I, AlgebraicGeometry.Scheme.IsSeparated (D.obj i) ∧ CompactSpace (D.obj i) ∧
        IsRegularScheme (D.obj i) ∧ IsExcellentScheme (D.obj i) ∧
        topologicalKrullDim (D.obj i) < ⊤) →
      (∃ K : CommRingCat.{0}, IsField (K : Type) ∧
        Nonempty (D ⟶ (Functor.const I).obj (AlgebraicGeometry.Spec K))) →
      (∀ ⦃i j : I⦄ (f : i ⟶ j),
        AlgebraicGeometry.IsAffineHom (D.map f) ∧
          AlgebraicGeometry.IsDominant (D.map f)) →
      ∀ (Z : AlgebraicGeometry.Scheme.{0}) (ι : Z ⟶ c.pt),
        AlgebraicGeometry.IsClosedImmersion ι →
        IsRegularScheme Z →
        ∃ (i : I) (Zi : AlgebraicGeometry.Scheme.{0}) (ιi : Zi ⟶ D.obj i) (p : Z ⟶ Zi),
          AlgebraicGeometry.IsClosedImmersion ιi ∧
            IsRegularScheme Zi ∧
            CategoryTheory.IsPullback p ι ιi (c.π.app i) := by
  sorry

end OMA.S_mo_124209
