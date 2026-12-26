import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rational representatives of sigma-conjugacy classes

Source: https://mathoverflow.net/questions/346697

Let `G` be a connected reductive group over a non-archimedean local field `K`. Let `L = K̂^{nr}`
be the completion of the maximal unramified extension of `K`, and let `σ` denote the Frobenius
automorphism of `L / K`. Two elements `b, b' ∈ G(L)` are `σ`-conjugate if
`b' = g⁻¹ * b * σ(g)` for some `g ∈ G(L)`.

Questions from MathOverflow 346697:
1. Does every `σ`-conjugacy class in `G(L)` have a representative in `G(K)`?
2. Does the answer become yes when restricting to:
   (a) basic `σ`-conjugacy classes (in the sense of Kottwitz, 1985),
   (b) unramified `G` (quasi-split over `K` and split over `L`), or
   (c) both basic `σ`-conjugacy classes and unramified `G`?

`theorem main` asserts the disjunction `Question1 ∨ Question2a ∨ Question2b ∨ Question2c`, so a
disproof refutes all four questions simultaneously.
-/

namespace OMA.S_mo_346697

/-- Apply a ring homomorphism entrywise to `GL_m`. -/
def mapGL {m : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup (Fin m) R →* Matrix.GeneralLinearGroup (Fin m) S :=
  Units.map f.mapMatrix.toMonoidHom

/-- The `n`-th iterate of a ring automorphism `σ`. -/
def frobIter {L : Type} [CommRing L] (σ : L ≃+* L) : ℕ → (L ≃+* L)
  | 0 => RingEquiv.refl L
  | n + 1 => (frobIter σ n).trans σ

/-- The twisted Frobenius norm `b * σ(b) * ... * σ^{s-1}(b)` in `GL_m(L)`. -/
def sigmaNorm {m : ℕ} {L : Type} [CommRing L] (σ : L ≃+* L)
    (b : Matrix.GeneralLinearGroup (Fin m) L) : ℕ → Matrix.GeneralLinearGroup (Fin m) L
  | 0 => 1
  | n + 1 => sigmaNorm σ b n * mapGL (frobIter σ n).toRingHom b

/-- Defining data characterizing the completion `L = K̂^{nr}` of the maximal unramified extension
of a non-archimedean local field `K`, its ring of integers `OL`, and its Frobenius automorphism
`σ ∈ Aut_K(L)`. By standard local field theory (Serre, Local Fields, Ch. II-III), `(L, OL, σ)`
is uniquely determined up to unique `K`-isomorphism by these properties. -/
structure UnramifiedCompletion (K OK L OL : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)] where
  /-- A uniformizer of `OK`. -/
  π : OK
  /-- `π` is irreducible in `OK`. -/
  π_irred : Irreducible π
  /-- `OK` identifies with the valuation ring of `K`. -/
  range_OK : ∀ y : K, (∃ x : OK, algebraMap OK K x = y) ↔ ValuativeRel.valuation K y ≤ 1
  /-- Unramifiedness: `π` remains a uniformizer of `OL`. -/
  unramified : Irreducible (algebraMap OK OL π)
  /-- The residue field of `OL` is algebraic over the residue field of `OK`. -/
  res_algebraic : ∀ r : IsLocalRing.ResidueField OL,
    ∃ p : Polynomial (IsLocalRing.ResidueField OK), p ≠ 0 ∧
      Polynomial.eval₂ (IsLocalRing.ResidueField.map (algebraMap OK OL)) r p = 0
  /-- The Frobenius automorphism on `OL`. -/
  σO : OL ≃+* OL
  /-- The Frobenius automorphism on `L`. -/
  σ : L ≃+* L
  /-- `σ` extends `σO`. -/
  σ_extends : ∀ x : OL, σ (algebraMap OL L x) = algebraMap OL L (σO x)
  /-- `σO` fixes `OK` pointwise. -/
  σO_fixes_OK : ∀ x : OK, σO (algebraMap OK OL x) = algebraMap OK OL x
  /-- `σ` fixes `K` pointwise. -/
  σ_fixes_K : ∀ x : K, σ (algebraMap K L x) = algebraMap K L x
  /-- Exact fixed field `L^σ = K`. -/
  fixedField : ∀ x : L, σ x = x ↔ ∃ y : K, algebraMap K L y = x
  /-- `σO` lifts the `q`-power Frobenius on the residue field, where `q = |k_K|`. -/
  frob_residue : ∀ x : OL,
    IsLocalRing.residue OL (σO x) =
      (IsLocalRing.residue OL x) ^ Nat.card (IsLocalRing.ResidueField OK)

/-- The closed locus inside `GL_m(R)` cut out by a polynomial ideal `I ⊆ K[X_{ij}]`. -/
def inLocus {m : ℕ} {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
    (I : Ideal (MvPolynomial (Fin m × Fin m) K))
    (A : Matrix.GeneralLinearGroup (Fin m) R) : Prop :=
  ∀ p ∈ I, MvPolynomial.aeval (fun ij : Fin m × Fin m => A.val ij.1 ij.2) p = 0

/-- The defining ideal of the closed subscheme `G ⊆ GL_m` in `K[X_{ij}, T]` with `T = det(X)⁻¹`. -/
noncomputable def coordIdeal {m : ℕ} {K : Type} [CommRing K]
    (I : Ideal (MvPolynomial (Fin m × Fin m) K)) :
    Ideal (MvPolynomial (Option (Fin m × Fin m)) K) :=
  I.map (MvPolynomial.rename some) ⊔
    Ideal.span
      {MvPolynomial.X none *
        Matrix.det (Matrix.of fun i j => MvPolynomial.X (some (i, j))) - 1}

/-- The affine coordinate ring `K[G] = K[X_{ij}, det(X)⁻¹] / I`. -/
abbrev CoordRing {m : ℕ} {K : Type} [CommRing K]
    (I : Ideal (MvPolynomial (Fin m × Fin m) K)) : Type :=
  MvPolynomial (Option (Fin m × Fin m)) K ⧸ coordIdeal I

/-- A smooth, geometrically integral, Zariski-closed subgroup scheme of `GL_m` over `K`. -/
structure ClosedConnectedGroup (m : ℕ) (K : Type) [Field K] where
  /-- The defining ideal in `K[X_{ij}]`. -/
  definingIdeal : Ideal (MvPolynomial (Fin m × Fin m) K)
  /-- Contains the identity matrix over every `K`-algebra. -/
  one_mem : ∀ (R : Type) [CommRing R] [Algebra K R],
    inLocus definingIdeal (1 : Matrix.GeneralLinearGroup (Fin m) R)
  /-- Closed under multiplication over every `K`-algebra. -/
  mul_mem : ∀ (R : Type) [CommRing R] [Algebra K R]
    (A B : Matrix.GeneralLinearGroup (Fin m) R),
    inLocus definingIdeal A → inLocus definingIdeal B → inLocus definingIdeal (A * B)
  /-- Closed under inversion over every `K`-algebra. -/
  inv_mem : ∀ (R : Type) [CommRing R] [Algebra K R]
    (A : Matrix.GeneralLinearGroup (Fin m) R),
    inLocus definingIdeal A → inLocus definingIdeal A⁻¹
  /-- Smoothness of the affine coordinate ring `K[G]` over `K`. -/
  smooth : Algebra.Smooth K (CoordRing definingIdeal)
  /-- Geometric integrality (hence geometric connectedness and reducedness). -/
  geom_integral : ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
    IsDomain (TensorProduct K Ω (CoordRing definingIdeal))

/-- The subgroup `H(R) ≤ GL_m(R)` of `R`-points of a closed connected group `H`. -/
def pointsSubgroup {m : ℕ} {K : Type} [Field K] (H : ClosedConnectedGroup m K)
    (R : Type) [CommRing R] [Algebra K R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin m) R) where
  carrier := {A | inLocus H.definingIdeal A}
  one_mem' := H.one_mem R
  mul_mem' {a b} ha hb := H.mul_mem R a b ha hb
  inv_mem' {a} ha := H.inv_mem R a ha

/-- A connected reductive linear algebraic group over a field `K`: a smooth geometrically
integral closed subgroup `G ⊆ GL_m` (`m > 0`) with trivial geometric unipotent radical. -/
structure ConnectedReductiveGroup (K : Type) [Field K] where
  /-- Matrix embedding dimension `m`. -/
  rank : ℕ
  /-- Positivity of `rank`. -/
  rank_pos : 0 < rank
  /-- The underlying smooth geometrically integral closed subgroup of `GL_rank`. -/
  toGroup : ClosedConnectedGroup rank K
  /-- Trivial geometric unipotent radical: no nontrivial normal unipotent subgroup over `Ω`. -/
  reductive : ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (N : Subgroup (Matrix.GeneralLinearGroup (Fin rank) Ω)),
    (∀ A ∈ N, inLocus toGroup.definingIdeal A) →
    (∀ g : Matrix.GeneralLinearGroup (Fin rank) Ω, inLocus toGroup.definingIdeal g →
      ∀ A ∈ N, g * A * g⁻¹ ∈ N) →
    (∀ A ∈ N, (A.val - 1) ^ rank = 0) →
    N = ⊥

/-- Base change of an ideal in `K[X_{ij}]` along `algebraMap K L`. -/
noncomputable def baseChangeIdeal {m : ℕ} {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (I : Ideal (MvPolynomial (Fin m × Fin m) K)) :
    Ideal (MvPolynomial (Fin m × Fin m) L) :=
  I.map (MvPolynomial.map (algebraMap K L))

/-- `G` is quasi-split over `K` if it contains a Borel subgroup `B` defined over `K`
(a maximal smooth geometrically integral solvable closed subgroup). -/
def IsQuasiSplit {K : Type} [Field K] (G : ConnectedReductiveGroup K) : Prop :=
  ∃ B : ClosedConnectedGroup G.rank K,
    G.toGroup.definingIdeal ≤ B.definingIdeal ∧
    (∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω],
      Group.IsSolvable (pointsSubgroup B Ω)) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
      (H : ClosedConnectedGroup G.rank Ω),
      baseChangeIdeal G.toGroup.definingIdeal ≤ H.definingIdeal →
      H.definingIdeal ≤ baseChangeIdeal B.definingIdeal →
      Group.IsSolvable (pointsSubgroup H Ω) →
      ∀ A : Matrix.GeneralLinearGroup (Fin G.rank) Ω,
        inLocus H.definingIdeal A → inLocus B.definingIdeal A)

/-- `T` is a split algebraic torus of rank `r` over a field `L`. -/
def IsSplitTorus {m : ℕ} {L : Type} [Field L] (r : ℕ) (T : ClosedConnectedGroup m L) : Prop :=
  Nonempty (CoordRing T.definingIdeal ≃ₐ[L] AddMonoidAlgebra L (Fin r → ℤ)) ∧
  ∃ φ : ∀ (R : Type) [CommRing R] [Algebra L R],
      (Fin r → Rˣ) →* Matrix.GeneralLinearGroup (Fin m) R,
    (∀ (R : Type) [CommRing R] [Algebra L R] (t : Fin r → Rˣ),
      inLocus T.definingIdeal (φ R t)) ∧
    (∀ (R : Type) [CommRing R] [Algebra L R], Function.Injective (φ R)) ∧
    (∀ (R : Type) [CommRing R] [Algebra L R] (A : Matrix.GeneralLinearGroup (Fin m) R),
      inLocus T.definingIdeal A → ∃ t : Fin r → Rˣ, φ R t = A) ∧
    (∀ (R S : Type) [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
      (f : R →ₐ[L] S) (t : Fin r → Rˣ),
      mapGL f.toRingHom (φ R t) = φ S (fun i => Units.map f.toMonoidHom (t i)))

/-- `G` is split over `L` if `G_L` contains a maximal torus that is split over `L`. -/
def IsSplitOver {K L : Type} [Field K] [Field L] [Algebra K L]
    (G : ConnectedReductiveGroup K) : Prop :=
  ∃ (r : ℕ) (T : ClosedConnectedGroup G.rank L),
    baseChangeIdeal G.toGroup.definingIdeal ≤ T.definingIdeal ∧
    IsSplitTorus r T ∧
    (∀ (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
      (s : ℕ) (S : ClosedConnectedGroup G.rank Ω),
      baseChangeIdeal (L := Ω) (baseChangeIdeal (L := L) G.toGroup.definingIdeal) ≤
        S.definingIdeal →
      S.definingIdeal ≤ baseChangeIdeal T.definingIdeal →
      IsSplitTorus s S →
      ∀ A : Matrix.GeneralLinearGroup (Fin G.rank) Ω,
        inLocus S.definingIdeal A → inLocus T.definingIdeal A)

/-- `G` is unramified over `K` if it is quasi-split over `K` and split over `L = K̂^{nr}`. -/
def IsUnramified {K L : Type} [Field K] [Field L] [Algebra K L]
    (G : ConnectedReductiveGroup K) : Prop :=
  IsQuasiSplit G ∧ IsSplitOver (L := L) G

/-- A central cocharacter `μ : 𝔾_m → Z(G)` over `L` compatible with the Frobenius `σ`. -/
def IsCentralSigmaCochar {K L : Type} [Field K] [Field L] [Algebra K L]
    (σ : L ≃+* L) (G : ConnectedReductiveGroup K)
    (μ : ∀ (R : Type) [CommRing R] [Algebra L R],
      Rˣ →* Matrix.GeneralLinearGroup (Fin G.rank) R) : Prop :=
  (∀ (R : Type) [CommRing R] [Algebra L R] (t : Rˣ),
    inLocus (baseChangeIdeal (L := L) G.toGroup.definingIdeal) (μ R t)) ∧
  (∀ (R : Type) [CommRing R] [Algebra L R] (t : Rˣ)
    (h : Matrix.GeneralLinearGroup (Fin G.rank) R),
    inLocus (baseChangeIdeal (L := L) G.toGroup.definingIdeal) h → μ R t * h = h * μ R t) ∧
  (∀ (R S : Type) [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    (f : R →ₐ[L] S) (t : Rˣ),
    mapGL f.toRingHom (μ R t) = μ S (Units.map f.toMonoidHom t)) ∧
  (∀ t : Lˣ, mapGL σ.toRingHom (μ L t) = μ L (Units.map σ.toMonoidHom t))

/-- An element `b ∈ G(L)` is basic in the sense of Kottwitz (1985, §§4.3, 5.1) if its
`σ`-conjugacy class contains an `s`-decent representative `b'` (`s ≥ 1`, `σ^s(b') = b'`)
whose twisted norm equals `μ(π)` for a `σ`-equivariant central cocharacter `μ : 𝔾_m → Z(G)`. -/
def IsBasic {K OK L OL : Type}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)]
    (d : UnramifiedCompletion K OK L OL) (G : ConnectedReductiveGroup K)
    (b : Matrix.GeneralLinearGroup (Fin G.rank) L) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin G.rank) L,
    inLocus G.toGroup.definingIdeal g ∧
    ∃ s : ℕ, 0 < s ∧
    ∃ μ : ∀ (R : Type) [CommRing R] [Algebra L R],
      Rˣ →* Matrix.GeneralLinearGroup (Fin G.rank) R,
      IsCentralSigmaCochar d.σ G μ ∧
      let b' := g⁻¹ * b * mapGL d.σ.toRingHom g
      mapGL (frobIter d.σ s).toRingHom b' = b' ∧
      ∃ tπ : Lˣ, (tπ : L) = algebraMap OK L d.π ∧ sigmaNorm d.σ b' s = μ L tπ

/-- The `σ`-conjugacy class `[b] = {g⁻¹ * b * σ(g) : g ∈ G(L)}` meets `G(K)`. -/
def HasRationalRep {K L : Type} [Field K] [Field L] [Algebra K L]
    (σ : L ≃+* L) (G : ConnectedReductiveGroup K)
    (b : Matrix.GeneralLinearGroup (Fin G.rank) L) : Prop :=
  ∃ g : Matrix.GeneralLinearGroup (Fin G.rank) L,
    inLocus G.toGroup.definingIdeal g ∧
    ∃ a : Matrix.GeneralLinearGroup (Fin G.rank) K,
      inLocus G.toGroup.definingIdeal a ∧
      g⁻¹ * b * mapGL σ.toRingHom g = mapGL (algebraMap K L) a

/-- Question 1 of MathOverflow 346697: every `σ`-conjugacy class in `G(L)` has a representative
in `G(K)`. -/
def Question1 : Prop :=
  ∀ (K OK L OL : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)]
    (d : UnramifiedCompletion K OK L OL)
    (G : ConnectedReductiveGroup K)
    (b : Matrix.GeneralLinearGroup (Fin G.rank) L),
    inLocus G.toGroup.definingIdeal b → HasRationalRep d.σ G b

/-- Question 2(a): same restricted to basic `σ`-conjugacy classes. -/
def Question2a : Prop :=
  ∀ (K OK L OL : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)]
    (d : UnramifiedCompletion K OK L OL)
    (G : ConnectedReductiveGroup K)
    (b : Matrix.GeneralLinearGroup (Fin G.rank) L),
    inLocus G.toGroup.definingIdeal b → IsBasic d G b → HasRationalRep d.σ G b

/-- Question 2(b): same restricted to unramified connected reductive groups `G`. -/
def Question2b : Prop :=
  ∀ (K OK L OL : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)]
    (d : UnramifiedCompletion K OK L OL)
    (G : ConnectedReductiveGroup K),
    IsUnramified (L := L) G →
    ∀ (b : Matrix.GeneralLinearGroup (Fin G.rank) L),
      inLocus G.toGroup.definingIdeal b → HasRationalRep d.σ G b

/-- Question 2(c): same restricted to both basic `σ`-conjugacy classes and unramified `G`. -/
def Question2c : Prop :=
  ∀ (K OK L OL : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CommRing OK] [IsDomain OK] [IsDiscreteValuationRing OK]
    [Algebra OK K] [IsFractionRing OK K]
    [IsAdicComplete (IsLocalRing.maximalIdeal OK) OK]
    [Finite (IsLocalRing.ResidueField OK)]
    [Field L] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Algebra OL L] [IsFractionRing OL L]
    [IsAdicComplete (IsLocalRing.maximalIdeal OL) OL]
    [Algebra OK OL] [Algebra K L] [Algebra OK L]
    [IsScalarTower OK K L] [IsScalarTower OK OL L]
    [IsLocalHom (algebraMap OK OL)]
    [IsAlgClosed (IsLocalRing.ResidueField OL)]
    (d : UnramifiedCompletion K OK L OL)
    (G : ConnectedReductiveGroup K),
    IsUnramified (L := L) G →
    ∀ (b : Matrix.GeneralLinearGroup (Fin G.rank) L),
      inLocus G.toGroup.definingIdeal b → IsBasic d G b → HasRationalRep d.σ G b

/-- At least one of Questions 1, 2(a), 2(b), 2(c) of MathOverflow 346697 has a positive answer. -/
theorem main : Question1 ∨ Question2a ∨ Question2b ∨ Question2c := by
  sorry

end OMA.S_mo_346697
