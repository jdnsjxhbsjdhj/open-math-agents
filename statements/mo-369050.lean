import Mathlib

/-!
# Cone of morphism in families

Source: https://mathoverflow.net/questions/369050

In the bounded derived category `D^b(X)` of coherent sheaves on a smooth projective variety `X`
over an algebraically closed field `k`, suppose `E, F` are coherent sheaves on `X` with
`RHom(E, F) = k ⊕ k[-1]`. Then `[RHom(E, F) ⊗ E] = 0` in `K_0(X)`.

In the relative situation `X × ℙ¹` with projections `π : X × ℙ¹ → ℙ¹` and `q : X × ℙ¹ → X`, given
a coherent sheaf `ℱ` on `X × ℙ¹` whose fiber `i_s^* ℱ` is isomorphic to `F` for every point
`s ∈ ℙ¹`, the question asks whether the class
`[π^* Rπ_* RHom(q^* E, ℱ) ⊗ q^* E]` in `K_0(X × ℙ¹)` is also `0`.

We formalize this for `X = ℙ¹_k` and locally free coherent sheaves `E, F` on `ℙ¹_k` and `ℱ` on
`ℙ¹_k × ℙ¹_k` via the standard affine covers (`{U₀, U₁}` of `ℙ¹_k` and `{Uᵢⱼ}` of `ℙ¹_k × ℙ¹_k`),
Čech cohomology, relative Čech pushforward `R^0 π_*`, `R^1 π_*`, and the genuine Grothendieck
group `K_0(Coh(ℙ¹_k × ℙ¹_k))`. Refuting this specialization strictly refutes the general question.
-/

namespace OMA.S_mo_369050

/-- Positive chart map `R[X] → R[T, T⁻¹]` sending `X ↦ T`. -/
noncomputable def toLaurentPos (R : Type) [CommRing R] : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.toLaurent

/-- Negative chart map `R[X] → R[T, T⁻¹]` sending `X ↦ T⁻¹`. -/
noncomputable def toLaurentNeg (R : Type) [CommRing R] : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- Functorial coefficient map on Laurent polynomials. -/
noncomputable def laurentMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom ℤ f

/-- Coordinate ring of an affine chart of `ℙ¹_k × ℙ¹_k`: `(k[x])[t]`. -/
abbrev B00 (k : Type) [Field k] : Type := Polynomial (Polynomial k)

/-- Coordinate ring of a horizontal overlap chart of `ℙ¹_k × ℙ¹_k`: `(k[x, x⁻¹])[t]`. -/
abbrev Bh (k : Type) [Field k] : Type := Polynomial (LaurentPolynomial k)

/-- Coordinate ring of a vertical overlap chart of `ℙ¹_k × ℙ¹_k`: `(k[x])[t, t⁻¹]`. -/
abbrev Bv (k : Type) [Field k] : Type := LaurentPolynomial (Polynomial k)

/-- Coordinate ring of the four-way overlap chart of `ℙ¹_k × ℙ¹_k`: `(k[x, x⁻¹])[t, t⁻¹]`. -/
abbrev Bhv (k : Type) [Field k] : Type := LaurentPolynomial (LaurentPolynomial k)

noncomputable def hPos (k : Type) [Field k] : B00 k →+* Bh k :=
  Polynomial.mapRingHom (toLaurentPos k)

noncomputable def hNeg (k : Type) [Field k] : B00 k →+* Bh k :=
  Polynomial.mapRingHom (toLaurentNeg k)

noncomputable def vPos (k : Type) [Field k] : B00 k →+* Bv k :=
  toLaurentPos (Polynomial k)

noncomputable def vNeg (k : Type) [Field k] : B00 k →+* Bv k :=
  toLaurentNeg (Polynomial k)

noncomputable def hvFromHPos (k : Type) [Field k] : Bh k →+* Bhv k :=
  toLaurentPos (LaurentPolynomial k)

noncomputable def hvFromHNeg (k : Type) [Field k] : Bh k →+* Bhv k :=
  toLaurentNeg (LaurentPolynomial k)

noncomputable def hvFromVPos (k : Type) [Field k] : Bv k →+* Bhv k :=
  laurentMap (toLaurentPos k)

noncomputable def hvFromVNeg (k : Type) [Field k] : Bv k →+* Bhv k :=
  laurentMap (toLaurentNeg k)

/-- Pullback ring map `q^* : k[x] → k[x][t]` (constant polynomials in `t`). -/
noncomputable def qRingMap (k : Type) [Field k] : Polynomial k →+* B00 k :=
  Polynomial.C

/-- Pullback ring map `π^* : k[t] → k[x][t]` (constant coefficients in `x`). -/
noncomputable def piRingMap (k : Type) [Field k] : Polynomial k →+* B00 k :=
  Polynomial.mapRingHom Polynomial.C

/-- Horizontal overlap pullback ring map `π^* : k[t] → k[x, x⁻¹][t]`. -/
noncomputable def piRingMapH (k : Type) [Field k] : Polynomial k →+* Bh k :=
  Polynomial.mapRingHom LaurentPolynomial.C

/-- Vertical overlap pullback ring map `π^* : k[t, t⁻¹] → k[x][t, t⁻¹]`. -/
noncomputable def piRingMapV (k : Type) [Field k] : LaurentPolynomial k →+* Bv k :=
  laurentMap Polynomial.C

/-- Four-way overlap pullback ring map `π^* : k[t, t⁻¹] → k[x, x⁻¹][t, t⁻¹]`. -/
noncomputable def piRingMapHV (k : Type) [Field k] : LaurentPolynomial k →+* Bhv k :=
  laurentMap LaurentPolynomial.C

/-- Universal property of module localization at powers of `f` along `φ : R →+* S`. -/
def IsLocAlong {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : R →+* S) (f : R) (res : M →+ N) : Prop :=
  (∀ (r : R) (m : M), res (r • m) = φ r • res m) ∧
  (∀ n : N, ∃ (d : ℕ) (m : M), φ (f ^ d) • n = res m) ∧
  (∀ m : M, res m = 0 → ∃ d : ℕ, f ^ d • m = 0)

/-- Universal property of base change `S ⊗_R M ≃ N` along a ring homomorphism `φ : R →+* S`. -/
def IsBaseChangeAlong {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (φ : R →+* S) (ι : M →+ N) : Prop :=
  (∀ (r : R) (m : M), ι (r • m) = φ r • ι m) ∧
  ∀ (P : Type) [AddCommGroup P] [Module S P] (f : M →+ P),
    (∀ (r : R) (m : M), f (r • m) = φ r • f m) →
    ∃! F : N →ₗ[S] P, ∀ m : M, F (ι m) = f m

/-- Universal property of the tensor product `M ⊗_R N ≃ T` over a commutative ring `R`. -/
def IsTensorOver {R M N T : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup T] [Module R T] (ι : M →ₗ[R] N →ₗ[R] T) : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R P] (f : M →ₗ[R] N →ₗ[R] P),
    ∃! F : T →ₗ[R] P, ∀ m n, F (ι m n) = f m n

/-- A coherent sheaf on `ℙ¹_k`, presented on the standard affine open cover `{U₀, U₁}` with
overlap `U₀₁ = U₀ ∩ U₁`. -/
structure CohP1 (k : Type) [Field k] where
  M0 : Type
  M1 : Type
  M01 : Type
  [add0 : AddCommGroup M0]
  [mod0 : Module (Polynomial k) M0]
  [fin0 : Module.Finite (Polynomial k) M0]
  [kMod0 : Module k M0]
  [kTower0 : IsScalarTower k (Polynomial k) M0]
  [add1 : AddCommGroup M1]
  [mod1 : Module (Polynomial k) M1]
  [fin1 : Module.Finite (Polynomial k) M1]
  [kMod1 : Module k M1]
  [kTower1 : IsScalarTower k (Polynomial k) M1]
  [add01 : AddCommGroup M01]
  [mod01 : Module (LaurentPolynomial k) M01]
  [kMod01 : Module k M01]
  [kTower01 : IsScalarTower k (LaurentPolynomial k) M01]
  res0 : M0 →+ M01
  res1 : M1 →+ M01
  loc0 : IsLocAlong (toLaurentPos k) Polynomial.X res0
  loc1 : IsLocAlong (toLaurentNeg k) Polynomial.X res1

instance {k : Type} [Field k] (E : CohP1 k) : AddCommGroup E.M0 := E.add0
instance {k : Type} [Field k] (E : CohP1 k) : Module (Polynomial k) E.M0 := E.mod0
instance {k : Type} [Field k] (E : CohP1 k) : Module.Finite (Polynomial k) E.M0 := E.fin0
instance {k : Type} [Field k] (E : CohP1 k) : Module k E.M0 := E.kMod0
instance {k : Type} [Field k] (E : CohP1 k) : IsScalarTower k (Polynomial k) E.M0 := E.kTower0
instance {k : Type} [Field k] (E : CohP1 k) : AddCommGroup E.M1 := E.add1
instance {k : Type} [Field k] (E : CohP1 k) : Module (Polynomial k) E.M1 := E.mod1
instance {k : Type} [Field k] (E : CohP1 k) : Module.Finite (Polynomial k) E.M1 := E.fin1
instance {k : Type} [Field k] (E : CohP1 k) : Module k E.M1 := E.kMod1
instance {k : Type} [Field k] (E : CohP1 k) : IsScalarTower k (Polynomial k) E.M1 := E.kTower1
instance {k : Type} [Field k] (E : CohP1 k) : AddCommGroup E.M01 := E.add01
instance {k : Type} [Field k] (E : CohP1 k) : Module (LaurentPolynomial k) E.M01 := E.mod01
instance {k : Type} [Field k] (E : CohP1 k) : Module k E.M01 := E.kMod01
instance {k : Type} [Field k] (E : CohP1 k) :
    IsScalarTower k (LaurentPolynomial k) E.M01 := E.kTower01

/-- The Čech differential `M0 × M1 → M01` of a coherent sheaf on `ℙ¹_k`. -/
noncomputable def cechDiffP1 {k : Type} [Field k] (E : CohP1 k) : E.M0 × E.M1 →ₗ[k] E.M01 where
  toFun p := E.res0 p.1 - E.res1 p.2
  map_add' p q := (congrArg₂ (· - ·) (E.res0.map_add p.1 q.1) (E.res1.map_add p.2 q.2)).trans
    (add_sub_add_comm _ _ _ _)
  map_smul' c p :=
    ((congrArg₂ (· - ·)
        ((congrArg E.res0 (algebraMap_smul (Polynomial k) c p.1).symm).trans
          ((E.loc0.1 (Polynomial.C c) p.1).trans
            ((congrArg (· • E.res0 p.1) (Polynomial.toLaurent_C c)).trans
              (algebraMap_smul (LaurentPolynomial k) c (E.res0 p.1)))))
        ((congrArg E.res1 (algebraMap_smul (Polynomial k) c p.2).symm).trans
          ((E.loc1.1 (Polynomial.C c) p.2).trans
            ((congrArg (· • E.res1 p.2) (Polynomial.eval₂_C _ _)).trans
              (algebraMap_smul (LaurentPolynomial k) c (E.res1 p.2)))))).trans
      (smul_sub c (E.res0 p.1) (E.res1 p.2)).symm)

/-- Sheaf cohomology `H^0(ℙ¹_k, E) = ker(d)`. -/
abbrev cechH0 {k : Type} [Field k] (E : CohP1 k) : Type :=
  LinearMap.ker (cechDiffP1 E)

/-- Sheaf cohomology `H^1(ℙ¹_k, E) = coker(d)`. -/
abbrev cechH1 {k : Type} [Field k] (E : CohP1 k) : Type :=
  E.M01 ⧸ LinearMap.range (cechDiffP1 E)

/-- A coherent sheaf on `ℙ¹_k × ℙ¹_k`, presented on the four standard affine charts `Uᵢⱼ`
together with horizontal, vertical, and four-way overlaps. -/
structure CohP1P1 (k : Type) [Field k] where
  M00 : Type
  M10 : Type
  M01 : Type
  M11 : Type
  Mh0 : Type
  Mh1 : Type
  Mv0 : Type
  Mv1 : Type
  Mhv : Type
  [add00 : AddCommGroup M00]
  [mod00 : Module (B00 k) M00]
  [fin00 : Module.Finite (B00 k) M00]
  [add10 : AddCommGroup M10]
  [mod10 : Module (B00 k) M10]
  [fin10 : Module.Finite (B00 k) M10]
  [add01 : AddCommGroup M01]
  [mod01 : Module (B00 k) M01]
  [fin01 : Module.Finite (B00 k) M01]
  [add11 : AddCommGroup M11]
  [mod11 : Module (B00 k) M11]
  [fin11 : Module.Finite (B00 k) M11]
  [addH0 : AddCommGroup Mh0]
  [modH0 : Module (Bh k) Mh0]
  [addH1 : AddCommGroup Mh1]
  [modH1 : Module (Bh k) Mh1]
  [addV0 : AddCommGroup Mv0]
  [modV0 : Module (Bv k) Mv0]
  [addV1 : AddCommGroup Mv1]
  [modV1 : Module (Bv k) Mv1]
  [addHV : AddCommGroup Mhv]
  [modHV : Module (Bhv k) Mhv]
  rh00 : M00 →+ Mh0
  rh10 : M10 →+ Mh0
  rh01 : M01 →+ Mh1
  rh11 : M11 →+ Mh1
  rv00 : M00 →+ Mv0
  rv01 : M01 →+ Mv0
  rv10 : M10 →+ Mv1
  rv11 : M11 →+ Mv1
  rhvH0 : Mh0 →+ Mhv
  rhvH1 : Mh1 →+ Mhv
  rhvV0 : Mv0 →+ Mhv
  rhvV1 : Mv1 →+ Mhv
  locH00 : IsLocAlong (hPos k) (Polynomial.C Polynomial.X) rh00
  locH10 : IsLocAlong (hNeg k) (Polynomial.C Polynomial.X) rh10
  locH01 : IsLocAlong (hPos k) (Polynomial.C Polynomial.X) rh01
  locH11 : IsLocAlong (hNeg k) (Polynomial.C Polynomial.X) rh11
  locV00 : IsLocAlong (vPos k) Polynomial.X rv00
  locV01 : IsLocAlong (vNeg k) Polynomial.X rv01
  locV10 : IsLocAlong (vPos k) Polynomial.X rv10
  locV11 : IsLocAlong (vNeg k) Polynomial.X rv11
  locHVH0 : IsLocAlong (hvFromHPos k) Polynomial.X rhvH0
  locHVH1 : IsLocAlong (hvFromHNeg k) Polynomial.X rhvH1
  locHVV0 : IsLocAlong (hvFromVPos k) (LaurentPolynomial.C Polynomial.X) rhvV0
  locHVV1 : IsLocAlong (hvFromVNeg k) (LaurentPolynomial.C Polynomial.X) rhvV1
  comm00 : ∀ m : M00, rhvH0 (rh00 m) = rhvV0 (rv00 m)
  comm10 : ∀ m : M10, rhvH0 (rh10 m) = rhvV1 (rv10 m)
  comm01 : ∀ m : M01, rhvH1 (rh01 m) = rhvV0 (rv01 m)
  comm11 : ∀ m : M11, rhvH1 (rh11 m) = rhvV1 (rv11 m)

instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.M00 := F.add00
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (B00 k) F.M00 := F.mod00
instance {k : Type} [Field k] (F : CohP1P1 k) : Module.Finite (B00 k) F.M00 := F.fin00
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.M10 := F.add10
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (B00 k) F.M10 := F.mod10
instance {k : Type} [Field k] (F : CohP1P1 k) : Module.Finite (B00 k) F.M10 := F.fin10
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.M01 := F.add01
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (B00 k) F.M01 := F.mod01
instance {k : Type} [Field k] (F : CohP1P1 k) : Module.Finite (B00 k) F.M01 := F.fin01
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.M11 := F.add11
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (B00 k) F.M11 := F.mod11
instance {k : Type} [Field k] (F : CohP1P1 k) : Module.Finite (B00 k) F.M11 := F.fin11
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.Mh0 := F.addH0
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (Bh k) F.Mh0 := F.modH0
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.Mh1 := F.addH1
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (Bh k) F.Mh1 := F.modH1
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.Mv0 := F.addV0
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (Bv k) F.Mv0 := F.modV0
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.Mv1 := F.addV1
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (Bv k) F.Mv1 := F.modV1
instance {k : Type} [Field k] (F : CohP1P1 k) : AddCommGroup F.Mhv := F.addHV
instance {k : Type} [Field k] (F : CohP1P1 k) : Module (Bhv k) F.Mhv := F.modHV

/-- A morphism of coherent sheaves on `ℙ¹_k × ℙ¹_k`. -/
structure CohP1P1Hom {k : Type} [Field k] (A B : CohP1P1 k) where
  f00 : A.M00 →ₗ[B00 k] B.M00
  f10 : A.M10 →ₗ[B00 k] B.M10
  f01 : A.M01 →ₗ[B00 k] B.M01
  f11 : A.M11 →ₗ[B00 k] B.M11
  fh0 : A.Mh0 →ₗ[Bh k] B.Mh0
  fh1 : A.Mh1 →ₗ[Bh k] B.Mh1
  fv0 : A.Mv0 →ₗ[Bv k] B.Mv0
  fv1 : A.Mv1 →ₗ[Bv k] B.Mv1
  fhv : A.Mhv →ₗ[Bhv k] B.Mhv
  map_rh00 : ∀ m, B.rh00 (f00 m) = fh0 (A.rh00 m)
  map_rh10 : ∀ m, B.rh10 (f10 m) = fh0 (A.rh10 m)
  map_rh01 : ∀ m, B.rh01 (f01 m) = fh1 (A.rh01 m)
  map_rh11 : ∀ m, B.rh11 (f11 m) = fh1 (A.rh11 m)
  map_rv00 : ∀ m, B.rv00 (f00 m) = fv0 (A.rv00 m)
  map_rv01 : ∀ m, B.rv01 (f01 m) = fv0 (A.rv01 m)
  map_rv10 : ∀ m, B.rv10 (f10 m) = fv1 (A.rv10 m)
  map_rv11 : ∀ m, B.rv11 (f11 m) = fv1 (A.rv11 m)
  map_rhvH0 : ∀ m, B.rhvH0 (fh0 m) = fhv (A.rhvH0 m)
  map_rhvH1 : ∀ m, B.rhvH1 (fh1 m) = fhv (A.rhvH1 m)
  map_rhvV0 : ∀ m, B.rhvV0 (fv0 m) = fhv (A.rhvV0 m)
  map_rhvV1 : ∀ m, B.rhvV1 (fv1 m) = fhv (A.rhvV1 m)

/-- A short exact sequence `0 → A → B → C → 0` in `Coh(ℙ¹_k × ℙ¹_k)`. -/
def IsShortExact {k : Type} [Field k] {A B C : CohP1P1 k}
    (f : CohP1P1Hom A B) (g : CohP1P1Hom B C) : Prop :=
  Function.Injective f.f00 ∧ Function.Surjective g.f00 ∧
    LinearMap.range f.f00 = LinearMap.ker g.f00 ∧
  Function.Injective f.f10 ∧ Function.Surjective g.f10 ∧
    LinearMap.range f.f10 = LinearMap.ker g.f10 ∧
  Function.Injective f.f01 ∧ Function.Surjective g.f01 ∧
    LinearMap.range f.f01 = LinearMap.ker g.f01 ∧
  Function.Injective f.f11 ∧ Function.Surjective g.f11 ∧
    LinearMap.range f.f11 = LinearMap.ker g.f11

/-- Subgroup of short exact sequence relations in `FreeAbelianGroup (CohP1P1 k)`. -/
def K0Rel (k : Type) [Field k] : AddSubgroup (FreeAbelianGroup (CohP1P1 k)) :=
  AddSubgroup.closure
    {x | ∃ (A B C : CohP1P1 k) (f : CohP1P1Hom A B) (g : CohP1P1Hom B C),
      IsShortExact f g ∧
      x = FreeAbelianGroup.of A - FreeAbelianGroup.of B + FreeAbelianGroup.of C}

/-- The Grothendieck group `K_0(Coh(ℙ¹_k × ℙ¹_k))`. -/
abbrev K0P1P1 (k : Type) [Field k] : Type 1 :=
  FreeAbelianGroup (CohP1P1 k) ⧸ K0Rel k

/-- The class `[ℱ]` of a coherent sheaf `ℱ` in `K_0(Coh(ℙ¹_k × ℙ¹_k))`. -/
def k0Class {k : Type} [Field k] (F : CohP1P1 k) : K0P1P1 k :=
  QuotientAddGroup.mk (FreeAbelianGroup.of F)

/-- Locally free coherent sheaf of finite rank on `ℙ¹_k`. -/
def IsLocallyFreeP1 {k : Type} [Field k] (E : CohP1 k) : Prop :=
  ∃ r : ℕ,
    Nonempty (E.M0 ≃ₗ[Polynomial k] (Fin r → Polynomial k)) ∧
    Nonempty (E.M1 ≃ₗ[Polynomial k] (Fin r → Polynomial k))

/-- Locally free coherent sheaf of finite rank on `ℙ¹_k × ℙ¹_k`. -/
def IsLocallyFreeP1P1 {k : Type} [Field k] (F : CohP1P1 k) : Prop :=
  ∃ r : ℕ,
    Nonempty (F.M00 ≃ₗ[B00 k] (Fin r → B00 k)) ∧
    Nonempty (F.M10 ≃ₗ[B00 k] (Fin r → B00 k)) ∧
    Nonempty (F.M01 ≃ₗ[B00 k] (Fin r → B00 k)) ∧
    Nonempty (F.M11 ≃ₗ[B00 k] (Fin r → B00 k))

/-- `H` represents the internal Hom sheaf `ℋom(E, F)` on `ℙ¹_k`. -/
def IsInternalHomP1 {k : Type} [Field k] (E F H : CohP1 k) : Prop :=
  ∃ (e0 : H.M0 ≃ₗ[Polynomial k] (E.M0 →ₗ[Polynomial k] F.M0))
    (e1 : H.M1 ≃ₗ[Polynomial k] (E.M1 →ₗ[Polynomial k] F.M1))
    (e01 : H.M01 ≃ₗ[LaurentPolynomial k] (E.M01 →ₗ[LaurentPolynomial k] F.M01)),
    (∀ h m, e01 (H.res0 h) (E.res0 m) = F.res0 (e0 h m)) ∧
    (∀ h m, e01 (H.res1 h) (E.res1 m) = F.res1 (e1 h m))

/-- `RHom(E, F) ≅ k ⊕ k[-1]` for locally free `E, F` on `ℙ¹_k`. -/
def HasRHomKPlusKShift {k : Type} [Field k] (E F : CohP1 k) : Prop :=
  ∃ H : CohP1 k, IsInternalHomP1 E F H ∧
    Module.finrank k (cechH0 H) = 1 ∧ Module.finrank k (cechH1 H) = 1

/-- Closed points of `ℙ¹_k` (over algebraically closed `k`). -/
inductive P1Point (k : Type) : Type
  | affine (a : k) : P1Point k
  | infty : P1Point k

/-- Fiber restriction `i_s^* ℱ ≅ Fs` at a point `s ∈ ℙ¹_k`. -/
def IsFiberAt {k : Type} [Field k] (F : CohP1P1 k) (s : P1Point k) (Fs : CohP1 k) : Prop :=
  match s with
  | .affine a =>
    ∃ (ι0 : F.M00 →+ Fs.M0) (ι1 : F.M10 →+ Fs.M1) (ι01 : F.Mh0 →+ Fs.M01),
      IsBaseChangeAlong (Polynomial.evalRingHom (Polynomial.C a)) ι0 ∧
      IsBaseChangeAlong (Polynomial.evalRingHom (Polynomial.C a)) ι1 ∧
      IsBaseChangeAlong (Polynomial.evalRingHom (LaurentPolynomial.C a)) ι01 ∧
      (∀ m, Fs.res0 (ι0 m) = ι01 (F.rh00 m)) ∧
      (∀ m, Fs.res1 (ι1 m) = ι01 (F.rh10 m))
  | .infty =>
    ∃ (ι0 : F.M01 →+ Fs.M0) (ι1 : F.M11 →+ Fs.M1) (ι01 : F.Mh1 →+ Fs.M01),
      IsBaseChangeAlong (Polynomial.evalRingHom (0 : Polynomial k)) ι0 ∧
      IsBaseChangeAlong (Polynomial.evalRingHom (0 : Polynomial k)) ι1 ∧
      IsBaseChangeAlong (Polynomial.evalRingHom (0 : LaurentPolynomial k)) ι01 ∧
      (∀ m, Fs.res0 (ι0 m) = ι01 (F.rh01 m)) ∧
      (∀ m, Fs.res1 (ι1 m) = ι01 (F.rh11 m))

/-- `qE` represents the pullback `q^* E` along `q : ℙ¹_k × ℙ¹_k → ℙ¹_k`. -/
def IsPullbackQ {k : Type} [Field k] (E : CohP1 k) (qE : CohP1P1 k) : Prop :=
  ∃ (ι00 : E.M0 →+ qE.M00) (ι10 : E.M1 →+ qE.M10)
    (ι01 : E.M0 →+ qE.M01) (ι11 : E.M1 →+ qE.M11)
    (ιh0 : E.M01 →+ qE.Mh0) (ιh1 : E.M01 →+ qE.Mh1)
    (ιv0 : E.M0 →+ qE.Mv0) (ιv1 : E.M1 →+ qE.Mv1)
    (ιhv : E.M01 →+ qE.Mhv),
    IsBaseChangeAlong (qRingMap k) ι00 ∧
    IsBaseChangeAlong (qRingMap k) ι10 ∧
    IsBaseChangeAlong (qRingMap k) ι01 ∧
    IsBaseChangeAlong (qRingMap k) ι11 ∧
    IsBaseChangeAlong (Polynomial.C : LaurentPolynomial k →+* Bh k) ιh0 ∧
    IsBaseChangeAlong (Polynomial.C : LaurentPolynomial k →+* Bh k) ιh1 ∧
    IsBaseChangeAlong (LaurentPolynomial.C : Polynomial k →+* Bv k) ιv0 ∧
    IsBaseChangeAlong (LaurentPolynomial.C : Polynomial k →+* Bv k) ιv1 ∧
    IsBaseChangeAlong (LaurentPolynomial.C : LaurentPolynomial k →+* Bhv k) ιhv ∧
    (∀ m, qE.rh00 (ι00 m) = ιh0 (E.res0 m)) ∧
    (∀ m, qE.rh10 (ι10 m) = ιh0 (E.res1 m)) ∧
    (∀ m, qE.rh01 (ι01 m) = ιh1 (E.res0 m)) ∧
    (∀ m, qE.rh11 (ι11 m) = ιh1 (E.res1 m)) ∧
    (∀ m, qE.rv00 (ι00 m) = ιv0 m) ∧
    (∀ m, qE.rv01 (ι01 m) = ιv0 m) ∧
    (∀ m, qE.rv10 (ι10 m) = ιv1 m) ∧
    (∀ m, qE.rv11 (ι11 m) = ιv1 m) ∧
    (∀ m, qE.rhvH0 (ιh0 m) = ιhv m) ∧
    (∀ m, qE.rhvH1 (ιh1 m) = ιhv m)

/-- `piG` represents the pullback `π^* G` along `π : ℙ¹_k × ℙ¹_k → ℙ¹_k`. -/
def IsPullbackPi {k : Type} [Field k] (G : CohP1 k) (piG : CohP1P1 k) : Prop :=
  ∃ (ι00 : G.M0 →+ piG.M00) (ι10 : G.M0 →+ piG.M10)
    (ι01 : G.M1 →+ piG.M01) (ι11 : G.M1 →+ piG.M11)
    (ιh0 : G.M0 →+ piG.Mh0) (ιh1 : G.M1 →+ piG.Mh1)
    (ιv0 : G.M01 →+ piG.Mv0) (ιv1 : G.M01 →+ piG.Mv1)
    (ιhv : G.M01 →+ piG.Mhv),
    IsBaseChangeAlong (piRingMap k) ι00 ∧
    IsBaseChangeAlong (piRingMap k) ι10 ∧
    IsBaseChangeAlong (piRingMap k) ι01 ∧
    IsBaseChangeAlong (piRingMap k) ι11 ∧
    IsBaseChangeAlong (piRingMapH k) ιh0 ∧
    IsBaseChangeAlong (piRingMapH k) ιh1 ∧
    IsBaseChangeAlong (piRingMapV k) ιv0 ∧
    IsBaseChangeAlong (piRingMapV k) ιv1 ∧
    IsBaseChangeAlong (piRingMapHV k) ιhv ∧
    (∀ m, piG.rh00 (ι00 m) = ιh0 m) ∧
    (∀ m, piG.rh10 (ι10 m) = ιh0 m) ∧
    (∀ m, piG.rh01 (ι01 m) = ιh1 m) ∧
    (∀ m, piG.rh11 (ι11 m) = ιh1 m) ∧
    (∀ m, piG.rv00 (ι00 m) = ιv0 (G.res0 m)) ∧
    (∀ m, piG.rv01 (ι01 m) = ιv0 (G.res1 m)) ∧
    (∀ m, piG.rv10 (ι10 m) = ιv1 (G.res0 m)) ∧
    (∀ m, piG.rv11 (ι11 m) = ιv1 (G.res1 m)) ∧
    (∀ m, piG.rhvV0 (ιv0 m) = ιhv m) ∧
    (∀ m, piG.rhvV1 (ιv1 m) = ιhv m)

/-- `H` represents the internal Hom sheaf `ℋom(A, B)` on `ℙ¹_k × ℙ¹_k`. -/
def IsInternalHomP1P1 {k : Type} [Field k] (A B H : CohP1P1 k) : Prop :=
  ∃ (e00 : H.M00 ≃ₗ[B00 k] (A.M00 →ₗ[B00 k] B.M00))
    (e10 : H.M10 ≃ₗ[B00 k] (A.M10 →ₗ[B00 k] B.M10))
    (e01 : H.M01 ≃ₗ[B00 k] (A.M01 →ₗ[B00 k] B.M01))
    (e11 : H.M11 ≃ₗ[B00 k] (A.M11 →ₗ[B00 k] B.M11))
    (eh0 : H.Mh0 ≃ₗ[Bh k] (A.Mh0 →ₗ[Bh k] B.Mh0))
    (eh1 : H.Mh1 ≃ₗ[Bh k] (A.Mh1 →ₗ[Bh k] B.Mh1))
    (ev0 : H.Mv0 ≃ₗ[Bv k] (A.Mv0 →ₗ[Bv k] B.Mv0))
    (ev1 : H.Mv1 ≃ₗ[Bv k] (A.Mv1 →ₗ[Bv k] B.Mv1))
    (ehv : H.Mhv ≃ₗ[Bhv k] (A.Mhv →ₗ[Bhv k] B.Mhv)),
    (∀ h a, eh0 (H.rh00 h) (A.rh00 a) = B.rh00 (e00 h a)) ∧
    (∀ h a, eh0 (H.rh10 h) (A.rh10 a) = B.rh10 (e10 h a)) ∧
    (∀ h a, eh1 (H.rh01 h) (A.rh01 a) = B.rh01 (e01 h a)) ∧
    (∀ h a, eh1 (H.rh11 h) (A.rh11 a) = B.rh11 (e11 h a)) ∧
    (∀ h a, ev0 (H.rv00 h) (A.rv00 a) = B.rv00 (e00 h a)) ∧
    (∀ h a, ev0 (H.rv01 h) (A.rv01 a) = B.rv01 (e01 h a)) ∧
    (∀ h a, ev1 (H.rv10 h) (A.rv10 a) = B.rv10 (e10 h a)) ∧
    (∀ h a, ev1 (H.rv11 h) (A.rv11 a) = B.rv11 (e11 h a)) ∧
    (∀ h a, ehv (H.rhvH0 h) (A.rhvH0 a) = B.rhvH0 (eh0 h a)) ∧
    (∀ h a, ehv (H.rhvH1 h) (A.rhvH1 a) = B.rhvH1 (eh1 h a))

/-- `T` represents the tensor product sheaf `A ⊗ B` on `ℙ¹_k × ℙ¹_k`. -/
def IsTensorP1P1 {k : Type} [Field k] (A B T : CohP1P1 k) : Prop :=
  ∃ (ι00 : A.M00 →ₗ[B00 k] B.M00 →ₗ[B00 k] T.M00)
    (ι10 : A.M10 →ₗ[B00 k] B.M10 →ₗ[B00 k] T.M10)
    (ι01 : A.M01 →ₗ[B00 k] B.M01 →ₗ[B00 k] T.M01)
    (ι11 : A.M11 →ₗ[B00 k] B.M11 →ₗ[B00 k] T.M11)
    (ιh0 : A.Mh0 →ₗ[Bh k] B.Mh0 →ₗ[Bh k] T.Mh0)
    (ιh1 : A.Mh1 →ₗ[Bh k] B.Mh1 →ₗ[Bh k] T.Mh1)
    (ιv0 : A.Mv0 →ₗ[Bv k] B.Mv0 →ₗ[Bv k] T.Mv0)
    (ιv1 : A.Mv1 →ₗ[Bv k] B.Mv1 →ₗ[Bv k] T.Mv1)
    (ιhv : A.Mhv →ₗ[Bhv k] B.Mhv →ₗ[Bhv k] T.Mhv),
    IsTensorOver ι00 ∧ IsTensorOver ι10 ∧ IsTensorOver ι01 ∧ IsTensorOver ι11 ∧
    IsTensorOver ιh0 ∧ IsTensorOver ιh1 ∧ IsTensorOver ιv0 ∧ IsTensorOver ιv1 ∧
    IsTensorOver ιhv ∧
    (∀ a b, T.rh00 (ι00 a b) = ιh0 (A.rh00 a) (B.rh00 b)) ∧
    (∀ a b, T.rh10 (ι10 a b) = ιh0 (A.rh10 a) (B.rh10 b)) ∧
    (∀ a b, T.rh01 (ι01 a b) = ιh1 (A.rh01 a) (B.rh01 b)) ∧
    (∀ a b, T.rh11 (ι11 a b) = ιh1 (A.rh11 a) (B.rh11 b)) ∧
    (∀ a b, T.rv00 (ι00 a b) = ιv0 (A.rv00 a) (B.rv00 b)) ∧
    (∀ a b, T.rv01 (ι01 a b) = ιv0 (A.rv01 a) (B.rv01 b)) ∧
    (∀ a b, T.rv10 (ι10 a b) = ιv1 (A.rv10 a) (B.rv10 b)) ∧
    (∀ a b, T.rv11 (ι11 a b) = ιv1 (A.rv11 a) (B.rv11 b)) ∧
    (∀ a b, T.rhvH0 (ιh0 a b) = ιhv (A.rhvH0 a) (B.rhvH0 b)) ∧
    (∀ a b, T.rhvH1 (ιh1 a b) = ιhv (A.rhvH1 a) (B.rhvH1 b))

/-- `(R0, R1)` represent the relative derived pushforwards `(R^0 π_* G, R^1 π_* G)` along
`π : ℙ¹_k × ℙ¹_k → ℙ¹_k`, computed via the relative horizontal Čech complex over `{V₀, V₁}`. -/
def IsRPushforward {k : Type} [Field k] (G : CohP1P1 k) (R0 R1 : CohP1 k) : Prop :=
  ∃ (j0 : R0.M0 →+ G.M00 × G.M10)
    (j1 : R0.M1 →+ G.M01 × G.M11)
    (j01 : R0.M01 →+ G.Mv0 × G.Mv1)
    (q0 : G.Mh0 →+ R1.M0)
    (q1 : G.Mh1 →+ R1.M1)
    (q01 : G.Mhv →+ R1.M01),
    -- R0 is the kernel of the horizontal Čech differential on V0, V1, V01
    (∀ (p : Polynomial k) (r : R0.M0),
      j0 (p • r) = (piRingMap k p • (j0 r).1, piRingMap k p • (j0 r).2)) ∧
    Function.Injective j0 ∧
    (∀ z : G.M00 × G.M10, (∃ r, j0 r = z) ↔ G.rh00 z.1 = G.rh10 z.2) ∧
    (∀ (p : Polynomial k) (r : R0.M1),
      j1 (p • r) = (piRingMap k p • (j1 r).1, piRingMap k p • (j1 r).2)) ∧
    Function.Injective j1 ∧
    (∀ z : G.M01 × G.M11, (∃ r, j1 r = z) ↔ G.rh01 z.1 = G.rh11 z.2) ∧
    (∀ (p : LaurentPolynomial k) (r : R0.M01),
      j01 (p • r) = (piRingMapV k p • (j01 r).1, piRingMapV k p • (j01 r).2)) ∧
    Function.Injective j01 ∧
    (∀ z : G.Mv0 × G.Mv1, (∃ r, j01 r = z) ↔ G.rhvV0 z.1 = G.rhvV1 z.2) ∧
    (∀ r : R0.M0, j01 (R0.res0 r) = (G.rv00 (j0 r).1, G.rv10 (j0 r).2)) ∧
    (∀ r : R0.M1, j01 (R0.res1 r) = (G.rv01 (j1 r).1, G.rv11 (j1 r).2)) ∧
    -- R1 is the cokernel of the horizontal Čech differential on V0, V1, V01
    (∀ (p : Polynomial k) (x : G.Mh0), q0 (piRingMapH k p • x) = p • q0 x) ∧
    Function.Surjective q0 ∧
    (∀ x : G.Mh0, q0 x = 0 ↔ ∃ (m0 : G.M00) (m1 : G.M10), G.rh00 m0 - G.rh10 m1 = x) ∧
    (∀ (p : Polynomial k) (x : G.Mh1), q1 (piRingMapH k p • x) = p • q1 x) ∧
    Function.Surjective q1 ∧
    (∀ x : G.Mh1, q1 x = 0 ↔ ∃ (m0 : G.M01) (m1 : G.M11), G.rh01 m0 - G.rh11 m1 = x) ∧
    (∀ (p : LaurentPolynomial k) (x : G.Mhv), q01 (piRingMapHV k p • x) = p • q01 x) ∧
    Function.Surjective q01 ∧
    (∀ x : G.Mhv, q01 x = 0 ↔ ∃ (m0 : G.Mv0) (m1 : G.Mv1), G.rhvV0 m0 - G.rhvV1 m1 = x) ∧
    (∀ x : G.Mh0, R1.res0 (q0 x) = q01 (G.rhvH0 x)) ∧
    (∀ x : G.Mh1, R1.res1 (q1 x) = q01 (G.rhvH1 x))

/-- MO 369050: For locally free sheaves `E, F` on `X = ℙ¹_k` with `RHom(E, F) = k ⊕ k[-1]` and
a locally free family `ℱ` on `X × ℙ¹_k` with `i_s^* ℱ ≅ F` for every `s ∈ ℙ¹_k`, is the class
`[π^* Rπ_* RHom(q^* E, ℱ) ⊗ q^* E] = [π^* R^0 π_* ℋom(q^* E, ℱ) ⊗ q^* E] -
 [π^* R^1 π_* ℋom(q^* E, ℱ) ⊗ q^* E]` always `0` in `K_0(X × ℙ¹_k)`? -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (E F : CohP1 k) (ℱ qE homEF : CohP1P1 k)
      (R0 R1 : CohP1 k) (piR0 piR1 T0 T1 : CohP1P1 k),
      IsLocallyFreeP1 E →
      IsLocallyFreeP1 F →
      IsLocallyFreeP1P1 ℱ →
      HasRHomKPlusKShift E F →
      (∀ s : P1Point k, IsFiberAt ℱ s F) →
      IsPullbackQ E qE →
      IsInternalHomP1P1 qE ℱ homEF →
      IsRPushforward homEF R0 R1 →
      IsPullbackPi R0 piR0 →
      IsPullbackPi R1 piR1 →
      IsTensorP1P1 piR0 qE T0 →
      IsTensorP1P1 piR1 qE T1 →
      k0Class T0 - k0Class T1 = 0 := by
  sorry

end OMA.S_mo_369050
