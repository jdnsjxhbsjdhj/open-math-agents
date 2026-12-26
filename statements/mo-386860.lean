import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Abelian

/-!
# Castelnuovo-Mumford regularity and wedge powers in positive characteristic

Source: https://mathoverflow.net/questions/386860

A vector bundle `F` on projective space `P^n` over a field `K` is `r`-regular (in the sense of
Castelnuovo-Mumford) if `H^i(P^n, F(r - i)) = 0` for all `i > 0`. In characteristic zero, if `F`
is `r`-regular then `Sym^k F` and `Lambda^k F` are `k * r`-regular because they are direct
summands of `F^{otimes k}`. This statement formalizes the question of whether the same conclusion
always holds for vector bundles on `P^n` over an algebraically closed field of prime
characteristic `p <= k`.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory

namespace OMA.S_mo_386860

/-- Homogeneous grading of the polynomial ring `K[X_0, ..., X_n]`. -/
abbrev polyGrading (K : Type) [Field K] (n : ℕ) :
    ℕ → Submodule K (MvPolynomial (Fin (n + 1)) K) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K

/-- Graded algebra instance on `K[X_0, ..., X_n]` by total degree. -/
noncomputable instance polyGradedAlgebra (K : Type) [Field K] (n : ℕ) :
    GradedAlgebra (polyGrading K n) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space `P^n_K = Proj K[X_0, ..., X_n]` over a field `K`. -/
noncomputable abbrev projSpace (K : Type) [Field K] (n : ℕ) : Scheme :=
  AlgebraicGeometry.Proj (polyGrading K n)

/-- Prime ideal instance on every homogeneous prime of `Proj K[X_0, ..., X_n]`. -/
instance homogeneousPointIsPrime {K : Type} [Field K] {n : ℕ}
    (x : ProjectiveSpectrum.top (polyGrading K n)) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- A dependent section on an open `U` of `P^n_K` is a homogeneous fraction of degree `m` if it is
given uniformly on `U` by `a / b` with `a` homogeneous of degree `i`, `b` homogeneous of degree
`j`, `i = j + m`, and `b` outside every homogeneous prime in `U`. -/
def IsTwistedFraction (K : Type) [Field K] (n : ℕ) (m : ℤ)
    {U : Opens (ProjectiveSpectrum.top (polyGrading K n))}
    (f : ∀ x : U, Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal) : Prop :=
  ∃ (i j : ℕ), (i : ℤ) = (j : ℤ) + m ∧
    ∃ (a b : MvPolynomial (Fin (n + 1)) K),
      a ∈ polyGrading K n i ∧ b ∈ polyGrading K n j ∧
      ∃ (hb : ∀ x : U, b ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl),
        ∀ x : U, f x = Localization.mk a ⟨b, hb x⟩

/-- The prelocal predicate of degree-`m` homogeneous fractions on `P^n_K`. -/
noncomputable def twistedFractionPrelocal (K : Type) [Field K] (n : ℕ) (m : ℤ) :
    TopCat.PrelocalPredicate (X := ProjectiveSpectrum.top (polyGrading K n))
      (fun x => Localization.AtPrime x.asHomogeneousIdeal.toIdeal) where
  pred f := IsTwistedFraction K n m f
  res {_ _} inc _ h :=
    let ⟨i, j, hij, a, b, ha, hb, hnin, hval⟩ := h
    ⟨i, j, hij, a, b, ha, hb, fun x => hnin (inc x), fun x => hval (inc x)⟩

/-- The local predicate of sections locally given by degree-`m` homogeneous fractions on `P^n_K`. -/
noncomputable def isLocallyTwistedFraction (K : Type) [Field K] (n : ℕ) (m : ℤ) :
    TopCat.LocalPredicate (X := ProjectiveSpectrum.top (polyGrading K n))
      (fun x => Localization.AtPrime x.asHomogeneousIdeal.toIdeal) :=
  (twistedFractionPrelocal K n m).sheafify

/-- Additive subgroup of sections of `O_{P^n_K}(m)` on an open `U`. -/
noncomputable def twistedSectionAddSubgroup (K : Type) [Field K] (n : ℕ) (m : ℤ)
    (U : Opens (ProjectiveSpectrum.top (polyGrading K n))) :
    AddSubgroup (∀ x : U, Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal) where
  carrier := {f | (isLocallyTwistedFraction K n m).pred f}
  zero_mem' x :=
    have hex : ∃ t : Fin (n + 1), MvPolynomial.X t ∉ x.1.asHomogeneousIdeal :=
      Classical.byContradiction fun h =>
        have hX : ∀ t : Fin (n + 1), MvPolynomial.X t ∈ x.1.asHomogeneousIdeal.toIdeal :=
          fun t => Classical.not_not.mp (not_exists.mp h t)
        have hmon : ∀ (d : Fin (n + 1) →₀ ℕ) (c : K), d ≠ 0 →
            MvPolynomial.monomial d c ∈ x.1.asHomogeneousIdeal.toIdeal :=
          fun d c hd =>
            let ⟨t, ht⟩ : ∃ t : Fin (n + 1), d t ≠ 0 :=
              Classical.byContradiction fun ha =>
                hd (Finsupp.ext fun t => Classical.not_not.mp (not_exists.mp ha t))
            have hsplit : Finsupp.single t 1 + (d - Finsupp.single t 1) = d :=
              Finsupp.ext fun s =>
                Nat.add_sub_cancel' (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ht) s)
            have hmul : MvPolynomial.X t * MvPolynomial.monomial (d - Finsupp.single t 1) c =
                MvPolynomial.monomial d c :=
              MvPolynomial.monomial_mul.trans
                (congrArg₂ (fun e a => MvPolynomial.monomial e a) hsplit (one_mul c))
            hmul ▸ Ideal.mul_mem_right _ x.1.asHomogeneousIdeal.toIdeal (hX t)
        x.1.not_irrelevant_le fun p hp =>
          have hp0 : MvPolynomial.coeff 0 p = 0 :=
            have hproj : MvPolynomial.homogeneousComponent 0 p = 0 :=
              (MvPolynomial.decomposition.decompose'_apply p 0).symm.trans
                ((HomogeneousIdeal.mem_irrelevant_iff (polyGrading K n) p).mp hp)
            have hmem0 : (0 : Fin (n + 1) →₀ ℕ).degree = 0 := rfl
            ((if_pos hmem0).symm.trans
              (MvPolynomial.coeff_homogeneousComponent 0 p 0).symm).trans
              ((congrArg (MvPolynomial.coeff 0) hproj).trans (MvPolynomial.coeff_zero 0))
          p.as_sum ▸ Submodule.sum_mem x.1.asHomogeneousIdeal.toIdeal fun d _ =>
            dite (d = 0)
              (fun hd0 => hd0 ▸ hp0 ▸
                (MvPolynomial.monomial_zero (R := K) (s := (0 : Fin (n + 1) →₀ ℕ))).symm ▸
                  Submodule.zero_mem x.1.asHomogeneousIdeal.toIdeal)
              (fun hd0 => hmon d (MvPolynomial.coeff d p) hd0)
    let ⟨t, ht⟩ := hex
    let W : Opens (ProjectiveSpectrum.top (polyGrading K n)) :=
      U ⊓ ProjectiveSpectrum.basicOpen (polyGrading K n) (MvPolynomial.X t)
    have hXpow : MvPolynomial.X t ^ (-m).toNat ∈ polyGrading K n (-m).toNat :=
      (MvPolynomial.mem_homogeneousSubmodule (-m).toNat _).mpr
        (Eq.mp (congrArg ((MvPolynomial.X t ^ (-m).toNat).IsHomogeneous ·) (one_mul (-m).toNat))
          ((MvPolynomial.isHomogeneous_X K t).pow (-m).toNat))
    have hij : (m.toNat : ℤ) = ((-m).toNat : ℤ) + m :=
      (sub_eq_iff_eq_add.mp (Int.toNat_sub_toNat_neg m)).trans (Int.add_comm m _)
    ⟨W, ⟨x.2, ht⟩, homOfLE inf_le_left, m.toNat, (-m).toNat, hij,
      0, MvPolynomial.X t ^ (-m).toNat, Submodule.zero_mem _, hXpow,
      fun y => y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem y.2.2 (-m).toNat,
      fun _ => (Localization.mk_zero _).symm⟩
  add_mem' hf hg x :=
    let ⟨Vf, hxf, incf, i₁, j₁, hij₁, a₁, b₁, ha₁, hb₁, hninf, hvf⟩ := hf x
    let ⟨Vg, hxg, _, i₂, j₂, hij₂, a₂, b₂, ha₂, hb₂, hning, hvg⟩ := hg x
    have hdeg : j₂ + i₁ = j₁ + i₂ :=
      Int.ofNat.inj
        ((Int.natCast_add j₂ i₁).trans
          ((congrArg ((j₂ : ℤ) + ·) hij₁).trans
            ((add_left_comm (j₂ : ℤ) (j₁ : ℤ) m).trans
              ((congrArg ((j₁ : ℤ) + ·) hij₂.symm).trans
                (Int.natCast_add j₁ i₂).symm))))
    have hsum : ((j₁ + i₂ : ℕ) : ℤ) = ((j₁ + j₂ : ℕ) : ℤ) + m :=
      (Int.natCast_add j₁ i₂).trans
        ((congrArg ((j₁ : ℤ) + ·) hij₂).trans
          ((add_assoc (j₁ : ℤ) (j₂ : ℤ) m).symm.trans
            (congrArg (· + m) (Int.natCast_add j₁ j₂).symm)))
    ⟨Vf ⊓ Vg, ⟨hxf, hxg⟩, homOfLE inf_le_left ≫ incf, j₁ + i₂, j₁ + j₂, hsum,
      b₁ * a₂ + b₂ * a₁, b₁ * b₂, Submodule.add_mem _ (hb₁.mul ha₂) (hdeg ▸ hb₂.mul ha₁),
      hb₁.mul hb₂,
      fun y => Submonoid.mul_mem _ (hninf ⟨y.1, y.2.1⟩) (hning ⟨y.1, y.2.2⟩),
      fun y =>
        (congrArg₂ (· + ·) (hvf ⟨y.1, y.2.1⟩) (hvg ⟨y.1, y.2.2⟩)).trans
          (Localization.add_mk a₁ ⟨b₁, hninf ⟨y.1, y.2.1⟩⟩ a₂ ⟨b₂, hning ⟨y.1, y.2.2⟩⟩)⟩
  neg_mem' hf x :=
    let ⟨V, hx, inc, i, j, hij, a, b, ha, hb, hnin, hv⟩ := hf x
    ⟨V, hx, inc, i, j, hij, -a, b, Submodule.neg_mem _ ha, hb, hnin,
      fun y => (congrArg Neg.neg (hv y)).trans (Localization.neg_mk a ⟨b, hnin y⟩)⟩

/-- Module structure on sections of `O_{P^n_K}(m)` over the structure ring on `U`. -/
noncomputable instance twistedSectionModule (K : Type) [Field K] (n : ℕ) (m : ℤ)
    (U : ((projSpace K n).Opens)ᵒᵖ) :
    Module ((projSpace K n).ringCatSheaf.obj.obj U)
      (twistedSectionAddSubgroup K n m U.unop) where
  smul r f :=
    ⟨fun x => (r.1 x).val * f.1 x, fun x =>
      let ⟨Vr, hxr, incr, k, cr, sr, hniner, hvr⟩ := r.2 x
      let ⟨Vf, hxf, _, i, j, hij, a, b, ha, hb, hninf, hvf⟩ := f.2 x
      have hsum : ((k + i : ℕ) : ℤ) = ((k + j : ℕ) : ℤ) + m :=
        (Int.natCast_add k i).trans
          ((congrArg ((k : ℤ) + ·) hij).trans
            ((add_assoc (k : ℤ) (j : ℤ) m).symm.trans
              (congrArg (· + m) (Int.natCast_add k j).symm)))
      ⟨Vr ⊓ Vf, ⟨hxr, hxf⟩, homOfLE inf_le_left ≫ incr, k + i, k + j, hsum,
        cr.1 * a, sr.1 * b, cr.2.mul ha, sr.2.mul hb,
        fun y => Submonoid.mul_mem _ (hniner ⟨y.1, y.2.1⟩) (hninf ⟨y.1, y.2.2⟩),
        fun y =>
          (congrArg₂ (· * ·) (congrArg HomogeneousLocalization.val (hvr ⟨y.1, y.2.1⟩))
            (hvf ⟨y.1, y.2.2⟩)).trans
            (Localization.mk_mul cr.1 a ⟨sr.1, hniner ⟨y.1, y.2.1⟩⟩ ⟨b, hninf ⟨y.1, y.2.2⟩⟩)⟩⟩
  one_smul f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) HomogeneousLocalization.val_one).trans (one_mul (f.1 x)))
  mul_smul r s f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) (HomogeneousLocalization.val_mul (r.1 x) (s.1 x))).trans
      (mul_assoc (r.1 x).val (s.1 x).val (f.1 x)))
  smul_zero r := Subtype.ext (funext fun x => mul_zero (r.1 x).val)
  smul_add r f g := Subtype.ext (funext fun x => mul_add (r.1 x).val (f.1 x) (g.1 x))
  add_smul r s f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) (HomogeneousLocalization.val_add (r.1 x) (s.1 x))).trans
      (add_mul (r.1 x).val (s.1 x).val (f.1 x)))
  zero_smul f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) HomogeneousLocalization.val_zero).trans (zero_mul (f.1 x)))

/-- The presheaf of degree-`m` locally twisted fractions on `P^n_K`. -/
noncomputable def serreTwistPresheaf (K : Type) [Field K] (n : ℕ) (m : ℤ) :
    PresheafOfModules (projSpace K n).ringCatSheaf.obj where
  obj U := ModuleCat.of ((projSpace K n).ringCatSheaf.obj.obj U)
    (twistedSectionAddSubgroup K n m U.unop)
  map {_ V} inc := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((projSpace K n).ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of ((projSpace K n).ringCatSheaf.obj.obj V)
        (twistedSectionAddSubgroup K n m V.unop)))
    { toFun := fun f => ⟨fun x => f.1 (inc.unop x),
        (isLocallyTwistedFraction K n m).toPrelocalPredicate.res inc.unop f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Serre twisting sheaf `O_{P^n_K}(m)` on `P^n_K` as an `O_{P^n_K}`-module. -/
noncomputable def serreTwist (K : Type) [Field K] (n : ℕ) (m : ℤ) : (projSpace K n).Modules where
  val := serreTwistPresheaf K n m
  isSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := (projSpace K n).toTopCat)
      (CategoryTheory.forget AddCommGrpCat) (serreTwistPresheaf K n m).presheaf).mpr
      (TopCat.subpresheafToTypes.isSheaf (isLocallyTwistedFraction K n m))

/-- Tensor product `F otimes_{O_X} G` of two `O_X`-modules on a scheme `X`. -/
noncomputable def tensorMod {X : Scheme} (F G : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (F.val ⊗ G.val : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat))

/-- The Serre twist `F(m) = F otimes_{O_{P^n_K}} O_{P^n_K}(m)` of an `O_{P^n_K}`-module `F`. -/
noncomputable def twist (K : Type) [Field K] (n : ℕ) (F : (projSpace K n).Modules) (m : ℤ) :
    (projSpace K n).Modules :=
  tensorMod F (serreTwist K n m)

/-- A finite locally free `O_X`-module (algebraic vector bundle) of constant finite rank on `X`. -/
def IsVectorBundle {X : Scheme} (F : X.Modules) : Prop :=
  ∃ d : ℕ, ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free (R := (U : Scheme).ringCatSheaf) (Fin d))

/-- Commutative ring instance on `X.ringCatSheaf.obj.obj U` inherited from `X.presheaf.obj U`. -/
instance schemeRingObjCommRing (X : Scheme) (U : X.Opensᵒᵖ) :
    CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing (X.presheaf.obj U))

/-- Semilinear map between degree-`k` powers of generating submodules induced by a compatible
ring homomorphism between algebras. -/
def powSubmoduleSemiMap {R S A B : Type} [CommRing R] [CommRing S]
    [Ring A] [Algebra R A] [Ring B] [Algebra S B]
    (σ : R →+* S) (φ : A →+* B)
    (hcomm : ∀ r : R, φ (algebraMap R A r) = algebraMap S B (σ r))
    (S₁ : Submodule R A) (T₁ : Submodule S B) (h₁ : ∀ x ∈ S₁, φ x ∈ T₁)
    (k : ℕ) : ↥(S₁ ^ k) →ₛₗ[σ] ↥(T₁ ^ k) :=
  have hmem : ∀ (j : ℕ) {z : A}, z ∈ S₁ ^ j → φ z ∈ T₁ ^ j :=
    Nat.rec
      (fun {_} hz =>
        let ⟨r, hr⟩ := Submodule.mem_one.mp hz
        (pow_zero T₁).symm ▸ Submodule.mem_one.mpr ⟨σ r, (hcomm r).symm.trans (congrArg φ hr)⟩)
      (fun d ih {_} hz =>
        have hz' : _ ∈ S₁ ^ d * S₁ := pow_succ S₁ d ▸ hz
        have hmul : ∀ w ∈ S₁ ^ d * S₁, φ w ∈ T₁ ^ d * T₁ := fun _ hzw =>
          Submodule.mul_induction_on'
            (fun u hu v hv => Eq.mp (congrArg (· ∈ T₁ ^ d * T₁) (φ.map_mul u v).symm)
              (Submodule.mul_mem_mul (ih hu) (h₁ v hv)))
            (fun u _ v _ hu hv => Eq.mp (congrArg (· ∈ T₁ ^ d * T₁) (φ.map_add u v).symm)
              (Submodule.add_mem _ hu hv)) hzw
        (pow_succ T₁ d).symm ▸ hmul _ hz')
  { toFun := fun z => ⟨φ z.1, hmem k z.2⟩
    map_add' := fun u v => Subtype.ext (φ.map_add u.1 v.1)
    map_smul' := fun r u => Subtype.ext
      ((congrArg φ (Algebra.smul_def r u.1)).trans
        ((φ.map_mul _ u.1).trans
          ((congrArg (· * φ u.1) (hcomm r)).trans
            (Algebra.smul_def (σ r) (φ u.1)).symm))) }

/-- Restriction map of an `O_X`-module `F` viewed as a semilinear map over the ring restriction. -/
noncomputable def presheafSemiMap {X : Scheme} (F : X.Modules) {U V : X.Opensᵒᵖ} (inc : U ⟶ V) :
    (F.val.obj U : Type) →ₛₗ[(X.ringCatSheaf.obj.map inc).hom] (F.val.obj V : Type) where
  toFun := F.val.map inc
  map_add' := map_add (F.val.map inc).hom
  map_smul' r x := PresheafOfModules.map_smul F.val inc r x

/-- The `k`-th symmetric power `Sym^k_R(M)` of an `R`-module `M`, defined as the degree-`k`
homogeneous submodule of `SymmetricAlgebra R M`. -/
def symPowerMod (R : Type) [CommRing R] (k : ℕ) (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R (SymmetricAlgebra R M) :=
  LinearMap.range (SymmetricAlgebra.ι R M) ^ k

/-- Ring homomorphism `Sym_R(M) →+* Sym_S(N)` induced by a `σ`-semilinear map `M → N`. -/
noncomputable def symRingMap {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) : SymmetricAlgebra R M →+* SymmetricAlgebra S N :=
  let _ : Algebra R (SymmetricAlgebra S N) :=
    RingHom.toAlgebra ((algebraMap S (SymmetricAlgebra S N)).comp σ)
  (SymmetricAlgebra.lift
    { toFun := fun x => SymmetricAlgebra.ι S N (f x)
      map_add' := fun x y => (congrArg (SymmetricAlgebra.ι S N) (f.map_add x y)).trans
        (map_add (SymmetricAlgebra.ι S N) (f x) (f y))
      map_smul' := fun r x => (congrArg (SymmetricAlgebra.ι S N) (f.map_smulₛₗ r x)).trans
        ((map_smul (SymmetricAlgebra.ι S N) (σ r) (f x)).trans
          (Algebra.smul_def (σ r) (SymmetricAlgebra.ι S N (f x)))) }).toRingHom

/-- Induced semilinear map `Sym^k_R(M) →ₛₗ[σ] Sym^k_S(N)`. -/
noncomputable def symPowerMap {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (k : ℕ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) : symPowerMod R k M →ₛₗ[σ] symPowerMod S k N :=
  let _ : Algebra R (SymmetricAlgebra S N) :=
    RingHom.toAlgebra ((algebraMap S (SymmetricAlgebra S N)).comp σ)
  have hι : ∀ x, symRingMap σ f (SymmetricAlgebra.ι R M x) = SymmetricAlgebra.ι S N (f x) :=
    SymmetricAlgebra.lift_ι_apply _
  powSubmoduleSemiMap σ (symRingMap σ f) (AlgHom.commutes _)
    (LinearMap.range (SymmetricAlgebra.ι R M)) (LinearMap.range (SymmetricAlgebra.ι S N))
    (fun _ ⟨x, hx⟩ => hx ▸ (hι x).symm ▸ ⟨f x, rfl⟩) k

/-- Presheaf of `k`-th symmetric powers of an `O_X`-module `F`. -/
noncomputable def symPowerPresheaf {X : Scheme} (F : X.Modules) (k : ℕ) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U)
    (symPowerMod (X.ringCatSheaf.obj.obj U) k (F.val.obj U))
  map {_ V} inc :=
    let g := symPowerMap (X.ringCatSheaf.obj.map inc).hom k (presheafSemiMap F inc)
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V)
        (symPowerMod (X.ringCatSheaf.obj.obj V) k (F.val.obj V))))
      { toFun := g.toFun, map_add' := g.map_add', map_smul' := g.map_smul' }
  map_id U :=
    let σ := (X.ringCatSheaf.obj.map (𝟙 U)).hom
    have hgen : ∀ {S : Type} [CommRing S] (τ : X.ringCatSheaf.obj.obj U →+* S)
        {N : Type} [AddCommGroup N] [Module S N] (g : (F.val.obj U : Type) →ₛₗ[τ] N) r,
        symRingMap τ g (algebraMap _ _ r) = algebraMap S _ (τ r) :=
      fun {S} _ τ {N} _ _ _ r =>
        let _ : Algebra (X.ringCatSheaf.obj.obj U) (SymmetricAlgebra S N) :=
          RingHom.toAlgebra ((algebraMap S _).comp τ)
        AlgHom.commutes _ r
    have hcomm : ∀ r, symRingMap σ (presheafSemiMap F (𝟙 U)) (algebraMap _ _ r) =
        algebraMap _ _ r := fun r =>
      (hgen σ (presheafSemiMap F (𝟙 U)) r).trans
        (congrArg (algebraMap (X.ringCatSheaf.obj.obj U) _)
          (RingHom.congr_fun (congrArg RingCat.Hom.hom (X.ringCatSheaf.obj.map_id U)) r))
    have hι : ∀ x, symRingMap σ (presheafSemiMap F (𝟙 U)) (SymmetricAlgebra.ι _ _ x) =
        SymmetricAlgebra.ι _ _ x := fun x =>
      (let _ : Algebra (X.ringCatSheaf.obj.obj U)
          (SymmetricAlgebra (X.ringCatSheaf.obj.obj U) (F.val.obj U)) :=
        RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj U) _).comp σ)
      SymmetricAlgebra.lift_ι_apply _ x).trans
        (congrArg (SymmetricAlgebra.ι (X.ringCatSheaf.obj.obj U) (F.val.obj U))
          (show presheafSemiMap F (𝟙 U) x = x from ConcreteCategory.congr_hom (F.val.map_id U) x))
    have hid : symRingMap σ (presheafSemiMap F (𝟙 U)) = RingHom.id _ :=
      congrArg AlgHom.toRingHom
        (SymmetricAlgebra.algHom_ext
          (F := { toRingHom := symRingMap σ (presheafSemiMap F (𝟙 U)), commutes' := hcomm })
          (G := AlgHom.id (X.ringCatSheaf.obj.obj U) _)
          (LinearMap.ext hι))
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (RingHom.congr_fun hid z.1))
  map_comp {_ V W} f g :=
    let σf := (X.ringCatSheaf.obj.map f).hom
    let σg := (X.ringCatSheaf.obj.map g).hom
    let σfg := (X.ringCatSheaf.obj.map (f ≫ g)).hom
    have hcf : ∀ r, symRingMap σf (presheafSemiMap F f) (algebraMap _ _ r) =
        algebraMap _ _ (σf r) :=
      let _ : Algebra _ (SymmetricAlgebra (X.ringCatSheaf.obj.obj V) (F.val.obj V)) :=
        RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj V) _).comp σf)
      AlgHom.commutes _
    have hιf : ∀ x, symRingMap σf (presheafSemiMap F f) (SymmetricAlgebra.ι _ _ x) =
        SymmetricAlgebra.ι _ _ (presheafSemiMap F f x) :=
      let _ : Algebra _ (SymmetricAlgebra (X.ringCatSheaf.obj.obj V) (F.val.obj V)) :=
        RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj V) _).comp σf)
      SymmetricAlgebra.lift_ι_apply _
    have hcg : ∀ r, symRingMap σg (presheafSemiMap F g) (algebraMap _ _ r) =
        algebraMap _ _ (σg r) :=
      let _ : Algebra _ (SymmetricAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
        RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σg)
      AlgHom.commutes _
    have hιg : ∀ x, symRingMap σg (presheafSemiMap F g) (SymmetricAlgebra.ι _ _ x) =
        SymmetricAlgebra.ι _ _ (presheafSemiMap F g x) :=
      let _ : Algebra _ (SymmetricAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
        RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σg)
      SymmetricAlgebra.lift_ι_apply _
    let _ : Algebra _ (SymmetricAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
      RingHom.toAlgebra ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σfg)
    have hcomp : symRingMap σfg (presheafSemiMap F (f ≫ g)) =
        (symRingMap σg (presheafSemiMap F g)).comp (symRingMap σf (presheafSemiMap F f)) :=
      congrArg AlgHom.toRingHom
        (SymmetricAlgebra.algHom_ext
          (F := { toRingHom := symRingMap σfg (presheafSemiMap F (f ≫ g))
                  commutes' := AlgHom.commutes _ })
          (G := { toRingHom := (symRingMap σg (presheafSemiMap F g)).comp
                    (symRingMap σf (presheafSemiMap F f))
                  commutes' := fun r =>
                    (congrArg (symRingMap σg (presheafSemiMap F g)) (hcf r)).trans
                      ((hcg (σf r)).trans (congrArg (algebraMap _ _)
                        (RingHom.congr_fun
                          (congrArg RingCat.Hom.hom
                            (X.ringCatSheaf.obj.map_comp f g)).symm r))) })
          (LinearMap.ext fun x => (SymmetricAlgebra.lift_ι_apply _ x).trans
            ((congrArg (SymmetricAlgebra.ι (X.ringCatSheaf.obj.obj W) (F.val.obj W))
              (show presheafSemiMap F (f ≫ g) x = presheafSemiMap F g (presheafSemiMap F f x) from
                F.val.map_comp_apply f g x)).trans
              ((hιg (presheafSemiMap F f x)).symm.trans
                (congrArg (symRingMap σg (presheafSemiMap F g)) (hιf x).symm)))))
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (RingHom.congr_fun hcomp z.1))

/-- The `k`-th symmetric power `Sym^k F` of an `O_X`-module `F`. -/
noncomputable def symPower {X : Scheme} (F : X.Modules) (k : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (symPowerPresheaf F k)

/-- Ring homomorphism `ExteriorAlgebra R M →+* ExteriorAlgebra S N` from a semilinear map. -/
noncomputable def wedgeRingMap {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) : ExteriorAlgebra R M →+* ExteriorAlgebra S N :=
  let _ : Algebra R (ExteriorAlgebra S N) :=
    RingHom.toAlgebra' ((algebraMap S (ExteriorAlgebra S N)).comp σ)
      fun r z => Algebra.commutes (σ r) z
  let fR : M →ₗ[R] ExteriorAlgebra S N :=
    { toFun := fun x => ExteriorAlgebra.ι S (f x)
      map_add' := fun x y => (congrArg (ExteriorAlgebra.ι S) (f.map_add x y)).trans
        (map_add (ExteriorAlgebra.ι S) (f x) (f y))
      map_smul' := fun r x => (congrArg (ExteriorAlgebra.ι S) (f.map_smulₛₗ r x)).trans
        ((map_smul (ExteriorAlgebra.ι S) (σ r) (f x)).trans
          (Algebra.smul_def (σ r) (ExteriorAlgebra.ι S (f x)))) }
  (ExteriorAlgebra.lift R ⟨fR, fun x => ExteriorAlgebra.ι_sq_zero (f x)⟩).toRingHom

/-- Induced semilinear map `⋀[R]^k M →ₛₗ[σ] ⋀[S]^k N`. -/
noncomputable def wedgePowerMap {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (k : ℕ)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) : (⋀[R]^k M) →ₛₗ[σ] (⋀[S]^k N) :=
  let _ : Algebra R (ExteriorAlgebra S N) :=
    RingHom.toAlgebra' ((algebraMap S (ExteriorAlgebra S N)).comp σ)
      fun r z => Algebra.commutes (σ r) z
  have hι : ∀ x, wedgeRingMap σ f (ExteriorAlgebra.ι R x) = ExteriorAlgebra.ι S (f x) :=
    ExteriorAlgebra.lift_ι_apply _ _ _
  powSubmoduleSemiMap σ (wedgeRingMap σ f) (AlgHom.commutes _)
    (LinearMap.range (ExteriorAlgebra.ι R (M := M)))
    (LinearMap.range (ExteriorAlgebra.ι S (M := N)))
    (fun _ ⟨x, hx⟩ => hx ▸ (hι x).symm ▸ ⟨f x, rfl⟩) k

/-- Presheaf of `k`-th exterior powers of an `O_X`-module `F`. -/
noncomputable def wedgePowerPresheaf {X : Scheme} (F : X.Modules) (k : ℕ) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U)
    (⋀[(X.ringCatSheaf.obj.obj U)]^k (F.val.obj U))
  map {_ V} inc :=
    let g := wedgePowerMap (X.ringCatSheaf.obj.map inc).hom k (presheafSemiMap F inc)
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V)
        (⋀[(X.ringCatSheaf.obj.obj V)]^k (F.val.obj V))))
      { toFun := g.toFun, map_add' := g.map_add', map_smul' := g.map_smul' }
  map_id U :=
    let σ := (X.ringCatSheaf.obj.map (𝟙 U)).hom
    have hgen : ∀ {S : Type} [CommRing S] (τ : X.ringCatSheaf.obj.obj U →+* S)
        {N : Type} [AddCommGroup N] [Module S N] (g : (F.val.obj U : Type) →ₛₗ[τ] N) r,
        wedgeRingMap τ g (algebraMap _ _ r) = algebraMap S _ (τ r) :=
      fun {S} _ τ {N} _ _ _ r =>
        let _ : Algebra (X.ringCatSheaf.obj.obj U) (ExteriorAlgebra S N) :=
          RingHom.toAlgebra' ((algebraMap S _).comp τ) fun s z => Algebra.commutes (τ s) z
        AlgHom.commutes _ r
    have hcomm : ∀ r, wedgeRingMap σ (presheafSemiMap F (𝟙 U)) (algebraMap _ _ r) =
        algebraMap _ _ r := fun r =>
      (hgen σ (presheafSemiMap F (𝟙 U)) r).trans
        (congrArg (algebraMap (X.ringCatSheaf.obj.obj U) _)
          (RingHom.congr_fun (congrArg RingCat.Hom.hom (X.ringCatSheaf.obj.map_id U)) r))
    have hι : ∀ x, wedgeRingMap σ (presheafSemiMap F (𝟙 U)) (ExteriorAlgebra.ι _ x) =
        ExteriorAlgebra.ι _ x := fun x =>
      (let _ : Algebra (X.ringCatSheaf.obj.obj U)
          (ExteriorAlgebra (X.ringCatSheaf.obj.obj U) (F.val.obj U)) :=
        RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj U) _).comp σ)
          fun s z => Algebra.commutes (σ s) z
      ExteriorAlgebra.lift_ι_apply _ _ _ x).trans
        (congrArg (ExteriorAlgebra.ι (X.ringCatSheaf.obj.obj U))
          (show presheafSemiMap F (𝟙 U) x = x from ConcreteCategory.congr_hom (F.val.map_id U) x))
    have hid : wedgeRingMap σ (presheafSemiMap F (𝟙 U)) = RingHom.id _ :=
      congrArg AlgHom.toRingHom
        (CliffordAlgebra.hom_ext
          (f := { toRingHom := wedgeRingMap σ (presheafSemiMap F (𝟙 U)), commutes' := hcomm })
          (g := AlgHom.id (X.ringCatSheaf.obj.obj U) _)
          (LinearMap.ext hι))
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (RingHom.congr_fun hid z.1))
  map_comp {_ V W} f g :=
    let σf := (X.ringCatSheaf.obj.map f).hom
    let σg := (X.ringCatSheaf.obj.map g).hom
    let σfg := (X.ringCatSheaf.obj.map (f ≫ g)).hom
    have hcf : ∀ r, wedgeRingMap σf (presheafSemiMap F f) (algebraMap _ _ r) =
        algebraMap _ _ (σf r) :=
      let _ : Algebra _ (ExteriorAlgebra (X.ringCatSheaf.obj.obj V) (F.val.obj V)) :=
        RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj V) _).comp σf)
          fun r z => Algebra.commutes (σf r) z
      AlgHom.commutes _
    have hιf : ∀ x, wedgeRingMap σf (presheafSemiMap F f) (ExteriorAlgebra.ι _ x) =
        ExteriorAlgebra.ι _ (presheafSemiMap F f x) :=
      let _ : Algebra _ (ExteriorAlgebra (X.ringCatSheaf.obj.obj V) (F.val.obj V)) :=
        RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj V) _).comp σf)
          fun r z => Algebra.commutes (σf r) z
      ExteriorAlgebra.lift_ι_apply _ _ _
    have hcg : ∀ r, wedgeRingMap σg (presheafSemiMap F g) (algebraMap _ _ r) =
        algebraMap _ _ (σg r) :=
      let _ : Algebra _ (ExteriorAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
        RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σg)
          fun r z => Algebra.commutes (σg r) z
      AlgHom.commutes _
    have hιg : ∀ x, wedgeRingMap σg (presheafSemiMap F g) (ExteriorAlgebra.ι _ x) =
        ExteriorAlgebra.ι _ (presheafSemiMap F g x) :=
      let _ : Algebra _ (ExteriorAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
        RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σg)
          fun r z => Algebra.commutes (σg r) z
      ExteriorAlgebra.lift_ι_apply _ _ _
    let _ : Algebra _ (ExteriorAlgebra (X.ringCatSheaf.obj.obj W) (F.val.obj W)) :=
      RingHom.toAlgebra' ((algebraMap (X.ringCatSheaf.obj.obj W) _).comp σfg)
        fun r z => Algebra.commutes (σfg r) z
    have hcomp : wedgeRingMap σfg (presheafSemiMap F (f ≫ g)) =
        (wedgeRingMap σg (presheafSemiMap F g)).comp (wedgeRingMap σf (presheafSemiMap F f)) :=
      congrArg AlgHom.toRingHom
        (CliffordAlgebra.hom_ext
          (f := { toRingHom := wedgeRingMap σfg (presheafSemiMap F (f ≫ g))
                  commutes' := AlgHom.commutes _ })
          (g := { toRingHom := (wedgeRingMap σg (presheafSemiMap F g)).comp
                    (wedgeRingMap σf (presheafSemiMap F f))
                  commutes' := fun r =>
                    (congrArg (wedgeRingMap σg (presheafSemiMap F g)) (hcf r)).trans
                      ((hcg (σf r)).trans (congrArg (algebraMap _ _)
                        (RingHom.congr_fun
                          (congrArg RingCat.Hom.hom
                            (X.ringCatSheaf.obj.map_comp f g)).symm r))) })
          (LinearMap.ext fun x => (ExteriorAlgebra.lift_ι_apply _ _ _ x).trans
            ((congrArg (ExteriorAlgebra.ι (X.ringCatSheaf.obj.obj W))
              (show presheafSemiMap F (f ≫ g) x = presheafSemiMap F g (presheafSemiMap F f x) from
                F.val.map_comp_apply f g x)).trans
              ((hιg (presheafSemiMap F f x)).symm.trans
                (congrArg (wedgeRingMap σg (presheafSemiMap F g)) (hιf x).symm)))))
    ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext (RingHom.congr_fun hcomp z.1))

/-- The `k`-th exterior (wedge) power `Lambda^k F` of an `O_X`-module `F`. -/
noncomputable def wedgePower {X : Scheme} (F : X.Modules) (k : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (wedgePowerPresheaf F k)

/-- Derived-functor `Ext` instance on abelian sheaves on any `Type`-level topological space. -/
instance sheafAddCommGrpHasExt (X : TopCat.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives.{0} _

/-- Castelnuovo-Mumford `r`-regularity on `P^n_K`: `H^i(P^n_K, F(r - i)) = 0` for all `i > 0`. -/
def IsCMRegular (K : Type) [Field K] (n : ℕ) (F : (projSpace K n).Modules) (r : ℤ) : Prop :=
  ∀ i : ℕ, 0 < i →
    Subsingleton (Sheaf.H ((SheafOfModules.toSheaf _).obj (twist K n F (r - (i : ℤ)))) i)

/-- Do symmetric and wedge powers of an `r`-regular vector bundle on `P^n` over a field of prime
characteristic `p <= k` always remain `k * r`-regular? -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ), Nat.Prime p → CharP K p →
      ∀ (n k : ℕ), 0 < n → p ≤ k →
        ∀ (r : ℤ) (F : (projSpace K n).Modules),
          IsVectorBundle F →
          IsCMRegular K n F r →
          IsCMRegular K n (symPower F k) ((k : ℤ) * r) ∧
            IsCMRegular K n (wedgePower F k) ((k : ℤ) * r) := by
  sorry

end OMA.S_mo_386860
