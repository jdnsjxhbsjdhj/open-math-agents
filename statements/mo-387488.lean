import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.WittVector.Frobenius

/-!
# F-isocrystals defined via a lift of a scheme

Source: https://mathoverflow.net/questions/387488

Let `X = Spec R₀` be a smooth affine scheme over a finite field `k` of prime characteristic `p`,
let `W(k)` be the ring of `p`-typical Witt vectors of `k` with fraction field `K = W(k)[1/p]`, and
let `𝒳 = Spec A → Spec W(k)` be a smooth affine scheme-theoretic lift of `X` (`𝒳 ×_{W(k)} k ≅ X`)
equipped with a lift `F` of the absolute Frobenius endomorphism. Inverting `p` on `A` gives the
coordinate ring `A_K = A[1/p]` of the algebraic generic fiber `𝒳_K`, while passing to the `p`-adic
formal completion `𝔛 = Spf Â` and inverting `p` gives the `K`-affinoid coordinate ring
`Â_K = Â[1/p]` of the rigid-analytic generic fiber `𝔛_K` together with its module of continuous
differentials `Ω̂¹(𝔛 / W(k))[1/p]` and induced Frobenius lift `F̂_K`.

The question asks whether, for every such smooth affine scheme `X` over a finite field `k` and
smooth affine lift `(𝒳, F)` over `W(k)`, giving a vector bundle `ℰ` on `𝒳_K` with an integrable
connection and a horizontal isomorphism `F_K* ℰ ≅ ℰ` is equivalent to giving a convergent
`F`-isocrystal `𝒱` on `X` realized on `(𝔛_K, F̂_K)` (a vector bundle on `𝔛_K` with an integrable
connection and a horizontal isomorphism `F̂_K* 𝒱 ≅ 𝒱`, where convergence of the connection is
automatic from the Frobenius structure), via the canonical analytification (base-change) functor
along `A_K → Â_K`.
-/

namespace OMA.S_mo_387488

open scoped TensorProduct

section Connections

/-- Wrapper endowing an `R`-module `E` with scalar multiplication via `phi : S →+* R`, used to form
Frobenius pullback modules `phi* E = R ⊗_{R, phi} E`. -/
structure ScalarTwist {S R : Type} [CommRing S] [CommRing R] (phi : S →+* R) (E : Type) where
  of : E

instance scalarTwistAddCommGroup {S R : Type} [CommRing S] [CommRing R] (phi : S →+* R) (E : Type)
    [AddCommGroup E] : AddCommGroup (ScalarTwist phi E) where
  zero := ⟨0⟩
  add x y := ⟨x.of + y.of⟩
  neg x := ⟨-x.of⟩
  sub x y := ⟨x.of - y.of⟩
  nsmul n x := ⟨n • x.of⟩
  zsmul z x := ⟨z • x.of⟩
  add_assoc x y z := congrArg ScalarTwist.mk (add_assoc x.of y.of z.of)
  zero_add x := congrArg ScalarTwist.mk (zero_add x.of)
  add_zero x := congrArg ScalarTwist.mk (add_zero x.of)
  neg_add_cancel x := congrArg ScalarTwist.mk (neg_add_cancel x.of)
  add_comm x y := congrArg ScalarTwist.mk (add_comm x.of y.of)
  sub_eq_add_neg x y := congrArg ScalarTwist.mk (sub_eq_add_neg x.of y.of)
  nsmul_zero x := congrArg ScalarTwist.mk (zero_nsmul x.of)
  nsmul_succ n x := congrArg ScalarTwist.mk (succ_nsmul x.of n)
  zsmul_zero' x := congrArg ScalarTwist.mk (zero_zsmul x.of)
  zsmul_succ' n x := congrArg ScalarTwist.mk (SubNegMonoid.zsmul_succ' n x.of)
  zsmul_neg' n x := congrArg ScalarTwist.mk (SubNegMonoid.zsmul_neg' n x.of)

instance scalarTwistModule {S R : Type} [CommRing S] [CommRing R] (phi : S →+* R) (E : Type)
    [AddCommGroup E] [Module R E] : Module S (ScalarTwist phi E) where
  smul s x := ⟨phi s • x.of⟩
  one_smul x :=
    congrArg ScalarTwist.mk ((congrArg (· • x.of) phi.map_one).trans (one_smul R x.of))
  mul_smul s₁ s₂ x :=
    congrArg ScalarTwist.mk
      ((congrArg (· • x.of) (phi.map_mul s₁ s₂)).trans (mul_smul (phi s₁) (phi s₂) x.of))
  smul_zero s := congrArg ScalarTwist.mk (smul_zero (phi s))
  smul_add s x y := congrArg ScalarTwist.mk (smul_add (phi s) x.of y.of)
  add_smul s₁ s₂ x :=
    congrArg ScalarTwist.mk
      ((congrArg (· • x.of) (phi.map_add s₁ s₂)).trans (add_smul (phi s₁) (phi s₂) x.of))
  zero_smul x :=
    congrArg ScalarTwist.mk ((congrArg (· • x.of) phi.map_zero).trans (zero_smul R x.of))

/-- Linearization `phi* E = R ⊗_{R, phi} E →+ E`, `s ⊗ e ↦ s • frob e`, of a `phi`-semilinear
Frobenius map `frob : E →+ E` (which is left `R`-linear for `t • (⟨s⟩ ⊗ e) = ⟨t * s⟩ ⊗ e`, so its
bijectivity says `phi* E ≃ₗ[R] E`). -/
noncomputable def frobLinearize {R : Type} [CommRing R] (phi : R →+* R) {E : Type}
    [AddCommGroup E] [Module R E] (frob : E →+ E)
    (hsmul : ∀ (r : R) (e : E), frob (r • e) = phi r • frob e) :
    (ScalarTwist phi R ⊗[R] E) →+ E :=
  TensorProduct.liftAddHom
    ({ toFun := fun s =>
         { toFun := fun e => s.of • frob e
           map_zero' := (congrArg (s.of • ·) frob.map_zero).trans (smul_zero s.of)
           map_add' := fun e₁ e₂ =>
             (congrArg (s.of • ·) (frob.map_add e₁ e₂)).trans
               (smul_add s.of (frob e₁) (frob e₂)) }
       map_zero' := AddMonoidHom.ext fun e => zero_smul R (frob e)
       map_add' := fun s₁ s₂ => AddMonoidHom.ext fun e => add_smul s₁.of s₂.of (frob e) } :
      ScalarTwist phi R →+ E →+ E)
    fun r s e =>
      (mul_smul (phi r) s.of (frob e)).trans
        ((smul_comm (phi r) s.of (frob e)).trans (congrArg (s.of • ·) (hsmul r e).symm))

/-- Covariant derivative `∇_θ : E →+ E` obtained by contracting a connection `conn : E →+ E ⊗ Omega`
with an `R`-linear form `θ : Omega →ₗ[R] R`. -/
noncomputable def covDeriv {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {E : Type} [AddCommGroup E] [Module R E]
    (conn : E →+ (E ⊗[R] Omega)) (θ : Omega →ₗ[R] R) : E →+ E :=
  ((TensorProduct.rid R E).toLinearMap.comp (LinearMap.lTensor E θ)).toAddMonoidHom.comp conn

/-- Integrability (zero curvature: `[∇_{θ₁}, ∇_{θ₂}] = ∇_{[θ₁, θ₂]}`) of a connection `conn` with
respect to an exterior derivation `d : R →+ Omega`. -/
def IsIntegrable {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega] [Module R Omega]
    (d : R →+ Omega) {E : Type} [AddCommGroup E] [Module R E]
    (conn : E →+ (E ⊗[R] Omega)) : Prop :=
  ∀ θ₁ θ₂ θ₁₂ : Omega →ₗ[R] R,
    (∀ r : R, θ₁₂ (d r) = θ₁ (d (θ₂ (d r))) - θ₂ (d (θ₁ (d r)))) →
    ∀ e : E,
      covDeriv conn θ₁ (covDeriv conn θ₂ e) - covDeriv conn θ₂ (covDeriv conn θ₁ e) =
        covDeriv conn θ₁₂ e

/-- Horizontality of a `phi`-semilinear map `frob : E →+ E` for a connection `conn` relative to a
`phi`-semilinear differential `dPhi : Omega →+ Omega`: `conn ∘ frob = (frob ⊗ dPhi) ∘ conn`. -/
def IsFrobHorizontal {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega] [Module R Omega]
    (dPhi : Omega →+ Omega) {E : Type} [AddCommGroup E] [Module R E]
    (conn : E →+ (E ⊗[R] Omega)) (frob : E →+ E) : Prop :=
  ∀ frobT : (E ⊗[R] Omega) →+ (E ⊗[R] Omega),
    (∀ (e : E) (ω : Omega), frobT (e ⊗ₜ[R] ω) = frob e ⊗ₜ[R] dPhi ω) →
    ∀ e : E, conn (frob e) = frobT (conn e)

/-- A vector bundle (finitely generated projective `R`-module) equipped with an integrable
connection `conn` and a horizontal Frobenius isomorphism `phi* E ≅ E`. -/
structure FConnection (R : Type) [CommRing R] (Omega : Type) [AddCommGroup Omega] [Module R Omega]
    (d : R →+ Omega) (phi : R →+* R) (dPhi : Omega →+ Omega) where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [module : Module R Carrier]
  [finite : Module.Finite R Carrier]
  [projective : Module.Projective R Carrier]
  conn : Carrier →+ (Carrier ⊗[R] Omega)
  leibniz : ∀ (r : R) (e : Carrier), conn (r • e) = r • conn e + e ⊗ₜ[R] d r
  integrable : IsIntegrable d conn
  frob : Carrier →+ Carrier
  frob_smul : ∀ (r : R) (e : Carrier), frob (r • e) = phi r • frob e
  frob_bijective : Function.Bijective (frobLinearize phi frob frob_smul)
  frob_horizontal : IsFrobHorizontal dPhi conn frob

instance fConnAddCommGroup {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {d : R →+ Omega} {phi : R →+* R} {dPhi : Omega →+ Omega}
    (E : FConnection R Omega d phi dPhi) : AddCommGroup E.Carrier :=
  E.addCommGroup

instance fConnModule {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {d : R →+ Omega} {phi : R →+* R} {dPhi : Omega →+ Omega}
    (E : FConnection R Omega d phi dPhi) : Module R E.Carrier :=
  E.module

instance fConnFinite {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {d : R →+ Omega} {phi : R →+* R} {dPhi : Omega →+ Omega}
    (E : FConnection R Omega d phi dPhi) : Module.Finite R E.Carrier :=
  E.finite

instance fConnProjective {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {d : R →+ Omega} {phi : R →+* R} {dPhi : Omega →+ Omega}
    (E : FConnection R Omega d phi dPhi) : Module.Projective R E.Carrier :=
  E.projective

/-- A horizontal, Frobenius-compatible morphism between two `FConnection`s. -/
structure FConnectionHom {R : Type} [CommRing R] {Omega : Type} [AddCommGroup Omega]
    [Module R Omega] {d : R →+ Omega} {phi : R →+* R} {dPhi : Omega →+ Omega}
    (E₁ E₂ : FConnection R Omega d phi dPhi) where
  toLinearMap : E₁.Carrier →ₗ[R] E₂.Carrier
  map_conn :
    ∀ e : E₁.Carrier, E₂.conn (toLinearMap e) = LinearMap.rTensor Omega toLinearMap (E₁.conn e)
  map_frob : ∀ e : E₁.Carrier, toLinearMap (E₁.frob e) = E₂.frob (toLinearMap e)

end Connections

section SmoothLift

/-- A smooth affine scheme-theoretic lift `𝒳 = Spec A → Spec W(k)` of a smooth affine `k`-scheme
`X = Spec R₀` equipped with a lift `frob : A →+* A` of the absolute Frobenius endomorphism. -/
structure SmoothAffineFrobeniusLift (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k]
    [CharP k p] (R₀ : Type) [CommRing R₀] [Algebra k R₀] [Algebra.Smooth k R₀] where
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra (WittVector p k) A]
  [smooth : Algebra.Smooth (WittVector p k) A]
  specialFiber : (A ⧸ Ideal.span {(p : A)}) ≃+* R₀
  specialFiber_algebraMap :
    ∀ w : WittVector p k,
      specialFiber (Ideal.Quotient.mk (Ideal.span {(p : A)}) (algebraMap (WittVector p k) A w)) =
        algebraMap k R₀ (WittVector.constantCoeff w)
  frob : A →+* A
  frob_algebraMap :
    ∀ w : WittVector p k,
      frob (algebraMap (WittVector p k) A w) =
        algebraMap (WittVector p k) A (WittVector.frobenius w)
  frob_mod_p : ∀ a : A, (p : A) ∣ frob a - a ^ p

namespace SmoothAffineFrobeniusLift

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable {R₀ : Type} [CommRing R₀] [Algebra k R₀] [Algebra.Smooth k R₀]

instance instCommRingA (L : SmoothAffineFrobeniusLift p k R₀) : CommRing L.A := L.commRing

instance instAlgebraA (L : SmoothAffineFrobeniusLift p k R₀) : Algebra (WittVector p k) L.A :=
  L.algebra

instance instSmoothA (L : SmoothAffineFrobeniusLift p k R₀) :
    Algebra.Smooth (WittVector p k) L.A :=
  L.smooth

/-- The principal ideal `(p)` in `L.A` defining the `p`-adic topology on `𝒳 = Spec L.A`. -/
def pIdeal (L : SmoothAffineFrobeniusLift p k R₀) : Ideal L.A :=
  Ideal.span {(p : L.A)}

/-- Coordinate ring `A_K = A[1/p]` of the algebraic generic fiber `𝒳_K`. -/
abbrev AlgRing (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  Localization.Away (p : L.A)

/-- Coordinate ring `Â = lim_n A / p^n A` of the `p`-adic formal completion `𝔛 = Spf Â`. -/
abbrev FormalRing (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  AdicCompletion L.pIdeal L.A

/-- Affinoid coordinate ring `Â_K = Â[1/p]` of the rigid-analytic generic fiber `𝔛_K`. -/
abbrev RigRing (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  Localization.Away (p : L.FormalRing)

/-- Module of Kähler `1`-forms `Ω¹(𝒳_K / K) = Ω¹(A[1/p] / W(k))` on the algebraic generic fiber. -/
abbrev AlgOmega (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  KaehlerDifferential (WittVector p k) L.AlgRing

/-- Completed module of `1`-forms `Ω̂¹(𝔛 / W(k)) = lim_n Ω¹(A / W(k)) / p^n` on `𝔛`. -/
abbrev FormalOmega (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  AdicCompletion L.pIdeal (KaehlerDifferential (WittVector p k) L.A)

/-- Module of continuous `1`-forms `Ω¹_rig(𝔛_K / K) = Ω̂¹(𝔛 / W(k))[1/p]` on `𝔛_K`. -/
abbrev RigOmega (L : SmoothAffineFrobeniusLift p k R₀) : Type :=
  LocalizedModule (Submonoid.powers (p : L.FormalRing)) L.FormalOmega

/-- Exterior derivation `d : A_K →+ Ω¹(𝒳_K / K)` on the algebraic generic fiber. -/
noncomputable def algD (L : SmoothAffineFrobeniusLift p k R₀) : L.AlgRing →+ L.AlgOmega :=
  (KaehlerDifferential.D (WittVector p k) L.AlgRing).toAddMonoidHom

/-- Induced Frobenius endomorphism `F_K : A_K →+* A_K` on the algebraic generic fiber. -/
noncomputable def algFrob (L : SmoothAffineFrobeniusLift p k R₀) : L.AlgRing →+* L.AlgRing :=
  let g : L.A →+* L.AlgRing := (algebraMap L.A L.AlgRing).comp L.frob
  let hu : IsUnit (g (p : L.A)) :=
    Eq.ndrec (motive := IsUnit)
      (IsLocalization.Away.algebraMap_isUnit (S := L.AlgRing) (p : L.A))
      (map_natCast (algebraMap L.A L.AlgRing) p |>.trans (map_natCast g p).symm)
  IsLocalization.Away.lift (p : L.A) (g := g) hu

/-- Canonical analytification (completion) ring homomorphism `ι : A_K →+* Â_K`. -/
noncomputable def algToRig (L : SmoothAffineFrobeniusLift p k R₀) : L.AlgRing →+* L.RigRing :=
  let g : L.A →+* L.RigRing :=
    (algebraMap L.FormalRing L.RigRing).comp (algebraMap L.A L.FormalRing)
  let hu : IsUnit (g (p : L.A)) :=
    Eq.ndrec (motive := IsUnit)
      (IsLocalization.Away.algebraMap_isUnit (S := L.RigRing) (p : L.FormalRing))
      ((map_natCast (algebraMap L.FormalRing L.RigRing) p).trans (map_natCast g p).symm)
  IsLocalization.Away.lift (p : L.A) (g := g) hu

noncomputable instance instAlgebraAlgRig (L : SmoothAffineFrobeniusLift p k R₀) :
    Algebra L.AlgRing L.RigRing :=
  L.algToRig.toAlgebra

/-- Compatibility structure packaging the canonical induced maps on the rigid generic fiber
`(𝔛_K, F̂_K)` and differential modules: the continuous Frobenius lift `F̂_K : Â_K →+* Â_K`, the
continuous exterior derivation `d_rig : Â_K →+ Ω¹_rig`, the semilinear differentials
`dF_K : Ω¹(𝒳_K/K) →+ Ω¹(𝒳_K/K)` and `dF̂_K : Ω¹_rig →+ Ω¹_rig`, and the comparison map
`ι_Ω : Ω¹(𝒳_K/K) →+ Ω¹_rig`, all uniquely determined by their values on `A`, `Â`, and `Ω¹(A/W(k))`
(via `p`-adic continuity and inverting `p`). -/
structure InducedDifferentialData (L : SmoothAffineFrobeniusLift p k R₀) where
  algDPhi : L.AlgOmega →+ L.AlgOmega
  algDPhi_smul : ∀ (r : L.AlgRing) (ω : L.AlgOmega), algDPhi (r • ω) = L.algFrob r • algDPhi ω
  algDPhi_d : ∀ r : L.AlgRing, algDPhi (L.algD r) = L.algD (L.algFrob r)
  formalFrob : L.FormalRing →+* L.FormalRing
  formalFrob_eval :
    ∀ (n : ℕ) (x : L.FormalRing) (a : L.A),
      AdicCompletion.eval L.pIdeal L.A n x = Submodule.Quotient.mk a →
      AdicCompletion.eval L.pIdeal L.A n (formalFrob x) = Submodule.Quotient.mk (L.frob a)
  rigFrob : L.RigRing →+* L.RigRing
  rigFrob_algebraMap :
    ∀ x : L.FormalRing,
      rigFrob (algebraMap L.FormalRing L.RigRing x) =
        algebraMap L.FormalRing L.RigRing (formalFrob x)
  formalD : L.FormalRing →+ L.FormalOmega
  formalD_eval :
    ∀ (n : ℕ) (x : L.FormalRing) (a : L.A),
      AdicCompletion.eval L.pIdeal L.A n x = Submodule.Quotient.mk a →
      AdicCompletion.eval L.pIdeal (KaehlerDifferential (WittVector p k) L.A) n (formalD x) =
        Submodule.Quotient.mk (KaehlerDifferential.D (WittVector p k) L.A a)
  rigD : L.RigRing →+ L.RigOmega
  rigD_mk :
    ∀ (x : L.FormalRing) (s : Submonoid.powers (p : L.FormalRing)),
      rigD (Localization.mk x s) = LocalizedModule.mk (formalD x) s
  formalDPhi : L.FormalOmega →+ L.FormalOmega
  formalDPhi_eval :
    ∀ (n : ℕ) (ω : L.FormalOmega) (a b : L.A),
      AdicCompletion.eval L.pIdeal (KaehlerDifferential (WittVector p k) L.A) n ω =
        Submodule.Quotient.mk (a • KaehlerDifferential.D (WittVector p k) L.A b) →
      AdicCompletion.eval L.pIdeal (KaehlerDifferential (WittVector p k) L.A) n (formalDPhi ω) =
        Submodule.Quotient.mk
          (L.frob a • KaehlerDifferential.D (WittVector p k) L.A (L.frob b))
  rigDPhi : L.RigOmega →+ L.RigOmega
  rigDPhi_mk :
    ∀ (ω : L.FormalOmega) (s : Submonoid.powers (p : L.FormalRing)),
      rigDPhi (LocalizedModule.mk ω s) = LocalizedModule.mk (formalDPhi ω) s
  algToRigOmega : L.AlgOmega →+ L.RigOmega
  algToRigOmega_smul :
    ∀ (r : L.AlgRing) (ω : L.AlgOmega), algToRigOmega (r • ω) = L.algToRig r • algToRigOmega ω
  algToRigOmega_d : ∀ r : L.AlgRing, algToRigOmega (L.algD r) = rigD (L.algToRig r)

/-- Algebraic vector bundles on `𝒳_K` with integrable connection and horizontal
`F_K`-isomorphism. -/
abbrev AlgFConnection (L : SmoothAffineFrobeniusLift p k R₀)
    (D : L.InducedDifferentialData) : Type 1 :=
  FConnection L.AlgRing L.AlgOmega L.algD L.algFrob D.algDPhi

/-- Convergent `F`-isocrystals on `X` realized on the rigid generic fiber `(𝔛_K, F̂_K)`. -/
abbrev ConvergentFIsocrystal (L : SmoothAffineFrobeniusLift p k R₀)
    (D : L.InducedDifferentialData) : Type 1 :=
  FConnection L.RigRing L.RigOmega D.rigD D.rigFrob D.rigDPhi

/-- An `Â_K`-linear map `g : (Â_K ⊗_{A_K} E₁) →ₗ[Â_K] (Â_K ⊗_{A_K} E₂)` is a morphism between the
analytified convergent `F`-isocrystals of `E₁` and `E₂` (horizontal and Frobenius-compatible). -/
def IsAnalytifiedHom (L : SmoothAffineFrobeniusLift p k R₀) (D : L.InducedDifferentialData)
    (E₁ E₂ : L.AlgFConnection D)
    (g : (L.RigRing ⊗[L.AlgRing] E₁.Carrier) →ₗ[L.RigRing] (L.RigRing ⊗[L.AlgRing] E₂.Carrier)) :
    Prop :=
  (∀ (conn₁ : (L.RigRing ⊗[L.AlgRing] E₁.Carrier) →+
        ((L.RigRing ⊗[L.AlgRing] E₁.Carrier) ⊗[L.RigRing] L.RigOmega))
      (ext₁ : (E₁.Carrier ⊗[L.AlgRing] L.AlgOmega) →+
        ((L.RigRing ⊗[L.AlgRing] E₁.Carrier) ⊗[L.RigRing] L.RigOmega))
      (conn₂ : (L.RigRing ⊗[L.AlgRing] E₂.Carrier) →+
        ((L.RigRing ⊗[L.AlgRing] E₂.Carrier) ⊗[L.RigRing] L.RigOmega))
      (ext₂ : (E₂.Carrier ⊗[L.AlgRing] L.AlgOmega) →+
        ((L.RigRing ⊗[L.AlgRing] E₂.Carrier) ⊗[L.RigRing] L.RigOmega)),
    (∀ (e : E₁.Carrier) (ω : L.AlgOmega),
      ext₁ (e ⊗ₜ[L.AlgRing] ω) =
        ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.algToRigOmega ω) →
    (∀ (s : L.RigRing) (e : E₁.Carrier),
      conn₁ (s ⊗ₜ[L.AlgRing] e) =
        s • ext₁ (E₁.conn e) + ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.rigD s) →
    (∀ (e : E₂.Carrier) (ω : L.AlgOmega),
      ext₂ (e ⊗ₜ[L.AlgRing] ω) =
        ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.algToRigOmega ω) →
    (∀ (s : L.RigRing) (e : E₂.Carrier),
      conn₂ (s ⊗ₜ[L.AlgRing] e) =
        s • ext₂ (E₂.conn e) + ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.rigD s) →
    ∀ z : L.RigRing ⊗[L.AlgRing] E₁.Carrier,
      conn₂ (g z) = LinearMap.rTensor L.RigOmega g (conn₁ z)) ∧
  (∀ (frob₁ : (L.RigRing ⊗[L.AlgRing] E₁.Carrier) →+ (L.RigRing ⊗[L.AlgRing] E₁.Carrier))
      (frob₂ : (L.RigRing ⊗[L.AlgRing] E₂.Carrier) →+ (L.RigRing ⊗[L.AlgRing] E₂.Carrier)),
    (∀ (s : L.RigRing) (e : E₁.Carrier),
      frob₁ (s ⊗ₜ[L.AlgRing] e) = D.rigFrob s ⊗ₜ[L.AlgRing] E₁.frob e) →
    (∀ (s : L.RigRing) (e : E₂.Carrier),
      frob₂ (s ⊗ₜ[L.AlgRing] e) = D.rigFrob s ⊗ₜ[L.AlgRing] E₂.frob e) →
    ∀ z : L.RigRing ⊗[L.AlgRing] E₁.Carrier, frob₂ (g z) = g (frob₁ z))

/-- An `Â_K`-linear isomorphism `ψ : (Â_K ⊗_{A_K} E) ≃ₗ[Â_K] V` is an isomorphism of convergent
`F`-isocrystals between the analytification of `E` and `V` (horizontal and Frobenius-compatible). -/
def IsAnalytifiedIso (L : SmoothAffineFrobeniusLift p k R₀) (D : L.InducedDifferentialData)
    (E : L.AlgFConnection D) (V : L.ConvergentFIsocrystal D)
    (ψ : (L.RigRing ⊗[L.AlgRing] E.Carrier) ≃ₗ[L.RigRing] V.Carrier) : Prop :=
  (∀ ext : (E.Carrier ⊗[L.AlgRing] L.AlgOmega) →+
      ((L.RigRing ⊗[L.AlgRing] E.Carrier) ⊗[L.RigRing] L.RigOmega),
    (∀ (e : E.Carrier) (ω : L.AlgOmega),
      ext (e ⊗ₜ[L.AlgRing] ω) = ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.algToRigOmega ω) →
    ∀ (s : L.RigRing) (e : E.Carrier),
      V.conn (ψ (s ⊗ₜ[L.AlgRing] e)) =
        LinearMap.rTensor L.RigOmega ψ.toLinearMap
          (s • ext (E.conn e) + ((1 : L.RigRing) ⊗ₜ[L.AlgRing] e) ⊗ₜ[L.RigRing] D.rigD s)) ∧
  (∀ (s : L.RigRing) (e : E.Carrier),
    V.frob (ψ (s ⊗ₜ[L.AlgRing] e)) = ψ (D.rigFrob s ⊗ₜ[L.AlgRing] E.frob e))

/-- The canonical analytification (base-change) functor from algebraic vector bundles on `𝒳_K`
with integrable connection and horizontal isomorphism `F_K* ℰ ≅ ℰ` to convergent `F`-isocrystals
on `X` realized on `(𝔛_K, F̂_K)` is an equivalence of categories (faithful, full, and essentially
surjective). -/
def AnalytificationIsEquivalence (L : SmoothAffineFrobeniusLift p k R₀)
    (D : L.InducedDifferentialData) : Prop :=
  (∀ (E₁ E₂ : L.AlgFConnection D) (f₁ f₂ : FConnectionHom E₁ E₂),
    LinearMap.baseChange L.RigRing f₁.toLinearMap =
      LinearMap.baseChange L.RigRing f₂.toLinearMap → f₁ = f₂) ∧
  (∀ (E₁ E₂ : L.AlgFConnection D)
    (g : (L.RigRing ⊗[L.AlgRing] E₁.Carrier) →ₗ[L.RigRing] (L.RigRing ⊗[L.AlgRing] E₂.Carrier)),
    L.IsAnalytifiedHom D E₁ E₂ g →
    ∃ f : FConnectionHom E₁ E₂, LinearMap.baseChange L.RigRing f.toLinearMap = g) ∧
  (∀ V : L.ConvergentFIsocrystal D,
    ∃ (E : L.AlgFConnection D) (ψ : (L.RigRing ⊗[L.AlgRing] E.Carrier) ≃ₗ[L.RigRing] V.Carrier),
      L.IsAnalytifiedIso D E V ψ)

end SmoothAffineFrobeniusLift

end SmoothLift

/-- Question (MO 387488): for every smooth affine scheme `X = Spec R₀` over a finite field `k` of
prime characteristic `p` and every smooth affine scheme-theoretic lift `𝒳 = Spec A → Spec W(k)`
with `𝒳 ×_{W(k)} k ≅ X` and a lift `F` of Frobenius, is giving an algebraic vector bundle on `𝒳_K`
with an integrable connection and a horizontal isomorphism `F_K* ℰ ≅ ℰ` equivalent (via the
canonical analytification functor) to giving a convergent `F`-isocrystal on `X` realized on the
rigid-analytic generic fiber `(𝔛_K, F̂_K)`? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Fintype k] [CharP k p]
      (R₀ : Type) [CommRing R₀] [Algebra k R₀] [Algebra.Smooth k R₀]
      (L : SmoothAffineFrobeniusLift p k R₀) (D : L.InducedDifferentialData),
      L.AnalytificationIsEquivalence D := by
  sorry

end OMA.S_mo_387488
