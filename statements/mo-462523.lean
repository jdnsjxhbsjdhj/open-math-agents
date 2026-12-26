import Mathlib

open AlgebraicGeometry CategoryTheory Limits Opposite

/-!
# MathOverflow 462523: Locally acyclic morphism which is not flat

Source: https://mathoverflow.net/questions/462523

Let `k` be an algebraically closed field of characteristic `p ≥ 0` and `Λ = ℤ/ℓ` for a prime
`ℓ ≠ p`. A morphism `f : X ⟶ S` of `k`-varieties is called *locally acyclic* (with respect to `Λ`)
if for all geometric points `x` of `X` (with image `s = f(x)` in `S`) and all geometric
specializations `t ⟶ Spec(𝒪_{S, s}^{sh})`, the scheme of vanishing cycles
`X^x_t = Spec(𝒪_{X, x}^{sh}) ×_{Spec(𝒪_{S, s}^{sh})} t` is `Λ`-acyclic in the sense that
`Λ → RΓ_ét(X^x_t, Λ)` is a quasi-isomorphism (that is, the canonical map `Λ → H^0_ét(X^x_t, Λ)`
is an isomorphism and `H^q_ét(X^x_t, Λ) = 0` for every `q ≥ 1`).

Question: Is there a locally acyclic morphism of (reduced) `k`-varieties which is not flat?
-/

namespace OMA.S_mo_462523

universe u

/-- A `k`-variety is an integral (in particular, nonempty, irreducible, and reduced) scheme that is
separated and of finite type over `Spec k`. -/
def IsVarietyOver (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) : Prop :=
  IsIntegral X ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsSeparated p

/-- The filtered category of étale neighborhoods of a geometric point `x : Spec Ω ⟶ X`. -/
abbrev EtaleNbhd {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : Type (u + 1) :=
  ((Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk x))).Elements)ᵒᵖ

/-- The diagram of global section rings `U ↦ Γ(U, 𝒪_U)` over all étale neighborhoods of `x`. -/
noncomputable def etaleNbhdRings {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : EtaleNbhd x ⥤ CommRingCat.{u} :=
  (CategoryOfElements.π (Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk x)))).op ⋙
    (Scheme.Etale.forget X).op ⋙ (Over.forget X).op ⋙ Scheme.Γ

instance instHasColimitEtaleNbhdRings {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : HasColimit (etaleNbhdRings x) :=
  haveI : InitiallySmall.{u} (Scheme.Etale.forget X ⋙ coyoneda.obj (op (Over.mk x))).Elements :=
    (Scheme.pointSmallEtale x).initiallySmall
  (Functor.Final.hasColimit_comp_iff (fromFinalModel (EtaleNbhd x))).mp inferInstance

/-- The strictly henselian local ring `𝒪_{X, x}^{sh}` at a geometric point `x : Spec Ω ⟶ X`,
defined as the filtered colimit of `Γ(U, 𝒪_U)` over all étale neighborhoods `(U, u)` of `x`. -/
noncomputable def strictHenselStalk {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) : CommRingCat.{u} :=
  colimit (etaleNbhdRings x)

/-- Pullback of an étale neighborhood `(U, u)` of `s = x ≫ f` along `f : X ⟶ S` to the étale
neighborhood `(U ×_S X, (u, x))` of `x`. -/
noncomputable def pullbackEtaleNbhdObj {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (W : EtaleNbhd (x ≫ f)) : EtaleNbhd x :=
  haveI : Etale W.unop.1.hom := W.unop.1.prop
  op ⟨MorphismProperty.Over.mk ⊤ (pullback.snd W.unop.1.hom f) inferInstance,
      Over.homMk (pullback.lift W.unop.2.left x W.unop.2.w) (pullback.lift_snd _ _ _)⟩

/-- Helper morphism used in `pullbackEtaleNbhdMap`. -/
noncomputable def pullbackEtaleNbhdSchemeMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ X}
    {W₁ W₂ : EtaleNbhd (x ≫ f)} (g : W₁ ⟶ W₂) :
    pullback W₂.unop.1.hom f ⟶ pullback W₁.unop.1.hom f :=
  pullback.map W₂.unop.1.hom f W₁.unop.1.hom f g.unop.1.left (𝟙 X) (𝟙 S)
    ((Category.comp_id W₂.unop.1.hom).trans (MorphismProperty.Over.w g.unop.1).symm)
    ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- Pullback of a morphism of étale neighborhoods of `x ≫ f` along `f : X ⟶ S`. -/
noncomputable def pullbackEtaleNbhdMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {W₁ W₂ : EtaleNbhd (x ≫ f)} (g : W₁ ⟶ W₂) :
    pullbackEtaleNbhdObj f x W₁ ⟶ pullbackEtaleNbhdObj f x W₂ :=
  op (CategoryOfElements.homMk (pullbackEtaleNbhdObj f x W₂).unop
    (pullbackEtaleNbhdObj f x W₁).unop
    (MorphismProperty.Over.homMk (pullbackEtaleNbhdSchemeMap f g)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))
    (Over.OverMorphism.ext (pullback.hom_ext
      ((Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congr_arg (· ≫ g.unop.1.left) (pullback.lift_fst _ _ _)).trans
              ((congr_arg CommaMorphism.left g.unop.2).trans
                (pullback.lift_fst _ _ _).symm)))))
      ((Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congr_arg (· ≫ 𝟙 X) (pullback.lift_snd _ _ _)).trans
              ((Category.comp_id x).trans (pullback.lift_snd _ _ _).symm))))))))

/-- Cocone inducing the canonical local homomorphism `𝒪_{S, f(x)}^{sh} ⟶ 𝒪_{X, x}^{sh}`. -/
noncomputable def strictHenselStalkCocone {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    Cocone (etaleNbhdRings (x ≫ f)) where
  pt := strictHenselStalk x
  ι :=
    { app := fun W =>
        (pullback.fst W.unop.1.hom f).appTop ≫
          colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W)
      naturality := fun W₁ W₂ g =>
        let m := pullbackEtaleNbhdSchemeMap f g
        let hfst : m ≫ pullback.fst W₁.unop.1.hom f =
            pullback.fst W₂.unop.1.hom f ≫ g.unop.1.left :=
          pullback.lift_fst _ _ _
        let hmap : g.unop.1.left.appTop ≫ (pullback.fst W₂.unop.1.hom f).appTop =
            (pullback.fst W₁.unop.1.hom f).appTop ≫ m.appTop :=
          (Scheme.Hom.comp_appTop (pullback.fst W₂.unop.1.hom f) g.unop.1.left).symm.trans
            ((congr_arg Scheme.Hom.appTop hfst.symm).trans
              (Scheme.Hom.comp_appTop m (pullback.fst W₁.unop.1.hom f)))
        let hw : (etaleNbhdRings x).map (pullbackEtaleNbhdMap f x g) ≫
              colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W₂) =
            colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W₁) :=
          colimit.w (etaleNbhdRings x) (pullbackEtaleNbhdMap f x g)
        ((Category.assoc ((etaleNbhdRings (x ≫ f)).map g)
            (pullback.fst W₂.unop.1.hom f).appTop
            (colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W₂))).symm.trans
          ((congr_arg
              (· ≫ colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W₂)) hmap).trans
            ((Category.assoc (pullback.fst W₁.unop.1.hom f).appTop m.appTop
                (colimit.ι (etaleNbhdRings x) (pullbackEtaleNbhdObj f x W₂))).trans
              (congr_arg ((pullback.fst W₁.unop.1.hom f).appTop ≫ ·) hw)))).trans
          (Category.comp_id _).symm }

/-- The canonical local ring homomorphism `𝒪_{S, f(x)}^{sh} ⟶ 𝒪_{X, x}^{sh}` induced by a morphism
of schemes `f : X ⟶ S` at a geometric point `x` of `X`. -/
noncomputable def strictHenselStalkMap {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    strictHenselStalk (x ≫ f) ⟶ strictHenselStalk x :=
  colimit.desc (etaleNbhdRings (x ≫ f)) (strictHenselStalkCocone f x)

/-- The vanishing-cycles scheme `X^x_t = Spec(𝒪_{X, x}^{sh}) ×_{Spec(𝒪_{S, f(x)}^{sh})} t` for a
geometric point `x` of `X` and a geometric specialization `t ⟶ Spec(𝒪_{S, f(x)}^{sh})`. -/
noncomputable def vanishingCycles {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (t : Spec (.of Ω') ⟶ Spec (strictHenselStalk (x ≫ f))) : Scheme.{u} :=
  pullback (Spec.map (strictHenselStalkMap f x)) t

/-- The constant abelian sheaf `ℤ/ℓ` on the small étale site `Y_ét` of a scheme `Y`. -/
noncomputable def etaleConstSheaf (Y : Scheme.{u}) (ℓ : ℕ) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} (ZMod ℓ)))

/-- The identity object `𝟙 Y` of the small étale site `Y.Etale`. -/
def etaleTopObj (Y : Scheme.{u}) : Y.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 Y) (inferInstanceAs (Etale (𝟙 Y)))

/-- The identity object `𝟙 Y` is terminal in `Y.Etale`. -/
def etaleTopIsTerminal (Y : Scheme.{u}) : IsTerminal (etaleTopObj Y) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))
    (fun _ m => MorphismProperty.Over.Hom.ext
      ((Category.comp_id m.left).symm.trans (MorphismProperty.Over.w m)))

/-- The canonical map `ℤ/ℓ →+ H^0_ét(Y, ℤ/ℓ)` induced by the constant-sheaf adjunction. -/
noncomputable def etaleH0Map (Y : Scheme.{u}) (ℓ : ℕ) :
    ULift.{u} (ZMod ℓ) →+ Sheaf.H (etaleConstSheaf Y ℓ) 0 :=
  (Sheaf.H.equiv₀ (etaleConstSheaf Y ℓ) (etaleTopIsTerminal Y)).symm.toAddMonoidHom.comp
    ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} (etaleTopIsTerminal Y)).unit.app
      (AddCommGrpCat.of (ULift.{u} (ZMod ℓ)))).hom

/-- A scheme `Y` is `ℤ/ℓ`-acyclic for small étale cohomology (`ℤ/ℓ ≃ RΓ_ét(Y, ℤ/ℓ)`) if the
canonical map `ℤ/ℓ → H^0_ét(Y, ℤ/ℓ)` is bijective and `H^{n+1}_ét(Y, ℤ/ℓ) = 0` for all `n : ℕ`. -/
def IsEtaleAcyclic (Y : Scheme.{u}) (ℓ : ℕ) : Prop :=
  Function.Bijective (etaleH0Map Y ℓ) ∧
    ∀ n : ℕ, Subsingleton (Sheaf.H (etaleConstSheaf Y ℓ) (n + 1))

/-- A morphism `f : X ⟶ S` of schemes is locally acyclic with respect to `Λ = ℤ/ℓ` if every
vanishing-cycles scheme `X^x_t` is `ℤ/ℓ`-acyclic. -/
def IsLocallyAcyclic {X S : Scheme.{u}} (f : X ⟶ S) (ℓ : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (Ω' : Type u) [Field Ω'] [IsSepClosed Ω']
    (t : Spec (.of Ω') ⟶ Spec (strictHenselStalk (x ≫ f))),
    IsEtaleAcyclic (vanishingCycles f x t) ℓ

/-- For every algebraically closed field `k` of characteristic `p ≥ 0` and every prime `ℓ ≠ p`,
there exists a morphism `f : X ⟶ S` of `k`-varieties that is locally acyclic with respect to
`Λ = ℤ/ℓ` and not flat. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ),
      Nat.Prime ℓ → (ℓ : k) ≠ 0 →
      ∃ (X S : Scheme.{u}) (pX : X ⟶ Spec (.of k)) (pS : S ⟶ Spec (.of k)) (f : X ⟶ S),
        f ≫ pS = pX ∧
        IsVarietyOver k pX ∧
        IsVarietyOver k pS ∧
        IsLocallyAcyclic f ℓ ∧
        ¬ Flat f := by sorry

end OMA.S_mo_462523
