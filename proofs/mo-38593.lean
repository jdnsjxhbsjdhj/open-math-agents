import OMAStatements.S_mo_38593

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_38593

namespace MO38593Proof

universe u

/-! ## Section 1: Retract preservation & absolute limit/colimit shapes -/

/-- A functor that is a retract of a colimit-preserving functor preserves all small colimits. -/
private lemma preservesColimitsOfSize_of_retract {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (inc : F ⟶ G) (ret : G ⟶ F) (hsec : inc ≫ ret = 𝟙 F)
    [PreservesColimitsOfSize.{u, u} G] : PreservesColimitsOfSize.{u, u} F :=
  ⟨fun {K} _ => ⟨fun {E} => ⟨fun {c} hc => by
    let hG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
    let mkS' (s : Cocone (E ⋙ F)) : Cocone (E ⋙ G) :=
      { pt := s.pt
        ι :=
          { app := fun k => ret.app (E.obj k) ≫ s.ι.app k
            naturality := fun {k₁ k₂} f => by
              have hw : F.map (E.map f) ≫ s.ι.app k₂ = s.ι.app k₁ := by
                simpa using s.w f
              calc G.map (E.map f) ≫ ret.app (E.obj k₂) ≫ s.ι.app k₂
                  = (G.map (E.map f) ≫ ret.app (E.obj k₂)) ≫ s.ι.app k₂ :=
                    (Category.assoc _ _ _).symm
                _ = (ret.app (E.obj k₁) ≫ F.map (E.map f)) ≫ s.ι.app k₂ := by
                    rw [ret.naturality]
                _ = ret.app (E.obj k₁) ≫ (F.map (E.map f) ≫ s.ι.app k₂) :=
                    Category.assoc _ _ _
                _ = ret.app (E.obj k₁) ≫ s.ι.app k₁ := by rw [hw]
                _ = (ret.app (E.obj k₁) ≫ s.ι.app k₁) ≫ 𝟙 s.pt := (Category.comp_id _).symm } }
    exact ⟨{
      desc := fun s => inc.app c.pt ≫ hG.desc (mkS' s)
      fac := fun s k => by
        change F.map (c.ι.app k) ≫ inc.app c.pt ≫ hG.desc (mkS' s) = s.ι.app k
        calc F.map (c.ι.app k) ≫ inc.app c.pt ≫ hG.desc (mkS' s)
            = (F.map (c.ι.app k) ≫ inc.app c.pt) ≫ hG.desc (mkS' s) :=
              (Category.assoc _ _ _).symm
          _ = (inc.app (E.obj k) ≫ G.map (c.ι.app k)) ≫ hG.desc (mkS' s) :=
              congrArg (· ≫ hG.desc (mkS' s)) (inc.naturality (c.ι.app k))
          _ = inc.app (E.obj k) ≫ (G.map (c.ι.app k) ≫ hG.desc (mkS' s)) :=
              Category.assoc _ _ _
          _ = inc.app (E.obj k) ≫ ret.app (E.obj k) ≫ s.ι.app k := by
              rw [show G.map (c.ι.app k) ≫ hG.desc (mkS' s) = (mkS' s).ι.app k from
                hG.fac (mkS' s) k]
          _ = (inc.app (E.obj k) ≫ ret.app (E.obj k)) ≫ s.ι.app k :=
              (Category.assoc _ _ _).symm
          _ = s.ι.app k := by
              rw [show inc.app (E.obj k) ≫ ret.app (E.obj k) = 𝟙 _ from
                congr_app hsec (E.obj k), Category.id_comp]
      uniq := fun s m hm => by
        have huniq : ret.app c.pt ≫ m = hG.desc (mkS' s) :=
          hG.uniq (mkS' s) (ret.app c.pt ≫ m) (fun k => by
            change G.map (c.ι.app k) ≫ ret.app c.pt ≫ m = ret.app (E.obj k) ≫ s.ι.app k
            have hmk : F.map (c.ι.app k) ≫ m = s.ι.app k := hm k
            calc G.map (c.ι.app k) ≫ ret.app c.pt ≫ m
                = (G.map (c.ι.app k) ≫ ret.app c.pt) ≫ m := (Category.assoc _ _ _).symm
              _ = (ret.app (E.obj k) ≫ F.map (c.ι.app k)) ≫ m :=
                  congrArg (· ≫ m) (ret.naturality (c.ι.app k))
              _ = ret.app (E.obj k) ≫ (F.map (c.ι.app k) ≫ m) := Category.assoc _ _ _
              _ = ret.app (E.obj k) ≫ s.ι.app k := by rw [hmk])
        calc m = (inc.app c.pt ≫ ret.app c.pt) ≫ m := by
              rw [show inc.app c.pt ≫ ret.app c.pt = 𝟙 _ from
                congr_app hsec c.pt, Category.id_comp]
          _ = inc.app c.pt ≫ (ret.app c.pt ≫ m) := Category.assoc _ _ _
          _ = inc.app c.pt ≫ hG.desc (mkS' s) := by rw [huniq] }⟩⟩⟩⟩

/-- A functor that is a retract of a limit-preserving functor preserves all small limits. -/
private lemma preservesLimitsOfSize_of_retract {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (inc : F ⟶ G) (ret : G ⟶ F) (hsec : inc ≫ ret = 𝟙 F)
    [PreservesLimitsOfSize.{u, u} G] : PreservesLimitsOfSize.{u, u} F :=
  ⟨fun {K} _ => ⟨fun {E} => ⟨fun {c} hc => by
    let hG : IsLimit (G.mapCone c) := isLimitOfPreserves G hc
    let mkS' (s : Cone (E ⋙ F)) : Cone (E ⋙ G) :=
      { pt := s.pt
        π :=
          { app := fun k => s.π.app k ≫ inc.app (E.obj k)
            naturality := fun {k₁ k₂} f => by
              have hw : s.π.app k₁ ≫ F.map (E.map f) = s.π.app k₂ := by
                simpa using s.w f
              calc 𝟙 s.pt ≫ s.π.app k₂ ≫ inc.app (E.obj k₂)
                  = s.π.app k₂ ≫ inc.app (E.obj k₂) := Category.id_comp _
                _ = (s.π.app k₁ ≫ F.map (E.map f)) ≫ inc.app (E.obj k₂) := by rw [hw]
                _ = s.π.app k₁ ≫ (F.map (E.map f) ≫ inc.app (E.obj k₂)) :=
                    Category.assoc _ _ _
                _ = s.π.app k₁ ≫ (inc.app (E.obj k₁) ≫ G.map (E.map f)) := by
                    rw [inc.naturality]
                _ = (s.π.app k₁ ≫ inc.app (E.obj k₁)) ≫ G.map (E.map f) :=
                    (Category.assoc _ _ _).symm } }
    exact ⟨{
      lift := fun s => hG.lift (mkS' s) ≫ ret.app c.pt
      fac := fun s k => by
        change (hG.lift (mkS' s) ≫ ret.app c.pt) ≫ F.map (c.π.app k) = s.π.app k
        calc (hG.lift (mkS' s) ≫ ret.app c.pt) ≫ F.map (c.π.app k)
            = hG.lift (mkS' s) ≫ (ret.app c.pt ≫ F.map (c.π.app k)) := Category.assoc _ _ _
          _ = hG.lift (mkS' s) ≫ (G.map (c.π.app k) ≫ ret.app (E.obj k)) := by
              rw [← ret.naturality]
          _ = (hG.lift (mkS' s) ≫ G.map (c.π.app k)) ≫ ret.app (E.obj k) :=
              (Category.assoc _ _ _).symm
          _ = (s.π.app k ≫ inc.app (E.obj k)) ≫ ret.app (E.obj k) := by
              rw [show hG.lift (mkS' s) ≫ G.map (c.π.app k) = (mkS' s).π.app k from
                hG.fac (mkS' s) k]
          _ = s.π.app k ≫ (inc.app (E.obj k) ≫ ret.app (E.obj k)) := Category.assoc _ _ _
          _ = s.π.app k := by
              rw [show inc.app (E.obj k) ≫ ret.app (E.obj k) = 𝟙 _ from
                congr_app hsec (E.obj k)]
              exact Category.comp_id _
      uniq := fun s m hm => by
        have huniq : m ≫ inc.app c.pt = hG.lift (mkS' s) :=
          hG.uniq (mkS' s) (m ≫ inc.app c.pt) (fun k => by
            change (m ≫ inc.app c.pt) ≫ G.map (c.π.app k) = s.π.app k ≫ inc.app (E.obj k)
            have hmk : m ≫ F.map (c.π.app k) = s.π.app k := hm k
            calc (m ≫ inc.app c.pt) ≫ G.map (c.π.app k)
                = m ≫ (inc.app c.pt ≫ G.map (c.π.app k)) := Category.assoc _ _ _
              _ = m ≫ (F.map (c.π.app k) ≫ inc.app (E.obj k)) := by rw [← inc.naturality]
              _ = (m ≫ F.map (c.π.app k)) ≫ inc.app (E.obj k) := (Category.assoc _ _ _).symm
              _ = s.π.app k ≫ inc.app (E.obj k) := by rw [hmk])
        calc m = m ≫ (inc.app c.pt ≫ ret.app c.pt) := by
              rw [show inc.app c.pt ≫ ret.app c.pt = 𝟙 _ from
                congr_app hsec c.pt]
              exact (Category.comp_id _).symm
          _ = (m ≫ inc.app c.pt) ≫ ret.app c.pt := (Category.assoc _ _ _).symm
          _ = hG.lift (mkS' s) ≫ ret.app c.pt := by rw [huniq] }⟩⟩⟩⟩

section AbsLimit

variable {J : Type u} [SmallCategory.{u} J]

/-- For `γ : Cone (𝟭 J)`, a cone `c : Cone F` in `Type u` is a limit iff `c.π.app γ.pt`
gives a bijection onto the fixed points of `F.map (γ.π.app γ.pt)`. -/
private lemma isLimit_iff_bijective_fixed (γ : Cone (𝟭 J)) {F : J ⥤ Type u} (c : Cone F) :
    Nonempty (IsLimit c) ↔
      Function.Bijective (fun x : c.pt =>
        (⟨c.π.app γ.pt x, by
          exact ConcreteCategory.congr_hom (c.w (γ.π.app γ.pt)) x⟩ :
          {y : F.obj γ.pt // F.map (γ.π.app γ.pt) y = y})) := by
  let j₀ := γ.pt
  let e : j₀ ⟶ j₀ := γ.π.app j₀
  let eqv : F.sections ≃ {y : F.obj j₀ // F.map e y = y} :=
    { toFun := fun s => ⟨s.1 j₀, s.2 e⟩
      invFun := fun y => ⟨fun j => F.map (γ.π.app j) y.1, fun {j₁ j₂} f => by
        have h : γ.π.app j₁ ≫ f = γ.π.app j₂ := by simpa using γ.w f
        calc F.map f (F.map (γ.π.app j₁) y.1)
            = F.map (γ.π.app j₁ ≫ f) y.1 := by rw [F.map_comp]; rfl
          _ = F.map (γ.π.app j₂) y.1 := by rw [h]⟩
      left_inv := fun s => Subtype.ext (funext fun j => s.2 (γ.π.app j))
      right_inv := fun y => Subtype.ext y.2 }
  rw [Types.isLimit_iff_bijective_sectionOfCone c]
  have hfn : (fun x : c.pt =>
      (⟨c.π.app γ.pt x, ConcreteCategory.congr_hom (c.w (γ.π.app γ.pt)) x⟩ :
        {y : F.obj γ.pt // F.map (γ.π.app γ.pt) y = y})) = eqv ∘ Types.sectionOfCone c := rfl
  rw [hfn, eqv.bijective.of_comp_iff']

/-- If `γ : Cone (𝟭 J)`, then `lim : (J ⥤ Type u) ⥤ Type u` preserves all small colimits. -/
private lemma limPreservesAllColimits_of_cone (γ : Cone (𝟭 J)) :
    PreservesColimitsOfSize.{u, u} (lim : (J ⥤ Type u) ⥤ Type u) := by
  let ev : (J ⥤ Type u) ⥤ Type u := (evaluation J (Type u)).obj γ.pt
  let inc : (lim : (J ⥤ Type u) ⥤ Type u) ⟶ ev :=
    { app := fun F => limit.π F γ.pt
      naturality := fun _ _ _ => by simp [ev] }
  let ret : ev ⟶ (lim : (J ⥤ Type u) ⥤ Type u) :=
    { app := fun F => limit.lift F
        { pt := F.obj γ.pt
          π :=
            { app := fun j => F.map (γ.π.app j)
              naturality := fun {j₁ j₂} f => by
                dsimp
                rw [Category.id_comp, ← F.map_comp]
                exact congr_arg F.map (by simpa using (γ.w f).symm) } }
      naturality := fun _ _ η => by
        apply limit.hom_ext
        intro j
        simp [ev, η.naturality] }
  have hsec : inc ≫ ret = 𝟙 (lim : (J ⥤ Type u) ⥤ Type u) := by
    ext F : 2
    apply limit.hom_ext
    intro j
    simp [inc, ret, limit.w]
  exact preservesColimitsOfSize_of_retract inc ret hsec

/-- If `lim : (J ⥤ Type u) ⥤ Type u` preserves all small colimits, then `𝟭 J` has a cone. -/
private lemma nonempty_cone_id_of_limPreservesAllColimits
    (hlim : PreservesColimitsOfSize.{u, u} (lim : (J ⥤ Type u) ⥤ Type u)) :
    Nonempty (Cone (𝟭 J)) := by
  have := hlim
  cases isEmpty_or_nonempty J with
  | inl hE =>
    let hc : IsColimit (lim.mapCocone (asEmptyCocone (⊥_ (J ⥤ Type u)))) :=
      isColimitOfPreserves lim initialIsInitial
    let toEmpty : lim.obj (⊥_ (J ⥤ Type u)) ⟶ PEmpty.{u + 1} :=
      hc.desc { pt := PEmpty.{u + 1}, ι := { app := fun j => j.as.elim } }
    have hpt : Nonempty (limit (⊥_ (J ⥤ Type u))) :=
      ⟨(Types.limitEquivSections (⊥_ (J ⥤ Type u))).symm
        ⟨fun j => (hE.false j).elim, fun {j} => (hE.false j).elim⟩⟩
    exact (toEmpty hpt.some).elim
  | inr _ =>
    let morJ : Type u := Arrow J
    let copObj : J ⥤ Type u := ∐ fun j : J => coyoneda.obj (op j)
    let copMor : J ⥤ Type u := ∐ fun f : morJ => coyoneda.obj (op f.right)
    let u₁ : copMor ⟶ copObj :=
      Sigma.desc fun f => coyoneda.map f.hom.op ≫ Sigma.ι (fun j : J => coyoneda.obj (op j)) f.left
    let u₂ : copMor ⟶ copObj :=
      Sigma.desc fun f => Sigma.ι (fun j : J => coyoneda.obj (op j)) f.right
    let oneF : J ⥤ Type u := (Functor.const J).obj PUnit.{u + 1}
    let q : copObj ⟶ oneF :=
      Sigma.desc fun _ => { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
    have hcond : u₁ ≫ q = u₂ ≫ q := by
      apply Sigma.hom_ext
      intro f
      ext x y
      rfl
    have hcoeq : IsColimit (Cofork.ofπ q hcond) := by
      refine Cofork.IsColimit.mk _ ?_ ?_ ?_
      · intro s
        have hcomp : ∀ (j x : J) (g : j ⟶ x),
            (Sigma.ι (fun j : J => coyoneda.obj (op j)) j ≫ s.π).app x g =
              (Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫ s.π).app x (𝟙 x) := by
          intro j x g
          have h1 := congr_app (Sigma.ι (fun f : morJ => coyoneda.obj (op f.right))
            (Arrow.mk g) ≫= s.condition) x
          have h2 := ConcreteCategory.congr_hom h1 (𝟙 x)
          simpa [u₁, u₂, Category.comp_id] using h2
        exact
          { app := fun x => TypeCat.ofHom fun _ =>
              (Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫ s.π).app x (𝟙 x)
            naturality := fun {x y} f => by
              ext ⟨⟩
              have h1 := ConcreteCategory.congr_hom
                ((Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫ s.π).naturality f) (𝟙 x)
              have h2 := hcomp x y f
              have h1' : (Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫ s.π).app y f =
                  s.pt.map f
                    ((Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫ s.π).app x (𝟙 x)) := by
                simpa [Category.id_comp] using h1
              exact (h1'.symm.trans h2).symm }
      · intro s
        apply Sigma.hom_ext
        intro j
        ext x g
        have h1 := congr_app (Sigma.ι (fun f : morJ => coyoneda.obj (op f.right))
          (Arrow.mk g) ≫= s.condition) x
        have h2 := ConcreteCategory.congr_hom h1 (𝟙 x)
        simpa [u₁, u₂, q, Category.comp_id] using h2.symm
      · intro s m hm
        ext x ⟨⟩
        have h1 := congr_app (Sigma.ι (fun j : J => coyoneda.obj (op j)) x ≫= hm) x
        have h2 := ConcreteCategory.congr_hom h1 (𝟙 x)
        simpa [q] using h2
    have hq_coeq := isColimitCoforkMapOfIsColimit lim hcond hcoeq
    have : Epi (lim.map q) := epi_of_isColimit_cofork hq_coeq
    have hsurj : Function.Surjective (lim.map q) := (epi_iff_surjective _).1 inferInstance
    let star : limit oneF :=
      (Types.limitEquivSections oneF).symm ⟨fun _ => PUnit.unit, fun _ => rfl⟩
    obtain ⟨t, _⟩ := hsurj star
    have hcop_colim : IsColimit (lim.mapCocone (Cofan.mk copObj
        (Sigma.ι fun j : J => coyoneda.obj (op j)))) :=
      isColimitOfPreserves lim (coproductIsCoproduct fun j : J => coyoneda.obj (op j))
    obtain ⟨j₀, β, _⟩ := Types.jointly_surjective _ hcop_colim t
    let sβ := Types.limitEquivSections (coyoneda.obj (op j₀.as)) β
    exact ⟨{ pt := j₀.as
             π :=
               { app := fun j => sβ.1 j
                 naturality := fun {j₁ j₂} f => by
                   dsimp
                   rw [Category.id_comp]
                   exact (sβ.2 f).symm } }⟩

end AbsLimit

section AbsColimit

variable {K : Type u} [SmallCategory.{u} K]

/-- For `γ : Cocone (𝟭 K)`, a cocone `c : Cocone F` in `Type u` is a colimit iff
`c.ι.app γ.pt` gives a bijection from the fixed points of `F.map (γ.ι.app γ.pt)` to `c.pt`. -/
private lemma isColimit_iff_bijective_fixed (γ : Cocone (𝟭 K)) {F : K ⥤ Type u} (c : Cocone F) :
    Nonempty (IsColimit c) ↔
      Function.Bijective (fun x : {y : F.obj γ.pt // F.map (γ.ι.app γ.pt) y = y} =>
        c.ι.app γ.pt x.1) := by
  let k₀ := γ.pt
  let e : k₀ ⟶ k₀ := γ.ι.app k₀
  let φCocone : Cocone F :=
    { pt := {y : F.obj k₀ // F.map e y = y}
      ι :=
        { app := fun k => TypeCat.ofHom fun y =>
            ⟨F.map (γ.ι.app k) y, by
              have hw : γ.ι.app k ≫ e = γ.ι.app k := by simpa [e] using γ.w (γ.ι.app k)
              calc F.map e (F.map (γ.ι.app k) y)
                  = F.map (γ.ι.app k ≫ e) y := by rw [F.map_comp]; rfl
                _ = F.map (γ.ι.app k) y := by rw [hw]⟩
          naturality := fun {k₁ k₂} f => by
            ext y
            apply Subtype.ext
            have hw : f ≫ γ.ι.app k₂ = γ.ι.app k₁ := by simpa using γ.w f
            calc F.map (γ.ι.app k₂) (F.map f y)
                = F.map (f ≫ γ.ι.app k₂) y := by rw [F.map_comp]; rfl
              _ = F.map (γ.ι.app k₁) y := by rw [hw] } }
  let φ : colimit F ⟶ {y : F.obj k₀ // F.map e y = y} := colimit.desc F φCocone
  let eqv : {y : F.obj k₀ // F.map e y = y} ≃ colimit F :=
    { toFun := fun x => colimit.ι F k₀ x.1
      invFun := fun z => φ z
      left_inv := fun x => Subtype.ext (by
        have h := ConcreteCategory.congr_hom (colimit.ι_desc φCocone k₀) x.1
        have hx : F.map e x.1 = x.1 := x.2
        exact (show (φ (colimit.ι F k₀ x.1)).1 = F.map e x.1 from
          congr_arg Subtype.val h).trans hx)
      right_inv := fun z => by
        obtain ⟨k, y, rfl⟩ := Types.jointly_surjective' z
        have h1 : φ (colimit.ι F k y) = φCocone.ι.app k y :=
          ConcreteCategory.congr_hom (colimit.ι_desc φCocone k) y
        change colimit.ι F k₀ (φ (colimit.ι F k y)).1 = colimit.ι F k y
        rw [h1]
        exact colimit.w_apply F (γ.ι.app k) y }
  have hfn : (fun x : {y : F.obj k₀ // F.map e y = y} => c.ι.app k₀ x.1) =
      (fun z => colimit.desc F c z) ∘ eqv := by
    funext x
    exact (ConcreteCategory.congr_hom (colimit.ι_desc c k₀) x.1).symm
  constructor
  · rintro ⟨hc⟩
    have : IsIso (colimit.desc F c) :=
      ((colimit.isColimit F).coconePointUniqueUpToIso hc).isIso_hom
    have hbij : Function.Bijective (colimit.desc F c) :=
      (isIso_iff_bijective _).1 inferInstance
    rw [hfn]
    exact hbij.comp eqv.bijective
  · intro hbij
    rw [hfn] at hbij
    have hd : Function.Bijective (colimit.desc F c) :=
      (eqv.bijective.of_comp_iff (fun z => colimit.desc F c z)).1 hbij
    have : IsIso (colimit.desc F c) := (isIso_iff_bijective _).2 hd
    exact ⟨IsColimit.ofIsoColimit (colimit.isColimit F)
      (Cocone.ext (asIso (colimit.desc F c)) (fun k => colimit.ι_desc c k))⟩

/-- If `γ : Cocone (𝟭 K)`, then `colim : (K ⥤ Type u) ⥤ Type u` preserves all small limits. -/
private lemma colimPreservesAllLimits_of_cocone (γ : Cocone (𝟭 K)) :
    PreservesLimitsOfSize.{u, u} (colim : (K ⥤ Type u) ⥤ Type u) := by
  let ev : (K ⥤ Type u) ⥤ Type u := (evaluation K (Type u)).obj γ.pt
  let inc : (colim : (K ⥤ Type u) ⥤ Type u) ⟶ ev :=
    { app := fun F => colimit.desc F
        { pt := F.obj γ.pt
          ι :=
            { app := fun k => F.map (γ.ι.app k)
              naturality := fun {k₁ k₂} f => by
                dsimp
                rw [Category.comp_id, ← F.map_comp]
                exact congr_arg F.map (by simpa using γ.w f) } }
      naturality := fun _ _ η => by
        apply colimit.hom_ext
        intro k
        simp [ev, η.naturality] }
  let ret : ev ⟶ (colim : (K ⥤ Type u) ⥤ Type u) :=
    { app := fun F => colimit.ι F γ.pt
      naturality := fun _ _ _ => by simp [ev] }
  have hsec : inc ≫ ret = 𝟙 (colim : (K ⥤ Type u) ⥤ Type u) := by
    ext F : 2
    apply colimit.hom_ext
    intro k
    simp [inc, ret, colimit.w]
  exact preservesLimitsOfSize_of_retract inc ret hsec

/-- If `colim : (K ⥤ Type u) ⥤ Type u` preserves all small limits, then `𝟭 K` has a cocone. -/
private lemma nonempty_cocone_id_of_colimPreservesAllLimits
    (hcolim : PreservesLimitsOfSize.{u, u} (colim : (K ⥤ Type u) ⥤ Type u)) :
    Nonempty (Cocone (𝟭 K)) := by
  have := hcolim
  let D : Kᵒᵖ ⥤ (K ⥤ Type u) := coyoneda
  let L : K ⥤ Type u := limit D
  have hsub : ∀ k : K, Subsingleton (colimit (D.obj (op k))) := fun k =>
    ⟨fun x y => by
      obtain ⟨j₁, f₁, rfl⟩ := Types.jointly_surjective' x
      obtain ⟨j₂, f₂, rfl⟩ := Types.jointly_surjective' y
      have h₁ : colimit.ι (D.obj (op k)) j₁ f₁ = colimit.ι (D.obj (op k)) k (𝟙 k) := by
        have hw := colimit.w_apply (D.obj (op k)) f₁ (𝟙 k)
        have hmap : (D.obj (op k)).map f₁ (𝟙 k) = f₁ := by
          change 𝟙 k ≫ f₁ = f₁
          exact Category.id_comp f₁
        rw [hmap] at hw
        exact hw
      have h₂ : colimit.ι (D.obj (op k)) j₂ f₂ = colimit.ι (D.obj (op k)) k (𝟙 k) := by
        have hw := colimit.w_apply (D.obj (op k)) f₂ (𝟙 k)
        have hmap : (D.obj (op k)).map f₂ (𝟙 k) = f₂ := by
          change 𝟙 k ≫ f₂ = f₂
          exact Category.id_comp f₂
        rw [hmap] at hw
        exact hw
      exact h₁.trans h₂.symm⟩
  have hne : ∀ k : K, Nonempty (colimit (D.obj (op k))) := fun k =>
    ⟨colimit.ι (D.obj (op k)) k (𝟙 k)⟩
  let isoLim : colimit L ≅ limit (D ⋙ colim) := preservesLimitIso colim D
  have hlim_ne : Nonempty (limit (D ⋙ colim)) :=
    ⟨(Types.limitEquivSections (D ⋙ colim)).symm
      ⟨fun k => (hne k.unop).some, fun {k₁ k₂} _ => (hsub k₂.unop).elim _ _⟩⟩
  have hcol_ne : Nonempty (colimit L) := ⟨isoLim.inv hlim_ne.some⟩
  obtain ⟨k₀, α, _⟩ := Types.jointly_surjective' hcol_ne.some
  let evIso : L.obj k₀ ≅ limit (D ⋙ (evaluation K (Type u)).obj k₀) :=
    preservesLimitIso ((evaluation K (Type u)).obj k₀) D
  let sα := Types.limitEquivSections (D ⋙ (evaluation K (Type u)).obj k₀) (evIso.hom α)
  exact ⟨{ pt := k₀
           ι :=
             { app := fun k => sα.1 (op k)
               naturality := fun {k₁ k₂} u => by
                 dsimp
                 rw [Category.comp_id]
                 exact sα.2 u.op } }⟩

end AbsColimit

/-! ## Section 2: Necessity proofs for Q1 and Q2 -/

private inductive WithInit (J : Type u) : Type u
  | none : WithInit J
  | some : J → WithInit J

private def withInitHom {J : Type u} [SmallCategory.{u} J] : WithInit J → WithInit J → Type u
  | .none, .none => PUnit.{u + 1}
  | .none, .some _ => PUnit.{u + 1}
  | .some _, .none => PEmpty.{u + 1}
  | .some a, .some b => a ⟶ b

private instance withInitCat (J : Type u) [SmallCategory.{u} J] :
    SmallCategory.{u} (WithInit J) where
  Hom := withInitHom
  id
    | .none => PUnit.unit
    | .some a => 𝟙 a
  comp {x y z} f g :=
    match x, y, z with
    | .none, .none, .none => PUnit.unit
    | .none, .none, .some _ => PUnit.unit
    | .none, .some _, .some _ => PUnit.unit
    | .some _, .some _, .some _ => f ≫ g
    | .none, .some _, .none => g.elim
    | .some _, .none, _ => f.elim
    | .some _, .some _, .none => g.elim
  id_comp {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .none, .some _ => rfl
    | .some _, .some _ => Category.id_comp f
    | .some _, .none => f.elim
  comp_id {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .none, .some _ => rfl
    | .some _, .some _ => Category.comp_id f
    | .some _, .none => f.elim
  assoc {w x y z} f g h :=
    match w, x, y, z with
    | .none, .none, .none, .none => rfl
    | .none, .none, .none, .some _ => rfl
    | .none, .none, .some _, .some _ => rfl
    | .none, .some _, .some _, .some _ => rfl
    | .some _, .some _, .some _, .some _ => Category.assoc f g h
    | .none, .none, .some _, .none => h.elim
    | .none, .some _, .none, _ => g.elim
    | .none, .some _, .some _, .none => h.elim
    | .some _, .none, _, _ => f.elim
    | .some _, .some _, .none, _ => g.elim
    | .some _, .some _, .some _, .none => h.elim

private def withInitIncl (J : Type u) [SmallCategory.{u} J] : J ⥤ WithInit J where
  obj := .some
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def withInitCone (J : Type u) [SmallCategory.{u} J] : Cone (withInitIncl J) where
  pt := .none
  π :=
    { app := fun _ => PUnit.unit
      naturality := fun {_ _} _ => rfl }

private inductive WithTerm (K : Type u) : Type u
  | none : WithTerm K
  | some : K → WithTerm K

private def withTermHom {K : Type u} [SmallCategory.{u} K] : WithTerm K → WithTerm K → Type u
  | .none, .none => PUnit.{u + 1}
  | .some _, .none => PUnit.{u + 1}
  | .none, .some _ => PEmpty.{u + 1}
  | .some a, .some b => a ⟶ b

private instance withTermCat (K : Type u) [SmallCategory.{u} K] :
    SmallCategory.{u} (WithTerm K) where
  Hom := withTermHom
  id
    | .none => PUnit.unit
    | .some a => 𝟙 a
  comp {x y z} f g :=
    match x, y, z with
    | .none, .none, .none => PUnit.unit
    | .some _, .none, .none => PUnit.unit
    | .some _, .some _, .none => PUnit.unit
    | .some _, .some _, .some _ => f ≫ g
    | .none, .some _, .none => f.elim
    | .none, .none, .some _ => g.elim
    | .none, .some _, .some _ => f.elim
    | .some _, .none, .some _ => g.elim
  id_comp {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .some _, .none => rfl
    | .some _, .some _ => Category.id_comp f
    | .none, .some _ => f.elim
  comp_id {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .some _, .none => rfl
    | .some _, .some _ => Category.comp_id f
    | .none, .some _ => f.elim
  assoc {w x y z} f g h :=
    match w, x, y, z with
    | .none, .none, .none, .none => rfl
    | .some _, .none, .none, .none => rfl
    | .some _, .some _, .none, .none => rfl
    | .some _, .some _, .some _, .none => rfl
    | .some _, .some _, .some _, .some _ => Category.assoc f g h
    | .none, .none, .none, .some _ => h.elim
    | .none, .none, .some _, _ => g.elim
    | .none, .some _, _, _ => f.elim
    | .some _, .none, .some _, _ => g.elim
    | .some _, .some _, .none, .some _ => h.elim

private def withTermIncl (K : Type u) [SmallCategory.{u} K] : K ⥤ WithTerm K where
  obj := .some
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def withTermCocone (K : Type u) [SmallCategory.{u} K] : Cocone (withTermIncl K) where
  pt := .none
  ι :=
    { app := fun _ => PUnit.unit
      naturality := fun {_ _} _ => rfl }

private def unitSketch (T : SketchType.{u}) : Sketch T where
  carrier := PUnit.{u + 1}
  cat := inferInstance
  limIdx := PEmpty.{u + 1}
  lim i := i.elim
  lim_mem i := i.elim
  colimIdx := PEmpty.{u + 1}
  colim i := i.elim
  colim_mem i := i.elim

private lemma isAbsLimitShape_of_hasAllRightAdjoints {T : SketchType.{u}}
    (hT : HasAllRightAdjoints T) {J : SmallCat.{u}} (hJ : J ∈ T.limShapes) :
    IsAbsLimitShape J := by
  let : SmallCategory.{u} J.carrier := J.str
  let S' : Sketch T :=
    { carrier := WithInit J.carrier
      cat := withInitCat J.carrier
      limIdx := PUnit.{u + 1}
      lim _ := ⟨J, withInitIncl J.carrier, withInitCone J.carrier⟩
      lim_mem _ := hJ
      colimIdx := PEmpty.{u + 1}
      colim i := i.elim
      colim_mem i := i.elim }
  let f : SketchHom (unitSketch T) S' :=
    { toFunctor := (Functor.const PUnit.{u + 1}).obj (WithInit.none : WithInit J.carrier)
      map_lim i := i.elim
      map_colim i := i.elim }
  have := hT (unitSketch T) S' f
  let extend : (J.carrier ⥤ Type u) ⥤ Model S' :=
    { obj := fun D =>
        { toFunctor :=
            { obj := fun
                | .none => limit D
                | .some j => D.obj j
              map := fun {x y} g =>
                match x, y with
                | .none, .none => 𝟙 (limit D)
                | .none, .some j => limit.π D j
                | .some _, .none => g.elim
                | .some _, .some _ => D.map g
              map_id := fun
                | .none => rfl
                | .some j => D.map_id j
              map_comp := fun {x y z} g h =>
                match x, y, z with
                | .none, .none, .none => (Category.id_comp _).symm
                | .none, .none, .some _ => (Category.id_comp _).symm
                | .none, .some _, .some _ => (limit.w D h).symm
                | .some _, .some _, .some _ => D.map_comp g h
                | .none, .some _, .none => h.elim
                | .some _, .none, _ => g.elim
                | .some _, .some _, .none => h.elim }
          preserves_lim := fun _ => ⟨limit.isLimit D⟩
          preserves_colim := fun i => i.elim }
      map := fun {D₁ D₂} η =>
        { app := fun
            | .none => limMap η
            | .some j => η.app j
          naturality := fun {x y} g =>
            match x, y with
            | .none, .none => by simp
            | .none, .some j => by simp
            | .some _, .none => g.elim
            | .some _, .some _ => η.naturality g }
      map_id := fun D => NatTrans.ext (funext fun x => by
        cases x with
        | none =>
          change limMap (𝟙 D) = 𝟙 (limit D)
          apply limit.hom_ext; intro j; simp
        | some j => rfl)
      map_comp := fun η θ => NatTrans.ext (funext fun x => by
        cases x with
        | none =>
          change limMap (η ≫ θ) = limMap η ≫ limMap θ
          apply limit.hom_ext; intro j; simp
        | some j => rfl) }
  let := (unitSketch T).cat
  let evalUnit : Model (unitSketch T) ⥤ Type u :=
    { obj := fun M => M.toFunctor.obj PUnit.unit
      map := fun α => α.app PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let eUnit : Type u ⥤ Model (unitSketch T) :=
    { obj := fun X =>
        { toFunctor := (Functor.const PUnit.{u + 1}).obj X
          preserves_lim := fun i => i.elim
          preserves_colim := fun i => i.elim }
      map := fun g => { app := fun _ => g }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let restrict : Model S' ⥤ (J.carrier ⥤ Type u) :=
    { obj := fun M => withInitIncl J.carrier ⋙ M.toFunctor
      map := fun α => Functor.whiskerLeft (withInitIncl J.carrier) α
      map_id := fun _ => Functor.whiskerLeft_id _
      map_comp := fun α β => Functor.whiskerLeft_comp _ α β }
  let adj := Adjunction.ofIsLeftAdjoint (resFunctor f)
  let R : Type u ⥤ (J.carrier ⥤ Type u) := eUnit ⋙ (resFunctor f).rightAdjoint ⋙ restrict
  let homEquivLim (D : J.carrier ⥤ Type u) (X : Type u) : (lim.obj D ⟶ X) ≃ (D ⟶ R.obj X) :=
    let e1 (D : J.carrier ⥤ Type u) (X : Type u) :
        (lim.obj D ⟶ X) ≃ ((resFunctor f).obj (extend.obj D) ⟶ eUnit.obj X) :=
      { toFun := fun g =>
          { app := fun _ => g
            naturality := fun _ _ _ => by
              change 𝟙 _ ≫ g = g ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id] }
        invFun := fun α => α.app PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun α => NatTrans.ext (funext fun ⟨⟩ => rfl) }
    let e3_inv (D : J.carrier ⥤ Type u) (M : Model S') (β : D ⟶ restrict.obj M) :
        extend.obj D ⟶ M :=
      let hlimM : IsLimit (M.toFunctor.mapCone (withInitCone J.carrier)) :=
        (M.preserves_lim PUnit.unit).some
      let isoPt : M.toFunctor.obj .none ≅ limit (withInitIncl J.carrier ⋙ M.toFunctor) :=
        hlimM.conePointUniqueUpToIso (limit.isLimit _)
      { app := fun
          | .none => limMap β ≫ isoPt.inv
          | .some j => β.app j
        naturality := fun {x y} g =>
          match x, y with
          | .none, .none => by
            change 𝟙 _ ≫ (limMap β ≫ isoPt.inv) = (limMap β ≫ isoPt.inv) ≫ M.toFunctor.map g
            rw [show g = 𝟙 (WithInit.none : WithInit J.carrier) from rfl, M.toFunctor.map_id,
              Category.id_comp, Category.comp_id]
          | .none, .some j => by
            change limit.π D j ≫ β.app j =
              (limMap β ≫ isoPt.inv) ≫ M.toFunctor.map ((withInitCone J.carrier).π.app j)
            have hw : isoPt.inv ≫ M.toFunctor.map ((withInitCone J.carrier).π.app j) =
                limit.π (withInitIncl J.carrier ⋙ M.toFunctor) j :=
              hlimM.conePointUniqueUpToIso_inv_comp (limit.isLimit _) j
            rw [Category.assoc, hw]
            exact (limMap_π β j).symm
          | .some _, .none => g.elim
          | .some _, .some _ => β.naturality g }
    let e3 (D : J.carrier ⥤ Type u) (M : Model S') : (extend.obj D ⟶ M) ≃ (D ⟶ restrict.obj M) :=
      { toFun := fun α => Functor.whiskerLeft (withInitIncl J.carrier) α
        invFun := e3_inv D M
        left_inv := fun α => NatTrans.ext (funext fun x => by
          cases x with
          | none =>
            let hlimM' : IsLimit (M.toFunctor.mapCone (withInitCone J.carrier)) :=
              (M.preserves_lim PUnit.unit).some
            apply hlimM'.hom_ext
            intro j
            change (limMap (Functor.whiskerLeft (withInitIncl J.carrier) α) ≫
              (hlimM'.conePointUniqueUpToIso (limit.isLimit _)).inv) ≫
                M.toFunctor.map ((withInitCone J.carrier).π.app j) =
              α.app .none ≫ M.toFunctor.map ((withInitCone J.carrier).π.app j)
            have hw : (hlimM'.conePointUniqueUpToIso (limit.isLimit _)).inv ≫
                M.toFunctor.map ((withInitCone J.carrier).π.app j) =
                limit.π (withInitIncl J.carrier ⋙ M.toFunctor) j :=
              hlimM'.conePointUniqueUpToIso_inv_comp (limit.isLimit _) j
            rw [Category.assoc, hw]
            exact (limMap_π (Functor.whiskerLeft (withInitIncl J.carrier) α) j).trans
              (α.naturality ((withInitCone J.carrier).π.app j))
          | some _ => rfl)
        right_inv := fun _ => rfl }
    (e1 D X).trans ((adj.homEquiv (extend.obj D) (eUnit.obj X)).trans
      (e3 D ((resFunctor f).rightAdjoint.obj (eUnit.obj X))))
  let limAdj : (lim : (J.carrier ⥤ Type u) ⥤ Type u) ⊣ R :=
    Adjunction.mkOfHomEquiv
      { homEquiv := homEquivLim
        homEquiv_naturality_left_symm := fun {D₁ D₂ X} u v => by
          let M := (resFunctor f).rightAdjoint.obj (eUnit.obj X)
          let hlimM : IsLimit (M.toFunctor.mapCone (withInitCone J.carrier)) :=
            (M.preserves_lim PUnit.unit).some
          let isoPt : M.toFunctor.obj .none ≅ limit (withInitIncl J.carrier ⋙ M.toFunctor) :=
            hlimM.conePointUniqueUpToIso (limit.isLimit _)
          have he3 : (homEquivLim D₁ X).symm (u ≫ v) =
              ((adj.homEquiv _ _).symm (extend.map u ≫
                ({ app := fun
                    | .none => limMap v ≫ isoPt.inv
                    | .some j => v.app j
                   naturality := fun {x y} g =>
                    match x, y with
                    | .none, .none => by
                      change 𝟙 _ ≫ (limMap v ≫ isoPt.inv) =
                        (limMap v ≫ isoPt.inv) ≫ M.toFunctor.map g
                      rw [show g = 𝟙 (WithInit.none : WithInit J.carrier) from rfl,
                        M.toFunctor.map_id, Category.id_comp, Category.comp_id]
                    | .none, .some j => by
                      change limit.π D₂ j ≫ v.app j =
                        (limMap v ≫ isoPt.inv) ≫
                          M.toFunctor.map ((withInitCone J.carrier).π.app j)
                      have hw : isoPt.inv ≫ M.toFunctor.map ((withInitCone J.carrier).π.app j) =
                          limit.π (withInitIncl J.carrier ⋙ M.toFunctor) j :=
                        hlimM.conePointUniqueUpToIso_inv_comp (limit.isLimit _) j
                      rw [Category.assoc, hw]
                      exact (limMap_π v j).symm
                    | .some _, .none => g.elim
                    | .some _, .some _ => v.naturality g } :
                  extend.obj D₂ ⟶ M))).app PUnit.unit :=
            congrArg (fun β => ((adj.homEquiv (extend.obj D₁) (eUnit.obj X)).symm β).app PUnit.unit)
              (NatTrans.ext (funext fun x => by
                cases x with
                | none =>
                  change limMap (u ≫ v) ≫ isoPt.inv = limMap u ≫ limMap v ≫ isoPt.inv
                  rw [← Category.assoc]
                  congr 1; apply limit.hom_ext; intro j; simp
                | some _ => rfl))
          rw [he3, adj.homEquiv_naturality_left_symm]
          rfl
        homEquiv_naturality_right := fun {D X₁ X₂} u v => by
          dsimp [homEquivLim]
          have h := adj.homEquiv_naturality_right
            ({ app := fun _ => u
               naturality := fun _ _ _ => by
                 change 𝟙 _ ≫ u = u ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id] } :
              (resFunctor f).obj (extend.obj D) ⟶ eUnit.obj X₁) (eUnit.map v)
          exact congrArg (Functor.whiskerLeft (withInitIncl J.carrier)) h }
  have : (lim : (J.carrier ⥤ Type u) ⥤ Type u).IsLeftAdjoint := limAdj.isLeftAdjoint
  exact nonempty_cone_id_of_limPreservesAllColimits inferInstance

private lemma isAbsColimitShape_of_hasAllLeftAdjoints {T : SketchType.{u}}
    (hT : HasAllLeftAdjoints T) {K : SmallCat.{u}} (hK : K ∈ T.colimShapes) :
    IsAbsColimitShape K := by
  let : SmallCategory.{u} K.carrier := K.str
  let S' : Sketch T :=
    { carrier := WithTerm K.carrier
      cat := withTermCat K.carrier
      limIdx := PEmpty.{u + 1}
      lim i := i.elim
      lim_mem i := i.elim
      colimIdx := PUnit.{u + 1}
      colim _ := ⟨K, withTermIncl K.carrier, withTermCocone K.carrier⟩
      colim_mem _ := hK }
  let f : SketchHom (unitSketch T) S' :=
    { toFunctor := (Functor.const PUnit.{u + 1}).obj (WithTerm.none : WithTerm K.carrier)
      map_lim i := i.elim
      map_colim i := i.elim }
  have := hT (unitSketch T) S' f
  let extend : (K.carrier ⥤ Type u) ⥤ Model S' :=
    { obj := fun D =>
        { toFunctor :=
            { obj := fun
                | .none => colimit D
                | .some k => D.obj k
              map := fun {x y} g =>
                match x, y with
                | .none, .none => 𝟙 (colimit D)
                | .some k, .none => colimit.ι D k
                | .none, .some _ => g.elim
                | .some _, .some _ => D.map g
              map_id := fun
                | .none => rfl
                | .some k => D.map_id k
              map_comp := fun {x y z} g h =>
                match x, y, z with
                | .none, .none, .none => (Category.id_comp _).symm
                | .some _, .none, .none => (Category.comp_id _).symm
                | .some _, .some _, .none => (colimit.w D g).symm
                | .some _, .some _, .some _ => D.map_comp g h
                | .none, .some _, _ => g.elim
                | .none, .none, .some _ => h.elim
                | .some _, .none, .some _ => h.elim }
          preserves_lim := fun i => i.elim
          preserves_colim := fun _ => ⟨colimit.isColimit D⟩ }
      map := fun {D₁ D₂} η =>
        { app := fun
            | .none => colimMap η
            | .some k => η.app k
          naturality := fun {x y} g =>
            match x, y with
            | .none, .none => by simp
            | .some _, .none => by simp
            | .none, .some _ => g.elim
            | .some _, .some _ => η.naturality g }
      map_id := fun D => NatTrans.ext (funext fun x => by
        cases x with
        | none =>
          change colimMap (𝟙 D) = 𝟙 (colimit D)
          apply colimit.hom_ext; intro k; simp
        | some k => rfl)
      map_comp := fun η θ => NatTrans.ext (funext fun x => by
        cases x with
        | none =>
          change colimMap (η ≫ θ) = colimMap η ≫ colimMap θ
          apply colimit.hom_ext; intro k; simp
        | some k => rfl) }
  let := (unitSketch T).cat
  let evalUnit : Model (unitSketch T) ⥤ Type u :=
    { obj := fun M => M.toFunctor.obj PUnit.unit
      map := fun α => α.app PUnit.unit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let eUnit : Type u ⥤ Model (unitSketch T) :=
    { obj := fun X =>
        { toFunctor := (Functor.const PUnit.{u + 1}).obj X
          preserves_lim := fun i => i.elim
          preserves_colim := fun i => i.elim }
      map := fun g => { app := fun _ => g }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let restrict : Model S' ⥤ (K.carrier ⥤ Type u) :=
    { obj := fun M => withTermIncl K.carrier ⋙ M.toFunctor
      map := fun α => Functor.whiskerLeft (withTermIncl K.carrier) α
      map_id := fun _ => Functor.whiskerLeft_id _
      map_comp := fun α β => Functor.whiskerLeft_comp _ α β }
  let adj := Adjunction.ofIsRightAdjoint (resFunctor f)
  let L : Type u ⥤ (K.carrier ⥤ Type u) := eUnit ⋙ (resFunctor f).leftAdjoint ⋙ restrict
  let homEquivColim (X : Type u) (D : K.carrier ⥤ Type u) : (L.obj X ⟶ D) ≃ (X ⟶ colim.obj D) :=
    let e1 (M : Model S') : (restrict.obj M ⟶ D) ≃ (M ⟶ extend.obj D) :=
      let hcolM : IsColimit (M.toFunctor.mapCocone (withTermCocone K.carrier)) :=
        (M.preserves_colim PUnit.unit).some
      let isoPt : colimit (withTermIncl K.carrier ⋙ M.toFunctor) ≅ M.toFunctor.obj .none :=
        (colimit.isColimit _).coconePointUniqueUpToIso hcolM
      { toFun := fun β =>
          { app := fun
              | .none => isoPt.inv ≫ colimMap β
              | .some k => β.app k
            naturality := fun {x y} g =>
              match x, y with
              | .none, .none => by
                change M.toFunctor.map g ≫ (isoPt.inv ≫ colimMap β) =
                  (isoPt.inv ≫ colimMap β) ≫ 𝟙 _
                rw [show g = 𝟙 (WithTerm.none : WithTerm K.carrier) from rfl, M.toFunctor.map_id,
                  Category.id_comp, Category.comp_id]
              | .some k, .none => by
                change M.toFunctor.map ((withTermCocone K.carrier).ι.app k) ≫
                  (isoPt.inv ≫ colimMap β) = β.app k ≫ colimit.ι D k
                have hw := (colimit.isColimit (withTermIncl K.carrier ⋙ M.toFunctor)
                  ).comp_coconePointUniqueUpToIso_inv hcolM k
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ colimMap β) hw).trans (colimit.ι_desc _ k))
              | .none, .some _ => g.elim
              | .some _, .some _ => β.naturality g }
        invFun := fun α => Functor.whiskerLeft (withTermIncl K.carrier) α
        left_inv := fun _ => rfl
        right_inv := fun α => NatTrans.ext (funext fun x => by
          cases x with
          | none =>
            let hcolM' : IsColimit (M.toFunctor.mapCocone (withTermCocone K.carrier)) :=
              (M.preserves_colim PUnit.unit).some
            apply hcolM'.hom_ext
            intro k
            change M.toFunctor.map ((withTermCocone K.carrier).ι.app k) ≫
              (((colimit.isColimit _).coconePointUniqueUpToIso hcolM').inv ≫
                colimMap (Functor.whiskerLeft (withTermIncl K.carrier) α)) =
              M.toFunctor.map ((withTermCocone K.carrier).ι.app k) ≫ α.app .none
            have hw := (colimit.isColimit (withTermIncl K.carrier ⋙ M.toFunctor)
              ).comp_coconePointUniqueUpToIso_inv hcolM' k
            rw [← Category.assoc]
            exact (congrArg (· ≫ colimMap _) hw).trans
              ((colimit.ι_desc _ k).trans (α.naturality ((withTermCocone K.carrier).ι.app k)).symm)
          | some _ => rfl) }
    let e2 : ((resFunctor f).leftAdjoint.obj (eUnit.obj X) ⟶ extend.obj D) ≃
        (eUnit.obj X ⟶ (resFunctor f).obj (extend.obj D)) :=
      adj.homEquiv (eUnit.obj X) (extend.obj D)
    let e3 : (eUnit.obj X ⟶ (resFunctor f).obj (extend.obj D)) ≃ (X ⟶ colim.obj D) :=
      { toFun := fun α => α.app PUnit.unit
        invFun := fun g =>
          { app := fun _ => g
            naturality := fun _ _ _ => by
              change 𝟙 _ ≫ g = g ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id] }
        left_inv := fun α => NatTrans.ext (funext fun ⟨⟩ => rfl)
        right_inv := fun _ => rfl }
    (e1 ((resFunctor f).leftAdjoint.obj (eUnit.obj X))).trans (e2.trans e3)
  let colimAdj : L ⊣ (colim : (K.carrier ⥤ Type u) ⥤ Type u) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := homEquivColim
        homEquiv_naturality_left_symm := fun {X₁ X₂ D} u v => by
          have hcomp := adj.homEquiv_naturality_left_symm (eUnit.map u)
            ({ app := fun _ => v
               naturality := fun _ _ _ => by
                 change 𝟙 _ ≫ v = v ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id] } :
              eUnit.obj X₂ ⟶ (resFunctor f).obj (extend.obj D))
          exact congrArg (Functor.whiskerLeft (withTermIncl K.carrier)) hcomp
        homEquiv_naturality_right := fun {X D₁ D₂} u v => by
          let M := (resFunctor f).leftAdjoint.obj (eUnit.obj X)
          let hcolM : IsColimit (M.toFunctor.mapCocone (withTermCocone K.carrier)) :=
            (M.preserves_colim PUnit.unit).some
          let isoPt : colimit (withTermIncl K.carrier ⋙ M.toFunctor) ≅ M.toFunctor.obj .none :=
            (colimit.isColimit _).coconePointUniqueUpToIso hcolM
          let mkE (D : K.carrier ⥤ Type u) (β : restrict.obj M ⟶ D) : M ⟶ extend.obj D :=
            { app := fun
                | .none => isoPt.inv ≫ colimMap β
                | .some k => β.app k
              naturality := fun {x y} g =>
                match x, y with
                | .none, .none => by
                  change M.toFunctor.map g ≫ (isoPt.inv ≫ colimMap β) =
                    (isoPt.inv ≫ colimMap β) ≫ 𝟙 _
                  rw [show g = 𝟙 (WithTerm.none : WithTerm K.carrier) from rfl, M.toFunctor.map_id,
                    Category.id_comp, Category.comp_id]
                | .some k, .none => by
                  change M.toFunctor.map ((withTermCocone K.carrier).ι.app k) ≫
                    (isoPt.inv ≫ colimMap β) = β.app k ≫ colimit.ι D k
                  have hw := (colimit.isColimit (withTermIncl K.carrier ⋙ M.toFunctor)
                    ).comp_coconePointUniqueUpToIso_inv hcolM k
                  exact (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ colimMap β) hw).trans (colimit.ι_desc _ k))
                | .none, .some _ => g.elim
                | .some _, .some _ => β.naturality g }
          have he1 : mkE D₂ (u ≫ v) = mkE D₁ u ≫ extend.map v :=
            NatTrans.ext (funext fun x => by
              cases x with
              | none =>
                change isoPt.inv ≫ colimMap (u ≫ v) = (isoPt.inv ≫ colimMap u) ≫ colimMap v
                rw [Category.assoc]
                congr 1; apply colimit.hom_ext; intro k; simp
              | some _ => rfl)
          change (adj.homEquiv _ _ (mkE D₂ (u ≫ v))).app PUnit.unit =
            (adj.homEquiv _ _ (mkE D₁ u)).app PUnit.unit ≫ colim.map v
          rw [he1, adj.homEquiv_naturality_right]
          rfl }
  have : (colim : (K.carrier ⥤ Type u) ⥤ Type u).IsRightAdjoint := colimAdj.isRightAdjoint
  exact nonempty_cocone_id_of_colimPreservesAllLimits inferInstance

/-! ## Section 3: Sufficiency for Q1 (right adjoint via small submodels & wide pushout) -/

section Q1Suff

/-- Forgetful functor from `Model S` to `S.carrier ⥤ Type u`. -/
private def forgetModel {T : SketchType.{u}} (S : Sketch T) :
    Model S ⥤ (letI := S.cat; S.carrier ⥤ Type u) :=
  letI := S.cat
  { obj := Model.toFunctor
    map := fun α => α
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- Under `hT`, `Model S'` is closed under all small colimits in `S'.carrier ⥤ Type u`. -/
private lemma isModel_of_isColimit {T : SketchType.{u}}
    (hT : ∀ J ∈ T.limShapes, IsAbsLimitShape J)
    {S' : Sketch T} {A : Type*} [Category* A] [HasColimitsOfShape A (Type u)] (D : A ⥤ Model S')
    (F : letI := S'.cat; S'.carrier ⥤ Type u)
    (c : letI := S'.cat; Cocone (D ⋙ forgetModel S'))
    (hpt : letI := S'.cat; c.pt = F)
    (hc : letI := S'.cat; IsColimit c) :
    letI := S'.cat
    (∀ i : S'.limIdx, letI := (S'.lim i).shape.str
      Nonempty (IsLimit (F.mapCone (S'.lim i).cone))) ∧
    (∀ i : S'.colimIdx, letI := (S'.colim i).shape.str
      Nonempty (IsColimit (F.mapCocone (S'.colim i).cocone))) := by
  let := S'.cat
  subst hpt
  have hev : ∀ s : S'.carrier,
      IsColimit (((evaluation S'.carrier (Type u)).obj s).mapCocone c) :=
    fun s => isColimitOfPreserves _ hc
  constructor
  · intro i
    let := (S'.lim i).shape.str
    obtain ⟨γ⟩ := hT (S'.lim i).shape (S'.lim_mem i)
    let j₀ := γ.pt
    let e : j₀ ⟶ j₀ := γ.π.app j₀
    let lc := (S'.lim i).cone
    let d := (S'.lim i).diag
    rw [isLimit_iff_bijective_fixed γ (c.pt.mapCone lc)]
    have heq_map : ∀ (a : A) (x : (D.obj a).toFunctor.obj lc.pt),
        (c.ι.app a).app (d.obj j₀) ((D.obj a).toFunctor.map (lc.π.app j₀) x) =
          c.pt.map (lc.π.app j₀) ((c.ι.app a).app lc.pt x) := fun a x =>
      ConcreteCategory.congr_hom ((c.ι.app a).naturality (lc.π.app j₀)) x
    have hbij_a : ∀ a : A, Function.Bijective (fun x : (D.obj a).toFunctor.obj lc.pt =>
        (⟨(D.obj a).toFunctor.map (lc.π.app j₀) x, by
          have hw := ConcreteCategory.congr_hom
            (((D.obj a).toFunctor.mapCone lc).w e) x
          simpa using hw⟩ :
          {y : (D.obj a).toFunctor.obj (d.obj j₀) //
            (D.obj a).toFunctor.map (d.map e) y = y})) :=
      fun a => (isLimit_iff_bijective_fixed γ ((D.obj a).toFunctor.mapCone lc)).1
        ((D.obj a).preserves_lim i)
    have hsurj : Function.Surjective (fun x : c.pt.obj lc.pt =>
        (⟨c.pt.map (lc.π.app j₀) x, by
          have hw := ConcreteCategory.congr_hom ((c.pt.mapCone lc).w e) x
          simpa using hw⟩ :
          {y : c.pt.obj (d.obj j₀) // c.pt.map (d.map e) y = y})) := by
      rintro ⟨y, hy⟩
      obtain ⟨a, y₀, hy₀⟩ := Types.jointly_surjective _ (hev (d.obj j₀)) y
      let y₁ := (D.obj a).toFunctor.map (d.map e) y₀
      have hy₁_fix : (D.obj a).toFunctor.map (d.map e) y₁ = y₁ := by
        have hee : e ≫ e = e := by simpa [e] using γ.w e
        change (D.obj a).toFunctor.map (d.map e) ((D.obj a).toFunctor.map (d.map e) y₀) = _
        have hcomp := ConcreteCategory.congr_hom
          ((D.obj a).toFunctor.map_comp (d.map e) (d.map e)).symm y₀
        have hd : d.map e ≫ d.map e = d.map e := by rw [← d.map_comp, hee]
        exact hcomp.trans (congr_arg (fun g => (D.obj a).toFunctor.map g y₀) hd)
      obtain ⟨x₀, hx₀⟩ := (hbij_a a).2 ⟨y₁, hy₁_fix⟩
      refine ⟨(c.ι.app a).app lc.pt x₀, Subtype.ext ?_⟩
      have hx₀' : (D.obj a).toFunctor.map (lc.π.app j₀) x₀ = y₁ := congr_arg Subtype.val hx₀
      calc c.pt.map (lc.π.app j₀) ((c.ι.app a).app lc.pt x₀)
          = (c.ι.app a).app (d.obj j₀) ((D.obj a).toFunctor.map (lc.π.app j₀) x₀) :=
            (heq_map a x₀).symm
        _ = (c.ι.app a).app (d.obj j₀) ((D.obj a).toFunctor.map (d.map e) y₀) := by rw [hx₀']
        _ = c.pt.map (d.map e) ((c.ι.app a).app (d.obj j₀) y₀) :=
            ConcreteCategory.congr_hom ((c.ι.app a).naturality (d.map e)) y₀
        _ = c.pt.map (d.map e) y := by
            have hy₀' : (c.ι.app a).app (d.obj j₀) y₀ = y := hy₀
            rw [hy₀']
        _ = y := hy
    have hinj : Function.Injective (fun x : c.pt.obj lc.pt =>
        (⟨c.pt.map (lc.π.app j₀) x, by
          have hw := ConcreteCategory.congr_hom ((c.pt.mapCone lc).w e) x
          simpa using hw⟩ :
          {y : c.pt.obj (d.obj j₀) // c.pt.map (d.map e) y = y})) := by
      intro x₁ x₂ hx
      have hxeq : c.pt.map (lc.π.app j₀) x₁ = c.pt.map (lc.π.app j₀) x₂ :=
        congr_arg Subtype.val hx
      obtain ⟨a₁, x₁', hx₁'⟩ := Types.jointly_surjective _ (hev lc.pt) x₁
      obtain ⟨a₂, x₂', hx₂'⟩ := Types.jointly_surjective _ (hev lc.pt) x₂
      let E₀ := D ⋙ forgetModel S' ⋙ (evaluation S'.carrier (Type u)).obj (d.obj j₀)
      let E₁ := D ⋙ forgetModel S' ⋙ (evaluation S'.carrier (Type u)).obj lc.pt
      have heq_in : (c.ι.app a₁).app (d.obj j₀) ((D.obj a₁).toFunctor.map (lc.π.app j₀) x₁') =
          (c.ι.app a₂).app (d.obj j₀) ((D.obj a₂).toFunctor.map (lc.π.app j₀) x₂') := by
        rw [heq_map a₁ x₁', heq_map a₂ x₂']
        have hx₁ : (c.ι.app a₁).app lc.pt x₁' = x₁ := hx₁'
        have hx₂ : (c.ι.app a₂).app lc.pt x₂' = x₂ := hx₂'
        rw [hx₁, hx₂, hxeq]
      let iso₀ := (hev (d.obj j₀)).coconePointUniqueUpToIso (colimit.isColimit E₀)
      have hcol_eq : colimit.ι E₀ a₁ ((D.obj a₁).toFunctor.map (lc.π.app j₀) x₁') =
          colimit.ι E₀ a₂ ((D.obj a₂).toFunctor.map (lc.π.app j₀) x₂') := by
        have h1 := ConcreteCategory.congr_hom
          ((hev (d.obj j₀)).comp_coconePointUniqueUpToIso_hom (colimit.isColimit E₀) a₁)
          ((D.obj a₁).toFunctor.map (lc.π.app j₀) x₁')
        have h2 := ConcreteCategory.congr_hom
          ((hev (d.obj j₀)).comp_coconePointUniqueUpToIso_hom (colimit.isColimit E₀) a₂)
          ((D.obj a₂).toFunctor.map (lc.π.app j₀) x₂')
        exact h1.symm.trans ((congr_arg iso₀.hom heq_in).trans h2)
      have hrel := Types.colimit_eq hcol_eq
      have liftFixed : ∀ (a : A) (y : E₀.obj a),
          {x : E₁.obj a // (D.obj a).toFunctor.map (lc.π.app j₀) x =
            (D.obj a).toFunctor.map (d.map e) y} := fun a y =>
        ⟨((hbij_a a).2 ⟨(D.obj a).toFunctor.map (d.map e) y, by
            have hee : e ≫ e = e := by simpa [e] using γ.w e
            have hcomp := ConcreteCategory.congr_hom
              ((D.obj a).toFunctor.map_comp (d.map e) (d.map e)).symm y
            have hd : d.map e ≫ d.map e = d.map e := by rw [← d.map_comp, hee]
            exact hcomp.trans (congr_arg (fun g => (D.obj a).toFunctor.map g y) hd)⟩).choose,
         congr_arg Subtype.val ((hbij_a a).2 _).choose_spec⟩
      have hstep : ∀ {p q : Σ a : A, E₀.obj a},
          Relation.EqvGen E₀.ColimitTypeRel p q →
          (c.ι.app p.1).app lc.pt (liftFixed p.1 p.2).1 =
            (c.ι.app q.1).app lc.pt (liftFixed q.1 q.2).1 := by
        intro p q h
        induction h with
        | rel u v huv =>
          obtain ⟨φ, hφ⟩ := huv
          have hlift_eq : (D.map φ).app lc.pt (liftFixed u.1 u.2).1 = (liftFixed v.1 v.2).1 := by
            apply (hbij_a v.1).1
            apply Subtype.ext
            calc (D.obj v.1).toFunctor.map (lc.π.app j₀)
                    ((D.map φ).app lc.pt (liftFixed u.1 u.2).1)
                = (D.map φ).app (d.obj j₀)
                    ((D.obj u.1).toFunctor.map (lc.π.app j₀) (liftFixed u.1 u.2).1) :=
                  (ConcreteCategory.congr_hom ((D.map φ).naturality (lc.π.app j₀)) _).symm
              _ = (D.map φ).app (d.obj j₀) ((D.obj u.1).toFunctor.map (d.map e) u.2) := by
                  rw [(liftFixed u.1 u.2).2]
              _ = (D.obj v.1).toFunctor.map (d.map e) ((D.map φ).app (d.obj j₀) u.2) :=
                  ConcreteCategory.congr_hom ((D.map φ).naturality (d.map e)) u.2
              _ = (D.obj v.1).toFunctor.map (d.map e) v.2 := by
                  have hφ' : (D.map φ).app (d.obj j₀) u.2 = v.2 := hφ.symm
                  rw [hφ']
              _ = (D.obj v.1).toFunctor.map (lc.π.app j₀) (liftFixed v.1 v.2).1 :=
                  (liftFixed v.1 v.2).2.symm
          have hw := ConcreteCategory.congr_hom (congr_app (c.w φ) lc.pt) (liftFixed u.1 u.2).1
          rw [← hlift_eq]
          exact hw.symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hself : ∀ (a : A) (x : E₁.obj a),
          (liftFixed a ((D.obj a).toFunctor.map (lc.π.app j₀) x)).1 = x := by
        intro a x
        apply (hbij_a a).1
        apply Subtype.ext
        change (D.obj a).toFunctor.map (lc.π.app j₀)
          (liftFixed a ((D.obj a).toFunctor.map (lc.π.app j₀) x)).1 =
          (D.obj a).toFunctor.map (lc.π.app j₀) x
        rw [(liftFixed a ((D.obj a).toFunctor.map (lc.π.app j₀) x)).2]
        exact ConcreteCategory.congr_hom (((D.obj a).toFunctor.mapCone lc).w e) x
      have hfinal := hstep (p := ⟨a₁, (D.obj a₁).toFunctor.map (lc.π.app j₀) x₁'⟩)
        (q := ⟨a₂, (D.obj a₂).toFunctor.map (lc.π.app j₀) x₂'⟩) hrel
      rw [hself a₁ x₁', hself a₂ x₂'] at hfinal
      exact hx₁'.symm.trans (hfinal.trans hx₂')
    exact ⟨hinj, hsurj⟩
  · intro i
    let := (S'.colim i).shape.str
    let cc := (S'.colim i).cocone
    let d := (S'.colim i).diag
    refine ⟨{
      desc := fun s =>
        let sA (a : A) : Cocone (d ⋙ (D.obj a).toFunctor) :=
          { pt := s.pt
            ι :=
              { app := fun k => (c.ι.app a).app (d.obj k) ≫ s.ι.app k
                naturality := fun {k₁ k₂} u => by
                  dsimp
                  rw [Category.comp_id]
                  have hnat := (c.ι.app a).naturality (d.map u)
                  have hw : c.pt.map (d.map u) ≫ s.ι.app k₂ = s.ι.app k₁ := by
                    simpa using s.w u
                  exact (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.ι.app k₂) hnat).trans
                      ((Category.assoc _ _ _).trans (congrArg _ hw))) } }
        let sEv : Cocone ((D ⋙ forgetModel S') ⋙ (evaluation S'.carrier (Type u)).obj cc.pt) :=
          { pt := s.pt
            ι :=
              { app := fun a => (((D.obj a).preserves_colim i).some).desc (sA a)
                naturality := fun {a b} φ => by
                  dsimp
                  refine Eq.trans ?_ (Category.comp_id _).symm
                  apply ((D.obj a).preserves_colim i).some.hom_ext
                  intro k
                  have hw : (D.map φ).app (d.obj k) ≫ (c.ι.app b).app (d.obj k) =
                      (c.ι.app a).app (d.obj k) :=
                    congr_app (c.w φ) (d.obj k)
                  have hfacB := ((D.obj b).preserves_colim i).some.fac (sA b) k
                  have hfacA := ((D.obj a).preserves_colim i).some.fac (sA a) k
                  exact (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) ((D.map φ).naturality (cc.ι.app k))).trans
                      ((Category.assoc _ _ _).trans
                        ((congrArg _ hfacB).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ s.ι.app k) hw).trans hfacA.symm))))) } }
        (hev cc.pt).desc sEv
      fac := fun s k => by
        apply (hev (d.obj k)).hom_ext
        intro a
        let sA (a' : A) : Cocone (d ⋙ (D.obj a').toFunctor) :=
          { pt := s.pt
            ι :=
              { app := fun j => (c.ι.app a').app (d.obj j) ≫ s.ι.app j
                naturality := fun {j₁ j₂} u => by
                  dsimp
                  rw [Category.comp_id]
                  have hnat := (c.ι.app a').naturality (d.map u)
                  have hw' : c.pt.map (d.map u) ≫ s.ι.app j₂ = s.ι.app j₁ := by
                    simpa using s.w u
                  exact (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ s.ι.app j₂) hnat).trans
                      ((Category.assoc _ _ _).trans (congrArg _ hw'))) } }
        let sEv : Cocone ((D ⋙ forgetModel S') ⋙ (evaluation S'.carrier (Type u)).obj cc.pt) :=
          { pt := s.pt
            ι :=
              { app := fun a' => (((D.obj a').preserves_colim i).some).desc (sA a')
                naturality := fun {a' b'} φ => by
                  dsimp
                  refine Eq.trans ?_ (Category.comp_id _).symm
                  apply ((D.obj a').preserves_colim i).some.hom_ext
                  intro j
                  have hw : (D.map φ).app (d.obj j) ≫ (c.ι.app b').app (d.obj j) =
                      (c.ι.app a').app (d.obj j) :=
                    congr_app (c.w φ) (d.obj j)
                  have hfacB := ((D.obj b').preserves_colim i).some.fac (sA b') j
                  have hfacA := ((D.obj a').preserves_colim i).some.fac (sA a') j
                  exact (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) ((D.map φ).naturality (cc.ι.app j))).trans
                      ((Category.assoc _ _ _).trans
                        ((congrArg _ hfacB).trans
                          ((Category.assoc _ _ _).symm.trans
                            ((congrArg (· ≫ s.ι.app j) hw).trans hfacA.symm))))) } }
        have hfac1 : (c.ι.app a).app cc.pt ≫ (hev cc.pt).desc sEv =
            (((D.obj a).preserves_colim i).some).desc (sA a) := (hev cc.pt).fac sEv a
        have hfac2 : (D.obj a).toFunctor.map (cc.ι.app k) ≫
            (((D.obj a).preserves_colim i).some).desc (sA a) =
            (c.ι.app a).app (d.obj k) ≫ s.ι.app k :=
          ((D.obj a).preserves_colim i).some.fac (sA a) k
        change (c.ι.app a).app (d.obj k) ≫ c.pt.map (cc.ι.app k) ≫ (hev cc.pt).desc sEv =
          (c.ι.app a).app (d.obj k) ≫ s.ι.app k
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (hev cc.pt).desc sEv) ((c.ι.app a).naturality (cc.ι.app k)).symm).trans
            ((Category.assoc _ _ _).trans ((congrArg _ hfac1).trans hfac2)))
      uniq := fun s m hm => by
        apply (hev cc.pt).hom_ext
        intro a
        rw [(hev cc.pt).fac]
        apply ((D.obj a).preserves_colim i).some.hom_ext
        intro k
        rw [((D.obj a).preserves_colim i).some.fac]
        change (D.obj a).toFunctor.map (cc.ι.app k) ≫ (c.ι.app a).app cc.pt ≫ m =
          (c.ι.app a).app (d.obj k) ≫ s.ι.app k
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ m) ((c.ι.app a).naturality (cc.ι.app k))).trans
            ((Category.assoc _ _ _).trans (congrArg _ (hm k)))) }⟩

/-- Regular bound cardinal for small submodels of a sketch `S'`. -/
private noncomputable def submodelCard {T : SketchType.{u}} (S' : Sketch T) : Cardinal.{u} :=
  letI := S'.cat
  max Cardinal.aleph0
    (max (Cardinal.mk S'.carrier)
      (max (Cardinal.mk (Arrow S'.carrier))
        (max (Cardinal.mk S'.limIdx)
          (max (Cardinal.mk S'.colimIdx)
            (⨆ i : S'.colimIdx, Cardinal.mk (S'.colim i).shape.carrier)))))

private lemma aleph0_le_submodelCard {T : SketchType.{u}} (S' : Sketch T) :
    Cardinal.aleph0 ≤ submodelCard S' :=
  le_max_left _ _

private lemma mul_self_submodelCard {T : SketchType.{u}} (S' : Sketch T) :
    submodelCard S' * submodelCard S' = submodelCard S' :=
  Cardinal.mul_eq_self (aleph0_le_submodelCard S')

private lemma add_self_submodelCard {T : SketchType.{u}} (S' : Sketch T) :
    submodelCard S' + submodelCard S' = submodelCard S' :=
  Cardinal.add_eq_self (aleph0_le_submodelCard S')

/-- A finite zigzag witnessing equality in a `Type u` colimit. -/
private def IsZigzag {K : Type u} [SmallCategory.{u} K] {F : K ⥤ Type u}
    (p q : Σ k : K, F.obj k) (L : List (Σ k : K, F.obj k)) : Prop :=
  L ≠ [] ∧ L.head? = some p ∧ L.getLast? = some q ∧
  ∀ idx : ℕ, (h : idx + 1 < L.length) →
    let a := L[idx]
    let b := L[idx + 1]
    (∃ u : a.1 ⟶ b.1, F.map u a.2 = b.2) ∨ (∃ u : b.1 ⟶ a.1, F.map u b.2 = a.2)

private lemma exists_zigzag_of_eqvGen {K : Type u} [SmallCategory.{u} K] {F : K ⥤ Type u}
    {p q : Σ k : K, F.obj k}
    (h : Relation.EqvGen (fun a b : Σ k : K, F.obj k => ∃ u : a.1 ⟶ b.1, F.map u a.2 = b.2) p q) :
    ∃ L : List (Σ k : K, F.obj k), IsZigzag p q L := by
  induction h with
  | rel a b hab =>
    refine ⟨[a, b], by simp, rfl, rfl, fun idx hidx => ?_⟩
    have hi : idx = 0 := by simp at hidx; omega
    subst hi
    exact Or.inl hab
  | refl a =>
    exact ⟨[a], by simp, rfl, rfl, fun _ hidx => by simp at hidx⟩
  | symm a b _ ih =>
    obtain ⟨L, hne, hhead, hlast, hstep⟩ := ih
    refine ⟨L.reverse, by simpa using hne, ?_, ?_, fun idx hidx => ?_⟩
    · rw [List.head?_reverse, hlast]
    · rw [List.getLast?_reverse, hhead]
    · have hlen : L.reverse.length = L.length := List.length_reverse
      have hi' : L.length - 1 - (idx + 1) + 1 < L.length := by omega
      have hs := hstep (L.length - 1 - (idx + 1)) hi'
      have h1 : L.reverse[idx] = L[L.length - 1 - (idx + 1) + 1] := by
        rw [List.getElem_reverse]
        congr 1
        omega
      have h2 : L.reverse[idx + 1] = L[L.length - 1 - (idx + 1)] := by
        rw [List.getElem_reverse]
      rw [h1, h2]
      exact Or.symm hs
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨L₁, hne₁, hh₁, hl₁, hs₁⟩ := ih₁
    obtain ⟨L₂, hne₂, hh₂, hl₂, hs₂⟩ := ih₂
    obtain ⟨t₂, ht₂, rfl⟩ : ∃ x xs, L₂ = x :: xs := by
      cases L₂ with
      | nil => exact (hne₂ rfl).elim
      | cons x xs => exact ⟨x, xs, rfl⟩
    have htb : t₂ = b := by simpa using hh₂
    subst htb
    refine ⟨L₁ ++ ht₂, by simp [hne₁], ?_, ?_, fun idx hidx => ?_⟩
    · rw [List.head?_append_of_ne_nil _ hne₁, hh₁]
    · cases ht₂ with
      | nil =>
        have hbl : L₁.getLast? = some t₂ := hl₁
        simpa using hbl.trans hl₂
      | cons y ys =>
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        simpa using hl₂
    · by_cases h1 : idx + 1 < L₁.length
      · have he1 : (L₁ ++ ht₂)[idx] = L₁[idx] := List.getElem_append_left (by omega)
        have he2 : (L₁ ++ ht₂)[idx + 1] = L₁[idx + 1] := List.getElem_append_left h1
        dsimp only
        rw [he1, he2]
        exact hs₁ idx h1
      · by_cases h2 : idx + 1 = L₁.length
        · have he1 : (L₁ ++ ht₂)[idx] = t₂ := by
            have hlt : idx < L₁.length := by omega
            have hl : L₁.getLast hne₁ = t₂ := by
              rw [List.getLast?_eq_some_getLast hne₁] at hl₁
              exact Option.some.inj hl₁
            rw [List.getElem_append_left hlt]
            rw [← hl, List.getLast_eq_getElem]
            congr 1
            omega
          have h0 : 0 < ht₂.length := by
            rw [List.length_append] at hidx
            omega
          have he2 : (L₁ ++ ht₂)[idx + 1] = ht₂[0] := by
            rw [List.getElem_append_right (by omega)]
            congr 1
            omega
          have hs0 := hs₂ 0 (by simp; omega)
          dsimp only
          rw [he1, he2]
          exact hs0
        · have hge : L₁.length ≤ idx := by omega
          have hlt2 : idx - L₁.length < ht₂.length := by
            rw [List.length_append] at hidx; omega
          have hj : idx - L₁.length + 1 + 1 < (t₂ :: ht₂).length := by
            rw [List.length_append] at hidx
            simp only [List.length_cons]
            omega
          have he1 : (L₁ ++ ht₂)[idx] = (t₂ :: ht₂)[idx - L₁.length + 1] := by
            rw [List.getElem_append_right hge]
            simp
          have he2 : (L₁ ++ ht₂)[idx + 1] = (t₂ :: ht₂)[idx - L₁.length + 1 + 1] := by
            rw [List.getElem_append_right (by omega)]
            simp [Nat.sub_add_comm hge]
          dsimp only
          rw [he1, he2]
          exact hs₂ (idx - L₁.length + 1) hj

private lemma eqvGen_of_zigzag {K : Type u} [SmallCategory.{u} K] {F : K ⥤ Type u}
    {p q : Σ k : K, F.obj k} {L : List (Σ k : K, F.obj k)} (hz : IsZigzag p q L) :
    Relation.EqvGen (fun a b : Σ k : K, F.obj k => ∃ u : a.1 ⟶ b.1, F.map u a.2 = b.2) p q := by
  obtain ⟨hne, hhead, hlast, hstep⟩ := hz
  have hprefix : ∀ (n : ℕ) (hn : n < L.length),
      Relation.EqvGen (fun a b : Σ k : K, F.obj k => ∃ u : a.1 ⟶ b.1, F.map u a.2 = b.2)
        L[0] L[n] := by
    intro n hn
    induction n with
    | zero => exact Relation.EqvGen.refl _
    | succ m ih =>
      have hm := ih (by omega)
      cases hstep m hn with
      | inl hr => exact Relation.EqvGen.trans _ _ _ hm (Relation.EqvGen.rel _ _ hr)
      | inr hl =>
        exact Relation.EqvGen.trans _ _ _ hm
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hl))
  have h0 : L[0]'(List.length_pos_iff.2 hne) = p := by
    rw [List.head?_eq_some_head hne] at hhead
    exact (List.head_eq_getElem_zero hne).symm.trans (Option.some.inj hhead)
  have hL : L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hne) Nat.one_pos) = q := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    exact (List.getLast_eq_getElem hne).symm.trans (Option.some.inj hlast)
  have hres := hprefix (L.length - 1) (Nat.sub_lt (List.length_pos_iff.2 hne) Nat.one_pos)
  rw [h0, hL] at hres
  exact hres

private lemma ciSup_le_card {ι : Type u} {f : ι → Cardinal.{u}} {b : Cardinal.{u}}
    (h : ∀ i, f i ≤ b) : (⨆ i, f i) ≤ b := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ => exact ciSup_le h

private lemma eqvGen_of_colimit_eq {K : Type u} [SmallCategory.{u} K] {F : K ⥤ Type u}
    {p q : Σ k : K, F.obj k} (h : Relation.EqvGen F.ColimitTypeRel p q) :
    Relation.EqvGen (fun a b : Σ k : K, F.obj k => ∃ u : a.1 ⟶ b.1, F.map u a.2 = b.2) p q := by
  induction h with
  | rel x y hxy =>
    obtain ⟨u, hu⟩ := hxy
    exact Relation.EqvGen.rel _ _ ⟨u, hu.symm⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma colimit_eq_of_zigzag_sub {K : Type u} [SmallCategory.{u} K]
    {F : K ⥤ Type u} (S : K ⥤ Type u) (ι : S ⟶ F)
    (hinj : ∀ k, Function.Injective (ι.app k))
    {p q : Σ k, S.obj k}
    {L : List (Σ k, F.obj k)}
    (hL : IsZigzag ⟨p.1, ι.app p.1 p.2⟩ ⟨q.1, ι.app q.1 q.2⟩ L)
    (hmem : ∀ e ∈ L, ∃ y : S.obj e.1, ι.app e.1 y = e.2) :
    colimit.ι S p.1 p.2 = colimit.ι S q.1 q.2 := by
  have hsig_eq : ∀ {a b : Σ k, F.obj k} {ya : S.obj a.1} {yb : S.obj b.1},
      a = b → ι.app a.1 ya = a.2 → ι.app b.1 yb = b.2 →
      colimit.ι S a.1 ya = colimit.ι S b.1 yb := by
    rintro a b ya yb rfl ha hb
    exact congrArg (colimit.ι S a.1) (hinj a.1 (ha.trans hb.symm))
  have hstep : ∀ (m : ℕ) (hm : m < L.length),
      colimit.ι S p.1 p.2 =
        colimit.ι S L[m].1 (hmem L[m] (List.getElem_mem hm)).choose := by
    intro m hm
    induction m with
    | zero =>
      have h0 : L[0]'hm = ⟨p.1, ι.app p.1 p.2⟩ := by
        have hh := hL.2.1
        rw [List.head?_eq_some_head hL.1] at hh
        exact (List.head_eq_getElem_zero hL.1).symm.trans (Option.some.inj hh)
      exact (hsig_eq h0 (hmem L[0] (List.getElem_mem hm)).choose_spec rfl).symm
    | succ r ih =>
      have hr : r < L.length := by omega
      refine (ih hr).trans ?_
      let xr := (hmem L[r] (List.getElem_mem hr)).choose
      have hxr : ι.app L[r].1 xr = L[r].2 := (hmem L[r] (List.getElem_mem hr)).choose_spec
      let xr1 := (hmem L[r + 1] (List.getElem_mem hm)).choose
      have hxr1 : ι.app L[r + 1].1 xr1 = L[r + 1].2 :=
        (hmem L[r + 1] (List.getElem_mem hm)).choose_spec
      rcases hL.2.2.2 r hm with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hnat : ι.app L[r + 1].1 (S.map u xr) = F.map u (ι.app L[r].1 xr) :=
          ConcreteCategory.congr_hom (ι.naturality u) xr
        have heq : S.map u xr = xr1 :=
          hinj L[r + 1].1 (hnat.trans ((congrArg (F.map u) hxr).trans (hu.trans hxr1.symm)))
        exact (colimit.w_apply S u xr).symm.trans (congrArg (colimit.ι S L[r + 1].1) heq)
      · have hnat : ι.app L[r].1 (S.map u xr1) = F.map u (ι.app L[r + 1].1 xr1) :=
          ConcreteCategory.congr_hom (ι.naturality u) xr1
        have heq : S.map u xr1 = xr :=
          hinj L[r].1 (hnat.trans ((congrArg (F.map u) hxr1).trans (hu.trans hxr.symm)))
        exact (congrArg (colimit.ι S L[r].1) heq.symm).trans (colimit.w_apply S u xr1)
  have hlast_idx : L.length - 1 < L.length :=
    Nat.sub_lt (List.length_pos_iff.2 hL.1) Nat.one_pos
  have hL_eq : L[L.length - 1]'hlast_idx = ⟨q.1, ι.app q.1 q.2⟩ := by
    have hl := hL.2.2.1
    rw [List.getLast?_eq_some_getLast hL.1] at hl
    exact (List.getLast_eq_getElem hL.1).symm.trans (Option.some.inj hl)
  exact (hstep (L.length - 1) hlast_idx).trans
    (hsig_eq hL_eq (hmem L[L.length - 1] (List.getElem_mem hlast_idx)).choose_spec rfl)

/-- Under `hT`, every element of a model `N` lies in a submodel of size `≤ submodelCard S'`. -/
private lemma exists_small_submodel {T : SketchType.{u}}
    (hT : ∀ J ∈ T.limShapes, IsAbsLimitShape J)
    {S' : Sketch T} (N : Model S') (s₀ : S'.carrier)
    (x₀ : letI := S'.cat; N.toFunctor.obj s₀) :
    letI := S'.cat
    ∃ (K : Model S') (ι : K ⟶ N),
      (∀ s : S'.carrier, Cardinal.mk (K.toFunctor.obj s) ≤ submodelCard S') ∧
      ∃ y₀ : K.toFunctor.obj s₀, ι.app s₀ y₀ = x₀ := by
  let := S'.cat
  let E := Σ s : S'.carrier, N.toFunctor.obj s
  let lam := submodelCard S'
  have hlam : Cardinal.aleph0 ≤ lam := aleph0_le_submodelCard S'
  let stepSet (U : Set E) : Set E :=
    let sMorph : Set E :=
      ⋃ (f : Arrow S'.carrier) (x : {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U}),
        {⟨f.right, N.toFunctor.map f.hom x.1⟩}
    let sLim : Set E :=
      ⋃ (i : S'.limIdx),
        letI := (S'.lim i).shape.str
        let γ := (hT (S'.lim i).shape (S'.lim_mem i)).some
        let c := (S'.lim i).cone
        let d := (S'.lim i).diag
        let hbij := (isLimit_iff_bijective_fixed γ (N.toFunctor.mapCone c)).1 (N.preserves_lim i)
        ⋃ (y : {y : N.toFunctor.obj (d.obj γ.pt) //
            ⟨d.obj γ.pt, y⟩ ∈ U ∧ N.toFunctor.map (d.map (γ.π.app γ.pt)) y = y}),
          {⟨c.pt, (hbij.2 ⟨y.1, y.2.2⟩).choose⟩}
    let sColPre : Set E :=
      ⋃ (i : S'.colimIdx),
        letI := (S'.colim i).shape.str
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let hc := (N.preserves_colim i).some
        ⋃ (x : {x : N.toFunctor.obj c.pt // ⟨c.pt, x⟩ ∈ U}),
          let h := Types.jointly_surjective _ hc x.1
          {⟨d.obj h.choose, h.choose_spec.choose⟩}
    let sColZig : Set E :=
      ⋃ (i : S'.colimIdx),
        letI := (S'.colim i).shape.str
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let hc := (N.preserves_colim i).some
        let isoPt := (colimit.isColimit (d ⋙ N.toFunctor)).coconePointUniqueUpToIso hc
        ⋃ (p : {ab : (Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)) ×
            (Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)) //
            ⟨d.obj ab.1.1, ab.1.2⟩ ∈ U ∧ ⟨d.obj ab.2.1, ab.2.2⟩ ∈ U ∧
            N.toFunctor.map (c.ι.app ab.1.1) ab.1.2 =
              N.toFunctor.map (c.ι.app ab.2.1) ab.2.2}),
          let hcol_eq : colimit.ι (d ⋙ N.toFunctor) p.1.1.1 p.1.1.2 =
              colimit.ι (d ⋙ N.toFunctor) p.1.2.1 p.1.2.2 := by
            have h1 := ConcreteCategory.congr_hom
              ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hc p.1.1.1) p.1.1.2
            have h2 := ConcreteCategory.congr_hom
              ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hc p.1.2.1) p.1.2.2
            have hinj : Function.Injective isoPt.hom :=
              ((isIso_iff_bijective isoPt.hom).1 inferInstance).1
            exact hinj (h1.trans (p.2.2.2.trans h2.symm))
          let hrz_loc := eqvGen_of_colimit_eq (Types.colimit_eq hcol_eq)
          let L := (exists_zigzag_of_eqvGen hrz_loc).choose
          {z : E | ∃ (e : Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)),
            e ∈ L ∧ z = ⟨d.obj e.1, e.2⟩}
    U ∪ sMorph ∪ sLim ∪ sColPre ∪ sColZig
  have hstep_card : ∀ U : Set E, Cardinal.mk U ≤ lam → Cardinal.mk (stepSet U) ≤ lam := by
    intro U hU
    have hmul : lam * lam = lam := mul_self_submodelCard S'
    have hadd : lam + lam = lam := add_self_submodelCard S'
    have hle_arr : Cardinal.mk (Arrow S'.carrier) ≤ lam :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hle_lim : Cardinal.mk S'.limIdx ≤ lam :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hle_col : Cardinal.mk S'.colimIdx ≤ lam :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hle_colK : ∀ i : S'.colimIdx, Cardinal.mk (S'.colim i).shape.carrier ≤ lam := fun i =>
      le_trans (le_ciSup Cardinal.bddAbove_of_small i)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))))
    have h1 : Cardinal.mk ↥(⋃ (f : Arrow S'.carrier)
        (x : {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U}),
        ({⟨f.right, N.toFunctor.map f.hom x.1⟩} : Set E)) ≤ lam := by
      calc _ ≤ Cardinal.mk (Arrow S'.carrier) *
              ⨆ f : Arrow S'.carrier,
                Cardinal.mk ↥(⋃ (x : {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U}),
                  ({⟨f.right, N.toFunctor.map f.hom x.1⟩} : Set E)) := Cardinal.mk_iUnion_le _
        _ ≤ Cardinal.mk (Arrow S'.carrier) * lam :=
            mul_le_mul' le_rfl (ciSup_le_card fun f => by
              have hinj : Function.Injective
                  (fun x : {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U} =>
                    (⟨⟨f.left, x.1⟩, x.2⟩ : U)) := fun a b h => Subtype.ext (eq_of_heq (by
                have := congr_arg Subtype.val h; exact (Sigma.mk.inj_iff.1 this).2))
              calc _ ≤ Cardinal.mk {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U} * 1 :=
                      (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl
                        (ciSup_le_card fun _ => by simp))
                _ = Cardinal.mk {x : N.toFunctor.obj f.left // ⟨f.left, x⟩ ∈ U} := mul_one _
                _ ≤ Cardinal.mk U := Cardinal.mk_le_of_injective hinj
                _ ≤ lam := hU)
        _ ≤ lam * lam := mul_le_mul' hle_arr le_rfl
        _ = lam := hmul
    have h2 : ∀ (i : S'.limIdx),
        letI := (S'.lim i).shape.str
        let γ := (hT (S'.lim i).shape (S'.lim_mem i)).some
        Cardinal.mk ↥(⋃ (y : {y : N.toFunctor.obj ((S'.lim i).diag.obj γ.pt) //
            ⟨(S'.lim i).diag.obj γ.pt, y⟩ ∈ U ∧
            N.toFunctor.map ((S'.lim i).diag.map (γ.π.app γ.pt)) y = y}),
          ({⟨(S'.lim i).cone.pt,
            ((isLimit_iff_bijective_fixed γ (N.toFunctor.mapCone (S'.lim i).cone)).1
              (N.preserves_lim i) |>.2 ⟨y.1, y.2.2⟩).choose⟩} : Set E)) ≤ lam := by
      intro i
      let := (S'.lim i).shape.str
      let γ := (hT (S'.lim i).shape (S'.lim_mem i)).some
      calc _ ≤ Cardinal.mk {y : N.toFunctor.obj ((S'.lim i).diag.obj γ.pt) //
              ⟨(S'.lim i).diag.obj γ.pt, y⟩ ∈ U ∧
              N.toFunctor.map ((S'.lim i).diag.map (γ.π.app γ.pt)) y = y} * 1 :=
            (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le_card fun _ => by simp))
        _ = _ := mul_one _
        _ ≤ Cardinal.mk U := Cardinal.mk_le_of_injective (f := fun y => ⟨⟨_, y.1⟩, y.2.1⟩)
            (fun a b h => Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val h)).2))
        _ ≤ lam := hU
    have h3 : Cardinal.mk ↥(⋃ (i : S'.limIdx),
        letI := (S'.lim i).shape.str
        let γ := (hT (S'.lim i).shape (S'.lim_mem i)).some
        ⋃ (y : {y : N.toFunctor.obj ((S'.lim i).diag.obj γ.pt) //
            ⟨(S'.lim i).diag.obj γ.pt, y⟩ ∈ U ∧
            N.toFunctor.map ((S'.lim i).diag.map (γ.π.app γ.pt)) y = y}),
          ({⟨(S'.lim i).cone.pt,
            ((isLimit_iff_bijective_fixed γ (N.toFunctor.mapCone (S'.lim i).cone)).1
              (N.preserves_lim i) |>.2 ⟨y.1, y.2.2⟩).choose⟩} : Set E)) ≤ lam := by
      calc _ ≤ Cardinal.mk S'.limIdx * lam :=
            (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le_card h2))
        _ ≤ lam * lam := mul_le_mul' hle_lim le_rfl
        _ = lam := hmul
    have h4 : Cardinal.mk ↥(⋃ (i : S'.colimIdx),
        letI := (S'.colim i).shape.str
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let hc := (N.preserves_colim i).some
        ⋃ (x : {x : N.toFunctor.obj c.pt // ⟨c.pt, x⟩ ∈ U}),
          let h := Types.jointly_surjective _ hc x.1
          ({⟨d.obj h.choose, h.choose_spec.choose⟩} : Set E)) ≤ lam := by
      calc _ ≤ Cardinal.mk S'.colimIdx * lam :=
            (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le_card fun i => by
              let := (S'.colim i).shape.str
              calc _ ≤ Cardinal.mk {x : N.toFunctor.obj (S'.colim i).cocone.pt //
                      ⟨(S'.colim i).cocone.pt, x⟩ ∈ U} * 1 :=
                    (Cardinal.mk_iUnion_le _).trans
                      (mul_le_mul' le_rfl (ciSup_le_card fun _ => by simp))
                _ = _ := mul_one _
                _ ≤ Cardinal.mk U := Cardinal.mk_le_of_injective
                    (f := fun x => ⟨⟨_, x.1⟩, x.2⟩)
                    (fun a b h => Subtype.ext
                      (eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val h)).2))
                _ ≤ lam := hU))
        _ ≤ lam * lam := mul_le_mul' hle_col le_rfl
        _ = lam := hmul
    have h5 : Cardinal.mk ↥(⋃ (i : S'.colimIdx),
        letI := (S'.colim i).shape.str
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let hc := (N.preserves_colim i).some
        let isoPt := (colimit.isColimit (d ⋙ N.toFunctor)).coconePointUniqueUpToIso hc
        ⋃ (p : {ab : (Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)) ×
            (Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)) //
            ⟨d.obj ab.1.1, ab.1.2⟩ ∈ U ∧ ⟨d.obj ab.2.1, ab.2.2⟩ ∈ U ∧
            N.toFunctor.map (c.ι.app ab.1.1) ab.1.2 =
              N.toFunctor.map (c.ι.app ab.2.1) ab.2.2}),
          let hcol_eq : colimit.ι (d ⋙ N.toFunctor) p.1.1.1 p.1.1.2 =
              colimit.ι (d ⋙ N.toFunctor) p.1.2.1 p.1.2.2 := by
            have h1 := ConcreteCategory.congr_hom
              ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hc p.1.1.1) p.1.1.2
            have h2 := ConcreteCategory.congr_hom
              ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom hc p.1.2.1) p.1.2.2
            have hinj : Function.Injective isoPt.hom :=
              ((isIso_iff_bijective isoPt.hom).1 inferInstance).1
            exact hinj (h1.trans (p.2.2.2.trans h2.symm))
          let hrz_loc := eqvGen_of_colimit_eq (Types.colimit_eq hcol_eq)
          let L := (exists_zigzag_of_eqvGen hrz_loc).choose
          {z : E | ∃ (e : Σ k : (S'.colim i).shape.carrier, N.toFunctor.obj (d.obj k)),
            e ∈ L ∧ z = ⟨d.obj e.1, e.2⟩}) ≤ lam := by
      calc _ ≤ Cardinal.mk S'.colimIdx * lam :=
            (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le_card fun i => by
              let := (S'.colim i).shape.str
              let d := (S'.colim i).diag
              have hsig : Cardinal.mk (Σ k : (S'.colim i).shape.carrier,
                  {y : N.toFunctor.obj (d.obj k) // ⟨d.obj k, y⟩ ∈ U}) ≤ lam := by
                calc _ = Cardinal.sum fun k : (S'.colim i).shape.carrier =>
                        Cardinal.mk {y : N.toFunctor.obj (d.obj k) // ⟨d.obj k, y⟩ ∈ U} :=
                      Cardinal.mk_sigma _
                  _ ≤ Cardinal.sum fun _ : (S'.colim i).shape.carrier => lam :=
                      Cardinal.sum_le_sum _ _ fun k =>
                        (Cardinal.mk_le_of_injective (f := fun y => ⟨⟨d.obj k, y.1⟩, y.2⟩)
                          (fun a b h => Subtype.ext
                            (eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val h)).2))).trans hU
                  _ = Cardinal.mk (S'.colim i).shape.carrier * lam := by simp
                  _ ≤ lam * lam := mul_le_mul' (hle_colK i) le_rfl
                  _ = lam := hmul
              have hfin_img : ∀ {α β : Type u} (L : List α) (g : α → β),
                  Cardinal.mk ↥{z : β | ∃ e ∈ L, z = g e} ≤ Cardinal.aleph0 := by
                intro α β L g
                have hsub : Set.Finite {z : β | ∃ e ∈ L, z = g e} :=
                  ((List.finite_toSet L).image g).subset
                    (fun z ⟨e, he, hz⟩ => ⟨e, he, hz.symm⟩)
                have := hsub.to_subtype
                exact (Cardinal.lt_aleph0_of_finite _).le
              calc _ ≤ Cardinal.mk {ab : _ × _ // _} * Cardinal.aleph0 :=
                    (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le_card fun _ =>
                      hfin_img _ (fun e : Σ k : (S'.colim i).shape.carrier,
                        N.toFunctor.obj (d.obj k) => (⟨d.obj e.1, e.2⟩ : E))))
                _ ≤ (lam * lam) * lam := by
                    refine mul_le_mul' ?_ hlam
                    refine (Cardinal.mk_le_of_injective
                      (f := fun p => ((⟨p.1.1.1, ⟨p.1.1.2, p.2.1⟩⟩,
                        ⟨p.1.2.1, ⟨p.1.2.2, p.2.2.1⟩⟩) :
                        (Σ k, {y : N.toFunctor.obj (d.obj k) // ⟨d.obj k, y⟩ ∈ U}) ×
                        (Σ k, {y : N.toFunctor.obj (d.obj k) // ⟨d.obj k, y⟩ ∈ U})))
                      (fun a b h => by
                        rcases a with ⟨⟨⟨a1k, a1v⟩, ⟨a2k, a2v⟩⟩, ha⟩
                        rcases b with ⟨⟨⟨b1k, b1v⟩, ⟨b2k, b2v⟩⟩, hb⟩
                        apply Subtype.ext
                        have hp := Prod.mk.inj h
                        apply Prod.ext
                        · rcases Sigma.mk.inj_iff.1 hp.1 with ⟨hk, hv⟩
                          dsimp at hk hv; subst hk
                          exact Sigma.ext rfl (heq_of_eq (congr_arg Subtype.val (eq_of_heq hv)))
                        · rcases Sigma.mk.inj_iff.1 hp.2 with ⟨hk, hv⟩
                          dsimp at hk hv; subst hk
                          exact Sigma.ext rfl
                            (heq_of_eq (congr_arg Subtype.val (eq_of_heq hv))))).trans ?_
                    rw [Cardinal.mk_prod, Cardinal.lift_id]
                    exact mul_le_mul' hsig hsig
                _ = lam := by rw [hmul, hmul]))
        _ ≤ lam * lam := mul_le_mul' hle_col le_rfl
        _ = lam := hmul
    change Cardinal.mk ↥(U ∪ _ ∪ _ ∪ _ ∪ _) ≤ lam
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add ?_ h5).trans hadd.le
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add ?_ h4).trans hadd.le
    refine (Cardinal.mk_union_le _ _).trans ?_
    refine (add_le_add ?_ h3).trans hadd.le
    refine (Cardinal.mk_union_le _ _).trans ?_
    exact (add_le_add hU h1).trans hadd.le
  let G : ℕ → Set E := fun n => Nat.rec {⟨s₀, x₀⟩} (fun _ prev => stepSet prev) n
  have hG_mono : ∀ {m n : ℕ}, m ≤ n → G m ⊆ G n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl hz))))
  have hG_card : ∀ n : ℕ, Cardinal.mk ↥(G n) ≤ lam := by
    intro n
    induction n with
    | zero => simpa [G] using (le_trans (Cardinal.natCast_lt_aleph0 (n := 1)).le hlam)
    | succ n ih => exact hstep_card (G n) ih
  let U : Set E := ⋃ n : ℕ, G n
  have hU_card : Cardinal.mk ↥U ≤ lam := by
    have hUeq : U = ⋃ n : ULift.{u} ℕ, G n.down := by
      ext z; simp [U]
    rw [hUeq]
    calc Cardinal.mk ↥(⋃ n : ULift.{u} ℕ, G n.down)
        ≤ Cardinal.mk (ULift.{u} ℕ) * ⨆ n : ULift.{u} ℕ, Cardinal.mk ↥(G n.down) :=
          Cardinal.mk_iUnion_le _
      _ ≤ Cardinal.aleph0.{u} * lam := by
          have hnat : Cardinal.mk (ULift.{u} ℕ) = Cardinal.aleph0.{u} :=
            le_antisymm (Cardinal.mk_le_aleph0_iff.2 inferInstance)
              (Cardinal.aleph0_le_mk_iff.2 inferInstance)
          rw [hnat]
          exact mul_le_mul' le_rfl (ciSup_le fun n => hG_card n.down)
      _ ≤ lam * lam := mul_le_mul' hlam le_rfl
      _ = lam := mul_self_submodelCard S'
  let subF : S'.carrier ⥤ Type u :=
    { obj := fun s => {x : N.toFunctor.obj s // ⟨s, x⟩ ∈ U}
      map := fun {s t} g => TypeCat.ofHom fun x =>
        ⟨N.toFunctor.map g x.1, by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.2
          refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
          exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨Arrow.mk g,
            Set.mem_iUnion.2 ⟨⟨x.1, hn⟩, rfl⟩⟩))))⟩
      map_id := fun s => by
        apply ConcreteCategory.hom_ext; intro x
        exact Subtype.ext (ConcreteCategory.congr_hom (N.toFunctor.map_id s) x.1)
      map_comp := fun g h => by
        apply ConcreteCategory.hom_ext; intro x
        exact Subtype.ext (ConcreteCategory.congr_hom (N.toFunctor.map_comp g h) x.1) }
  let subIncl : subF ⟶ N.toFunctor :=
    { app := fun _ => TypeCat.ofHom Subtype.val
      naturality := fun _ _ _ => rfl }
  let K : Model S' :=
    { toFunctor := subF
      preserves_lim := fun i => by
        let := (S'.lim i).shape.str
        let γ := (hT (S'.lim i).shape (S'.lim_mem i)).some
        let c := (S'.lim i).cone
        let d := (S'.lim i).diag
        have hbijN := (isLimit_iff_bijective_fixed γ (N.toFunctor.mapCone c)).1 (N.preserves_lim i)
        rw [isLimit_iff_bijective_fixed γ (subF.mapCone c)]
        refine ⟨fun a b hab => ?_, fun ⟨y, hy⟩ => ?_⟩
        · apply Subtype.ext
          apply hbijN.1
          apply Subtype.ext
          exact congr_arg (fun z => z.1.1) hab
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 y.2
          have hyfix : N.toFunctor.map (d.map (γ.π.app γ.pt)) y.1 = y.1 :=
            congr_arg Subtype.val hy
          let x₀' := (hbijN.2 ⟨y.1, hyfix⟩).choose
          have hx₀'_mem : ⟨c.pt, x₀'⟩ ∈ U := by
            refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
            exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i,
              Set.mem_iUnion.2 ⟨⟨y.1, hn, hyfix⟩, rfl⟩⟩)))
          refine ⟨⟨x₀', hx₀'_mem⟩, Subtype.ext ?_⟩
          have hspec : (N.toFunctor.mapCone c).π.app γ.pt x₀' = y.1 :=
            congr_arg Subtype.val
              (Exists.choose_spec (hbijN.2
                (⟨y.1, hyfix⟩ : {z // N.toFunctor.map (d.map (γ.π.app γ.pt)) z = z})))
          exact Subtype.ext hspec
      preserves_colim := fun i => by
        let := (S'.colim i).shape.str
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let hc := (N.preserves_colim i).some
        let isoPt := (colimit.isColimit (d ⋙ N.toFunctor)).coconePointUniqueUpToIso hc
        let mapDesc : colimit (d ⋙ subF) ⟶ subF.obj c.pt := colimit.desc _ (subF.mapCocone c)
        have hbij : Function.Bijective mapDesc := by
          refine ⟨fun z₁ z₂ hz => ?_, fun x => ?_⟩
          · obtain ⟨k₁, y₁, rfl⟩ := Types.jointly_surjective' z₁
            obtain ⟨k₂, y₂, rfl⟩ := Types.jointly_surjective' z₂
            have heqN : N.toFunctor.map (c.ι.app k₁) y₁.1 = N.toFunctor.map (c.ι.app k₂) y₂.1 := by
              have h1 := ConcreteCategory.congr_hom (colimit.ι_desc (subF.mapCocone c) k₁) y₁
              have h2 := ConcreteCategory.congr_hom (colimit.ι_desc (subF.mapCocone c) k₂) y₂
              exact congr_arg Subtype.val (h1.symm.trans (hz.trans h2))
            obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 y₁.2
            obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 y₂.2
            let n := max n₁ n₂
            have hm₁ : ⟨d.obj k₁, y₁.1⟩ ∈ G n := hG_mono (le_max_left _ _) hn₁
            have hm₂ : ⟨d.obj k₂, y₂.1⟩ ∈ G n := hG_mono (le_max_right _ _) hn₂
            have hcol_eq : colimit.ι (d ⋙ N.toFunctor) k₁ y₁.1 =
                colimit.ι (d ⋙ N.toFunctor) k₂ y₂.1 := by
              have h1 := ConcreteCategory.congr_hom
                ((colimit.isColimit (d ⋙ N.toFunctor)).comp_coconePointUniqueUpToIso_hom hc k₁) y₁.1
              have h2 := ConcreteCategory.congr_hom
                ((colimit.isColimit (d ⋙ N.toFunctor)).comp_coconePointUniqueUpToIso_hom hc k₂) y₂.1
              exact ((isIso_iff_bijective isoPt.hom).1 inferInstance).1
                (h1.trans (heqN.trans h2.symm))
            let p : {ab : (Σ k, N.toFunctor.obj (d.obj k)) × (Σ k, N.toFunctor.obj (d.obj k)) //
                ⟨d.obj ab.1.1, ab.1.2⟩ ∈ G n ∧ ⟨d.obj ab.2.1, ab.2.2⟩ ∈ G n ∧
                N.toFunctor.map (c.ι.app ab.1.1) ab.1.2 =
                  N.toFunctor.map (c.ι.app ab.2.1) ab.2.2} :=
              ⟨(⟨k₁, y₁.1⟩, ⟨k₂, y₂.1⟩), hm₁, hm₂, heqN⟩
            let hrz := eqvGen_of_colimit_eq (Types.colimit_eq hcol_eq)
            let L := (exists_zigzag_of_eqvGen hrz).choose
            have hL : IsZigzag (F := d ⋙ N.toFunctor) ⟨k₁, y₁.1⟩ ⟨k₂, y₂.1⟩ L :=
              (exists_zigzag_of_eqvGen hrz).choose_spec
            have hmemL : ∀ e ∈ L, ⟨d.obj e.1, e.2⟩ ∈ U := fun e he =>
              Set.mem_iUnion.2 ⟨n + 1, Or.inr (Set.mem_iUnion.2 ⟨i,
                Set.mem_iUnion.2 ⟨p, ⟨e, he, rfl⟩⟩⟩)⟩
            exact colimit_eq_of_zigzag_sub (d ⋙ subF) (Functor.whiskerLeft d subIncl)
              (p := ⟨k₁, y₁⟩) (q := ⟨k₂, y₂⟩)
              (fun k _ _ h => Subtype.ext h) hL
              (fun e he => ⟨⟨e.2, hmemL e he⟩, rfl⟩)
          · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 x.2
            let h := Types.jointly_surjective _ hc x.1
            have hmem : ⟨d.obj h.choose, h.choose_spec.choose⟩ ∈ U :=
              Set.mem_iUnion.2 ⟨n + 1, Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i,
                Set.mem_iUnion.2 ⟨⟨x.1, hn⟩, rfl⟩⟩))⟩
            refine ⟨colimit.ι (d ⋙ subF) h.choose ⟨h.choose_spec.choose, hmem⟩, ?_⟩
            have hf := ConcreteCategory.congr_hom (colimit.ι_desc (subF.mapCocone c) h.choose)
              ⟨h.choose_spec.choose, hmem⟩
            exact hf.trans (Subtype.ext h.choose_spec.choose_spec)
        have : IsIso mapDesc := (isIso_iff_bijective _).2 hbij
        exact ⟨IsColimit.ofIsoColimit (colimit.isColimit (d ⋙ subF))
          (Cocone.ext (asIso mapDesc) (fun k => colimit.ι_desc (subF.mapCocone c) k))⟩ }
  let ι : K ⟶ N := subIncl
  refine ⟨K, ι, fun s => ?_, ⟨x₀, Set.mem_iUnion.2 ⟨0, rfl⟩⟩, rfl⟩
  exact (Cardinal.mk_le_of_injective (f := fun x : subF.obj s => (⟨⟨s, x.1⟩, x.2⟩ : U))
    (fun a b h => Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (congr_arg Subtype.val h)).2))).trans
    hU_card

/-- A small representative type of models of `S'` of size `≤ submodelCard S'`. -/
private structure SmallModel {T : SketchType.{u}} (S' : Sketch T) : Type u where
  carrier : S'.carrier → Set (submodelCard S').out
  map : letI := S'.cat; ∀ {a b : S'.carrier}, (a ⟶ b) → (carrier a → carrier b)
  map_id : letI := S'.cat; ∀ (a : S'.carrier) (x : carrier a), map (𝟙 a) x = x
  map_comp : letI := S'.cat; ∀ {a b c : S'.carrier} (g : a ⟶ b) (h : b ⟶ c) (x : carrier a),
    map (g ≫ h) x = map h (map g x)
  preserves_lim : ∀ i : S'.limIdx,
    letI := S'.cat; letI := (S'.lim i).shape.str
    Nonempty (IsLimit (({ obj := fun s => carrier s
                          map := fun g => TypeCat.ofHom (map g)
                          map_id := fun s => by
                            apply ConcreteCategory.hom_ext; intro x; exact map_id s x
                          map_comp := fun g h => by
                            apply ConcreteCategory.hom_ext; intro x; exact map_comp g h x } :
        S'.carrier ⥤ Type u).mapCone (S'.lim i).cone))
  preserves_colim : ∀ i : S'.colimIdx,
    letI := S'.cat; letI := (S'.colim i).shape.str
    Nonempty (IsColimit (({ obj := fun s => carrier s
                            map := fun g => TypeCat.ofHom (map g)
                            map_id := fun s => by
                              apply ConcreteCategory.hom_ext; intro x; exact map_id s x
                            map_comp := fun g h => by
                              apply ConcreteCategory.hom_ext; intro x; exact map_comp g h x } :
        S'.carrier ⥤ Type u).mapCocone (S'.colim i).cocone))

private def SmallModel.toModel {T : SketchType.{u}} {S' : Sketch T} (K : SmallModel S') :
    Model S' :=
  letI := S'.cat
  { toFunctor :=
      { obj := fun s => K.carrier s
        map := fun g => TypeCat.ofHom (K.map g)
        map_id := fun s => by apply ConcreteCategory.hom_ext; intro x; exact K.map_id s x
        map_comp := fun g h => by apply ConcreteCategory.hom_ext; intro x; exact K.map_comp g h x }
    preserves_lim := K.preserves_lim
    preserves_colim := K.preserves_colim }

/-- Transport any model of size `≤ submodelCard S'` to an isomorphic `SmallModel`. -/
private noncomputable def smallModelOfBound {T : SketchType.{u}} {S' : Sketch T}
    (K : Model S')
    (hcard : letI := S'.cat; ∀ s : S'.carrier,
      Cardinal.mk (K.toFunctor.obj s) ≤ submodelCard S') :
    Σ K₀ : SmallModel S', K₀.toModel ≅ K :=
  letI := S'.cat
  let emb : ∀ s : S'.carrier, K.toFunctor.obj s ↪ (submodelCard S').out := fun s =>
    ((Cardinal.le_def _ _).1 (by rw [Cardinal.mk_out]; exact hcard s)).some
  let carrier : S'.carrier → Set (submodelCard S').out := fun s => Set.range (emb s)
  let eqv : ∀ s : S'.carrier, carrier s ≃ K.toFunctor.obj s := fun s =>
    (Equiv.ofInjective (emb s) (emb s).injective).symm
  let F₀ : S'.carrier ⥤ Type u :=
    { obj := fun s => carrier s
      map := fun {a b} g => TypeCat.ofHom fun x => (eqv b).symm (K.toFunctor.map g (eqv a x))
      map_id := fun s => by apply ConcreteCategory.hom_ext; intro x; simp
      map_comp := fun g h => by apply ConcreteCategory.hom_ext; intro x; simp }
  let isoF : F₀ ≅ K.toFunctor :=
    NatIso.ofComponents (fun s => Equiv.toIso (eqv s))
      (fun {a b} g => by apply ConcreteCategory.hom_ext; intro x; simp [F₀])
  let K₀ : SmallModel S' :=
    { carrier := carrier
      map := fun g x => (eqv _).symm (K.toFunctor.map g (eqv _ x))
      map_id := fun s x => by simp
      map_comp := fun g h x => by simp
      preserves_lim := fun i =>
        letI := (S'.lim i).shape.str
        ⟨IsLimit.equivOfNatIsoOfIso
          (Functor.isoWhiskerLeft (S'.lim i).diag isoF.symm)
          (K.toFunctor.mapCone (S'.lim i).cone) (F₀.mapCone (S'.lim i).cone)
          (Cone.ext (isoF.symm.app (S'.lim i).cone.pt) (fun j => by
            dsimp [Cone.postcompose, isoF]
            exact isoF.symm.hom.naturality ((S'.lim i).cone.π.app j)))
          (K.preserves_lim i).some⟩
      preserves_colim := fun i =>
        letI := (S'.colim i).shape.str
        ⟨IsColimit.equivOfNatIsoOfIso
          (Functor.isoWhiskerLeft (S'.colim i).diag isoF.symm)
          (K.toFunctor.mapCocone (S'.colim i).cocone) (F₀.mapCocone (S'.colim i).cocone)
          (Cocone.ext (isoF.symm.app (S'.colim i).cocone.pt) (fun k => by
            dsimp [Cocone.precompose, isoF]
            rw [Category.assoc]
            change isoF.hom.app _ ≫ (K.toFunctor.map ((S'.colim i).cocone.ι.app k) ≫
              isoF.inv.app _) = F₀.map ((S'.colim i).cocone.ι.app k)
            rw [isoF.inv.naturality ((S'.colim i).cocone.ι.app k), ← Category.assoc,
              isoF.hom_inv_id_app, Category.id_comp]))
          (K.preserves_colim i).some⟩ }
  ⟨K₀, { hom := isoF.hom, inv := isoF.inv,
         hom_inv_id := isoF.hom_inv_id, inv_hom_id := isoF.inv_hom_id }⟩

/-- Objectwise quotient of a functor `P : C ⥤ Type u` by a morphism-preserving family of
equivalence relations. -/
private structure FunctorCong {C : Type u} [SmallCategory.{u} C] (P : C ⥤ Type u) : Type u where
  rel : ∀ s : C, Setoid (P.obj s)
  resp : ∀ {a b : C} (g : a ⟶ b) {x y : P.obj a},
    (rel a).r x y → (rel b).r (P.map g x) (P.map g y)

private def FunctorCong.quot {C : Type u} [SmallCategory.{u} C] {P : C ⥤ Type u}
    (R : FunctorCong P) : C ⥤ Type u where
  obj s := Quotient (R.rel s)
  map {a b} g := TypeCat.ofHom (Quotient.lift (fun x => Quotient.mk (R.rel b) (P.map g x))
    (fun _ _ h => Quotient.sound (R.resp g h)))
  map_id s := by
    apply ConcreteCategory.hom_ext; intro x
    refine Quotient.inductionOn x fun a => ?_
    simp
  map_comp g h := by
    apply ConcreteCategory.hom_ext; intro x
    refine Quotient.inductionOn x fun a => ?_
    simp

private def FunctorCong.proj {C : Type u} [SmallCategory.{u} C] {P : C ⥤ Type u}
    (R : FunctorCong P) : P ⟶ R.quot where
  app s := TypeCat.ofHom (Quotient.mk (R.rel s))
  naturality _ _ _ := rfl

/-- The kernel-pair congruence of a natural transformation `q : P ⟶ Z`. -/
private def kernelCong {C : Type u} [SmallCategory.{u} C] {P Z : C ⥤ Type u}
    (q : P ⟶ Z) : FunctorCong P where
  rel s :=
    { r := fun x y => q.app s x = q.app s y
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  resp {a b} g {x y} h := by
    have h1 := ConcreteCategory.congr_hom (q.naturality g) x
    have h2 := ConcreteCategory.congr_hom (q.naturality g) y
    exact h1.trans ((congr_arg (Z.map g) h).trans h2.symm)

/-- A pointwise-surjective map `q : P ⟶ Z` induces `R.quot ≅ Z` where `R = kernelCong q`. -/
private noncomputable def kernelQuotIso {C : Type u} [SmallCategory.{u} C] {P Z : C ⥤ Type u}
    (q : P ⟶ Z) (hsurj : ∀ s : C, Function.Surjective (q.app s)) :
    (kernelCong q).quot ≅ Z :=
  NatIso.ofComponents (fun s => Equiv.toIso (Equiv.ofBijective
    (Quotient.lift (q.app s) (fun _ _ h => h))
    ⟨fun a b h => Quotient.inductionOn₂ a b (fun x y hxy => Quotient.sound hxy) h,
     fun z => let ⟨x, hx⟩ := hsurj s z; ⟨Quotient.mk _ x, hx⟩⟩))
    (fun {a b} g => by
      apply ConcreteCategory.hom_ext; intro x
      refine Quotient.inductionOn x fun y => ?_
      exact ConcreteCategory.congr_hom (q.naturality g) y)

/-- Wide-span category with `none` mapping uniquely to each `some i`. -/
private inductive WideSpan (I : Type u) : Type u
  | none : WideSpan I
  | some : I → WideSpan I

private def wideSpanHom {I : Type u} : WideSpan I → WideSpan I → Type u
  | .none, .none => PUnit.{u + 1}
  | .none, .some _ => PUnit.{u + 1}
  | .some i, .some j => ULift.{u} (PLift (i = j))
  | .some _, .none => PEmpty.{u + 1}

private instance wideSpanCat (I : Type u) : SmallCategory.{u} (WideSpan I) where
  Hom := wideSpanHom
  id
    | .none => PUnit.unit
    | .some _ => ULift.up (PLift.up rfl)
  comp {x y z} f g :=
    match x, y, z with
    | .none, .none, .none => PUnit.unit
    | .none, .none, .some _ => PUnit.unit
    | .none, .some _, .some _ => PUnit.unit
    | .some _, .some _, .some _ => ULift.up (PLift.up (f.down.down.trans g.down.down))
    | .none, .some _, .none => g.elim
    | .some _, .none, _ => f.elim
    | .some _, .some _, .none => g.elim
  id_comp {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .none, .some _ => rfl
    | .some _, .some _ => by cases f with | up f' => cases f' with | up h => cases h; rfl
    | .some _, .none => f.elim
  comp_id {x y} f :=
    match x, y with
    | .none, .none => rfl
    | .none, .some _ => rfl
    | .some _, .some _ => by cases f with | up f' => cases f' with | up h => cases h; rfl
    | .some _, .none => f.elim
  assoc {w x y z} f g h :=
    match w, x, y, z with
    | .none, .none, .none, .none => rfl
    | .none, .none, .none, .some _ => rfl
    | .none, .none, .some _, .some _ => rfl
    | .none, .some _, .some _, .some _ => rfl
    | .some _, .some _, .some _, .some _ => by
        cases f with | up f' => cases f' with | up hf =>
        cases g with | up g' => cases g' with | up hg =>
        cases h with | up h' => cases h' with | up hh =>
          cases hf; cases hg; cases hh; rfl
    | .none, .none, .some _, .none => h.elim
    | .none, .some _, .none, _ => g.elim
    | .none, .some _, .some _, .none => h.elim
    | .some _, .none, _, _ => f.elim
    | .some _, .some _, .none, _ => g.elim
    | .some _, .some _, .some _, .none => h.elim

/-- Surjectivity half of the universal property in Q1 sufficiency, separated out to keep
heartbeats small. -/
private lemma surj_of_weak_corep {T : SketchType.{u}}
    (hT : ∀ J ∈ T.limShapes, IsAbsLimitShape J)
    {S S' : Sketch T} (f : SketchHom S S') (M : Model S)
    (P Q : Model S') (qproj : P ⟶ Q)
    (hqsurj : let := S'.cat; ∀ s, Function.Surjective (qproj.app s))
    (ev : (resFunctor f).obj P ⟶ M) (ε : (resFunctor f).obj Q ⟶ M)
    (hfac : (resFunctor f).map qproj ≫ ε = ev)
    (hmem_adm : let := S.cat; let := S'.cat
      ∀ (W : Model S') (q : P ⟶ W), (∀ s, Function.Surjective (q.app s)) →
        ∀ (rW : (resFunctor f).obj W ⟶ M), (resFunctor f).map q ≫ rW = ev →
        ∀ s {x y : P.toFunctor.obj s}, q.app s x = q.app s y → qproj.app s x = qproj.app s y)
    (hlift : ∀ (K : SmallModel S') (gk : (resFunctor f).obj K.toModel ⟶ M),
      ∃ hk : K.toModel ⟶ P, (resFunctor f).map hk ≫ ev = gk)
    (N : Model S') (g : (resFunctor f).obj N ⟶ M) :
    ∃ h : N ⟶ Q, (resFunctor f).map h ≫ ε = g := by
  let := S.cat
  let := S'.cat
  let Eidx : Type u := Σ K : SmallModel S', (K.toModel ⟶ N)
  let E_diag : Discrete Eidx ⥤ Model S' := Discrete.functor fun e => e.1.toModel
  let E_fun : S'.carrier ⥤ Type u := colimit (E_diag ⋙ forgetModel S')
  have hE_mod := isModel_of_isColimit hT E_diag E_fun _ rfl (colimit.isColimit _)
  let E : Model S' := ⟨E_fun, hE_mod.1, hE_mod.2⟩
  let eCocone (s : S'.carrier) :
      Cocone ((E_diag ⋙ forgetModel S') ⋙ (evaluation S'.carrier (Type u)).obj s) :=
    { pt := N.toFunctor.obj s
      ι :=
        { app := fun i => i.as.2.app s
          naturality := fun {i j} h => by
            have heq : i = j := Discrete.ext (Discrete.eq_of_hom h)
            subst heq; have hh : h = 𝟙 i := Subsingleton.elim _ _; subst hh
            have hmap : ((E_diag ⋙ forgetModel S') ⋙
                (evaluation S'.carrier (Type u)).obj s).map (𝟙 i) =
                𝟙 _ := CategoryTheory.Functor.map_id _ i
            rw [hmap]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let eMap : E ⟶ N :=
    { app := fun s =>
        (isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj s)
          (colimit.isColimit (E_diag ⋙ forgetModel S'))).desc (eCocone s)
      naturality := fun {s t} u => by
        let hs := isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj s)
          (colimit.isColimit (E_diag ⋙ forgetModel S'))
        let ht := isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj t)
          (colimit.isColimit (E_diag ⋙ forgetModel S'))
        apply hs.hom_ext
        intro i
        dsimp
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ht.desc (eCocone t))
              ((colimit.ι (E_diag ⋙ forgetModel S') i).naturality u).symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg _ (ht.fac (eCocone t) i)).trans
                ((i.as.2.naturality u).trans
                  ((congrArg (· ≫ N.toFunctor.map u) (hs.fac (eCocone s) i).symm).trans
                    (Category.assoc _ _ _)))))) }
  have he_surj : ∀ s : S'.carrier, Function.Surjective (eMap.app s) := fun s x => by
    obtain ⟨K, ι, hcard, y₀, hy₀⟩ := exists_small_submodel hT N s x
    let ⟨K₀, isoK⟩ := smallModelOfBound K hcard
    let idx : Eidx := ⟨K₀, isoK.hom ≫ ι⟩
    let z : E_fun.obj s := (colimit.ι (E_diag ⋙ forgetModel S') ⟨idx⟩).app s (isoK.inv.app s y₀)
    refine ⟨z, ?_⟩
    have hfac := ConcreteCategory.congr_hom
      ((isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj s)
        (colimit.isColimit (E_diag ⋙ forgetModel S'))).fac (eCocone s) ⟨idx⟩)
      (isoK.inv.app s y₀)
    have hih : isoK.inv.app s ≫ isoK.hom.app s = 𝟙 _ := congr_app isoK.inv_hom_id s
    calc eMap.app s z = (isoK.hom.app s ≫ ι.app s) (isoK.inv.app s y₀) := hfac
      _ = ι.app s ((isoK.inv.app s ≫ isoK.hom.app s) y₀) := rfl
      _ = ι.app s y₀ := by rw [hih]; rfl
      _ = x := hy₀
  let φCocone : Cocone (E_diag ⋙ forgetModel S') :=
    { pt := P.toFunctor
      ι :=
        { app := fun i => (forgetModel S').map (hlift i.as.1 ((resFunctor f).map i.as.2 ≫ g)).choose
          naturality := fun {i j} h => by
            have heq : i = j := Discrete.ext (Discrete.eq_of_hom h)
            subst heq; have hh : h = 𝟙 i := Subsingleton.elim _ _; subst hh
            change (forgetModel S').map (E_diag.map (𝟙 i)) ≫ _ = _ ≫ 𝟙 _
            rw [E_diag.map_id, (forgetModel S').map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }
  let φ : E ⟶ P := colimit.desc (E_diag ⋙ forgetModel S') φCocone
  have hφ_ev : (resFunctor f).map φ ≫ ev = (resFunctor f).map eMap ≫ g := by
    apply NatTrans.ext; funext s
    let evF := (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)
    let hsE := isColimitOfPreserves evF (colimit.isColimit (E_diag ⋙ forgetModel S'))
    let evApp : P.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := ev.app s
    let gApp : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := g.app s
    apply hsE.hom_ext
    intro i
    let hk := (hlift i.as.1 ((resFunctor f).map i.as.2 ≫ g)).choose
    have h1 : (colimit.ι (E_diag ⋙ forgetModel S') i).app (f.toFunctor.obj s) ≫
        φ.app (f.toFunctor.obj s) = hk.app (f.toFunctor.obj s) :=
      congr_app (colimit.ι_desc φCocone i) (f.toFunctor.obj s)
    have h2 : hk.app (f.toFunctor.obj s) ≫ evApp =
        i.as.2.app (f.toFunctor.obj s) ≫ gApp :=
      congr_app (hlift i.as.1 ((resFunctor f).map i.as.2 ≫ g)).choose_spec s
    have h3 : (colimit.ι (E_diag ⋙ forgetModel S') i).app (f.toFunctor.obj s) ≫
        eMap.app (f.toFunctor.obj s) = i.as.2.app (f.toFunctor.obj s) :=
      hsE.fac (eCocone (f.toFunctor.obj s)) i
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ evApp) h1).trans
        (h2.trans ((congrArg (· ≫ gApp) h3.symm).trans (Category.assoc _ _ _))))
  let pL : E_fun ⟶ N.toFunctor := eMap
  let pR : E_fun ⟶ Q.toFunctor := φ ≫ qproj
  let Z_fun : S'.carrier ⥤ Type u := pushout pL pR
  let poCC : Cocone (span pL pR) :=
    PushoutCocone.mk (pushout.inl pL pR) (pushout.inr pL pR)
      (pushout.condition (f := pL) (g := pR))
  let hZ_cc : Cocone (span (eMap : E ⟶ N) (φ ≫ qproj : E ⟶ Q) ⋙ forgetModel S') :=
    (Cocone.precompose (diagramIsoSpan
      (span (eMap : E ⟶ N) (φ ≫ qproj : E ⟶ Q) ⋙ forgetModel S')).hom).obj poCC
  have hZ_iso : IsColimit hZ_cc :=
    (IsColimit.precomposeHomEquiv
      (diagramIsoSpan (span (eMap : E ⟶ N) (φ ≫ qproj : E ⟶ Q) ⋙ forgetModel S')) poCC).2
      (pushoutIsPushout pL pR)
  have hZ_mod := isModel_of_isColimit hT
    (span (eMap : E ⟶ N) (φ ≫ qproj : E ⟶ Q)) Z_fun hZ_cc rfl hZ_iso
  let Z : Model S' := ⟨Z_fun, hZ_mod.1, hZ_mod.2⟩
  let j : N ⟶ Z := pushout.inl pL pR
  let p : Q ⟶ Z := pushout.inr pL pR
  have hp_surj : ∀ s : S'.carrier, Function.Surjective (p.app s) := fun s z => by
    let evF := (evaluation S'.carrier (Type u)).obj s
    have hpo := isColimitOfPreserves evF (pushoutIsPushout pL pR)
    obtain ⟨k, y, hy⟩ := Types.jointly_surjective (F := span pL pR ⋙ evF) hpo z
    cases k with
    | none =>
      refine ⟨pR.app s y, ?_⟩
      have hw := ConcreteCategory.congr_hom (congr_app (pushout.condition (f := pL) (g := pR)) s) y
      exact hw.symm.trans hy
    | some b =>
      cases b with
      | left =>
        obtain ⟨x, rfl⟩ := he_surj s y
        refine ⟨pR.app s x, ?_⟩
        have hw := ConcreteCategory.congr_hom
          (congr_app (pushout.condition (f := pL) (g := pR)) s) x
        exact hw.symm.trans hy
      | right => exact ⟨y, hy⟩
  let evFs (s : S.carrier) := (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)
  let rZ_cc (s : S.carrier) : Cocone (span pL pR ⋙ evFs s) :=
    let gApp : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := g.app s
    let εApp : Q.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := ε.app s
    have hcomm : pL.app (f.toFunctor.obj s) ≫ gApp = pR.app (f.toFunctor.obj s) ≫ εApp := by
      have h1 : (resFunctor f).map φ ≫ (resFunctor f).map qproj ≫ ε =
          (resFunctor f).map eMap ≫ g := by
        rw [hfac]; exact hφ_ev
      exact (congr_app h1.symm s).trans (Category.assoc _ _ _).symm
    (Cocone.precompose (diagramIsoSpan (span pL pR ⋙ evFs s)).hom).obj
      (PushoutCocone.mk (f := pL.app (f.toFunctor.obj s)) (g := pR.app (f.toFunctor.obj s))
        gApp εApp hcomm)
  let rZ_desc (s : S.carrier) : Z_fun.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s :=
    (isColimitOfPreserves (evFs s) (pushoutIsPushout pL pR)).desc (rZ_cc s)
  have hj_rZ_app : ∀ s : S.carrier,
      j.app (f.toFunctor.obj s) ≫ rZ_desc s =
        (g.app s : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) := fun s => by
    have hf := (isColimitOfPreserves (evFs s) (pushoutIsPushout pL pR)).fac (rZ_cc s) (.some .left)
    exact (Category.id_comp _).symm.trans (by
      have h1 : (rZ_cc s).ι.app (.some .left) =
          (g.app s : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) := Category.id_comp _
      exact hf.trans h1)
  have hp_rZ_app : ∀ s : S.carrier,
      p.app (f.toFunctor.obj s) ≫ rZ_desc s =
        (ε.app s : Q.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) := fun s => by
    have hf := (isColimitOfPreserves (evFs s) (pushoutIsPushout pL pR)).fac (rZ_cc s) (.some .right)
    have h1 : (rZ_cc s).ι.app (.some .right) =
        (ε.app s : Q.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) := Category.id_comp _
    exact hf.trans h1
  let rZ : (resFunctor f).obj Z ⟶ M :=
    { app := fun s => rZ_desc s
      naturality := fun {s t} u => by
        let hs := isColimitOfPreserves (evFs s) (pushoutIsPushout pL pR)
        apply hs.hom_ext
        rintro (_ | _ | _)
        · have h1 := hj_rZ_app s
          have h2 := hj_rZ_app t
          have hnat : j.app (f.toFunctor.obj s) ≫ Z_fun.map (f.toFunctor.map u) =
              N.toFunctor.map (f.toFunctor.map u) ≫ j.app (f.toFunctor.obj t) :=
            (j.naturality (f.toFunctor.map u)).symm
          have hg : N.toFunctor.map (f.toFunctor.map u) ≫
              (g.app t : N.toFunctor.obj (f.toFunctor.obj t) ⟶ M.toFunctor.obj t) =
              (g.app s : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) ≫
                M.toFunctor.map u := g.naturality u
          change (pL.app _ ≫ j.app _) ≫ (Z_fun.map _ ≫ rZ_desc t) =
            (pL.app _ ≫ j.app _) ≫ (rZ_desc s ≫ M.toFunctor.map u)
          have hmid : j.app (f.toFunctor.obj s) ≫ (Z_fun.map (f.toFunctor.map u) ≫ rZ_desc t) =
              j.app (f.toFunctor.obj s) ≫ (rZ_desc s ≫ M.toFunctor.map u) := by
            rw [← Category.assoc, hnat, Category.assoc, h2, hg, ← h1]
            exact Category.assoc _ _ _
          exact (Category.assoc _ _ _).trans
            ((congrArg (pL.app _ ≫ ·) hmid).trans (Category.assoc _ _ _).symm)
        · have hnat : j.app (f.toFunctor.obj s) ≫ Z_fun.map (f.toFunctor.map u) =
              N.toFunctor.map (f.toFunctor.map u) ≫ j.app (f.toFunctor.obj t) :=
            (j.naturality (f.toFunctor.map u)).symm
          have hg : N.toFunctor.map (f.toFunctor.map u) ≫
              (g.app t : N.toFunctor.obj (f.toFunctor.obj t) ⟶ M.toFunctor.obj t) =
              (g.app s : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) ≫
                M.toFunctor.map u := g.naturality u
          change j.app _ ≫ (Z_fun.map _ ≫ rZ_desc t) = j.app _ ≫ (rZ_desc s ≫ M.toFunctor.map u)
          rw [← Category.assoc, hnat, Category.assoc, hj_rZ_app t, hg, ← hj_rZ_app s]
          exact Category.assoc _ _ _
        · have hnat : p.app (f.toFunctor.obj s) ≫ Z_fun.map (f.toFunctor.map u) =
              Q.toFunctor.map (f.toFunctor.map u) ≫ p.app (f.toFunctor.obj t) :=
            (p.naturality (f.toFunctor.map u)).symm
          have hεn : Q.toFunctor.map (f.toFunctor.map u) ≫
              (ε.app t : Q.toFunctor.obj (f.toFunctor.obj t) ⟶ M.toFunctor.obj t) =
              (ε.app s : Q.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s) ≫
                M.toFunctor.map u := ε.naturality u
          change p.app _ ≫ (Z_fun.map _ ≫ rZ_desc t) = p.app _ ≫ (rZ_desc s ≫ M.toFunctor.map u)
          rw [← Category.assoc, hnat, Category.assoc, hp_rZ_app t, hεn, ← hp_rZ_app s]
          exact Category.assoc _ _ _ }
  have hp_rZ : (resFunctor f).map p ≫ rZ = ε := by
    apply NatTrans.ext; funext s; exact hp_rZ_app s
  have hfacZ : (resFunctor f).map (qproj ≫ p) ≫ rZ = ev := by
    rw [Functor.map_comp, Category.assoc, hp_rZ, hfac]
  have hqp_surj : ∀ s, Function.Surjective ((qproj ≫ p).app s) := fun s z => by
    obtain ⟨q, hq⟩ := hp_surj s z
    obtain ⟨x, hx⟩ := hqsurj s q
    exact ⟨x, (congrArg (p.app s) hx).trans hq⟩
  have hp_inj : ∀ s, Function.Injective (p.app s) := fun s a b hab => by
    obtain ⟨x, rfl⟩ := hqsurj s a
    obtain ⟨y, rfl⟩ := hqsurj s b
    exact hmem_adm Z (qproj ≫ p) hqp_surj rZ hfacZ s hab
  let pNat : Q.toFunctor ⟶ Z.toFunctor := p
  have : IsIso pNat := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro s
    exact (isIso_iff_bijective _).2 ⟨hp_inj s, hp_surj s⟩
  let pIso : Q.toFunctor ≅ Z.toFunctor := asIso pNat
  let h : N ⟶ Q := j ≫ pIso.inv
  refine ⟨h, ?_⟩
  apply NatTrans.ext; funext s
  let εApp : Q.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := ε.app s
  let gApp : N.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s := g.app s
  have hε : pNat.app (f.toFunctor.obj s) ≫ rZ_desc s = εApp := hp_rZ_app s
  have hjr : j.app (f.toFunctor.obj s) ≫ rZ_desc s = gApp := hj_rZ_app s
  have hinv_p : pIso.inv.app (f.toFunctor.obj s) ≫ pNat.app (f.toFunctor.obj s) = 𝟙 _ :=
    congr_app pIso.inv_hom_id (f.toFunctor.obj s)
  have hcomp : j.app (f.toFunctor.obj s) ≫ pIso.inv.app (f.toFunctor.obj s) ≫ εApp = gApp := by
    rw [← hε, ← Category.assoc (pIso.inv.app (f.toFunctor.obj s)), hinv_p, Category.id_comp, hjr]
  exact hcomp

/-- Sufficiency for Q1: if every `J ∈ T.limShapes` is absolute, every `resFunctor f`
has a right adjoint. -/
private lemma hasAllRightAdjoints_of_le {T : SketchType.{u}}
    (hT : ∀ J ∈ T.limShapes, IsAbsLimitShape J) : HasAllRightAdjoints T := by
  intro S S' f
  let := S.cat
  let := S'.cat
  have hright : ∀ M : Model S, ∃ (Q : Model S') (ε : (resFunctor f).obj Q ⟶ M),
      ∀ (N : Model S'), Function.Bijective (fun h : N ⟶ Q => (resFunctor f).map h ≫ ε) := by
    intro M
    let I : Type u := Σ K : SmallModel S', ((resFunctor f).obj K.toModel ⟶ M)
    let P_diag : Discrete I ⥤ Model S' := Discrete.functor fun i => i.1.toModel
    let P_fun : S'.carrier ⥤ Type u := colimit (P_diag ⋙ forgetModel S')
    have hP_mod := isModel_of_isColimit hT P_diag P_fun _ rfl (colimit.isColimit _)
    let P : Model S' := ⟨P_fun, hP_mod.1, hP_mod.2⟩
    let evCocone (s : S.carrier) : Cocone ((P_diag ⋙ forgetModel S') ⋙
        (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)) :=
      { pt := M.toFunctor.obj s
        ι :=
          { app := fun i => i.as.2.app s
            naturality := fun {i j} h => by
              have heq : i = j := Discrete.ext (Discrete.eq_of_hom h)
              subst heq
              have hh : h = 𝟙 i := Subsingleton.elim _ _
              subst hh
              have hmap : ((P_diag ⋙ forgetModel S') ⋙
                  (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)).map (𝟙 i) =
                  𝟙 _ := CategoryTheory.Functor.map_id _ i
              rw [hmap]
              exact (Category.id_comp _).trans (Category.comp_id _).symm } }
    let ev : (resFunctor f).obj P ⟶ M :=
      { app := fun s =>
          ((isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
            (colimit.isColimit (P_diag ⋙ forgetModel S')))).desc (evCocone s)
        naturality := fun {s t} g => by
          let hs := isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
            (colimit.isColimit (P_diag ⋙ forgetModel S'))
          let ht := isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj t))
            (colimit.isColimit (P_diag ⋙ forgetModel S'))
          apply hs.hom_ext
          intro i
          dsimp [resFunctor, P]
          have hnat : ((colimit.ι (P_diag ⋙ forgetModel S') i).app (f.toFunctor.obj s)) ≫
              P_fun.map (f.toFunctor.map g) =
              i.as.1.toModel.toFunctor.map (f.toFunctor.map g) ≫
                (colimit.ι (P_diag ⋙ forgetModel S') i).app (f.toFunctor.obj t) :=
            ((colimit.ι (P_diag ⋙ forgetModel S') i).naturality (f.toFunctor.map g)).symm
          let evS : Cocone ((P_diag ⋙ forgetModel S') ⋙
              (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)) :=
            { pt := M.toFunctor.obj s
              ι :=
                { app := fun i' => i'.as.2.app s
                  naturality := fun {i' j'} h => by
                    have heq : i' = j' := Discrete.ext (Discrete.eq_of_hom h)
                    subst heq; have hh : h = 𝟙 i' := Subsingleton.elim _ _; subst hh
                    have hmap : ((P_diag ⋙ forgetModel S') ⋙
                        (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s)).map (𝟙 i') =
                        𝟙 _ := CategoryTheory.Functor.map_id _ i'
                    rw [hmap]
                    exact (Category.id_comp _).trans (Category.comp_id _).symm } }
          let evT : Cocone ((P_diag ⋙ forgetModel S') ⋙
              (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj t)) :=
            { pt := M.toFunctor.obj t
              ι :=
                { app := fun i' => i'.as.2.app t
                  naturality := fun {i' j'} h => by
                    have heq : i' = j' := Discrete.ext (Discrete.eq_of_hom h)
                    subst heq; have hh : h = 𝟙 i' := Subsingleton.elim _ _; subst hh
                    have hmap : ((P_diag ⋙ forgetModel S') ⋙
                        (evaluation S'.carrier (Type u)).obj (f.toFunctor.obj t)).map (𝟙 i') =
                        𝟙 _ := CategoryTheory.Functor.map_id _ i'
                    rw [hmap]
                    exact (Category.id_comp _).trans (Category.comp_id _).symm } }
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ ht.desc evT) hnat).trans
              ((Category.assoc _ _ _).trans
                ((congrArg _ (ht.fac evT i)).trans
                  ((i.as.2.naturality g).trans
                    ((congrArg (· ≫ M.toFunctor.map g) (hs.fac evS i).symm).trans
                      (Category.assoc _ _ _)))))) }
    let Adm : Type u :=
      { R : FunctorCong P_fun //
        (∀ i : S'.limIdx, letI := (S'.lim i).shape.str
          Nonempty (IsLimit (R.quot.mapCone (S'.lim i).cone))) ∧
        (∀ i : S'.colimIdx, letI := (S'.colim i).shape.str
          Nonempty (IsColimit (R.quot.mapCocone (S'.colim i).cocone))) ∧
        (∀ (s : S.carrier) {x y : P_fun.obj (f.toFunctor.obj s)},
          (R.rel (f.toFunctor.obj s)).r x y → ev.app s x = ev.app s y) }
    let Rstar : FunctorCong P_fun :=
      { rel := fun s => Relation.EqvGen.setoid fun x y =>
          ∃ R : Adm, (R.1.rel s).r x y
        resp := fun g _ _ h => by
          induction h with
          | rel x y hxy =>
            obtain ⟨R, hR⟩ := hxy
            exact Relation.EqvGen.rel _ _ ⟨R, R.1.resp g hR⟩
          | refl _ => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂ }
    let W : WideSpan Adm ⥤ Model S' :=
      { obj := fun
          | .none => P
          | .some R => ⟨R.1.quot, R.2.1, R.2.2.1⟩
        map := fun {x y} g =>
          match x, y with
          | .none, .none => 𝟙 P_fun
          | .none, .some R => R.1.proj
          | .some R₁, .some R₂ =>
            eqToHom (by cases g.down.down; rfl)
          | .some _, .none => g.elim
        map_id := fun
          | .none => rfl
          | .some _ => rfl
        map_comp := fun {x y z} g h =>
          match x, y, z with
          | .none, .none, .none => (Category.id_comp _).symm
          | .none, .none, .some _ => (Category.id_comp _).symm
          | .none, .some R₁, .some R₂ => by cases h.down.down; exact (Category.comp_id _).symm
          | .some R₁, .some R₂, .some R₃ => by cases g.down.down; cases h.down.down; rfl
          | .none, .some _, .none => h.elim
          | .some _, .none, _ => g.elim
          | .some _, .some _, .none => h.elim }
    let wc : Cocone (W ⋙ forgetModel S') :=
      { pt := Rstar.quot
        ι :=
          { app := fun
              | .none => Rstar.proj
              | .some R =>
                { app := fun s => TypeCat.ofHom (Quotient.lift (Quotient.mk (Rstar.rel s))
                    (fun _ _ h => Quotient.sound (Relation.EqvGen.rel _ _ ⟨R, h⟩)))
                  naturality := fun _ _ g => by
                    apply ConcreteCategory.hom_ext; intro x
                    refine Quotient.inductionOn x fun _ => rfl }
            naturality := fun {x y} g =>
              match x, y with
              | .none, .none => by
                change 𝟙 P_fun ≫ Rstar.proj = Rstar.proj ≫ 𝟙 Rstar.quot
                rw [Category.id_comp, Category.comp_id]
              | .none, .some R => by
                apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x; rfl
              | .some R₁, .some R₂ => by cases g.down.down; simp [W]
              | .some _, .none => g.elim } }
    have hwc : IsColimit wc :=
      { desc := fun s =>
          { app := fun ob => TypeCat.ofHom
              (Quotient.lift ((s.ι.app .none).app ob : P_fun.obj ob ⟶ s.pt.obj ob) (fun x y h => by
                induction h with
                | rel a b hab =>
                  obtain ⟨R, hR⟩ := hab
                  have hw := ConcreteCategory.congr_hom
                    (congr_app (s.w (show (WideSpan.none : WideSpan Adm) ⟶ .some R from
                      PUnit.unit)) ob)
                  calc ((s.ι.app .none).app ob : P_fun.obj ob ⟶ s.pt.obj ob) a
                      = ((s.ι.app (.some R)).app ob : R.1.quot.obj ob ⟶ s.pt.obj ob)
                          (Quotient.mk (R.1.rel ob) a) := (hw a).symm
                    _ = ((s.ι.app (.some R)).app ob : R.1.quot.obj ob ⟶ s.pt.obj ob)
                          (Quotient.mk (R.1.rel ob) b) := by
                        rw [Quotient.sound hR]
                    _ = ((s.ι.app .none).app ob : P_fun.obj ob ⟶ s.pt.obj ob) b := hw b
                | refl _ => rfl
                | symm _ _ _ ih => exact ih.symm
                | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂))
            naturality := fun {a b} g => by
              apply ConcreteCategory.hom_ext; intro x
              refine Quotient.inductionOn x fun y => ?_
              exact ConcreteCategory.congr_hom ((s.ι.app .none).naturality g) y }
        fac := fun s x => by
          cases x with
          | none => apply NatTrans.ext; funext ob; apply ConcreteCategory.hom_ext; intro y; rfl
          | some R =>
            apply NatTrans.ext; funext ob; apply ConcreteCategory.hom_ext; intro y
            refine Quotient.inductionOn y fun a => ?_
            exact (ConcreteCategory.congr_hom
              (congr_app (s.w (show (WideSpan.none : WideSpan Adm) ⟶ .some R from
                PUnit.unit)) ob) a).symm
        uniq := fun s m hm => by
          apply NatTrans.ext; funext ob; apply ConcreteCategory.hom_ext; intro x
          refine Quotient.inductionOn x fun a => ?_
          exact ConcreteCategory.congr_hom (congr_app (hm .none) ob) a }
    have hQ_mod := isModel_of_isColimit hT W Rstar.quot wc rfl hwc
    let Q : Model S' := ⟨Rstar.quot, hQ_mod.1, hQ_mod.2⟩
    let ε : (resFunctor f).obj Q ⟶ M :=
      { app := fun s => TypeCat.ofHom (Quotient.lift (ev.app s) (fun x y h => by
          induction h with
          | rel a b hab =>
            obtain ⟨R, hR⟩ := hab
            exact R.2.2.2 s hR
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂))
        naturality := fun {s t} g => by
          ext x
          refine Quotient.inductionOn x fun a => ?_
          exact ConcreteCategory.congr_hom (ev.naturality g) a }
    have hmem_adm : ∀ (Z : Model S') (p : P ⟶ Z) (hp_surj : ∀ s, Function.Surjective (p.app s))
        (rZ : (resFunctor f).obj Z ⟶ M) (hfac : (resFunctor f).map p ≫ rZ = ev),
        ∀ (s : S'.carrier) {x y : P_fun.obj s}, p.app s x = p.app s y →
          (Rstar.rel s).r x y := by
      intro Z p hp_surj rZ hfac s x y hxy
      let isoZ := kernelQuotIso p hp_surj
      let R : Adm :=
        ⟨kernelCong p,
         fun i =>
           letI := (S'.lim i).shape.str
           ⟨IsLimit.equivOfNatIsoOfIso
             (Functor.isoWhiskerLeft (S'.lim i).diag isoZ.symm)
             (Z.toFunctor.mapCone (S'.lim i).cone)
             ((kernelCong p).quot.mapCone (S'.lim i).cone)
             (Cone.ext (isoZ.symm.app (S'.lim i).cone.pt) (fun j => by simp))
             (Z.preserves_lim i).some⟩,
         fun i =>
           letI := (S'.colim i).shape.str
           ⟨IsColimit.equivOfNatIsoOfIso
             (Functor.isoWhiskerLeft (S'.colim i).diag isoZ.symm)
             (Z.toFunctor.mapCocone (S'.colim i).cocone)
             ((kernelCong p).quot.mapCocone (S'.colim i).cocone)
             (Cocone.ext (isoZ.symm.app (S'.colim i).cocone.pt) (fun k => by simp))
             (Z.preserves_colim i).some⟩,
         fun t a b hab => by
           have h1 := ConcreteCategory.congr_hom (congr_app hfac t) a
           have h2 := ConcreteCategory.congr_hom (congr_app hfac t) b
           exact h1.symm.trans ((congr_arg (rZ.app t) hab).trans h2)⟩
      exact Relation.EqvGen.rel _ _ ⟨R, hxy⟩
    refine ⟨Q, ε, fun N => ⟨?_, ?_⟩⟩
    · intro h₁ h₂ hh
      let h₁' : N.toFunctor ⟶ Q.toFunctor := h₁
      let h₂' : N.toFunctor ⟶ Q.toFunctor := h₂
      let cf_fun : S'.carrier ⥤ Type u := coequalizer h₁' h₂'
      let hW_cc : Cocone (parallelPair h₁ h₂ ⋙ forgetModel S') :=
        { pt := cf_fun
          ι :=
            { app := fun
                | .zero => h₁' ≫ coequalizer.π h₁' h₂'
                | .one => coequalizer.π h₁' h₂'
              naturality := fun {x y} u =>
                match x, y, u with
                | .zero, .zero, .id _ => by
                  change 𝟙 _ ≫ (h₁' ≫ coequalizer.π h₁' h₂') =
                    (h₁' ≫ coequalizer.π h₁' h₂') ≫ 𝟙 _
                  rw [Category.id_comp, Category.comp_id]
                | .one, .one, .id _ => by
                  change 𝟙 _ ≫ coequalizer.π h₁' h₂' = coequalizer.π h₁' h₂' ≫ 𝟙 _
                  rw [Category.id_comp, Category.comp_id]
                | .zero, .one, .left => by
                  change h₁' ≫ coequalizer.π h₁' h₂' = (h₁' ≫ coequalizer.π h₁' h₂') ≫ 𝟙 _
                  exact (Category.comp_id _).symm
                | .zero, .one, .right => by
                  change h₂' ≫ coequalizer.π h₁' h₂' = (h₁' ≫ coequalizer.π h₁' h₂') ≫ 𝟙 _
                  rw [Category.comp_id]
                  exact (coequalizer.condition h₁' h₂').symm } }
      have hW_iso : IsColimit hW_cc :=
        IsColimit.equivOfNatIsoOfIso
          (diagramIsoParallelPair (parallelPair h₁ h₂ ⋙ forgetModel S')).symm
          (Cofork.ofπ (coequalizer.π h₁' h₂') (coequalizer.condition h₁' h₂'))
          hW_cc
          (Cocone.ext (Iso.refl _) (by
            rintro (_ | _)
            · change (𝟙 _ ≫ h₁' ≫ coequalizer.π h₁' h₂') ≫ 𝟙 _ = h₁' ≫ coequalizer.π h₁' h₂'
              rw [Category.id_comp, Category.comp_id]
            · change (𝟙 _ ≫ coequalizer.π h₁' h₂') ≫ 𝟙 _ = coequalizer.π h₁' h₂'
              rw [Category.id_comp, Category.comp_id]))
          (coequalizerIsCoequalizer h₁' h₂')
      have hW_mod := isModel_of_isColimit hT (parallelPair h₁ h₂) cf_fun hW_cc rfl hW_iso
      let Wmod : Model S' := ⟨cf_fun, hW_mod.1, hW_mod.2⟩
      let cπ : Q ⟶ Wmod := coequalizer.π h₁' h₂'
      have hc_surj : ∀ s, Function.Surjective (cπ.app s) := fun s =>
        (epi_iff_surjective _).1 (by
          have hce := isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj s)
            (coequalizerIsCoequalizer h₁' h₂')
          have hcf : IsColimit (Cofork.ofπ (cπ.app s)
              (by exact congr_app (coequalizer.condition h₁' h₂') s)) :=
            isColimitCoforkMapOfIsColimit ((evaluation S'.carrier (Type u)).obj s)
              (coequalizer.condition h₁' h₂') (coequalizerIsCoequalizer h₁' h₂')
          exact epi_of_isColimit_cofork hcf)
      let rW : (resFunctor f).obj Wmod ⟶ M :=
        { app := fun s =>
            (isColimitCoforkMapOfIsColimit
              ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
              (coequalizer.condition h₁' h₂') (coequalizerIsCoequalizer h₁' h₂')).desc
              (Cofork.ofπ (ε.app s) (congr_app hh s))
          naturality := fun {s t} g => by
            let hs := isColimitCoforkMapOfIsColimit
              ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
              (coequalizer.condition h₁' h₂') (coequalizerIsCoequalizer h₁' h₂')
            let ht := isColimitCoforkMapOfIsColimit
              ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj t))
              (coequalizer.condition h₁' h₂') (coequalizerIsCoequalizer h₁' h₂')
            let rs : Wmod.toFunctor.obj (f.toFunctor.obj s) ⟶ M.toFunctor.obj s :=
              hs.desc (Cofork.ofπ (ε.app s) (congr_app hh s))
            let rt : Wmod.toFunctor.obj (f.toFunctor.obj t) ⟶ M.toFunctor.obj t :=
              ht.desc (Cofork.ofπ (ε.app t) (congr_app hh t))
            have hfs : cπ.app (f.toFunctor.obj s) ≫ rs = ε.app s :=
              hs.fac (Cofork.ofπ (ε.app s) (congr_app hh s)) .one
            have hft : cπ.app (f.toFunctor.obj t) ≫ rt = ε.app t :=
              ht.fac (Cofork.ofπ (ε.app t) (congr_app hh t)) .one
            apply hs.hom_ext
            rintro (_ | _)
            · have hco := congr_app (coequalizer.condition h₁' h₂') (f.toFunctor.obj s)
              change (h₁'.app _ ≫ cπ.app _) ≫ (Wmod.toFunctor.map _ ≫ rt) =
                (h₁'.app _ ≫ cπ.app _) ≫ (rs ≫ M.toFunctor.map g)
              have hε : Q.toFunctor.map (f.toFunctor.map g) ≫ ε.app t =
                  ε.app s ≫ M.toFunctor.map g := ε.naturality g
              have hstep1 : cπ.app (f.toFunctor.obj s) ≫
                    (Wmod.toFunctor.map (f.toFunctor.map g) ≫ rt) =
                  cπ.app (f.toFunctor.obj s) ≫ (rs ≫ M.toFunctor.map g) := by
                rw [← Category.assoc, ← cπ.naturality, Category.assoc, hft, hε, ← hfs]
                exact Category.assoc _ _ _
              exact (Category.assoc _ _ _).trans
                ((congrArg (h₁'.app _ ≫ ·) hstep1).trans (Category.assoc _ _ _).symm)
            · have hε : Q.toFunctor.map (f.toFunctor.map g) ≫ ε.app t =
                  ε.app s ≫ M.toFunctor.map g := ε.naturality g
              change cπ.app (f.toFunctor.obj s) ≫ (Wmod.toFunctor.map (f.toFunctor.map g) ≫ rt) =
                cπ.app (f.toFunctor.obj s) ≫ (rs ≫ M.toFunctor.map g)
              rw [← Category.assoc, ← cπ.naturality, Category.assoc, hft, hε, ← hfs]
              exact Category.assoc _ _ _ }
      have hfacW : (resFunctor f).map (Rstar.proj ≫ cπ) ≫ rW = ev := by
        apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x
        let hs := isColimitCoforkMapOfIsColimit
          ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
          (coequalizer.condition h₁' h₂') (coequalizerIsCoequalizer h₁' h₂')
        have hfs : cπ.app (f.toFunctor.obj s) ≫ rW.app s = ε.app s :=
          hs.fac (Cofork.ofπ (ε.app s) (congr_app hh s)) WalkingParallelPair.one
        exact ConcreteCategory.congr_hom hfs (Quotient.mk (Rstar.rel _) x)
      have hp_surj : ∀ s, Function.Surjective ((Rstar.proj ≫ cπ).app s) := fun s z =>
        let ⟨q, hq⟩ := hc_surj s z
        Quotient.inductionOn q (fun x hx => ⟨x, hx⟩) hq
      have hinj_c : ∀ s, Function.Injective (cπ.app s) := fun s a b hab => by
        refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
        exact Quotient.sound (hmem_adm Wmod (Rstar.proj ≫ cπ) hp_surj rW hfacW s
          (x := x) (y := y) hxy)
      apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x
      apply hinj_c s
      exact ConcreteCategory.congr_hom
        (congr_app (coequalizer.condition h₁' h₂') s) x
    · intro g
      exact surj_of_weak_corep hT f M P Q Rstar.proj
        (fun s => Quotient.mk_surjective) ev ε
        (by apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x; rfl)
        (fun W q hq rW hfacW s {x y} hxy =>
          Quotient.sound (hmem_adm W q hq rW hfacW s hxy))
        (fun K gk => ⟨colimit.ι (P_diag ⋙ forgetModel S') ⟨⟨K, gk⟩⟩, by
          apply NatTrans.ext; funext s; apply ConcreteCategory.hom_ext; intro x
          exact ConcreteCategory.congr_hom
            ((isColimitOfPreserves ((evaluation S'.carrier (Type u)).obj (f.toFunctor.obj s))
              (colimit.isColimit (P_diag ⋙ forgetModel S'))).fac (evCocone s) ⟨⟨K, gk⟩⟩) x⟩)
        N g
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨Q, ε, hbij⟩ := hright M
  refine ⟨Q, ⟨{
    homEquiv := fun {N} => Equiv.ofBijective _ (hbij N)
    homEquiv_comp := fun {N₁ N₂} u v => by
      change (resFunctor f).map (u ≫ v) ≫ ε = (resFunctor f).map u ≫ ((resFunctor f).map v ≫ ε)
      rw [Functor.map_comp, Category.assoc] }⟩⟩

end Q1Suff

/-! ## Section 4: Sufficiency for Q2 (left adjoint via OrthogonalReflection & Kan extension) -/

section Q2Suff

private lemma isCardinalPresentable_coyoneda {C : Type u} [SmallCategory.{u} C]
    (X : C) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable (coyoneda.obj (op X)) κ where
  preservesColimitOfShape J _ _ := by
    let e : coyoneda.obj (op (coyoneda.obj (op X))) ≅
        (evaluation C (Type u)).obj X ⋙ uliftFunctor.{u} :=
      NatIso.ofComponents
        (fun F => Equiv.toIso (coyonedaEquiv.trans Equiv.ulift.symm))
        (fun {F G} η => by ext α; rfl)
    exact preservesColimitsOfShape_of_natIso e.symm

private lemma isCardinalLocallyPresentable_functorType {C : Type u} [SmallCategory.{u} C]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable (C ⥤ Type u) κ := by
  let e : (Cᵒᵖ)ᵒᵖ ⥤ Type u ≌ C ⥤ Type u :=
    Equivalence.congrLeft (opOpEquivalence C)
  have : IsCardinalLocallyPresentable ((Cᵒᵖ)ᵒᵖ ⥤ Type u) κ := inferInstance
  exact e.isCardinalLocallyPresentable κ

private noncomputable def sectionsEquivColimitCoyoneda {J C : Type u} [SmallCategory.{u} J]
    [SmallCategory.{u} C] (d : J ⥤ C) (F : C ⥤ Type u) :
    (colimit (d.op ⋙ (coyoneda : Cᵒᵖ ⥤ (C ⥤ Type u))) ⟶ F) ≃ (d ⋙ F).sections :=
  let cy : Cᵒᵖ ⥤ (C ⥤ Type u) := coyoneda
  let mkCC (s : (d ⋙ F).sections) : Cocone (d.op ⋙ cy) :=
    { pt := F
      ι :=
        { app := fun j => (coyonedaEquiv (C := C) (X := d.obj j.unop)).symm (s.1 j.unop)
          naturality := fun {j₁ j₂} u => by
            change cy.map (d.map u.unop).op ≫
                (coyonedaEquiv (C := C) (X := d.obj j₂.unop)).symm (s.1 j₂.unop) =
              (coyonedaEquiv (C := C) (X := d.obj j₁.unop)).symm (s.1 j₁.unop) ≫ 𝟙 F
            rw [Category.comp_id]
            apply (coyonedaEquiv (C := C) (X := d.obj j₁.unop)).injective
            rw [← coyonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact s.2 u.unop } }
  let toSec (α : colimit (d.op ⋙ cy) ⟶ F) : (d ⋙ F).sections :=
    ⟨fun j => (coyonedaEquiv (C := C) (X := d.obj j)) (colimit.ι (d.op ⋙ cy) (op j) ≫ α),
     fun {j₁ j₂} u => by
       have hw : cy.map (d.map u).op ≫ colimit.ι (d.op ⋙ cy) (op j₁) =
           colimit.ι (d.op ⋙ cy) (op j₂) := colimit.w (d.op ⋙ cy) u.op
       have hcomp : cy.map (d.map u).op ≫ (colimit.ι (d.op ⋙ cy) (op j₁) ≫ α) =
           colimit.ι (d.op ⋙ cy) (op j₂) ≫ α :=
         (Category.assoc _ _ _).symm.trans (congrArg (· ≫ α) hw)
       exact (coyonedaEquiv_naturality (C := C) (X := d.obj j₁) (Y := d.obj j₂)
         (colimit.ι (d.op ⋙ cy) (op j₁) ≫ α) (d.map u)).trans (congrArg coyonedaEquiv hcomp)⟩
  { toFun := toSec
    invFun := fun s => colimit.desc (d.op ⋙ cy) (mkCC s)
    left_inv := fun α => colimit.hom_ext fun j => by
      change colimit.ι (d.op ⋙ cy) j ≫ colimit.desc (d.op ⋙ cy) (mkCC (toSec α)) =
        colimit.ι (d.op ⋙ cy) j ≫ α
      rw [colimit.ι_desc]
      exact (coyonedaEquiv (C := C) (X := d.obj j.unop)).symm_apply_apply _
    right_inv := fun s => Subtype.ext (funext fun j => by
      change (coyonedaEquiv (C := C) (X := d.obj j))
        (colimit.ι (d.op ⋙ cy) (op j) ≫ colimit.desc (d.op ⋙ cy) (mkCC s)) = s.1 j
      rw [colimit.ι_desc]
      exact (coyonedaEquiv (C := C) (X := d.obj j)).apply_symm_apply (s.1 j)) }

/-- Sufficiency for Q2: if every `K ∈ T.colimShapes` is absolute, every `resFunctor f`
has a left adjoint. -/
private lemma hasAllLeftAdjoints_of_le {T : SketchType.{u}}
    (hT : ∀ K ∈ T.colimShapes, IsAbsColimitShape K) : HasAllLeftAdjoints T := by
  intro S S' f
  let := S.cat
  let := S'.cat
  let PSh := S'.carrier ⥤ Type u
  let limHom (i : S'.limIdx) :
      letI := (S'.lim i).shape.str
      colimit ((S'.lim i).diag.op ⋙ (coyoneda : S'.carrierᵒᵖ ⥤ PSh)) ⟶
        coyoneda.obj (op (S'.lim i).cone.pt) :=
    letI := (S'.lim i).shape.str
    colimit.desc ((S'.lim i).diag.op ⋙ (coyoneda : S'.carrierᵒᵖ ⥤ PSh))
      { pt := coyoneda.obj (op (S'.lim i).cone.pt)
        ι :=
          { app := fun (j : (S'.lim i).shape.carrierᵒᵖ) =>
              coyoneda.map ((S'.lim i).cone.π.app j.unop).op
            naturality := fun {j₁ j₂} (u : j₁ ⟶ j₂) => by
              dsimp
              have hw : (S'.lim i).cone.π.app j₂.unop ≫ (S'.lim i).diag.map u.unop =
                  (S'.lim i).cone.π.app j₁.unop :=
                (S'.lim i).cone.w u.unop
              rw [Category.comp_id, ← coyoneda.map_comp, ← op_comp]
              exact congrArg (coyoneda.map ∘ Quiver.Hom.op) hw } }
  let colimDom (i : S'.colimIdx) : PSh :=
    letI := (S'.colim i).shape.str
    coyoneda.obj (op (S'.colim i).cocone.pt)
  let colimCod (i : S'.colimIdx) : PSh :=
    letI := (S'.colim i).shape.str
    let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
    let e := (S'.colim i).diag.map (γ.ι.app γ.pt)
    coequalizer (coyoneda.map e.op) (𝟙 (coyoneda.obj (op ((S'.colim i).diag.obj γ.pt))))
  let colimHom (i : S'.colimIdx) : colimDom i ⟶ colimCod i :=
    letI := (S'.colim i).shape.str
    let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
    coyoneda.map ((S'.colim i).cocone.ι.app γ.pt).op ≫
      coequalizer.π (coyoneda.map ((S'.colim i).diag.map (γ.ι.app γ.pt)).op) _
  let Idx : Type u := S'.limIdx ⊕ S'.colimIdx
  let dom : Idx → PSh
    | Sum.inl i => letI := (S'.lim i).shape.str; colimit ((S'.lim i).diag.op ⋙ coyoneda)
    | Sum.inr i => colimDom i
  let cod : Idx → PSh
    | Sum.inl i => letI := (S'.lim i).shape.str; coyoneda.obj (op (S'.lim i).cone.pt)
    | Sum.inr i => colimCod i
  let fam : ∀ i : Idx, dom i ⟶ cod i
    | Sum.inl i => limHom i
    | Sum.inr i => colimHom i
  let W : MorphismProperty PSh := MorphismProperty.ofHoms fam
  let κ : Cardinal.{u} :=
    Order.succ (max Cardinal.aleph0
      (⨆ i : S'.limIdx,
        letI := (S'.lim i).shape.str
        Cardinal.mk (Arrow (S'.lim i).shape.carrier)))
  have : Fact κ.IsRegular :=
    ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
  have hcolimCod_retract : ∀ i : S'.colimIdx,
      letI := (S'.colim i).shape.str
      let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
      Nonempty (Retract (colimCod i) (coyoneda.obj (op ((S'.colim i).diag.obj γ.pt)))) := by
    intro i
    let := (S'.colim i).shape.str
    let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
    let e := (S'.colim i).diag.map (γ.ι.app γ.pt)
    have he : e ≫ e = e := by
      have hw : γ.ι.app γ.pt ≫ γ.ι.app γ.pt = γ.ι.app γ.pt := by simpa using γ.w (γ.ι.app γ.pt)
      change (S'.colim i).diag.map (γ.ι.app γ.pt) ≫ (S'.colim i).diag.map (γ.ι.app γ.pt) = _
      rw [← (S'.colim i).diag.map_comp, hw]
    let fE : coyoneda.obj (op ((S'.colim i).diag.obj γ.pt)) ⟶
        coyoneda.obj (op ((S'.colim i).diag.obj γ.pt)) := coyoneda.map e.op
    have hfE : fE ≫ fE = fE := by
      rw [← coyoneda.map_comp, ← op_comp, he]
    refine ⟨{
      i := coequalizer.desc fE (by
        change fE ≫ fE = 𝟙 _ ≫ fE
        rw [Category.id_comp, hfE])
      r := coequalizer.π fE _
      retract := by
        apply coequalizer.hom_ext
        have hc := coequalizer.condition fE (𝟙 (coyoneda.obj (op ((S'.colim i).diag.obj γ.pt))))
        rw [← Category.assoc, coequalizer.π_desc, Category.comp_id]
        exact hc.trans (Category.id_comp _).symm }⟩
  have hW_pres : ∀ ⦃X Y : PSh⦄ (g : X ⟶ Y), W g →
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
    rintro X Y g ⟨i⟩
    cases i with
    | inl i =>
      let := (S'.lim i).shape.str
      have hcard : HasCardinalLT (Arrow (S'.lim i).shape.carrierᵒᵖ) κ := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        have heq : Cardinal.mk (Arrow (S'.lim i).shape.carrierᵒᵖ) =
            Cardinal.mk (Arrow (S'.lim i).shape.carrier) :=
          Cardinal.mk_congr
            { toFun := fun a => Arrow.mk a.hom.unop
              invFun := fun a => Arrow.mk a.hom.op
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq]
        exact lt_of_le_of_lt
          (le_trans (le_ciSup Cardinal.bddAbove_of_small i) (le_max_right _ _))
          (Order.lt_succ _)
      have : ∀ k : (S'.lim i).shape.carrierᵒᵖ,
          IsCardinalPresentable (((S'.lim i).diag.op ⋙ coyoneda).obj k) κ :=
        fun k => isCardinalPresentable_coyoneda _ κ
      exact ⟨isCardinalPresentable_of_isColimit _ (colimit.isColimit _) κ hcard,
             isCardinalPresentable_coyoneda _ κ⟩
    | inr i =>
      let := (S'.colim i).shape.str
      let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
      have := isCardinalPresentable_coyoneda ((S'.colim i).diag.obj γ.pt) κ
      obtain ⟨ret⟩ := hcolimCod_retract i
      exact ⟨isCardinalPresentable_coyoneda _ κ, ret.isCardinalPresentable κ⟩
  have : IsCardinalLocallyPresentable PSh κ := isCardinalLocallyPresentable_functorType κ
  have : W.isLocal.ι.IsRightAdjoint := MorphismProperty.isRightAdjoint_ι_isLocal W κ hW_pres
  have hloc_iff : ∀ F : PSh, W.isLocal F ↔
      (∀ i : S'.limIdx, letI := (S'.lim i).shape.str
        Nonempty (IsLimit (F.mapCone (S'.lim i).cone))) ∧
      (∀ i : S'.colimIdx, letI := (S'.colim i).shape.str
        Nonempty (IsColimit (F.mapCocone (S'.colim i).cocone))) := by
    intro F
    constructor
    · intro hF
      constructor
      · intro i
        let := (S'.lim i).shape.str
        let c := (S'.lim i).cone
        let d := (S'.lim i).diag
        have hbij := hF (limHom i) ⟨Sum.inl i⟩
        rw [Types.isLimit_iff_bijective_sectionOfCone (F.mapCone c)]
        let eqvDom := sectionsEquivColimitCoyoneda d F
        let eqvCod : (coyoneda.obj (op c.pt) ⟶ F) ≃ F.obj c.pt := coyonedaEquiv
        have hcomm : (fun α => eqvDom (limHom i ≫ α)) =
            Types.sectionOfCone (F.mapCone c) ∘ eqvCod := by
          funext α
          apply Subtype.ext
          funext j
          have hf : colimit.ι (d.op ⋙ (coyoneda : S'.carrierᵒᵖ ⥤ PSh)) (op j) ≫ limHom i =
              coyoneda.map (c.π.app j).op := colimit.ι_desc _ (op j)
          change coyonedaEquiv (colimit.ι (d.op ⋙ coyoneda) (op j) ≫ limHom i ≫ α) =
            F.map (c.π.app j) (coyonedaEquiv α)
          rw [← Category.assoc, hf]
          exact (coyonedaEquiv_naturality α (c.π.app j)).symm
        have hcomp_bij : Function.Bijective (Types.sectionOfCone (F.mapCone c) ∘ eqvCod) := by
          rw [← hcomm]
          exact eqvDom.bijective.comp hbij
        exact (eqvCod.bijective.of_comp_iff (Types.sectionOfCone (F.mapCone c))).1 hcomp_bij
      · intro i
        let := (S'.colim i).shape.str
        let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let e := d.map (γ.ι.app γ.pt)
        have hbij := hF (colimHom i) ⟨Sum.inr i⟩
        rw [isColimit_iff_bijective_fixed γ (F.mapCocone c)]
        let eqvCod : (colimCod i ⟶ F) ≃
            {y : F.obj (d.obj γ.pt) // F.map e y = y} :=
          { toFun := fun α =>
              ⟨coyonedaEquiv (coequalizer.π (coyoneda.map e.op) _ ≫ α), by
                have hc := coequalizer.condition (coyoneda.map e.op)
                  (𝟙 (coyoneda.obj (op (d.obj γ.pt))))
                have hα := congr_arg (fun β => coyonedaEquiv (β ≫ α)) hc
                rw [Category.assoc, Category.assoc, ← coyonedaEquiv_naturality] at hα
                simp only at hα
                exact hα⟩
            invFun := fun y => coequalizer.desc (coyonedaEquiv.symm y.1) (by
              apply coyonedaEquiv.injective
              exact (coyonedaEquiv_naturality (coyonedaEquiv.symm y.1) e).symm.trans
                ((congrArg (F.map e) (coyonedaEquiv.apply_symm_apply y.1)).trans
                  (y.2.trans ((coyonedaEquiv.apply_symm_apply y.1).symm.trans
                    (congrArg coyonedaEquiv (Category.id_comp _).symm)))))
            left_inv := fun α => coequalizer.hom_ext (by
              rw [coequalizer.π_desc]
              exact coyonedaEquiv.symm_apply_apply _)
            right_inv := fun y => Subtype.ext (by
              dsimp
              rw [coequalizer.π_desc]
              exact Equiv.apply_symm_apply _ _) }
        have hcomm : (fun α => coyonedaEquiv (colimHom i ≫ α)) =
            (fun y : {y : F.obj (d.obj γ.pt) // F.map e y = y} => F.map (c.ι.app γ.pt) y.1) ∘
              eqvCod := by
          funext α
          change coyonedaEquiv (coyoneda.map (c.ι.app γ.pt).op ≫
            coequalizer.π (coyoneda.map e.op) _ ≫ α) =
            F.map (c.ι.app γ.pt) (coyonedaEquiv (coequalizer.π (coyoneda.map e.op) _ ≫ α))
          exact (coyonedaEquiv_naturality _ _).symm
        have hcomp_bij : Function.Bijective
            ((fun y : {y : F.obj (d.obj γ.pt) // F.map e y = y} => F.map (c.ι.app γ.pt) y.1) ∘
              eqvCod) := by
          rw [← hcomm]
          exact coyonedaEquiv.bijective.comp hbij
        exact (eqvCod.bijective.of_comp_iff _).1 hcomp_bij
    · rintro ⟨hlim, hcolim⟩ X Y g ⟨i⟩
      cases i with
      | inl i =>
        let := (S'.lim i).shape.str
        let c := (S'.lim i).cone
        let d := (S'.lim i).diag
        have hbij := (Types.isLimit_iff_bijective_sectionOfCone (F.mapCone c)).1 (hlim i)
        let eqvDom := sectionsEquivColimitCoyoneda d F
        have hcomm : (fun α => eqvDom (limHom i ≫ α)) =
            Types.sectionOfCone (F.mapCone c) ∘ coyonedaEquiv := by
          funext α
          apply Subtype.ext; funext j
          change coyonedaEquiv (colimit.ι (d.op ⋙ coyoneda) (op j) ≫ limHom i ≫ α) =
            F.map (c.π.app j) (coyonedaEquiv α)
          rw [← Category.assoc, colimit.ι_desc]
          exact (coyonedaEquiv_naturality α (c.π.app j)).symm
        exact (eqvDom.bijective.of_comp_iff' _).1 (by
          change Function.Bijective (fun α => eqvDom (limHom i ≫ α))
          rw [hcomm]; exact hbij.comp coyonedaEquiv.bijective)
      | inr i =>
        let := (S'.colim i).shape.str
        let γ := (hT (S'.colim i).shape (S'.colim_mem i)).some
        let c := (S'.colim i).cocone
        let d := (S'.colim i).diag
        let e := d.map (γ.ι.app γ.pt)
        have hbij := (isColimit_iff_bijective_fixed γ (F.mapCocone c)).1 (hcolim i)
        let eqvCod : (colimCod i ⟶ F) ≃
            {y : F.obj (d.obj γ.pt) // F.map e y = y} :=
          { toFun := fun α =>
              ⟨coyonedaEquiv (coequalizer.π (coyoneda.map e.op) _ ≫ α), by
                have hc := coequalizer.condition (coyoneda.map e.op)
                  (𝟙 (coyoneda.obj (op (d.obj γ.pt))))
                have hα := congr_arg (fun β => coyonedaEquiv (β ≫ α)) hc
                rw [Category.assoc, Category.assoc, ← coyonedaEquiv_naturality] at hα
                simp only at hα
                exact hα⟩
            invFun := fun y => coequalizer.desc (coyonedaEquiv.symm y.1) (by
              apply coyonedaEquiv.injective
              exact (coyonedaEquiv_naturality (coyonedaEquiv.symm y.1) e).symm.trans
                ((congrArg (F.map e) (coyonedaEquiv.apply_symm_apply y.1)).trans
                  (y.2.trans ((coyonedaEquiv.apply_symm_apply y.1).symm.trans
                    (congrArg coyonedaEquiv (Category.id_comp _).symm)))))
            left_inv := fun α => coequalizer.hom_ext (by
              rw [coequalizer.π_desc]
              exact coyonedaEquiv.symm_apply_apply _)
            right_inv := fun y => Subtype.ext (by
              dsimp
              rw [coequalizer.π_desc]
              exact Equiv.apply_symm_apply _ _) }
        have hcomm : (fun α => coyonedaEquiv (colimHom i ≫ α)) =
            (fun y : {y : F.obj (d.obj γ.pt) // F.map e y = y} => F.map (c.ι.app γ.pt) y.1) ∘
              eqvCod := by
          funext α
          change coyonedaEquiv (coyoneda.map (c.ι.app γ.pt).op ≫
            coequalizer.π (coyoneda.map e.op) _ ≫ α) =
            F.map (c.ι.app γ.pt) (coyonedaEquiv (coequalizer.π (coyoneda.map e.op) _ ≫ α))
          exact (coyonedaEquiv_naturality _ _).symm
        exact (coyonedaEquiv.bijective.of_comp_iff' _).1 (by
          change Function.Bijective (fun α => coyonedaEquiv (colimHom i ≫ α))
          rw [hcomm]; exact hbij.comp eqvCod.bijective)
  let eqvLoc : Model S' ≌ W.isLocal.FullSubcategory :=
    CategoryTheory.Equivalence.mk
      { obj := fun M => ⟨M.toFunctor, (hloc_iff M.toFunctor).2 ⟨M.preserves_lim, M.preserves_colim⟩⟩
        map := fun α => ObjectProperty.homMk α
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
      { obj := fun M => ⟨M.1, ((hloc_iff M.1).1 M.2).1, ((hloc_iff M.1).1 M.2).2⟩
        map := fun α => α.hom
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun {X Y} g => by
        change g ≫ 𝟙 _ = 𝟙 _ ≫ g; rw [Category.comp_id, Category.id_comp]))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun {X Y} g => by
        change g ≫ 𝟙 _ = 𝟙 _ ≫ g; rw [Category.comp_id, Category.id_comp]))
  let precomp : PSh ⥤ (S.carrier ⥤ Type u) := (Functor.whiskeringLeft _ _ (Type u)).obj f.toFunctor
  have : precomp.IsRightAdjoint := (f.toFunctor.lanAdjunction (Type u)).isRightAdjoint
  apply Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  let R := Adjunction.ofIsRightAdjoint W.isLocal.ι
  let L_pre : (S.carrier ⥤ Type u) ⥤ (S'.carrier ⥤ Type u) := f.toFunctor.lan
  let adj_pre := f.toFunctor.lanAdjunction (Type u)
  let adj_eqv := eqvLoc.symm.toAdjunction
  let L_loc := W.isLocal.ι.leftAdjoint.obj (L_pre.obj M.toFunctor)
  let Lobj : Model S' := eqvLoc.inverse.obj L_loc
  refine ⟨Lobj, ⟨{
    homEquiv := fun {N} =>
      (adj_eqv.homEquiv L_loc N).trans
        ((R.homEquiv (L_pre.obj M.toFunctor) (eqvLoc.functor.obj N)).trans
          (adj_pre.homEquiv M.toFunctor N.toFunctor))
    homEquiv_comp := fun {N₁ N₂} v u => by
      change (adj_pre.homEquiv _ _) ((R.homEquiv _ _) (adj_eqv.homEquiv _ _ (u ≫ v))) =
        (adj_pre.homEquiv _ _) ((R.homEquiv _ _) (adj_eqv.homEquiv _ _ u)) ≫
          (resFunctor f).map v
      rw [adj_eqv.homEquiv_naturality_right, R.homEquiv_naturality_right]
      exact adj_pre.homEquiv_naturality_right _ _ }⟩⟩

end Q2Suff

end MO38593Proof

/-- Complete verified proof of MathOverflow 38593 (all three questions Q1, Q2, Q3). -/
theorem OMA.solution : type_of% @OMA.S_mo_38593.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J
    let := J.str
    exact ⟨fun ⟨γ⟩ => MO38593Proof.limPreservesAllColimits_of_cone γ,
           MO38593Proof.nonempty_cone_id_of_limPreservesAllColimits⟩
  · intro K
    let := K.str
    exact ⟨fun ⟨γ⟩ => MO38593Proof.colimPreservesAllLimits_of_cocone γ,
           MO38593Proof.nonempty_cocone_id_of_colimPreservesAllLimits⟩
  · intro T
    exact ⟨fun hT => ⟨fun J hJ => MO38593Proof.isAbsLimitShape_of_hasAllRightAdjoints hT hJ,
                      Set.subset_univ _⟩,
           fun hle => MO38593Proof.hasAllRightAdjoints_of_le (fun J hJ => hle.1 hJ)⟩
  · intro T
    exact ⟨fun hT => ⟨Set.subset_univ _,
                      fun K hK => MO38593Proof.isAbsColimitShape_of_hasAllLeftAdjoints hT hK⟩,
           fun hle => MO38593Proof.hasAllLeftAdjoints_of_le (fun K hK => hle.2 hK)⟩
  · intro S hS
    refine ⟨fun ⟨T, hT⟩ => MO38593Proof.hasAllRightAdjoints_of_le (fun J hJ =>
              MO38593Proof.isAbsLimitShape_of_hasAllRightAdjoints (hS T hT)
                (Set.mem_iInter₂.1 hJ T hT)),
            MO38593Proof.hasAllRightAdjoints_of_le (fun J hJ => ?_)⟩
    obtain ⟨T, hT, hJT⟩ := Set.mem_iUnion₂.1 hJ
    exact MO38593Proof.isAbsLimitShape_of_hasAllRightAdjoints (hS T hT) hJT
  · intro S hS
    refine ⟨fun ⟨T, hT⟩ => MO38593Proof.hasAllLeftAdjoints_of_le (fun K hK =>
              MO38593Proof.isAbsColimitShape_of_hasAllLeftAdjoints (hS T hT)
                (Set.mem_iInter₂.1 hK T hT)),
            MO38593Proof.hasAllLeftAdjoints_of_le (fun K hK => ?_)⟩
    obtain ⟨T, hT, hKT⟩ := Set.mem_iUnion₂.1 hK
    exact MO38593Proof.isAbsColimitShape_of_hasAllLeftAdjoints (hS T hT) hKT
  · intro T₁ T₂ hle
    exact ⟨fun h => MO38593Proof.hasAllRightAdjoints_of_le
              (fun J hJ => MO38593Proof.isAbsLimitShape_of_hasAllRightAdjoints h (hle.1 hJ)),
           fun h => MO38593Proof.hasAllLeftAdjoints_of_le
              (fun K hK => MO38593Proof.isAbsColimitShape_of_hasAllLeftAdjoints h (hle.2 hK))⟩
