import OMAStatements.S_mo_445166

/-!
# Proof of MathOverflow 445166: Symmetric monoidal structures on the functor taking presheaves

This file proves `OMA.S_mo_445166.main` constructively from first principles using only
`propext` and `Quot.sound` (zero `Classical.choice`).
-/

namespace OMA.S_mo_445166

universe u

/-! ### Basic extensionality and isomorphism combinators -/

private theorem pshHom_ext {C : SmallCat.{u}} {F G : Psh C} {α β : PshHom F G}
    (h : ∀ (X : C.Obj) (x : F.obj X), α.app X x = β.app X x) : α = β := by
  cases α
  cases β
  congr
  funext X x
  exact h X x

private def pshIsoComp {C : SmallCat.{u}} {F G H : Psh C}
    (e₂ : PshIso G H) (e₁ : PshIso F G) : PshIso F H where
  toHom := PshHom.comp e₂.toHom e₁.toHom
  invHom := PshHom.comp e₁.invHom e₂.invHom
  left_inv := by
    apply pshHom_ext
    intro X x
    have h2 : e₂.invHom.app X (e₂.toHom.app X (e₁.toHom.app X x)) = e₁.toHom.app X x :=
      congrFun (congrFun (congrArg PshHom.app e₂.left_inv) X) (e₁.toHom.app X x)
    have h1 : e₁.invHom.app X (e₁.toHom.app X x) = x :=
      congrFun (congrFun (congrArg PshHom.app e₁.left_inv) X) x
    dsimp [PshHom.comp, PshHom.id]
    rw [h2, h1]
  right_inv := by
    apply pshHom_ext
    intro X x
    have h1 : e₁.toHom.app X (e₁.invHom.app X (e₂.invHom.app X x)) = e₂.invHom.app X x :=
      congrFun (congrFun (congrArg PshHom.app e₁.right_inv) X) (e₂.invHom.app X x)
    have h2 : e₂.toHom.app X (e₂.invHom.app X x) = x :=
      congrFun (congrFun (congrArg PshHom.app e₂.right_inv) X) x
    dsimp [PshHom.comp, PshHom.id]
    rw [h1, h2]

private def pshIsoSymm {C : SmallCat.{u}} {F G : Psh C} (e : PshIso F G) : PshIso G F where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def pshNatIsoComp {C D : SmallCat.{u}} {Φ Ψ Θ : PshFunctor C D}
    (e₂ : PshNatIso Ψ Θ) (e₁ : PshNatIso Φ Ψ) : PshNatIso Φ Θ where
  app F := pshIsoComp (e₂.app F) (e₁.app F)
  naturality {F G} α := by
    apply pshHom_ext
    intro X x
    have h1 := congrFun (congrFun (congrArg PshHom.app (e₁.naturality α)) X) x
    have h2 := congrFun (congrFun (congrArg PshHom.app (e₂.naturality α)) X) ((e₁.app F).toHom.app X x)
    dsimp [PshHom.comp, pshIsoComp] at h1 h2 ⊢
    rw [h1, h2]

private def pshNatIsoSymm {C D : SmallCat.{u}} {Φ Ψ : PshFunctor C D}
    (e : PshNatIso Φ Ψ) : PshNatIso Ψ Φ where
  app F := pshIsoSymm (e.app F)
  naturality {F G} α := by
    apply pshHom_ext
    intro X x
    have hnat := congrFun (congrFun (congrArg PshHom.app (e.naturality α)) X)
      ((e.app F).invHom.app X x)
    have hRF := congrFun (congrFun (congrArg PshHom.app (e.app F).right_inv) X) x
    have hLG := congrFun (congrFun (congrArg PshHom.app (e.app G).left_inv) X)
      ((Φ.map α).app X ((e.app F).invHom.app X x))
    dsimp [PshHom.comp, PshHom.id, pshIsoSymm] at hnat hRF hLG ⊢
    rw [hRF] at hnat
    rw [← hnat, hLG]

/-! ### Part 1: Triple adjunction `f_! ⊣ f^* ⊣ f_*` and functoriality -/

private def pshAdjunction_lan_pullback {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshLan f) (pshPullback f) where
  homEquivTo {F G} α :=
    { app := fun c x => α.app (f.obj c) (Quot.mk (LanRel f F (f.obj c)) ⟨c, (D.id (f.obj c), x)⟩)
      naturality := fun {c₁ c₂} u x => by
        have hq : Quot.mk (LanRel f F (f.obj c₁)) ⟨c₁, (D.id (f.obj c₁), F.map u x)⟩ =
            ((pshLan f).obj F).map (f.map u)
              (Quot.mk (LanRel f F (f.obj c₂)) ⟨c₂, (D.id (f.obj c₂), x)⟩) := by
          have h1 : Quot.mk (LanRel f F (f.obj c₁)) ⟨c₁, (D.id (f.obj c₁), F.map u x)⟩ =
              Quot.mk (LanRel f F (f.obj c₁)) ⟨c₂, (D.comp (f.map u) (D.id (f.obj c₁)), x)⟩ :=
            Quot.sound (LanRel.step u (D.id (f.obj c₁)) x)
          rw [h1, D.comp_id]
          change Quot.mk (LanRel f F (f.obj c₁)) ⟨c₂, (f.map u, x)⟩ =
            Quot.mk (LanRel f F (f.obj c₁)) ⟨c₂, (D.comp (D.id (f.obj c₂)) (f.map u), x)⟩
          rw [D.id_comp]
        exact (congrArg (α.app (f.obj c₁)) hq).trans
          (α.naturality (f.map u) (Quot.mk (LanRel f F (f.obj c₂)) ⟨c₂, (D.id (f.obj c₂), x)⟩)) }
  homEquivInv {F G} β :=
    { app := fun d =>
        Quot.lift (fun r => G.map r.2.1 (β.app r.1 r.2.2))
          (by
            intro a b hab
            cases hab with
            | step u h x =>
              have hnat := β.naturality u x
              dsimp [pshPullback] at hnat
              rw [hnat, ← G.map_comp])
      naturality := fun {d₁ d₂} w q => by
        induction q using Quot.ind with
        | _ r =>
          change G.map (D.comp r.2.1 w) (β.app r.1 r.2.2) =
            G.map w (G.map r.2.1 (β.app r.1 r.2.2))
          exact G.map_comp r.2.1 w (β.app r.1 r.2.2) }
  left_inv {F G} α := by
    apply pshHom_ext
    intro d q
    induction q using Quot.ind with
    | _ r =>
      cases r with
      | mk c p =>
        cases p with
        | mk h x =>
          change G.map h (α.app (f.obj c)
            (Quot.mk (LanRel f F (f.obj c)) ⟨c, (D.id (f.obj c), x)⟩)) =
            α.app d (Quot.mk (LanRel f F d) ⟨c, (h, x)⟩)
          refine (α.naturality h
            (Quot.mk (LanRel f F (f.obj c)) ⟨c, (D.id (f.obj c), x)⟩)).symm.trans ?_
          change α.app d (Quot.mk (LanRel f F d) ⟨c, (D.comp (D.id (f.obj c)) h, x)⟩) =
            α.app d (Quot.mk (LanRel f F d) ⟨c, (h, x)⟩)
          rw [D.id_comp]
  right_inv {F G} β := by
    apply pshHom_ext
    intro c x
    exact G.map_id (f.obj c) (β.app c x)
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def pshAdjunction_pullback_ran {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshPullback f) (pshRan f) where
  homEquivTo {G F} α :=
    { app := fun d y =>
        { app := fun c h => α.app c (G.map h y)
          naturality := fun {c₁ c₂} u h => by
            exact (congrArg (α.app c₁) (G.map_comp h (f.map u) y)).trans
              (α.naturality u (G.map h y)) }
      naturality := fun {d₁ d₂} w y => by
        apply pshHom_ext
        intro c h
        dsimp [pshRan, PshHom.comp, pshPullback, yonedaMap]
        exact congrArg (α.app c) (G.map_comp w h y).symm }
  homEquivInv {G F} β :=
    { app := fun c y => (β.app (f.obj c) y).app c (D.id (f.obj c))
      naturality := fun {c₁ c₂} u y => by
        have hnat1 := congrFun (congrFun (congrArg PshHom.app (β.naturality (f.map u) y)) c₁)
          (D.id (f.obj c₁))
        have hnat2 := (β.app (f.obj c₂) y).naturality u (D.id (f.obj c₂))
        dsimp [pshRan, PshHom.comp, pshPullback, yonedaMap, yoneda] at hnat1 hnat2 ⊢
        rw [hnat1, D.comp_id, ← D.id_comp (f.map u), ← hnat2] }
  left_inv {G F} α := by
    apply pshHom_ext
    intro c y
    exact congrArg (α.app c) (G.map_id (f.obj c) y)
  right_inv {G F} β := by
    apply pshHom_ext
    intro d y
    apply pshHom_ext
    intro c h
    have hnat := congrFun (congrFun (congrArg PshHom.app (β.naturality h y)) c) (D.id (f.obj c))
    dsimp [pshRan, PshHom.comp, pshPullback, yonedaMap] at hnat ⊢
    exact hnat.trans (congrArg ((β.app d y).app c) (D.comp_id h))
  naturality_left {G₁ G₂ F} u α := by
    apply pshHom_ext
    intro d y
    apply pshHom_ext
    intro c h
    dsimp [PshHom.comp, pshPullback]
    rw [u.naturality h y]
  naturality_right _ _ := rfl

private def pshAdjunction_id (C : SmallCat.{u}) :
    PshAdjunction (PshFunctor.id C) (PshFunctor.id C) where
  homEquivTo α := α
  homEquivInv β := β
  left_inv _ := rfl
  right_inv _ := rfl
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def pshAdjunction_comp {C D E : SmallCat.{u}}
    {L₁ : PshFunctor C D} {R₁ : PshFunctor D C}
    {L₂ : PshFunctor D E} {R₂ : PshFunctor E D}
    (adj₂ : PshAdjunction L₂ R₂) (adj₁ : PshAdjunction L₁ R₁) :
    PshAdjunction (PshFunctor.comp L₂ L₁) (PshFunctor.comp R₁ R₂) where
  homEquivTo α := adj₁.homEquivTo (adj₂.homEquivTo α)
  homEquivInv β := adj₂.homEquivInv (adj₁.homEquivInv β)
  left_inv α := by
    change adj₂.homEquivInv (adj₁.homEquivInv (adj₁.homEquivTo (adj₂.homEquivTo α))) = α
    rw [adj₁.left_inv]
    exact adj₂.left_inv α
  right_inv β := by
    change adj₁.homEquivTo (adj₂.homEquivTo (adj₂.homEquivInv (adj₁.homEquivInv β))) = β
    rw [adj₂.right_inv]
    exact adj₁.right_inv β
  naturality_left u α := by
    exact (congrArg adj₁.homEquivTo (adj₂.naturality_left (L₁.map u) α)).trans
      (adj₁.naturality_left u (adj₂.homEquivTo α))
  naturality_right v α := by
    change adj₁.homEquivTo (adj₂.homEquivTo (PshHom.comp v α)) =
      PshHom.comp (R₁.map (R₂.map v)) (adj₁.homEquivTo (adj₂.homEquivTo α))
    rw [adj₂.naturality_right v α]
    exact adj₁.naturality_right (R₂.map v) (adj₂.homEquivTo α)

private def pshAdjunction_transportRight {C D : SmallCat.{u}}
    {L : PshFunctor C D} {R₁ R₂ : PshFunctor D C}
    (adj : PshAdjunction L R₁) (e : PshNatIso R₁ R₂) :
    PshAdjunction L R₂ where
  homEquivTo {F G} α := PshHom.comp (e.app G).toHom (adj.homEquivTo α)
  homEquivInv {F G} β := adj.homEquivInv (PshHom.comp (e.app G).invHom β)
  left_inv {F G} α := by
    have h : PshHom.comp (e.app G).invHom (PshHom.comp (e.app G).toHom (adj.homEquivTo α)) =
        adj.homEquivTo α := by
      apply pshHom_ext
      intro X x
      have hL := congrFun (congrFun (congrArg PshHom.app (e.app G).left_inv) X)
        ((adj.homEquivTo α).app X x)
      exact hL
    rw [h, adj.left_inv]
  right_inv {F G} β := by
    rw [adj.right_inv]
    apply pshHom_ext
    intro X x
    exact congrFun (congrFun (congrArg PshHom.app (e.app G).right_inv) X) (β.app X x)
  naturality_left u α := by
    rw [adj.naturality_left]
    rfl
  naturality_right {F G₁ G₂} v α := by
    rw [adj.naturality_right]
    apply pshHom_ext
    intro X x
    have hnat := congrFun (congrFun (congrArg PshHom.app (e.naturality v)) X)
      ((adj.homEquivTo α).app X x)
    exact hnat

private def uniqueLeftAdjoint {C D : SmallCat.{u}}
    {L₁ L₂ : PshFunctor C D} {R : PshFunctor D C}
    (adj₁ : PshAdjunction L₁ R) (adj₂ : PshAdjunction L₂ R) :
    PshNatIso L₁ L₂ where
  app F :=
    { toHom := adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F)))
      invHom := adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F)))
      left_inv := by
        have h1 : adj₁.homEquivTo
            (PshHom.comp (adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))))
              (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))))) =
            adj₁.homEquivTo (PshHom.id (L₁.obj F)) := by
          rw [adj₁.naturality_right, adj₁.right_inv]
          have h2 : PshHom.comp (R.map (adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F)))))
              (adj₂.homEquivTo (PshHom.id (L₂.obj F))) =
              adj₂.homEquivTo (PshHom.comp (adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))))
                (PshHom.id (L₂.obj F))) :=
            (adj₂.naturality_right _ _).symm
          rw [h2]
          have hid : PshHom.comp (adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))))
              (PshHom.id (L₂.obj F)) =
              adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))) := rfl
          rw [hid, adj₂.right_inv]
        have h3 := congrArg adj₁.homEquivInv h1
        rw [adj₁.left_inv, adj₁.left_inv] at h3
        exact h3
      right_inv := by
        have h1 : adj₂.homEquivTo
            (PshHom.comp (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))))
              (adj₂.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))))) =
            adj₂.homEquivTo (PshHom.id (L₂.obj F)) := by
          rw [adj₂.naturality_right, adj₂.right_inv]
          have h2 : PshHom.comp (R.map (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F)))))
              (adj₁.homEquivTo (PshHom.id (L₁.obj F))) =
              adj₁.homEquivTo (PshHom.comp (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))))
                (PshHom.id (L₁.obj F))) :=
            (adj₁.naturality_right _ _).symm
          rw [h2]
          have hid : PshHom.comp (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))))
              (PshHom.id (L₁.obj F)) =
              adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))) := rfl
          rw [hid, adj₁.right_inv]
        have h3 := congrArg adj₂.homEquivInv h1
        rw [adj₂.left_inv, adj₂.left_inv] at h3
        exact h3 }
  naturality {F G} α := by
    have h1 : adj₁.homEquivTo
        (PshHom.comp (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj G)))) (L₁.map α)) =
        adj₁.homEquivTo
        (PshHom.comp (L₂.map α) (adj₁.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))))) := by
      rw [adj₁.naturality_left, adj₁.right_inv, adj₁.naturality_right, adj₁.right_inv]
      have hL : PshHom.comp (adj₂.homEquivTo (PshHom.id (L₂.obj G))) α =
          adj₂.homEquivTo (PshHom.comp (PshHom.id (L₂.obj G)) (L₂.map α)) :=
        (adj₂.naturality_left α _).symm
      have hR : PshHom.comp (R.map (L₂.map α)) (adj₂.homEquivTo (PshHom.id (L₂.obj F))) =
          adj₂.homEquivTo (PshHom.comp (L₂.map α) (PshHom.id (L₂.obj F))) :=
        (adj₂.naturality_right (L₂.map α) _).symm
      rw [hL, hR]
      rfl
    have h2 := congrArg adj₁.homEquivInv h1
    rw [adj₁.left_inv, adj₁.left_inv] at h2
    exact h2

private def uniqueRightAdjoint {C D : SmallCat.{u}}
    {L : PshFunctor C D} {R₁ R₂ : PshFunctor D C}
    (adj₁ : PshAdjunction L R₁) (adj₂ : PshAdjunction L R₂) :
    PshNatIso R₁ R₂ where
  app G :=
    { toHom := adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G)))
      invHom := adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G)))
      left_inv := by
        have h1 : adj₁.homEquivInv
            (PshHom.comp (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G))))
              (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G))))) =
            adj₁.homEquivInv (PshHom.id (R₁.obj G)) := by
          have h2 : PshHom.comp (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G))))
              (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G)))) =
              adj₁.homEquivTo (PshHom.comp (adj₂.homEquivInv (PshHom.id (R₂.obj G)))
                (L.map (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G)))))) :=
            (adj₁.naturality_left _ _).symm
          rw [h2, adj₁.left_inv]
          have h3 : adj₂.homEquivTo
              (PshHom.comp (adj₂.homEquivInv (PshHom.id (R₂.obj G)))
                (L.map (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G)))))) =
              adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G))) := by
            rw [adj₂.naturality_left, adj₂.right_inv]
            rfl
          have h4 := congrArg adj₂.homEquivInv h3
          rw [adj₂.left_inv, adj₂.left_inv] at h4
          exact h4
        have h5 := congrArg adj₁.homEquivTo h1
        rw [adj₁.right_inv, adj₁.right_inv] at h5
        exact h5
      right_inv := by
        have h1 : adj₂.homEquivInv
            (PshHom.comp (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G))))
              (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G))))) =
            adj₂.homEquivInv (PshHom.id (R₂.obj G)) := by
          have h2 : PshHom.comp (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G))))
              (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G)))) =
              adj₂.homEquivTo (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G)))
                (L.map (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G)))))) :=
            (adj₂.naturality_left _ _).symm
          rw [h2, adj₂.left_inv]
          have h3 : adj₁.homEquivTo
              (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G)))
                (L.map (adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G)))))) =
              adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G))) := by
            rw [adj₁.naturality_left, adj₁.right_inv]
            rfl
          have h4 := congrArg adj₁.homEquivInv h3
          rw [adj₁.left_inv, adj₁.left_inv] at h4
          exact h4
        have h5 := congrArg adj₂.homEquivTo h1
        rw [adj₂.right_inv, adj₂.right_inv] at h5
        exact h5 }
  naturality {G₁ G₂} β := by
    have hL : PshHom.comp (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G₂)))) (R₁.map β) =
        adj₂.homEquivTo (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G₂))) (L.map (R₁.map β))) :=
      (adj₂.naturality_left (R₁.map β) _).symm
    have hR : PshHom.comp (R₂.map β) (adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G₁)))) =
        adj₂.homEquivTo (PshHom.comp β (adj₁.homEquivInv (PshHom.id (R₁.obj G₁)))) :=
      (adj₂.naturality_right β _).symm
    rw [hL, hR]
    apply congrArg adj₂.homEquivTo
    have hEq : adj₁.homEquivTo
        (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G₂))) (L.map (R₁.map β))) =
        adj₁.homEquivTo (PshHom.comp β (adj₁.homEquivInv (PshHom.id (R₁.obj G₁)))) := by
      rw [adj₁.naturality_left, adj₁.right_inv, adj₁.naturality_right, adj₁.right_inv]
      rfl
    have hEq2 := congrArg adj₁.homEquivInv hEq
    rw [adj₁.left_inv, adj₁.left_inv] at hEq2
    exact hEq2

/-! ### Part 2: Universal property of `Psh (C × D) ≃ Psh C ⊗ Psh D` in `Pr^L` -/

private abbrev LanYRaw {C E : SmallCat.{u}} (B : CatToPshFunctor C E) (F : Psh C) (e : E.Obj) :
    Type u :=
  Σ c : C.Obj, F.obj c × (B.obj c).obj e

private inductive LanYRel {C E : SmallCat.{u}} (B : CatToPshFunctor C E) (F : Psh C) (e : E.Obj) :
    LanYRaw B F e → LanYRaw B F e → Prop where
  | step : ∀ {c₁ c₂ : C.Obj} (u : C.Hom c₁ c₂) (x : F.obj c₂) (y : (B.obj c₁).obj e),
      LanYRel B F e ⟨c₁, (F.map u x, y)⟩ ⟨c₂, (x, (B.map u).app e y)⟩

private def lanYoneda {C E : SmallCat.{u}} (B : CatToPshFunctor C E) : PshFunctor C E where
  obj F :=
    { obj := fun e => Quot (LanYRel B F e)
      map := fun {e₁ e₂} w =>
        Quot.lift (fun r => Quot.mk (LanYRel B F e₁) ⟨r.1, (r.2.1, (B.obj r.1).map w r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step u x y =>
              rw [← (B.map u).naturality w y]
              exact Quot.sound (LanYRel.step u x ((B.obj _).map w y)))
      map_id := fun e q => by
        induction q using Quot.ind with
        | _ r =>
          cases r with
          | mk c p =>
            cases p with
            | mk x y =>
              change Quot.mk (LanYRel B F e) ⟨c, (x, (B.obj c).map (E.id e) y)⟩ =
                Quot.mk (LanYRel B F e) ⟨c, (x, y)⟩
              rw [(B.obj c).map_id]
      map_comp := fun g₁ g₂ q => by
        induction q using Quot.ind with
        | _ r =>
          cases r with
          | mk c p =>
            cases p with
            | mk x y =>
              change Quot.mk (LanYRel B F _) ⟨c, (x, (B.obj c).map (E.comp g₁ g₂) y)⟩ =
                Quot.mk (LanYRel B F _) ⟨c, (x, (B.obj c).map g₂ ((B.obj c).map g₁ y))⟩
              rw [(B.obj c).map_comp] }
  map {F G} α :=
    { app := fun e =>
        Quot.lift (fun r => Quot.mk (LanYRel B G e) ⟨r.1, (α.app r.1 r.2.1, r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step u x y =>
              rw [α.naturality u x]
              exact Quot.sound (LanYRel.step u (α.app _ x) y))
      naturality := fun _ q => by
        induction q using Quot.ind with
        | _ r => rfl }
  map_id F := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl
  map_comp β α := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl

private def nerveYoneda {C E : SmallCat.{u}} (B : CatToPshFunctor C E) : PshFunctor E C where
  obj X :=
    { obj := fun c => PshHom (B.obj c) X
      map := fun u η => PshHom.comp η (B.map u)
      map_id := fun c η => by
        rw [B.map_id]
        rfl
      map_comp := fun g f η => by
        rw [B.map_comp]
        rfl }
  map α :=
    { app := fun _ η => PshHom.comp α η
      naturality := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def lanYoneda_adj {C E : SmallCat.{u}} (B : CatToPshFunctor C E) :
    PshAdjunction (lanYoneda B) (nerveYoneda B) where
  homEquivTo {F X} α :=
    { app := fun c x =>
        { app := fun e y => α.app e (Quot.mk (LanYRel B F e) ⟨c, (x, y)⟩)
          naturality := fun w y =>
            α.naturality w (Quot.mk (LanYRel B F _) ⟨c, (x, y)⟩) }
      naturality := fun u x => by
        apply pshHom_ext
        intro e y
        dsimp [nerveYoneda, PshHom.comp]
        exact congrArg (α.app e) (Quot.sound (LanYRel.step u x y)) }
  homEquivInv {F X} β :=
    { app := fun e =>
        Quot.lift (fun r => (β.app r.1 r.2.1).app e r.2.2)
          (by
            intro a b hab
            cases hab with
            | step u x y =>
              have hnat := congrFun (congrFun (congrArg PshHom.app (β.naturality u x)) e) y
              exact hnat)
      naturality := fun w q => by
        induction q using Quot.ind with
        | _ r => exact (β.app r.1 r.2.1).naturality w r.2.2 }
  left_inv α := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl
  right_inv β := by
    apply pshHom_ext
    intro c x
    apply pshHom_ext
    intro e y
    rfl
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def lanYoneda_evalIso {C D E : SmallCat.{u}} (B : CatToPshFunctor (ProdCat C D) E)
    (p : (ProdCat C D).Obj) :
    PshIso ((lanYoneda B).obj (extProd (yoneda C p.1) (yoneda D p.2))) (B.obj p) where
  toHom :=
    { app := fun e =>
        Quot.lift (fun r => (B.map r.2.1).app e r.2.2)
          (by
            intro a b hab
            cases hab with
            | step u h y =>
              change (B.map (C.comp h.1 u.1, D.comp h.2 u.2)).app e y =
                (B.map h).app e ((B.map u).app e y)
              have hc := B.map_comp h u
              exact congrFun (congrFun (congrArg PshHom.app hc) e) y)
      naturality := fun w q => by
        induction q using Quot.ind with
        | _ r => exact (B.map r.2.1).naturality w r.2.2 }
  invHom :=
    { app := fun e y =>
        Quot.mk (LanYRel B (extProd (yoneda C p.1) (yoneda D p.2)) e)
          ⟨p, ((C.id p.1, D.id p.2), y)⟩
      naturality := fun _ _ => rfl }
  left_inv := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r =>
      cases r with
      | mk q' pr =>
        cases pr with
        | mk h y =>
          change Quot.mk (LanYRel B (extProd (yoneda C p.1) (yoneda D p.2)) e)
            ⟨p, ((C.id p.1, D.id p.2), (B.map h).app e y)⟩ =
            Quot.mk (LanYRel B (extProd (yoneda C p.1) (yoneda D p.2)) e) ⟨q', (h, y)⟩
          have hstep := Quot.sound (LanYRel.step (B := B)
            (F := extProd (yoneda C p.1) (yoneda D p.2)) (e := e)
            h (C.id p.1, D.id p.2) y)
          have hid : (extProd (yoneda C p.1) (yoneda D p.2)).map h (C.id p.1, D.id p.2) = h :=
            Prod.ext (C.id_comp h.1) (D.id_comp h.2)
          rw [hid] at hstep
          exact hstep.symm
  right_inv := by
    apply pshHom_ext
    intro e y
    change (B.map ((ProdCat C D).id p)).app e y = y
    rw [B.map_id]
    rfl

private def nerveOfRestrictIso {C D E : SmallCat.{u}} (M : PrLMor (ProdCat C D) E) :
    PshNatIso (nerveYoneda (restrictExtYoneda M.leftFun)) M.rightAdj where
  app X :=
    { toHom :=
        { app := fun p η => (M.adj.homEquivTo η).app p (C.id p.1, D.id p.2)
          naturality := fun {p₁ p₂} m η => by
            have h1 := congrFun (congrFun (congrArg PshHom.app
              (M.adj.naturality_left (extProdMap (yonedaMap m.1) (yonedaMap m.2)) η)) p₁)
              (C.id p₁.1, D.id p₁.2)
            have h2 := (M.adj.homEquivTo η).naturality m (C.id p₂.1, D.id p₂.2)
            dsimp [nerveYoneda, restrictExtYoneda, PshHom.comp, extProdMap, yonedaMap,
              extProd, yoneda] at h1 h2 ⊢
            rw [h1, C.comp_id, D.comp_id, ← C.id_comp m.1, ← D.id_comp m.2]
            exact h2 }
      invHom :=
        { app := fun p x =>
            M.adj.homEquivInv
              { app := fun q h => (M.rightAdj.obj X).map h x
                naturality := fun m h => by
                  dsimp [extProd, yoneda]
                  exact (M.rightAdj.obj X).map_comp h m x }
          naturality := fun {p₁ p₂} m x => by
            apply pshHom_ext
            intro e y
            have h1 : PshHom.comp
                (M.adj.homEquivInv
                  { app := fun q h => (M.rightAdj.obj X).map h x
                    naturality := fun u h => (M.rightAdj.obj X).map_comp h u x })
                (M.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) =
                M.adj.homEquivInv
                  { app := fun q h => (M.rightAdj.obj X).map h ((M.rightAdj.obj X).map m x)
                    naturality := fun u h => (M.rightAdj.obj X).map_comp h u _ } := by
              have hto : M.adj.homEquivTo
                  (PshHom.comp
                    (M.adj.homEquivInv
                      { app := fun q h => (M.rightAdj.obj X).map h x
                        naturality := fun u h => (M.rightAdj.obj X).map_comp h u x })
                    (M.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2)))) =
                  { app := fun q h => (M.rightAdj.obj X).map h ((M.rightAdj.obj X).map m x)
                    naturality := fun u h => (M.rightAdj.obj X).map_comp h u _ } := by
                rw [M.adj.naturality_left, M.adj.right_inv]
                apply pshHom_ext
                intro q h
                dsimp [PshHom.comp, extProdMap, yonedaMap]
                exact (M.rightAdj.obj X).map_comp m h x
              have hinv := congrArg M.adj.homEquivInv hto
              rw [M.adj.left_inv] at hinv
              exact hinv
            exact (congrFun (congrFun (congrArg PshHom.app h1) e) y).symm }
      left_inv := by
        apply pshHom_ext
        intro p η
        have hto : M.adj.homEquivTo
            (M.adj.homEquivInv
              { app := fun q h => (M.rightAdj.obj X).map h ((M.adj.homEquivTo η).app p (C.id p.1, D.id p.2))
                naturality := fun u h => (M.rightAdj.obj X).map_comp h u _ }) =
            M.adj.homEquivTo η := by
          rw [M.adj.right_inv]
          apply pshHom_ext
          intro q h
          have hnat := (M.adj.homEquivTo η).naturality h (C.id p.1, D.id p.2)
          dsimp [extProd, yoneda] at hnat ⊢
          rw [← hnat]
          exact congrArg ((M.adj.homEquivTo η).app q) (Prod.ext (C.id_comp h.1) (D.id_comp h.2))
        have hinv := congrArg M.adj.homEquivInv hto
        exact (M.adj.left_inv _).symm.trans (hinv.trans (M.adj.left_inv η))
      right_inv := by
        apply pshHom_ext
        intro p x
        dsimp [PshHom.comp, PshHom.id]
        rw [M.adj.right_inv]
        exact (M.rightAdj.obj X).map_id p x }
  naturality {X Y} α := by
    apply pshHom_ext
    intro p η
    dsimp [PshHom.comp, nerveYoneda]
    have hnat := M.adj.naturality_right α η
    exact congrFun (congrFun (congrArg PshHom.app hnat) p) (C.id p.1, D.id p.2)

private def nerveIsoOfNatIso {C D E : SmallCat.{u}}
    {B₁ B₂ : CatToPshFunctor (ProdCat C D) E}
    (e : ∀ p : (ProdCat C D).Obj, PshIso (B₁.obj p) (B₂.obj p))
    (hnat : ∀ {p q : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p q),
      PshHom.comp (e q).toHom (B₁.map m) = PshHom.comp (B₂.map m) (e p).toHom) :
    PshNatIso (nerveYoneda B₁) (nerveYoneda B₂) where
  app X :=
    { toHom :=
        { app := fun p η => PshHom.comp η (e p).invHom
          naturality := fun {p q} m η => by
            apply pshHom_ext
            intro x y
            have hm := congrFun (congrFun (congrArg PshHom.app (hnat m)) x)
              ((e p).invHom.app x y)
            have hRp := congrFun (congrFun (congrArg PshHom.app (e p).right_inv) x) y
            have hLq := congrFun (congrFun (congrArg PshHom.app (e q).left_inv) x)
              ((B₁.map m).app x ((e p).invHom.app x y))
            dsimp [nerveYoneda, PshHom.comp, PshHom.id] at hm hRp hLq ⊢
            rw [hRp] at hm
            rw [← hm, hLq] }
      invHom :=
        { app := fun p η => PshHom.comp η (e p).toHom
          naturality := fun {p q} m η => by
            apply pshHom_ext
            intro x y
            have hm := congrFun (congrFun (congrArg PshHom.app (hnat m)) x) y
            dsimp [nerveYoneda, PshHom.comp] at hm ⊢
            rw [hm] }
      left_inv := by
        apply pshHom_ext
        intro p η
        apply pshHom_ext
        intro x y
        have hL := congrFun (congrFun (congrArg PshHom.app (e p).left_inv) x) y
        dsimp [PshHom.comp, PshHom.id] at hL ⊢
        rw [hL]
      right_inv := by
        apply pshHom_ext
        intro p η
        apply pshHom_ext
        intro x y
        have hR := congrFun (congrFun (congrArg PshHom.app (e p).right_inv) x) y
        dsimp [PshHom.comp, PshHom.id] at hR ⊢
        rw [hR] }
  naturality _ := rfl

private theorem pshTensorUniversal_proof (C D E : SmallCat.{u}) : PshTensorUniversal C D E := by
  constructor
  · intro B
    refine ⟨⟨lanYoneda B, nerveYoneda B, lanYoneda_adj B⟩, lanYoneda_evalIso B, ?_⟩
    intro p q m
    apply pshHom_ext
    intro e z
    induction z using Quot.ind with
    | _ r =>
      cases r with
      | mk s pr =>
        cases pr with
        | mk h y =>
          change (B.map (C.comp m.1 h.1, D.comp m.2 h.2)).app e y =
            (B.map m).app e ((B.map h).app e y)
          exact congrFun (congrFun (congrArg PshHom.app (B.map_comp m h)) e) y
  · intro M₁ M₂ _ h
    rcases h with ⟨e, hnat⟩
    have hR : PshNatIso M₁.rightAdj M₂.rightAdj :=
      pshNatIsoComp (nerveOfRestrictIso M₂)
        (pshNatIsoComp (nerveIsoOfNatIso e hnat) (pshNatIsoSymm (nerveOfRestrictIso M₁)))
    have adj₁' : PshAdjunction M₁.leftFun M₂.rightAdj :=
      pshAdjunction_transportRight M₁.adj hR
    exact ⟨uniqueLeftAdjoint adj₁' M₂.adj⟩

/-! ### Part 4: Strong symmetric monoidal structure on `P_(!) : Cat → Pr^L` -/

private def lanProdIso {C C' D D' : SmallCat.{u}}
    (f : CatFunctor C C') (g : CatFunctor D D') (F : Psh C) (G : Psh D) :
    PshIso ((pshLan (CatFunctor.prod f g)).obj (extProd F G))
      (extProd ((pshLan f).obj F) ((pshLan g).obj G)) where
  toHom :=
    { app := fun p =>
        Quot.lift
          (fun r =>
            (Quot.mk (LanRel f F p.1) ⟨r.1.1, (r.2.1.1, r.2.2.1)⟩,
             Quot.mk (LanRel g G p.2) ⟨r.1.2, (r.2.1.2, r.2.2.2)⟩))
          (by
            intro a b hab
            cases hab with
            | step u h xy =>
              exact Prod.ext
                (Quot.sound (LanRel.step u.1 h.1 xy.1))
                (Quot.sound (LanRel.step u.2 h.2 xy.2)))
      naturality := fun _ q => by
        induction q using Quot.ind with
        | _ r => rfl }
  invHom :=
    { app := fun p pr =>
        Quot.lift
          (fun r₁ =>
            Quot.lift
              (fun r₂ =>
                Quot.mk (LanRel (CatFunctor.prod f g) (extProd F G) p)
                  ⟨(r₁.1, r₂.1), ((r₁.2.1, r₂.2.1), (r₁.2.2, r₂.2.2))⟩)
              (by
                intro a₂ b₂ h₂
                cases h₂ with
                | @step d₁ d₂ v h₂ y =>
                  have hstep := Quot.sound (LanRel.step
                    (f := CatFunctor.prod f g) (F := extProd F G) (d := p)
                    (c₁ := (r₁.1, d₁)) (c₂ := (r₁.1, d₂))
                    (C.id r₁.1, v) (r₁.2.1, h₂) (r₁.2.2, y))
                  dsimp [extProd, CatFunctor.prod, ProdCat] at hstep ⊢
                  rw [F.map_id, f.map_id, C'.id_comp] at hstep
                  exact hstep)
              pr.2)
          (by
            intro a₁ b₁ h₁
            cases h₁ with
            | @step c₁ c₂ u h₁ x =>
              induction pr.2 using Quot.ind with
              | _ r₂ =>
                have hstep := Quot.sound (LanRel.step
                  (f := CatFunctor.prod f g) (F := extProd F G) (d := p)
                  (c₁ := (c₁, r₂.1)) (c₂ := (c₂, r₂.1))
                  (u, D.id r₂.1) (h₁, r₂.2.1) (x, r₂.2.2))
                dsimp [extProd, CatFunctor.prod, ProdCat] at hstep ⊢
                rw [G.map_id, g.map_id, D'.id_comp] at hstep
                exact hstep)
          pr.1
      naturality := fun w pr => by
        cases pr with
        | mk q₁ q₂ =>
          induction q₁ using Quot.ind with
          | _ r₁ =>
            induction q₂ using Quot.ind with
            | _ r₂ => rfl }
  left_inv := by
    apply pshHom_ext
    intro p q
    induction q using Quot.ind with
    | _ r =>
      cases r with
      | mk cd pr =>
        cases cd
        cases pr with
        | mk h xy =>
          cases h
          cases xy
          rfl
  right_inv := by
    apply pshHom_ext
    intro p pr
    cases pr with
    | mk q₁ q₂ =>
      induction q₁ using Quot.ind with
      | _ r₁ =>
        induction q₂ using Quot.ind with
        | _ r₂ =>
          cases r₁ with
          | mk c p₁ =>
            cases p₁
            cases r₂ with
            | mk d p₂ =>
              cases p₂
              rfl

private def lanLeftUnitorIso {C : SmallCat.{u}} (F : Psh C) :
    PshIso ((pshLan (prodLeftUnitor C)).obj (extProd (yoneda UnitCat.{u} PUnit.unit) F)) F where
  toHom :=
    { app := fun c =>
        Quot.lift (fun r => F.map r.2.1 r.2.2.2)
          (by
            intro a b hab
            cases hab with
            | step u h xy =>
              dsimp [extProd, prodLeftUnitor] at *
              exact (F.map_comp u.2 h xy.2).symm)
      naturality := fun w q => by
        induction q using Quot.ind with
        | _ r => exact F.map_comp r.2.1 w r.2.2.2 }
  invHom :=
    { app := fun c x =>
        Quot.mk (LanRel (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) c)
          ⟨(PUnit.unit, c), (C.id c, (PUnit.unit, x))⟩
      naturality := fun {c₁ c₂} w x => by
        have hstep := Quot.sound (LanRel.step
          (f := prodLeftUnitor C) (F := extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := c₁)
          (c₁ := (PUnit.unit, c₁)) (c₂ := (PUnit.unit, c₂))
          (PUnit.unit, w) (C.id c₁) (PUnit.unit, x))
        have hEq : C.comp w (C.id c₁) = C.comp (C.id c₂) w :=
          (C.comp_id w).trans (C.id_comp w).symm
        exact hstep.trans (congrArg
          (fun k : C.Hom c₁ c₂ =>
            Quot.mk (LanRel (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) c₁)
              ⟨(PUnit.unit, c₂), (k, (PUnit.unit, x))⟩) hEq) }
  left_inv := by
    apply pshHom_ext
    intro c q
    induction q using Quot.ind with
    | _ r =>
      cases r with
      | mk uc pr =>
        cases uc with
        | mk u c' =>
          cases u
          cases pr with
          | mk h ux =>
            cases ux with
            | mk u' x =>
              cases u'
              have hstep := Quot.sound (LanRel.step
                (f := prodLeftUnitor C) (F := extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := c)
                (c₁ := (PUnit.unit, c)) (c₂ := (PUnit.unit, c'))
                (PUnit.unit, h) (C.id c) (PUnit.unit, x))
              exact hstep.trans (congrArg
                (fun k : C.Hom c c' =>
                  Quot.mk (LanRel (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) c)
                    ⟨(PUnit.unit, c'), (k, (PUnit.unit, x))⟩) (C.comp_id h))
  right_inv := by
    apply pshHom_ext
    intro c x
    exact F.map_id c x

private def lanSwapIso {C D : SmallCat.{u}} (F : Psh C) (G : Psh D) :
    PshIso ((pshLan (prodSwap C D)).obj (extProd F G)) (extProd G F) where
  toHom :=
    { app := fun p =>
        Quot.lift (fun r => (G.map r.2.1.1 r.2.2.2, F.map r.2.1.2 r.2.2.1))
          (by
            intro a b hab
            cases hab with
            | step u h xy =>
              dsimp [extProd, prodSwap] at *
              exact Prod.ext (G.map_comp u.2 h.1 xy.2).symm (F.map_comp u.1 h.2 xy.1).symm)
      naturality := fun w q => by
        induction q using Quot.ind with
        | _ r =>
          exact Prod.ext (G.map_comp r.2.1.1 w.1 r.2.2.2) (F.map_comp r.2.1.2 w.2 r.2.2.1) }
  invHom :=
    { app := fun p yx =>
        Quot.mk (LanRel (prodSwap C D) (extProd F G) p)
          ⟨(p.2, p.1), ((D.id p.1, C.id p.2), (yx.2, yx.1))⟩
      naturality := fun {p₁ p₂} w yx => by
        have hstep := Quot.sound (LanRel.step
          (f := prodSwap C D) (F := extProd F G) (d := p₁)
          (c₁ := (p₁.2, p₁.1)) (c₂ := (p₂.2, p₂.1))
          (w.2, w.1) (D.id p₁.1, C.id p₁.2) (yx.2, yx.1))
        have hEq : (D.comp w.1 (D.id p₁.1), C.comp w.2 (C.id p₁.2)) =
            (D.comp (D.id p₂.1) w.1, C.comp (C.id p₂.2) w.2) :=
          Prod.ext ((D.comp_id w.1).trans (D.id_comp w.1).symm)
            ((C.comp_id w.2).trans (C.id_comp w.2).symm)
        exact hstep.trans (congrArg
          (fun k : D.Hom p₁.1 p₂.1 × C.Hom p₁.2 p₂.2 =>
            Quot.mk (LanRel (prodSwap C D) (extProd F G) p₁)
              ⟨(p₂.2, p₂.1), (k, (yx.2, yx.1))⟩) hEq) }
  left_inv := by
    apply pshHom_ext
    intro p q
    induction q using Quot.ind with
    | _ r =>
      cases r with
      | mk cd pr =>
        cases cd with
        | mk c d =>
          cases pr with
          | mk h xy =>
            cases h with
            | mk h₁ h₂ =>
              cases xy with
              | mk x y =>
                have hstep := Quot.sound (LanRel.step
                  (f := prodSwap C D) (F := extProd F G) (d := p)
                  (c₁ := (p.2, p.1)) (c₂ := (c, d))
                  (h₂, h₁) (D.id p.1, C.id p.2) (x, y))
                exact hstep.trans (congrArg
                  (fun k : D.Hom p.1 d × C.Hom p.2 c =>
                    Quot.mk (LanRel (prodSwap C D) (extProd F G) p)
                      ⟨(c, d), (k, (x, y))⟩)
                  (Prod.ext (D.comp_id h₁) (C.comp_id h₂)))
  right_inv := by
    apply pshHom_ext
    intro p yx
    exact Prod.ext (G.map_id p.1 yx.1) (F.map_id p.2 yx.2)

/-! ### Part 5: Lax comparison for `P_(*)` and explicit non-strongness counterexample -/

private def ranLaxComp {C C' D D' : SmallCat.{u}}
    (f : CatFunctor C C') (g : CatFunctor D D') (F : Psh C) (G : Psh D) :
    PshHom (extProd ((pshRan f).obj F) ((pshRan g).obj G))
      ((pshRan (CatFunctor.prod f g)).obj (extProd F G)) where
  app _ pr :=
    { app := fun q h => (pr.1.app q.1 h.1, pr.2.app q.2 h.2)
      naturality := fun u h =>
        Prod.ext (pr.1.naturality u.1 h.1) (pr.2.naturality u.2 h.2) }
  naturality _ _ := rfl

private theorem ran_not_pointwise_strong :
    ¬ Nonempty (PshIso
      (extProd ((pshRan emptyToUnit.{u}).obj (emptyPsh EmptyCat.{u}))
        ((pshRan (CatFunctor.id UnitCat.{u})).obj (emptyPsh UnitCat.{u})))
      ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
        (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u})))) := by
  intro h
  rcases h with ⟨iso⟩
  let witness :
      ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
        (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u}))).obj (PUnit.unit, PUnit.unit) :=
    { app := fun q _ => PEmpty.elim q.1
      naturality := fun {q₁ _} _ _ => PEmpty.elim q₁.1 }
  let pair := iso.invHom.app (PUnit.unit, PUnit.unit) witness
  exact PEmpty.elim (pair.2.app PUnit.unit PUnit.unit)

end OMA.S_mo_445166

/-! ### Final assembly of `OMA.solution` -/

open OMA.S_mo_445166 in
theorem OMA.solution : type_of% @OMA.S_mo_445166.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Triple adjunction f_! ⊣ f^* ⊣ f_* and functoriality
    refine ⟨?_, ?_, ?_⟩
    · intro C D f
      exact ⟨⟨pshAdjunction_lan_pullback f⟩, ⟨pshAdjunction_pullback_ran f⟩⟩
    · intro C
      refine ⟨rfl, ?_, ?_⟩
      · exact ⟨uniqueLeftAdjoint (pshAdjunction_lan_pullback (CatFunctor.id C))
          (pshAdjunction_id C)⟩
      · exact ⟨uniqueRightAdjoint (pshAdjunction_pullback_ran (CatFunctor.id C))
          (pshAdjunction_id C)⟩
    · intro C D E g f
      refine ⟨rfl, ?_, ?_⟩
      · exact ⟨uniqueLeftAdjoint (pshAdjunction_lan_pullback (CatFunctor.comp g f))
          (pshAdjunction_comp (pshAdjunction_lan_pullback g) (pshAdjunction_lan_pullback f))⟩
      · exact ⟨uniqueRightAdjoint (pshAdjunction_pullback_ran (CatFunctor.comp g f))
          (pshAdjunction_comp (pshAdjunction_pullback_ran f) (pshAdjunction_pullback_ran g))⟩
  · -- Part 2: Universal property of Psh (C × D) as Psh C ⊗ Psh D in Pr^L
    exact pshTensorUniversal_proof
  · -- Part 3: Question 1 — Strong symmetric monoidal structure on P^* : Cat^op → Pr^L
    exact ⟨fun _ _ _ _ => rfl,
      by intro _ _ _ _ _ _ _ _ _ _ _ _; rfl,
      fun _ _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩
  · -- Part 4: Question 2a — Strong symmetric monoidal structure on P_(!) : Cat → Pr^L
    refine ⟨?_, fun F => ⟨lanLeftUnitorIso F⟩, fun F G => ⟨lanSwapIso F G⟩⟩
    intro C C' D D' f g
    refine ⟨fun F G => lanProdIso f g F G, ?_⟩
    intro F₁ F₂ G₁ G₂ α β
    apply pshHom_ext
    intro p q
    induction q using Quot.ind with
    | _ r => rfl
  · -- Part 5: Question 2b — P_(*) : Cat → Pr^R, lax comparison, and counterexample
    refine ⟨?_, ?_, ran_not_pointwise_strong⟩
    · intro C C' D D' f g
      exact ⟨fun F G => ranLaxComp f g F G, fun _ _ => rfl⟩
    · intro C D f
      exact ⟨⟨pshRan f, pshPullback f, pshAdjunction_pullback_ran f⟩, rfl, rfl⟩
