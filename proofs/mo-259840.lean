import OMAStatements.S_mo_259840
import Mathlib

universe u

namespace OMA_Helpers
open CategoryTheory TopologicalSpace OMA.S_mo_259840

variable {X : Type u} [TopologicalSpace X]

theorem rr (F : AbShPre X) {A B C : Opens X} (h₁ : A ≤ B) (h₂ : B ≤ C)
    (s : F.obj (Opposite.op C)) :
    F.map (homOfLE h₁).op (F.map (homOfLE h₂).op s) = F.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← Functor.map_comp_apply]; rfl

theorem r1 (F : AbShPre X) {A : Opens X} (h : A ≤ A) (s : F.obj (Opposite.op A)) :
    F.map (homOfLE h).op s = s :=
  congrArg (fun φ => φ s) (F.map_id (Opposite.op A))

theorem nat {F G : AbShPre X} (α : F ⟶ G) {A B : Opens X} (h : A ≤ B)
    (s : F.obj (Opposite.op B)) :
    α.app (Opposite.op A) (F.map (homOfLE h).op s) =
      G.map (homOfLE h).op (α.app (Opposite.op B) s) :=
  congrArg (fun φ => φ s) (α.naturality (homOfLE h).op)

theorem sep {G : AbShPre X} (hG : IsSheaf G) {W : Opens X} (a b : G.obj (Opposite.op W))
    (H : ∀ x ∈ W, ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
      G.map (homOfLE h).op a = G.map (homOfLE h).op b) : a = b := by
  choose O hO hle he using H
  refine (hG W {x // x ∈ W} (fun x => O x.1 x.2) (fun x => hle x.1 x.2)
    (fun x hx => ⟨⟨x, hx⟩, hO x hx⟩) (fun x => G.map (homOfLE (hle x.1 x.2)).op b) ?_).unique
    (fun i => he i.1 i.2) (fun i => rfl)
  intro i j
  rw [rr, rr]

theorem glue {G : AbShPre X} (hG : IsSheaf G) (W : Opens X)
    (S : ∀ V : Opens X, G.obj (Opposite.op V) → Prop) (hS : ∀ V s, S V s → V ≤ W)
    (hc : ∀ x ∈ W, ∃ V, x ∈ V ∧ ∃ s, S V s)
    (hs : ∀ V s V' s', S V s → S V' s' →
      G.map (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op s =
      G.map (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op s') :
    ∃ t : G.obj (Opposite.op W), ∀ V s (h : S V s), G.map (homOfLE (hS V s h)).op t = s := by
  obtain ⟨t, ht, -⟩ := hG W {p : Σ V : Opens X, G.obj (Opposite.op V) // S p.1 p.2}
    (fun p => p.1.1) (fun p => hS _ _ p.2)
    (fun x hx => by
      obtain ⟨V, hV, s, h⟩ := hc x hx
      exact ⟨⟨⟨V, s⟩, h⟩, hV⟩)
    (fun p => p.1.2) (fun p q => hs _ _ _ _ p.2 q.2)
  exact ⟨t, fun V s h => ht ⟨⟨V, s⟩, h⟩⟩

theorem ext_sheaf (U : Opens X) (F : AbShPre U) (hF : IsSheaf F) : IsSheaf (extByZero U F) := by
  intro W ι V hle hc s hs
  obtain ⟨t, ht, hu⟩ := hF (opensPre U W) ι (fun i => opensPre U (V i))
    (fun i => opensPreMono (hle i)) (fun x hx => hc x.1 hx) (fun i => (s i).1)
    (fun i j => congrArg Subtype.val (hs i j))
  refine ⟨⟨t, ?_⟩, ?_, ?_⟩
  · intro x hx hxU
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨O, hO, h, hz⟩ := (s i).2 x hi hxU
    refine ⟨O, hO, h.trans (hle i), ?_⟩
    rw [← ht i, rr] at hz
    exact hz
  · intro i
    exact Subtype.ext (ht i)
  · intro y hy
    exact Subtype.ext (hu y.1 (fun i => congrArg Subtype.val (hy i)))

theorem isoOfBij {F G : AbShPre X} (α : F ⟶ G)
    (h : ∀ W : Opens X, Function.Bijective (α.app (Opposite.op W))) : IsIso α := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h W.unop

theorem img_le (U W : Opens X) : opensImg U (opensPre U W) ≤ W := by
  rintro _ ⟨z, hz, rfl⟩; exact hz

theorem pre_le (U : Opens X) (V : Opens U) : opensPre U (opensImg U V) ≤ V := by
  rintro x ⟨z, hz, h⟩
  have := Subtype.ext h
  exact this ▸ hz

theorem le_pre (U : Opens X) (V : Opens U) : V ≤ opensPre U (opensImg U V) :=
  fun x hx => ⟨x, hx, rfl⟩

theorem img_mono (U : Opens X) {A B : Opens U} (h : A ≤ B) : opensImg U A ≤ opensImg U B := by
  rintro _ ⟨z, hz, rfl⟩; exact ⟨z, h hz, rfl⟩

theorem img_sub (U : Opens X) (V : Opens U) {x : X} (h : x ∈ opensImg U V) : x ∈ U := by
  obtain ⟨z, _, rfl⟩ := h; exact z.2

/-- unit -/
def unit (U : Opens X) (F : AbShPre U) : F ⟶ resU U (extByZero U F) where
  app V := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨F.map (homOfLE (pre_le U V.unop)).op s,
      fun _ hx hxU => absurd (img_sub U _ hx) hxU⟩)
    (fun a b => Subtype.ext (map_add _ a b))
  naturality {V₁ V₂} h := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact (rr F (pre_le U V₂.unop) (leOfHom h.unop) s).trans
      (rr F (opensPreMono (img_mono U (leOfHom h.unop))) (pre_le U V₁.unop) s).symm

theorem unit_iso (U : Opens X) (F : AbShPre U) : IsIso (unit U F) := by
  apply isoOfBij
  intro V
  constructor
  · intro a b hab
    have h : F.map (homOfLE (pre_le U V)).op a = F.map (homOfLE (pre_le U V)).op b :=
      congrArg Subtype.val hab
    have h2 := congrArg (F.map (homOfLE (le_pre U V)).op) h
    rwa [rr, rr, r1, r1] at h2
  · intro s
    refine ⟨F.map (homOfLE (le_pre U V)).op s.1, Subtype.ext ?_⟩
    exact (rr F (pre_le U V) (le_pre U V) s.1).trans (r1 F _ _)

/-- restriction comparison -/
def theta (U : Opens X) (G : AbShPre X) : subZero U G ⟶ extByZero U (resU U G) where
  app W := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s => ⟨G.map (homOfLE (img_le U W.unop)).op s.1, fun x hx hxU => by
      obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
      refine ⟨O, hO, h, ?_⟩
      refine (rr G (img_mono U (opensPreMono h)) (img_le U W.unop) s.1).trans ?_
      refine (rr G (img_le U O) h s.1).symm.trans ?_
      rw [hz, map_zero]
      rfl⟩)
    (fun a b => Subtype.ext (map_add _ a.1 b.1))
  naturality {V₁ V₂} h := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact (rr G (img_le U V₂.unop) (leOfHom h.unop) s.1).trans
      (rr G (img_mono U (opensPreMono (leOfHom h.unop))) (img_le U V₁.unop) s.1).symm

theorem sepU {G : AbShPre X} (hG : IsSheaf G) (U : Opens X) {W : Opens X}
    (a b : G.obj (Opposite.op W))
    (h : G.map (homOfLE (img_le U W)).op a = G.map (homOfLE (img_le U W)).op b)
    (ha : a ∈ subZeroSub U G W) (hb : b ∈ subZeroSub U G W) : a = b := by
  apply sep hG
  intro x hx
  by_cases hxU : x ∈ U
  · exact ⟨opensImg U (opensPre U W), ⟨⟨x, hxU⟩, hx, rfl⟩, img_le U W, h⟩
  · obtain ⟨O, hO, h, hz⟩ := (subZeroSub U G W).sub_mem ha hb x hx hxU
    refine ⟨O, hO, h, ?_⟩
    rwa [map_sub, sub_eq_zero] at hz

theorem theta_iso (U : Opens X) (G : AbShPre X) (hG : IsSheaf G) : IsIso (theta U G) := by
  apply isoOfBij
  intro W
  constructor
  · intro a b hab
    exact Subtype.ext (sepU hG U a.1 b.1 (congrArg Subtype.val hab) a.2 b.2)
  · rintro ⟨s, hs⟩
    let A := opensImg U (opensPre U W)
    let s' : G.obj (Opposite.op A) := s
    have key : ∀ x ∈ W, x ∉ U → ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ W,
        G.map (homOfLE (img_mono U (opensPreMono h))).op s' = 0 := hs
    have hAO : ∀ O : Opens X, A ⊓ O ≤ opensImg U (opensPre U O) := by
      rintro O _ ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, h, rfl⟩
    have hz : ∀ (O : Opens X) (h : O ≤ W),
        G.map (homOfLE (img_mono U (opensPreMono h))).op s' = 0 →
        ∀ B (h1 : B ≤ A) (_ : B ≤ O), G.map (homOfLE h1).op s' = 0 := by
      intro O h h0 B h1 h2
      have := rr G ((le_inf h1 h2).trans (hAO O)) (img_mono U (opensPreMono h)) s'
      rw [h0, map_zero] at this
      exact this.symm
    obtain ⟨t, ht⟩ := glue hG W
      (fun V v => (∃ h : V = A, v = G.map (homOfLE h.le).op s') ∨
        (v = 0 ∧ ∃ h : V ≤ W, G.map (homOfLE (img_mono U (opensPreMono h))).op s' = 0))
      (by
        rintro V v (⟨h, -⟩ | ⟨-, h, -⟩)
        · exact h.le.trans (img_le U W)
        · exact h)
      (by
        intro x hx
        by_cases hxU : x ∈ U
        · exact ⟨A, ⟨⟨x, hxU⟩, hx, rfl⟩, _, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨O, hO, h, h0⟩ := key x hx hxU
          exact ⟨O, hO, 0, Or.inr ⟨rfl, h, h0⟩⟩)
      (by
        rintro V v V' v' (⟨h, rfl⟩ | ⟨rfl, h, h0⟩) (⟨h', rfl⟩ | ⟨rfl, h', h0'⟩)
        · rw [rr, rr]
        · rw [rr, map_zero]
          exact hz V' h' h0' _ _ inf_le_right
        · rw [rr, map_zero]
          exact (hz V h h0 _ _ inf_le_left).symm
        · rw [map_zero, map_zero])
    refine ⟨⟨t, ?_⟩, Subtype.ext ?_⟩
    · intro x hx hxU
      obtain ⟨O, hO, h, h0⟩ := key x hx hxU
      exact ⟨O, hO, h, ht O 0 (Or.inr ⟨rfl, h, h0⟩)⟩
    · exact (ht A _ (Or.inl ⟨rfl, rfl⟩)).trans (r1 G _ _)

/-- functoriality of restriction -/
def resMap (U : Opens X) {G H : AbShPre X} (α : G ⟶ H) : resU U G ⟶ resU U H where
  app V := α.app (Opposite.op (opensImg U V.unop))
  naturality {V₁ V₂} h := α.naturality (homOfLE (img_mono U (leOfHom h.unop))).op

/-- inclusion -/
def incl (U : Opens X) (G : AbShPre X) : subZero U G ⟶ G where
  app W := AddCommGrpCat.ofHom (subZeroSub U G W.unop).subtype
  naturality {V₁ V₂} h := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; rfl

theorem img_mem (U : Opens X) (F : AbShPre U) (G : AbShPre X) (ψ : extByZero U F ⟶ G)
    (W : Opens X) (s : (extByZero U F).obj (Opposite.op W)) :
    ψ.app (Opposite.op W) s ∈ subZeroSub U G W := by
  intro x hx hxU
  obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
  refine ⟨O, hO, h, ?_⟩
  rw [← nat]
  have : (extByZero U F).map (homOfLE h).op s = 0 := Subtype.ext hz
  rw [this, map_zero]

theorem adj (U : Opens X) (F : AbShPre U) (G : AbShPre X) (hG : IsSheaf G) :
    Function.Bijective (fun ψ : extByZero U F ⟶ G => unit U F ≫ resMap U ψ) := by
  haveI := unit_iso U F
  haveI := theta_iso U G hG
  constructor
  · intro ψ₁ ψ₂ h
    have h' : resMap U ψ₁ = resMap U ψ₂ := (cancel_epi (unit U F)).1 h
    apply NatTrans.ext; funext W
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    refine sepU hG U (ψ₁.app W s) (ψ₂.app W s) ?_ (img_mem U F G ψ₁ W.unop s)
      (img_mem U F G ψ₂ W.unop s)
    have e1 := nat ψ₁ (img_le U W.unop) s
    have e2 := nat ψ₂ (img_le U W.unop) s
    refine e1.symm.trans (Eq.trans ?_ e2)
    exact congrArg (fun φ : resU U (extByZero U F) ⟶ resU U G =>
      φ.app (Opposite.op (opensPre U W.unop))
        ((extByZero U F).map (homOfLE (img_le U W.unop)).op s)) h'
  · intro φ
    refine ⟨extByZeroMap U φ ≫ inv (theta U G) ≫ incl U G, ?_⟩
    apply NatTrans.ext; funext V
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    let W := opensImg U V.unop
    let y : (extByZero U (resU U G)).obj (Opposite.op W) :=
      (extByZeroMap U φ).app (Opposite.op W) ((unit U F).app V s)
    let g : (subZero U G).obj (Opposite.op W) := (inv (theta U G)).app (Opposite.op W) y
    have hg : (theta U G).app (Opposite.op W) g = y :=
      congrArg (fun α : extByZero U (resU U G) ⟶ extByZero U (resU U G) =>
        α.app (Opposite.op W) y) (IsIso.inv_hom_id (theta U G))
    have h1 : G.map (homOfLE (img_le U W)).op g.1 = y.1 := congrArg Subtype.val hg
    have h2 : y.1 = G.map (homOfLE (img_mono U (pre_le U V.unop))).op (φ.app V s) :=
      nat φ (pre_le U V.unop) s
    have h3 := congrArg (G.map (homOfLE (img_mono U (le_pre U V.unop))).op) (h1.trans h2)
    have h4 := (rr G (img_mono U (le_pre U V.unop)) (img_le U W) g.1).symm.trans
      (h3.trans (rr G (img_mono U (le_pre U V.unop)) (img_mono U (pre_le U V.unop)) (φ.app V s)))
    exact (r1 G _ _).symm.trans (h4.trans (r1 G _ _))

theorem four (U : Opens X) (G : AbShPre X) (hG : IsSheaf G) :
    Nonempty (extByZero U (resU U G) ≅ subZero U G) := by
  haveI := theta_iso U G hG
  exact ⟨(asIso (theta U G)).symm⟩

/-- functoriality of extension on isomorphisms -/
def extIso (U : Opens X) {F G : AbShPre U} (e : F ≅ G) : extByZero U F ≅ extByZero U G where
  hom := extByZeroMap U e.hom
  inv := extByZeroMap U e.inv
  hom_inv_id := by
    apply NatTrans.ext; funext W
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun α : F ⟶ F => α.app (Opposite.op (opensPre U W.unop)) s.1) e.hom_inv_id
  inv_hom_id := by
    apply NatTrans.ext; funext W
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s; apply Subtype.ext
    exact congrArg (fun α : G ⟶ G => α.app (Opposite.op (opensPre U W.unop)) s.1) e.inv_hom_id

theorem exact_mid {F₁ F₂ F₃ : AbShPre X} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)
    (h₁ : IsSheaf F₁) (h₂ : IsSheaf F₂) (hi : ∀ V s, α.app V s = 0 → s = 0)
    (he : ∀ V s, β.app V s = 0 → ∀ x ∈ V.unop, ∃ O : Opens X, x ∈ O ∧ ∃ h : O ≤ V.unop,
      ∃ t : F₁.obj (Opposite.op O), α.app (Opposite.op O) t = F₂.map (homOfLE h).op s)
    (W : Opens X) (s : F₂.obj (Opposite.op W)) (hs : β.app (Opposite.op W) s = 0) :
    ∃ t, α.app (Opposite.op W) t = s := by
  obtain ⟨t, ht⟩ := glue h₁ W
    (fun V v => ∃ h : V ≤ W, α.app (Opposite.op V) v = F₂.map (homOfLE h).op s)
    (fun V v h => h.1)
    (fun x hx => by
      obtain ⟨O, hO, h, t, ht⟩ := he _ s hs x hx
      exact ⟨O, hO, t, h, ht⟩)
    (by
      rintro V v V' v' ⟨h, hv⟩ ⟨h', hv'⟩
      rw [← sub_eq_zero]
      apply hi
      rw [map_sub, nat, nat, hv, hv', rr, rr, sub_self])
  refine ⟨t, sep h₂ _ _ ?_⟩
  intro x hx
  obtain ⟨O, hO, h, v, hv⟩ := he _ s hs x hx
  refine ⟨O, hO, h, ?_⟩
  rw [← nat, ht O v ⟨h, hv⟩, hv]

end OMA_Helpers

open CategoryTheory TopologicalSpace OMA.S_mo_259840 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_259840.main := by
  intro X _ U
  refine ⟨ext_sheaf U, fun F G hG => ⟨Equiv.ofBijective _ (adj U F G hG)⟩, fun F => ?_,
    four U, ?_, ?_⟩
  · haveI := unit_iso U F
    exact ⟨(asIso (unit U F)).symm⟩
  · intro F₁ F₂ F₃ α β h₁ h₂ hi he hc hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro W s hs
      exact Subtype.ext (hi _ s.1 (congrArg Subtype.val hs))
    · intro W t
      exact Subtype.ext (hc _ t.1)
    · intro W s hs
      obtain ⟨t, ht⟩ := exact_mid α β h₁ h₂ hi he (opensPre U W.unop) s.1
        (congrArg Subtype.val hs)
      refine ⟨⟨t, ?_⟩, Subtype.ext ht⟩
      intro x hx hxU
      obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
      refine ⟨O, hO, h, hi _ _ ?_⟩
      rw [nat, ht]
      exact hz
    · intro W s x hx
      by_cases hxU : x ∈ U
      · obtain ⟨O, hO, h, t, ht⟩ := hl (opensPre U W) s.1 ⟨x, hxU⟩ hx
        refine ⟨opensImg U O, ⟨⟨x, hxU⟩, hO, rfl⟩, (img_mono U h).trans (img_le U W),
          (unit U F₂).app (Opposite.op O) t, Subtype.ext ?_⟩
        refine (nat β (pre_le U O) t).trans ?_
        rw [ht]
        exact rr F₃ _ _ s.1
      · obtain ⟨O, hO, h, hz⟩ := s.2 x hx hxU
        refine ⟨O, hO, h, 0, ?_⟩
        rw [map_zero]
        exact (Subtype.ext hz).symm
  · intro DU DM hD hc F hF
    have hj := ext_sheaf U F hF
    haveI := unit_iso U F
    obtain ⟨e⟩ := hc _ hj
    obtain ⟨e'⟩ := four U _ (hD _ hj)
    let E := extIso U (DU.mapIso (asIso (unit U F)) ≪≫ e) ≪≫ e'
    exact ⟨⟨E⟩, fun P hP h1 h2 h => hP _ _ ⟨E.symm⟩ (h2 _ (h1 _ h))⟩
