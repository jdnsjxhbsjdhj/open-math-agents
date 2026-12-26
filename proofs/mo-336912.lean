import OMAStatements.S_mo_336912
import Mathlib

namespace OMA_Helpers
open CategoryTheory Limits Opposite OMA.S_mo_336912

lemma mc {C : Type 1} [Category.{0} C] (A : Cᵒᵖ ⥤ Type) {U V W : C} (f : U ⟶ V) (g : V ⟶ W)
    (a : A.obj (op W)) : A.map (f ≫ g).op a = A.map f.op (A.map g.op a) := by
  simp

lemma ax1 {C : Type 1} [Category.{0} C] {G S O T T' : C} (r : G ⟶ S) (h : S ⟶ T) (i : T ⟶ O)
    (r0 : O ⟶ T) (u : G ⟶ O) (k : O ⟶ T') (m : G ⟶ T') (h1 : u ≫ r0 = r ≫ h) (h2 : u ≫ k = m)
    (h3 : r0 ≫ i = 𝟙 O) : r ≫ h ≫ i ≫ k = m := by
  rw [← Category.assoc, ← h1, Category.assoc, ← Category.assoc r0, h3, Category.id_comp, h2]

lemma ax2 {C : Type 1} [Category.{0} C] {O T T' : C} (i : T ⟶ O) (r0 : O ⟶ T) (k : O ⟶ T')
    (f : T ⟶ T') (h1 : r0 ≫ 𝟙 T ≫ f = k) (h3 : i ≫ r0 = 𝟙 T) : f = i ≫ k := by
  rw [← h1, ← Category.assoc, h3, Category.id_comp, Category.id_comp]

lemma part1 {C : Type 1} [Category.{0} C] (T T' : C) (F : Over T ⥤ Over T')
    (α : F ⋙ Over.forget T' ≅ Over.forget T) :
    ∃! f : T ⟶ T', ∃ β : F ≅ Over.map f, ∀ t, (β.hom.app t).left = α.hom.app t := by
  have key : ∀ t : Over T, α.hom.app t ≫ t.hom ≫ α.inv.app (Over.mk (𝟙 T)) ≫
      (F.obj (Over.mk (𝟙 T))).hom = (F.obj t).hom := by
    intro t
    let u : t ⟶ Over.mk (𝟙 T) := Over.homMk t.hom (by simp)
    exact ax1 (α.hom.app t) t.hom (α.inv.app (Over.mk (𝟙 T))) (α.hom.app (Over.mk (𝟙 T)))
      (F.map u).left (F.obj (Over.mk (𝟙 T))).hom (F.obj t).hom (α.hom.naturality u)
      (Over.w (F.map u)) (α.hom_inv_id_app _)
  refine ⟨α.inv.app (Over.mk (𝟙 T)) ≫ (F.obj (Over.mk (𝟙 T))).hom, ⟨?_, ?_⟩, ?_⟩
  · refine NatIso.ofComponents (fun t => Over.isoMk (α.app t) (key t)) ?_
    intro s t g
    ext
    exact α.hom.naturality g
  · intro t
    rfl
  · rintro f ⟨β, hβ⟩
    have h := Over.w (β.hom.app (Over.mk (𝟙 T)))
    rw [hβ] at h
    exact ax2 (α.inv.app (Over.mk (𝟙 T))) (α.hom.app (Over.mk (𝟙 T))) _ f h
      (α.inv_hom_id_app _)

lemma fib {C : Type 1} [Category.{0} C] (T : C) : IsFibredInGroupoids (Over.forget T) := by
  refine ⟨?_, ?_⟩
  · intro x S f
    exact ⟨Over.mk (f ≫ x.hom), Over.homMk f rfl, Iso.refl _, (Category.id_comp f).symm⟩
  · intro x y z g h k hk
    have hk' : k ≫ g.left = h.left := hk
    refine ⟨Over.homMk k ?_, ⟨rfl, ?_⟩, ?_⟩
    · rw [← Over.w g, ← Over.w h, ← hk']
      exact (Category.assoc _ _ _).symm
    · ext
      exact hk'
    · rintro l ⟨h1, -⟩
      ext
      exact h1

lemma atl {C : Type 1} [Category.{0} C] [HasPullbacks C] (cov : MorphismProperty C)
    (hc : cov.IsStableUnderBaseChange) {W T : C} (f : W ⟶ T) (hf : cov f) :
    IsAtlas (Over.forget T) cov (Over.mk f) := by
  intro t
  refine ⟨Over.mk (pullback.fst t.hom f ≫ t.hom), Over.homMk (pullback.fst t.hom f) rfl,
    Over.homMk (pullback.snd t.hom f) pullback.condition.symm, ?_, ?_⟩
  · intro z u v
    have huv : u.left ≫ t.hom = v.left ≫ f := (Over.w u).trans (Over.w v).symm
    refine ⟨Over.homMk (pullback.lift u.left v.left huv) ?_, ⟨?_, ?_⟩, ?_⟩
    · exact (pullback.lift_fst_assoc _ _ _ _).trans (Over.w u)
    · ext
      exact pullback.lift_fst _ _ _
    · ext
      exact pullback.lift_snd _ _ _
    · rintro l ⟨h1, h2⟩
      ext
      apply pullback.hom_ext
      · exact (congrArg CommaMorphism.left h1).trans (pullback.lift_fst _ _ _).symm
      · exact (congrArg CommaMorphism.left h2).trans (pullback.lift_snd _ _ _).symm
  · exact MorphismProperty.pullback_fst t.hom f hf

lemma prodIso {X : Type 1} [Category.{0} X] {w w' t x : X} {a : w ⟶ t} {b : w ⟶ x}
    {a' : w' ⟶ x} {b' : w' ⟶ t} (h : IsProduct a b) (h' : IsProduct a' b') :
    Nonempty (w ≅ w') := by
  obtain ⟨l, ⟨l1, l2⟩, -⟩ := h' w b a
  obtain ⟨m, ⟨m1, m2⟩, -⟩ := h w' b' a'
  refine ⟨⟨l, m, ?_, ?_⟩⟩
  · exact (h w a b).unique ⟨by simp [m1, l2], by simp [m2, l1]⟩ ⟨by simp, by simp⟩
  · exact (h' w' a' b').unique ⟨by simp [m2, l1], by simp [m1, l2]⟩ ⟨by simp, by simp⟩

lemma part2 {C : Type 1} [Category.{0} C] [HasPullbacks C] (cov : MorphismProperty C)
    (hc : cov.IsStableUnderBaseChange) (hi : ∀ (U V : C) (f : U ⟶ V), IsIso f → cov f)
    (Q : C → Prop) : ExtendsToStacks cov Q ↔ IsLocal cov Q := by
  constructor
  · intro h W T f hf
    exact h (Over T) (Over.forget T) (fib T) (Over.mk f) (Over.mk (𝟙 T)) (atl cov hc f hf)
      (atl cov hc _ (hi _ _ _ inferInstance))
  · intro h X _ p _ x y hx hy
    obtain ⟨w, a, b, hw, ha⟩ := hx y
    obtain ⟨w', a', b', hw', ha'⟩ := hy x
    obtain ⟨e⟩ := prodIso hw hw'
    rw [← h _ _ _ ha, ← h _ _ _ ha', h _ _ (p.map e.hom) (hi _ _ _ inferInstance)]

lemma part3 {C : Type 1} [Category.{0} C] (cov : MorphismProperty C)
    (A : Cᵒᵖ ⥤ Type) (hA : SheafForCovers cov A) (X : Type 1) [Category.{0} X] (p : X ⥤ C)
    (hp : IsFibredInGroupoids p) (x : X) (hx : IsAtlas p cov x) (w : X) (q₁ q₂ : w ⟶ x)
    (hw : IsProduct q₁ q₂) (a : A.obj (op (p.obj x)))
    (ha : A.map (p.map q₁).op a = A.map (p.map q₂).op a) :
    ∃! s, IsSection p A s ∧ s x = a := by
  have two : ∀ (y : X) (u v : y ⟶ x), A.map (p.map u).op a = A.map (p.map v).op a := by
    intro y u v
    obtain ⟨m, ⟨rfl, rfl⟩, -⟩ := hw y u v
    rw [p.map_comp, p.map_comp, mc, mc, ha]
  choose W c b hW hc using hx
  have ex : ∀ t, ∃! r : A.obj (op (p.obj t)), A.map (p.map (c t)).op r = A.map (p.map (b t)).op a := by
    intro t
    refine hA _ _ _ (hc t) _ ?_
    intro Z g h hgh
    obtain ⟨y, g', e, he⟩ := hp.lift (W t) Z g
    obtain ⟨l, ⟨hl, -⟩, -⟩ := hp.cartesian t (W t) y (c t) (g' ≫ c t) (e.hom ≫ h)
      (by rw [p.map_comp, he, Category.assoc, Category.assoc, hgh])
    have h1 := two y (g' ≫ b t) (l ≫ b t)
    rw [p.map_comp, p.map_comp, mc, mc, he, hl, mc, mc] at h1
    have h2 := congrArg (A.map e.inv.op) h1
    rw [← mc, ← mc, ← mc, ← mc] at h2
    simpa using h2
  choose s hs hu using ex
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · intro t t' f
    apply hu
    obtain ⟨l, ⟨h1, h2⟩, -⟩ := hW t' (W t) (c t ≫ f) (b t)
    change A.map (p.map (c t)).op (A.map (p.map f).op (s t')) = _
    rw [← mc, ← p.map_comp, ← h1, p.map_comp, mc, hs, ← mc, ← p.map_comp, h2]
  · exact (hu x a (two _ _ _)).symm
  · rintro s' ⟨h1, h2⟩
    funext t
    apply hu
    change A.map (p.map (c t)).op (s' t) = _
    rw [h1, ← h2, h1]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_336912.main := by
  intro C _ _ cov hc hi
  refine ⟨fun T T' F α => OMA_Helpers.part1 T T' F α, fun Q => OMA_Helpers.part2 cov hc hi Q, ?_⟩
  intro A hA X _ p hp x hx w q₁ q₂ hw a
  refine ⟨OMA_Helpers.part3 cov A hA X p hp x hx w q₁ q₂ hw a, ?_⟩
  rintro ⟨s, h1, rfl⟩
  rw [h1, h1]
