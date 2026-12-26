import OMAStatements.S_mo_495211
import Mathlib

namespace Aux495211
open OMA.S_mo_495211 CategoryTheory Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {B : Type u₁} [Category.{v₁} B] {E : Type u₂} [Category.{v₂} E] {F : Type u₃} [Category.{v₃} F]
variable {p : E ⥤ B} {q : F ⥤ B} {G : E ⥤ F} (h : G ⋙ q = p)

include h in
lemma lift_iff {a b : B} (f : a ⟶ b) {x y : E} (g : x ⟶ y) : q.IsHomLift f (G.map g) ↔ p.IsHomLift f g := by
  subst h
  constructor
  · intro _
    exact IsHomLift.of_fac' _ f g (IsHomLift.domain_eq q f (G.map g)) (IsHomLift.codomain_eq q f (G.map g)) (IsHomLift.fac' q f (G.map g))
  · intro _
    exact IsHomLift.of_fac' _ f _ (IsHomLift.domain_eq (G ⋙ q) f g) (IsHomLift.codomain_eq (G ⋙ q) f g) (IsHomLift.fac' (G ⋙ q) f g)

/-- a vertical arrow can be cancelled on the left -/
lemma lift_of_comp {b c : B} (f : b ⟶ c) {x y z : F} (v : x ⟶ y) (g : y ⟶ z) [hv : q.IsHomLift (𝟙 b) v] [hg : q.IsHomLift f (v ≫ g)] : q.IsHomLift f g := by
  have h1 := IsHomLift.fac' q (𝟙 b) v
  have h2 := IsHomLift.fac' q f (v ≫ g)
  refine IsHomLift.of_fac' _ f g (IsHomLift.codomain_eq q (𝟙 b) v) (IsHomLift.codomain_eq q f (v ≫ g)) ?_
  rw [Functor.map_comp, h1] at h2
  simp only [Category.id_comp, eqToHom_trans, Category.assoc] at h2
  rw [← cancel_epi (eqToHom ((IsHomLift.domain_eq q (𝟙 b) v).trans (IsHomLift.codomain_eq q (𝟙 b) v).symm)), h2]
  simp

include h in
/-- every arrow into G x' factors as a vertical arrow and the image of a Cartesian one -/
lemma factor [p.IsFibered] (hG : PreservesCartesian p q G) {b c : B} (f : b ⟶ c) {y : F} {x' : E} (k : y ⟶ G.obj x') [q.IsHomLift f k] :
    ∃ (x₀ : E) (φ : x₀ ⟶ x') (v : y ⟶ G.obj x₀), p.IsCartesian f φ ∧ q.IsCartesian f (G.map φ) ∧ q.IsHomLift (𝟙 b) v ∧ v ≫ G.map φ = k := by
  have hx' : p.obj x' = c := by subst h; exact IsHomLift.codomain_eq q f k
  obtain ⟨x₀, φ, hφ⟩ := IsPreFibered.exists_isCartesian p hx' f
  haveI := hG f φ hφ
  exact ⟨x₀, φ, IsCartesian.map q f (G.map φ) k, hφ, this, inferInstance, IsCartesian.fac q f (G.map φ) k⟩

variable (H : ∀ b, (onFiber p q G h b).IsRightAdjoint)

/-- the value of the left adjoint -/
noncomputable def lo (y : F) : p.Fiber (q.obj y) := (onFiber p q G h (q.obj y)).leftAdjoint.obj ⟨y, rfl⟩

/-- the unit -/
noncomputable def un (y : F) : y ⟶ G.obj (lo h H y).1 :=
  ((Adjunction.ofIsRightAdjoint (onFiber p q G h (q.obj y))).unit.app ⟨y, rfl⟩).1

instance un_lift (y : F) : q.IsHomLift (𝟙 (q.obj y)) (un h H y) :=
  ((Adjunction.ofIsRightAdjoint (onFiber p q G h (q.obj y))).unit.app ⟨y, rfl⟩).2

lemma un_univ (y : F) (x : E) (v : y ⟶ G.obj x) [hv : q.IsHomLift (𝟙 (q.obj y)) v] :
    ∃! g : (lo h H y).1 ⟶ x, p.IsHomLift (𝟙 (q.obj y)) g ∧ un h H y ≫ G.map g = v := by
  have hx : p.obj x = q.obj y := by subst h; exact IsHomLift.codomain_eq q (𝟙 (q.obj y)) v
  let X : p.Fiber (q.obj y) := ⟨x, hx⟩
  let adj := Adjunction.ofIsRightAdjoint (onFiber p q G h (q.obj y))
  let Y : q.Fiber (q.obj y) := ⟨y, rfl⟩
  let V : Y ⟶ (onFiber p q G h (q.obj y)).obj X := ⟨v, hv⟩
  let g := (adj.homEquiv _ _).symm V
  have hg : adj.unit.app Y ≫ (onFiber p q G h (q.obj y)).map g = V :=
    (Adjunction.homEquiv_unit adj Y X g).symm.trans ((adj.homEquiv _ _).apply_symm_apply V)
  refine ⟨g.1, ⟨g.2, congrArg Subtype.val hg⟩, ?_⟩
  rintro g' ⟨h1, h2⟩
  let g'' : (onFiber p q G h (q.obj y)).leftAdjoint.obj Y ⟶ X := ⟨g', h1⟩
  have : g'' = g := by
    apply (adj.homEquiv _ _).injective
    refine Eq.trans ?_ ((adj.homEquiv _ _).apply_symm_apply V).symm
    exact (Adjunction.homEquiv_unit adj Y X g'').trans (Subtype.ext h2)
  exact congrArg Subtype.val this

lemma un_bij [p.IsFibered] (hG : PreservesCartesian p q G) (y : F) (x' : E) :
    Function.Bijective (fun g : (lo h H y).1 ⟶ x' => un h H y ≫ G.map g) := by
  have hlift : ∀ g : (lo h H y).1 ⟶ x', ∀ {c : B} (f : q.obj y ⟶ c), q.IsHomLift f (un h H y ≫ G.map g) → p.IsHomLift f g := by
    intro g c f hf
    exact (lift_iff h f g).1 (lift_of_comp f (un h H y) (G.map g))
  constructor
  · intro g g' e
    simp only at e
    obtain ⟨x₀, φ, v, h1, h2, h3, h4⟩ := factor h hG (q.map (un h H y ≫ G.map g)) (un h H y ≫ G.map g)
    have l1 := hlift g (q.map (un h H y ≫ G.map g)) (inferInstance : q.IsHomLift (q.map (un h H y ≫ G.map g)) (un h H y ≫ G.map g))
    have l2 := hlift g' (q.map (un h H y ≫ G.map g)) (by rw [← e]; infer_instance)
    have key : ∀ t : (lo h H y).1 ⟶ x', p.IsHomLift (q.map (un h H y ≫ G.map g)) t → un h H y ≫ G.map t = un h H y ≫ G.map g →
        ∃ t₀, p.IsHomLift (𝟙 (q.obj y)) t₀ ∧ un h H y ≫ G.map t₀ = v ∧ t₀ ≫ φ = t := by
      intro t ht et
      refine ⟨IsCartesian.map p (q.map (un h H y ≫ G.map g)) φ t, inferInstance, ?_, IsCartesian.fac p _ φ t⟩
      haveI : q.IsHomLift (𝟙 (q.obj y)) (G.map (IsCartesian.map p (q.map (un h H y ≫ G.map g)) φ t)) := (lift_iff h _ _).2 inferInstance
      apply IsCartesian.ext q (q.map (un h H y ≫ G.map g)) (G.map φ)
      rw [Category.assoc, ← G.map_comp, IsCartesian.fac, et, h4]
    obtain ⟨t, a1, a2, a3⟩ := key g l1 rfl
    obtain ⟨t', b1, b2, b3⟩ := key g' l2 e.symm
    rw [← a3, ← b3, (un_univ h H y x₀ v).unique ⟨a1, a2⟩ ⟨b1, b2⟩]
  · intro k
    obtain ⟨x₀, φ, v, h1, h2, h3, h4⟩ := factor h hG (q.map k) k
    obtain ⟨g, ⟨-, hg⟩, -⟩ := un_univ h H y x₀ v
    exact ⟨g ≫ φ, by simp only [G.map_comp]; rw [← Category.assoc, hg, h4]⟩

/-- the bijection of the adjunction -/
noncomputable def eq' [p.IsFibered] (hG : PreservesCartesian p q G) (y : F) (x' : E) : ((lo h H y).1 ⟶ x') ≃ (y ⟶ G.obj x') :=
  Equiv.ofBijective _ (un_bij h H hG y x')

lemma eq'_nat [p.IsFibered] (hG : PreservesCartesian p q G) (y : F) (x x' : E) (g : x ⟶ x') (k : (lo h H y).1 ⟶ x) :
    eq' h H hG y x' (k ≫ g) = eq' h H hG y x k ≫ G.map g := by
  simp [eq']

include H in
lemma partOne [p.IsFibered] (hG : PreservesCartesian p q G) :
      ∃ (Φ : F ⥤ E) (adj : Φ ⊣ G) (hΦ : Φ ⋙ p = q),
        (∀ y, q.IsHomLift (𝟙 (q.obj y)) (adj.unit.app y)) ∧
        (∀ b, Nonempty (onFiber q p Φ hΦ b ⊣ onFiber p q G h b)) ∧
        ∀ (Ψ : F ⥤ E), (Ψ ⊣ G) → Nonempty (Ψ ≅ Φ) := by
  let Φ : F ⥤ E := Adjunction.leftAdjointOfEquiv (eq' h H hG) (fun y x x' g k => eq'_nat h H hG y x x' g k)
  let adj : Φ ⊣ G := Adjunction.adjunctionOfEquivLeft (eq' h H hG) (fun y x x' g k => eq'_nat h H hG y x x' g k)
  have hu : ∀ y, adj.unit.app y = un h H y := by
    intro y
    have : adj.unit.app y = eq' h H hG y _ (𝟙 _) := by simp [adj]
    rw [this]
    change un h H y ≫ G.map (𝟙 _) = _
    rw [G.map_id, Category.comp_id]
  have hunit : ∀ y, q.IsHomLift (𝟙 (q.obj y)) (adj.unit.app y) := fun y => by rw [hu]; exact un_lift h H y
  have hmap : ∀ {y y' : F} (f : y ⟶ y'), p.IsHomLift (q.map f) (Φ.map f) := by
    intro y y' f
    haveI := hunit y
    haveI := hunit y'
    have h1 := adj.unit.naturality f
    simp only [Functor.id_map, Functor.comp_map] at h1
    haveI : q.IsHomLift (q.map f) (adj.unit.app y ≫ G.map (Φ.map f)) := by
      rw [← h1]; infer_instance
    exact (lift_iff h _ _).1 (lift_of_comp (q.map f) (adj.unit.app y) (G.map (Φ.map f)))
  have hΦ : Φ ⋙ p = q := by
    refine CategoryTheory.Functor.ext (fun y => (lo h H y).2) (fun y y' f => ?_)
    haveI := hmap f
    exact IsHomLift.fac' p (q.map f) (Φ.map f)
  refine ⟨Φ, adj, hΦ, hunit, fun b => ⟨?_⟩, fun Ψ a => ⟨a.leftAdjointUniq adj⟩⟩
  have hc : ∀ x, p.IsHomLift (𝟙 (p.obj x)) (adj.counit.app x) := by
    intro x
    have hx : q.obj (G.obj x) = p.obj x := by subst h; rfl
    haveI : q.IsHomLift (𝟙 (p.obj x)) (adj.unit.app (G.obj x)) := by rw [← hx]; exact hunit _
    haveI : q.IsHomLift (𝟙 (p.obj x)) (adj.unit.app (G.obj x) ≫ G.map (adj.counit.app x)) := by
      rw [adj.right_triangle_components]; exact IsHomLift.id hx
    exact (lift_iff h _ _).1 (lift_of_comp (𝟙 (p.obj x)) (adj.unit.app (G.obj x)) (G.map (adj.counit.app x)))
  exact
    { unit :=
        { app := fun y => ⟨adj.unit.app y.1, by obtain ⟨y, rfl⟩ := y; exact hunit y⟩
          naturality := fun y y' f => Subtype.ext (adj.unit.naturality f.1) }
      counit :=
        { app := fun x => ⟨adj.counit.app x.1, by obtain ⟨x, rfl⟩ := x; exact hc x⟩
          naturality := fun y y' f => Subtype.ext (adj.counit.naturality f.1) }
      left_triangle_components := fun y => Subtype.ext (adj.left_triangle_components y.1)
      right_triangle_components := fun x => Subtype.ext (adj.right_triangle_components x.1) }

lemma partTwo [p.IsFibered] (hG : PreservesCartesian p q G) (He : ∀ b, (onFiber p q G h b).IsEquivalence) : G.IsEquivalence := by
  have hobj : ∀ x, q.obj (G.obj x) = p.obj x := by subst h; intro x; rfl
  have hfull : ∀ {b : B} (x x' : E) (_ : p.obj x = b) (_ : p.obj x' = b) (v : G.obj x ⟶ G.obj x'), q.IsHomLift (𝟙 b) v → ∃ g : x ⟶ x', p.IsHomLift (𝟙 b) g ∧ G.map g = v := by
    intro b x x' hx hx' v hv
    let V : (onFiber p q G h b).obj ⟨x, hx⟩ ⟶ (onFiber p q G h b).obj ⟨x', hx'⟩ := ⟨v, hv⟩
    obtain ⟨g, hg⟩ := (onFiber p q G h b).map_surjective V
    exact ⟨g.1, g.2, congrArg Subtype.val hg⟩
  have hfaith : ∀ {b : B} (x x' : E) (g g' : x ⟶ x'), p.IsHomLift (𝟙 b) g → p.IsHomLift (𝟙 b) g' → G.map g = G.map g' → g = g' := by
    intro b x x' g g' h1 h2 e
    let X : p.Fiber b := ⟨x, IsHomLift.domain_eq p (𝟙 b) g⟩
    let X' : p.Fiber b := ⟨x', IsHomLift.codomain_eq p (𝟙 b) g⟩
    let g₁ : X ⟶ X' := ⟨g, h1⟩
    let g₂ : X ⟶ X' := ⟨g', h2⟩
    have e' : (onFiber p q G h b).map g₁ = (onFiber p q G h b).map g₂ := Subtype.ext e
    have : g₁ = g₂ := (onFiber p q G h b).map_injective e'
    exact congrArg Subtype.val this
  have e1 : G.Faithful := ⟨fun {x x' g g'} e => by
    haveI l2 : p.IsHomLift (p.map g) g' := by
      rw [← lift_iff h, ← e, lift_iff h]; infer_instance
    obtain ⟨x₀, φ, hφ⟩ := IsPreFibered.exists_isCartesian p (rfl : p.obj x' = p.obj x') (p.map g)
    haveI := hG _ φ hφ
    have h1 : IsCartesian.map p (p.map g) φ g = IsCartesian.map p (p.map g) φ g' := by
      apply hfaith (b := p.obj x) _ _ _ _ inferInstance inferInstance
      haveI i1 : q.IsHomLift (𝟙 (p.obj x)) (G.map (IsCartesian.map p (p.map g) φ g)) := (lift_iff h _ _).2 inferInstance
      haveI i2 : q.IsHomLift (𝟙 (p.obj x)) (G.map (IsCartesian.map p (p.map g) φ g')) := (lift_iff h _ _).2 inferInstance
      apply IsCartesian.ext q (p.map g) (G.map φ)
      rw [← G.map_comp, ← G.map_comp, IsCartesian.fac, IsCartesian.fac, e]
    rw [← IsCartesian.fac p (p.map g) φ g, h1, IsCartesian.fac]⟩
  have e2 : G.Full := ⟨fun {x x'} k => by
    obtain ⟨x₀, φ, v, h1, h2, h3, h4⟩ := factor h hG (q.map k) k
    obtain ⟨g, -, hg⟩ := hfull x x₀ (hobj x).symm (IsHomLift.domain_eq p (q.map k) φ) v h3
    exact ⟨g ≫ φ, by rw [G.map_comp, hg, h4]⟩⟩
  have e3 : G.EssSurj := ⟨fun y => by
    let Y : q.Fiber (q.obj y) := ⟨y, rfl⟩
    exact ⟨((onFiber p q G h (q.obj y)).objPreimage Y).1, ⟨Fiber.fiberInclusion.mapIso ((onFiber p q G h (q.obj y)).objObjPreimageIso Y)⟩⟩⟩
  exact { }
end Aux495211

open OMA.S_mo_495211 Aux495211 in
theorem OMA.solution : type_of% @OMA.S_mo_495211.main := by
  intro B _ E _ F _ p q _ _ G h hG
  exact ⟨fun H => partOne h H hG, partTwo h hG⟩
