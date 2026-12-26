import OMAStatements.S_mo_484649
import Mathlib

namespace Aux484649
open OMA.S_mo_484649 CategoryTheory
universe v u w
variable {C : Type u} [Category.{v} C] [OrderedCat C] (F : Psh.{v, u, w} C)

lemma refl' {X : C} {S : Sieve X} (h : F.Descent S) {x y : F.obj X} (hxy : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f x ≤ F.map f y) : x ≤ y :=
  h.2 x y hxy

lemma inj' {X : C} {S : Sieve X} (h : F.Descent S) {x y : F.obj X} (hxy : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f x = F.map f y) : x = y :=
  le_antisymm (refl' F h fun _ f hf => (hxy f hf).le) (refl' F h fun _ f hf => (hxy f hf).ge)

lemma mk_descent {X : C} {S : Sieve X} (h1 : ∀ x y : F.obj X, (∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f x ≤ F.map f y) → x ≤ y)
    (h2 : ∀ a : F.Hom S, ∃ x : F.obj X, ∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : S f), F.map f x = a.1.1 f hf) : F.Descent S := by
  refine ⟨⟨fun x y hxy => ?_, fun a => ?_⟩, h1⟩
  · have : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f x = F.map f y := fun Y f hf =>
      congrFun (congrFun (congrFun (congrArg (fun t => t.1.1) hxy) Y) f) hf
    exact le_antisymm (h1 _ _ fun _ f hf => (this f hf).le) (h1 _ _ fun _ f hf => (this f hf).ge)
  · obtain ⟨x, hx⟩ := h2 a
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    funext Y f hf
    exact hx f hf

lemma top_descent (X : C) : F.Descent (⊤ : Sieve X) := by
  refine mk_descent F (fun x y h => ?_) (fun a => ⟨a.1.1 (𝟙 X) trivial, fun Y f hf => ?_⟩)
  · have := h (𝟙 X) trivial
    rwa [F.map_id, F.map_id] at this
  · rw [← a.1.2 f (𝟙 X) trivial]
    have : ∀ (g : Y ⟶ X) (hg : (⊤ : Sieve X) g), g = f → a.1.1 g hg = a.1.1 f hf := by rintro g hg rfl; rfl
    exact this _ _ (Category.comp_id f)

lemma val_congr {X : C} {S : Sieve X} (a : F.Hom S) {Y : C} {f g : Y ⟶ X} (hf : S f) (hg : S g) (h : f = g) : a.1.1 f hf = a.1.1 g hg := by
  subst h; rfl

lemma trans_descent {X : C} (S R : Sieve X) (hS : F.Descent S) (hS' : ∀ (Y : C) (f : Y ⟶ X), F.Descent (S.pullback f))
    (hR : ∀ (Y : C) (f : Y ⟶ X), S f → F.Descent (R.pullback f)) : F.Descent R := by
  have h1 : ∀ x y : F.obj X, (∀ ⦃Y : C⦄ (f : Y ⟶ X), R f → F.map f x ≤ F.map f y) → x ≤ y := by
    intro x y h
    refine refl' F hS fun Y f hf => refl' F (hR Y f hf) fun Z g hg => ?_
    rw [← F.map_comp, ← F.map_comp]
    exact h _ hg
  refine mk_descent F h1 fun y => ?_
  have ha : ∀ (Y : C) (f : Y ⟶ X), S f → ∃ a : F.obj Y, ∀ ⦃Z : C⦄ (k : Z ⟶ Y) (hk : R (k ≫ f)), F.map k a = y.1.1 (k ≫ f) hk := by
    intro Y f hf
    let b : F.Hom (R.pullback f) := ⟨⟨fun Z k hk => y.1.1 (k ≫ f) hk, fun Z W g k hk => by
      rw [← y.1.2 g (k ≫ f) hk]
      exact val_congr F y _ _ (Category.assoc _ _ _)⟩, fun Z k k' hk hk' hkk => y.2 _ _ hk hk' (OrderedCat.comp_le hkk le_rfl)⟩
    obtain ⟨a, ha⟩ := (hR Y f hf).1.2 b
    exact ⟨a, fun Z k hk => congrFun (congrFun (congrFun (congrArg (fun t => t.1.1) ha) Z) k) hk⟩
  choose a ha using ha
  let A : F.Hom S := ⟨⟨fun Y f hf => a Y f hf, fun Y Z g f hf => by
      refine inj' F (hR Z (g ≫ f) (S.downward_closed hf g)) fun W k hk => ?_
      have hk' : R (k ≫ g ≫ f) := hk
      have hk2 : R ((k ≫ g) ≫ f) := by rwa [Category.assoc]
      rw [ha _ _ _ k hk', ← F.map_comp, ha _ _ _ (k ≫ g) hk2]
      exact val_congr F y _ _ (Category.assoc _ _ _).symm⟩, fun Y f f' hf hf' hff => by
      refine refl' F (hR Y f hf) fun Z k hk => refl' F (hR Z (k ≫ f') (S.downward_closed hf' k)) fun W m hm => ?_
      have h2 : R ((m ≫ k) ≫ f') := by rw [Category.assoc]; exact hm
      have h3 : R ((m ≫ k) ≫ f) := by rw [Category.assoc]; exact R.downward_closed hk m
      rw [← F.map_comp, ← F.map_comp, ha _ _ _ _ h2, ha _ _ _ _ h3]
      exact y.2 _ _ _ _ (OrderedCat.comp_le le_rfl hff)⟩
  obtain ⟨x, hx⟩ := hS.1.2 A
  have hx' : ∀ (Y : C) (f : Y ⟶ X) (hf : S f), F.map f x = a Y f hf := fun Y f hf =>
    congrFun (congrFun (congrFun (congrArg (fun t => t.1.1) hx) Y) f) hf
  refine ⟨x, fun Y h hh => inj' F (hS' Y h) fun Z k hk => ?_⟩
  have hk1 : S (k ≫ h) := hk
  have hk2 : R (𝟙 Z ≫ k ≫ h) := by rw [Category.id_comp]; exact R.downward_closed hh k
  rw [← F.map_comp, hx' _ _ hk1, ← y.1.2 k h hh, ← F.map_id (a Z (k ≫ h) hk1), ha _ _ _ _ hk2]
  exact val_congr F y _ _ (Category.id_comp _)

/-- the largest topology -/
def topo (K : Set (Psh.{v, u, w} C)) : GrothendieckTopology C where
  sieves X := {S | ∀ F ∈ K, ∀ (Y : C) (f : Y ⟶ X), F.Descent (S.pullback f)}
  top_mem' X F _ Y f := by rw [Sieve.pullback_top]; exact top_descent F Y
  pullback_stable' X Y S f hS F hF Z g := by rw [← Sieve.pullback_comp]; exact hS F hF _ _
  transitive' X S hS R hR F hF Z g := by
    refine trans_descent F (S.pullback g) (R.pullback g) (hS F hF Z g) (fun Y f => ?_) (fun Y f hf => ?_)
    · rw [← Sieve.pullback_comp]; exact hS F hF _ _
    · rw [← Sieve.pullback_comp]
      have := hR hf F hF _ (𝟙 _)
      rwa [Sieve.pullback_id] at this

lemma part1 (K : Set (Psh.{v, u, w} C)) :
      ∃ J : GrothendieckTopology C,
        (∀ (X : C) (S : Sieve X), S ∈ J X ↔ ∀ F ∈ K, ∀ (Y : C) (f : Y ⟶ X), F.Descent (S.pullback f)) ∧
        (∀ J' : GrothendieckTopology C, (∀ F ∈ K, ∀ (X : C), ∀ S ∈ J' X, F.Descent S) → J' ≤ J) ∧
        (∀ (X Y : C) (S : Sieve X) (f g : Y ⟶ X), S ∈ J X → f ≤ g → S.pullback f ⊓ S.pullback g ∈ J Y) := by
  refine ⟨topo K, fun X S => Iff.rfl, fun J' h X S hS F hF Y f => h F hF Y _ (J'.pullback_stable f hS), fun X Y S f g hS _ => ?_⟩
  exact (topo K).intersection_covering ((topo K).pullback_stable f hS) ((topo K).pullback_stable g hS)

lemma part3 (hC : ∀ (X Y : C) (f g : X ⟶ Y), f ≤ g → f = g) (hF : ∀ (X : C) (x y : F.obj X), x ≤ y → x = y) (X : C) (S : Sieve X) :
    F.Descent S ↔ F.SetDescent S := by
  have lift : ∀ a : F.Matching S, ∀ ⦃Y : C⦄ (f g : Y ⟶ X) (hf : S f) (hg : S g), f ≤ g → a.1 f hf ≤ a.1 g hg := by
    intro a Y f g hf hg hfg
    obtain rfl := hC _ _ _ _ hfg
    exact le_rfl
  constructor
  · intro h
    refine ⟨fun x y hxy => h.1.1 (Subtype.ext hxy), fun a => ?_⟩
    obtain ⟨x, hx⟩ := h.1.2 ⟨a, lift a⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · intro h
    refine ⟨⟨fun x y hxy => h.1 (congrArg Subtype.val hxy), fun a => ?_⟩, fun x y hxy => ?_⟩
    · obtain ⟨x, hx⟩ := h.2 a.1
      exact ⟨x, Subtype.ext hx⟩
    · refine (h.1 (Subtype.ext ?_)).le
      funext Y f hf
      exact hF _ _ _ (hxy f hf)
end Aux484649

namespace Aux484649
open OMA.S_mo_484649 CategoryTheory

lemma le_iff' {X Y : PartOrd.{0}} (f g : X ⟶ Y) : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- a point as a map -/
def pt {X : PartOrd.{0}} (x : X) : PartOrd.of PUnit.{1} ⟶ X := PartOrd.ofHom ⟨fun _ => x, fun _ _ _ => le_rfl⟩

lemma pt_mem {X Y : PartOrd.{0}} (f : Y ⟶ X) (y : Y) : ((points X).pullback f) (pt y) := ⟨f y, fun _ => rfl⟩

lemma part2 (X A Y : PartOrd.{0}) (f : Y ⟶ X) : (rep A).Descent ((points X).pullback f) := by
  have key : ∀ (a : (rep A).Hom ((points X).pullback f)), ∃ x : Y ⟶ A, ∀ ⦃Z : PartOrd.{0}⦄ (g : Z ⟶ Y) (hg : ((points X).pullback f) g), g ≫ x = a.1.1 g hg := by
    intro a
    let val : Y → A := fun y => (show PartOrd.of PUnit.{1} ⟶ A from a.1.1 (pt y) (pt_mem f y)) PUnit.unit
    have mono : Monotone val := by
      intro y y' h
      have := a.2 (pt y) (pt y') (pt_mem f y) (pt_mem f y') (fun _ => h)
      exact this PUnit.unit
    refine ⟨PartOrd.ofHom ⟨val, mono⟩, fun Z g hg => ?_⟩
    apply PartOrd.ext
    intro z
    have h1 := a.1.2 (pt z) g hg
    have h2 : (show PartOrd.of PUnit.{1} ⟶ A from a.1.1 (pt z ≫ g) (((points X).pullback f).downward_closed hg (pt z))) PUnit.unit =
      (pt z ≫ (show Z ⟶ A from a.1.1 g hg)) PUnit.unit := congrArg (fun t : PartOrd.of PUnit.{1} ⟶ A => t PUnit.unit) h1
    exact h2
  have refl : ∀ x y : Y ⟶ A, (∀ ⦃Z : PartOrd.{0}⦄ (g : Z ⟶ Y), ((points X).pullback f) g → g ≫ x ≤ g ≫ y) → x ≤ y := by
    intro x y h z
    exact h (pt z) (pt_mem f z) PUnit.unit
  exact mk_descent (rep A) refl key

/-- the flipped family of points -/
def flip' {Y : PartOrd.{0}} (f : Y ⟶ PartOrd.of (Fin 2)) (hf : points (PartOrd.of (Fin 2)) f) : Y ⟶ PartOrd.of (Fin 2) :=
  PartOrd.ofHom ⟨fun y => 1 - (show Fin 2 from f y), fun y y' _ => by
    obtain ⟨x, hx⟩ := hf
    change 1 - (show Fin 2 from f y) ≤ 1 - (show Fin 2 from f y')
    rw [hx y, hx y']⟩

lemma part2' : ¬ (rep (PartOrd.of (Fin 2))).SetDescent (points (PartOrd.of (Fin 2))) := by
  intro h
  let a : (rep (PartOrd.of (Fin 2))).Matching (points (PartOrd.of (Fin 2))) := ⟨fun Y f hf => flip' f hf, fun Y Z g f hf => rfl⟩
  obtain ⟨x, hx⟩ := h.2 a
  have h1 : ∀ i : Fin 2, (show PartOrd.of (Fin 2) ⟶ PartOrd.of (Fin 2) from x) i = 1 - i := by
    intro i
    have h2 := congrFun (congrFun (congrFun (congrArg Subtype.val hx) (PartOrd.of PUnit.{1})) (pt i)) ⟨i, fun _ => rfl⟩
    exact congrArg (fun t : PartOrd.of PUnit.{1} ⟶ PartOrd.of (Fin 2) => t PUnit.unit) h2
  have h3 := (show PartOrd.of (Fin 2) ⟶ PartOrd.of (Fin 2) from x).hom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have h4 : (1 - 0 : Fin 2) ≤ 1 - 1 := by
    rw [← h1 0, ← h1 1]; exact h3
  exact absurd h4 (by decide)
end Aux484649

open OMA.S_mo_484649 Aux484649 in
theorem OMA.solution : type_of% @OMA.S_mo_484649.main :=
  ⟨fun K => part1 K, ⟨part2, part2'⟩, fun F hC hF X S => part3 F hC hF X S⟩
