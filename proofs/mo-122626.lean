import OMAStatements.S_mo_122626
import Mathlib

open CategoryTheory OMA.S_mo_122626

namespace OMA_Helpers

universe u v

theorem objExt {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    {A : StrictGActionCat G E} (o : E) (i j : ∀ g : G, o ≅ (A.pull g).obj o)
    (hi hi' hj hj') (h : ∀ g, (i g).hom = (j g).hom) :
    (⟨o, i, hi, hi'⟩ : EquivObj A) = ⟨o, j, hj, hj'⟩ := by
  have : i = j := funext fun g => Iso.ext (h g)
  subst this
  rfl

theorem invFormula {G : Type u} [Group G] {E : Type u} [Category.{v} E]
    {A : StrictGActionCat G E} (X : EquivObj A) (g k : G) (hk : k * g = 1)
    (e : (A.pull g).obj ((A.pull k).obj X.obj) = X.obj) :
    (X.iso g).inv = (A.pull g).map (X.iso k).hom ≫ eqToHom e := by
  have key : ∀ (m : G) (hm : m = 1) (e' : (A.pull m).obj X.obj = X.obj),
      (X.iso m).hom ≫ eqToHom e' = 𝟙 _ := by
    intro m hm e'
    subst hm
    rw [X.iso_one]
    simp
  have h := key (k * g) hk (by rw [hk]; exact A.pullOne _)
  rw [X.cocycle k g] at h
  rw [← cancel_epi (X.iso g).hom, Iso.hom_inv_id]
  simpa using h.symm

def objEquiv {E : Type u} [Category.{v} E] (A : StrictGActionCat PUnit.{u+1} E) :
    EquivObj A ≃ E where
  toFun X := X.obj
  invFun X :=
    { obj := X
      iso := fun _ => eqToIso (A.pullOne X).symm
      iso_one := rfl
      cocycle := fun g h => by
        have e : ∀ k : PUnit.{u+1}, X = (A.pull k).obj X := fun _ => (A.pullOne X).symm
        change eqToHom (e (g * h)) = eqToHom (e h) ≫ (A.pull h).map (eqToHom (e g)) ≫
          eqToHom (A.pullMul g h X).symm
        rw [eqToHom_map]
        simp }
  left_inv X := by
    obtain ⟨o, i, h1, h2⟩ := X
    exact objExt _ _ _ _ _ _ _ fun g => h1.symm
  right_inv _ := rfl

def homEquiv {E : Type u} [Category.{v} E] (A : StrictGActionCat PUnit.{u+1} E)
    (X Y : EquivObj A) : EquivHom X Y ≃ (X.obj ⟶ Y.obj) where
  toFun f := f.hom
  invFun f := ⟨f, fun g => by
    change f ≫ (Y.iso 1).hom = (X.iso 1).hom ≫ (A.pull 1).map f
    rw [X.iso_one, Y.iso_one, A.pullOneHom]
    simp⟩
  left_inv _ := rfl
  right_inv _ := rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_122626.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ E _ A
    refine ⟨fun X => ?_, fun f g h => ?_, fun X g => ?_⟩
    · simp [compEquivHom, idEquivHom]
    · simp [compEquivHom]
    · exact OMA_Helpers.invFormula X g g⁻¹ (inv_mul_cancel g) _
  · intro G _ E₁ E₂ _ _ A₁ A₂ Φ X Y f g
    change Φ.F.map f.hom ≫ Φ.F.map (Y.iso g).hom ≫ eqToHom (Φ.eqObj g Y.obj) =
      (Φ.F.map (X.iso g).hom ≫ eqToHom (Φ.eqObj g X.obj)) ≫ (A₂.pull g).map (Φ.F.map f.hom)
    rw [← Category.assoc, ← Functor.map_comp, f.comm g, Functor.map_comp, Φ.eqMap]
    simp
  · intro E _ A
    exact ⟨⟨OMA_Helpers.objEquiv A⟩, fun X Y => ⟨OMA_Helpers.homEquiv A X Y⟩⟩
  · intro G X _ act h1 hm
    have key : ∀ (x y : X) (g : G), act g x = y → act g⁻¹ y = x := by
      intro x y g h
      rw [← h, ← hm, inv_mul_cancel, h1]
    exact ⟨fun x => ⟨⟨1, h1 x⟩⟩, fun x y => ⟨
      { toFun := fun g => ⟨g.1⁻¹, key _ _ _ g.2⟩
        invFun := fun g => ⟨g.1⁻¹, key _ _ _ g.2⟩
        left_inv := fun g => Subtype.ext (inv_inv g.1)
        right_inv := fun g => Subtype.ext (inv_inv g.1) }⟩⟩
