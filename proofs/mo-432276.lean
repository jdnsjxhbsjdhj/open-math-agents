import OMAStatements.S_mo_432276
import Mathlib

noncomputable section
namespace OMA_H_S
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

def Ob (k : Type) [CommRing k] : Type := ZMod 2

variable (k : Type) [CommRing k]

def H (X Y : Ob k) : Submodule k k := by
  classical
  exact if X = Y then ⊤ else ⊥

variable {k}

lemma mem_H {X Y : Ob k} {a : k} : a ∈ H k X Y ↔ (X ≠ Y → a = 0) := by
  classical
  unfold H
  split_ifs with h <;> simp [h]

instance : Category.{0} (Ob k) where
  Hom X Y := H k X Y
  id X := ⟨1, mem_H.2 fun h => absurd rfl h⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, mem_H.2 fun h => by
    by_cases hXY : X = Y
    · subst hXY
      rw [mem_H.1 g.2 h, mul_zero]
    · rw [mem_H.1 f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

instance : Preadditive (Ob k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (H k X Y))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

instance : Linear k (Ob k) where
  homModule X Y := inferInstanceAs (Module k (H k X Y))
  smul_comp _ _ _ r f g := Subtype.ext (mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_left_comm f.1 r g.1)

def tn (X Y : Ob k) : Ob k := (show ZMod 2 from X) + (show ZMod 2 from Y)

def mk1 {X Y : Ob k} (h : X = Y) (a : k) : X ⟶ Y := ⟨a, mem_H.2 fun n => absurd h n⟩

def th {X X' Y Y' : Ob k} (f : X ⟶ X') (g : Y ⟶ Y') : tn X Y ⟶ tn X' Y' :=
  ⟨f.1 * g.1, mem_H.2 fun h => by
    by_cases h1 : X = X'
    · by_cases h2 : Y = Y'
      · subst h1 h2; exact absurd rfl h
      · rw [mem_H.1 g.2 h2, mul_zero]
    · rw [mem_H.1 f.2 h1, zero_mul]⟩

def iso1 {X Y : Ob k} (h : X = Y) : X ≅ Y where
  hom := mk1 h 1
  inv := mk1 h.symm 1
  hom_inv_id := Subtype.ext (one_mul 1)
  inv_hom_id := Subtype.ext (one_mul 1)

instance : MonoidalCategoryStruct (Ob k) where
  tensorObj := tn
  tensorHom f g := th f g
  whiskerLeft X _ _ g := th (𝟙 X) g
  whiskerRight f Y := th f (𝟙 Y)
  tensorUnit := (0 : ZMod 2)
  associator X Y Z := iso1 (add_assoc (G := ZMod 2) X Y Z)
  leftUnitor X := iso1 (zero_add (M := ZMod 2) X)
  rightUnitor X := iso1 (add_zero (M := ZMod 2) X)

@[simp] lemma v_comp {X Y Z : Ob k} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl
@[simp] lemma v_id (X : Ob k) : (𝟙 X : X ⟶ X).1 = 1 := rfl
@[simp] lemma v_th {X X' Y Y' : Ob k} (f : X ⟶ X') (g : Y ⟶ Y') :
    (MonoidalCategoryStruct.tensorHom f g).1 = f.1 * g.1 := rfl
@[simp] lemma v_wl (X : Ob k) {Y Y' : Ob k} (g : Y ⟶ Y') : (X ◁ g).1 = g.1 := one_mul _
@[simp] lemma v_wr {X X' : Ob k} (f : X ⟶ X') (Y : Ob k) : (f ▷ Y).1 = f.1 := mul_one _
@[simp] lemma v_a (X Y Z : Ob k) : (α_ X Y Z).hom.1 = 1 := rfl
@[simp] lemma v_ai (X Y Z : Ob k) : (α_ X Y Z).inv.1 = 1 := rfl
@[simp] lemma v_l (X : Ob k) : (λ_ X).hom.1 = 1 := rfl
@[simp] lemma v_r (X : Ob k) : (ρ_ X).hom.1 = 1 := rfl

lemma hext {X Y : Ob k} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

instance : MonoidalCategory (Ob k) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hext (by simp))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hext (by simp; ring))
    (associator_naturality := fun _ _ _ => hext (by simp; ring))
    (leftUnitor_naturality := fun _ => hext (by simp))
    (rightUnitor_naturality := fun _ => hext (by simp))
    (pentagon := fun _ _ _ _ => hext (by simp))
    (triangle := fun _ _ => hext (by simp))

instance : MonoidalPreadditive (Ob k) where
  whiskerLeft_zero := hext ((v_wl _ _).trans rfl)
  zero_whiskerRight := hext ((v_wr _ _).trans rfl)
  whiskerLeft_add f g := hext (by
    change _ = (_ ◁ f).1 + (_ ◁ g).1
    rw [v_wl, v_wl, v_wl]; rfl)
  add_whiskerRight f g := hext (by
    change _ = (f ▷ _).1 + (g ▷ _).1
    rw [v_wr, v_wr, v_wr]; rfl)

instance : MonoidalLinear k (Ob k) where
  whiskerLeft_smul X _ _ r f := hext (by
    change _ = r * (X ◁ f).1
    rw [v_wl, v_wl]; rfl)
  smul_whiskerRight r _ _ f X := hext (by
    change _ = r * (f ▷ X).1
    rw [v_wr, v_wr]; rfl)

def sg (X Y : ZMod 2) : k := if X = 1 ∧ Y = 1 then -1 else 1

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sg_add (X Y Z : ZMod 2) : (sg X (Y + Z) : k) = sg X Y * sg X Z := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 X with rfl | rfl <;> rcases z2 Y with rfl | rfl <;> rcases z2 Z with rfl | rfl <;>
    simp [sg, h2]

lemma sg_comm (X Y : ZMod 2) : (sg X Y : k) = sg Y X := by
  unfold sg; simp only [and_comm]

lemma sg_sq (X Y : ZMod 2) : (sg X Y : k) * sg Y X = 1 := by
  rw [sg_comm Y X]; unfold sg; split_ifs <;> ring

lemma sg_add' (X Y Z : ZMod 2) : (sg (X + Y) Z : k) = sg X Z * sg Y Z := by
  rw [sg_comm, sg_add, sg_comm Z, sg_comm Z]

def br (X Y : Ob k) : X ⊗ Y ≅ Y ⊗ X where
  hom := mk1 (add_comm (G := ZMod 2) X Y) (sg X Y)
  inv := mk1 (add_comm (G := ZMod 2) Y X) (sg Y X)
  hom_inv_id := hext (sg_sq X Y)
  inv_hom_id := hext (sg_sq Y X)

@[simp] lemma v_br (X Y : Ob k) : (br X Y).hom.1 = sg X Y := rfl

lemma nat_br {X X' Y Y' : Ob k} (f : X ⟶ X') (g : Y ⟶ Y') :
    f.1 * g.1 * sg X' Y' = sg X Y * (g.1 * f.1) := by
  by_cases h1 : X = X'
  · by_cases h2 : Y = Y'
    · subst h1 h2; ring
    · rw [mem_H.1 g.2 h2]; ring
  · rw [mem_H.1 f.2 h1]; ring

instance : SymmetricCategory (Ob k) where
  braiding := br
  braiding_naturality_right X _ _ f := hext (by
    simpa using nat_br (𝟙 X) f)
  braiding_naturality_left f Z := hext (by
    simpa using nat_br f (𝟙 Z))
  hexagon_forward X Y Z := hext (by
    simp only [v_comp, v_a, v_br, v_wl, v_wr, one_mul, mul_one]
    exact sg_add X Y Z)
  hexagon_reverse X Y Z := hext (by
    simp only [v_comp, v_ai, v_br, v_wl, v_wr, one_mul, mul_one]
    exact (sg_add' (k := k) X Y Z).trans (mul_comm _ _))
  symmetry X Y := hext (sg_sq X Y)

lemma obstruct (k D S : Type) [CommRing k] [Category.{0} D] [Preadditive D] [Linear k D]
    (A : OMA.S_mo_432276.StrictCommAlgebra k D) [Category.{0} S] [MonoidalCategory S]
    [SymmetricCategory S] (E : OMA.S_mo_432276.SymmetricEmbedding A S) (X : S) :
    (β_ X X).hom = 𝟙 (X ⊗ X) := by
  apply E.faithful.map_injective
  rw [← cancel_epi (E.μ X X).hom, E.symm X X]
  simp

lemma flat (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (W : MorphismProperty C) [W.IsMultiplicative] [W.HasTwoOutOfThreeProperty] [W.RespectsIso]
    (P : ObjectProperty C) [P.IsMonoidal]
    (hW : ∀ X Y Z : C, P X → P Y → P Z → ∀ f : Y ⟶ Z, W f → W (X ◁ f))
    (R : C ⥤ C) (ρ : R ⟶ 𝟭 C) (hP : ∀ X, P (R.obj X)) (hρ : ∀ X, W (ρ.app X)) :
    ∃ (_ : MonoidalCategory W.Localization) (_ : SymmetricCategory W.Localization)
        (_ : (P.ι ⋙ W.Q).Braided),
        (∀ X Y : C, Nonempty (W.Q.obj X ⊗ W.Q.obj Y ≅ W.Q.obj (R.obj X ⊗ R.obj Y))) ∧
        ∀ A : C, P A → ∀ [MonObj A] [IsCommMonObj A], ∃ _ : MonObj (W.Q.obj A),
          IsCommMonObj (W.Q.obj A) := by
  let W' : MorphismProperty P.FullSubcategory := W.inverseImage P.ι
  have : W'.IsMultiplicative := inferInstanceAs (W.inverseImage P.ι).IsMultiplicative
  have : W'.RespectsIso := inferInstanceAs (W.inverseImage P.ι).RespectsIso
  have hl : ∀ (X : P.FullSubcategory) {Y Z : P.FullSubcategory} (f : Y ⟶ Z), W' f → W' (X ◁ f) :=
    fun X Y Z f hf => hW X.obj Y.obj Z.obj X.property Y.property Z.property f.hom hf
  have : W'.IsMonoidal :=
    { whiskerLeft := fun X _ _ g hg => hl X g hg
      whiskerRight := fun {X₁ X₂} f hf Y => by
        have h := hl Y f hf
        exact (W'.arrow_mk_iso_iff (Arrow.isoMk (β_ Y X₁) (β_ Y X₂)
          (BraidedCategory.braiding_naturality_right Y f).symm)).1 h }
  have hR : ∀ {X Y : C} (f : X ⟶ Y), W f → W (R.map f) := by
    intro X Y f hf
    have h : W (R.map f ≫ ρ.app Y) := by
      rw [ρ.naturality]
      exact W.comp_mem _ _ (hρ X) hf
    exact W.of_postcomp _ _ (hρ Y) h
  let R' : C ⥤ P.FullSubcategory := P.lift R hP
  have h1 : W.IsInvertedBy (R' ⋙ W'.Q) := fun X Y f hf =>
    Localization.inverts W'.Q W' (R'.map f) (hR f hf)
  have h2 : W'.IsInvertedBy (P.ι ⋙ W.Q) := fun X Y f hf =>
    Localization.inverts W.Q W f.hom hf
  let F : W'.Localization ⥤ W.Localization := Localization.lift (P.ι ⋙ W.Q) h2 W'.Q
  let G : W.Localization ⥤ W'.Localization := Localization.lift (R' ⋙ W'.Q) h1 W.Q
  let eF : W'.Q ⋙ F ≅ P.ι ⋙ W.Q := Localization.fac _ h2 _
  let eG : W.Q ⋙ G ≅ R' ⋙ W'.Q := Localization.fac _ h1 _
  have : ∀ X : C, IsIso (W.Q.map (ρ.app X)) := fun X => Localization.inverts W.Q W _ (hρ X)
  let a : R ⋙ W.Q ≅ W.Q :=
    NatIso.ofComponents (fun X => asIso (W.Q.map (ρ.app X))) (fun {X Y} f => by
      dsimp
      rw [← W.Q.map_comp, ← W.Q.map_comp, ρ.naturality]
      rfl)
  let ρ' : P.ι ⋙ R' ⟶ 𝟭 P.FullSubcategory :=
    { app := fun X => ObjectProperty.homMk (ρ.app X.obj)
      naturality := fun X Y f => by
        ext
        exact ρ.naturality f.hom }
  have : ∀ X : P.FullSubcategory, IsIso (W'.Q.map (ρ'.app X)) := fun X =>
    Localization.inverts W'.Q W' _ (hρ X.obj)
  let b : (P.ι ⋙ R') ⋙ W'.Q ≅ W'.Q :=
    NatIso.ofComponents (fun X => asIso (W'.Q.map (ρ'.app X))) (fun {X Y} f => by
      dsimp only [Functor.comp_map, asIso_hom]
      rw [← W'.Q.map_comp, ← W'.Q.map_comp]
      exact congrArg _ (ρ'.naturality f))
  let c : W'.Q ⋙ (F ⋙ G) ≅ W'.Q ⋙ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eF G ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P.ι eG ≪≫
      (Functor.associator _ _ _).symm ≪≫ b ≪≫ W'.Q.rightUnitor.symm
  let d : W.Q ⋙ (G ⋙ F) ≅ W.Q ⋙ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eG F ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R' eF ≪≫
      (Functor.associator _ _ _).symm ≪≫ a ≪≫ W.Q.rightUnitor.symm
  let E : W'.Localization ≌ W.Localization :=
    CategoryTheory.Equivalence.mk F G
      (Localization.liftNatIso W'.Q W' (W'.Q ⋙ 𝟭 _) (W'.Q ⋙ (F ⋙ G)) _ _ c.symm)
      (Localization.liftNatIso W.Q W (W.Q ⋙ (G ⋙ F)) (W.Q ⋙ 𝟭 _) _ _ d)
  have : (P.ι ⋙ W.Q).IsLocalization W' :=
    Functor.IsLocalization.of_equivalence_target W'.Q W' (P.ι ⋙ W.Q) E eF
  let L := P.ι ⋙ W.Q
  let ε : L.obj (𝟙_ _) ≅ L.obj (𝟙_ _) := Iso.refl _
  let M : MonoidalCategory W.Localization :=
    (inferInstance : MonoidalCategory (LocalizedMonoidal L W' ε))
  let S : SymmetricCategory W.Localization :=
    (inferInstance : SymmetricCategory (LocalizedMonoidal L W' ε))
  let B : (P.ι ⋙ W.Q).Braided :=
    (inferInstance : (Localization.Monoidal.toMonoidalCategory L W' ε).Braided)
  refine ⟨M, S, B, fun X Y => ?_, fun A hA _ _ => ?_⟩
  · exact ⟨MonoidalCategory.tensorIso (a.app X).symm (a.app Y).symm ≪≫
      Functor.Monoidal.μIso (P.ι ⋙ W.Q) (R'.obj X) (R'.obj Y)⟩
  · let A' : P.FullSubcategory := ⟨A, hA⟩
    let _ : MonObj A' :=
      { one := ObjectProperty.homMk (MonObj.one (X := A))
        mul := ObjectProperty.homMk (MonObj.mul (X := A))
        one_mul := by ext; exact MonObj.one_mul A
        mul_one := by ext; exact MonObj.mul_one A
        mul_assoc := by ext; exact MonObj.mul_assoc A }
    have : IsCommMonObj A' := ⟨by ext; exact IsCommMonObj.mul_comm A⟩
    let _ := B
    let m : MonObj ((P.ι ⋙ W.Q).obj A') := inferInstance
    refine ⟨m, ?_⟩
    change IsCommMonObj ((P.ι ⋙ W.Q).obj A')
    infer_instance

end OMA_H_S
end

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_432276.main := by
  refine ⟨fun k D S _ _ _ _ A _ _ _ E X => OMA_H_S.obstruct k D S A E X, ?_, ?_⟩
  · intro k _ h2
    refine ⟨OMA_H_S.Ob k, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, fun D _ _ _ A => ⟨fun E => ?_⟩⟩
    have h := OMA_H_S.obstruct k D (OMA_H_S.Ob k) A E (show ZMod 2 from 1)
    have h' : (OMA_H_S.sg (1 : ZMod 2) 1 : k) = 1 := congrArg Subtype.val h
    simp [OMA_H_S.sg] at h'
    exact h2 (by linear_combination -h')
  · intro C _ _ _ W _ _ _ P _ hW R ρ hP hρ
    exact OMA_H_S.flat C W P hW R ρ hP hρ
