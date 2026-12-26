import OMAStatements.S_mo_500562
import Mathlib

-- Credit: @pankajarm

-- Credit: @bigdegenenergy.
open CategoryTheory Limits
open scoped BigOperators

universe u

private lemma image_zero_of_decomposition
    (D : Type u) [Category.{0} D] [Preadditive D]
    (P C : Type 1) [Category.{0} P] [Category.{0} C] [Preadditive P] [Preadditive C]
    [HasImages P] [HasImageMaps P]
    (A B : D ⥤ P) [B.Additive] (η : A ⟶ B)
    (H : P ⥤ C) [H.Additive] (U M : D)
    (hU : IsZero (H.obj (image (η.app U))))
    (I : Type) [Fintype I] (f : I → (M ⟶ U)) (g : I → (U ⟶ M))
    (h : ∑ i, f i ≫ g i = 𝟙 M) : IsZero (H.obj (image (η.app M))) := by
  classical
  let F : I → (image (η.app M) ⟶ image (η.app U)) := fun i =>
    image.map (Arrow.homMk' (A.map (f i)) (B.map (f i)) (η.naturality (f i)))
  let G : I → (image (η.app U) ⟶ image (η.app M)) := fun i =>
    image.map (Arrow.homMk' (A.map (g i)) (B.map (g i)) (η.naturality (g i)))
  have hh : ∑ i, F i ≫ G i = 𝟙 (image (η.app M)) := by
    apply (cancel_mono (image.ι (η.app M))).1
    simp only [Preadditive.sum_comp, Category.id_comp]
    simp_rw [Category.assoc, G, image.map_homMk'_ι, ← Category.assoc,
      F, image.map_homMk'_ι, Category.assoc, ← B.map_comp]
    rw [← Preadditive.comp_sum, ← B.map_sum, h, B.map_id, Category.comp_id]
  rw [IsZero.iff_id_eq_zero, ← H.map_id, ← hh, H.map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [H.map_comp]
  have hz : H.map (F i) = 0 := hU.eq_of_tgt _ _
  rw [hz, zero_comp]

theorem OMA.solution : type_of% @OMA.S_mo_500562.main := by
  intros X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  classical
  letI (y z : FundamentalGroupoid X) : Unique (y ⟶ z) :=
    Classical.choice (((simply_connected_iff_unique_homotopic X).mp inferInstance).2 y.as z.as)
  let p (y z : FundamentalGroupoid X) : y ⟶ z := default
  let b := Module.finBasis k (M.obj x)
  let I := Fin (Module.finrank k (M.obj x))
  let f (i : I) : M ⟶ OMA.S_mo_500562.unitSystem X k :=
    { app := fun y => M.map (p y x) ≫ ModuleCat.ofHom (b.coord i)
      naturality := by
        intro y z a
        change M.map a ≫ (M.map (p z x) ≫ ModuleCat.ofHom (b.coord i)) =
          (M.map (p y x) ≫ ModuleCat.ofHom (b.coord i)) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← M.map_comp]
        rw [Subsingleton.elim (a ≫ p z x) (p y x)] }
  let g (i : I) : OMA.S_mo_500562.unitSystem X k ⟶ M :=
    { app := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i)) ≫ M.map (p x y)
      naturality := by
        intro y z a
        change 𝟙 _ ≫ (ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i)) ≫ M.map (p x z)) =
          (ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj x) (b i)) ≫ M.map (p x y)) ≫ M.map a
        rw [Category.id_comp, Category.assoc, ← M.map_comp]
        rw [Subsingleton.elim (p x y ≫ a) (p x z)] }
  apply image_zero_of_decomposition _ P C A B η (H n) _ M (base n hn) I f g
  ext y v
  simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app, f, g,
    ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
  change (∑ i : I, (M.map (p x y)).hom (b.repr ((M.map (p y x)).hom v) i • b i)) = v
  rw [← map_sum, b.sum_repr]
  have hp : p y x ≫ p x y = 𝟙 y := Subsingleton.elim _ _
  change (M.map (p y x) ≫ M.map (p x y)).hom v = v
  rw [← M.map_comp, hp, M.map_id, ModuleCat.hom_id, LinearMap.id_apply]
