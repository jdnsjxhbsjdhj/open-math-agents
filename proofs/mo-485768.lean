import OMAStatements.S_mo_485768

open CategoryTheory MonoidalCategory OMA.S_mo_485768

namespace EnrichedPoints

variable (V : Type*) [Category* V] [MonoidalCategory V]

local instance : EnrichedCategory V Unit := unitEnrichment V

section

variable {C : Type*} [EnrichedCategory V C]

-- 标量在两端作用相同。这保证每个底层态射都给出富集点之间的自然变换。
private lemma scalar_naturality (X Y : C) (s : 𝟙_ V ⟶ 𝟙_ V)
    (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    ((λ_ (𝟙_ V)).inv ≫ ((s ≫ eId V X) ⊗ₘ f)) ≫ eComp V X X Y =
      ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ (s ≫ eId V Y))) ≫ eComp V X Y Y := by
  trans s ≫ f
  · rw [Category.assoc, ← whiskerRight_comp_tensorHom_assoc, unitors_inv_equal,
      ← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  · symm
    rw [Category.assoc, ← whiskerLeft_comp_tensorHom_assoc,
      ← leftUnitor_inv_naturality_assoc, unitors_inv_equal,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]

private def point (X : C) : EnrichedFunctor V Unit C where
  obj _ := X
  map _ _ := eId V X
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ V)).hom ≫ eId V X = (eId V X ⊗ₘ eId V X) ≫ eComp V X X X
    rw [← cancel_epi (λ_ (𝟙_ V)).inv, Iso.inv_hom_id_assoc,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]

private def points : ForgetEnrichment V C ⥤ EnrichedFunctor V Unit C where
  obj X := point V (ForgetEnrichment.to V X)
  map {X Y} f :=
    { out :=
        { app := fun _ => f
          naturality := by
            intro A B s
            exact scalar_naturality V (ForgetEnrichment.to V X) (ForgetEnrichment.to V Y)
              (ForgetEnrichment.homTo V s) (ForgetEnrichment.homTo V f) } }
  map_id _ := EnrichedFunctor.hom_ext (fun _ => rfl)
  map_comp _ _ := EnrichedFunctor.hom_ext (fun _ => rfl)

-- 保持恒等态射的条件唯一确定了一个富集点在 hom 对象上的映射。
private lemma point_map (F : EnrichedFunctor V Unit C) :
    F.map () () = eId V (F.obj ()) := by
  have h := F.map_id ()
  change 𝟙 (𝟙_ V) ≫ F.map () () = _ at h
  rwa [Category.id_comp] at h

private def pointIso (F : EnrichedFunctor V Unit C) :
    point V (F.obj ()) ≅ F :=
  EnrichedFunctor.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B s
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V s ≫ eId V (F.obj ())) ≫ 𝟙 _ =
      𝟙 _ ≫ ForgetEnrichment.homOf V (ForgetEnrichment.homTo V s ≫ F.map () ())
    rw [Category.comp_id, Category.id_comp, point_map]))

def pointEquiv (C : Type*) [EnrichedCategory V C] :
    ForgetEnrichment V C ≌ EnrichedFunctor V Unit C where
  functor := points V
  inverse := pointEval V C
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.id_comp, Category.comp_id])
  counitIso := NatIso.ofComponents (fun F => pointIso V F) (by
    intro F G f
    apply EnrichedFunctor.hom_ext
    intro X
    change f.out.app X ≫ 𝟙 _ = 𝟙 _ ≫ f.out.app X
    rw [Category.id_comp, Category.comp_id])
  functor_unitIso_comp X := by
    apply EnrichedFunctor.hom_ext
    intro A
    exact Category.id_comp (𝟙 _)

end

-- 沿等价搬运张量后，强幺半取值函子在幺半对象上仍是等价。
theorem transportPoints {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    (e : C ≌ D) (h : ∀ X, e.inverse.obj (e.functor.obj X) = X) :
    ∃ m : MonoidalCategory D,
      letI := m
      e.inverse.obj (𝟙_ _) = 𝟙_ C ∧
      (∀ F G, e.inverse.obj (F ⊗ G) = e.inverse.obj F ⊗ e.inverse.obj G) ∧
      ∃ t : e.inverse.Monoidal,
        letI := t
        ((Mon.equivLaxMonoidalFunctorPUnit.{0} (C := D)).functor ⋙
          e.inverse.mapMon).IsEquivalence := by
  refine ⟨Monoidal.transport e, h _, fun F G => h _, ?_⟩
  refine ⟨inferInstanceAs (Monoidal.equivalenceTransported e).inverse.Monoidal, ?_⟩
  exact ((Mon.equivLaxMonoidalFunctorPUnit.{0} (C := Monoidal.Transported e)).trans
    (Monoidal.equivalenceTransported e).symm.mapMon).isEquivalence_functor

end EnrichedPoints

theorem OMA.solution : type_of% @OMA.S_mo_485768.main := by
  intro V _ _ C _ _ _
  let e := (ForgetEnrichment.equiv V (D := C)).symm.trans (EnrichedPoints.pointEquiv V C)
  exact ⟨e.isEquivalence_inverse, EnrichedPoints.transportPoints e (fun _ => rfl)⟩
