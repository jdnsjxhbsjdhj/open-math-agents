import OMAStatements.S_mo_187353
import Mathlib

namespace OMA_Helpers

open CategoryTheory Limits Pretriangulated OMA.S_mo_187353
open scoped ZeroObject

theorem regular {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (F : FunctorialCone C)
    {X Y : C} (f : X ⟶ Y) : ∃ r : Y ⟶ X, f ≫ r ≫ f = f := by
  obtain ⟨Z, w, h, hT⟩ := distinguished_cocone_triangle₁ f
  have hwf : w ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hfh : f ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
  let aY : Arrow C := Arrow.mk (0 : (0 : C) ⟶ Y)
  let aW : Arrow C := Arrow.mk (0 : (0 : C) ⟶ Z⟦(1 : ℤ)⟧)
  let a0 : Arrow C := Arrow.mk (0 : (0 : C) ⟶ (0 : C))
  let aw : Arrow C := Arrow.mk w
  let α : aw ⟶ aY := Arrow.homMk (0 : Z ⟶ 0) f (by simp [aw, aY, hwf])
  let β : aY ⟶ aW := Arrow.homMk (0 : (0 : C) ⟶ 0) h (by simp [aY, aW])
  let p : aw ⟶ a0 := Arrow.homMk (0 : Z ⟶ 0) (0 : X ⟶ 0) (by simp [aw, a0])
  let q : a0 ⟶ aW := Arrow.homMk (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ _) (by simp [a0, aW])
  have hpq : α ≫ β = p ≫ q := by
    ext
    · simp [α, β, p, q]
    · simp [α, β, p, q, hfh]
  have iY : IsIso (F.incl.app aY) :=
    (Triangle.isZero₁_iff_isIso₂ _ (F.dist aY)).1 (isZero_zero C)
  have iW : IsIso (F.incl.app aW) :=
    (Triangle.isZero₁_iff_isIso₂ _ (F.dist aW)).1 (isZero_zero C)
  have i0 : IsIso (F.incl.app a0) :=
    (Triangle.isZero₁_iff_isIso₂ _ (F.dist a0)).1 (isZero_zero C)
  have z0 : IsZero (F.cone.obj a0) :=
    (isZero_zero C).of_iso (asIso (F.incl.app a0)).symm
  have hz : F.cone.map α ≫ F.cone.map β = 0 := by
    rw [← F.cone.map_comp, hpq, F.cone.map_comp, z0.eq_of_tgt (F.cone.map p) 0, zero_comp]
  have nα : f ≫ F.incl.app aY = F.incl.app aw ≫ F.cone.map α := F.incl.naturality α
  have nβ : h ≫ F.incl.app aW = F.incl.app aY ≫ F.cone.map β := F.incl.naturality β
  let j : Y ⟶ F.cone.obj aY := F.incl.app aY
  have ij : IsIso j := iY
  let i : X ⟶ F.cone.obj aw := F.incl.app aw
  let ρ : F.cone.obj aw ⟶ Y := F.cone.map α ≫ inv j
  have hiρ : i ≫ ρ = f := by
    have : i ≫ F.cone.map α = f ≫ j := nα.symm
    simp only [ρ]
    rw [← Category.assoc, this]
    simp
  have hρh : ρ ≫ h = 0 := by
    let jW : Z⟦(1 : ℤ)⟧ ⟶ F.cone.obj aW := F.incl.app aW
    have ijW : IsIso jW := iW
    have e : h ≫ jW = j ≫ F.cone.map β := nβ
    rw [← cancel_mono jW]
    simp only [ρ, Category.assoc, zero_comp, e]
    simp [hz]
  obtain ⟨s, hs⟩ : ∃ s : F.cone.obj aw ⟶ X, ρ = s ≫ f :=
    Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ hT) ρ hρh
  have hwi : w ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ (F.dist aw)
  obtain ⟨t, ht⟩ : ∃ t : Y ⟶ F.cone.obj aw, i = f ≫ t := Triangle.yoneda_exact₂ _ hT i hwi
  refine ⟨t ≫ s, ?_⟩
  rw [Category.assoc, ← hs, ← Category.assoc, ← ht, hiρ]

noncomputable def coneTri (A : Type*) [Category A] [Abelian A] :
    Arrow (CochainComplex A ℤ) ⥤ Triangle (CochainComplex A ℤ) where
  obj φ := CochainComplex.mappingCone.triangle φ.hom
  map {φ ψ} u := CochainComplex.mappingCone.triangleMap φ.hom ψ.hom u.left u.right u.w.symm
  map_id φ := by
    ext1
    · rfl
    · rfl
    · exact CochainComplex.mappingCone.map_id φ.hom
  map_comp {φ ψ χ} u v := by
    ext1
    · rfl
    · rfl
    · exact CochainComplex.mappingCone.map_comp φ.hom ψ.hom χ.hom u.left u.right u.w.symm
        v.left v.right v.w.symm

end OMA_Helpers

open CategoryTheory Limits Pretriangulated OMA.S_mo_187353 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_187353.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ _ _ _
    refine ⟨fun ⟨F⟩ X Y f => regular F f, fun U ⟨e⟩ => ⟨fun F => ?_⟩, fun X Y f hf h => ⟨fun F => ?_⟩⟩
    · obtain ⟨r, hr⟩ := regular F (e.symm 2 : End U)
      let r' : End U := r
      have h2 : (e.symm 2 : End U) * r' * (e.symm 2 : End U) = e.symm 2 := hr
      have h3 := congrArg e h2
      simp only [map_mul, RingEquiv.apply_symm_apply] at h3
      omega
    · obtain ⟨r, hr⟩ := regular F f
      rw [h r] at hr
      simp at hr
      exact hf hr.symm
  · intro _
    refine ⟨fun F => ?_⟩
    let S := DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0
    let g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
    obtain ⟨r, hr⟩ := regular F (S.map g)
    obtain ⟨r', rfl⟩ := S.map_surjective r
    rw [← S.map_comp, ← S.map_comp] at hr
    have h1 := S.map_injective hr
    have h2 : (2 : ℤ) * r'.hom ((2 : ℤ) * 1) = 2 * 1 :=
      congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => k.hom (1 : ℤ)) h1
    have h3 : r'.hom ((2 : ℤ) * 1) = (2 : ℤ) * r'.hom (1 : ℤ) := r'.hom.map_smul (2 : ℤ) (1 : ℤ)
    rw [h3] at h2
    generalize (r'.hom (1 : ℤ)) = m at h2
    change ℤ at m
    change (2 : ℤ) * ((2 : ℤ) * m) = 2 * 1 at h2
    omega
  · intro A _ _ _
    refine ⟨coneTri A ⋙ DerivedCategory.Q.mapTriangle, fun φ =>
      DerivedCategory.mappingCone_triangle_distinguished φ.hom, ⟨?_⟩⟩
    exact NatIso.ofComponents (fun φ => Iso.refl _) (fun {φ ψ} u =>
      (Category.comp_id _).trans (Category.id_comp _).symm)
