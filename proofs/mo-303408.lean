import OMAStatements.S_mo_303408
import Mathlib

namespace OMA_Helpers

open CategoryTheory OMA.S_mo_303408

theorem comp_counit {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) (M : X) :
    fs'.map (comparison adj adj' α M) ≫ adj'.counit.app (aX.obj M) =
      α.app (fd.obj M) ≫ aX.map (adj.counit.app M) := by
  have h : comparison adj adj' α M =
      adj'.homEquiv _ _ (α.app (fd.obj M) ≫ aX.map (adj.counit.app M)) := by
    simp [comparison, Adjunction.homEquiv_unit]
  rw [h]
  exact (adj'.homEquiv_counit _ _ _).symm.trans ((adj'.homEquiv _ _).symm_apply_apply _)

theorem hom_ext {X Y : Type 1} [Category.{0} X] [Category.{0} Y]
    {F : Y ⥤ X} {G : X ⥤ Y} (adj : F ⊣ G) {A : Y} {B : X} (u v : A ⟶ G.obj B)
    (h : F.map u ≫ adj.counit.app B = F.map v ≫ adj.counit.app B) : u = v := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h]

theorem direct_counit {X Y Z : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adjf : fs ⊣ fd) {gs : Z ⥤ Y} {gd : Y ⥤ Z} (adjg : gs ⊣ gd)
    {hs : Z ⥤ X} {hd : X ⥤ Z} (adjh : hs ⊣ hd) (ε : gs ⋙ fs ≅ hs) (M : X) :
    fs.map (gs.map ((directIso adjf adjg adjh ε).hom.app M)) ≫
      fs.map (adjg.counit.app (fd.obj M)) ≫ adjf.counit.app M =
      ε.hom.app (hd.obj M) ≫ adjh.counit.app M := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (adjh.ofNatIsoLeft ε.symm) (adjg.comp adjf) M
  have h2 : (adjh.ofNatIsoLeft ε.symm).counit.app M =
      ε.hom.app (hd.obj M) ≫ adjh.counit.app M := by
    simp [Adjunction.ofNatIsoLeft, Adjunction.mkOfHomEquiv, Adjunction.homEquiv_counit,
      Adjunction.equivHomsetLeftOfNatIso]
  rw [h2] at h
  rw [← h]
  simp [directIso]

theorem comp_nat {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) {M N : X} (u : M ⟶ N) :
    aY.map (fd.map u) ≫ comparison adj adj' α N = comparison adj adj' α M ≫ fd'.map (aX.map u) := by
  apply hom_ext adj'
  have n := α.naturality (fd.map u)
  dsimp at n
  have c := adj'.counit.naturality (aX.map u)
  dsimp at c
  have c2 := adj.counit.naturality u
  dsimp at c2
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, comp_counit, c,
    reassoc_of% (comp_counit adj adj' α M), reassoc_of% n, ← aX.map_comp, ← aX.map_comp, c2]

end OMA_Helpers

open CategoryTheory OMA.S_mo_303408 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_303408.main := by
  intro X Y Z X' Y' Z' _ _ _ _ _ _ aX aY aZ fs fd adjf fs' fd' adjf' α
  refine ⟨fun M N u => comp_nat adjf adjf' α u, ?_, ?_, ?_⟩
  · intro b
    constructor
    · intro h M
      apply hom_ext adjf'
      rw [h, comp_counit]
    · intro h M
      rw [h, comp_counit]
  · intro W W' _ _ aW T T' τ M N u
    have n := τ.naturality u
    dsimp at n
    rw [reassoc_of% (comp_nat adjf adjf' α (T.map u)), Category.assoc, ← fd'.map_comp,
      ← fd'.map_comp, n]
  · intro gs gd adjg gs' gd' adjg' hs hd adjh hs' hd' adjh' ε ε' αg αh H M
    apply hom_ext adjg'
    apply hom_ext adjf'
    have e1 := direct_counit adjf' adjg' adjh' ε' (aX.obj M)
    have e2 := direct_counit adjf adjg adjh ε M
    have n1 := ε'.hom.naturality (comparison adjh adjh' αh M)
    have n2 := αg.naturality ((directIso adjf adjg adjh ε).hom.app M)
    have n3 := α.naturality (gs.map ((directIso adjf adjg adjh ε).hom.app M))
    have n4 := α.naturality (adjg.counit.app (fd.obj M))
    have n5 := adjg'.counit.naturality (comparison adjf adjf' α M)
    dsimp at n1 n2 n3 n4 n5
    have cg := comp_counit adjg adjg' αg (fd.obj M)
    have L : fs'.map (gs'.map (comparison adjh adjh' αh M ≫
        (directIso adjf' adjg' adjh' ε').hom.app (aX.obj M)) ≫
        adjg'.counit.app (fd'.obj (aX.obj M))) ≫ adjf'.counit.app (aX.obj M) =
        fs'.map (αg.app (hd.obj M)) ≫ α.app (gs.obj (hd.obj M)) ≫
          aX.map (ε.hom.app (hd.obj M) ≫ adjh.counit.app M) := by
      simp only [Functor.map_comp, Category.assoc]
      rw [e1, reassoc_of% n1, comp_counit, reassoc_of% (H (hd.obj M))]
    have R : gs'.map (aZ.map ((directIso adjf adjg adjh ε).hom.app M) ≫
        comparison adjg adjg' αg (fd.obj M) ≫ gd'.map (comparison adjf adjf' α M)) ≫
        adjg'.counit.app (fd'.obj (aX.obj M)) =
        αg.app (hd.obj M) ≫ aY.map (gs.map ((directIso adjf adjg adjh ε).hom.app M)) ≫
          aY.map (adjg.counit.app (fd.obj M)) ≫ comparison adjf adjf' α M := by
      simp only [Functor.map_comp, Category.assoc]
      rw [n5, reassoc_of% cg, reassoc_of% n2]
    rw [L, R, ← e2]
    simp only [Functor.map_comp, Category.assoc]
    rw [comp_counit, reassoc_of% n4, reassoc_of% n3]
