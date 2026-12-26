import Mathlib

/-!
# Comparison maps between direct images are natural and compatible with composition for formal reasons

Source: https://mathoverflow.net/questions/303408
Credit: @Kay0k1

The post considers the comparison map from the analytification of a direct image of M to the analytic direct image of the
analytification of M, given by a composition of many maps.  It asks whether naturality in M and compatibility with a
composition f ∘ g of morphisms have to be checked by hand, and which way of defining the maps makes them automatic.
main gives an answer for maps defined by adjunction.

* X, Y, Z are categories of sheaves on the algebraic side and X', Y', Z' on the analytic side, for morphisms
  X → Y → Z of varieties.  aX, aY, aZ are the analytification functors.
* fs, gs, hs are the inverse images for X → Y, Y → Z and X → Z, and fd, gd, hd are the direct images, their right adjoints.
  Primes mark the analytic versions.
* α is the comparison map between inverse images.  It is usually given by a simple formula.
* comparison is the composition of the unit, the image of α and the image of the counit, for each object M.
* directIso is the isomorphism between the direct image for the composite and the composite of direct images that comes from
  the isomorphism of inverse images and the uniqueness of right adjoints.
-/

namespace OMA.S_mo_303408

open CategoryTheory

/-- The comparison map aY (f_* M) ⟶ f'_* (aX M), defined for each object M. -/
def comparison {X Y X' Y' : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} X'] [Category.{0} Y']
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adj : fs ⊣ fd) {fs' : Y' ⥤ X'} {fd' : X' ⥤ Y'} (adj' : fs' ⊣ fd')
    {aX : X ⥤ X'} {aY : Y ⥤ Y'} (α : aY ⋙ fs' ⟶ fs ⋙ aX) (M : X) : aY.obj (fd.obj M) ⟶ fd'.obj (aX.obj M) :=
  adj'.unit.app (aY.obj (fd.obj M)) ≫ fd'.map (α.app (fd.obj M)) ≫ fd'.map (aX.map (adj.counit.app M))

/-- The isomorphism (g ∘ f)_* ≅ g_* f_* given by an isomorphism of the inverse images. -/
def directIso {X Y Z : Type 1} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    {fs : Y ⥤ X} {fd : X ⥤ Y} (adjf : fs ⊣ fd) {gs : Z ⥤ Y} {gd : Y ⥤ Z} (adjg : gs ⊣ gd)
    {hs : Z ⥤ X} {hd : X ⥤ Z} (adjh : hs ⊣ hd) (ε : gs ⋙ fs ≅ hs) : hd ≅ fd ⋙ gd :=
  (adjh.ofNatIsoLeft ε.symm).rightAdjointUniq (adjg.comp adjf)

theorem main :
    ∀ (X Y Z X' Y' Z' : Type 1) [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
      [Category.{0} X'] [Category.{0} Y'] [Category.{0} Z']
      (aX : X ⥤ X') (aY : Y ⥤ Y') (aZ : Z ⥤ Z')
      (fs : Y ⥤ X) (fd : X ⥤ Y) (adjf : fs ⊣ fd) (fs' : Y' ⥤ X') (fd' : X' ⥤ Y') (adjf' : fs' ⊣ fd')
      (α : aY ⋙ fs' ⟶ fs ⋙ aX),
      -- the comparison map is natural in M
      (∀ (M N : X) (u : M ⟶ N),
        aY.map (fd.map u) ≫ comparison adjf adjf' α N = comparison adjf adjf' α M ≫ fd'.map (aX.map u)) ∧
      -- it is the only family of maps, natural or not, whose adjoint is the simple map given by α and the counit
      (∀ b : ∀ M : X, aY.obj (fd.obj M) ⟶ fd'.obj (aX.obj M),
        (∀ M, fs'.map (b M) ≫ adjf'.counit.app (aX.obj M) = α.app (fd.obj M) ≫ aX.map (adjf.counit.app M)) ↔
          ∀ M, b M = comparison adjf adjf' α M) ∧
      -- it stays natural if a transfer functor T, such as the tensor product with a transfer module, is applied first
      (∀ (W W' : Type 1) [Category.{0} W] [Category.{0} W'] (aW : W ⥤ W') (T : W ⥤ X) (T' : W' ⥤ X')
        (τ : T ⋙ aX ⟶ aW ⋙ T') (M N : W) (u : M ⟶ N),
        aY.map (fd.map (T.map u)) ≫ comparison adjf adjf' α (T.obj N) ≫ fd'.map (τ.app N) =
          (comparison adjf adjf' α (T.obj M) ≫ fd'.map (τ.app M)) ≫ fd'.map (T'.map (aW.map u))) ∧
      -- if the maps α are compatible with composition, so are the comparison maps of direct images
      (∀ (gs : Z ⥤ Y) (gd : Y ⥤ Z) (adjg : gs ⊣ gd) (gs' : Z' ⥤ Y') (gd' : Y' ⥤ Z') (adjg' : gs' ⊣ gd')
        (hs : Z ⥤ X) (hd : X ⥤ Z) (adjh : hs ⊣ hd) (hs' : Z' ⥤ X') (hd' : X' ⥤ Z') (adjh' : hs' ⊣ hd')
        (ε : gs ⋙ fs ≅ hs) (ε' : gs' ⋙ fs' ≅ hs')
        (αg : aZ ⋙ gs' ⟶ gs ⋙ aY) (αh : aZ ⋙ hs' ⟶ hs ⋙ aX),
        (∀ N : Z, ε'.hom.app (aZ.obj N) ≫ αh.app N =
          fs'.map (αg.app N) ≫ α.app (gs.obj N) ≫ aX.map (ε.hom.app N)) →
        ∀ M : X, comparison adjh adjh' αh M ≫ (directIso adjf' adjg' adjh' ε').hom.app (aX.obj M) =
          aZ.map ((directIso adjf adjg adjh ε).hom.app M) ≫ comparison adjg adjg' αg (fd.obj M) ≫
            gd'.map (comparison adjf adjf' α M)) := by
  sorry

end OMA.S_mo_303408
