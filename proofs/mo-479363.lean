import OMAStatements.S_mo_479363
import Mathlib
-- ID: mo-479363
-- UTC: 2026-12-25T12:47:52Z
-- SHA: cec84562b3fff59af715d27ee281d6ad2c764c00
-- Model: GPT-6

open CategoryTheory Limits Pretriangulated

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_479363.main := by
  intro C _ _ _ _ _ _ _ P _ F _ _ h
  have hi : P.trW.IsInvertedBy (F ⋙ P.trW.Q) := by
    intro X Y f hf
    obtain ⟨Z, g, k, ht, hz⟩ := hf
    apply Localization.inverts P.trW.Q P.trW (F.map f)
    exact ⟨F.obj Z, F.map g, F.map k ≫ (F.commShiftIso (1 : ℤ)).hom.app X,
      F.map_distinguished _ ht, h Z hz⟩
  let G := Localization.lift (F ⋙ P.trW.Q) hi P.trW.Q
  let := Functor.commShiftOfLocalization P.trW.Q P.trW ℤ (F ⋙ P.trW.Q) G
  let e := Localization.Lifting.iso P.trW.Q P.trW (F ⋙ P.trW.Q) G
  have : NatTrans.CommShift e.hom ℤ := by unfold e; infer_instance
  have := Localization.essSurj_mapArrow P.trW.Q P.trW
  have : G.IsTriangulated := Functor.isTriangulated_of_precomp_iso e
  exact ⟨G, inferInstance, inferInstance, e, inferInstance, G.map_distinguished⟩
