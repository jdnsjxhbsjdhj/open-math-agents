import OMAStatements.S_mo_268068
import Mathlib

section
open CategoryTheory Category Grothendieck OMA.S_mo_268068

theorem OMA.solution : type_of% @OMA.S_mo_268068.main := by
  intro J _ C D _
  let G : SectionFamily C D ⥤ Grothendieck C ⥤ D := {
    obj S := functorFrom _ _ S.hom_id S.hom_comp
    map a := ⟨fun X => (a.app X.base).app X.fiber, fun X Y f => by
      have h := congr_app (a.comm f.base) X.fiber
      dsimp [functorFrom] at h ⊢
      simp [reassoc_of% h]⟩ }
  have e : G.FullyFaithful := ⟨fun {S T} a => ⟨fun j => ⟨fun X => a.app ⟨j, X⟩, fun X Y f => by
      simpa [G, functorFrom, ι, S.hom_id, T.hom_id, eqToHom_map] using a.naturality ((ι C j).map f)⟩,
    fun f => by
      ext X
      have h := a.naturality ((ιNatTrans f).app X)
      dsimp [G, functorFrom] at h
      erw [(S.fib _).map_id, (T.fib _).map_id, comp_id, comp_id] at h
      exact h⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨(@Functor.asEquivalence _ _ _ _ G ⟨e.faithful, e.full, ⟨fun F => ⟨⟨fun j => ι C j ⋙ F,
    fun f => Functor.whiskerRight (ιNatTrans f) F, fun j => by
      ext X
      have h : (ιNatTrans (𝟙 j)).app X = eqToHom (by simp) := by rw [eqToHom_eq]; rfl
      simpa [eqToHom_map] using F.congr_map h, fun i j k f g => by
      ext X
      have h : (ιNatTrans (f ≫ g)).app X = (ιNatTrans f).app X ≫
          (ιNatTrans g).app _ ≫ eqToHom (by simp) := by
        dsimp [ιNatTrans, ι]
        erw [eqToHom_eq]
        apply ext _ _ (by simp)
        simp
        erw [(C.map _).toFunctor.map_id, (C.map _).toFunctor.map_id, id_comp,
          id_comp, eqToHom_trans, eqToHom_trans]
        exact (eqToHom_trans _ _).symm
        rfl
      simpa [eqToHom_map] using F.congr_map h⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      have h : (ιNatTrans f.base).app _ ≫ (ι C _).map f.fiber = f := by
        dsimp [ιNatTrans, ι]
        apply ext _ _ (by simp)
        simp
        erw [(C.map _).toFunctor.map_id, id_comp, eqToHom_trans_assoc,
          eqToHom_trans_assoc, eqToHom_refl, id_comp]
      erw [comp_id, id_comp]
      exact (F.map_comp _ _).symm.trans (F.congr_map h)⟩⟩⟩⟩).symm⟩
end
