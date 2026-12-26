import OMAStatements.S_mo_492711
import Mathlib

section

open CategoryTheory Limits Pretriangulated

namespace OMA.P_mo_492711

variable {D : Type*} [Category* D] [Preadditive D]

-- transfer of vanishing along an adjunction `F ⊣ G` and an iso `G.obj Y ≅ Z`
lemma tr {C : Type*} [Category* C] [Preadditive C] {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G)
    {L Z : D} {Y : C} (e : G.obj Y ≅ Z) (h : ∀ g : F.obj L ⟶ Y, g = 0) (f : L ⟶ Z) : f = 0 := by
  rw [← cancel_mono e.inv, zero_comp]
  exact (adj.homEquiv _ _).symm.injective ((h _).trans (h _).symm)

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

-- maps from `L` into the shifted middle term vanish when they vanish into the outer terms
lemma tri {T : Triangle D} (hT : T ∈ distTriang D) {L : D} {k : ℤ}
    (hA : ∀ g : L ⟶ T.obj₁⟦k⟧, g = 0) (hC : ∀ g : L ⟶ T.obj₃⟦k⟧, g = 0)
    (f : L ⟶ T.obj₂⟦k⟧) : f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished _ hT k) f (hC _)
  exact hA g ▸ zero_comp

end OMA.P_mo_492711

theorem OMA.solution : type_of% @OMA.S_mo_492711.main := by
  exact ⟨fun t _ _ x y k _ f => t.zero_of_isLE_of_isGE f _ (1 - k) (by omega) ⟨x⟩
      ⟨t.ge_shift 1 k _ (by omega) _ y⟩,
    fun {D} _ _ _ _ _ _ {m} L k M Q z h q => Fin.inductionOn (Fin.last m)
      (((shiftFunctor _ k).map_isZero z).eq_of_tgt · 0)
      fun r ih => let ⟨_, _, _, x⟩ := h r; OMA.P_mo_492711.tri x ih (q r),
    fun t _ p i _ _ q j _ _ w r _ _ _ _ e _ _ _ _ h d l g f =>
      OMA.P_mo_492711.tr i ((p.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e.symm)
        (OMA.P_mo_492711.tri h
          (OMA.P_mo_492711.tr j ((q.commShiftIso (1 : ℤ)).app _) fun x =>
            t.zero_of_isLE_of_isGE x _ 0 (by omega) ⟨l⟩ ⟨t.ge_shift 1 1 0 rfl _ g⟩)
          (OMA.P_mo_492711.tr r ((w.commShiftIso (1 : ℤ)).app _) fun x => d.eq_of_src x 0)) f⟩

end
