import OMAStatements.S_mo_464815

open CategoryTheory AlgebraicGeometry Limits OMA.S_mo_464815

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}

-- Finite type transfers along an isomorphism: push each local generating family along it.
theorem fti {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (e : M ≅ N) (h : M.IsFiniteType) : N.IsFiniteType :=
  have ⟨d, hd⟩ := h.1
  { exists_localGeneratorsData := ⟨{ d with generators i := (d.generators i).ofEpi ((SheafOfModules.overFunctor R (d.X i)).map e.hom) }, { isFiniteType i := have := hd.1 i; inferInstance }⟩ }

theorem coh {V : Scheme.{u}} {M N : SheafOfModules.{u} V.ringCatSheaf} (e : M ≅ N) (h : CoherentOnScheme M) : CoherentOnScheme N :=
  ⟨fti e h.1, fun U n g => fti (kernelCompMono g ((SheafOfModules.overFunctor _ U).mapIso e).inv) (h.2 U n _)⟩

-- The comparison iso comes from the sheafification counit and composition of pushforwards.
theorem OMA.solution : type_of% @OMA.S_mo_464815.main := by
  intro C D _ _ J K R S f _ _ φ V v F h
  let e := (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (SheafOfModules.pushforward φ.hom) (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit)) (restrict v) ≪≫ SheafOfModules.pushforwardComp v.rings.hom φ.hom).app F
  exact ⟨⟨e⟩, coh e.symm h⟩
