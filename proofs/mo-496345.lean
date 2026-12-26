import OMAStatements.S_mo_496345

open CategoryTheory MonoidalCategory MonoidalLeftAction OMA.S_mo_496345

namespace OMAaux496345

lemma refl_equiv (C M : Type 1) [Category.{0} C] [MonoidalCategory C] [Category.{0} M]
    (a : MonoidalLeftAction C M) : ModuleEquivalent C M M a a := by
  refine ⟨CategoryTheory.Equivalence.refl, ⟨?_⟩⟩
  exact
    { μₗ := fun c d => 𝟙 (c ⊙ₗ d)
      μₗ_naturality_left := fun f d => by
        change f ⊵ₗ d ≫ 𝟙 _ = 𝟙 _ ≫ f ⊵ₗ d
        rw [Category.comp_id, Category.id_comp]
      μₗ_naturality_right := fun c _ _ f => by
        change c ⊴ₗ f ≫ 𝟙 _ = 𝟙 _ ≫ c ⊴ₗ f
        rw [Category.comp_id, Category.id_comp]
      μₗ_associativity := fun c c' d => by
        change 𝟙 _ ≫ (αₗ c c' d).hom = (αₗ c c' d).hom ≫ c ⊴ₗ 𝟙 _ ≫ 𝟙 _
        rw [actionHomRight_id, Category.comp_id, Category.id_comp, Category.comp_id]
      μₗ_unitality := fun d => by
        change (λₗ d).hom = 𝟙 _ ≫ (λₗ d).hom
        rw [Category.id_comp]
      δₗ := fun c d => 𝟙 (c ⊙ₗ d)
      δₗ_naturality_left := fun f d => by
        change f ⊵ₗ d ≫ 𝟙 _ = 𝟙 _ ≫ f ⊵ₗ d
        rw [Category.comp_id, Category.id_comp]
      δₗ_naturality_right := fun c _ _ f => by
        change c ⊴ₗ f ≫ 𝟙 _ = 𝟙 _ ≫ c ⊴ₗ f
        rw [Category.comp_id, Category.id_comp]
      δₗ_associativity := fun c c' d => by
        change 𝟙 _ ≫ (αₗ c c' d).hom = (αₗ c c' d).hom ≫ 𝟙 _ ≫ c ⊴ₗ 𝟙 _
        rw [actionHomRight_id, Category.comp_id, Category.id_comp, Category.comp_id]
      δₗ_unitality_inv := fun d => by
        change (λₗ d).inv = (λₗ d).inv ≫ 𝟙 _
        rw [Category.comp_id]
      μₗ_comp_δₗ := fun c d => Category.comp_id _
      δₗ_comp_μₗ := fun c d => Category.comp_id _ }

/-- X |-> X n is a module functor -/
def rightLinear {C N : Type 1} [Category.{0} C] [MonoidalCategory C] [Category.{0} N]
    [MonoidalLeftAction C N] (n : N) : (actionRight C n).LeftLinear C where
  μₗ c d := (αₗ c d n).inv
  μₗ_naturality_left {c c'} f d := by
    change f ⊵ₗ (d ⊙ₗ n) ≫ (αₗ c' d n).inv = (αₗ c d n).inv ≫ (f ▷ d) ⊵ₗ n
    rw [whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  μₗ_naturality_right c {d d'} f := by
    change c ⊴ₗ (f ⊵ₗ n) ≫ (αₗ c d' n).inv = (αₗ c d n).inv ≫ (c ◁ f) ⊵ₗ n
    rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  μₗ_associativity c c' d := by
    change (αₗ (c ⊗ c') d n).inv ≫ (α_ c c' d).hom ⊵ₗ n =
      (αₗ c c' (d ⊙ₗ n)).hom ≫ c ⊴ₗ (αₗ c' d n).inv ≫ (αₗ c (c' ⊗ d) n).inv
    have h := associator_actionHom c c' d n
    rw [Iso.inv_comp_eq, ← cancel_mono (αₗ c (c' ⊗ d) n).hom,
      ← cancel_mono (c ⊴ₗ (αₗ c' d n).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h, ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, Category.comp_id]
  μₗ_unitality d := by
    change (λₗ (d ⊙ₗ n)).hom = (αₗ (𝟙_ C) d n).inv ≫ (λ_ d).hom ⊵ₗ n
    rw [leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  δₗ c d := (αₗ c d n).hom
  δₗ_naturality_left {c c'} f d := by
    change (f ▷ d) ⊵ₗ n ≫ (αₗ c' d n).hom = (αₗ c d n).hom ≫ f ⊵ₗ (d ⊙ₗ n)
    rw [whiskerRight_actionHomLeft]
    simp
  δₗ_naturality_right c {d d'} f := by
    change (c ◁ f) ⊵ₗ n ≫ (αₗ c d' n).hom = (αₗ c d n).hom ≫ c ⊴ₗ (f ⊵ₗ n)
    rw [whiskerLeft_actionHomLeft]
    simp
  δₗ_associativity c c' d := by
    change (αₗ (c ⊗ c') d n).hom ≫ (αₗ c c' (d ⊙ₗ n)).hom =
      (α_ c c' d).hom ⊵ₗ n ≫ (αₗ c (c' ⊗ d) n).hom ≫ c ⊴ₗ (αₗ c' d n).hom
    exact (associator_actionHom c c' d n).symm
  δₗ_unitality_inv d := by
    change (λₗ (d ⊙ₗ n)).inv = (λ_ d).inv ⊵ₗ n ≫ (αₗ (𝟙_ C) d n).hom
    have h : (λ_ d).hom ⊵ₗ n = (αₗ (𝟙_ C) d n).hom ≫ (λₗ (d ⊙ₗ n)).hom :=
      leftUnitor_actionHom d n
    have h' : (λ_ d).inv ⊵ₗ n ≫ (λ_ d).hom ⊵ₗ n = 𝟙 _ := by
      rw [← comp_actionHomLeft, Iso.inv_hom_id, id_actionHomLeft]
    rw [h, ← Category.assoc] at h'
    exact (Iso.eq_comp_inv _).mpr h' |>.trans (Category.id_comp _) |>.symm
  μₗ_comp_δₗ c d := (αₗ c d n).inv_hom_id
  δₗ_comp_μₗ c d := (αₗ c d n).hom_inv_id

lemma criterion (C N : Type 1) [Category.{0} C] [MonoidalCategory C] [Category.{0} N]
    [MonoidalLeftAction C N] : ModuleEquivalent C C N inferInstance inferInstance ↔
      ∃ n : N, (actionRight C n).IsEquivalence := by
  constructor
  · rintro ⟨e, ⟨h⟩⟩
    refine ⟨e.functor.obj (𝟙_ C), ?_⟩
    have i : actionRight C (e.functor.obj (𝟙_ C)) ≅ e.functor :=
      NatIso.ofComponents
        (fun X => Functor.LeftLinear.μₗIso e.functor X (𝟙_ C) ≪≫ e.functor.mapIso (ρ_ X))
        (fun {X Y} f => by
          change f ⊵ₗ e.functor.obj (𝟙_ C) ≫
              (Functor.LaxLeftLinear.μₗ e.functor Y (𝟙_ C) ≫ e.functor.map (ρ_ Y).hom) =
            (Functor.LaxLeftLinear.μₗ e.functor X (𝟙_ C) ≫ e.functor.map (ρ_ X).hom) ≫
              e.functor.map f
          rw [← Category.assoc, Functor.LaxLeftLinear.μₗ_naturality_left, Category.assoc,
            Category.assoc, ← e.functor.map_comp, ← e.functor.map_comp]
          congr 2
          exact rightUnitor_naturality f)
    exact Functor.isEquivalence_of_iso i.symm
  · rintro ⟨n, hn⟩
    exact ⟨(actionRight C n).asEquivalence, ⟨rightLinear n⟩⟩

section counterexample
variable (B : Type) [CommGroup B]

noncomputable def signHom : ℤˣ →* End (𝟙_ (FGModuleCat ℂ)) :=
  (Int.castRingHom (End (𝟙_ (FGModuleCat ℂ)))).toMonoidHom.comp (Units.coeHom ℤ)

/-- the sign character of the second factor -/
noncomputable def sgn : FDRep ℂ (B × ℤˣ) :=
  { V := 𝟙_ (FGModuleCat ℂ)
    ρ := signHom.comp (MonoidHom.snd B ℤˣ) }

noncomputable def sgnRes : (Action.res _ (forgetSign B)).obj (sgn B) ≅ 𝟙_ (FDRep ℂ (B × ℤˣ)) :=
  Action.mkIso (Iso.refl _) (fun g => by
    have h : ((Action.res _ (forgetSign B)).obj (sgn B)).ρ g = 𝟙 _ := map_one signHom
    rw [h]
    rfl)

lemma sgn_not_unit (i : sgn B ≅ 𝟙_ (FDRep ℂ (B × ℤˣ))) : False := by
  let f : 𝟙_ (FGModuleCat ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) := i.hom.hom
  let f' : 𝟙_ (FGModuleCat ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) := i.inv.hom
  let r : 𝟙_ (FGModuleCat ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) := Action.ρ (sgn B) (1, -1)
  have h : r ≫ f = f ≫ 𝟙 _ := i.hom.comm (1, -1)
  have hf : f ≫ f' = 𝟙 _ := Action.hom_inv_hom i
  have h2 : r = 𝟙 _ := by
    calc r = r ≫ (f ≫ f') := by rw [hf, Category.comp_id]
      _ = (r ≫ f) ≫ f' := (Category.assoc _ _ _).symm
      _ = 𝟙 _ := by rw [h, Category.comp_id, hf]
  have h3 : r = (-1 : End (𝟙_ (FGModuleCat ℂ))) := by
    change ((((-1 : ℤˣ) : ℤ)) : End (𝟙_ (FGModuleCat ℂ))) = -1
    simp
  rw [h3] at h2
  have h4 : (-1 : ℂ) = 1 :=
    congrArg (fun f : 𝟙_ (FGModuleCat ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) => f.hom.hom (1 : ℂ)) h2
  norm_num at h4

lemma not_equiv : ¬ ModuleEquivalent (FDRep ℂ (B × ℤˣ)) (FDRep ℂ (B × ℤˣ)) (FDRep ℂ (B × ℤˣ))
    (actVia (MonoidHom.id (B × ℤˣ))) (actVia (forgetSign B)) := by
  rintro ⟨e, ⟨h⟩⟩
  let U : FDRep ℂ (B × ℤˣ) := 𝟙_ _
  have i1 : (Action.res _ (forgetSign B)).obj (sgn B) ⊗ e.functor.obj U ≅
      e.functor.obj (sgn B ⊗ U) :=
    @Functor.LeftLinear.μₗIso _ _ _ _ e.functor _ _ _ (actVia (MonoidHom.id (B × ℤˣ)))
      (actVia (forgetSign B)) h (sgn B) U
  have i2 : e.functor.obj (sgn B) ≅ e.functor.obj U :=
    e.functor.mapIso (ρ_ (sgn B)).symm ≪≫ i1.symm ≪≫
      whiskerRightIso (sgnRes B) (e.functor.obj U) ≪≫ λ_ (e.functor.obj U)
  exact sgn_not_unit B (e.functor.preimageIso i2)

end counterexample

end OMAaux496345

open OMAaux496345 in
theorem OMA.solution : type_of% @OMA.S_mo_496345.main := by
  refine ⟨fun B _ _ => ⟨fun X Y => ⟨rfl, rfl⟩, ?_, not_equiv B⟩, fun C N _ _ _ _ => criterion C N⟩
  have h : (MonoidHom.fst B ℤˣ).comp (forgetSign B) = MonoidHom.fst B ℤˣ := rfl
  rw [h]
  exact refl_equiv _ _ _
