import OMAStatements.S_mo_462804

open OMA.S_mo_462804
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

private def intHom {A B : ModuleCat ℤ} (f : A →+ B) : A ⟶ B :=
  ModuleCat.ofHom (X := A) (Y := B)
    { f with
      map_smul' := fun r x => by
        change f (A.isModule.smul r x) = B.isModule.smul r (f x)
        rw [int_smul_eq_zsmul A.isModule, int_smul_eq_zsmul B.isModule, map_zsmul] }

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_462804.main := by
  classical
  constructor
  · intro C _ _ D _ _ F _ _ _ _ _ _ _ _
    constructor
    · intro h X I _ k hk
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      letI := Ext.subsingleton_of_injective X I n
      exact (h X I (n + 1)).surjective.subsingleton
    · intro h X Y n
      induction n generalizing Y with
      | zero =>
        rw [Functor.mapExtAddHom_coe, Ext.mapExactFunctor₀]
        exact Ext.homEquiv₀.symm.bijective.comp
          ((show Function.Bijective (F.map : (X ⟶ Y) → _) from
            ⟨F.map_injective, F.map_surjective⟩).comp Ext.homEquiv₀.bijective)
      | succ n hn =>
        let I : InjectivePresentation Y := Classical.arbitrary _
        let S := ShortComplex.mk _ _ (cokernel.condition I.f)
        letI : Injective S.X₂ := I.injective
        letI := Ext.subsingleton_of_injective X S.X₂ n
        letI : Subsingleton (Ext (F.obj X) (S.map F).X₂ (n + 1)) :=
          h X S.X₂ (n + 1) (Nat.succ_pos n)
        have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
        refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
          (F.mapExtAddHom X S.X₂ n) (F.mapExtAddHom X S.X₃ n) (F.mapExtAddHom X S.X₁ (n + 1))
          ?_ ?_
          ((ShortComplex.ab_exact_iff_function_exact _).mp
            (Ext.covariant_sequence_exact₃' X hS n (n + 1) rfl))
          ((ShortComplex.ab_exact_iff_function_exact _).mp
            (Ext.covariant_sequence_exact₃' (F.obj X) (hS.map F) n (n + 1) rfl))
          (hn _).surjective (hn _)
          (fun x₁ ↦ Ext.covariant_sequence_exact₁ _ hS x₁ (by subsingleton) rfl)
          (fun y₁ ↦ Ext.covariant_sequence_exact₁ _ (hS.map F) y₁ (by subsingleton) rfl)
        · ext x
          change (x.mapExactFunctor F).comp (Ext.mk₀ (F.map S.g)) (add_zero n) =
            (x.comp (Ext.mk₀ S.g) (add_zero n)).mapExactFunctor F
          rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        · ext x
          change (x.mapExactFunctor F).comp (hS.map_of_exact F).extClass (rfl : n + 1 = n + 1) =
            (x.comp hS.extClass (rfl : n + 1 = n + 1)).mapExactFunctor F
          exact ((Ext.mapExactFunctor_comp F x hS.extClass (rfl : n + 1 = n + 1)).trans
            (congrArg (fun e => (x.mapExactFunctor F).comp e (rfl : n + 1 = n + 1))
              (Ext.mapExactFunctor_extClass F hS))).symm
  · let F := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2))
    let M := ModuleCat.of (ZMod 2) (ZMod 2)
    change F.Full ∧ F.Faithful ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      Injective M ∧ ¬ Subsingleton (Ext.{0} (F.obj M) (F.obj M) 1) ∧
      ¬ Function.Surjective (F.mapExtAddHom M M 1)
    have inj : Injective M := by
      constructor
      intro X Y g f hf
      obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
      refine ⟨ModuleCat.ofHom r ≫ g, ?_⟩
      have hh : f ≫ ModuleCat.ofHom r = 𝟙 X := ModuleCat.hom_ext hr
      rw [← Category.assoc, hh, Category.id_comp]
    let A := F.obj M
    let B := ModuleCat.of ℤ (ZMod 4)
    let i : ZMod 2 → ZMod 4 := fun x => (2 * x.val : ℕ)
    let p : ZMod 4 → ZMod 2 := fun x => (x.val : ℕ)
    let iAdd : ZMod 2 →+ ZMod 4 := { toFun := i, map_zero' := by decide, map_add' := by decide }
    let pAdd : ZMod 4 →+ ZMod 2 := { toFun := p, map_zero' := by decide, map_add' := by decide }
    let f : A ⟶ B := intHom iAdd
    let g : B ⟶ A := intHom pAdd
    let S := ShortComplex.mk f g (by
      ext x
      exact (show ∀ x, p (i x) = 0 by decide) x)
    have hS : S.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro x
        exact (show ∀ x, p x = 0 ↔ ∃ y, i y = x by decide) x
      · intro x y
        exact (show ∀ x y, i x = i y → x = y by decide) x y
      · intro x
        exact (show ∀ x, ∃ y, p y = x by decide) x
    have nontriv : ¬ Subsingleton (Ext.{0} A A 1) := by
      intro hs
      obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ A hS (Ext.mk₀ (𝟙 A))
        (rfl : 0 + 1 = 1) (Subsingleton.elim _ _)
      let s := Ext.homEquiv₀ e
      have hs' : s ≫ g = 𝟙 A := by
        rw [← Ext.mk₀_homEquiv₀_apply e, Ext.mk₀_comp_mk₀] at he
        exact Ext.homEquiv₀.symm.injective he
      have hg : p (s (1 : ZMod 2)) = 1 :=
        DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hs') (1 : ZMod 2)
      let one : A := (1 : ZMod 2)
      have hz : A.isModule.smul (2 : ℤ) one = 0 := by
        change (2 : ZMod 2) * 1 = 0
        decide
      have htwo := s.hom.map_smul (2 : ℤ) one
      change s.hom (A.isModule.smul 2 one) = B.isModule.smul 2 (s.hom one) at htwo
      rw [hz, map_zero] at htwo
      exact (show ∀ x : ZMod 4, p x = 1 → (0 : ZMod 4) ≠ (2 : ℤ) • x by decide)
        (s (1 : ZMod 2)) hg htwo
    letI : Injective M := inj
    refine ⟨?_, inferInstance, inferInstance, inferInstance, inj, nontriv, ?_⟩
    · constructor
      intro X Y f
      let map : X ⟶ Y := ModuleCat.ofHom (X := X) (Y := Y)
        { f.hom.toAddMonoidHom with
          map_smul' := fun r x => by
            obtain ⟨a, rfl⟩ := ZMod.intCast_surjective r
            exact f.hom.map_smul a x }
      exact ⟨map, by ext x; rfl⟩
    · intro hs
      letI := Ext.subsingleton_of_injective M M 0
      exact nontriv hs.subsingleton
