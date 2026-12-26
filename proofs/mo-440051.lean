import OMAStatements.S_mo_440051

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open OMA.S_mo_440051

theorem OMA.solution : type_of% @OMA.S_mo_440051.main := by
  intro A _ _ _ _ _ _ U u D pair n θ
  let F := heart A
  let T := (F.obj U)⟦(n : ℤ)⟧
  let e (M : A) : (F.obj M ⟶ T) ≃ (F.obj U ⟶ (F.obj (D M))⟦(n : ℤ)⟧) :=
    (((λ_ (F.obj M)).homFromEquiv.symm.trans
      (tensorRightHomEquiv _ (F.obj M) (F.obj (D M)) T)).trans
      (θ.app (F.obj (D M))).homToEquiv).trans u.homFromEquiv.symm
  have formula (M : A) (a : F.obj M ⟶ T) :
      e M a = u.hom ≫ η_ (F.obj M) (F.obj (D M)) ≫ a ▷ (F.obj (D M)) ≫
        θ.hom.app (F.obj (D M)) := by
    change u.hom ≫ ((tensorRightHomEquiv _ (F.obj M) (F.obj (D M)) T)
      ((λ_ (F.obj M)).hom ≫ a)) ≫ θ.hom.app (F.obj (D M)) = _
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
    monoidal
  have add (M : A) (a b : F.obj M ⟶ T) : e M (a + b) = e M a + e M b := by
    simp only [formula, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  let h (M : A) : (F.obj M ⟶ T) ≃+ (F.obj U ⟶ (F.obj (D M))⟦(n : ℤ)⟧) :=
    ⟨e M, add M⟩
  refine ⟨fun M => (Ext.homAddEquiv.trans (h M)).trans Ext.homAddEquiv.symm, ?_⟩
  intro M N f g hg y
  let x := (Ext.mk₀ f).comp y (zero_add n)
  have hxy : x.hom = F.map f ≫ y.hom := by
    unfold x
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  apply Ext.ext
  conv_rhs => rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  change Ext.homAddEquiv (Ext.homAddEquiv.symm (e M x.hom)) =
    Ext.homAddEquiv (Ext.homAddEquiv.symm (e N y.hom)) ≫
      (shiftFunctor _ (n : ℤ)).map (F.map g)
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hxy, formula, formula,
    comp_whiskerRight]
  simp only [Category.assoc]
  rw [← θ.hom.naturality]
  change _ = u.hom ≫ η_ (F.obj N) (F.obj (D N)) ≫ y.hom ▷ (F.obj (D N)) ≫
    T ◁ (F.map g) ≫ θ.hom.app (F.obj (D M))
  rw [← whisker_exchange_assoc, ← Category.assoc (η_ _ _) (F.obj N ◁ F.map g),
    hg, Category.assoc]
