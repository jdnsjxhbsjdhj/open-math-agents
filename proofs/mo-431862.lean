import OMAStatements.S_mo_431862

open CategoryTheory OMA.S_mo_431862

universe w v u

theorem OMA.S_mo_431862.Eqv.Hom.ext {n : ℕ} {C : Type u} [Category.{v} C] {a : CycAction n C}
    {A B : Eqv a} {x y : Eqv.Hom A B} (h : x.f = y.f) : x = y := by
  cases x
  cases y
  cases h
  rfl

section basics
variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {n : ℕ}

lemma iterMap_nat (φ : C ⥤ C) {A B : C} (θ : A ⟶ φ.obj A) (η : B ⟶ φ.obj B) (f : A ⟶ B)
    (h : θ ≫ φ.map f = f ≫ η) (m : ℕ) :
    iterMap φ θ m ≫ (iter φ m).map f = f ≫ iterMap φ η m := by
  induction m with
  | zero =>
    show 𝟙 A ≫ f = f ≫ 𝟙 B
    simp
  | succ m ih =>
    show (θ ≫ φ.map (iterMap φ θ m)) ≫ φ.map ((iter φ m).map f) = f ≫ η ≫ φ.map (iterMap φ η m)
    rw [Category.assoc, ← Functor.map_comp, ih, Functor.map_comp, ← Category.assoc, h, Category.assoc]

lemma iterMap_push {φ : C ⥤ C} {φ' : C' ⥤ C'} {F : C ⥤ C'} (σ : φ ⋙ F ⟶ F ⋙ φ') {A : C}
    (θ : A ⟶ φ.obj A) (m : ℕ) :
    iterMap φ' (F.map θ ≫ σ.app A) m = F.map (iterMap φ θ m) ≫ iterNat σ A m := by
  induction m with
  | zero =>
    show 𝟙 _ = F.map (𝟙 A) ≫ 𝟙 _
    simp
  | succ m ih =>
    show (F.map θ ≫ σ.app A) ≫ φ'.map (iterMap φ' (F.map θ ≫ σ.app A) m) =
      F.map (θ ≫ φ.map (iterMap φ θ m)) ≫ σ.app ((iter φ m).obj A) ≫ φ'.map (iterNat σ A m)
    have h : F.map (φ.map (iterMap φ θ m)) ≫ σ.app ((iter φ m).obj A) =
      σ.app A ≫ φ'.map (F.map (iterMap φ θ m)) := σ.naturality (iterMap φ θ m)
    rw [ih, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (F.map (φ.map _)), h]
    simp only [Category.assoc]

lemma iterNat_nat {φ : C ⥤ C} {φ' : C' ⥤ C'} {F : C ⥤ C'} (σ : φ ⋙ F ⟶ F ⋙ φ') {A B : C}
    (f : A ⟶ B) (m : ℕ) :
    F.map ((iter φ m).map f) ≫ iterNat σ B m = iterNat σ A m ≫ (iter φ' m).map (F.map f) := by
  induction m with
  | zero =>
    show F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    simp
  | succ m ih =>
    show F.map (φ.map ((iter φ m).map f)) ≫ σ.app _ ≫ φ'.map (iterNat σ B m) =
      (σ.app _ ≫ φ'.map (iterNat σ A m)) ≫ φ'.map ((iter φ' m).map (F.map f))
    have h : F.map (φ.map ((iter φ m).map f)) ≫ σ.app ((iter φ m).obj B) =
      σ.app ((iter φ m).obj A) ≫ φ'.map (F.map ((iter φ m).map f)) := σ.naturality _
    rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp, ih, Functor.map_comp]

lemma iterNat_iso {φ : C ⥤ C} {φ' : C' ⥤ C'} {F : C ⥤ C'} (σ : φ ⋙ F ⟶ F ⋙ φ') [IsIso σ] (A : C)
    (m : ℕ) : IsIso (iterNat σ A m) := by
  induction m with
  | zero => exact inferInstanceAs (IsIso (𝟙 _))
  | succ m ih =>
    have : IsIso (σ.app ((iter φ m).obj A)) := inferInstance
    exact inferInstanceAs (IsIso (σ.app ((iter φ m).obj A) ≫ φ'.map (iterNat σ A m)))

/-- The functor on equivariant objects given by a coherent isomorphism. -/
def lift (a : CycAction n C) (a' : CycAction n C') (F : C ⥤ C') (σ : a.φ ⋙ F ≅ F ⋙ a'.φ)
    (h : Coherent a a' F σ) : Eqv a ⥤ Eqv a' where
  obj A := ⟨F.obj A.obj, F.mapIso A.θ ≪≫ σ.app A.obj, by
    show iterMap a'.φ (F.map A.θ.hom ≫ σ.hom.app A.obj) n ≫ _ = _
    rw [iterMap_push, Category.assoc, h, ← Functor.map_comp, A.cocycle, CategoryTheory.Functor.map_id]⟩
  map {A B} f := ⟨F.map f.f, by
    show (F.map A.θ.hom ≫ σ.hom.app A.obj) ≫ a'.φ.map (F.map f.f) =
      F.map f.f ≫ F.map B.θ.hom ≫ σ.hom.app B.obj
    have e : F.map (a.φ.map f.f) ≫ σ.hom.app B.obj = σ.hom.app A.obj ≫ a'.φ.map (F.map f.f) :=
      σ.hom.naturality f.f
    rw [Category.assoc, ← e, ← Category.assoc, ← Functor.map_comp, f.comm, Functor.map_comp,
      Category.assoc]⟩
  map_id A := Eqv.Hom.ext (F.map_id _)
  map_comp f g := Eqv.Hom.ext (F.map_comp _ _)

lemma lift_equiv (a : CycAction n C) (a' : CycAction n C') (F : C ⥤ C') [F.IsEquivalence]
    (σ : a.φ ⋙ F ≅ F ⋙ a'.φ) (h : Coherent a a' F σ) : (lift a a' F σ h).IsEquivalence where
  faithful := ⟨fun {A B f g} hfg => Eqv.Hom.ext (F.map_injective (congrArg Eqv.Hom.f hfg))⟩
  full := ⟨fun {A B} g => by
    obtain ⟨f, hf⟩ := F.map_surjective (show F.obj A.obj ⟶ F.obj B.obj from g.f)
    refine ⟨⟨f, ?_⟩, Eqv.Hom.ext hf⟩
    apply F.map_injective
    have hg : (F.map A.θ.hom ≫ σ.hom.app A.obj) ≫ a'.φ.map (F.map f) =
      F.map f ≫ F.map B.θ.hom ≫ σ.hom.app B.obj := by rw [hf]; exact g.comm
    have e : F.map (a.φ.map f) ≫ σ.hom.app B.obj =
      σ.hom.app A.obj ≫ a'.φ.map (F.map f) := σ.hom.naturality _
    rw [← cancel_mono (σ.hom.app B.obj), Functor.map_comp, Functor.map_comp,
      Category.assoc, e, ← Category.assoc, hg, Category.assoc]⟩
  essSurj := ⟨fun B => by
    let A := F.objPreimage B.obj
    let i : F.obj A ≅ B.obj := F.objObjPreimageIso B.obj
    let η : F.obj A ≅ F.obj (a.φ.obj A) := i ≪≫ B.θ ≪≫ (a'.φ.mapIso i).symm ≪≫ (σ.app A).symm
    let θ : A ≅ a.φ.obj A := F.preimageIso η
    have hθ : F.map θ.hom = η.hom := F.map_preimage _
    have e1 : (F.map θ.hom ≫ σ.hom.app A) ≫ a'.φ.map i.hom = i.hom ≫ B.θ.hom := by
      rw [hθ]
      show ((i.hom ≫ B.θ.hom ≫ a'.φ.map i.inv ≫ σ.inv.app A) ≫ σ.hom.app A) ≫ a'.φ.map i.hom = _
      simp only [Category.assoc]
      rw [← Category.assoc (σ.inv.app A), Iso.inv_hom_id_app]
      erw [Category.id_comp]
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    refine ⟨⟨A, θ, ?_⟩, ⟨⟨⟨i.hom, e1⟩, ⟨i.inv, ?_⟩, Eqv.Hom.ext i.hom_inv_id, Eqv.Hom.ext i.inv_hom_id⟩⟩⟩
    · apply F.map_injective
      have e2 := iterMap_nat a'.φ _ _ i.hom e1 n
      rw [Functor.map_comp, ← h, ← Category.assoc, ← iterMap_push, ← cancel_mono i.hom]
      have e3 : (iter a'.φ n).map i.hom ≫ a'.τ.hom.app B.obj = a'.τ.hom.app (F.obj A) ≫ i.hom :=
        a'.τ.hom.naturality i.hom
      rw [Category.assoc, ← e3, ← Category.assoc, e2, Category.assoc, B.cocycle, CategoryTheory.Functor.map_id]
      simp
    · show B.θ.hom ≫ a'.φ.map i.inv = i.inv ≫ F.map θ.hom ≫ σ.hom.app A
      rw [← cancel_epi i.hom, ← Category.assoc, ← e1, Category.assoc, ← Functor.map_comp,
        i.hom_inv_id, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm⟩

/-- The generator acts by an equivalence. -/
lemma gen_equiv (hn : n ≠ 0) (a : CycAction n C) : a.φ.IsEquivalence := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have com : ∀ j, Nonempty (a.φ ⋙ iter a.φ j ≅ iter a.φ j ⋙ a.φ) := by
    intro j
    induction j with
    | zero => exact ⟨Iso.refl _⟩
    | succ j ih =>
      obtain ⟨e⟩ := ih
      exact ⟨Functor.isoWhiskerRight e a.φ⟩
  obtain ⟨e⟩ := com m
  have τ : iter a.φ m ⋙ a.φ ≅ 𝟭 C := a.τ
  exact (CategoryTheory.Equivalence.mk a.φ (iter a.φ m) (e ≪≫ τ).symm τ).isEquivalence_functor
end basics

section linear
variable {k : Type w} [Field k] {C C' : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Category.{v} C'] [Preadditive C'] [Linear k C'] {n : ℕ}

/-- Scaling a natural isomorphism. -/
def scale {F G : C ⥤ C'} (r : k) (hr : r ≠ 0) (σ : F ≅ G) : F ≅ G :=
  NatIso.ofComponents (fun A => ⟨r • σ.hom.app A, r⁻¹ • σ.inv.app A, by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
        Iso.hom_inv_id_app], by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr, one_smul,
        Iso.inv_hom_id_app]⟩) (fun f => by
      show F.map f ≫ (r • _) = (r • _) ≫ G.map f
      rw [Linear.smul_comp, Linear.comp_smul, σ.hom.naturality])

lemma scale_app {F G : C ⥤ C'} (r : k) (hr : r ≠ 0) (σ : F ≅ G) (A : C) :
    (scale r hr σ).hom.app A = r • σ.hom.app A := rfl

lemma iterNat_smul {φ : C ⥤ C} {φ' : C' ⥤ C'} [φ'.Additive] [φ'.Linear k] {F : C ⥤ C'}
    (σ σ' : φ ⋙ F ⟶ F ⋙ φ') (r : k) (h : ∀ A, σ'.app A = r • σ.app A) (A : C) (m : ℕ) :
    iterNat σ' A m = r ^ m • iterNat σ A m := by
  induction m with
  | zero =>
    show 𝟙 _ = r ^ 0 • 𝟙 _
    rw [pow_zero]
    exact (one_smul k _).symm
  | succ m ih =>
    show σ'.app _ ≫ φ'.map (iterNat σ' A m) = r ^ (m + 1) • (σ.app _ ≫ φ'.map (iterNat σ A m))
    rw [ih, h, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ']

omit [Linear k C'] in
lemma iso_zero {X Y : C'} (i : X ≅ Y) (h : 𝟙 X = 0) : 𝟙 Y = 0 := by
  rw [← i.inv_hom_id, ← Category.id_comp i.hom, h, Limits.zero_comp, Limits.comp_zero]

lemma conj_scalar {X Y : C'} (i : X ≅ Y) (d : X ⟶ X) (c : k) (h : i.inv ≫ d ≫ i.hom = c • 𝟙 Y) :
    d = c • 𝟙 X := by
  have h2 := congrArg (fun g => i.hom ≫ g ≫ i.inv) h
  simpa using h2

lemma auto_scalar (hZ : ∀ α : 𝟭 C' ≅ 𝟭 C', ∃ c : k, ∀ A : C', α.hom.app A = c • 𝟙 A)
    (e : C ≌ C') (δ : e.functor ≅ e.functor) : ∃ c : k, ∀ A, δ.hom.app A = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := hZ (e.counitIso.symm ≪≫ Functor.isoWhiskerLeft e.inverse δ ≪≫ e.counitIso)
  have h1 : ∀ B, δ.hom.app (e.inverse.obj B) = c • 𝟙 _ := fun B =>
    conj_scalar (e.counitIso.app B) _ c (hc B)
  refine ⟨c, fun A => ?_⟩
  have h2 : e.functor.map (e.unitIso.hom.app A) ≫ δ.hom.app (e.inverse.obj (e.functor.obj A)) =
      δ.hom.app A ≫ e.functor.map (e.unitIso.hom.app A) := δ.hom.naturality (e.unitIso.hom.app A)
  rw [h1, Linear.comp_smul] at h2
  have h3 : (c • 𝟙 _ : e.functor.obj A ⟶ e.functor.obj A) ≫ e.functor.map (e.unitIso.hom.app A) =
      δ.hom.app A ≫ e.functor.map (e.unitIso.hom.app A) := by
    rw [← h2, Linear.smul_comp, Category.id_comp]
    erw [Category.comp_id]
  exact ((cancel_mono _).1 h3).symm

lemma exists_coherent [IsAlgClosed k] (hn : (n : k) ≠ 0) (a : CycAction n C) (a' : CycAction n C')
    [a'.φ.Additive] [a'.φ.Linear k] (h0 : ∃ A : C', (𝟙 A : A ⟶ A) ≠ 0)
    (hZ : ∀ α : 𝟭 C' ≅ 𝟭 C', ∃ c : k, ∀ A : C', α.hom.app A = c • 𝟙 A)
    (e : C ≌ C') (σ : a.φ ⋙ e.functor ≅ e.functor ⋙ a'.φ) :
    ∃ σ', Coherent a a' e.functor σ' := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h]; simp)
  have i1 : ∀ A, IsIso (iterNat σ.hom A n) := fun A => iterNat_iso σ.hom A n
  let δ : e.functor ≅ e.functor := NatIso.ofComponents
    (fun A => (e.functor.mapIso (a.τ.app A)).symm ≪≫ asIso (iterNat σ.hom A n) ≪≫
      a'.τ.app (e.functor.obj A)) (fun {A B} f => by
      have h1 : (iter a.φ n).map f ≫ a.τ.hom.app B = a.τ.hom.app A ≫ f := a.τ.hom.naturality f
      have h2 : (iter a'.φ n).map (e.functor.map f) ≫ a'.τ.hom.app _ = a'.τ.hom.app _ ≫ e.functor.map f :=
        a'.τ.hom.naturality _
      show e.functor.map f ≫ e.functor.map (a.τ.inv.app B) ≫ iterNat σ.hom B n ≫ a'.τ.hom.app _ =
        (e.functor.map (a.τ.inv.app A) ≫ iterNat σ.hom A n ≫ a'.τ.hom.app _) ≫ e.functor.map f
      have h3 : f ≫ a.τ.inv.app B = a.τ.inv.app A ≫ (iter a.φ n).map f := a.τ.inv.naturality f
      rw [← Category.assoc, ← Functor.map_comp, h3, Functor.map_comp]
      simp only [Category.assoc]
      rw [← h2, ← Category.assoc (e.functor.map ((iter a.φ n).map f)), iterNat_nat, Category.assoc])
  obtain ⟨c, hc⟩ := auto_scalar hZ e δ
  have hc' : ∀ A, e.functor.map (a.τ.inv.app A) ≫ iterNat σ.hom A n ≫ a'.τ.hom.app _ = c • 𝟙 _ := hc
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨B, hB⟩ := h0
    apply hB
    have h1 := hc (e.inverse.obj B)
    rw [zero_smul] at h1
    have h2 : 𝟙 (e.functor.obj (e.inverse.obj B)) = 0 := by
      have := δ.hom_inv_id_app (e.inverse.obj B)
      rw [h1, Limits.zero_comp] at this
      exact this.symm
    exact iso_zero (e.counitIso.app B) h2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hn0
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0.ne'] at hr
    exact inv_ne_zero c0 hr.symm
  refine ⟨scale r r0 σ, fun A => ?_⟩
  rw [iterNat_smul σ.hom (scale r r0 σ).hom r (scale_app r r0 σ) A n, hr, Linear.smul_comp]
  have h1 := congrArg (fun g => e.functor.map (a.τ.hom.app A) ≫ g) (hc' A)
  simp only [Linear.comp_smul] at h1
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ c0, one_smul]
  exact Category.comp_id _

lemma torsor (hn : n ≠ 0) (a : CycAction n C) (a' : CycAction n C')
    [a'.φ.Additive] [a'.φ.Linear k] (h0 : ∃ A : C', (𝟙 A : A ⟶ A) ≠ 0)
    (hZ : ∀ α : 𝟭 C' ≅ 𝟭 C', ∃ c : k, ∀ A : C', α.hom.app A = c • 𝟙 A)
    (e : C ≌ C') (σ σ' : a.φ ⋙ e.functor ≅ e.functor ⋙ a'.φ)
    (h : Coherent a a' e.functor σ) (h' : Coherent a a' e.functor σ') :
    ∃! ζ : k, ζ ^ n = 1 ∧ ∀ A, σ'.hom.app A = ζ • σ.hom.app A := by
  have ge := gen_equiv hn a'
  -- an object of C whose image is nonzero
  obtain ⟨A, hA⟩ : ∃ A : C, 𝟙 (e.functor.obj A) ≠ 0 := by
    obtain ⟨B, hB⟩ := h0
    refine ⟨e.inverse.obj B, fun h2 => hB ?_⟩
    exact iso_zero (e.counitIso.app B) h2
  have key : ∀ (X Y : C') (f : X ⟶ Y) [IsIso f] (ζ : k), 𝟙 Y ≠ 0 → ζ • f = f → ζ = 1 := by
    intro X Y f _ ζ hY hf
    have h1 := congrArg (fun g => inv f ≫ g) hf
    simp only [Linear.comp_smul, IsIso.inv_hom_id] at h1
    have h2 : (ζ - 1) • 𝟙 Y = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hY)
  obtain ⟨ζ, hζ⟩ := auto_scalar hZ (e.trans a'.φ.asEquivalence) (σ.symm ≪≫ σ')
  have hζ' : ∀ A, σ'.hom.app A = ζ • σ.hom.app A := by
    intro A
    have h1 : σ.inv.app A ≫ σ'.hom.app A = ζ • 𝟙 _ := hζ A
    have h2 := congrArg (fun g => σ.hom.app A ≫ g) h1
    simp only [Iso.hom_inv_id_app_assoc, Linear.comp_smul] at h2
    rw [h2]
    congr 1
    exact Category.comp_id _
  have pw : ∀ ξ : k, (∀ A, σ'.hom.app A = ξ • σ.hom.app A) → ξ ^ n = 1 := by
    intro ξ hξ
    have h1 := h' A
    rw [iterNat_smul σ.hom σ'.hom ξ hξ A n, Linear.smul_comp, h] at h1
    exact key _ _ (e.functor.map (a.τ.hom.app A)) _ hA h1
  refine ⟨ζ, ⟨pw ζ hζ', hζ'⟩, ?_⟩
  rintro ξ ⟨hξ1, hξ⟩
  have z0 : ζ ≠ 0 := by
    intro hz
    have := pw ζ hζ'
    rw [hz, zero_pow hn] at this
    exact zero_ne_one this
  have h1 : (ζ⁻¹ * ξ) • σ.hom.app A = σ.hom.app A := by
    rw [mul_smul, ← hξ A, hζ' A, smul_smul, inv_mul_cancel₀ z0, one_smul]
  have h2 : 𝟙 (a'.φ.obj (e.functor.obj A)) ≠ 0 := by
    intro h3
    apply hA
    apply a'.φ.map_injective
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact h3
  have h3 := key _ _ (σ.hom.app A) _ h2 h1
  field_simp at h3
  exact h3

/-- Twisting the linearization by a root of unity. -/
def twist (a : CycAction n C) [a.φ.Additive] [a.φ.Linear k] (ζ : k) (hζ : ζ ≠ 0) (h : ζ ^ n = 1) :
    Eqv a ⥤ Eqv a where
  obj A := ⟨A.obj, ⟨ζ • A.θ.hom, ζ⁻¹ • A.θ.inv, by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hζ, one_smul,
        Iso.hom_inv_id], by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hζ, one_smul,
        Iso.inv_hom_id]⟩, by
      have : ∀ m, iterMap a.φ (ζ • A.θ.hom) m = ζ ^ m • iterMap a.φ A.θ.hom m := by
        intro m
        induction m with
        | zero =>
          show 𝟙 _ = ζ ^ 0 • 𝟙 _
          rw [pow_zero]
          exact (one_smul k _).symm
        | succ m ih =>
          show (ζ • A.θ.hom) ≫ a.φ.map (iterMap a.φ (ζ • A.θ.hom) m) =
            ζ ^ (m + 1) • (A.θ.hom ≫ a.φ.map (iterMap a.φ A.θ.hom m))
          rw [ih, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ']
      rw [this, h, one_smul, A.cocycle]⟩
  map {A B} f := ⟨f.f, by
    exact (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (ζ • ·) f.comm).trans (Linear.comp_smul _ _ _ _ _ _).symm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An isomorphism of functors over the identity. -/
def overIso {a : CycAction n C} {F G : Eqv a ⥤ Eqv a} (ho : ∀ A, (F.obj A).obj = (G.obj A).obj)
    (hθ : ∀ A, (F.obj A).θ.hom ≫ a.φ.map (eqToHom (ho A)) = eqToHom (ho A) ≫ (G.obj A).θ.hom)
    (hm : ∀ {A B} (f : A ⟶ B), (F.map f).f ≫ eqToHom (ho B) = eqToHom (ho A) ≫ (G.map f).f) :
    F ≅ G :=
  NatIso.ofComponents (fun A => ⟨⟨eqToHom (ho A), hθ A⟩, ⟨eqToHom (ho A).symm, by
      rw [← cancel_epi (eqToHom (ho A)), ← Category.assoc, ← hθ A, Category.assoc, ← Functor.map_comp]
      simp⟩,
      Eqv.Hom.ext (show eqToHom (ho A) ≫ eqToHom (ho A).symm = 𝟙 _ by simp),
      Eqv.Hom.ext (show eqToHom (ho A).symm ≫ eqToHom (ho A) = 𝟙 _ by simp)⟩)
    (fun f => Eqv.Hom.ext (hm f))

lemma twist_comp (a : CycAction n C) [a.φ.Additive] [a.φ.Linear k] (ζ ξ : k) (hζ : ζ ≠ 0)
    (h : ζ ^ n = 1) (hξ : ξ ≠ 0) (h' : ξ ^ n = 1) (ω : k) (hω : ω ≠ 0) (h'' : ω ^ n = 1)
    (e : ω = ζ * ξ) : Nonempty (twist a ζ hζ h ⋙ twist a ξ hξ h' ≅ twist a ω hω h'') := by
  subst e
  refine ⟨overIso (fun A => rfl) (fun A => ?_) (fun f => ?_)⟩
  · show (ξ • ζ • A.θ.hom) ≫ a.φ.map (𝟙 _) = 𝟙 _ ≫ ((ζ * ξ) • A.θ.hom)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, smul_smul, mul_comm]
  · show f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    simp

lemma twist_one (a : CycAction n C) [a.φ.Additive] [a.φ.Linear k] (ζ : k) (hζ : ζ ≠ 0)
    (h : ζ ^ n = 1) (e : ζ = 1) : Nonempty (twist a ζ hζ h ≅ 𝟭 _) := by
  subst e
  refine ⟨overIso (fun A => rfl) (fun A => ?_) (fun f => ?_)⟩
  · show ((1 : k) • A.θ.hom) ≫ a.φ.map (𝟙 _) = 𝟙 _ ≫ A.θ.hom
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, one_smul]
  · show f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
    simp
end linear

theorem OMA.solution : type_of% @OMA.S_mo_431862.main := by
  intro k _ _ n hn C C' _ _ _ _ _ _ a a' _ _ _ _ h0 hZ
  have hn0 : n ≠ 0 := fun h => hn (by rw [h]; simp)
  refine ⟨?_, ?_, ?_⟩
  · intro e _ _ ⟨σ⟩
    obtain ⟨σ', h⟩ := exists_coherent hn a a' h0 hZ e σ
    have := lift_equiv a a' e.functor σ' h
    exact ⟨(lift a a' e.functor σ' h).asEquivalence, ⟨Iso.refl _⟩⟩
  · intro e _ _ ⟨σ⟩
    obtain ⟨σ₀, h⟩ := exists_coherent hn a a' h0 hZ e σ
    have tor := fun σ σ' => torsor hn0 a a' h0 hZ e σ σ'
    refine ⟨?_, tor⟩
    have : NeZero (n : k) := ⟨hn⟩
    have : NeZero n := ⟨hn0⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
    have ne : ∀ ζ : k, ζ ^ n = 1 → ζ ≠ 0 := by
      rintro ζ hz rfl
      rw [zero_pow hn0] at hz
      exact zero_ne_one hz
    have cs : ∀ ζ (hz : ζ ^ n = 1), Coherent a a' e.functor (scale ζ (ne ζ hz) σ₀) := by
      intro ζ hz A
      rw [iterNat_smul σ₀.hom (scale ζ (ne ζ hz) σ₀).hom ζ (scale_app ζ _ σ₀) A n, hz, one_smul]
      exact h A
    have card : (Polynomial.nthRootsFinset n (1 : k)).card = n := hω.card_nthRootsFinset
    refine Eq.trans ?_ card
    rw [← Set.ncard_coe_finset]
    have mem : ∀ ζ : k, ζ ∈ (Polynomial.nthRootsFinset n (1 : k) : Set k) ↔ ζ ^ n = 1 := by
      intro ζ
      rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn0)]
    symm
    refine Set.ncard_congr (fun ζ hz => scale ζ (ne ζ ((mem ζ).1 hz)) σ₀) ?_ ?_ ?_
    · intro ζ hz
      exact cs ζ ((mem ζ).1 hz)
    · intro ζ ξ hz hx heq
      obtain ⟨ρ, -, hu⟩ := tor σ₀ _ h (cs ζ ((mem ζ).1 hz))
      have h1 := hu ζ ⟨(mem ζ).1 hz, fun A => rfl⟩
      have h2 := hu ξ ⟨(mem ξ).1 hx, fun A => by rw [heq]; rfl⟩
      rw [h1, h2]
    · intro σ' hσ'
      obtain ⟨ζ, ⟨hz, hs⟩, -⟩ := tor σ₀ σ' h hσ'
      refine ⟨ζ, (mem ζ).2 hz, ?_⟩
      ext A
      exact (hs A).symm
  · have ne : ∀ ζ : rootsOfUnity n k, ((ζ : kˣ) : k) ≠ 0 := fun ζ => (ζ : kˣ).ne_zero
    have pw : ∀ ζ : rootsOfUnity n k, ((ζ : kˣ) : k) ^ n = 1 := fun ζ => by
      have := ζ.2
      rw [mem_rootsOfUnity] at this
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    let T₀ : rootsOfUnity n k → (Eqv a' ⥤ Eqv a') := fun ζ => twist a' _ (ne ζ) (pw ζ)
    have c1 : ∀ ζ ξ ω : rootsOfUnity n k, ω = ζ * ξ → Nonempty (T₀ ζ ⋙ T₀ ξ ≅ T₀ ω) := by
      rintro ζ ξ ω rfl
      exact twist_comp a' _ _ _ _ _ _ _ _ _ (by simp)
    have c2 : Nonempty (T₀ 1 ≅ 𝟭 _) := twist_one a' _ _ _ (by simp)
    let T : rootsOfUnity n k → (Eqv a' ≌ Eqv a') := fun ζ =>
      CategoryTheory.Equivalence.mk (T₀ ζ) (T₀ ζ⁻¹)
        ((c1 ζ ζ⁻¹ 1 (by simp)).some ≪≫ c2.some).symm ((c1 ζ⁻¹ ζ 1 (by simp)).some ≪≫ c2.some)
    refine ⟨T, fun ζ => rfl, fun ζ ξ => c1 ζ ξ _ rfl, ?_⟩
    rintro ⟨A, hA, hs⟩ ζ ⟨η⟩
    let f : A.obj ⟶ A.obj := (η.hom.app A).f
    let g : A.obj ⟶ A.obj := (η.inv.app A).f
    have hfg : f ≫ g = 𝟙 _ := congrArg Eqv.Hom.f (η.hom_inv_id_app A)
    have hc : (((ζ : kˣ) : k) • A.θ.hom) ≫ a'.φ.map f = f ≫ A.θ.hom := (η.hom.app A).comm
    obtain ⟨c, hf⟩ := hs f
    have c0 : c ≠ 0 := by
      rintro rfl
      rw [hf, zero_smul, Limits.zero_comp] at hfg
      exact hA hfg.symm
    rw [hf, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp] at hc
    have h1 := congrArg (fun x => x ≫ A.θ.inv) hc
    simp only [Linear.smul_comp, Iso.hom_inv_id, smul_smul] at h1
    have h2 : (((ζ : kˣ) : k) * c - c) • 𝟙 A.obj = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := (smul_eq_zero.1 h2).resolve_right hA
    have h4 : ((ζ : kˣ) : k) = 1 := by
      have : (((ζ : kˣ) : k) - 1) * c = 0 := by rw [← h3]; ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right c0)
    exact Subtype.ext (Units.ext h4)
