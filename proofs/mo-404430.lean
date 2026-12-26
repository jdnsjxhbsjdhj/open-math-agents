import OMAStatements.S_mo_404430
import Mathlib

open CategoryTheory MonoidalCategory GradedObject GradedObject.Monoidal OMA.S_mo_404430

section
variable {R : Type} [CommRing R]

/-- Braiding twisted by a function of the two degrees. -/
noncomputable def tw (c : ℤ → ℤ → R) (X Y : GrMod R) :
    Monoidal.tensorObj X Y ⟶ Monoidal.tensorObj Y X := fun k =>
  tensorObjDesc (fun i j hij => c i j • ((β_ (X i) (Y j)).hom ≫
    ιTensorObj Y X j i k ((add_comm j i).trans hij)))

noncomputable def twInv (c : ℤ → ℤ → R) (X Y : GrMod R) :
    Monoidal.tensorObj Y X ⟶ Monoidal.tensorObj X Y := fun k =>
  tensorObjDesc (fun j i hij => c i j • ((β_ (X i) (Y j)).inv ≫
    ιTensorObj X Y i j k ((add_comm i j).trans hij)))

lemma ι_tw (c : ℤ → ℤ → R) (X Y : GrMod R) (i j k : ℤ) (h : i + j = k) :
    ιTensorObj X Y i j k h ≫ tw c X Y k = c i j • ((β_ (X i) (Y j)).hom ≫
      ιTensorObj Y X j i k ((add_comm j i).trans h)) := by
  unfold tw; rw [ι_tensorObjDesc]

lemma ι_twInv (c : ℤ → ℤ → R) (X Y : GrMod R) (i j k : ℤ) (h : j + i = k) :
    ιTensorObj Y X j i k h ≫ twInv c X Y k = c i j • ((β_ (X i) (Y j)).inv ≫
      ιTensorObj X Y i j k ((add_comm i j).trans h)) := by
  unfold twInv; rw [ι_tensorObjDesc]

lemma tw_twInv (c d : ℤ → ℤ → R) (h : ∀ i j, c i j * d i j = 1) (X Y : GrMod R) (k : ℤ) :
    tw c X Y k ≫ twInv d X Y k = 𝟙 _ := by
  apply tensorObj_ext
  intro i j hij
  rw [← Category.assoc, ι_tw, Linear.smul_comp, Category.assoc, ι_twInv, Linear.comp_smul,
    Iso.hom_inv_id_assoc, smul_smul, h, one_smul, Category.comp_id]

lemma twInv_tw (c d : ℤ → ℤ → R) (h : ∀ i j, c i j * d i j = 1) (X Y : GrMod R) (k : ℤ) :
    twInv d X Y k ≫ tw c X Y k = 𝟙 _ := by
  apply tensorObj_ext
  intro j i hij
  rw [← Category.assoc, ι_twInv, Linear.smul_comp, Category.assoc, ι_tw, Linear.comp_smul,
    Iso.inv_hom_id_assoc, smul_smul, mul_comm, h, one_smul, Category.comp_id]

lemma tw_nat (c : ℤ → ℤ → R) {X X' Y Y' : GrMod R} (f : X ⟶ X') (g : Y ⟶ Y') (k : ℤ) :
    Monoidal.tensorHom f g k ≫ tw c X' Y' k = tw c X Y k ≫ Monoidal.tensorHom g f k := by
  apply tensorObj_ext
  intro i j hij
  rw [ι_tensorHom_assoc, ι_tw, ← Category.assoc, ι_tw, Linear.comp_smul, Linear.smul_comp,
    Category.assoc, ι_tensorHom, BraidedCategory.braiding_naturality_assoc]

/-- Retraction of a tensor product of graded modules onto one summand. -/
noncomputable def retr (X Y : GrMod R) (i j k : ℤ) :
    Monoidal.tensorObj X Y k ⟶ X i ⊗ Y j :=
  tensorObjDesc (fun i' j' _ => if h : i' = i ∧ j' = j then eqToHom (by rw [h.1, h.2]) else 0)

lemma ι_retr (X Y : GrMod R) (i j k : ℤ) (h : i + j = k) :
    ιTensorObj X Y i j k h ≫ retr X Y i j k = 𝟙 _ := by
  unfold retr; rw [ι_tensorObjDesc]; simp

lemma ι₃_retr (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫
      (retr X (Monoidal.tensorObj Y Z) i₁ (i₂ + i₃) k ≫ X i₁ ◁ retr Y Z i₂ i₃ (i₂ + i₃)) = 𝟙 _ := by
  rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ k h _ rfl, Category.assoc]
  rw [← Category.assoc (ιTensorObj X (Monoidal.tensorObj Y Z) i₁ (i₂ + i₃) k _), ι_retr,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, ι_retr, MonoidalCategory.whiskerLeft_id]

/-- The common value of both sides of the hexagon on a summand. -/
noncomputable def W (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₂ + i₃ + i₁ = k) :
    (X i₁ ⊗ Y i₂) ⊗ Z i₃ ⟶ Monoidal.tensorObj Y (Monoidal.tensorObj Z X) k :=
  ((α_ (X i₁) (Y i₂) (Z i₃)).hom ≫ (β_ (X i₁) (Y i₂ ⊗ Z i₃)).hom ≫
    (α_ (Y i₂) (Z i₃) (X i₁)).hom) ≫ ιTensorObj₃ Y Z X i₂ i₃ i₁ k h

lemma hexL (c : ℤ → ℤ → R) (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k)
    (h' : i₂ + i₃ + i₁ = k) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ (Monoidal.associator X Y Z).hom k ≫
      tw c X (Monoidal.tensorObj Y Z) k ≫ (Monoidal.associator Y Z X).hom k =
      c i₁ (i₂ + i₃) • W X Y Z i₁ i₂ i₃ k h' := by
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq X Y Z i₁ i₂ i₃ k h _ rfl]
  simp only [Category.assoc]
  rw [← Category.assoc (ιTensorObj X (Monoidal.tensorObj Y Z) i₁ (i₂ + i₃) k _), ι_tw]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    ← ιTensorObj₃'_eq_assoc Y Z X i₂ i₃ i₁ k h' _ rfl, ιTensorObj₃'_associator_hom, W]
  simp only [Category.assoc]

lemma hexR (c : ℤ → ℤ → R) (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k)
    (h' : i₂ + i₃ + i₁ = k) :
    ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ Monoidal.tensorHom (tw c X Y) (𝟙 Z) k ≫
      (Monoidal.associator Y X Z).hom k ≫ Monoidal.tensorHom (𝟙 Y) (tw c X Z) k =
      (c i₁ i₂ * c i₁ i₃) • W X Y Z i₁ i₂ i₃ k h' := by
  have h2 : i₂ + i₁ + i₃ = k := by rw [add_comm i₂ i₁, h]
  have e1 : ιTensorObj₃' X Y Z i₁ i₂ i₃ k h ≫ Monoidal.tensorHom (tw c X Y) (𝟙 Z) k =
      c i₁ i₂ • (((β_ (X i₁) (Y i₂)).hom ▷ Z i₃) ≫ ιTensorObj₃' Y X Z i₂ i₁ i₃ k h2) := by
    rw [ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ k h _ rfl, Category.assoc, ι_tensorHom]
    have : (tw c X Y (i₁ + i₂) ⊗ₘ (𝟙 Z : Z ⟶ Z) i₃) = tw c X Y (i₁ + i₂) ▷ Z i₃ :=
      MonoidalCategory.tensorHom_id _ _
    rw [this, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ι_tw,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, ← ιTensorObj₃'_eq Y X Z i₂ i₁ i₃ k h2 (i₁ + i₂) (add_comm i₂ i₁)]
  have e2 : ιTensorObj₃ Y X Z i₂ i₁ i₃ k h2 ≫ Monoidal.tensorHom (𝟙 Y) (tw c X Z) k =
      c i₁ i₃ • ((Y i₂ ◁ (β_ (X i₁) (Z i₃)).hom) ≫ ιTensorObj₃ Y Z X i₂ i₃ i₁ k h') := by
    rw [ιTensorObj₃_eq Y X Z i₂ i₁ i₃ k h2 _ rfl, Category.assoc, ι_tensorHom]
    have : ((𝟙 Y : Y ⟶ Y) i₂ ⊗ₘ tw c X Z (i₁ + i₃)) = Y i₂ ◁ tw c X Z (i₁ + i₃) :=
      MonoidalCategory.id_tensorHom _ _
    rw [this, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ι_tw,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← ιTensorObj₃_eq Y Z X i₂ i₃ i₁ k h' (i₁ + i₃) (add_comm i₃ i₁)]
  rw [← Category.assoc, e1, Linear.smul_comp, Category.assoc,
    ιTensorObj₃'_associator_hom_assoc, e2, Linear.comp_smul, Linear.comp_smul, smul_smul, W,
    BraidedCategory.hexagon_forward]
  simp only [Category.assoc]

noncomputable def W' (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₃ + i₁ + i₂ = k) :
    X i₁ ⊗ Y i₂ ⊗ Z i₃ ⟶ Monoidal.tensorObj (Monoidal.tensorObj Z X) Y k :=
  ((α_ (X i₁) (Y i₂) (Z i₃)).inv ≫ (β_ (X i₁ ⊗ Y i₂) (Z i₃)).hom ≫
    (α_ (Z i₃) (X i₁) (Y i₂)).inv) ≫ ιTensorObj₃' Z X Y i₃ i₁ i₂ k h

lemma hexL' (c : ℤ → ℤ → R) (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k)
    (h' : i₃ + i₁ + i₂ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ (Monoidal.associator X Y Z).inv k ≫
      tw c (Monoidal.tensorObj X Y) Z k ≫ (Monoidal.associator Z X Y).inv k =
      c (i₁ + i₂) i₃ • W' X Y Z i₁ i₂ i₃ k h' := by
  rw [ιTensorObj₃_associator_inv_assoc, ιTensorObj₃'_eq X Y Z i₁ i₂ i₃ k h _ rfl]
  simp only [Category.assoc]
  rw [← Category.assoc (ιTensorObj (Monoidal.tensorObj X Y) Z (i₁ + i₂) i₃ k _), ι_tw]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc,
    ← ιTensorObj₃_eq_assoc Z X Y i₃ i₁ i₂ k h' _ rfl, ιTensorObj₃_associator_inv, W']
  simp only [Category.assoc]

lemma hexR' (c : ℤ → ℤ → R) (X Y Z : GrMod R) (i₁ i₂ i₃ k : ℤ) (h : i₁ + i₂ + i₃ = k)
    (h' : i₃ + i₁ + i₂ = k) :
    ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ Monoidal.tensorHom (𝟙 X) (tw c Y Z) k ≫
      (Monoidal.associator X Z Y).inv k ≫ Monoidal.tensorHom (tw c X Z) (𝟙 Y) k =
      (c i₂ i₃ * c i₁ i₃) • W' X Y Z i₁ i₂ i₃ k h' := by
  have h2 : i₁ + i₃ + i₂ = k := by rw [add_right_comm, h]
  have e1 : ιTensorObj₃ X Y Z i₁ i₂ i₃ k h ≫ Monoidal.tensorHom (𝟙 X) (tw c Y Z) k =
      c i₂ i₃ • ((X i₁ ◁ (β_ (Y i₂) (Z i₃)).hom) ≫ ιTensorObj₃ X Z Y i₁ i₃ i₂ k h2) := by
    rw [ιTensorObj₃_eq X Y Z i₁ i₂ i₃ k h _ rfl, Category.assoc, ι_tensorHom]
    have : ((𝟙 X : X ⟶ X) i₁ ⊗ₘ tw c Y Z (i₂ + i₃)) = X i₁ ◁ tw c Y Z (i₂ + i₃) :=
      MonoidalCategory.id_tensorHom _ _
    rw [this, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ι_tw,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, ← ιTensorObj₃_eq X Z Y i₁ i₃ i₂ k h2 (i₂ + i₃) (add_comm i₃ i₂)]
  have e2 : ιTensorObj₃' X Z Y i₁ i₃ i₂ k h2 ≫ Monoidal.tensorHom (tw c X Z) (𝟙 Y) k =
      c i₁ i₃ • (((β_ (X i₁) (Z i₃)).hom ▷ Y i₂) ≫ ιTensorObj₃' Z X Y i₃ i₁ i₂ k h') := by
    rw [ιTensorObj₃'_eq X Z Y i₁ i₃ i₂ k h2 _ rfl, Category.assoc, ι_tensorHom]
    have : (tw c X Z (i₁ + i₃) ⊗ₘ (𝟙 Y : Y ⟶ Y) i₂) = tw c X Z (i₁ + i₃) ▷ Y i₂ :=
      MonoidalCategory.tensorHom_id _ _
    rw [this, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, ι_tw,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, ← ιTensorObj₃'_eq Z X Y i₃ i₁ i₂ k h' (i₁ + i₃) (add_comm i₃ i₁)]
  rw [← Category.assoc, e1, Linear.smul_comp, Category.assoc,
    ιTensorObj₃_associator_inv_assoc, e2, Linear.comp_smul, Linear.comp_smul, smul_smul, W',
    BraidedCategory.hexagon_reverse]
  simp only [Category.assoc]

/-- The braided structure attached to a unit. -/
noncomputable def ofUnit (u : Rˣ) : BraidedCategory (GrMod R) where
  braiding X Y :=
    { hom := tw (fun i j => ((u ^ (i * j) : Rˣ) : R)) X Y
      inv := twInv (fun i j => ((u ^ (-(i * j)) : Rˣ) : R)) X Y
      hom_inv_id := by
        funext k
        exact tw_twInv _ _ (fun i j => by rw [← Units.val_mul, ← zpow_add]; simp) X Y k
      inv_hom_id := by
        funext k
        exact twInv_tw _ _ (fun i j => by rw [← Units.val_mul, ← zpow_add]; simp) X Y k }
  braiding_naturality_right X _ _ f := by
    funext k
    exact tw_nat _ (𝟙 X) f k
  braiding_naturality_left f Z := by
    funext k
    exact tw_nat _ f (𝟙 Z) k
  hexagon_forward X Y Z := by
    funext k
    refine tensorObj₃'_ext _ _ fun i₁ i₂ i₃ h => ?_
    have h' : i₂ + i₃ + i₁ = k := by rw [← h]; ring
    refine (hexL _ X Y Z i₁ i₂ i₃ k h h').trans (Eq.trans ?_ (hexR _ X Y Z i₁ i₂ i₃ k h h').symm)
    rw [← Units.val_mul, ← zpow_add, mul_add]
  hexagon_reverse X Y Z := by
    funext k
    refine tensorObj₃_ext _ _ fun i₁ i₂ i₃ h => ?_
    have h' : i₃ + i₁ + i₂ = k := by rw [← h]; ring
    refine (hexL' _ X Y Z i₁ i₂ i₃ k h h').trans
      (Eq.trans ?_ (hexR' _ X Y Z i₁ i₂ i₃ k h h').symm)
    rw [← Units.val_mul, ← zpow_add, add_mul, add_comm]

/-- The free graded module of rank one in degree i. -/
noncomputable abbrev S (R : Type) [CommRing R] (i : ℤ) : GrMod R :=
  (single i).obj (𝟙_ (ModuleCat.{0} R))

noncomputable def sI (R : Type) [CommRing R] (i : ℤ) : S R i i ≅ 𝟙_ (ModuleCat.{0} R) :=
  singleObjApplyIso i _

lemma scalar_inj {P : ModuleCat.{0} R} (e : P ≅ 𝟙_ (ModuleCat.{0} R)) {a : R}
    (h : a • 𝟙 P = 0) : a = 0 := by
  have h1 : a • 𝟙 (𝟙_ (ModuleCat.{0} R)) = 0 := by
    calc a • 𝟙 (𝟙_ (ModuleCat.{0} R)) = e.inv ≫ (a • 𝟙 P) ≫ e.hom := by simp
      _ = 0 := by rw [h]; simp
  have h2 := congrArg (fun f : 𝟙_ (ModuleCat.{0} R) ⟶ 𝟙_ (ModuleCat.{0} R) =>
    (f.hom (1 : R) : R)) h1
  have h3 : a * (1 : R) = 0 := h2
  rwa [mul_one] at h3

lemma scalar_surj {P : ModuleCat.{0} R} (e : P ≅ 𝟙_ (ModuleCat.{0} R)) (f : P ⟶ P) :
    ∃ a : R, f = a • 𝟙 P := by
  have key : ∀ g : 𝟙_ (ModuleCat.{0} R) ⟶ 𝟙_ (ModuleCat.{0} R), ∃ a : R, g = a • 𝟙 _ := by
    intro g
    refine ⟨(g.hom (1 : R) : R), ?_⟩
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    show (g.hom (1 : R) : R) = (g.hom (1 : R) : R) * (1 : R)
    rw [mul_one]
  obtain ⟨a, ha⟩ := key (e.inv ≫ f ≫ e.hom)
  refine ⟨a, ?_⟩
  calc f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    _ = a • 𝟙 P := by rw [ha]; simp

noncomputable def SS (R : Type) [CommRing R] (i j : ℤ) :
    S R i i ⊗ S R j j ≅ 𝟙_ (ModuleCat.{0} R) := (sI R i ⊗ᵢ sI R j) ≪≫ λ_ _

lemma tensor_zero_left {A B D : ModuleCat.{0} R} (hA : 𝟙 A = 0) (f g : A ⊗ B ⟶ D) : f = g := by
  have : 𝟙 (A ⊗ B) = 0 := by
    rw [← MonoidalCategory.id_whiskerRight, hA, MonoidalPreadditive.zero_whiskerRight]
  rw [← Category.id_comp f, ← Category.id_comp g, this, Limits.zero_comp, Limits.zero_comp]

lemma tensor_zero_right {A B D : ModuleCat.{0} R} (hB : 𝟙 B = 0) (f g : A ⊗ B ⟶ D) : f = g := by
  have : 𝟙 (A ⊗ B) = 0 := by
    rw [← MonoidalCategory.whiskerLeft_id, hB, MonoidalPreadditive.whiskerLeft_zero]
  rw [← Category.id_comp f, ← Category.id_comp g, this, Limits.zero_comp, Limits.zero_comp]

lemma S_off (i i' : ℤ) (h : i' ≠ i) : 𝟙 (S R i i') = 0 :=
  (isInitialSingleObjApply i (𝟙_ (ModuleCat.{0} R)) i' h).hom_ext _ _

/-- For rank one modules the tensor product is concentrated on a single summand. -/
lemma retr_ι (i j k : ℤ) (h : i + j = k) :
    retr (S R i) (S R j) i j k ≫ ιTensorObj (S R i) (S R j) i j k h = 𝟙 _ := by
  apply tensorObj_ext
  intro i' j' h'
  by_cases hi : i' = i
  · subst hi
    have : j' = j := by linarith
    subst this
    rw [← Category.assoc, ι_retr, Category.id_comp, Category.comp_id]
  · exact tensor_zero_left (S_off i i' hi) _ _

/-- The map from a rank one free module picking an element. -/
noncomputable def pick (X : GrMod R) (i : ℤ) (φ : 𝟙_ (ModuleCat.{0} R) ⟶ X i) : S R i ⟶ X :=
  fun i' => if h : i' = i then (singleObjApplyIsoOfEq i _ i' h).hom ≫ φ ≫ eqToHom (by rw [h])
    else 0

lemma pick_self (X : GrMod R) (i : ℤ) (φ : 𝟙_ (ModuleCat.{0} R) ⟶ X i) :
    (sI R i).inv ≫ pick X i φ i = φ := by
  simp [pick, sI]

noncomputable def elt (M : ModuleCat.{0} R) (x : M) : 𝟙_ (ModuleCat.{0} R) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

lemma tensor_test {A B D : ModuleCat.{0} R} (f g : A ⊗ B ⟶ D)
    (h : ∀ (φ : 𝟙_ (ModuleCat.{0} R) ⟶ A) (ψ : 𝟙_ (ModuleCat.{0} R) ⟶ B),
      (φ ⊗ₘ ψ) ≫ f = (φ ⊗ₘ ψ) ≫ g) : f = g := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y => ?_
  have h1 := congrArg (fun t : 𝟙_ (ModuleCat.{0} R) ⊗ 𝟙_ (ModuleCat.{0} R) ⟶ D =>
    t.hom ((1 : R) ⊗ₜ[R] (1 : R))) (h (elt A x) (elt B y))
  have h2 : f.hom (((1 : R) • x) ⊗ₜ[R] ((1 : R) • y)) = g.hom (((1 : R) • x) ⊗ₜ[R] ((1 : R) • y)) :=
    h1
  simpa only [one_smul] using h2

lemma exists_c (B : BraidedCategory (GrMod R)) :
    ∃ c : ℤ → ℤ → R, ∀ X Y : GrMod R, (B.braiding X Y).hom = tw c X Y := by
  have h1 : ∀ i j : ℤ, ∃ a : R, ιTensorObj (S R i) (S R j) i j (i + j) rfl ≫
      (B.braiding (S R i) (S R j)).hom (i + j) =
        a • ((β_ (S R i i) (S R j j)).hom ≫ ιTensorObj (S R j) (S R i) j i (i + j)
          (add_comm j i)) := by
    intro i j
    obtain ⟨a, ha⟩ := scalar_surj (SS R i j) ((ιTensorObj (S R i) (S R j) i j (i + j) rfl ≫
      (B.braiding (S R i) (S R j)).hom (i + j)) ≫ retr (S R j) (S R i) j i (i + j) ≫
        (β_ (S R i i) (S R j j)).inv)
    refine ⟨a, ?_⟩
    have h2 := congrArg (fun t => t ≫ (β_ (S R i i) (S R j j)).hom ≫
      ιTensorObj (S R j) (S R i) j i (i + j) (add_comm j i)) ha
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.smul_comp, Category.id_comp] at h2
    rw [← h2]
    have h3 := retr_ι (R := R) j i (i + j) (add_comm j i)
    erw [h3]
    erw [Category.comp_id]
  choose c hc using h1
  refine ⟨c, fun X Y => ?_⟩
  suffices H : ∀ (i j k : ℤ) (hij : i + j = k), ιTensorObj X Y i j k hij ≫
      (B.braiding X Y).hom k = ιTensorObj X Y i j k hij ≫ tw c X Y k by
    funext k
    apply tensorObj_ext
    intro i j hij
    exact H i j k hij
  rintro i j _ rfl
  rw [ι_tw]
  apply tensor_test
  intro φ ψ
  have nat : Monoidal.tensorHom (pick X i φ) (pick Y j ψ) (i + j) ≫ (B.braiding X Y).hom (i + j) =
      (B.braiding (S R i) (S R j)).hom (i + j) ≫
        Monoidal.tensorHom (pick Y j ψ) (pick X i φ) (i + j) := by
    have := @BraidedCategory.braiding_naturality _ _ _ B _ _ _ _ (pick X i φ) (pick Y j ψ)
    exact congrFun this (i + j)
  have e : (φ ⊗ₘ ψ) = ((sI R i).inv ⊗ₘ (sI R j).inv) ≫ (pick X i φ i ⊗ₘ pick Y j ψ j) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, pick_self, pick_self]
  rw [e, Category.assoc, Category.assoc]
  congr 1
  rw [← ι_tensorHom_assoc]
  erw [nat]
  rw [← Category.assoc, hc, Linear.smul_comp, Category.assoc, ι_tensorHom, Linear.comp_smul,
    BraidedCategory.braiding_naturality_assoc]

lemma W_cancel (p q r k : ℤ) (h : q + r + p = k) (a b : R)
    (hab : a • W (S R p) (S R q) (S R r) p q r k h = b • W (S R p) (S R q) (S R r) p q r k h) :
    a = b := by
  set E := α_ (S R p p) (S R q q) (S R r r) ≪≫ β_ (S R p p) (S R q q ⊗ S R r r) ≪≫
    α_ (S R q q) (S R r r) (S R p p) with hE
  have hW : W (S R p) (S R q) (S R r) p q r k h =
      E.hom ≫ ιTensorObj₃ (S R q) (S R r) (S R p) q r p k h := by
    simp only [W, hE, Iso.trans_hom]
  have h0 : (a - b) • W (S R p) (S R q) (S R r) p q r k h = 0 := by rw [sub_smul, hab, sub_self]
  have h1 := congrArg (fun t => E.inv ≫ t ≫
    (retr (S R q) (Monoidal.tensorObj (S R r) (S R p)) q (r + p) k ≫
      S R q q ◁ retr (S R r) (S R p) r p (r + p))) h0
  simp only [hW, Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc,
    Limits.zero_comp, Limits.comp_zero] at h1
  rw [ι₃_retr] at h1
  exact sub_eq_zero.mp (scalar_inj ((sI R q ⊗ᵢ SS R r p) ≪≫ λ_ _) h1)

lemma W'_cancel (p q r k : ℤ) (h : r + p + q = k) (a b : R)
    (hab : a • W' (S R p) (S R q) (S R r) p q r k h = b • W' (S R p) (S R q) (S R r) p q r k h) :
    a = b := by
  have h2 : r + (p + q) = k := by rw [← h]; ring
  set E := (α_ (S R p p) (S R q q) (S R r r)).symm ≪≫ β_ (S R p p ⊗ S R q q) (S R r r) with hE
  have hW : W' (S R p) (S R q) (S R r) p q r k h ≫
      (Monoidal.associator (S R r) (S R p) (S R q)).hom k =
      E.hom ≫ ιTensorObj₃ (S R r) (S R p) (S R q) r p q k h := by
    simp only [W', hE, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ιTensorObj₃'_associator_hom, Iso.inv_hom_id_assoc]
  have h0 : (a - b) • W' (S R p) (S R q) (S R r) p q r k h = 0 := by rw [sub_smul, hab, sub_self]
  have h1 := congrArg (fun t => E.inv ≫ (t ≫ (Monoidal.associator (S R r) (S R p) (S R q)).hom k) ≫
    (retr (S R r) (Monoidal.tensorObj (S R p) (S R q)) r (p + q) k ≫
      S R r r ◁ retr (S R p) (S R q) p q (p + q))) h0
  simp only [hW, Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc,
    Limits.zero_comp, Limits.comp_zero] at h1
  rw [ι₃_retr] at h1
  exact sub_eq_zero.mp (scalar_inj ((sI R r ⊗ᵢ SS R p q) ≪≫ λ_ _) h1)

lemma c_mul_right {B : BraidedCategory (GrMod R)} {c : ℤ → ℤ → R}
    (hc : ∀ X Y : GrMod R, (B.braiding X Y).hom = tw c X Y) (p q r : ℤ) :
    c p (q + r) = c p q * c p r := by
  have h := congrFun (B.hexagon_forward (S R p) (S R q) (S R r)) (p + q + r)
  rw [hc, hc, hc] at h
  have h' : q + r + p = p + q + r := by ring
  have h1 := (hexL c (S R p) (S R q) (S R r) p q r (p + q + r) rfl h').symm.trans
    ((congrArg (fun t => ιTensorObj₃' (S R p) (S R q) (S R r) p q r (p + q + r) rfl ≫ t) h).trans
      (hexR c (S R p) (S R q) (S R r) p q r (p + q + r) rfl h'))
  exact W_cancel _ _ _ _ _ _ _ h1

lemma c_mul_left {B : BraidedCategory (GrMod R)} {c : ℤ → ℤ → R}
    (hc : ∀ X Y : GrMod R, (B.braiding X Y).hom = tw c X Y) (p q r : ℤ) :
    c (p + q) r = c p r * c q r := by
  have h := congrFun (B.hexagon_reverse (S R p) (S R q) (S R r)) (p + q + r)
  rw [hc, hc, hc] at h
  have h' : r + p + q = p + q + r := by ring
  have h1 := (hexL' c (S R p) (S R q) (S R r) p q r (p + q + r) rfl h').symm.trans
    ((congrArg (fun t => ιTensorObj₃ (S R p) (S R q) (S R r) p q r (p + q + r) rfl ≫ t) h).trans
      (hexR' c (S R p) (S R q) (S R r) p q r (p + q + r) rfl h'))
  rw [W'_cancel _ _ _ _ _ _ _ h1, mul_comm]

lemma ι_cancel (i j k : ℤ) (h : i + j = k) (a : R)
    (h0 : a • ιTensorObj (S R i) (S R j) i j k h = 0) : a = 0 := by
  have h1 := congrArg (fun t => t ≫ retr (S R i) (S R j) i j k) h0
  simp only [Linear.smul_comp, Limits.zero_comp] at h1
  rw [ι_retr] at h1
  exact scalar_inj (SS R i j) h1

lemma c_zero_right {B : BraidedCategory (GrMod R)} {c : ℤ → ℤ → R}
    (hc : ∀ X Y : GrMod R, (B.braiding X Y).hom = tw c X Y) (p : ℤ) : c p 0 = 1 := by
  have h1 : c p 0 = c p 0 * c p 0 := by simpa using c_mul_right hc p 0 0
  have h2 : (1 - c p 0) = 0 := by
    apply ι_cancel p 0 p (add_zero p)
    have h3 : ((1 - c p 0) • ιTensorObj (S R p) (S R 0) p 0 p (add_zero p)) ≫
        tw c (S R p) (S R 0) p = 0 := by
      rw [Linear.smul_comp, ι_tw, smul_smul, sub_mul, one_mul, ← h1, sub_self, zero_smul]
    have h4 : tw c (S R p) (S R 0) p ≫ (B.braiding (S R p) (S R 0)).inv p = 𝟙 _ := by
      rw [← hc]
      exact congrFun (B.braiding (S R p) (S R 0)).hom_inv_id p
    have h5 := congrArg (fun t => t ≫ (B.braiding (S R p) (S R 0)).inv p) h3
    simp only [Category.assoc] at h5
    erw [h4, Category.comp_id, Limits.zero_comp] at h5
    exact h5
  exact (sub_eq_zero.mp h2).symm

lemma zpow_of_add (g : ℤ → Rˣ) (hg : ∀ a b, g (a + b) = g a * g b) (n : ℤ) : g n = g 1 ^ n := by
  have h0 : g 0 = 1 := by
    have := hg 0 0
    rw [add_zero] at this
    exact left_eq_mul.mp this
  let f : Multiplicative ℤ →* Rˣ :=
    { toFun := fun m => g m.toAdd, map_one' := h0, map_mul' := fun a b => hg _ _ }
  have h1 : f (Multiplicative.ofAdd n) = f (Multiplicative.ofAdd 1) ^ n := by
    rw [← map_zpow, ← ofAdd_zsmul]
    simp
  exact h1

lemma surj_ofUnit (B : BraidedCategory (GrMod R)) : ∃ u : Rˣ, ofUnit u = B := by
  obtain ⟨c, hc⟩ := exists_c B
  have hinv : ∀ i j, c i j * c i (-j) = 1 := by
    intro i j
    rw [← c_mul_right hc, add_neg_cancel, c_zero_right hc]
  let U : ℤ → ℤ → Rˣ := fun i j => ⟨c i j, c i (-j), hinv i j, by rw [mul_comm]; exact hinv i j⟩
  have hU1 : ∀ i j, U i j = U i 1 ^ j := fun i j =>
    zpow_of_add (U i) (fun a b => Units.ext (c_mul_right hc i a b)) j
  have hU2 : ∀ i, U i 1 = U 1 1 ^ i := fun i =>
    zpow_of_add (fun i => U i 1) (fun a b => Units.ext (c_mul_left hc a b 1)) i
  refine ⟨U 1 1, ?_⟩
  have hcc : (fun i j => ((U 1 1 ^ (i * j) : Rˣ) : R)) = c := by
    funext i j
    rw [zpow_mul, ← hU2, ← hU1]
  have hbr : (ofUnit (U 1 1)).braiding = B.braiding := by
    funext X Y
    apply Iso.ext
    rw [hc, ← hcc]
    rfl
  generalize ofUnit (U 1 1) = B' at hbr
  cases B'
  cases B
  simp only at hbr
  subst hbr
  rfl

lemma ofUnit_injective : Function.Injective (ofUnit (R := R)) := by
  intro u v h
  have h1 : tw (fun i j => ((u ^ (i * j) : Rˣ) : R)) (S R 1) (S R 1) =
      tw (fun i j => ((v ^ (i * j) : Rˣ) : R)) (S R 1) (S R 1) :=
    congrArg (fun B : BraidedCategory (GrMod R) => (B.braiding (S R 1) (S R 1)).hom) h
  have h2 := congrArg (fun t => ιTensorObj (S R 1) (S R 1) 1 1 2 rfl ≫ t)
    (congrFun h1 2)
  simp only [ι_tw] at h2
  have h3 : ((u ^ ((1 : ℤ) * 1) : Rˣ) : R) - ((v ^ ((1 : ℤ) * 1) : Rˣ) : R) = 0 := by
    apply ι_cancel 1 1 2 rfl
    have h4 := congrArg (fun t => (β_ (S R 1 1) (S R 1 1)).inv ≫ t) (sub_eq_zero.mpr h2)
    rw [← sub_smul] at h4
    simp only [Linear.comp_smul, Iso.inv_hom_id_assoc, Limits.comp_zero] at h4
    exact h4
  apply Units.ext
  simpa using sub_eq_zero.mp h3

end

theorem OMA.solution : type_of% @OMA.S_mo_404430.main := by
  intro R _
  let Φ : BraidedCategory (GrMod R) ≃ Rˣ :=
    (Equiv.ofBijective ofUnit ⟨ofUnit_injective, surj_ofUnit⟩).symm
  have hΦ : ∀ B X Y, (B.braiding X Y).hom = tw (fun i j => (((Φ B) ^ (i * j) : Rˣ) : R)) X Y := by
    intro B X Y
    have : ofUnit (Φ B) = B :=
      (Equiv.ofBijective ofUnit ⟨ofUnit_injective, surj_ofUnit⟩).apply_symm_apply B
    conv_lhs => rw [← this]
    rfl
  refine ⟨Φ, ?_, ?_⟩
  · intro B X Y p q n h
    rw [hΦ]
    exact ι_tw _ X Y p q n h
  · intro B
    have comp : ∀ (X Y : GrMod R) (i j k : ℤ) (h : i + j = k), ιTensorObj X Y i j k h ≫
        (tw (fun i j => (((Φ B) ^ (i * j) : Rˣ) : R)) X Y k ≫
          tw (fun i j => (((Φ B) ^ (i * j) : Rˣ) : R)) Y X k) =
        (((Φ B) ^ 2) ^ (i * j) : Rˣ).val • ιTensorObj X Y i j k h := by
      intro X Y i j k h
      rw [← Category.assoc, ι_tw, Linear.smul_comp, Category.assoc, ι_tw, Linear.comp_smul,
        smul_smul, SymmetricCategory.symmetry_assoc, ← Units.val_mul, mul_comm j i, ← mul_zpow,
        ← sq]
    constructor
    · intro hs
      have h1 := hs (S R 1) (S R 1)
      rw [hΦ] at h1
      have h2 := congrArg (fun t => ιTensorObj (S R 1) (S R 1) 1 1 2 rfl ≫ t) (congrFun h1 2)
      have h3 := (comp (S R 1) (S R 1) 1 1 2 rfl).symm.trans (h2.trans (Category.comp_id _))
      apply Units.ext
      refine sub_eq_zero.mp (ι_cancel 1 1 2 rfl _ ?_)
      rw [sub_smul, Units.val_one, one_smul, sub_eq_zero]
      simpa using h3
    · intro hu X Y
      rw [hΦ, hΦ]
      funext k
      apply tensorObj_ext
      intro i j hij
      refine (comp X Y i j k hij).trans ?_
      rw [hu, one_zpow, Units.val_one, one_smul]
      exact (Category.comp_id _).symm
