import OMAStatements.S_mo_110435

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_110435

section fin
variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (f : X ⥤ Y)

lemma finite_arrow [Finite X] [∀ a b : Y, Finite (a ⟶ b)] (y : Y) :
    Finite (CostructuredArrow f y) := by
  refine Finite.of_injective
    (fun a : CostructuredArrow f y => (⟨a.left, a.hom⟩ : Σ x : X, (f.obj x ⟶ y))) ?_
  intro a b h
  rw [CostructuredArrow.eq_mk a, CostructuredArrow.eq_mk b]
  exact congrArg (fun p : Σ x : X, (f.obj x ⟶ y) => CostructuredArrow.mk p.2) h

lemma finite_arrow_hom [∀ a b : X, Finite (a ⟶ b)] (y : Y) (a b : CostructuredArrow f y) :
    Finite (a ⟶ b) := by
  refine Finite.of_injective (fun φ : a ⟶ b => (φ.left : a.left ⟶ b.left)) ?_
  intro φ ψ h
  exact CostructuredArrow.hom_ext _ _ h

lemma pointwise {C : Type 1} [Category.{0} C] [HasFiniteColimits C]
    [Finite X] [∀ a b : X, Finite (a ⟶ b)] [∀ a b : Y, Finite (a ⟶ b)] (A : X ⥤ C) :
    f.HasPointwiseLeftKanExtension A := by
  intro y
  have := finite_arrow f y
  have := finite_arrow_hom f y
  let : FinCategory (CostructuredArrow f y) :=
    { fintypeObj := Fintype.ofFinite _
      fintypeHom := fun _ _ => Fintype.ofFinite _ }
  have : HasColimitsOfShape (CostructuredArrow f y) C := hasColimitsOfShape_of_hasFiniteColimits _ _
  exact inferInstanceAs (HasColimit (CostructuredArrow.proj f y ⋙ A))

end fin

section weights
variable (K : Type) [Field K] [CharZero K] {X : Type} [Groupoid.{0} X] [Fintype X]
  [∀ a b : X, Fintype (a ⟶ b)]

/-- One over the number of arrows out of x. -/
noncomputable def wt (x : X) : K := ((Fintype.card (Σ z : X, (x ⟶ z)) : ℕ) : K)⁻¹

lemma wt_eq {x x' : X} (γ : x ⟶ x') : wt K x = wt K x' := by
  unfold wt
  congr 2
  refine Fintype.card_congr
    { toFun := fun p => ⟨p.1, Groupoid.inv γ ≫ p.2⟩
      invFun := fun p => ⟨p.1, γ ≫ p.2⟩
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

lemma card_mul_wt (x : X) : (∑ z : X, (Fintype.card (x ⟶ z) : K)) * wt K x = 1 := by
  have : (∑ z : X, (Fintype.card (x ⟶ z) : K)) = (Fintype.card (Σ z : X, (x ⟶ z)) : ℕ) := by
    rw [Fintype.card_sigma]; push_cast; rfl
  rw [this]
  unfold wt
  refine mul_inv_cancel₀ ?_
  have : Nonempty (Σ z : X, (x ⟶ z)) := ⟨⟨x, 𝟙 x⟩⟩
  exact_mod_cast Fintype.card_ne_zero

lemma sum_out {V : Type} [AddCommGroup V] [Module K V] (x : X) (v : V) :
    ∑ z : X, ∑ _γ : x ⟶ z, wt K z • v = v := by
  have h : ∀ z : X, ∑ _γ : x ⟶ z, wt K z • v = ((Fintype.card (x ⟶ z) : K) * wt K x) • v := by
    intro z
    rw [Finset.sum_congr rfl (fun γ _ => by rw [← wt_eq K γ] :
      ∀ γ ∈ (Finset.univ : Finset (x ⟶ z)), wt K z • v = wt K x • v)]
    rw [Finset.sum_const, Finset.card_univ, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl (fun z _ => h z), ← Finset.sum_smul, ← Finset.sum_mul, card_mul_wt,
    one_smul]

lemma sum_in {V : Type} [AddCommGroup V] [Module K V] (x : X) (v : V) :
    ∑ z : X, ∑ _γ : z ⟶ x, wt K z • v = v := by
  refine Eq.trans ?_ (sum_out K x v)
  refine Finset.sum_congr rfl fun z _ => ?_
  exact Fintype.sum_equiv
    { toFun := fun γ : z ⟶ x => Groupoid.inv γ
      invFun := fun γ => Groupoid.inv γ
      left_inv := fun γ => by simp
      right_inv := fun γ => by simp } _ _ (fun _ => rfl)

end weights

section main
variable {K : Type} [Field K] [CharZero K] {C : Type 1} [Category.{0} C] [Preadditive C]
  [Linear K C] {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (f : X ⥤ Y)
  [∀ A : X ⥤ C, f.HasPointwiseLeftKanExtension A]

/-- The unit of the left Kan extension, with its type spelled out. -/
noncomputable def eta (A : X ⥤ C) (x : X) : A.obj x ⟶ (f.lan.obj A).obj (f.obj x) :=
  (f.leftKanExtensionUnit A).app x

lemma eta_nat (A : X ⥤ C) {x x' : X} (γ : x ⟶ x') :
    A.map γ ≫ eta f A x' = eta f A x ≫ (f.lan.obj A).map (f.map γ) :=
  (f.leftKanExtensionUnit A).naturality γ

lemma eta_natA {A A' : X ⥤ C} (φ : A ⟶ A') (x : X) :
    φ.app x ≫ eta f A' x = eta f A x ≫ (f.lan.map φ).app (f.obj x) :=
  congrArg (fun t => t.app x) (f.lanUnit.naturality φ)

/-- The structure maps of the push-forward. -/
noncomputable def io (A : X ⥤ C) (x : X) (y : Y) (u : f.obj x ⟶ y) :
    A.obj x ⟶ (f.lan.obj A).obj y :=
  eta f A x ≫ (f.lan.obj A).map u

lemma io_map (A : X ⥤ C) (x : X) {y y' : Y} (u : f.obj x ⟶ y) (v : y ⟶ y') :
    io f A x y u ≫ (f.lan.obj A).map v = io f A x y' (u ≫ v) := by
  unfold io
  rw [Functor.map_comp, Category.assoc]

lemma io_pre (A : X ⥤ C) {x x' : X} (γ : x ⟶ x') {y : Y} (u : f.obj x' ⟶ y) :
    A.map γ ≫ io f A x' y u = io f A x y (f.map γ ≫ u) := by
  unfold io
  rw [Functor.map_comp, ← Category.assoc, eta_nat, Category.assoc]

lemma io_nat {A A' : X ⥤ C} (φ : A ⟶ A') (x : X) (y : Y) (u : f.obj x ⟶ y) :
    io f A x y u ≫ (f.lan.map φ).app y = φ.app x ≫ io f A' x y u := by
  unfold io
  rw [Category.assoc, NatTrans.naturality, ← Category.assoc, ← eta_natA, Category.assoc]

lemma io_ext (A : X ⥤ C) {y : Y} {Z : C} {g h : (f.lan.obj A).obj y ⟶ Z}
    (H : ∀ x (u : f.obj x ⟶ y), io f A x y u ≫ g = io f A x y u ≫ h) : g = h := by
  refine (f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).hom_ext fun j => ?_
  exact H j.left j.hom

lemma io_desc (A : X ⥤ C) {y : Y} {Z : C} (m : ∀ x, (f.obj x ⟶ y) → (A.obj x ⟶ Z))
    (hm : ∀ x x' (γ : x ⟶ x') (u : f.obj x' ⟶ y), A.map γ ≫ m x' u = m x (f.map γ ≫ u)) :
    ∃ d : (f.lan.obj A).obj y ⟶ Z, ∀ x u, io f A x y u ≫ d = m x u := by
  let c : Cocone (CostructuredArrow.proj f y ⋙ A) :=
    { pt := Z
      ι := { app := fun j => m j.left j.hom
             naturality := fun i j φ => by
               have h1 := hm _ _ φ.left j.hom
               have h2 : f.map φ.left ≫ j.hom = i.hom := CostructuredArrow.w φ
               rw [h2] at h1
               exact h1.trans (Category.comp_id _).symm } }
  refine ⟨(f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).desc c, fun x u => ?_⟩
  exact (f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y).fac c (CostructuredArrow.mk u)

open Classical in
lemma counit_exists [∀ a b : X, Fintype (a ⟶ b)] (A : X ⥤ C) (x' : X) :
    ∃ d : (f.lan.obj A).obj (f.obj x') ⟶ A.obj x', ∀ x (u : f.obj x ⟶ f.obj x'),
      io f A x _ u ≫ d = ∑ γ : x ⟶ x', if f.map γ = u then A.map γ else 0 := by
  refine io_desc f A _ ?_
  intro x x₁ δ u
  rw [Preadditive.comp_sum]
  refine Fintype.sum_equiv
    { toFun := fun γ : x₁ ⟶ x' => δ ≫ γ
      invFun := fun γ => Groupoid.inv δ ≫ γ
      left_inv := fun γ => by simp
      right_inv := fun γ => by simp } _ _ ?_
  intro γ
  change _ = if f.map (δ ≫ γ) = f.map δ ≫ u then A.map (δ ≫ γ) else 0
  rw [Functor.map_comp, Functor.map_comp]
  by_cases h : f.map γ = u
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h ((cancel_epi _).1 h')), comp_zero]

variable [Fintype X] [∀ a b : X, Fintype (a ⟶ b)] [∀ a b : Y, Fintype (a ⟶ b)]

/-- Components of the counit. -/
noncomputable def ct (A : X ⥤ C) (x' : X) : (f.lan.obj A).obj (f.obj x') ⟶ A.obj x' :=
  (counit_exists f A x').choose

open Classical in
lemma io_ct (A : X ⥤ C) (x x' : X) (u : f.obj x ⟶ f.obj x') :
    io f A x _ u ≫ ct f A x' = ∑ γ : x ⟶ x', if f.map γ = u then A.map γ else 0 :=
  (counit_exists f A x').choose_spec x u

lemma ct_nat (A : X ⥤ C) {x₁ x₂ : X} (δ : x₁ ⟶ x₂) :
    (f.lan.obj A).map (f.map δ) ≫ ct f A x₂ = ct f A x₁ ≫ A.map δ := by
  classical
  refine io_ext f A fun x u => ?_
  rw [← Category.assoc, io_map, io_ct, ← Category.assoc, io_ct, Preadditive.sum_comp]
  symm
  refine Fintype.sum_equiv
    { toFun := fun γ : x ⟶ x₁ => γ ≫ δ
      invFun := fun γ => γ ≫ Groupoid.inv δ
      left_inv := fun γ => by simp
      right_inv := fun γ => by simp } _ _ ?_
  intro γ
  change _ = if f.map (γ ≫ δ) = u ≫ f.map δ then A.map (γ ≫ δ) else 0
  rw [Functor.map_comp, Functor.map_comp]
  by_cases h : f.map γ = u
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h ((cancel_mono _).1 h')), zero_comp]

/-- The counit as a morphism of local systems. -/
noncomputable def ctN (A : X ⥤ C) : f ⋙ f.lan.obj A ⟶ A where
  app x := ct f A x
  naturality _ _ δ := ct_nat f A δ

lemma ctN_nat {A A' : X ⥤ C} (φ : A ⟶ A') (x' : X) :
    (f.lan.map φ).app (f.obj x') ≫ ct f A' x' = ct f A x' ≫ φ.app x' := by
  classical
  refine io_ext f A fun x u => ?_
  rw [← Category.assoc, io_nat, Category.assoc, io_ct, ← Category.assoc, io_ct,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  split_ifs
  · exact (φ.naturality γ).symm
  · simp

variable (K) in
/-- Components of the unit: a weighted sum over the homotopy fibre. -/
noncomputable def un (B : Y ⥤ C) (y : Y) : B.obj y ⟶ (f.lan.obj (f ⋙ B)).obj y :=
  ∑ x : X, ∑ u : f.obj x ⟶ y, wt K x • (B.map (Groupoid.inv u) ≫ io f (f ⋙ B) x y u)

lemma un_nat (B : Y ⥤ C) {y y' : Y} (v : y ⟶ y') :
    B.map v ≫ un K f B y' = un K f B y ≫ (f.lan.obj (f ⋙ B)).map v := by
  unfold un
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  symm
  refine Fintype.sum_equiv
    { toFun := fun u : f.obj x ⟶ y => u ≫ v
      invFun := fun u => u ≫ Groupoid.inv v
      left_inv := fun γ => by simp
      right_inv := fun γ => by simp } _ _ ?_
  intro u
  change _ = B.map v ≫ (wt K x • (B.map (Groupoid.inv (u ≫ v)) ≫ io f (f ⋙ B) x y' (u ≫ v)))
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_map, ← Category.assoc,
    ← Functor.map_comp]
  congr 3
  simp [Groupoid.inv_eq_inv]

lemma un_natB {B B' : Y ⥤ C} (φ : B ⟶ B') (y : Y) :
    φ.app y ≫ un K f B' y = un K f B y ≫ (f.lan.map (Functor.whiskerLeft f φ)).app y := by
  unfold un
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_nat, ← Category.assoc,
    ← φ.naturality, Category.assoc]
  rfl

lemma tri1 (B : Y ⥤ C) (x' : X) : un K f B (f.obj x') ≫ ct f (f ⋙ B) x' = 𝟙 _ := by
  classical
  unfold un
  rw [Preadditive.sum_comp]
  refine Eq.trans ?_ (sum_in K x' (𝟙 (B.obj (f.obj x'))))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Preadditive.sum_comp]
  have h : ∀ u : f.obj x ⟶ f.obj x',
      (wt K x • (B.map (Groupoid.inv u) ≫ io f (f ⋙ B) x _ u)) ≫ ct f (f ⋙ B) x' =
      ∑ γ : x ⟶ x', if f.map γ = u then wt K x • 𝟙 (B.obj (f.obj x')) else 0 := by
    intro u
    rw [Linear.smul_comp, Category.assoc, io_ct, Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with hγ
    · subst hγ
      congr 1
      change B.map (Groupoid.inv (f.map γ)) ≫ B.map (f.map γ) = _
      rw [← Functor.map_comp, Groupoid.inv_comp, B.map_id]
    · simp
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma tri2 (A : X ⥤ C) (y : Y) :
    un K f (f.lan.obj A) y ≫ (f.lan.map (ctN f A)).app y = 𝟙 _ := by
  classical
  refine io_ext f A fun x u => ?_
  rw [Category.comp_id]
  unfold un
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Eq.trans ?_ (sum_out K x (io f A x y u))
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  have h : ∀ u₁ : f.obj x₁ ⟶ y,
      io f A x y u ≫ (wt K x₁ • ((f.lan.obj A).map (Groupoid.inv u₁) ≫
        io f (f ⋙ f.lan.obj A) x₁ y u₁)) ≫ (f.lan.map (ctN f A)).app y =
      ∑ γ : x ⟶ x₁, if u₁ = Groupoid.inv (f.map γ) ≫ u then wt K x₁ • io f A x y u else 0 := by
    intro u₁
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, io_nat, ← Category.assoc, io_map]
    change wt K x₁ • (io f A x _ (u ≫ Groupoid.inv u₁) ≫ ct f A x₁ ≫ io f A x₁ y u₁) = _
    rw [← Category.assoc, io_ct, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    by_cases hγ : f.map γ = u ≫ Groupoid.inv u₁
    · have h1 : f.map γ ≫ u₁ = u := by rw [hγ]; simp
      rw [if_pos hγ, if_pos (by rw [← h1]; simp), io_pre, h1]
    · rw [if_neg hγ, if_neg (fun h' => hγ (by rw [h']; simp [Groupoid.inv_eq_inv]))]
      simp
  rw [Finset.sum_congr rfl (fun u _ => h u), Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.sum_ite_eq']
  simp

variable (K) in
/-- Push-forward is right adjoint to pull-back. -/
noncomputable def rightAdj : pull f C ⊣ f.lan :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun B =>
            { app := fun y => un K f B y
              naturality := fun _ _ v => un_nat f B v }
          naturality := fun B B' φ => by
            ext y
            exact un_natB f φ y }
      counit :=
        { app := fun A => ctN f A
          naturality := fun A A' φ => by
            ext x
            exact ctN_nat f φ x }
      left_triangle := by
        ext B x
        change un K f B (f.obj x) ≫ 𝟙 _ ≫ ct f (f ⋙ B) x = 𝟙 _
        rw [Category.id_comp]
        exact tri1 f B x
      right_triangle := by
        ext A y
        change un K f (f.lan.obj A) y ≫ 𝟙 _ ≫ (f.lan.map (ctN f A)).app y = 𝟙 _
        rw [Category.id_comp]
        exact tri2 f A y }

end main

lemma ambidextrous (K : Type) [Field K] [CharZero K] (C : Type 1) [Category.{0} C]
    [Preadditive C] [Linear K C] [HasFiniteColimits C] (X : Type) [Groupoid.{0} X] [Finite X]
    [∀ a b : X, Finite (a ⟶ b)] (Y : Type) [Groupoid.{0} Y]
    [∀ a b : Y, Finite (a ⟶ b)] (f : X ⥤ Y) :
      ∃ S : (X ⥤ C) ⥤ (Y ⥤ C),
        Nonempty (S ⊣ pull f C) ∧ Nonempty (pull f C ⊣ S) ∧
        ∀ (A : X ⥤ C) (y : Y), ∃ c : Cocone (CostructuredArrow.proj f y ⋙ A),
          Nonempty (IsColimit c) ∧ c.pt = (S.obj A).obj y := by
  have hp : ∀ A : X ⥤ C, f.HasPointwiseLeftKanExtension A := pointwise f
  let := Fintype.ofFinite X
  let : ∀ a b : X, Fintype (a ⟶ b) := fun _ _ => Fintype.ofFinite _
  let : ∀ a b : Y, Fintype (a ⟶ b) := fun _ _ => Fintype.ofFinite _
  exact ⟨f.lan, ⟨f.lanAdjunction C⟩, ⟨rightAdj K f⟩, fun A y =>
    ⟨_, ⟨f.isPointwiseLeftKanExtensionLeftKanExtensionUnit A y⟩, rfl⟩⟩

/-- Pulling back from the point is the constant local system. -/
def constIso (X : Type) [Groupoid.{0} X] (C : Type 1) [Category.{0} C] :
    (Functor.equiv (C := C)).inverse ⋙ pull (Functor.star X) C ≅ Functor.const X :=
  NatIso.ofComponents (fun c => NatIso.ofComponents (fun _ => Iso.refl c)) (by
    intro c d g
    ext x
    change g ≫ 𝟙 d = 𝟙 c ≫ g
    simp)

/-- A left adjoint of the constant functor computes colimits. -/
def colimOfAdj {X : Type} [Groupoid.{0} X] {C : Type 1} [Category.{0} C] {L : (X ⥤ C) ⥤ C}
    (adj : L ⊣ Functor.const X) (A : X ⥤ C) :
    IsColimit (⟨L.obj A, adj.unit.app A⟩ : Cocone A) where
  desc s := (adj.homEquiv _ _).symm s.ι
  fac s j := by
    have h : (adj.homEquiv A s.pt) ((adj.homEquiv A s.pt).symm s.ι) = s.ι :=
      Equiv.apply_symm_apply _ _
    rw [adj.homEquiv_unit] at h
    exact congrArg (fun t => t.app j) h
  uniq s m hm := by
    apply (adj.homEquiv A s.pt).injective
    rw [Equiv.apply_symm_apply, adj.homEquiv_unit]
    ext j
    exact hm j

end OMA.S_mo_110435

open OMA.S_mo_110435 in
theorem OMA.solution : type_of% @OMA.S_mo_110435.main := by
  intro K _ _ C _ _ _ _ X _ _ _
  refine ⟨fun Y _ _ _ f => ambidextrous K C X Y f, ?_⟩
  have hfin : ∀ a b : Discrete PUnit.{1}, Finite (a ⟶ b) := fun a b => inferInstance
  obtain ⟨S, ⟨h1⟩, ⟨h2⟩, _⟩ := ambidextrous K C X (Discrete PUnit.{1}) (Functor.star X)
  have a1 : S ⋙ (Functor.equiv (C := C)).functor ⊣ Functor.const X :=
    (h1.comp (Functor.equiv (C := C)).toAdjunction).ofNatIsoRight (constIso X C)
  have a2 : Functor.const X ⊣ S ⋙ (Functor.equiv (C := C)).functor :=
    ((Functor.equiv (C := C)).symm.toAdjunction.comp h2).ofNatIsoLeft (constIso X C)
  exact ⟨_, ⟨a1⟩, ⟨a2⟩, fun A => ⟨⟨_, ⟨colimOfAdj a1 A⟩, rfl⟩,
    ⟨coneOfAdj a2 A, ⟨isLimitConeOfAdj a2 A⟩, rfl⟩⟩⟩
