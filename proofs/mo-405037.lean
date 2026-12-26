import OMAStatements.S_mo_405037

open CategoryTheory Limits Triangulated Pretriangulated OMA.S_mo_405037

universe v u

section
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : TStructure C)

/-- g induces an isomorphism on cohomology in degree i. -/
def HI (i : ℤ) {X Y : C} (g : X ⟶ Y) : Prop := IsIso ((t.truncGELE i i).map g)

lemma HI.comp {i : ℤ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : HI t i f) (hg : HI t i g) :
    HI t i (f ≫ g) := by
  unfold HI at *
  rw [Functor.map_comp]
  infer_instance

lemma HI.of_left {i : ℤ} {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (hf : HI t i f) :
    HI t i g := by
  unfold HI at *
  have : (t.truncGELE i i).map f ≫ (t.truncGELE i i).map g = 𝟙 _ := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  have h2 : (t.truncGELE i i).map g = inv ((t.truncGELE i i).map f) :=
    (IsIso.inv_eq_of_hom_inv_id this).symm
  rw [h2]; infer_instance

lemma HI.of_right {i : ℤ} {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (hg : HI t i g) :
    HI t i f := by
  unfold HI at *
  have : (t.truncGELE i i).map f ≫ (t.truncGELE i i).map g = 𝟙 _ := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  have h2 : (t.truncGELE i i).map f = inv ((t.truncGELE i i).map g) :=
    (IsIso.inv_eq_of_inv_hom_id this).symm
  rw [h2]; infer_instance

lemma HI.of_le {i : ℤ} {X Y : C} {g : X ⟶ Y} (h : IsIso ((t.truncLE i).map g)) : HI t i g :=
  Functor.map_isIso (t.truncGE i) ((t.truncLE i).map g)

lemma HI.of_ge {i : ℤ} {X Y : C} {g : X ⟶ Y} (h : IsIso ((t.truncGE i).map g)) : HI t i g := by
  have h1 : IsIso ((t.truncLEGE i i).map g) := Functor.map_isIso (t.truncLE i) ((t.truncGE i).map g)
  exact (NatIso.isIso_map_iff (t.truncGELEIsoLEGE i i) g).2 h1

lemma HI.tri₁ {i : ℤ} (T : Triangle C) (hT : T ∈ distTriang C) (h : t.IsGE T.obj₃ (i + 1)) :
    HI t i T.mor₁ := HI.of_le t (t.isIso₁_truncLE_map_of_isGE T hT i (i + 1) rfl h)

lemma HI.tri₂ {i : ℤ} (T : Triangle C) (hT : T ∈ distTriang C) (h : t.IsLE T.obj₁ (i - 1)) :
    HI t i T.mor₂ := HI.of_ge t (t.isIso₂_truncGE_map_of_isLE T hT (i - 1) i (by lia) h)

lemma shift_mor₁ (T : Triangle C) (a : ℤ) (ha : Even a) :
    ((Triangle.shiftFunctor C a).obj T).mor₁ = T.mor₁⟦a⟧' := by
  have h : a.negOnePow • T.mor₁⟦a⟧' = T.mor₁⟦a⟧' := by rw [Int.negOnePow_even a ha, one_smul]
  exact h

lemma shift_mor₂ (T : Triangle C) (a : ℤ) (ha : Even a) :
    ((Triangle.shiftFunctor C a).obj T).mor₂ = T.mor₂⟦a⟧' := by
  have h : a.negOnePow • T.mor₂⟦a⟧' = T.mor₂⟦a⟧' := by rw [Int.negOnePow_even a ha, one_smul]
  exact h

lemma HI.shift₁ {i a : ℤ} (ha : Even a) (T : Triangle C) (hT : T ∈ distTriang C)
    (h : t.IsGE T.obj₃ (i + a + 1)) : HI t i (T.mor₁⟦a⟧') := by
  rw [← shift_mor₁ T a ha]
  exact HI.tri₁ t _ (Triangle.shift_distinguished T hT a)
    (t.isGE_shift T.obj₃ (i + a + 1) a (i + 1) (by lia))

lemma HI.shift₂ {i a : ℤ} (ha : Even a) (T : Triangle C) (hT : T ∈ distTriang C)
    (h : t.IsLE T.obj₁ (i + a - 1)) : HI t i (T.mor₂⟦a⟧') := by
  rw [← shift_mor₂ T a ha]
  exact HI.tri₂ t _ (Triangle.shift_distinguished T hT a)
    (t.isLE_shift T.obj₁ (i + a - 1) a (i - 1) (by lia))

/-- The canonical zigzag for objects concentrated in degree m. -/
lemma pure_iso (m : ℤ) (X : C) [t.IsLE X m] [t.IsGE X m] :
    Nonempty (X ≅ (t.truncGELE m m).obj X) :=
  ⟨(asIso ((t.truncLEι m).app X)).symm ≪≫ asIso ((t.truncGEπ m).app ((t.truncLE m).obj X))⟩

lemma isIso_of_HI (m : ℤ) {X Y : C} [t.IsLE X m] [t.IsGE X m] [t.IsLE Y m] [t.IsGE Y m]
    (f : X ⟶ Y) (h : HI t m f) : IsIso f := by
  have h1 : IsIso ((t.truncLE m).map f) := by
    have e := (t.truncGEπ m).naturality ((t.truncLE m).map f)
    have h' : IsIso ((t.truncGE m).map ((t.truncLE m).map f)) := h
    have : IsIso ((t.truncLE m).map f ≫ (t.truncGEπ m).app ((t.truncLE m).obj Y)) := by
      have e' : (t.truncLE m).map f ≫ (t.truncGEπ m).app ((t.truncLE m).obj Y) =
        (t.truncGEπ m).app ((t.truncLE m).obj X) ≫ (t.truncGE m).map ((t.truncLE m).map f) := e
      rw [e']; infer_instance
    exact IsIso.of_isIso_comp_right _ ((t.truncGEπ m).app ((t.truncLE m).obj Y))
  have e : (t.truncLE m).map f ≫ (t.truncLEι m).app Y = (t.truncLEι m).app X ≫ f :=
    (t.truncLEι m).naturality f
  have : IsIso ((t.truncLEι m).app X ≫ f) := by rw [← e]; infer_instance
  exact IsIso.of_isIso_comp_left ((t.truncLEι m).app X) f

/-- K is the direct sum of the objects X i for i in S. -/
def Dec (S : Finset ℤ) (X : ℤ → C) (K : C) : Prop :=
  ∃ (a : ∀ i, X i ⟶ K) (b : ∀ i, K ⟶ X i), (∀ i ∈ S, a i ≫ b i = 𝟙 _) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → a i ≫ b j = 0) ∧ ∑ i ∈ S, b i ≫ a i = 𝟙 K

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [HasShift C ℤ] [Pretriangulated C] [IsTriangulated C] in
lemma Dec.single {m : ℤ} {X : ℤ → C} {K : C} (h : Nonempty (K ≅ X m)) : Dec {m} X K := by
  classical
  obtain ⟨e⟩ := h
  refine ⟨fun i => if h : i = m then eqToHom (by rw [h]) ≫ e.inv else 0,
    fun i => if h : i = m then e.hom ≫ eqToHom (by rw [h]) else 0, ?_, ?_, ?_⟩
  · intro i hi
    obtain rfl := Finset.mem_singleton.1 hi
    simp
  · intro i hi j hj hij
    exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hij
  · simp

lemma Dec.iso {S : Finset ℤ} {X X' : ℤ → C} {K : C} (h : Dec S X K)
    (e : ∀ i ∈ S, Nonempty (X i ≅ X' i)) : Dec S X' K := by
  classical
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have e : ∀ i, i ∈ S → (X i ≅ X' i) := fun i hi => (e i hi).some
  refine ⟨fun i => if h : i ∈ S then (e i h).inv ≫ a i else 0,
    fun i => if h : i ∈ S then b i ≫ (e i h).hom else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp only [dif_pos hi, Category.assoc]
    rw [reassoc_of% (h1 i hi)]
    simp
  · intro i hi j hj hij
    simp only [dif_pos hi, dif_pos hj, Category.assoc]
    rw [reassoc_of% (h2 i hi j hj hij)]
    simp
  · rw [← h3]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [dif_pos hi]

lemma Dec.add {S S' : Finset ℤ} {X : ℤ → C} {K P Q : C} (e : K ≅ P ⊞ Q) (hd : Disjoint S S')
    (hP : Dec S X P) (hQ : Dec S' X Q) : Dec (S ∪ S') X K := by
  classical
  obtain ⟨a, b, h1, h2, h3⟩ := hP
  obtain ⟨a', b', h1', h2', h3'⟩ := hQ
  have hn : ∀ i ∈ S', i ∉ S := fun i hi hi' => Finset.disjoint_left.1 hd hi' hi
  refine ⟨fun i => if i ∈ S then a i ≫ biprod.inl ≫ e.inv else a' i ≫ biprod.inr ≫ e.inv,
    fun i => if i ∈ S then e.hom ≫ biprod.fst ≫ b i else e.hom ≫ biprod.snd ≫ b' i, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i ∈ S
    · simp [h, h1 i h]
    · have := (Finset.mem_union.1 hi).resolve_left h
      simp [h, h1' i this]
  · intro i hi j hj hij
    by_cases h : i ∈ S <;> by_cases h' : j ∈ S
    · simp [h, h', h2 i h j h' hij]
    · simp [h, h']
    · simp [h, h']
    · simp [h, h', h2' i ((Finset.mem_union.1 hi).resolve_left h) j
        ((Finset.mem_union.1 hj).resolve_left h') hij]
  · rw [Finset.sum_union hd]
    have e1 : ∑ i ∈ S, (if i ∈ S then e.hom ≫ biprod.fst ≫ b i else e.hom ≫ biprod.snd ≫ b' i) ≫
        (if i ∈ S then a i ≫ biprod.inl ≫ e.inv else a' i ≫ biprod.inr ≫ e.inv) =
        e.hom ≫ biprod.fst ≫ (∑ i ∈ S, b i ≫ a i) ≫ biprod.inl ≫ e.inv := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    have e2 : ∑ i ∈ S', (if i ∈ S then e.hom ≫ biprod.fst ≫ b i else e.hom ≫ biprod.snd ≫ b' i) ≫
        (if i ∈ S then a i ≫ biprod.inl ≫ e.inv else a' i ≫ biprod.inr ≫ e.inv) =
        e.hom ≫ biprod.snd ≫ (∑ i ∈ S', b' i ≫ a' i) ≫ biprod.inr ≫ e.inv := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hn i hi]
    rw [e1, e2, h3, h3', Category.id_comp, Category.id_comp, ← Preadditive.comp_add]
    have h := congrArg (fun g => e.hom ≫ g ≫ e.inv) (biprod.total (X := P) (Y := Q))
    simp only [Preadditive.add_comp, Category.assoc, Category.id_comp, Iso.hom_inv_id] at h
    exact h

lemma Dec.toIso {S : Finset ℤ} {X : ℤ → C} {K : C} (h : Dec S X K) :
    Nonempty (K ≅ ⨁ fun i : S => X i) := by
  classical
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨⟨biproduct.lift fun i => b i, biproduct.desc fun i => a i, ?_, ?_⟩⟩
  · rw [biproduct.lift_desc, ← h3, ← Finset.sum_coe_sort S (fun i => b i ≫ a i)]
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    by_cases hij : i = j
    · subst hij
      rw [h1 i i.2, biproduct.ι_π_self]
    · rw [h2 i i.2 j j.2 (fun h => hij (Subtype.ext h)), biproduct.ι_π_ne _ hij]

omit [IsTriangulated C] in
lemma split_data (T : Triangle C) (hT : T ∈ distTriang C) (h0 : T.mor₃ = 0) :
    Nonempty (T.obj₂ ≅ T.obj₁ ⊞ T.obj₃) ∧ (∃ q : T.obj₃ ⟶ T.obj₂, q ≫ T.mor₂ = 𝟙 _) ∧
      ∃ q : T.obj₂ ⟶ T.obj₁, T.mor₁ ≫ q = 𝟙 _ := by
  obtain ⟨e, h1, h2⟩ := exists_iso_binaryBiproduct_of_distTriang T hT h0
  refine ⟨⟨e⟩, ⟨biprod.inr ≫ e.inv, ?_⟩, ⟨e.hom ≫ biprod.fst, ?_⟩⟩
  · rw [h2]; simp
  · rw [← Category.assoc, h1]; simp

lemma deligne (n : ℕ) : ∀ K : C, t.IsGE K (-n) → t.IsLE K n →
    (∀ i : ℕ, i ≤ n → ∃ ℓ : K ⟶ K⟦(2 * i : ℤ)⟧, HI t (-i) ℓ) →
    Dec (Finset.Icc (-n : ℤ) n) (fun i => (t.truncGELE i i).obj K) K := by
  classical
  induction n with
  | zero =>
    intro K h1 h2 _
    have h1 : t.IsGE K 0 := by simpa using h1
    have h2 : t.IsLE K 0 := by simpa using h2
    have : Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ) = {0} := by simp
    rw [this]
    exact Dec.single (pure_iso t 0 K)
  | succ n ih =>
    intro K hge hle hL
    obtain ⟨ℓ, hℓ⟩ := hL (n + 1) le_rfl
    let m : ℤ := ((n + 1 : ℕ) : ℤ)
    have hm : m = n + 1 := by simp [m]
    have hge : t.IsGE K (-m) := hge
    have hle : t.IsLE K m := hle
    -- the first truncation triangle B → K → K₁
    let T₁ := (t.triangleLEGE (-m) (-m + 1) rfl).obj K
    have hT₁ : T₁ ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ K
    let B := (t.truncLE (-m)).obj K
    let K₁ := (t.truncGE (-m + 1)).obj K
    let ι : B ⟶ K := (t.truncLEι (-m)).app K
    let g : K ⟶ K₁ := (t.truncGEπ (-m + 1)).app K
    -- the second truncation triangle K₂ → K₁ → D
    let T₂ := (t.triangleLEGE n m hm.symm).obj K₁
    have hT₂ : T₂ ∈ distTriang C := t.triangleLEGE_distinguished _ _ _ K₁
    let K₂ := (t.truncLE n).obj K₁
    let D := (t.truncGE m).obj K₁
    let ι' : K₂ ⟶ K₁ := (t.truncLEι n).app K₁
    let g' : K₁ ⟶ D := (t.truncGEπ m).app K₁
    have B1 : t.IsLE B (-m) := inferInstanceAs (t.IsLE ((t.truncLE (-m)).obj K) (-m))
    have B2 : t.IsGE B (-m) := inferInstanceAs (t.IsGE ((t.truncLE (-m)).obj K) (-m))
    have K1a : t.IsGE K₁ (-m + 1) := inferInstanceAs (t.IsGE ((t.truncGE (-m + 1)).obj K) (-m + 1))
    have K1b : t.IsLE K₁ m := inferInstanceAs (t.IsLE ((t.truncGE (-m + 1)).obj K) m)
    have K2a : t.IsGE K₂ (-m + 1) := inferInstanceAs (t.IsGE ((t.truncLE n).obj K₁) (-m + 1))
    have K2b : t.IsLE K₂ n := inferInstanceAs (t.IsLE ((t.truncLE n).obj K₁) n)
    have D1 : t.IsGE D m := inferInstanceAs (t.IsGE ((t.truncGE m).obj K₁) m)
    have D2 : t.IsLE D m := inferInstanceAs (t.IsLE ((t.truncGE m).obj K₁) m)
    have ev : ∀ i : ℕ, Even (2 * (i : ℤ)) := fun i => even_two_mul _
    -- the Lefschetz map between the extreme pieces
    let s : ℤ := 2 * ((n + 1 : ℕ) : ℤ)
    have hs : s = 2 * m := rfl
    let θ : B ⟶ D⟦s⟧ := ι ≫ ℓ ≫ g⟦s⟧' ≫ g'⟦s⟧'
    have D1' : t.IsGE (D⟦s⟧) (-m) := t.isGE_shift D m s (-m) (by lia)
    have D2' : t.IsLE (D⟦s⟧) (-m) := t.isLE_shift D m s (-m) (by lia)
    have hθ : IsIso θ := by
      refine isIso_of_HI t (-m) θ ?_
      refine HI.comp t (HI.tri₁ t T₁ hT₁ (inferInstanceAs (t.IsGE K₁ (-m + 1)))) ?_
      refine HI.comp t hℓ (HI.comp t ?_ ?_)
      · exact HI.shift₂ t (ev (n + 1)) T₁ hT₁ (t.isLE_of_le B (-m) _ (by lia))
      · exact HI.shift₂ t (ev (n + 1)) T₂ hT₂ (t.isLE_of_le K₂ n _ (by lia))
    -- both triangles split
    have mι : Mono ι := by
      have : IsSplitMono ι := ⟨⟨⟨ℓ ≫ g⟦s⟧' ≫ g'⟦s⟧' ≫ inv θ, by
        have h : (ι ≫ ℓ ≫ g⟦s⟧' ≫ g'⟦s⟧') ≫ inv θ = 𝟙 _ := IsIso.hom_inv_id θ
        simpa only [Category.assoc] using h⟩⟩⟩
      infer_instance
    have eg' : Epi g' := by
      let σ : D ⟶ K₁ := (shiftFunctor C s).preimage (inv θ ≫ ι ≫ ℓ ≫ g⟦s⟧')
      have : IsSplitEpi g' := ⟨⟨⟨σ, by
        apply (shiftFunctor C s).map_injective
        rw [Functor.map_comp, Functor.map_preimage, CategoryTheory.Functor.map_id]
        have h : inv θ ≫ (ι ≫ ℓ ≫ g⟦s⟧' ≫ g'⟦s⟧') = 𝟙 _ := IsIso.inv_hom_id θ
        simpa only [Category.assoc] using h⟩⟩⟩
      infer_instance
    obtain ⟨⟨e₁⟩, ⟨q, hq⟩, -⟩ := split_data T₁ hT₁ (Triangle.mor₃_eq_zero_of_mono₁ T₁ hT₁ mι)
    obtain ⟨⟨e₂⟩, -, ⟨q', hq'⟩⟩ := split_data T₂ hT₂ (Triangle.mor₃_eq_zero_of_epi₂ T₂ hT₂ eg')
    change K₁ ⟶ K at q
    change K₁ ⟶ K₂ at q'
    change q ≫ g = 𝟙 K₁ at hq
    change ι' ≫ q' = 𝟙 K₂ at hq'
    -- cohomology of the pieces
    have Hg : ∀ i : ℤ, -m + 1 ≤ i → HI t i g := fun i hi =>
      HI.tri₂ t T₁ hT₁ (t.isLE_of_le B (-m) _ (by lia))
    have Hι' : ∀ i : ℤ, i ≤ n → HI t i ι' := fun i hi =>
      HI.tri₁ t T₂ hT₂ (t.isGE_of_ge D _ m (by lia))
    have Hu : ∀ i : ℤ, -m + 1 ≤ i → i ≤ n → HI t i (ι' ≫ q) := fun i h1 h2 =>
      HI.comp t (Hι' i h2) (HI.of_right t hq (Hg i h1))
    have K2a' : t.IsGE K₂ (-(n : ℤ)) := by
      have : -(n : ℤ) = -m + 1 := by lia
      rw [this]; exact K2a
    have dec₂ := ih K₂ K2a' K2b (by
      intro i hi
      obtain ⟨k, hk⟩ := hL i (by lia)
      refine ⟨(ι' ≫ q) ≫ k ≫ g⟦(2 * i : ℤ)⟧' ≫ q'⟦(2 * i : ℤ)⟧',
        HI.comp t (Hu _ (by lia) (by lia)) (HI.comp t hk (HI.comp t ?_ ?_))⟩
      · exact HI.shift₂ t (ev i) T₁ hT₁ (t.isLE_of_le B (-m) _ (by lia))
      · refine HI.of_left t (f := ι'⟦(2 * i : ℤ)⟧') ?_ ?_
        · rw [← Functor.map_comp, hq', CategoryTheory.Functor.map_id]
        · exact HI.shift₁ t (ev i) T₂ hT₂ (t.isGE_of_ge D _ m (by lia)))
    have dec₂' : Dec (Finset.Icc (-n : ℤ) n) (fun i => (t.truncGELE i i).obj K) K₂ := by
      refine Dec.iso dec₂ fun i hi => ?_
      rw [Finset.mem_Icc] at hi
      have := Hu i (by lia) hi.2
      unfold HI at this
      exact ⟨asIso ((t.truncGELE i i).map (ι' ≫ q))⟩
    have decD : Dec {m} (fun i => (t.truncGELE i i).obj K) D := by
      refine Dec.single ?_
      obtain ⟨e⟩ := pure_iso t m D
      have h1 : HI t m (g ≫ g') := HI.comp t (Hg m (by lia))
        (HI.tri₂ t T₂ hT₂ (t.isLE_of_le K₂ n _ (by lia)))
      unfold HI at h1
      exact ⟨e ≪≫ (asIso ((t.truncGELE m m).map (g ≫ g'))).symm⟩
    have decB : Dec {-m} (fun i => (t.truncGELE i i).obj K) B := by
      refine Dec.single ?_
      obtain ⟨e⟩ := pure_iso t (-m) B
      have h1 : HI t (-m) ι := HI.tri₁ t T₁ hT₁ K1a
      unfold HI at h1
      exact ⟨e ≪≫ asIso ((t.truncGELE (-m) (-m)).map ι)⟩
    have d1 : Disjoint (Finset.Icc (-n : ℤ) n) {m} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Icc]; lia
    have d2 : Disjoint {-m} (Finset.Icc (-n : ℤ) n ∪ {m}) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      lia
    have fin := Dec.add e₁ d2 decB (Dec.add e₂ d1 dec₂' decD)
    have hS : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        {-m} ∪ (Finset.Icc (-n : ℤ) n ∪ {m}) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
      show -m ≤ x ∧ x ≤ m ↔ _
      lia
    rw [hS]
    exact fin
end

theorem OMA.solution : type_of% @OMA.S_mo_405037.main := by
  intro C _ _ _ _ _ _ _ t K n h1 h2 h
  exact Dec.toIso (deligne t n K h1 h2 fun i _ => h i)
