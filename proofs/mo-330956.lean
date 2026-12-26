import OMAStatements.S_mo_330956

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated OMA.S_mo_330956

namespace OMA.P330956

variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma mor3 {X Y K X' Y' K' : C} {f : X ⟶ Y} {i : Y ⟶ K} {q : K ⟶ X⟦(1 : ℤ)⟧} {f' : X' ⟶ Y'}
    {i' : Y' ⟶ K'} {q' : K' ⟶ X'⟦(1 : ℤ)⟧} (hK : Triangle.mk f i q ∈ distTriang C)
    (hK' : Triangle.mk f' i' q' ∈ distTriang C) (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : ∃ c : K ⟶ K', i ≫ c = b ≫ i' ∧ q ≫ a⟦(1 : ℤ)⟧' = c ≫ q' :=
  complete_distinguished_triangle_morphism _ _ hK hK' a b h

lemma yo2 {X Y K Z : C} {f : X ⟶ Y} {i : Y ⟶ K} {q : K ⟶ X⟦(1 : ℤ)⟧}
    (hK : Triangle.mk f i q ∈ distTriang C) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    ∃ u : K ⟶ Z, g = i ≫ u := Triangle.yoneda_exact₂ _ hK g h

lemma yo3 {X Y K Z : C} {f : X ⟶ Y} {i : Y ⟶ K} {q : K ⟶ X⟦(1 : ℤ)⟧}
    (hK : Triangle.mk f i q ∈ distTriang C) (g : K ⟶ Z) (h : i ≫ g = 0) :
    ∃ u : X⟦(1 : ℤ)⟧ ⟶ Z, g = q ≫ u := Triangle.yoneda_exact₃ _ hK g h

lemma yo4 {X Y K Z : C} {f : X ⟶ Y} {i : Y ⟶ K} {q : K ⟶ X⟦(1 : ℤ)⟧}
    (hK : Triangle.mk f i q ∈ distTriang C) (g : X⟦(1 : ℤ)⟧ ⟶ Z) (h : q ≫ g = 0) :
    ∃ u : Y⟦(1 : ℤ)⟧ ⟶ Z, g = (-(f⟦(1 : ℤ)⟧')) ≫ u :=
  Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hK) g h

lemma co2 {X Y K Z : C} {f : X ⟶ Y} {i : Y ⟶ K} {q : K ⟶ X⟦(1 : ℤ)⟧}
    (hK : Triangle.mk f i q ∈ distTriang C) (g : Z ⟶ Y) (h : g ≫ i = 0) :
    ∃ u : Z ⟶ X, g = u ≫ f := Triangle.coyoneda_exact₂ _ hK g h

lemma value_of_toda {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {K : C} {i : Y ⟶ K}
    {q : K ⟶ X⟦(1 : ℤ)⟧} (hK : Triangle.mk f i q ∈ distTriang C) {β : X⟦(1 : ℤ)⟧ ⟶ W}
    (hβ : β ∈ Toda f g h) : ValueOn f g h i q β := by
  obtain ⟨K', i', q', hK', u, hu, hu'⟩ := hβ
  obtain ⟨c, h1, h2⟩ := mor3 hK hK' (𝟙 X) (𝟙 Y) (by rw [Category.id_comp, Category.comp_id])
  rw [Category.id_comp] at h1
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h2
  exact ⟨hK, c ≫ u, by rw [← Category.assoc, h1, hu], by
    rw [Category.assoc, hu', ← Category.assoc, ← h2]⟩

lemma toda_nonempty {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (Toda f g h).Nonempty ↔ f ≫ g = 0 ∧ g ≫ h = 0 := by
  constructor
  · rintro ⟨β, K, i, q, hK, u, hu, hu'⟩
    have h1 : f ≫ i = 0 := comp_distTriang_mor_zero₁₂ _ hK
    have h2 : i ≫ q = 0 := comp_distTriang_mor_zero₂₃ _ hK
    constructor
    · rw [← hu, ← Category.assoc, h1, zero_comp]
    · rw [← hu, Category.assoc, hu', ← Category.assoc, h2, zero_comp]
  · rintro ⟨h1, h2⟩
    obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle f
    obtain ⟨u, hu⟩ := yo2 hK g h1
    obtain ⟨β, hβ⟩ := yo3 hK (u ≫ h) (by rw [← Category.assoc, ← hu, h2])
    exact ⟨β, K, i, q, hK, u, hu.symm, hβ⟩

lemma rot3 {A B D : C} {f : A ⟶ B} {i : B ⟶ D} {q : D ⟶ A⟦(1 : ℤ)⟧}
    (hK : Triangle.mk f i q ∈ distTriang C) :
    Triangle.mk (-(f⟦(1 : ℤ)⟧')) (-(i⟦(1 : ℤ)⟧')) (-(q⟦(1 : ℤ)⟧')) ∈ distTriang C :=
  rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hK))

lemma toda_coset {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (β₀ : X⟦(1 : ℤ)⟧ ⟶ W)
    (h0 : β₀ ∈ Toda f g h) (β : X⟦(1 : ℤ)⟧ ⟶ W) : β ∈ Toda f g h ↔
      ∃ (a : X⟦(1 : ℤ)⟧ ⟶ Z) (b : Y⟦(1 : ℤ)⟧ ⟶ W), β = β₀ + a ≫ h + f⟦(1 : ℤ)⟧' ≫ b := by
  obtain ⟨K, i, q, hK, u, hu, hu'⟩ := h0
  have h2 : i ≫ q = 0 := comp_distTriang_mor_zero₂₃ _ hK
  have h3 : q ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hK
  constructor
  · intro hβ
    obtain ⟨-, v, hv, hv'⟩ := value_of_toda hK hβ
    obtain ⟨a, ha⟩ := yo3 hK (v - u) (by
      rw [Preadditive.comp_sub, hv, hu, sub_self])
    have h4 : q ≫ (β - β₀ - a ≫ h) = 0 := by
      rw [Preadditive.comp_sub, Preadditive.comp_sub, ← hv', ← hu', ← Category.assoc, ← ha,
        Preadditive.sub_comp, sub_self]
    obtain ⟨b, hb⟩ := yo4 hK (β - β₀ - a ≫ h) h4
    refine ⟨a, -b, ?_⟩
    rw [Preadditive.comp_neg, ← Preadditive.neg_comp, ← hb]
    abel
  · rintro ⟨a, b, rfl⟩
    refine ⟨K, i, q, hK, u + q ≫ a, ?_, ?_⟩
    · rw [Preadditive.comp_add, hu, ← Category.assoc, h2, zero_comp, add_zero]
    · rw [Preadditive.add_comp, hu', Preadditive.comp_add, Preadditive.comp_add,
        ← Category.assoc q (f⟦(1 : ℤ)⟧') b, h3, zero_comp, add_zero, Category.assoc]

lemma toda_zero {X Y Z W : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {K : C} {i : Y ⟶ K}
    {q : K ⟶ X⟦(1 : ℤ)⟧} (hK : Triangle.mk f i q ∈ distTriang C) :
    0 ∉ Toda f g h ↔ ∀ u : K ⟶ Z, i ≫ u = g → u ≫ h ≠ 0 := by
  constructor
  · intro h0 u hu hu'
    exact h0 ⟨K, i, q, hK, u, hu, by rw [hu', comp_zero]⟩
  · intro H h0
    obtain ⟨-, u, hu, hu'⟩ := value_of_toda hK h0
    exact H u hu (by rw [hu', comp_zero])

lemma pδ (T : Tower C) (s : ℕ) : T.p s ≫ T.j s = 0 := comp_distTriang_mor_zero₁₂ _ (T.dist s)
lemma jδ (T : Tower C) (s : ℕ) : T.j s ≫ T.δ s = 0 := comp_distTriang_mor_zero₂₃ _ (T.dist s)
lemma δp (T : Tower C) (s : ℕ) : T.δ s ≫ (T.p s)⟦(1 : ℤ)⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (T.dist s)

lemma lift_j (T : Tower C) (s : ℕ) {X : C} (a : X ⟶ T.Y s) (ha : a ≫ T.j s = 0) :
    ∃ b : X ⟶ T.Y (s + 1), b ≫ T.p s = a := by
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ _ (T.dist s) a ha
  exact ⟨b, hb.symm⟩

lemma lift_δ (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) (hx : x ≫ T.δ s = 0) :
    ∃ b : X ⟶ T.Y s, b ≫ T.j s = x := by
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ _ (T.dist s) x hx
  exact ⟨b, hb.symm⟩

/-- lifting along the shifted map p. -/
lemma lift_j1 (T : Tower C) (s : ℕ) {X : C} (a : X ⟶ (T.Y s)⟦(1 : ℤ)⟧)
    (ha : a ≫ (T.j s)⟦(1 : ℤ)⟧' = 0) :
    ∃ b : X ⟶ (T.Y (s + 1))⟦(1 : ℤ)⟧, b ≫ (T.p s)⟦(1 : ℤ)⟧' = a := by
  obtain ⟨b, hb⟩ := co2 (rot3 (T.dist s)) a (by
    rw [Preadditive.comp_neg, ha, neg_zero])
  exact ⟨-b, by rw [hb, Preadditive.neg_comp, Preadditive.comp_neg]⟩

lemma lift_mem (T : Tower C) (s : ℕ) {X : C} (b : X ⟶ T.Y (s + 1)) :
    (b ≫ T.j (s + 1))⟦(1 : ℤ)⟧' ∈ Toda (b ≫ T.p s) (T.j s) (T.d s) := by
  obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle (b ≫ T.p s)
  obtain ⟨u, h1, h2⟩ := mor3 hK (T.dist s) b (𝟙 _) (by rw [Category.comp_id])
  refine ⟨K, i, q, hK, u, by rw [h1, Category.id_comp], ?_⟩
  rw [Tower.d, ← Category.assoc, ← h2, Functor.map_comp, Category.assoc]

lemma kill (T : Tower C) (s t : ℕ) {X : C} (a : X ⟶ T.Y s) (ha : a ≫ T.j s = 0)
    (b : (T.Y s)⟦(1 : ℤ)⟧ ⟶ (T.I t)⟦(1 : ℤ)⟧) : a⟦(1 : ℤ)⟧' ≫ b = 0 := by
  obtain ⟨b', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective b
  obtain ⟨c, rfl⟩ := T.factor s t b'
  rw [← Functor.map_comp, ← Category.assoc, ha, zero_comp, Functor.map_zero]

lemma toda_lift (T : Tower C) (s : ℕ) {X : C} (a : X ⟶ T.Y s) (ha : a ≫ T.j s = 0)
    (x : X ⟶ T.I (s + 1)) (hx : x⟦(1 : ℤ)⟧' ∈ Toda a (T.j s) (T.d s)) :
    ∃ b : X ⟶ T.Y (s + 1), b ≫ T.p s = a ∧ b ≫ T.j (s + 1) = x := by
  obtain ⟨b, rfl⟩ := lift_j T s a ha
  obtain ⟨c, e, h⟩ := (toda_coset _ _ _ _ (lift_mem T s b) _).1 hx
  rw [kill T s (s + 1) _ ha e, add_zero] at h
  obtain ⟨k, hk⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (c ≫ T.δ s)
  refine ⟨b + k, ?_, ?_⟩
  · have : k ≫ T.p s = 0 := by
      apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_comp, hk, Category.assoc, δp, comp_zero, Functor.map_zero]
    rw [Preadditive.add_comp, this, add_zero]
  · apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [h, Preadditive.add_comp, Functor.map_add, Functor.map_comp _ k, hk, Tower.d,
      Category.assoc]

lemma d2_mem (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) (y : X ⟶ (T.I (s + 2))⟦(1 : ℤ)⟧)
    (h : T.IsD2 s x y) : -(y⟦(1 : ℤ)⟧') ∈ Toda x (T.d s) ((T.d (s + 1))⟦(1 : ℤ)⟧') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle x
  obtain ⟨u, h1, h2⟩ := mor3 hK (rot3 (T.dist (s + 1))) (-w) (T.δ s) (by
      rw [Preadditive.neg_comp_neg, hw])
  refine ⟨K, i, q, hK, -u, ?_, ?_⟩
  · rw [Preadditive.comp_neg, h1, Preadditive.comp_neg, neg_neg, Tower.d]
  · rw [Tower.d, Functor.map_comp, ← Category.assoc, Preadditive.neg_comp,
      ← Preadditive.comp_neg, ← h2, Functor.map_neg, Functor.map_comp]
    simp

lemma d2_ne (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) :
    (∃ y, T.IsD2 s x y) ↔ x ≫ T.d s = 0 := by
  constructor
  · rintro ⟨y, w, hw, -⟩
    rw [Tower.d, ← Category.assoc, ← hw, Category.assoc, ← Functor.map_comp, pδ, Functor.map_zero,
      comp_zero]
  · intro h
    obtain ⟨w, hw⟩ := lift_j1 T (s + 1) (x ≫ T.δ s) (by rw [Category.assoc]; exact h)
    exact ⟨_, w, hw, rfl⟩

lemma d2_add (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) (y : X ⟶ (T.I (s + 2))⟦(1 : ℤ)⟧)
    (h : T.IsD2 s x y) (a : X ⟶ T.I (s + 1)) : T.IsD2 s x (y + a ≫ T.d (s + 1)) := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨w + a ≫ T.δ (s + 1), ?_, ?_⟩
  · rw [Preadditive.add_comp, hw, Category.assoc, δp, comp_zero, add_zero]
  · rw [Preadditive.add_comp, Tower.d, Category.assoc]

lemma e3 (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) : T.SurvivesToE3 s x ↔ T.IsD2 s x 0 := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ (T.p (s + 2))⟦(1 : ℤ)⟧', by rw [Category.assoc, hz], ?_⟩
    rw [Category.assoc, ← Functor.map_comp, pδ, Functor.map_zero, comp_zero]
  · rintro ⟨w, hw, h0⟩
    obtain ⟨z, hz⟩ := lift_j1 T (s + 2) w h0
    exact ⟨z, by rw [← Category.assoc, hz, hw]⟩

end OMA.P330956

open OMA.P330956

theorem OMA.solution : type_of% @OMA.S_mo_330956.main := by
  intro C _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z W f g h
    refine ⟨toda_nonempty f g h, toda_coset f g h, ?_⟩
    intro K i q hK
    exact ⟨fun β => ⟨value_of_toda hK, fun hv => ⟨K, i, q, hv⟩⟩, toda_zero hK⟩
  · intro T s X
    have key : ∀ x : X ⟶ T.I (s + 1),
        (x ≫ T.δ (s + 1) = 0 ↔ ∃ a : X ⟶ T.Y (s + 1), a ≫ T.j (s + 1) = x) := by
      intro x
      constructor
      · exact lift_δ T (s + 1) x
      · rintro ⟨a, rfl⟩
        rw [Category.assoc, jδ, comp_zero]
    refine ⟨fun x => ⟨key x, ?_⟩, ?_⟩
    · rw [key x]
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨b ≫ T.p s, by rw [Category.assoc, pδ, comp_zero], lift_mem T s b⟩
      · rintro ⟨a, ha, h⟩
        obtain ⟨b, -, hb⟩ := toda_lift T s a ha x h
        exact ⟨b, hb⟩
    · intro a ha
      constructor
      · intro H K i q hK u hu hu'
        apply H
        obtain ⟨b, hb, hb'⟩ := toda_lift T s a ha 0
          ⟨K, i, q, hK, u, hu, by rw [hu', Functor.map_zero, comp_zero]⟩
        obtain ⟨c, hc⟩ := lift_j T (s + 1) b hb'
        exact ⟨c, by rw [← Category.assoc, hc, hb]⟩
      · rintro H ⟨b, hb⟩
        obtain ⟨K, i, q, hK⟩ := distinguished_cocone_triangle a
        refine (toda_zero (g := T.j s) (h := T.d s) hK).2 (H K i q hK) ?_
        have := lift_mem T s (b ≫ T.p (s + 1))
        rw [Category.assoc, hb, Category.assoc, pδ, comp_zero, Functor.map_zero] at this
        exact this
  · intro T s X x
    refine ⟨d2_ne T s x, d2_mem T s x, e3 T s x, ?_, ?_, ?_⟩
    · intro h0 h
      apply h0
      have := d2_mem T s x 0 ((e3 T s x).1 h)
      rwa [Functor.map_zero, neg_zero] at this
    · intro h0
      have hx : x ≫ T.d s = 0 := ((toda_nonempty _ _ _).1 ⟨0, h0⟩).1
      obtain ⟨y, hy⟩ := (d2_ne T s x).2 hx
      obtain ⟨a, b, hab⟩ := (toda_coset _ _ _ _ (d2_mem T s x y hy) 0).1 h0
      obtain ⟨a', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective a
      obtain ⟨b', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective b
      refine ⟨b', ?_⟩
      have h2 := d2_add T s x y hy (-a')
      have h3 : y + (-a') ≫ T.d (s + 1) = x ≫ b' := by
        apply (shiftFunctor C (1 : ℤ)).map_injective
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_neg, ← Functor.map_add,
          ← Functor.map_add] at hab
        rw [← sub_eq_zero, ← Functor.map_sub, ← neg_eq_zero, ← Functor.map_neg, hab]
        congr 1
        rw [Preadditive.neg_comp]
        abel
      rwa [h3] at h2
    · intro hx H
      obtain ⟨y, hy⟩ := (d2_ne T s x).2 hx
      obtain ⟨a, ha⟩ := H _ (d2_mem T s x y hy)
      rw [e3]
      have h2 := d2_add T s x y hy a
      have h3 : y + a ≫ T.d (s + 1) = 0 := by
        apply (shiftFunctor C (1 : ℤ)).map_injective
        rw [Functor.map_add, ← ha, Functor.map_zero, add_neg_cancel]
      rwa [h3] at h2
