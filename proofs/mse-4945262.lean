import OMAStatements.S_mse_4945262

namespace OMA.P_mse_4945262

open OMA.S_mse_4945262
open CategoryTheory Category Limits Pretriangulated MonoidalCategory

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma module_local {E : C} (eta : 𝟙_ C ⟶ E) (M : C) (h : UnitalModule eta M) : IsLocal E M := by
  intro A hA f
  obtain ⟨a, ha⟩ := h
  have h1 : f = (λ_ A).inv ≫ (eta ▷ A) ≫ (E ◁ f) ≫ a := by
    calc f = f ≫ 𝟙 M := (comp_id f).symm
      _ = f ≫ (λ_ M).inv ≫ (eta ▷ M) ≫ a := by rw [ha]
      _ = (λ_ A).inv ≫ (𝟙_ C ◁ f) ≫ (eta ▷ M) ≫ a := by rw [← leftUnitor_inv_naturality_assoc]
      _ = (λ_ A).inv ≫ (eta ▷ A) ≫ (E ◁ f) ≫ a := by rw [whisker_exchange_assoc]
  have h2 : E ◁ f = 0 := IsZero.eq_of_src hA _ _
  rw [h1, h2, zero_comp, comp_zero, comp_zero]

lemma local_iso {E X Y : C} (e : X ≅ Y) (h : IsLocal E X) : IsLocal E Y := by
  intro A hA f
  have h1 := h A hA (f ≫ e.inv)
  calc f = (f ≫ e.inv) ≫ e.hom := by simp
    _ = 0 := by rw [h1, zero_comp]

lemma acyclic_shift {E : C} [(tensorLeft E).CommShift ℤ] {A : C} (h : Acyclic E A) (n : ℤ) : Acyclic E (A⟦n⟧) := by
  have h1 : IsZero ((shiftFunctor C n).obj ((tensorLeft E).obj A)) := (shiftFunctor C n).map_isZero h
  exact IsZero.of_iso h1 (((tensorLeft E).commShiftIso n).app A)

lemma local_shift {E : C} [(tensorLeft E).CommShift ℤ] {X : C} (h : IsLocal E X) (n : ℤ) : IsLocal E (X⟦n⟧) := by
  intro A hA f
  let e : (shiftFunctor C n).obj ((shiftFunctor C (-n)).obj A) ≅ A := (shiftEquiv C n).counitIso.app A
  obtain ⟨g, hg⟩ := (shiftFunctor C n).map_surjective (e.hom ≫ f)
  have h1 : g = 0 := h _ (acyclic_shift hA (-n)) g
  rw [h1, Functor.map_zero] at hg
  calc f = e.inv ≫ e.hom ≫ f := by simp
    _ = 0 := by rw [← hg, comp_zero]

lemma local_ext {E : C} (T : Triangle C) (hT : T ∈ distTriang C) (h1 : IsLocal E T.obj₁) (h3 : IsLocal E T.obj₃) :
    IsLocal E T.obj₂ := by
  intro A hA f
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f (h3 A hA _)
  rw [hg, h1 A hA g, zero_comp]

lemma local_pi {E : C} (X : ℕ → C) [HasProduct X] (h : ∀ n, IsLocal E (X n)) : IsLocal E (∏ᶜ X) := by
  intro A hA f
  apply Pi.hom_ext
  intro n
  rw [h n A hA (f ≫ Pi.π X n), zero_comp]

lemma tower_local {E : C} [(tensorLeft E).CommShift ℤ] (eta : 𝟙_ C ⟶ E) (X : ℕ → C) (p : ∀ n, X (n + 1) ⟶ X n)
    (h : ModuleTower eta X p) (n : ℕ) : IsLocal E (X n) := by
  induction n with
  | zero =>
    intro A _ f
    exact IsZero.eq_of_tgt h.1 _ _
  | succ n ih =>
    obtain ⟨M, K, m, i, d, hM, ⟨e⟩, hT⟩ := h.2 n
    have hK : IsLocal E K := local_iso e.symm (local_shift (module_local eta M hM) m)
    exact local_ext _ hT hK ih

lemma holim_local {E : C} [(tensorLeft E).CommShift ℤ] (X : ℕ → C) (p : ∀ n, X (n + 1) ⟶ X n) [HasProduct X] (P : C)
    (pr : ∀ n, P ⟶ X n) (h : ∀ n, IsLocal E (X n)) (hP : IsHoLim X p P pr) : IsLocal E P := by
  obtain ⟨d, hT⟩ := hP
  have hQ := local_pi X h
  exact local_ext _ (inv_rot_of_distTriang _ hT) (local_shift hQ (-1)) hQ

lemma cone_acyclic {E : C} [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] (T : Triangle C)
    (hT : T ∈ distTriang C) (h : Equivalence E T.mor₁) : Acyclic E T.obj₃ := by
  have h1 := (tensorLeft E).map_distinguished T hT
  exact (Triangle.isZero₃_iff_isIso₁ _ h1).2 h

lemma univ {E : C} [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] {X Y Z : C} (l : X ⟶ Y)
    (hl : Equivalence E l) (hZ : IsLocal E Z) : Function.Bijective (fun g : Y ⟶ Z => l ≫ g) := by
  obtain ⟨W, a, b, hT⟩ := distinguished_cocone_triangle l
  have hW : Acyclic E W := cone_acyclic _ hT hl
  constructor
  · intro g g' hg
    have h0 : l ≫ (g - g') = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.2 hg
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT (g - g') h0
    have hk0 : k = 0 := hZ W hW k
    have h1 : g - g' = a ≫ k := hk
    have h2 : a ≫ k = 0 := by rw [hk0]; exact comp_zero
    exact sub_eq_zero.1 (h1.trans h2)
  · intro h
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) h (hZ _ (acyclic_shift hW (-1)) _)
    exact ⟨k, hk.symm⟩

lemma uniq {E : C} [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] {X Y Z : C} (l : X ⟶ Y) (k : X ⟶ Z)
    (hl : IsLocalisation E l) (hk : IsLocalisation E k) : ∃! e : Y ≅ Z, l ≫ e.hom = k := by
  obtain ⟨u, hu⟩ := (univ l hl.1 hk.2).2 k
  obtain ⟨w, hw⟩ := (univ k hk.1 hl.2).2 l
  have hu' : l ≫ u = k := hu
  have hw' : k ≫ w = l := hw
  have h1 : u ≫ w = 𝟙 Y := by
    apply (univ l hl.1 hl.2).1
    change l ≫ u ≫ w = l ≫ 𝟙 Y
    rw [← assoc, hu', hw', comp_id]
  have h2 : w ≫ u = 𝟙 Z := by
    apply (univ k hk.1 hk.2).1
    change k ≫ w ≫ u = k ≫ 𝟙 Z
    rw [← assoc, hw', hu', comp_id]
  refine ⟨⟨u, w, h1, h2⟩, hu', ?_⟩
  intro e he
  apply Iso.ext
  apply (univ l hl.1 hk.2).1
  change l ≫ e.hom = l ≫ u
  rw [he, hu']

lemma vanish {E : C} [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] {X Y : C} (l : X ⟶ Y) (hl : IsLocalisation E l) : IsZero Y ↔ Acyclic E X := by
  have hi : IsIso (E ◁ l) := hl.1
  constructor
  · intro hY
    have h1 : IsZero ((tensorLeft E).obj Y) := (tensorLeft E).map_isZero hY
    exact IsZero.of_iso h1 (asIso (E ◁ l))
  · intro hX
    have hY : Acyclic E Y := IsZero.of_iso hX (asIso (E ◁ l)).symm
    exact (IsZero.iff_id_eq_zero Y).2 (hl.2 Y hY (𝟙 Y))

end OMA.P_mse_4945262

open OMA.P_mse_4945262 OMA.S_mse_4945262 in
theorem OMA.solution : type_of% @OMA.S_mse_4945262.main := by
  intro C _ _ _ _ _ _ _ E _ _ eta
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M m hM
    exact local_shift (module_local eta M hM) m
  · intro X p _ P pr hX hP
    have h := holim_local X p P pr (tower_local eta X p hX) hP
    exact ⟨h, fun Y l hl => ⟨hl, h⟩⟩
  · intro X Y Z l hl hZ
    exact univ l hl hZ
  · intro X Y Z l k hl hk
    exact uniq l k hl hk
  · intro X Y l hl
    exact vanish l hl
