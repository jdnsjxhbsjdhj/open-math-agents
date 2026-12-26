import OMAStatements.S_mo_450749

/-!
Source: https://mathoverflow.net/questions/450749
Credit: @Kay0k1

Dimension shifting along free presentations: the uniform vanishing bound starts a descending
induction on the cohomological degree, and the two four lemmas carry it down.
-/

namespace OMA.P_mo_450749

open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated

section Four
variable {C : Type*} [Category* C] [Abelian C]
  {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C}
  (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄)
  (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) (g₃ : Y₃ ⟶ Y₄)
  (a₁ : X₁ ⟶ Y₁) (a₂ : X₂ ⟶ Y₂) (a₃ : X₃ ⟶ Y₃) (a₄ : X₄ ⟶ Y₄)

lemma four_mono (w₁ : f₁ ≫ a₂ = a₁ ≫ g₁) (w₂ : f₂ ≫ a₃ = a₂ ≫ g₂) (w₃ : f₃ ≫ a₄ = a₃ ≫ g₃)
    (z₁ : f₁ ≫ f₂ = 0) (z₂ : f₂ ≫ f₃ = 0) (z : g₁ ≫ g₂ = 0)
    (e : (ShortComplex.mk f₂ f₃ z₂).Exact) (e' : (ShortComplex.mk g₁ g₂ z).Exact)
    (i₁ : Epi a₁) (i₂ : Mono a₂) (i₄ : Mono a₄) : Mono a₃ := by
  apply Preadditive.mono_of_cancel_zero
  intro A u hu
  have h₂ : u ≫ f₃ = 0 := by
    rw [← cancel_mono a₄, Category.assoc, w₃, reassoc_of% hu, zero_comp, zero_comp]
  obtain ⟨A₁, π₁, _, v, hv⟩ := e.exact_up_to_refinements u h₂
  dsimp at v hv
  have h₃ : (v ≫ a₂) ≫ g₂ = 0 := by
    rw [Category.assoc, ← w₂, ← reassoc_of% hv, hu, comp_zero]
  obtain ⟨A₂, π₂, _, t, ht⟩ := e'.exact_up_to_refinements _ h₃
  dsimp at t ht
  obtain ⟨A₃, π₃, _, s, hs⟩ := surjective_up_to_refinements_of_epi a₁ t
  have h₄ : s ≫ f₁ = π₃ ≫ π₂ ≫ v := by
    rw [← cancel_mono a₂, Category.assoc, w₁, ← reassoc_of% hs, ← ht]
    simp
  rw [← cancel_epi π₁, comp_zero, hv, ← cancel_epi π₂, ← cancel_epi π₃, comp_zero,
    comp_zero, ← reassoc_of% h₄, z₁, comp_zero]

lemma four_epi (w₁ : f₁ ≫ a₂ = a₁ ≫ g₁) (w₂ : f₂ ≫ a₃ = a₂ ≫ g₂) (w₃ : f₃ ≫ a₄ = a₃ ≫ g₃)
    (z : f₂ ≫ f₃ = 0) (z₁ : g₁ ≫ g₂ = 0) (z₂ : g₂ ≫ g₃ = 0)
    (e : (ShortComplex.mk f₂ f₃ z).Exact) (e' : (ShortComplex.mk g₁ g₂ z₁).Exact)
    (i₁ : Epi a₁) (i₃ : Epi a₃) (i₄ : Mono a₄) : Epi a₂ := by
  rw [epi_iff_surjective_up_to_refinements]
  intro A u
  obtain ⟨A₁, π₁, _, v, hv⟩ := surjective_up_to_refinements_of_epi a₃ (u ≫ g₂)
  have h₂ : v ≫ f₃ = 0 := by
    rw [← cancel_mono a₄, Category.assoc, zero_comp, w₃, ← reassoc_of% hv, z₂, comp_zero,
      comp_zero]
  obtain ⟨A₂, π₂, _, t, ht⟩ := e.exact_up_to_refinements _ h₂
  dsimp at t ht
  have h₄ : (π₂ ≫ π₁ ≫ u - t ≫ a₂) ≫ g₂ = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, ← w₂,
      ← reassoc_of% ht, hv, sub_self]
  obtain ⟨A₃, π₃, _, s, hs⟩ := e'.exact_up_to_refinements _ h₄
  dsimp at s hs
  rw [Preadditive.comp_sub] at hs
  obtain ⟨A₄, π₄, _, r, hr⟩ := surjective_up_to_refinements_of_epi a₁ s
  refine ⟨A₄, π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance, π₄ ≫ π₃ ≫ t + r ≫ f₁, ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, Preadditive.add_comp, Category.assoc,
    Category.assoc, Category.assoc, w₁, ← reassoc_of% hr, ← hs, Preadditive.comp_sub]
  simp
end Four

section
variable {A B : Type 1} [Category.{0} A] [Abelian A] [Category.{0} B] [Abelian B]
  [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B]
  {F G : DerivedCategory A ⥤ DerivedCategory B}
  [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- The morphism of triangles induced by a natural transformation. -/
noncomputable def triMap (T : Triangle (DerivedCategory A)) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T where
  hom₁ := τ.app _
  hom₂ := τ.app _
  hom₃ := τ.app _
  comm₁ := τ.naturality _
  comm₂ := τ.naturality _
  comm₃ := by
    change (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
      τ.app T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁
    rw [Category.assoc, NatTrans.shift_app_comm, NatTrans.naturality_assoc]

lemma step (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (q : ℤ)
    (h2 : ∀ n, IsIso ((homologyFunctor B n).map (τ.app T.obj₂)))
    (h1 : IsIso ((homologyFunctor B (q+1)).map (τ.app T.obj₁))) :
    Epi ((homologyFunctor B q).map (τ.app T.obj₃)) ∧
    (Epi ((homologyFunctor B q).map (τ.app T.obj₁)) →
      Mono ((homologyFunctor B q).map (τ.app T.obj₃))) := by
  have dF := F.map_distinguished T hT
  have dG := G.map_distinguished T hT
  have i2 := h2 q
  have i2' := h2 (q+1)
  have w₁ : (homologyFunctor B q).map (F.map T.mor₁) ≫ (homologyFunctor B q).map (τ.app T.obj₂) =
      (homologyFunctor B q).map (τ.app T.obj₁) ≫ (homologyFunctor B q).map (G.map T.mor₁) := by
    rw [← Functor.map_comp, ← Functor.map_comp, τ.naturality]
  have w₁' : (homologyFunctor B (q+1)).map (F.map T.mor₁) ≫
        (homologyFunctor B (q+1)).map (τ.app T.obj₂) =
      (homologyFunctor B (q+1)).map (τ.app T.obj₁) ≫
        (homologyFunctor B (q+1)).map (G.map T.mor₁) := by
    rw [← Functor.map_comp, ← Functor.map_comp, τ.naturality]
  have w₂ : (homologyFunctor B q).map (F.map T.mor₂) ≫ (homologyFunctor B q).map (τ.app T.obj₃) =
      (homologyFunctor B q).map (τ.app T.obj₂) ≫ (homologyFunctor B q).map (G.map T.mor₂) := by
    rw [← Functor.map_comp, ← Functor.map_comp, τ.naturality]
  have w₃ : HomologySequence.δ (F.mapTriangle.obj T) q (q+1) rfl ≫
        (homologyFunctor B (q+1)).map (τ.app T.obj₁) =
      (homologyFunctor B q).map (τ.app T.obj₃) ≫
        HomologySequence.δ (G.mapTriangle.obj T) q (q+1) rfl :=
    ((homologyFunctor B 0).homologySequenceδ_naturality _ _ (triMap τ T) q (q+1) rfl).symm
  constructor
  · exact four_epi _ _ _ _ _ _ _ _ _ _ w₂ w₃ w₁'
      (HomologySequence.δ_comp _ dF q (q+1) rfl)
      (HomologySequence.comp_δ _ dG q (q+1) rfl)
      (HomologySequence.δ_comp _ dG q (q+1) rfl)
      (HomologySequence.exact₁ _ dF q (q+1) rfl)
      (HomologySequence.exact₃ _ dG q (q+1) rfl)
      (@IsIso.epi_of_iso _ _ _ _ _ i2) (@IsIso.epi_of_iso _ _ _ _ _ h1)
      (@IsIso.mono_of_iso _ _ _ _ _ i2')
  · intro hE
    exact four_mono _ _ _ _ _ _ _ _ _ _ w₁ w₂ w₃
      (by rw [← Functor.map_comp, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero, Functor.map_zero])
      (HomologySequence.comp_δ _ dF q (q+1) rfl)
      (by rw [← Functor.map_comp, ← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero, Functor.map_zero])
      (HomologySequence.exact₃ _ dF q (q+1) rfl)
      (HomologySequence.exact₂ _ dG q)
      hE (@IsIso.mono_of_iso _ _ _ _ _ i2) (@IsIso.mono_of_iso _ _ _ _ _ h1)
end

/-- The canonical map from a free module. -/
noncomputable def cover {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) :
    (∐ fun _ : M => ModuleCat.of Λ Λ) ⟶ M :=
  Sigma.desc fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)

instance {Λ : Type} [CommRing Λ] (M : ModuleCat.{0} Λ) : Epi (cover M) := by
  rw [ModuleCat.epi_iff_surjective]
  intro m
  refine ⟨(Sigma.ι (fun _ : M => ModuleCat.of Λ Λ) m) (1 : Λ), ?_⟩
  rw [← ModuleCat.comp_apply]
  simp [cover]

end OMA.P_mo_450749

open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open OMA.P_mo_450749 in
theorem OMA.solution : type_of% @OMA.S_mo_450749.main := by
  intro Λ _ B _ _ _ _ F G _ _ _ _ τ _ d cF cG vF vG hΛ
  have free (I : Type) :
      IsIso (τ.app ((singleFunctor _ 0).obj (∐ fun _ : I => ModuleCat.of Λ Λ))) := by
    have := cF I
    have := cG I
    let K : Discrete I ⥤ ModuleCat.{0} Λ := Discrete.functor fun _ : I => ModuleCat.of Λ Λ
    have : IsIso (Functor.whiskerLeft K (Functor.whiskerLeft (singleFunctor (ModuleCat.{0} Λ) 0) τ)) := by
      have (j : Discrete I) : IsIso ((Functor.whiskerLeft K
        (Functor.whiskerLeft (singleFunctor (ModuleCat.{0} Λ) 0) τ)).app j) := hΛ
      exact NatIso.isIso_of_isIso_app _
    exact isIso_app_coconePt_of_preservesColimit K
      (Functor.whiskerLeft (singleFunctor (ModuleCat.{0} Λ) 0) τ) _ (colimit.isColimit K)
  have key (n : ℕ) : ∀ (M : ModuleCat.{0} Λ) (q : ℤ), d - n < q →
      IsIso ((homologyFunctor B q).map (τ.app ((singleFunctor _ 0).obj M))) := by
    induction n with
    | zero =>
      intro M q hq
      have a := vF M q (by simpa using hq)
      have b := vG M q (by simpa using hq)
      exact ⟨0, a.eq_of_src _ _, b.eq_of_src _ _⟩
    | succ n ih =>
      have S (M : ModuleCat.{0} Λ) : ∃ (N : ModuleCat.{0} Λ) (T : Triangle (DerivedCategory _)),
          T ∈ distTriang (DerivedCategory (ModuleCat.{0} Λ)) ∧
          T.obj₁ = (singleFunctor _ 0).obj N ∧
          T.obj₂ = (singleFunctor _ 0).obj (∐ fun _ : M => ModuleCat.of Λ Λ) ∧
          T.obj₃ = (singleFunctor _ 0).obj M := by
        have hs : (ShortComplex.kernelSequence (cover M)).ShortExact :=
          { exact := ShortComplex.kernelSequence_exact _
            mono_f := inferInstance
            epi_g := inferInstanceAs (Epi (cover M)) }
        exact ⟨kernel (cover M), hs.singleTriangle, hs.singleTriangle_distinguished, rfl, rfl, rfl⟩
      have E (M : ModuleCat.{0} Λ) (q : ℤ) (hq : d - (n+1 : ℕ) < q) :
          Epi ((homologyFunctor B q).map (τ.app ((singleFunctor _ 0).obj M))) := by
        obtain ⟨N, T, hT, h1, h2, h3⟩ := S M
        have := free M
        have r := (step τ T hT q (fun n => by rw [h2]; infer_instance)
          (by rw [h1]; exact ih N (q+1) (by push_cast at hq; lia))).1
        rwa [h3] at r
      intro M q hq
      obtain ⟨N, T, hT, h1, h2, h3⟩ := S M
      have := free M
      have r := (step τ T hT q (fun n => by rw [h2]; infer_instance)
          (by rw [h1]; exact ih N (q+1) (by push_cast at hq; lia))).2
          (by rw [h1]; exact E N q hq)
      rw [h3] at r
      have := E M q hq
      exact isIso_of_mono_of_epi _
  have all (M : ModuleCat.{0} Λ) : IsIso (τ.app ((singleFunctor _ 0).obj M)) := by
    rw [DerivedCategory.isIso_iff]
    intro q
    exact key (d - q + 1).toNat M q (by have := Int.self_le_toNat (d - q + 1); lia)
  refine ⟨all, fun M q h => ?_⟩
  have := all M
  exact h.of_iso (asIso ((homologyFunctor B q).map (τ.app ((singleFunctor _ 0).obj M))))
