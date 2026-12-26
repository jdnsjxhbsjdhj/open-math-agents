import OMAStatements.S_mo_407069
import Mathlib

open CategoryTheory

universe w₁ w₂ w₃ u

namespace OMA_Helpers

open CategoryTheory.Pretriangulated DerivedCategory

universe v₁ v₂ u₁ u₂

lemma split_of_iso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {G : C ⥤ E} {F : C ⥤ D} {H : D ⥤ E} (e : G ≅ F ⋙ H) {X Y : C} (i : X ⟶ Y)
    (r : F.obj Y ⟶ F.obj X) (hr : F.map i ≫ r = 𝟙 _) :
    G.map i ≫ (e.hom.app Y ≫ H.map r ≫ e.inv.app X) = 𝟙 _ := by
  have h1 : G.map i ≫ e.hom.app Y = e.hom.app X ≫ H.map (F.map i) := e.hom.naturality i
  rw [reassoc_of% h1, ← H.map_comp_assoc, hr]
  simp

lemma map_delta_zero {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
    {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {S : ShortComplex C₁} (hS : S.ShortExact) (r : F.obj S.X₂ ⟶ F.obj S.X₁)
    (hr : F.map S.f ≫ r = 𝟙 _) : F.mapDerivedCategory.map hS.singleδ = 0 := by
  have h0 : hS.singleδ ≫ ((singleFunctor C₁ 0).map S.f)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ hS.singleTriangle_distinguished
  let e : singleFunctor C₁ 0 ⋙ (shiftFunctor (DerivedCategory C₁) (1 : ℤ) ⋙ F.mapDerivedCategory) ≅
      F ⋙ (singleFunctor C₂ 0 ⋙ shiftFunctor (DerivedCategory C₂) (1 : ℤ)) :=
    Functor.isoWhiskerLeft (singleFunctor C₁ 0) (F.mapDerivedCategory.commShiftIso (1 : ℤ)) ≪≫
      Functor.isoWhiskerRight (F.mapDerivedCategorySingleFunctor 0)
        (shiftFunctor (DerivedCategory C₂) (1 : ℤ))
  have h2 := split_of_iso e S.f r hr
  have h3 : F.mapDerivedCategory.map hS.singleδ ≫ F.mapDerivedCategory.map
      (((singleFunctor C₁ 0).map S.f)⟦(1 : ℤ)⟧') = 0 := by
    rw [← Functor.map_comp, h0, Functor.map_zero]
  have h4 := congrArg (fun t => F.mapDerivedCategory.map hS.singleδ ≫ t) h2
  refine (Category.comp_id _).symm.trans (h4.symm.trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => t ≫ _) h3).trans ?_
  exact Limits.zero_comp

lemma split_of_delta_zero {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
    {S : ShortComplex C} (hS : S.ShortExact) (h : hS.singleδ = 0) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _ := by
  have h5 : (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map hS.singleδ = 0 := by
    rw [h, Functor.map_zero]
  have h6 : hS.singleTriangle.invRotate.mor₁ = 0 := by
    change -((shiftFunctor (DerivedCategory C) (-1 : ℤ)).map hS.singleδ ≫ _) = 0
    rw [h5]
    exact neg_eq_zero.2 Limits.zero_comp
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _
    (inv_rot_of_distTriang _ hS.singleTriangle_distinguished)
    (𝟙 ((singleFunctor C 0).obj S.X₁)) ((Category.comp_id _).trans h6)
  obtain ⟨r, rfl⟩ := (singleFunctor C 0).map_surjective g
  refine ⟨r, (singleFunctor C 0).map_injective ?_⟩
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  exact hg.symm

variable {R : Type u} [CommRing R]

lemma eq_zero_of_div [IsDomain R] [IsNoetherianRing R] {f : R} (hf : ¬ IsUnit f)
    (r : Localization (Submonoid.powers f) →ₗ[R] R) : r 1 = 0 := by
  have h : r 1 ∈ (⨅ n : ℕ, (Ideal.span {f}) ^ n) := by
    rw [Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨r (IsLocalization.mk' _ (1 : R) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)), ?_⟩
    rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]
    congr 1
    exact (IsLocalization.mk'_self _ _).symm
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ (by rwa [Ne, Ideal.span_singleton_eq_top])] at h

lemma res_iso (S : Submonoid R) {A B : ModuleCat.{u} R} (h : A ⟶ B)
    (hi : Function.Injective h.hom) [IsLocalizedModule S h.hom] :
    IsIso ((ModuleCat.localizedModuleFunctor.{u} S).map h) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (IsLocalizedModule.map S (A.localizedModuleMkLinearMap S)
    (B.localizedModuleMkLinearMap S) h.hom)
  constructor
  · exact IsLocalizedModule.map_injective S _ _ _ hi
  · intro y
    obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S (B.localizedModuleMkLinearMap S) y
    obtain ⟨⟨a, t⟩, h'⟩ := IsLocalizedModule.surj S h.hom n
    refine ⟨IsLocalizedModule.mk' (A.localizedModuleMkLinearMap S) a (t * s), ?_⟩
    rw [IsLocalizedModule.map_mk', ← h']
    exact IsLocalizedModule.mk'_cancel_left _ _ _ _

lemma modules_glue {f g : R} (h : IsCoprime f g) (M N : ModuleCat.{u} R) (φ : M ⟶ N)
    (hf : (OMA.S_mo_407069.res f).map φ = 0) (hg : (OMA.S_mo_407069.res g).map φ = 0) :
    φ = 0 := by
  have key : ∀ (a : R), (OMA.S_mo_407069.res a).map φ = 0 → ∀ x : M, ∃ n : ℕ, a ^ n • φ.hom x = 0 := by
    intro a ha x
    have h1 : IsLocalizedModule.map (Submonoid.powers a)
        (M.localizedModuleMkLinearMap (Submonoid.powers a))
        (N.localizedModuleMkLinearMap (Submonoid.powers a)) φ.hom
        (M.localizedModuleMkLinearMap (Submonoid.powers a) x) = 0 :=
      congrArg (fun t => t.hom (M.localizedModuleMkLinearMap (Submonoid.powers a) x)) ha
    rw [IsLocalizedModule.map_apply, IsLocalizedModule.eq_zero_iff (Submonoid.powers a)] at h1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := h1
    exact ⟨n, hn⟩
  ext x
  obtain ⟨n, hn⟩ := key f hf x
  obtain ⟨m, hm⟩ := key g hg x
  obtain ⟨a, b, hab⟩ := h.pow (m := n) (n := m)
  change φ.hom x = 0
  rw [← one_smul R (φ.hom x), ← hab, add_smul, mul_smul, mul_smul, hn, hm]
  simp

lemma derived_part [IsDomain R] [IsNoetherianRing R] {f g : R} (hfg : IsCoprime f g)
    (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) [HasDerivedCategory.{w₁} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} (Localization (Submonoid.powers f)))]
    [HasDerivedCategory.{w₃} (ModuleCat.{u} (Localization (Submonoid.powers g)))] :
    ∃ (M N : ModuleCat.{u} R)
      (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦(1 : ℤ)⟧),
      φ ≠ 0 ∧ (OMA.S_mo_407069.res f).mapDerivedCategory.map φ = 0 ∧
        (OMA.S_mo_407069.res g).mapDerivedCategory.map φ = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl; exact hg (isCoprime_zero_left.1 hfg)
  have hg0 : g ≠ 0 := by
    rintro rfl; exact hf (isCoprime_zero_right.1 hfg)
  let Rf := Localization (Submonoid.powers f)
  let Rg := Localization (Submonoid.powers g)
  have hif : Function.Injective (Algebra.linearMap R Rf) :=
    IsLocalization.injective Rf (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hig : Function.Injective (Algebra.linearMap R Rg) :=
    IsLocalization.injective Rg (powers_le_nonZeroDivisors_of_noZeroDivisors hg0)
  let j : R →ₗ[R] Rf × Rg := (Algebra.linearMap R Rf).prod (Algebra.linearMap R Rg)
  have hj : Function.Injective j := fun a b hab => hif (congrArg Prod.fst hab)
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom j) (ModuleCat.ofHom (LinearMap.range j).mkQ) (by
      rw [← ModuleCat.ofHom_comp, LinearMap.range_mkQ_comp]; rfl)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      exact LinearMap.exact_map_mkQ_range j
    · exact (ModuleCat.mono_iff_injective _).2 hj
    · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _)
  refine ⟨S.X₃, S.X₁, hS.singleδ, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := split_of_delta_zero hS h
    have h1 : r.hom (j 1) = (1 : R) := congrArg (fun t => t.hom (1 : R)) hr
    let r' : Rf × Rg →ₗ[R] R := r.hom
    have h2 : r' (1, 1) = 1 := by
      have : j 1 = (1, 1) := by simp [j]
      rw [← this]; exact h1
    have h3 := eq_zero_of_div hf (r' ∘ₗ LinearMap.inl R Rf Rg)
    have h4 := eq_zero_of_div hg (r' ∘ₗ LinearMap.inr R Rf Rg)
    have h5 : r' (1, 1) = r' (1, 0) + r' (0, 1) := by rw [← map_add]; simp
    have h3' : r' (1, 0) = 0 := h3
    have h4' : r' (0, 1) = 0 := h4
    rw [h2, h3', h4'] at h5
    simp at h5
  · let p : S.X₂ ⟶ ModuleCat.of R Rf := ModuleCat.ofHom (LinearMap.fst R Rf Rg)
    haveI : IsLocalizedModule (Submonoid.powers f) (S.f ≫ p).hom :=
      inferInstanceAs (IsLocalizedModule (Submonoid.powers f) (Algebra.linearMap R Rf))
    haveI := res_iso (Submonoid.powers f) (S.f ≫ p) hif
    refine map_delta_zero _ hS ((OMA.S_mo_407069.res f).map p ≫
      inv ((OMA.S_mo_407069.res f).map (S.f ≫ p))) ?_
    rw [← Functor.map_comp_assoc]
    exact IsIso.hom_inv_id _
  · let p : S.X₂ ⟶ ModuleCat.of R Rg := ModuleCat.ofHom (LinearMap.snd R Rf Rg)
    haveI : IsLocalizedModule (Submonoid.powers g) (S.f ≫ p).hom :=
      inferInstanceAs (IsLocalizedModule (Submonoid.powers g) (Algebra.linearMap R Rg))
    haveI := res_iso (Submonoid.powers g) (S.f ≫ p) hig
    refine map_delta_zero _ hS ((OMA.S_mo_407069.res g).map p ≫
      inv ((OMA.S_mo_407069.res g).map (S.f ≫ p))) ?_
    rw [← Functor.map_comp_assoc]
    exact IsIso.hom_inv_id _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_407069.main := by
  intro R _ _ _ f g hfg
  exact ⟨OMA_Helpers.modules_glue hfg, fun hf hg _ _ _ => OMA_Helpers.derived_part hfg hf hg⟩
