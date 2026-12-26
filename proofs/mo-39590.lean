import OMAStatements.S_mo_39590
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.Sheaves.MayerVietoris

namespace Mo39590

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Polynomial
open OMA.S_mo_39590

/-- The free abelian sheaf on the representable presheaf `yoneda.obj U` for `U : Opens T`. -/
noncomputable abbrev freeYonedaSheaf {T : Type} [TopologicalSpace T] (U : Opens T) :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- Morphisms `freeYonedaSheaf U ⟶ F` correspond naturally to sections `F.obj.obj (op U)`. -/
noncomputable def freeYonedaHomEquiv {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    (freeYonedaSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F).trans
    (((AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ).homEquiv
      (yoneda.obj U) F.obj).trans
      yonedaEquiv)

lemma freeYonedaHomEquiv_naturality_left {T : Type} [TopologicalSpace T]
    {U V : Opens T} (i : U ⟶ V)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (φ : freeYonedaSheaf V ⟶ F) :
    freeYonedaHomEquiv U F
      ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free) ≫ φ) =
      F.obj.map i.op (freeYonedaHomEquiv V F φ) := by
  dsimp [freeYonedaHomEquiv, freeYonedaSheaf]
  rw [Adjunction.homEquiv_naturality_left]
  change yonedaEquiv
      (((AddCommGrpCat.adj.whiskerRight (Opens T)ᵒᵖ).homEquiv (yoneda.obj U) F.obj)
        (((Functor.whiskeringRight (Opens T)ᵒᵖ Type AddCommGrpCat.{0}).obj
          AddCommGrpCat.free).map (yoneda.map i) ≫ _)) = _
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality _ i).symm

lemma freeYonedaHomEquiv_add {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (φ ψ : freeYonedaSheaf U ⟶ F) :
    freeYonedaHomEquiv U F (φ + ψ) =
      freeYonedaHomEquiv U F φ + freeYonedaHomEquiv U F ψ := by
  have h1 :
      (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
        (yoneda.obj U ⋙ AddCommGrpCat.free) F (φ + ψ) =
      (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
        (yoneda.obj U ⋙ AddCommGrpCat.free) F φ +
      (sheafificationAdjunction (Opens.grothendieckTopology T) AddCommGrpCat.{0}).homEquiv
        (yoneda.obj U ⋙ AddCommGrpCat.free) F ψ :=
    map_add ((sheafificationAdjunction (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}).homAddEquiv _ _) φ ψ
  dsimp [freeYonedaHomEquiv]
  rw [h1]
  rfl

/-- Natural equivalence `F.H' 0 U ≃+ F.obj.obj (op U)`. -/
noncomputable def h0AddEquiv {T : Type} [TopologicalSpace T] (U : Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    F.H' 0 U ≃+ F.obj.obj (op U) :=
  Abelian.Ext.addEquiv₀.trans
    (AddEquiv.mk' (freeYonedaHomEquiv U F) (freeYonedaHomEquiv_add U F))

lemma h0AddEquiv_map {T : Type} [TopologicalSpace T] {U V : Opens T} (i : U ⟶ V)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) (x : F.H' 0 V) :
    h0AddEquiv U F ((F.cohomologyPresheaf 0).map i.op x) =
      F.obj.map i.op (h0AddEquiv V F x) := by
  change freeYonedaHomEquiv U F (Abelian.Ext.addEquiv₀ ((F.cohomologyPresheaf 0).map i.op x)) =
    F.obj.map i.op (freeYonedaHomEquiv V F (Abelian.Ext.addEquiv₀ x))
  rw [← freeYonedaHomEquiv_naturality_left]
  congr 1
  apply (Abelian.Ext.mk₀_bijective _ _).injective
  have hL : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ ((F.cohomologyPresheaf 0).map i.op x)) =
      (F.cohomologyPresheaf 0).map i.op x :=
    Abelian.Ext.mk₀_homEquiv₀_apply _
  have hR : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ x) = x :=
    Abelian.Ext.mk₀_homEquiv₀_apply _
  rw [hL, ← Abelian.Ext.mk₀_comp_mk₀, hR]
  rfl

/-- For `W = ⊤`, `freeYonedaSheaf W` is isomorphic to the constant sheaf `(ULift ℤ)_T`. -/
noncomputable def freeYonedaTopIso {T : Type} [TopologicalSpace T]
    (W : Opens T) (hW : W = ⊤) :
    freeYonedaSheaf W ≅
      (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) := by
  have hterm : IsTerminal W :=
    IsTerminal.ofUniqueHom (fun U => homOfLE (hW ▸ (le_top : U ≤ ⊤)))
      (fun _ _ => Subsingleton.elim _ _)
  let cst := (constantSheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))
  let fwdEquiv : ∀ F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0},
      (freeYonedaSheaf W ⟶ F) ≃ (cst ⟶ F) := fun F =>
    (freeYonedaHomEquiv W F).trans
      (((AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op W))).toEquiv.symm).trans
        ((constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{0} hterm).homEquiv
          (AddCommGrpCat.of (ULift.{0} ℤ)) F).symm)
  have hnat : ∀ {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
      (φ : freeYonedaSheaf W ⟶ F) (α : F ⟶ G),
      fwdEquiv G (φ ≫ α) = fwdEquiv F φ ≫ α := by
    intro F G φ α
    apply ((constantSheafAdj (Opens.grothendieckTopology T) AddCommGrpCat.{0} hterm).homEquiv
      (AddCommGrpCat.of (ULift.{0} ℤ)) G).injective
    dsimp only [fwdEquiv, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    ext ⟨n⟩
    have hn : freeYonedaHomEquiv W G (φ ≫ α) = α.hom.app (op W) (freeYonedaHomEquiv W F φ) := by
      dsimp [freeYonedaHomEquiv]
      rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
      rfl
    change (AddCommGrpCat.uliftZMultiplesAddEquiv (G.obj.obj (op W))).symm
        (freeYonedaHomEquiv W G (φ ≫ α)) ⟨n⟩ =
      α.hom.app (op W)
        ((AddCommGrpCat.uliftZMultiplesAddEquiv (F.obj.obj (op W))).symm
          (freeYonedaHomEquiv W F φ) ⟨n⟩)
    rw [hn]
    exact (map_zsmul (α.hom.app (op W)).hom n (freeYonedaHomEquiv W F φ)).symm
  refine
    { hom := (fwdEquiv cst).symm (𝟙 cst)
      inv := fwdEquiv (freeYonedaSheaf W) (𝟙 (freeYonedaSheaf W))
      hom_inv_id := by
        apply (fwdEquiv (freeYonedaSheaf W)).injective
        rw [hnat, Equiv.apply_symm_apply, Category.id_comp]
      inv_hom_id := by
        have h := hnat (𝟙 (freeYonedaSheaf W)) ((fwdEquiv cst).symm (𝟙 cst))
        rw [Category.id_comp, Equiv.apply_symm_apply] at h
        exact h.symm }

/-- Mayer-Vietoris `H¹` vanishing implies every section on `V₀ ⊓ V₁` splits as `η₀ - η₁`. -/
theorem mayer_vietoris_split {T : Type} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
    (hH1 : Subsingleton (Sheaf.H F 1))
    (V₀ V₁ : Opens T) (hcov : V₀ ⊔ V₁ = ⊤)
    (ω : F.obj.obj (op (V₀ ⊓ V₁))) :
    ∃ (η₀ : F.obj.obj (op V₀)) (η₁ : F.obj.obj (op V₁)),
      F.obj.map (homOfLE inf_le_left).op η₀ -
        F.obj.map (homOfLE inf_le_right).op η₁ = ω := by
  let S := Opens.mayerVietorisSquare V₀ V₁
  have hsub : Subsingleton (F.H' 1 S.X₄) := by
    let e := freeYonedaTopIso S.X₄ hcov
    have hinj : Function.Injective ((Abelian.Ext.mk₀ e.inv).precomp F (zero_add 1)) := by
      intro a b hab
      have h1 : (Abelian.Ext.mk₀ e.hom).comp ((Abelian.Ext.mk₀ e.inv).comp a (zero_add 1))
          (zero_add 1) =
          (Abelian.Ext.mk₀ e.hom).comp ((Abelian.Ext.mk₀ e.inv).comp b (zero_add 1))
          (zero_add 1) := congrArg ((Abelian.Ext.mk₀ e.hom).precomp F (zero_add 1)) hab
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1),
        Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id, Abelian.Ext.mk₀_id_comp,
        Abelian.Ext.mk₀_id_comp] at h1
      exact h1
    exact hinj.subsingleton
  have hexact := (S.sequence_exact F 0 1 rfl).exact 1
  let x : F.H' 0 S.X₁ := (h0AddEquiv (V₀ ⊓ V₁) F).symm ω
  have hx0 : (S.δ F 0 1 rfl) x = 0 := Subsingleton.elim _ _
  rw [ShortComplex.ab_exact_iff] at hexact
  obtain ⟨y, hy⟩ := hexact x hx0
  obtain ⟨⟨y₀, y₁⟩, rfl⟩ :=
    (AddCommGrpCat.biprodIsoProd (F.H' 0 S.X₂)
      (F.H' 0 S.X₃)).addCommGroupIsoToAddEquiv.symm.surjective y
  change S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨y₀, y₁⟩) = x at hy
  rw [S.fromBiprod_biprodIsoProd_inv_apply] at hy
  refine ⟨h0AddEquiv V₀ F y₀, h0AddEquiv V₁ F y₁, ?_⟩
  have happ : (h0AddEquiv S.X₁ F).toAddMonoidHom
      ((F.cohomologyPresheaf 0).map S.f₁₂.op y₀ -
        (F.cohomologyPresheaf 0).map S.f₁₃.op y₁) =
      (h0AddEquiv S.X₁ F).toAddMonoidHom x :=
    congrArg (h0AddEquiv S.X₁ F).toAddMonoidHom hy
  rw [map_sub] at happ
  change h0AddEquiv S.X₁ F ((F.cohomologyPresheaf 0).map S.f₁₂.op y₀) -
      h0AddEquiv S.X₁ F ((F.cohomologyPresheaf 0).map S.f₁₃.op y₁) =
    h0AddEquiv (V₀ ⊓ V₁) F ((h0AddEquiv (V₀ ⊓ V₁) F).symm ω) at happ
  rw [h0AddEquiv_map, h0AddEquiv_map, AddEquiv.apply_symm_apply] at happ
  exact happ

noncomputable abbrev baseC : Scheme.{0} := Spec (CommRingCat.of ℂ)
noncomputable abbrev Poly2 : Type := MvPolynomial (Fin 2) ℂ
noncomputable abbrev affinePlane : Scheme.{0} := Spec (CommRingCat.of Poly2)
noncomputable def affinePlaneToC : affinePlane ⟶ baseC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ Poly2))

noncomputable abbrev projGrading (N : ℕ) :
    ℕ → Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

noncomputable instance instProjGradedAlgebra (N : ℕ) : GradedAlgebra (projGrading N) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpace (N : ℕ) : Scheme.{0} := Proj (projGrading N)
noncomputable def projectiveSpaceToC (N : ℕ) : projectiveSpace N ⟶ baseC :=
  Proj.toSpecZero (projGrading N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (projGrading N 0)))

/-! ### General `Proj` closed immersion lemma -/

lemma awayMap_surjective
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {𝒜 : ℕ → Submodule ℂ A} {ℬ : ℕ → Submodule ℂ B}
    [GradedRing 𝒜] [GradedRing ℬ]
    (q : 𝒜 →+*ᵍ ℬ) (hq : ∀ n : ℕ, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, q a = b)
    {d : ℕ} (s : A) (hs : s ∈ 𝒜 d) :
    Function.Surjective (HomogeneousLocalization.Away.map q s) := by
  intro z
  induction z using Quotient.inductionOn' with
  | h nd =>
    rcases nd with ⟨n, ⟨b, hb⟩, ⟨den, hden⟩, ⟨k, hk⟩⟩
    dsimp only at hk
    by_cases h0 : den = 0
    · refine ⟨0, ?_⟩
      rw [map_zero]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_mk]
      symm
      have hmp : den ∈ Submonoid.powers (q s) := ⟨k, hk⟩
      have h0eq : (0 : Localization.Away (q s)) = Localization.mk 0 1 :=
        (Localization.mk_zero 1).symm
      rw [h0eq]
      symm
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨⟨den, hmp⟩, by simp [h0]⟩
    · have hden_kd : den ∈ ℬ (k * d) := by
        rw [← hk, ← map_pow]
        exact q.map_mem (SetLike.pow_mem_graded k hs)
      have hnd : n = k * d := DirectSum.degree_eq_of_mem_mem ℬ hden hden_kd h0
      obtain ⟨a, ha, rfl⟩ := hq (k * d) b (hnd ▸ hb)
      refine ⟨HomogeneousLocalization.mk
        ⟨k * d, ⟨a, ha⟩, ⟨s ^ k, SetLike.pow_mem_graded k hs⟩, ⟨k, rfl⟩⟩, ?_⟩
      apply HomogeneousLocalization.val_injective
      have hm1 : q (s ^ k) ∈ Submonoid.powers (q s) := ⟨k, by rw [map_pow]⟩
      have hm2 : den ∈ Submonoid.powers (q s) := ⟨k, hk⟩
      change Localization.mk (q a) ⟨q (s ^ k), hm1⟩ = Localization.mk (q a) ⟨den, hm2⟩
      simp [map_pow, hk]

lemma irrelevant_le_of_graded_surj
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {𝒜 : ℕ → Submodule ℂ A} {ℬ : ℕ → Submodule ℂ B}
    [GradedRing 𝒜] [GradedRing ℬ]
    (q : 𝒜 →+*ᵍ ℬ) (hq : ∀ n : ℕ, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, q a = b) :
    HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map q (HomogeneousIdeal.irrelevant 𝒜) := by
  intro b hb
  change b ∈ Ideal.map q.toRingHom (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hb0 : GradedRing.proj ℬ 0 b = 0 := hb
  classical
  let supp := (DirectSum.decompose ℬ b).support
  have hsum : b = ∑ n ∈ supp, (DirectSum.decompose ℬ b n : B) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℬ b]
  rw [hsum]
  refine Ideal.sum_mem _ fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0
    change GradedRing.proj ℬ 0 b ∈ _
    rw [hb0]
    exact Ideal.zero_mem _
  · obtain ⟨a, ha, hqa⟩ := hq n (DirectSum.decompose ℬ b n).1 (DirectSum.decompose ℬ b n).2
    rw [← hqa]
    refine Ideal.mem_map_of_mem q.toRingHom ?_
    change (DirectSum.decompose 𝒜 a 0 : A) = 0
    rw [DirectSum.decompose_of_mem_ne 𝒜 ha hn0]

lemma isClosedImmersion_projMap
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {𝒜 : ℕ → Submodule ℂ A} {ℬ : ℕ → Submodule ℂ B}
    [GradedRing 𝒜] [GradedRing ℬ]
    (q : 𝒜 →+*ᵍ ℬ) (hq : ∀ n : ℕ, ∀ b ∈ ℬ n, ∃ a ∈ 𝒜 n, q a = b) :
    IsClosedImmersion (Proj.map q (irrelevant_le_of_graded_surj q hq)) := by
  let f := Proj.map q (irrelevant_le_of_graded_surj q hq)
  let Idx := Σ' (m : ℕ) (a : A), a ∈ 𝒜 m ∧ 0 < m
  let cover : Idx → (Proj 𝒜).Opens := fun s => Proj.basicOpen 𝒜 s.2.1
  have htop : iSup cover = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, hax⟩ :
        ∃ a ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal, a ∉ x.asHomogeneousIdeal := by
      by_contra h
      push Not at h
      exact x.not_irrelevant_le h
    classical
    let supp := (DirectSum.decompose 𝒜 a).support
    have hsum : a = ∑ m ∈ supp, (DirectSum.decompose 𝒜 a m : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
    obtain ⟨m, _, hmx⟩ :
        ∃ m ∈ supp, (DirectSum.decompose 𝒜 a m : A) ∉ x.asHomogeneousIdeal := by
      by_contra hall
      push Not at hall
      exact hax (hsum ▸ Ideal.sum_mem x.asHomogeneousIdeal.toIdeal hall)
    have hm0 : 0 < m := by
      refine Nat.pos_of_ne_zero fun h0 => hmx ?_
      subst h0
      have hz : (DirectSum.decompose 𝒜 a 0 : A) = 0 := ha
      rw [hz]
      exact x.asHomogeneousIdeal.toIdeal.zero_mem
    exact Opens.mem_iSup.mpr ⟨⟨m, _, (DirectSum.decompose 𝒜 a m).2, hm0⟩, hmx⟩
  have hci : ∀ s : Idx, IsClosedImmersion (f ∣_ cover s) := by
    rintro ⟨m, s, hs, hm⟩
    dsimp only [cover]
    have hpre : f ⁻¹ᵁ Proj.basicOpen 𝒜 s = Proj.basicOpen ℬ (q s) :=
      Proj.map_preimage_basicOpen q _ s
    let e₁ : Spec (CommRingCat.of (HomogeneousLocalization.Away ℬ (q s))) ≅
        (f ⁻¹ᵁ Proj.basicOpen 𝒜 s).toScheme :=
      (Proj.basicOpenIsoSpec ℬ (q s) (q.map_mem hs) hm).symm ≪≫
        (Proj ℬ).isoOfEq hpre.symm
    let e₂ : (Proj.basicOpen 𝒜 s).toScheme ≅
        Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 s)) :=
      Proj.basicOpenIsoSpec 𝒜 s hs hm
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) e₁.hom,
      ← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e₂.hom]
    have hsq : e₁.hom ≫ (f ∣_ Proj.basicOpen 𝒜 s) ≫ e₂.hom =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map q s)) := by
      rw [← cancel_mono e₂.inv, Category.assoc, Category.assoc, e₂.hom_inv_id, Category.comp_id,
        ← cancel_mono (Proj.basicOpen 𝒜 s).ι, Category.assoc, Category.assoc,
        morphismRestrict_ι]
      have he₁ : e₁.hom ≫ (f ⁻¹ᵁ Proj.basicOpen 𝒜 s).ι =
          Proj.awayι ℬ (q s) (q.map_mem hs) hm := by
        simp [e₁, Proj.awayι]
      rw [← Category.assoc, he₁]
      exact Proj.awayι_comp_map q _ hm s hs
    rw [Category.assoc, hsq]
    exact IsClosedImmersion.spec_of_surjective _ (awayMap_surjective q hq s hs)
  exact IsZariskiLocalAtTarget.of_iSup_eq_top cover htop hci

/-! ### Graded monomial subalgebra helper (gives both `RScroll` and `RConic`) -/

lemma aeval_wHomog_of_homog {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ}
    (k : ℕ) (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    {f : MvPolynomial (Fin (N + 1)) ℂ} {d : ℕ} (hf : f.IsHomogeneous d) :
    MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.aeval g f) (k * d) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem (MvPolynomial.weightedHomogeneousSubmodule ℂ w (k * d)) ?_
  intro s hs
  have hsd : (∑ i ∈ s.support, s i) = d := by
    have hw : (Finsupp.weight 1) s = d := hf (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
  have hpr : MvPolynomial.aeval g (s.prod fun i e => (MvPolynomial.X i :
      MvPolynomial (Fin (N + 1)) ℂ) ^ e) = ∏ i ∈ s.support, g i ^ s i := by
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => by rw [map_pow, MvPolynomial.aeval_X]
  rw [hpr]
  have hsum : k * d = 0 + ∑ i ∈ s.support, s i * k := by
    rw [zero_add, ← hsd, mul_comm k, Finset.sum_mul]
  rw [hsum]
  have hC : MvPolynomial.IsWeightedHomogeneous w
      (MvPolynomial.C (σ := Fin M) (f.coeff s)) 0 :=
    MvPolynomial.isWeightedHomogeneous_C w (f.coeff s)
  change MvPolynomial.IsWeightedHomogeneous w
    (MvPolynomial.C (f.coeff s) * ∏ i ∈ s.support, g i ^ s i) _
  refine hC.mul ?_
  clear hsum hsd hs hpr
  induction s.support using Finset.induction_on with
  | empty => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ w
  | insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.sum_insert hit]
    refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ih
    have hgi := hg i
    induction s i with
    | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℂ w
    | succ r ihr =>
      rw [pow_succ, Nat.succ_mul]
      exact ihr.mul hgi

noncomputable abbrev rangeGrading {N M : ℕ} (w : Fin M → ℕ)
    (g : Fin (N + 1) → MvPolynomial (Fin M) ℂ) (k : ℕ) (n : ℕ) :
    Submodule ℂ (MvPolynomial.aeval (R := ℂ) g).range where
  carrier := {x | MvPolynomial.IsWeightedHomogeneous w x.val (k * n)}
  zero_mem' := MvPolynomial.isWeightedHomogeneous_zero ℂ w (k * n)
  add_mem' ha hb := ha.add hb
  smul_mem' c x ha :=
    Submodule.smul_mem (MvPolynomial.weightedHomogeneousSubmodule ℂ w (k * n)) c (x := x.val) ha

lemma range_wComp_eq {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (f : MvPolynomial (Fin (N + 1)) ℂ) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent w (k * n) (MvPolynomial.aeval g f) =
      MvPolynomial.aeval g ((DirectSum.decompose (projGrading N) f n : projGrading N n).val) := by
  classical
  let supp := (DirectSum.decompose (projGrading N) f).support
  have hf : f = ∑ j ∈ supp, (DirectSum.decompose (projGrading N) f j : projGrading N j).val := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (projGrading N) f]
  conv_lhs => rw [hf, map_sum, map_sum]
  have hterm : ∀ j : ℕ,
      MvPolynomial.weightedHomogeneousComponent w (k * n)
        (MvPolynomial.aeval g (DirectSum.decompose (projGrading N) f j).val) =
      if j = n then MvPolynomial.aeval g (DirectSum.decompose (projGrading N) f n).val else 0 := by
    intro j
    have hj : MvPolynomial.IsWeightedHomogeneous w
        (MvPolynomial.aeval g (DirectSum.decompose (projGrading N) f j).val) (k * j) :=
      aeval_wHomog_of_homog k hg (DirectSum.decompose (projGrading N) f j).property
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem hj]
    by_cases hjn : j = n
    · subst hjn; rw [if_pos rfl, if_pos rfl]
    · have hkn : k * n ≠ k * j := fun h => hjn ((Nat.mul_right_inj hk.ne').mp h.symm)
      rw [if_neg hkn, if_neg hjn]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq' supp n]
  by_cases hn : n ∈ supp
  · exact if_pos hn
  · rw [if_neg hn]
    have h0 : DirectSum.decompose (projGrading N) f n = 0 := DFinsupp.notMem_support_iff.mp hn
    rw [h0, Submodule.coe_zero, map_zero]

noncomputable def rangeDecompFun {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (x : (MvPolynomial.aeval (R := ℂ) g).range) :
    DirectSum ℕ (fun n => rangeGrading w g k n) := by
  classical
  let f := Classical.choose x.property
  let supp := (DirectSum.decompose (projGrading N) f).support
  exact DFinsupp.mk supp fun n =>
    ⟨⟨MvPolynomial.weightedHomogeneousComponent w (k * n.1) x.val, by
        have hf : MvPolynomial.aeval g f = x.val := Classical.choose_spec x.property
        rw [← hf, range_wComp_eq hk hg f n.1]
        exact ⟨(DirectSum.decompose (projGrading N) f n.1).val, rfl⟩⟩,
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous (k * n.1) x.val⟩

lemma rangeDecompFun_val {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (x : (MvPolynomial.aeval (R := ℂ) g).range) (n : ℕ) :
    ((rangeDecompFun hk hg x n).1.val) =
      MvPolynomial.weightedHomogeneousComponent w (k * n) x.val := by
  classical
  simp only [rangeDecompFun, DFinsupp.mk_apply]
  split_ifs with hmem
  · rfl
  · symm
    let f := Classical.choose x.property
    have hf : MvPolynomial.aeval g f = x.val := Classical.choose_spec x.property
    have h0 : DirectSum.decompose (projGrading N) f n = 0 := DFinsupp.notMem_support_iff.mp hmem
    rw [← hf, range_wComp_eq hk hg f n, h0, Submodule.coe_zero, map_zero]
    rfl

noncomputable abbrev rangeGradedAlgebra {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k) :
    GradedAlgebra (rangeGrading w g k) where
  one_mem := by
    change MvPolynomial.IsWeightedHomogeneous w 1 (k * 0)
    rw [mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_one ℂ w
  mul_mem i j a b ha hb := by
    change MvPolynomial.IsWeightedHomogeneous w (a.val * b.val) (k * (i + j))
    rw [mul_add]
    exact ha.mul hb
  decompose' := rangeDecompFun hk hg
  left_inv x := by
    classical
    apply Subtype.ext
    let f := Classical.choose x.property
    have hf : MvPolynomial.aeval g f = x.val := Classical.choose_spec x.property
    let supp := (DirectSum.decompose (projGrading N) f).support
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, AddSubmonoidClass.coe_finsetSum]
    have hsub : (rangeDecompFun hk hg x).support ⊆ supp := fun n hn => by
      by_contra hns
      apply DFinsupp.mem_support_iff.mp hn
      apply Subtype.ext; apply Subtype.ext
      have h0 : DirectSum.decompose (projGrading N) f n = 0 := DFinsupp.notMem_support_iff.mp hns
      rw [rangeDecompFun_val hk hg x n, ← hf, range_wComp_eq hk hg f n,
        h0, Submodule.coe_zero, map_zero]
      rfl
    have hex : ∑ n ∈ (rangeDecompFun hk hg x).support, ((rangeDecompFun hk hg x n).1.val) =
        ∑ n ∈ supp, ((rangeDecompFun hk hg x n).1.val) := by
      refine Finset.sum_subset hsub fun n _ hns => ?_
      have h0 : rangeDecompFun hk hg x n = 0 := DFinsupp.notMem_support_iff.mp hns
      rw [h0]; rfl
    rw [hex]
    simp only [rangeDecompFun_val hk hg x]
    conv_rhs => rw [← hf]
    have hfs : f = ∑ n ∈ supp, (DirectSum.decompose (projGrading N) f n : projGrading N n).val := by
      conv_lhs => rw [← DirectSum.sum_support_decompose (projGrading N) f]
    conv_rhs => rw [hfs, map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [← hf, range_wComp_eq hk hg f n]
  right_inv d := by
    classical
    refine DFinsupp.ext fun n => ?_
    apply Subtype.ext; apply Subtype.ext
    rw [rangeDecompFun_val hk hg]
    induction d using DirectSum.induction_on with
    | zero =>
      change MvPolynomial.weightedHomogeneousComponent w (k * n) 0 = 0
      exact map_zero _
    | of i y =>
      simp only [DirectSum.coeAddMonoidHom_of]
      have hy : MvPolynomial.IsWeightedHomogeneous w y.1.val (k * i) := y.2
      rw [MvPolynomial.weightedHomogeneousComponent_of_mem hy]
      by_cases hni : n = i
      · subst hni
        rw [if_pos rfl, DirectSum.of_eq_same]
      · have hkn : k * n ≠ k * i := fun h => hni ((Nat.mul_right_inj hk.ne').mp h)
        rw [if_neg hkn, DirectSum.of_eq_of_ne (β := fun m => rangeGrading w g k m) i n y hni]
        rfl
    | add d₁ d₂ h₁ h₂ =>
      simp only [map_add, Subalgebra.coe_add, h₁, h₂]
      rfl

noncomputable def rangeQuotHom {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k) :
    let _ := rangeGradedAlgebra hk hg
    projGrading N →+*ᵍ rangeGrading w g k :=
  let _ := rangeGradedAlgebra hk hg
  { toRingHom := (MvPolynomial.aeval (R := ℂ) g).rangeRestrict.toRingHom
    map_mem := fun ha => aeval_wHomog_of_homog k hg ha }

lemma rangeQuotHom_graded_surj {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k) :
    ∀ n : ℕ, ∀ b ∈ rangeGrading w g k n,
      ∃ a ∈ projGrading N n, (MvPolynomial.aeval (R := ℂ) g).rangeRestrict a = b := by
  intro n b hb
  obtain ⟨f, hf⟩ := b.property
  have hf' : MvPolynomial.aeval g f = b.val := hf
  refine ⟨(DirectSum.decompose (projGrading N) f n).val,
    (DirectSum.decompose (projGrading N) f n).property, Subtype.ext ?_⟩
  change MvPolynomial.aeval g (DirectSum.decompose (projGrading N) f n).val = b.val
  have hcomp := range_wComp_eq hk hg f n
  rw [hf', MvPolynomial.weightedHomogeneousComponent_of_mem hb, if_pos rfl] at hcomp
  exact hcomp.symm

/-! ### Degree-0 localization isomorphism helper for affine charts of `Proj (rangeGrading ...)` -/

noncomputable abbrev awayAlgebraC {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (s : A) :
    Algebra ℂ (HomogeneousLocalization.Away 𝒜 s) :=
  ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)).comp
    (algebraMap ℂ (𝒜 0))).toAlgebra

/-- Construct a homogeneous fraction `(a / s ^ k)` of degree `0` in `Away 𝒜 s`. -/
noncomputable def mkAway {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) (k : ℕ) (a : A) (ha : a ∈ 𝒜 k) :
    HomogeneousLocalization.Away 𝒜 s :=
  HomogeneousLocalization.mk
    ⟨k, ⟨a, ha⟩, ⟨s ^ k, by simpa using SetLike.pow_mem_graded k hs⟩, ⟨k, rfl⟩⟩

lemma mkAway_add {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) (k : ℕ) {a b : A} (ha : a ∈ 𝒜 k) (hb : b ∈ 𝒜 k) :
    mkAway 𝒜 hs k (a + b) (Submodule.add_mem _ ha hb) =
      mkAway 𝒜 hs k a ha + mkAway 𝒜 hs k b hb := by
  apply HomogeneousLocalization.val_injective
  simp only [mkAway, HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
    Localization.add_mk_self]

lemma mkAway_mul {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) {k₁ k₂ : ℕ} {a₁ a₂ : A} (ha₁ : a₁ ∈ 𝒜 k₁) (ha₂ : a₂ ∈ 𝒜 k₂) :
    mkAway 𝒜 hs (k₁ + k₂) (a₁ * a₂) (SetLike.mul_mem_graded ha₁ ha₂) =
      mkAway 𝒜 hs k₁ a₁ ha₁ * mkAway 𝒜 hs k₂ a₂ ha₂ := by
  apply HomogeneousLocalization.val_injective
  simp only [mkAway, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
    Localization.mk_mul, pow_add]
  rfl

lemma mkAway_cancel {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) {k : ℕ} {a : A} (ha : a ∈ 𝒜 k) :
    mkAway 𝒜 hs (k + 1) (a * s) (SetLike.mul_mem_graded ha hs) =
      mkAway 𝒜 hs k a ha := by
  apply HomogeneousLocalization.val_injective
  simp only [mkAway, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp [pow_succ]; ring⟩

lemma mkAway_zero {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) (k : ℕ) (h0 : (0 : A) ∈ 𝒜 k) :
    mkAway 𝒜 hs k 0 h0 = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [mkAway, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero]
  exact Localization.mk_zero _

lemma mkAway_one {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) (h1 : (1 : A) ∈ 𝒜 0) :
    mkAway 𝒜 hs 0 1 h1 = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [mkAway, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one,
    ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

lemma mkAway_smul {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) (c : ℂ) {k : ℕ} {a : A} (ha : a ∈ 𝒜 k) :
    mkAway 𝒜 hs k (c • a) (Submodule.smul_mem _ c ha) =
      HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
        (algebraMap ℂ (𝒜 0) c) * mkAway 𝒜 hs k a ha := by
  apply HomogeneousLocalization.val_injective
  have hfz : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)
      (algebraMap ℂ (𝒜 0) c)).val = Localization.mk (algebraMap ℂ A c) 1 := rfl
  have hmp : s ^ k ∈ Submonoid.powers s := ⟨k, rfl⟩
  have hmk1 : (mkAway 𝒜 hs k (c • a) (Submodule.smul_mem _ c ha)).val =
      Localization.mk (c • a) ⟨s ^ k, hmp⟩ := rfl
  have hmk2 : (mkAway 𝒜 hs k a ha).val = Localization.mk a ⟨s ^ k, hmp⟩ := rfl
  rw [HomogeneousLocalization.val_mul, hfz, hmk1, hmk2, Localization.mk_mul,
    one_mul, Algebra.smul_def]

lemma mkAway_congr {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s : A} (hs : s ∈ 𝒜 1) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {a₁ a₂ : A} (ha : a₁ = a₂) (h₁ : a₁ ∈ 𝒜 k₁) (h₂ : a₂ ∈ 𝒜 k₂) :
    mkAway 𝒜 hs k₁ a₁ h₁ = mkAway 𝒜 hs k₂ a₂ h₂ := by
  subst hk; subst ha; rfl

/-- Surjectivity criterion for degree-0 homogeneous localization `Away ℬ s`. -/
lemma away_generated_by_deg1 {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (instGA : GradedAlgebra (rangeGrading w g k))
    (s : (MvPolynomial.aeval (R := ℂ) g).range)
    (hs : s ∈ rangeGrading w g k 1)
    (S : Set (HomogeneousLocalization.Away (rangeGrading w g k) s))
    (h0S : (0 : HomogeneousLocalization.Away (rangeGrading w g k) s) ∈ S)
    (h1S : (1 : HomogeneousLocalization.Away (rangeGrading w g k) s) ∈ S)
    (haddS : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S)
    (hmulS : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S)
    (hC : ∀ c : ℂ,
      HomogeneousLocalization.fromZeroRingHom (rangeGrading w g k) (Submonoid.powers s)
        (algebraMap ℂ (rangeGrading w g k 0) c) ∈ S)
    (hgen : ∀ i : Fin (N + 1),
      mkAway (rangeGrading w g k) hs 1 ⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ (by
        change MvPolynomial.IsWeightedHomogeneous w (g i) (k * 1)
        simpa using hg i) ∈ S) :
    ∀ z : HomogeneousLocalization.Away (rangeGrading w g k) s, z ∈ S := by
  let _ := instGA
  let ℬ := rangeGrading w g k
  let _ := awayAlgebraC ℬ s
  have hmem : ∀ (d : ℕ) (b : (MvPolynomial.aeval (R := ℂ) g).range) (hb : b ∈ ℬ d),
      mkAway ℬ hs d b hb ∈ S := by
    intro d b hb
    obtain ⟨f, hf, rfl⟩ := rangeQuotHom_graded_surj hk hg d b hb
    classical
    have hsum : ∀ (F : Finset (Fin (N + 1) →₀ ℕ)),
        (∀ u ∈ F, u.degree = d) →
        ∀ (hfF : (∑ u ∈ F, MvPolynomial.monomial u (f.coeff u)) ∈ projGrading N d),
        mkAway ℬ hs d ((MvPolynomial.aeval (R := ℂ) g).rangeRestrict
          (∑ u ∈ F, MvPolynomial.monomial u (f.coeff u)))
          (aeval_wHomog_of_homog k hg hfF) ∈ S := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _ hfF
        have hz0 : (MvPolynomial.aeval (R := ℂ) g).rangeRestrict
            (∑ u ∈ (∅ : Finset (Fin (N + 1) →₀ ℕ)), MvPolynomial.monomial u (f.coeff u)) = 0 := by
          rw [Finset.sum_empty, map_zero]
        rw [mkAway_congr ℬ hs rfl hz0 (aeval_wHomog_of_homog k hg hfF) (Submodule.zero_mem (ℬ d)),
          mkAway_zero]
        exact h0S
      | insert u F huF ih =>
        intro hdeg _
        have hu_hom : (MvPolynomial.monomial u (f.coeff u)).IsHomogeneous d :=
          MvPolynomial.isHomogeneous_monomial (f.coeff u) (hdeg u (Finset.mem_insert_self u F))
        have hF_hom : (∑ v ∈ F, MvPolynomial.monomial v (f.coeff v)).IsHomogeneous d :=
          Submodule.sum_mem (projGrading N d) fun v hv =>
            MvPolynomial.isHomogeneous_monomial (f.coeff v)
              (hdeg v (Finset.mem_insert_of_mem hv))
        simp only [Finset.sum_insert huF, map_add]
        rw [mkAway_add ℬ hs d (aeval_wHomog_of_homog k hg hu_hom)
          (aeval_wHomog_of_homog k hg hF_hom)]
        refine haddS ?_ (ih (fun v hv => hdeg v (Finset.mem_insert_of_mem hv)) hF_hom)
        have hud : (∑ i ∈ u.support, u i) = d := hdeg u (Finset.mem_insert_self u F)
        have hmon_val : (MvPolynomial.aeval (R := ℂ) g).rangeRestrict
            (MvPolynomial.monomial u (f.coeff u)) =
            f.coeff u • ∏ i ∈ u.support,
              (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ^ u i := by
          apply Subtype.ext
          change MvPolynomial.aeval g (MvPolynomial.monomial u (f.coeff u)) =
            (f.coeff u • ∏ i ∈ u.support,
              (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ^ u i).val
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod,
            Algebra.smul_def, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
          exact congrArg (algebraMap ℂ _ (f.coeff u) * ·) (Finset.prod_congr rfl fun i _ => by
            rw [map_pow, MvPolynomial.aeval_X]; rfl)
        have hprod_deg : ∀ (G : Finset (Fin (N + 1))),
            (∏ i ∈ G, (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ :
              (MvPolynomial.aeval (R := ℂ) g).range) ^ u i) ∈ ℬ (∑ i ∈ G, u i) := fun G => by
          induction G using Finset.induction_on with
          | empty =>
            change MvPolynomial.IsWeightedHomogeneous w 1 (k * 0)
            simpa using MvPolynomial.isWeightedHomogeneous_one ℂ w
          | insert j G hjG ihG =>
            rw [Finset.prod_insert hjG, Finset.sum_insert hjG]
            refine SetLike.mul_mem_graded ?_ ihG
            simpa using SetLike.pow_mem_graded (u j)
              (show (⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ∈ ℬ 1 by
                change MvPolynomial.IsWeightedHomogeneous w (g j) (k * 1)
                simpa using hg j)
        have hprod_mem : ∀ (G : Finset (Fin (N + 1))),
            mkAway ℬ hs (∑ i ∈ G, u i)
              (∏ i ∈ G, (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ^ u i)
              (hprod_deg G) ∈ S := by
          intro G
          induction G using Finset.induction_on with
          | empty =>
            have h10 : (1 : (MvPolynomial.aeval (R := ℂ) g).range) ∈ ℬ 0 :=
              SetLike.one_mem_graded ℬ
            rw [mkAway_congr ℬ hs Finset.sum_empty Finset.prod_empty (hprod_deg ∅) h10, mkAway_one]
            exact h1S
          | insert j G hjG ihG =>
            have hj1 : (⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ∈ ℬ 1 := by
              change MvPolynomial.IsWeightedHomogeneous w (g j) (k * 1)
              simpa using hg j
            have hj_pow : (⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ^ u j ∈ ℬ (u j) := by
              simpa using SetLike.pow_mem_graded (u j) hj1
            rw [mkAway_congr ℬ hs (Finset.sum_insert hjG) (Finset.prod_insert hjG)
              (hprod_deg (insert j G)) (SetLike.mul_mem_graded hj_pow (hprod_deg G)),
              mkAway_mul ℬ hs hj_pow (hprod_deg G)]
            refine hmulS ?_ ihG
            have hpow_mem : ∀ (e : ℕ),
                mkAway ℬ hs e
                  ((⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                    (MvPolynomial.aeval (R := ℂ) g).range) ^ e)
                  (by simpa using SetLike.pow_mem_graded e hj1) ∈ S := fun e => by
              induction e with
              | zero =>
                have h10 : (1 : (MvPolynomial.aeval (R := ℂ) g).range) ∈ ℬ 0 :=
                  SetLike.one_mem_graded ℬ
                rw [mkAway_congr ℬ hs rfl (pow_zero _) _ h10, mkAway_one]
                exact h1S
              | succ r ihr =>
                have hrw : mkAway ℬ hs (r + 1)
                    ((⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                      (MvPolynomial.aeval (R := ℂ) g).range) ^ (r + 1))
                    (by simpa using SetLike.pow_mem_graded (r + 1) hj1) =
                  mkAway ℬ hs r
                    ((⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ :
                      (MvPolynomial.aeval (R := ℂ) g).range) ^ r)
                    (by simpa using SetLike.pow_mem_graded r hj1) *
                  mkAway ℬ hs 1 ⟨g j, ⟨MvPolynomial.X j, by simp⟩⟩ hj1 := by
                  rw [← mkAway_mul ℬ hs _ hj1]
                  exact mkAway_congr ℬ hs rfl (pow_succ _ r) _ _
                rw [hrw]
                exact hmulS ihr (hgen j)
            exact hpow_mem (u j)
        have hpm := hprod_mem u.support
        have hsm : mkAway ℬ hs d
            ((MvPolynomial.aeval (R := ℂ) g).rangeRestrict (MvPolynomial.monomial u (f.coeff u)))
            (aeval_wHomog_of_homog k hg hu_hom) =
            HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)
              (algebraMap ℂ (ℬ 0) (f.coeff u)) * mkAway ℬ hs (∑ i ∈ u.support, u i)
              (∏ i ∈ u.support, (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ :
                (MvPolynomial.aeval (R := ℂ) g).range) ^ u i) (hprod_deg u.support) := by
          have hsmul0 := mkAway_smul ℬ hs (f.coeff u) (hprod_deg u.support)
          rw [← hsmul0]
          exact mkAway_congr ℬ hs hud.symm hmon_val _ _
        rw [hsm]
        exact hmulS (hC (f.coeff u)) hpm
    have hdeg_f : ∀ u ∈ f.support, u.degree = d := fun u hu => by
      have hw : (Finsupp.weight 1) u = d := hf (MvPolynomial.mem_support_iff.mp hu)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      change ∑ i ∈ u.support, u i = d
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    have hsup := hsum f.support hdeg_f (f.as_sum ▸ hf)
    have hcongr := mkAway_congr ℬ hs rfl
      (congrArg (MvPolynomial.aeval (R := ℂ) g).rangeRestrict f.as_sum.symm)
      (aeval_wHomog_of_homog k hg (f.as_sum ▸ hf)) hb
    exact hcongr ▸ hsup
  intro z
  induction z using Quotient.inductionOn' with
  | h nd =>
    have hmp : nd.den.1 ∈ Submonoid.powers s := nd.den_mem
    obtain ⟨r, hr⟩ := hmp
    dsimp only at hr
    by_cases h0 : nd.den.1 = 0
    · have hz : Quotient.mk'' nd = (0 : HomogeneousLocalization.Away ℬ s) := by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk nd).val = HomogeneousLocalization.val 0
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_zero,
          ← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨⟨nd.den.1, nd.den_mem⟩, ?_⟩
        dsimp only
        rw [h0, zero_mul, zero_mul]
      rw [hz]; exact h0S
    · have hden_r : nd.den.1 ∈ ℬ r := by
        rw [← hr]; simpa using SetLike.pow_mem_graded r hs
      have hnr : nd.deg = r := DirectSum.degree_eq_of_mem_mem ℬ nd.den.2 hden_r h0
      have heq : Quotient.mk'' nd = mkAway ℬ hs r nd.num.1 (hnr ▸ nd.num.2) := by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk nd).val = _
        rw [mkAway, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
        simp only [hr]
      rw [heq]; exact hmem r nd.num.1 (hnr ▸ nd.num.2)

/-- Left-inverse criterion giving a ring isomorphism `MvPolynomial (Fin D) ℂ ≃+* Away ℬ s`. -/
noncomputable def awayRingEquiv {N M D : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (instGA : GradedAlgebra (rangeGrading w g k))
    (s : (MvPolynomial.aeval (R := ℂ) g).range)
    (hs : s ∈ rangeGrading w g k 1)
    (coords : Fin D → HomogeneousLocalization.Away (rangeGrading w g k) s)
    (hgen : ∀ i : Fin (N + 1), ∃ p : MvPolynomial (Fin D) ℂ,
      MvPolynomial.eval₂Hom
        ((HomogeneousLocalization.fromZeroRingHom (rangeGrading w g k) (Submonoid.powers s)).comp
          (algebraMap ℂ (rangeGrading w g k 0))) coords p =
        mkAway (rangeGrading w g k) hs 1 ⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ (by
          change MvPolynomial.IsWeightedHomogeneous w (g i) (k * 1)
          simpa using hg i))
    (specPt : Fin M → MvPolynomial (Fin D) ℂ)
    (hs_one : MvPolynomial.aeval specPt s.val = 1)
    (hcoords : ∀ j : Fin D,
      ∃ (a : (MvPolynomial.aeval (R := ℂ) g).range) (ha : a ∈ rangeGrading w g k 1),
        coords j = mkAway (rangeGrading w g k) hs 1 a ha ∧
          MvPolynomial.aeval specPt a.val = MvPolynomial.X j) :
    MvPolynomial (Fin D) ℂ ≃+* HomogeneousLocalization.Away (rangeGrading w g k) s := by
  let _ := instGA
  let ℬ := rangeGrading w g k
  let cHom : ℂ →+* HomogeneousLocalization.Away ℬ s :=
    (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s)).comp (algebraMap ℂ (ℬ 0))
  let φ : MvPolynomial (Fin D) ℂ →+* HomogeneousLocalization.Away ℬ s :=
    MvPolynomial.eval₂Hom cHom coords
  have hsurj : Function.Surjective φ :=
    let _ := instGA
    away_generated_by_deg1 hk hg instGA s hs (Set.range φ)
      ⟨0, map_zero φ⟩ ⟨1, map_one φ⟩
      (fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, hp, hq]⟩)
      (fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [map_mul, hp, hq]⟩)
      (fun c => ⟨MvPolynomial.C c, MvPolynomial.eval₂_C cHom coords c⟩)
      hgen
  let evRing : (MvPolynomial.aeval (R := ℂ) g).range →+* MvPolynomial (Fin D) ℂ :=
    ((MvPolynomial.aeval (R := ℂ) specPt).toRingHom).comp
      (MvPolynomial.aeval (R := ℂ) g).range.val.toRingHom
  have hunit : ∀ y : Submonoid.powers s, IsUnit (evRing y) := by
    rintro ⟨_, r, rfl⟩
    have h1 : evRing (s ^ r) = 1 := by
      rw [map_pow]
      change (MvPolynomial.aeval specPt s.val) ^ r = 1
      rw [hs_one, one_pow]
    rw [h1]; exact isUnit_one
  let locLift : Localization.Away s →+* MvPolynomial (Fin D) ℂ := IsLocalization.lift hunit
  let valHom : HomogeneousLocalization.Away ℬ s →+* Localization.Away s :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let ret : HomogeneousLocalization.Away ℬ s →+* MvPolynomial (Fin D) ℂ := locLift.comp valHom
  have hret_C : ∀ c : ℂ, ret (φ (MvPolynomial.C c)) = MvPolynomial.C c := by
    intro c
    have hφc : φ (MvPolynomial.C c) = cHom c := MvPolynomial.eval₂_C cHom coords c
    rw [hφc]
    have hvc : (cHom c).val = Localization.mk (algebraMap ℂ _ c) 1 := rfl
    change locLift (cHom c).val = MvPolynomial.C c
    rw [hvc, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec, Submonoid.coe_one,
      map_one, one_mul]
    exact MvPolynomial.aeval_C specPt c
  have hret_X : ∀ j : Fin D, ret (φ (MvPolynomial.X j)) = MvPolynomial.X j := by
    intro j
    obtain ⟨a, ha, hcj, hav⟩ := hcoords j
    have hφj : φ (MvPolynomial.X j) = coords j := MvPolynomial.eval₂_X cHom coords j
    rw [hφj, hcj]
    have hmem1 : s ^ 1 ∈ Submonoid.powers s := ⟨1, rfl⟩
    have hvj : (mkAway ℬ hs 1 a ha).val = Localization.mk a ⟨s ^ 1, hmem1⟩ := rfl
    change locLift (mkAway ℬ hs 1 a ha).val = MvPolynomial.X j
    rw [hvj, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    have hs1 : evRing (s ^ 1) = 1 := by
      rw [map_pow]
      change (MvPolynomial.aeval specPt s.val) ^ 1 = 1
      rw [hs_one, one_pow]
    rw [hs1, one_mul]
    exact hav
  have hret_all : ∀ p : MvPolynomial (Fin D) ℂ, ret (φ p) = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => exact hret_C c
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X p₁ j ih => rw [map_mul, map_mul, ih, hret_X j]
  have hinj : Function.Injective φ := fun p q hpq =>
    (hret_all p).symm.trans ((congrArg ret hpq).trans (hret_all q))
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

noncomputable abbrev K2 : Type := FractionRing Poly2

/-- A nonzero regular function on an open `V ∋ p` of a locally Noetherian integral scheme `Γ`
has nonnegative order of vanishing at `p`. -/
theorem ord_nonneg_of_regular {Γ : Scheme.{0}} [IsIntegral Γ] [IsLocallyNoetherian Γ]
    (V : Γ.Opens) {p : Γ} (hp : p ∈ V) (s : Γ(Γ, V))
    (hs : @Scheme.germToFunctionField Γ _ V ⟨⟨p, hp⟩⟩ s ≠ 0) :
    0 ≤ Scheme.ord (@Scheme.germToFunctionField Γ _ V ⟨⟨p, hp⟩⟩ s) p := by
  let _ : Nonempty V := ⟨⟨p, hp⟩⟩
  by_cases hc : Order.coheight p = 1
  · rw [Scheme.le_ord_iff hc hs]
    have _ : Ring.KrullDimLE 1 (Γ.presheaf.stalk p) :=
      krullDimLE_of_coheight_le hc.le
    rw [← Γ.algebraMap_germ_eq_germToFunctionField hp s]
    have hgnz : Γ.presheaf.germ V p hp s ≠ 0 := fun h0 => hs (by
      rw [← Γ.algebraMap_germ_eq_germToFunctionField hp s, h0, map_zero])
    change (1 : WithZero (Multiplicative ℤ)) ≤
      Ring.ordFrac (Γ.presheaf.stalk p) (algebraMap _ _ (Γ.presheaf.germ V p hp s))
    have hnz : Γ.presheaf.germ V p hp s ∈ nonZeroDivisors (Γ.presheaf.stalk p) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr hgnz
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
    rw [Ring.ordFrac_eq_ord (Γ.presheaf.stalk p) hgnz,
      Ring.ordMonoidWithZeroHom_eq_coe (Γ.presheaf.stalk p) hnz hn.symm]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (Int.natCast_nonneg n))
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hc]

/-- On a Noetherian irreducible topological space, any proper closed subset `(V : Set Γ)ᶜ`
contains only finitely many points of coheight `1`. -/
theorem finite_coheight_one_compl {Γ : Scheme.{0}} [IsIntegral Γ] [NoetherianSpace Γ]
    (V : Γ.Opens) (hV : Nonempty V) :
    {p : Γ | p ∉ V ∧ Order.coheight p = 1}.Finite := by
  let Z : Set Γ := (V : Set Γ)ᶜ
  have hZ_closed : IsClosed Z := V.isOpen.isClosed_compl
  have hZ_ne_univ : Z ≠ Set.univ := by
    obtain ⟨⟨q, hq⟩⟩ := hV
    intro hall
    have : q ∈ Z := hall ▸ trivial
    exact this hq
  let _ : NoetherianSpace Z := inferInstance
  have hfin : (irreducibleComponents Z).Finite := NoetherianSpace.finite_irreducibleComponents
  have hmem_comp : ∀ p : Γ, p ∉ V ∧ Order.coheight p = 1 →
      ((Subtype.val : Z → Γ) ⁻¹' closure ({p} : Set Γ)) ∈ irreducibleComponents Z := by
    rintro p ⟨hpV, hpc⟩
    have hsub : closure ({p} : Set Γ) ⊆ Z := hZ_closed.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hpV)
    have himg : Subtype.val '' ((Subtype.val : Z → Γ) ⁻¹' closure ({p} : Set Γ)) =
        closure ({p} : Set Γ) := Set.image_preimage_eq_of_subset (by simpa [Subtype.range_coe])
    have hirr : IsIrreducible ((Subtype.val : Z → Γ) ⁻¹' closure ({p} : Set Γ)) := by
      have hirr_cl : IsIrreducible (closure ({p} : Set Γ)) :=
        (isIrreducible_singleton (x := p)).closure
      refine ⟨⟨⟨p, hpV⟩, subset_closure (Set.mem_singleton p)⟩, ?_⟩
      intro u v hu hv hpu hpv
      rw [isOpen_induced_iff] at hu hv
      obtain ⟨U, hU, rfl⟩ := hu
      obtain ⟨W, hW, rfl⟩ := hv
      have hU' : (closure ({p} : Set Γ) ∩ U).Nonempty := by
        obtain ⟨⟨y, _⟩, hyc, hyU⟩ := hpu; exact ⟨y, hyc, hyU⟩
      have hW' : (closure ({p} : Set Γ) ∩ W).Nonempty := by
        obtain ⟨⟨y, _⟩, hyc, hyW⟩ := hpv; exact ⟨y, hyc, hyW⟩
      obtain ⟨y, hyc, hyU, hyW⟩ := hirr_cl.isPreirreducible U W hU hW hU' hW'
      exact ⟨⟨y, hsub hyc⟩, hyc, hyU, hyW⟩
    refine ⟨hirr, fun T hT hle => ?_⟩
    have hT_irr : IsIrreducible (Subtype.val '' T) := hT.image _ continuous_subtype_val.continuousOn
    have hclT_irr : IsIrreducible (closure (Subtype.val '' T)) := hT_irr.closure
    have hclT_sub : closure (Subtype.val '' T) ⊆ Z :=
      hZ_closed.closure_subset_iff.mpr (by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy)
    let η : Γ := hT_irr.genericPoint
    have hη : IsGenericPoint η (closure (Subtype.val '' T)) :=
      hT_irr.isGenericPoint_genericPoint_closure
    by_contra hnot
    have hne_cl : closure ({p} : Set Γ) ≠ closure ({η} : Set Γ) := by
      intro heq
      apply hnot
      rintro ⟨y, hyZ⟩ hyT
      change y ∈ closure ({p} : Set Γ)
      rw [heq, hη.def]
      exact subset_closure ⟨⟨y, hyZ⟩, hyT, rfl⟩
    have hsp_pη : η ⤳ p := specializes_iff_closure_subset.mpr (by
      rw [hη.def]
      calc closure ({p} : Set Γ) =
              Subtype.val '' ((Subtype.val : Z → Γ) ⁻¹' closure ({p} : Set Γ)) :=
            himg.symm
        _ ⊆ Subtype.val '' T := Set.image_mono hle
        _ ⊆ closure (Subtype.val '' T) := subset_closure)
    have hlt1 : p < η := lt_of_le_not_ge hsp_pη (fun h => hne_cl (Set.Subset.antisymm
      (specializes_iff_closure_subset.mp hsp_pη) (specializes_iff_closure_subset.mp h)))
    let ξ : Γ := genericPoint Γ
    have hsp_ηξ : ξ ⤳ η := specializes_iff_closure_subset.mpr (by
      rw [(genericPoint_spec Γ).def]; exact Set.subset_univ _)
    have hne_ηξ : η ≠ ξ := fun h => hZ_ne_univ (Set.Subset.antisymm (Set.subset_univ _) (by
      calc Set.univ = closure ({ξ} : Set Γ) := (genericPoint_spec Γ).def.symm
        _ = closure ({η} : Set Γ) := by rw [h]
        _ = closure (Subtype.val '' T) := hη.def
        _ ⊆ Z := hclT_sub))
    have hlt2 : η < ξ := lt_of_le_not_ge hsp_ηξ (fun h => hne_ηξ (hsp_ηξ.antisymm h).eq.symm)
    let ser : LTSeries Γ :=
      { length := 2
        toFun := ![p, η, ξ]
        step := Fin.forall_fin_two.mpr ⟨hlt1, hlt2⟩ }
    have hchain : (ser.length : ℕ∞) ≤ 1 := Order.coheight_le_iff'.mp hpc.le (p := ser) rfl
    exact absurd hchain (by change ¬ ((2 : ℕ∞) ≤ 1); norm_num)
  let S := {p : Γ | p ∉ V ∧ Order.coheight p = 1}
  let toComp : S → irreducibleComponents Z := fun p =>
    ⟨(Subtype.val : Z → Γ) ⁻¹' closure ({p.1} : Set Γ), hmem_comp p.1 p.2⟩
  have hinj : Function.Injective toComp := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have hpre : (Subtype.val : Z → Γ) ⁻¹' closure ({p₁.1} : Set Γ) =
        (Subtype.val : Z → Γ) ⁻¹' closure ({p₂.1} : Set Γ) := congrArg Subtype.val heq
    have hcl : closure ({p₁.1} : Set Γ) = closure ({p₂.1} : Set Γ) := by
      have hs₁ : closure ({p₁.1} : Set Γ) ⊆ Z :=
        hZ_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr p₁.2.1)
      have hs₂ : closure ({p₂.1} : Set Γ) ⊆ Z :=
        hZ_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr p₂.2.1)
      calc closure ({p₁.1} : Set Γ)
          = Subtype.val '' ((Subtype.val : Z → Γ) ⁻¹' closure ({p₁.1} : Set Γ)) :=
            (Set.image_preimage_eq_of_subset (by simpa)).symm
        _ = Subtype.val '' ((Subtype.val : Z → Γ) ⁻¹' closure ({p₂.1} : Set Γ)) := by rw [hpre]
        _ = closure ({p₂.1} : Set Γ) := Set.image_preimage_eq_of_subset (by simpa)
    have hg₁ : IsGenericPoint p₁.1 (closure ({p₁.1} : Set Γ)) := rfl
    have hg₂ : IsGenericPoint p₂.1 (closure ({p₁.1} : Set Γ)) := hcl.symm
    exact hg₁.eq hg₂
  have _ : Finite (irreducibleComponents Z) := hfin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective toComp hinj)

/-- Every closed subscheme of `Proj ℂ[T₀, ..., T_N]` is a Noetherian topological space. -/
theorem noetherianSpace_of_closedImm_proj (N : ℕ)
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)]
    (Γ : Scheme.{0})
    (ι : Γ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion ι] :
    NoetherianSpace Γ := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  have hnoethP : NoetherianSpace (Proj 𝒜) := by
    have _ : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (N + 1)) ℂ) := by
      refine Algebra.FiniteType.of_surjective
        (MvPolynomial.aeval (R := 𝒜 0) (MvPolynomial.X : Fin (N + 1) → _)) ?_
      intro p
      refine ⟨MvPolynomial.map (algebraMap ℂ (𝒜 0)) p, ?_⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
        rfl
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ i ih => simp [map_mul, ih]
    have _ : IsNoetherianRing (𝒜 0) := by
      have hsurj : Function.Surjective (algebraMap ℂ (𝒜 0)) := fun ⟨p, hp⟩ => by
        refine ⟨MvPolynomial.constantCoeff p, Subtype.ext ?_⟩
        change MvPolynomial.C (MvPolynomial.constantCoeff p) = p
        classical
        conv_rhs => rw [p.as_sum]
        have hsub : p.support ⊆ {0} := fun s hs => by
          rw [Finset.mem_singleton]
          have h0 : (Finsupp.weight 1) s = 0 := hp (MvPolynomial.mem_support_iff.mp hs)
          ext i
          have hsum : ∑ j ∈ s.support, s j = 0 := by
            rw [Finsupp.weight_apply, Finsupp.sum] at h0
            simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h0
          change s i = 0
          by_contra hne
          have hle := Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hne)
          omega
        rw [Finset.sum_subset hsub (fun s _ hs => by
          rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]),
          Finset.sum_singleton, MvPolynomial.monomial_zero']
        rfl
      exact isNoetherianRing_of_surjective ℂ (𝒜 0) (algebraMap ℂ (𝒜 0)) hsurj
    have _ : IsLocallyNoetherian (Proj 𝒜) :=
      LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecZero 𝒜)
    have _ : CompactSpace (Proj 𝒜) :=
      QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero 𝒜)
    have _ : IsNoetherian (Proj 𝒜) := {}
    exact inferInstance
  exact ι.isClosedEmbedding.isInducing.noetherianSpace

/-- Nullstellensatz consequence: a polynomial `Q ∈ ℂ[x, t]` with no zeros in `ℂ²` is a nonzero
constant (a unit in `ℂ[x, t]`). -/
def triFinset (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun ab => ab.2 ≤ ab.1)

lemma two_mul_card_triFinset (m : ℕ) :
    2 * (triFinset m).card = (m + 1) * (m + 2) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    let newRow : Finset (ℕ × ℕ) := (Finset.range (k + 2)).map
      ⟨fun b => (k + 1, b), fun _ _ h => (Prod.mk.inj h).2⟩
    have hdisj : Disjoint (triFinset k) newRow := by
      rw [Finset.disjoint_left]
      intro ab hab hnew
      simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        newRow, Finset.mem_map] at hab hnew
      obtain ⟨b, _, hb⟩ := hnew
      have : ab.1 = k + 1 := (congrArg Prod.fst hb).symm
      omega
    have hunion : triFinset (k + 1) = triFinset k ∪ newRow := by
      ext ⟨a, b⟩
      simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, newRow, Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, hb⟩, hba⟩
        by_cases hak : a = k + 1
        · exact Or.inr ⟨b, hb, Prod.ext hak.symm rfl⟩
        · exact Or.inl ⟨⟨by omega, by omega⟩, hba⟩
      · rintro (⟨⟨ha, hb⟩, hba⟩ | ⟨b', hb', heq⟩)
        · exact ⟨⟨by omega, by omega⟩, hba⟩
        · have ha : a = k + 1 := (Prod.mk.inj heq).1.symm
          have hb : b = b' := (Prod.mk.inj heq).2.symm
          exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, mul_add, ih]
    simp only [newRow, Finset.card_map, Finset.card_range]
    ring

lemma half_sq_le_card_triFinset (m : ℕ) :
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 ≤ ((triFinset m).card : ℝ) := by
  have h : (2 : ℝ) * ((triFinset m).card : ℝ) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    exact_mod_cast two_mul_card_triFinset m
  linarith

noncomputable def toK2 (p : Poly2) : K2 := algebraMap Poly2 K2 p

lemma toK2_injective : Function.Injective toK2 :=
  IsFractionRing.injective Poly2 K2

lemma toK2_eq_zero_iff (p : Poly2) : toK2 p = 0 ↔ p = 0 :=
  ⟨fun h => toK2_injective (h.trans (map_zero _).symm), fun h => h ▸ map_zero _⟩

noncomputable def xK : K2 := toK2 (MvPolynomial.X 0)
noncomputable def tK : K2 := toK2 (MvPolynomial.X 1)

lemma xK_ne_zero : xK ≠ 0 :=
  fun h => MvPolynomial.X_ne_zero (0 : Fin 2) ((toK2_eq_zero_iff _).mp h)

lemma deg0_le_totalDegree {r : Poly2} {s : Fin 2 →₀ ℕ} (hs : s ∈ r.support) :
    s 0 ≤ r.totalDegree := by
  have hsum : (s.sum fun _ e => e) = s 0 + s 1 := by
    rw [Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => rfl),
      Fin.sum_univ_two]
  have htd := MvPolynomial.le_totalDegree hs
  omega

lemma monomial_fin2_map {R : Type} [CommRing R] (φ : Poly2 →+* R)
    (r : Poly2) (s : Fin 2 →₀ ℕ) :
    φ (MvPolynomial.monomial s (r.coeff s)) =
      φ (MvPolynomial.C (r.coeff s)) * (φ (MvPolynomial.X 0) ^ s 0 * φ (MvPolynomial.X 1) ^ s 1) :=
        by
  rw [MvPolynomial.monomial_eq, map_mul]
  congr 1
  rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]

/-- Ring homomorphism `ℂ[u, t] →+* ℂ(x, t)` sending `u = X 0 ↦ x⁻¹` and `t = X 1 ↦ t`. -/
noncomputable def utToK : Poly2 →+* K2 :=
  (MvPolynomial.aeval (Fin.cases xK⁻¹ (fun _ => tK) : Fin 2 → K2)).toRingHom

noncomputable def liftUTPoly (N : ℕ) (R : Poly2) : Poly2 :=
  Finset.sum R.support fun s =>
    MvPolynomial.C (R.coeff s) *
      MvPolynomial.X 0 ^ (N - s 0) * MvPolynomial.X 1 ^ (s 1)

lemma liftUTPoly_toK2 (N : ℕ) (R : Poly2) (hRN : R.totalDegree ≤ N) :
    xK ^ N * utToK R = toK2 (liftUTPoly N R) := by
  classical
  conv_lhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  simp only [liftUTPoly, toK2, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs0 : s 0 ≤ N := le_trans (deg0_le_totalDegree hs) hRN
  rw [monomial_fin2_map utToK R s, map_mul, map_mul, map_pow, map_pow]
  have hc : utToK (MvPolynomial.C (R.coeff s)) =
      algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) := by
    have h1 : utToK (MvPolynomial.C (R.coeff s)) = algebraMap ℂ K2 (R.coeff s) :=
      MvPolynomial.aeval_C _ (R.coeff s)
    exact h1.trans (IsScalarTower.algebraMap_apply ℂ Poly2 K2 (R.coeff s)).symm
  have h0 : utToK (MvPolynomial.X 0) = xK⁻¹ := by simp [utToK]
  have h1 : utToK (MvPolynomial.X 1) = tK := by simp [utToK]; rfl
  rw [hc, h0, h1]
  have hxpow : xK ^ N * (xK⁻¹) ^ s 0 = xK ^ (N - s 0) := by
    have hsp : xK ^ N = xK ^ (N - s 0) * xK ^ s 0 := by rw [← pow_add, Nat.sub_add_cancel hs0]
    rw [hsp, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ xK_ne_zero), mul_one]
  change xK ^ N * (algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) *
      ((xK⁻¹) ^ s 0 * tK ^ s 1)) =
    algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) * xK ^ (N - s 0) * tK ^ s 1
  calc xK ^ N * (algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) *
          ((xK⁻¹) ^ s 0 * tK ^ s 1))
      = algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) *
          (xK ^ N * (xK⁻¹) ^ s 0) * tK ^ s 1 := by ring
    _ = algebraMap Poly2 K2 (MvPolynomial.C (R.coeff s)) * xK ^ (N - s 0) * tK ^ s 1 := by
        rw [hxpow]

lemma utToK_injective : Function.Injective utToK := by
  intro p q hpq
  have hdiff : utToK (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  suffices h : ∀ r : Poly2, utToK r = 0 → r = 0 from sub_eq_zero.mp (h (p - q) hdiff)
  intro r hr
  by_contra hne
  let d := r.totalDegree
  have hmul := liftUTPoly_toK2 d r le_rfl
  rw [hr, mul_zero] at hmul
  have hsh0 : liftUTPoly d r = 0 := (toK2_eq_zero_iff _).mp hmul.symm
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hs₀d : s₀ 0 ≤ d := deg0_le_totalDegree hs₀
  let t₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - s₀ 0) + Finsupp.single 1 (s₀ 1)
  have hcoeff := congrArg (MvPolynomial.coeff t₀) hsh0
  simp only [liftUTPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
  have hterm : ∀ s ∈ r.support,
      MvPolynomial.coeff t₀ (MvPolynomial.C (r.coeff s) *
        MvPolynomial.X 0 ^ (d - s 0) * MvPolynomial.X 1 ^ (s 1)) =
      if s = s₀ then r.coeff s₀ else 0 := by
    intro s hs
    have hsd : s 0 ≤ d := deg0_le_totalDegree hs
    let idx : Fin 2 →₀ ℕ := Finsupp.single 0 (d - s 0) + Finsupp.single 1 (s 1)
    have hmon : (MvPolynomial.C (r.coeff s) : Poly2) *
        MvPolynomial.X 0 ^ (d - s 0) * MvPolynomial.X 1 ^ (s 1) =
        MvPolynomial.monomial idx (r.coeff s) := by
      rw [MvPolynomial.monomial_eq, mul_assoc]
      congr 1
      have hpr : (idx.prod fun (i : Fin 2) (e : ℕ) => (MvPolynomial.X i : Poly2) ^ e) =
          MvPolynomial.X 0 ^ idx 0 * MvPolynomial.X 1 ^ idx 1 := by
        rw [Finsupp.prod_of_support_subset idx (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_two]
      rw [hpr]
      simp [idx]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hss : s = s₀
    · subst hss
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg, if_neg hss]
      intro heq
      apply hss
      ext i
      fin_cases i
      · have h0 : d - s 0 = d - s₀ 0 := by
          simpa [idx, t₀] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        change s 0 = s₀ 0
        omega
      · have h1 : s 1 = s₀ 1 := by
          simpa [idx, t₀] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        exact h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' r.support s₀, if_pos hs₀] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hs₀) hcoeff

/-- The Euler derivation `D = x ∂/∂x` on `ℂ[x, t]`. -/
noncomputable def eulerPoly : Derivation ℂ Poly2 Poly2 :=
  (MvPolynomial.X (0 : Fin 2) : Poly2) • MvPolynomial.pderiv (R := ℂ) (0 : Fin 2)

/-- Quotient-rule extension of `D = x ∂/∂x` to `K2 = ℂ(x, t)`. -/
noncomputable def eulerFun (g : K2) : K2 :=
  let s := IsLocalization.sec (nonZeroDivisors Poly2) g
  (toK2 (eulerPoly s.1) * toK2 s.2.1 - toK2 s.1 * toK2 (eulerPoly s.2.1)) / (toK2 s.2.1) ^ 2

lemma eulerFun_div (p q : Poly2) (hq : q ≠ 0) :
    eulerFun (toK2 p / toK2 q) =
      (toK2 (eulerPoly p) * toK2 q - toK2 p * toK2 (eulerPoly q)) / (toK2 q) ^ 2 := by
  dsimp [eulerFun]
  set s := IsLocalization.sec (nonZeroDivisors Poly2) (toK2 p / toK2 q)
  have hs2 : s.2.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2.2
  have hts2 : toK2 s.2.1 ≠ 0 := fun h => hs2 ((toK2_eq_zero_iff _).mp h)
  have htq : toK2 q ≠ 0 := fun h => hq ((toK2_eq_zero_iff _).mp h)
  have hsec : toK2 s.1 = (toK2 p / toK2 q) * toK2 s.2.1 :=
    (IsLocalization.sec_spec (nonZeroDivisors Poly2) (toK2 p / toK2 q)).symm
  have hcross : s.1 * q = p * s.2.1 := by
    apply toK2_injective
    simp only [toK2, map_mul] at hsec ⊢
    calc algebraMap Poly2 K2 s.1 * algebraMap Poly2 K2 q
        = (algebraMap Poly2 K2 p / algebraMap Poly2 K2 q) *
            algebraMap Poly2 K2 s.2.1 * algebraMap Poly2 K2 q := by rw [hsec]
      _ = algebraMap Poly2 K2 p * algebraMap Poly2 K2 s.2.1 := by
          have htq' : algebraMap Poly2 K2 q ≠ 0 := htq
          field_simp [htq']
  have hd := congrArg eulerPoly hcross
  simp only [Derivation.leibniz, smul_eq_mul] at hd
  have hdk := congrArg toK2 hd
  simp only [toK2, map_add, map_mul] at hdk
  have hcrossk : toK2 s.1 * toK2 q = toK2 p * toK2 s.2.1 := by
    simpa only [toK2, map_mul] using congrArg toK2 hcross
  rw [div_eq_div_iff (pow_ne_zero 2 hts2) (pow_ne_zero 2 htq)]
  have hdk' : toK2 s.1 * toK2 (eulerPoly q) + toK2 q * toK2 (eulerPoly s.1) =
      toK2 p * toK2 (eulerPoly s.2.1) + toK2 s.2.1 * toK2 (eulerPoly p) := hdk
  linear_combination (toK2 q * toK2 s.2.1) * hdk' -
    (toK2 (eulerPoly q) * toK2 s.2.1 + toK2 q * toK2 (eulerPoly s.2.1)) * hcrossk

lemma quotient_rule_add {K : Type} [Field K] (p₁ q₁ p₂ q₂ dp₁ dq₁ dp₂ dq₂ : K)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ((p₁ * dq₂ + q₂ * dp₁ + (p₂ * dq₁ + q₁ * dp₂)) * (q₁ * q₂) -
      (p₁ * q₂ + p₂ * q₁) * (q₁ * dq₂ + q₂ * dq₁)) / (q₁ * q₂) ^ 2 =
    (dp₁ * q₁ - p₁ * dq₁) / q₁ ^ 2 + (dp₂ * q₂ - p₂ * dq₂) / q₂ ^ 2 := by
  field_simp [hq₁, hq₂]
  ring

lemma quotient_rule_mul {K : Type} [Field K] (p₁ q₁ p₂ q₂ dp₁ dq₁ dp₂ dq₂ : K)
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    ((p₁ * dp₂ + p₂ * dp₁) * (q₁ * q₂) -
      (p₁ * p₂) * (q₁ * dq₂ + q₂ * dq₁)) / (q₁ * q₂) ^ 2 =
    (p₁ / q₁) * ((dp₂ * q₂ - p₂ * dq₂) / q₂ ^ 2) +
    (p₂ / q₂) * ((dp₁ * q₁ - p₁ * dq₁) / q₁ ^ 2) := by
  field_simp [hq₁, hq₂]
  ring

noncomputable def eulerDeriv : Derivation ℂ K2 K2 where
  toFun := eulerFun
  map_add' g₁ g₂ := by
    obtain ⟨⟨p₁, ⟨q₁, hq₁⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g₁
    obtain ⟨⟨p₂, ⟨q₂, hq₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g₂
    have hq₁0 : q₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₁
    have hq₂0 : q₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₂
    have ht₁ : toK2 q₁ ≠ 0 := fun h => hq₁0 ((toK2_eq_zero_iff _).mp h)
    have ht₂ : toK2 q₂ ≠ 0 := fun h => hq₂0 ((toK2_eq_zero_iff _).mp h)
    simp only [IsFractionRing.mk'_eq_div]
    change eulerFun (toK2 p₁ / toK2 q₁ + toK2 p₂ / toK2 q₂) =
      eulerFun (toK2 p₁ / toK2 q₁) + eulerFun (toK2 p₂ / toK2 q₂)
    have hsum : toK2 p₁ / toK2 q₁ + toK2 p₂ / toK2 q₂ =
        toK2 (p₁ * q₂ + p₂ * q₁) / toK2 (q₁ * q₂) := by
      rw [div_add_div _ _ ht₁ ht₂]
      simp only [toK2, map_add, map_mul]
      ring
    rw [hsum, eulerFun_div _ _ (mul_ne_zero hq₁0 hq₂0),
      eulerFun_div _ _ hq₁0, eulerFun_div _ _ hq₂0]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, toK2, map_mul]
    exact quotient_rule_add _ _ _ _ _ _ _ _ ht₁ ht₂
  map_smul' c g := by
    obtain ⟨⟨p, ⟨q, hq⟩⟩, hg⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g
    dsimp only at hg
    subst hg
    have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
    have hsc : c • IsLocalization.mk' K2 p ⟨q, hq⟩ =
        toK2 (MvPolynomial.C c * p) / toK2 q := by
      rw [IsFractionRing.mk'_eq_div, Algebra.smul_def, mul_div_assoc',
        IsScalarTower.algebraMap_apply ℂ Poly2 K2 c]
      change (toK2 (MvPolynomial.C c) * toK2 p) / toK2 q = _
      have hm : toK2 (MvPolynomial.C c * p) = toK2 (MvPolynomial.C c) * toK2 p :=
        map_mul (algebraMap Poly2 K2) _ _
      rw [hm]
    have hsc2 : c • eulerFun (toK2 p / toK2 q) =
        toK2 (MvPolynomial.C c) * eulerFun (toK2 p / toK2 q) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ Poly2 K2 c]; rfl
    change eulerFun (c • IsLocalization.mk' K2 p ⟨q, hq⟩) =
      c • eulerFun (IsLocalization.mk' K2 p ⟨q, hq⟩)
    rw [hsc, IsFractionRing.mk'_eq_div]
    change eulerFun (toK2 (MvPolynomial.C c * p) / toK2 q) =
      c • eulerFun (toK2 p / toK2 q)
    rw [hsc2, eulerFun_div _ _ hq0, eulerFun_div _ _ hq0]
    have hcp : eulerPoly (MvPolynomial.C c * p) = MvPolynomial.C c * eulerPoly p := by simp
    rw [hcp]
    simp only [toK2, map_mul, mul_sub, mul_div_assoc', mul_assoc]
  map_one_eq_zero' := by
    change eulerFun 1 = 0
    have h1 : (1 : K2) = toK2 1 / toK2 1 := by simp [toK2]
    rw [h1, eulerFun_div 1 1 one_ne_zero, Derivation.map_one_eq_zero]
    simp [toK2]
  leibniz' g₁ g₂ := by
    obtain ⟨⟨p₁, ⟨q₁, hq₁⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g₁
    obtain ⟨⟨p₂, ⟨q₂, hq₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g₂
    have hq₁0 : q₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₁
    have hq₂0 : q₂ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq₂
    have ht₁ : toK2 q₁ ≠ 0 := fun h => hq₁0 ((toK2_eq_zero_iff _).mp h)
    have ht₂ : toK2 q₂ ≠ 0 := fun h => hq₂0 ((toK2_eq_zero_iff _).mp h)
    simp only [IsFractionRing.mk'_eq_div, smul_eq_mul]
    change eulerFun ((toK2 p₁ / toK2 q₁) * (toK2 p₂ / toK2 q₂)) =
      (toK2 p₁ / toK2 q₁) * eulerFun (toK2 p₂ / toK2 q₂) +
      (toK2 p₂ / toK2 q₂) * eulerFun (toK2 p₁ / toK2 q₁)
    have hprod : (toK2 p₁ / toK2 q₁) * (toK2 p₂ / toK2 q₂) =
        toK2 (p₁ * p₂) / toK2 (q₁ * q₂) := by
      simp only [toK2, map_mul, div_mul_div_comm]
    rw [hprod, eulerFun_div _ _ (mul_ne_zero hq₁0 hq₂0),
      eulerFun_div _ _ hq₁0, eulerFun_div _ _ hq₂0]
    simp only [Derivation.leibniz, smul_eq_mul, toK2, map_add, map_mul]
    exact quotient_rule_mul _ _ _ _ _ _ _ _ ht₁ ht₂

lemma eulerDeriv_toK2 (p : Poly2) :
    eulerDeriv (toK2 p) = toK2 (eulerPoly p) := by
  have hp : toK2 p = toK2 p / toK2 1 := by simp [toK2]
  conv_lhs => rw [hp]
  change eulerFun (toK2 p / toK2 1) = toK2 (eulerPoly p)
  rw [eulerFun_div p 1 one_ne_zero, Derivation.map_one_eq_zero]
  simp [toK2]

lemma eulerDeriv_xK : eulerDeriv xK = xK := by
  change eulerDeriv (toK2 (MvPolynomial.X 0)) = toK2 (MvPolynomial.X 0)
  rw [eulerDeriv_toK2]
  simp [eulerPoly]

lemma eulerDeriv_tK : eulerDeriv tK = 0 := by
  change eulerDeriv (toK2 (MvPolynomial.X 1)) = 0
  rw [eulerDeriv_toK2]
  simp [eulerPoly, toK2]

lemma eulerDeriv_utToK (p : Poly2) :
    eulerDeriv (utToK p) = -utToK (eulerPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : utToK (MvPolynomial.C c) = algebraMap ℂ K2 c := MvPolynomial.aeval_C _ c
    rw [hc, eulerDeriv.map_algebraMap, show MvPolynomial.C c = algebraMap ℂ Poly2 c from rfl,
      eulerPoly.map_algebraMap, map_zero, neg_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add, neg_add]
  | mul_X p i ih =>
    have hl1 : eulerDeriv (utToK p * utToK (MvPolynomial.X i)) =
        utToK p * eulerDeriv (utToK (MvPolynomial.X i)) +
        utToK (MvPolynomial.X i) * eulerDeriv (utToK p) := by
      simp [smul_eq_mul]
    have hl2 : eulerPoly (p * MvPolynomial.X i) =
        p * eulerPoly (MvPolynomial.X i) + MvPolynomial.X i * eulerPoly p := by
      simp [smul_eq_mul]
    rw [map_mul, hl1, ih, hl2, map_add, map_mul, map_mul]
    fin_cases i
    · change utToK p * eulerDeriv (utToK (MvPolynomial.X 0)) +
          utToK (MvPolynomial.X 0) * -utToK (eulerPoly p) =
        -(utToK p * utToK (eulerPoly (MvPolynomial.X 0)) +
          utToK (MvPolynomial.X 0) * utToK (eulerPoly p))
      have h0 : utToK (MvPolynomial.X 0) = xK⁻¹ := by simp [utToK]
      have hd0 : eulerDeriv xK⁻¹ = -xK⁻¹ := by
        have h1 : eulerDeriv (xK * xK⁻¹) = 0 := by
          rw [mul_inv_cancel₀ xK_ne_zero, Derivation.map_one_eq_zero]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eulerDeriv_xK] at h1
        have h2 : xK * (eulerDeriv xK⁻¹ + xK⁻¹) = 0 := by linear_combination h1
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h2).resolve_left xK_ne_zero)
      have he0 : eulerPoly (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [eulerPoly]
      rw [h0, hd0, he0, h0]
      ring
    · change utToK p * eulerDeriv (utToK (MvPolynomial.X 1)) +
          utToK (MvPolynomial.X 1) * -utToK (eulerPoly p) =
        -(utToK p * utToK (eulerPoly (MvPolynomial.X 1)) +
          utToK (MvPolynomial.X 1) * utToK (eulerPoly p))
      have h1 : utToK (MvPolynomial.X 1) = tK := by simp [utToK]; rfl
      have he1 : eulerPoly (MvPolynomial.X 1) = 0 := by simp [eulerPoly]
      rw [h1, eulerDeriv_tK, he1, map_zero]
      ring

/-- Point evaluation at `(c, 0) ∈ ℂ²`. -/
noncomputable def evalAt (c : ℂ) (p : Poly2) : ℂ :=
  MvPolynomial.eval (Fin.cases c (fun _ => (0 : ℂ))) p

/-- No rational function `g₀ ∈ ℂ(x, t)` is regular at `(c, 0)` for all `c ∈ ℂ`, vanishes at
`(0, 0)`, and has `g₀ - 1 ∈ u · ℂ[u, t]_{(u, t)}` where `u = x⁻¹`. -/
theorem no_rational_euler_split (g₀ : K2)
    (hreg : ∀ c : ℂ, ∃ A B : Poly2, evalAt c B ≠ 0 ∧ g₀ = toK2 A / toK2 B)
    (hzero : ∃ A₀ B₀ : Poly2, evalAt 0 B₀ ≠ 0 ∧
      g₀ = toK2 (MvPolynomial.X 0 * A₀) / toK2 B₀)
    (hinf : ∃ A₁ B₁ : Poly2, evalAt 0 B₁ ≠ 0 ∧
      g₀ - 1 = utToK (MvPolynomial.X 0 * A₁) / utToK B₁) :
    False := by
  obtain ⟨⟨P', ⟨Q', hQ'⟩⟩, hg₀⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) g₀
  dsimp only at hg₀
  subst hg₀
  have hQ'0 : Q' ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ'
  have hex_red : ∀ (n : ℕ) (a b : Poly2), b ≠ 0 →
      (UniqueFactorizationMonoid.factors b).card ≤ n →
      ∃ P Q d : Poly2, a = d * P ∧ b = d * Q ∧ IsRelPrime P Q := by
    intro n
    induction n with
    | zero =>
      intro a b hb hcard
      refine ⟨a, b, 1, (one_mul a).symm, (one_mul b).symm, fun w _ hwb => ?_⟩
      by_contra hnu
      obtain ⟨q, hq_irr, hqw⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun h0 => hb (zero_dvd_iff.mp (h0 ▸ hwb)))
      have hmem : ∃ q' ∈ UniqueFactorizationMonoid.factors b, Associated q q' :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd hb hq_irr (dvd_trans hqw hwb)
      obtain ⟨q', hq', _⟩ := hmem
      have hpos : 0 < (UniqueFactorizationMonoid.factors b).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨q', hq'⟩
      omega
    | succ k ih =>
      intro a b hb hcard
      by_cases hrel : IsRelPrime a b
      · exact ⟨a, b, 1, (one_mul a).symm, (one_mul b).symm, hrel⟩
      · simp only [IsRelPrime, not_forall] at hrel
        obtain ⟨w, hwa, hwb, hnu⟩ := hrel
        obtain ⟨a₁, rfl⟩ := hwa
        obtain ⟨b₁, rfl⟩ := hwb
        have hw0 : w ≠ 0 := fun h => hb (by simp [h])
        have hb₁0 : b₁ ≠ 0 := fun h => hb (by simp [h])
        have hfac : (UniqueFactorizationMonoid.factors (w * b₁)).card =
            (UniqueFactorizationMonoid.factors w).card +
            (UniqueFactorizationMonoid.factors b₁).card := by
          rw [← Multiset.card_add]
          exact Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hw0 hb₁0)
        obtain ⟨q, hq_irr, hqw⟩ := WfDvdMonoid.exists_irreducible_factor hnu hw0
        obtain ⟨q', hq', _⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw0 hq_irr hqw
        have hw_pos : 0 < (UniqueFactorizationMonoid.factors w).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨q', hq'⟩
        obtain ⟨P, Q, d, ha₁, hb₁, hcop⟩ := ih a₁ b₁ hb₁0 (by omega)
        exact ⟨P, Q, w * d, by rw [ha₁, mul_assoc], by rw [hb₁, mul_assoc], hcop⟩
  obtain ⟨P, Q, d, hP, hQ, hcop⟩ := hex_red _ P' Q' hQ'0 le_rfl
  have hd0 : d ≠ 0 := fun h => hQ'0 (by rw [hQ, h, zero_mul])
  have hQ0 : Q ≠ 0 := fun h => hQ'0 (by rw [hQ, h, mul_zero])
  have hg : IsLocalization.mk' K2 P' ⟨Q', hQ'⟩ = toK2 P / toK2 Q := by
    rw [IsFractionRing.mk'_eq_div]
    change toK2 P' / toK2 Q' = toK2 P / toK2 Q
    rw [hP, hQ]
    have htd : algebraMap Poly2 K2 d ≠ 0 := fun h => hd0 ((toK2_eq_zero_iff _).mp h)
    simp only [toK2, map_mul]
    exact mul_div_mul_left _ _ htd
  have hQeval : ∀ c : ℂ, evalAt c Q ≠ 0 := by
    intro c
    obtain ⟨A, B, hBc, hAB⟩ := hreg c
    rw [hg] at hAB
    have hB0 : B ≠ 0 := fun h => hBc (by simp [h, evalAt])
    have htQ : toK2 Q ≠ 0 := fun h => hQ0 ((toK2_eq_zero_iff _).mp h)
    have htB : toK2 B ≠ 0 := fun h => hB0 ((toK2_eq_zero_iff _).mp h)
    have hmul : P * B = A * Q := by
      apply toK2_injective
      simp only [toK2, map_mul]
      exact (div_eq_div_iff htQ htB).mp hAB
    have hdvd : Q ∣ B := hcop.symm.dvd_of_dvd_mul_left ⟨A, by rw [mul_comm Q A, ← hmul, mul_comm]⟩
    obtain ⟨R, rfl⟩ := hdvd
    intro hQc
    apply hBc
    rw [evalAt, map_mul]
    exact mul_eq_zero_of_left hQc _
  let slice : Poly2 →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ => (0 : Polynomial ℂ)))
  have hslice_eval : ∀ (F : Poly2) (c : ℂ), (slice F).eval c = evalAt c F := by
    intro F c
    induction F using MvPolynomial.induction_on with
    | C a => simp [slice, evalAt]
    | add f₁ f₂ h₁ h₂ => simp [map_add, evalAt, h₁, h₂]
    | mul_X f i ih =>
      have hmul_ev : evalAt c (f * MvPolynomial.X i) =
          evalAt c f * evalAt c (MvPolynomial.X i) := map_mul _ _ _
      rw [map_mul, Polynomial.eval_mul, ih, hmul_ev]
      congr 1
      fin_cases i
      · simp [slice, evalAt]
      · have h1eq : (1 : Fin 2) = Fin.succ 0 := rfl
        have h1s : (slice (MvPolynomial.X 1)).eval c = 0 := by
          simp only [slice, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
            h1eq, Fin.cases_succ, Polynomial.eval_zero]
        have h1e : evalAt c (MvPolynomial.X 1) = 0 := by
          simp only [evalAt, MvPolynomial.eval_X, h1eq, Fin.cases_succ]
        exact h1s.trans h1e.symm
  have hq_deg : (slice Q).natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : (slice Q).degree ≠ 0 := fun h0 =>
      hpos (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (slice Q) hdeg_ne
    exact hQeval c ((hslice_eval Q c).symm.trans hc)
  let q₀ : ℂ := (slice Q).coeff 0
  have hq_eq : slice Q = Polynomial.C q₀ := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq₀ : q₀ ≠ 0 := by
    have := hQeval 0
    rw [← hslice_eval Q 0, hq_eq, Polynomial.eval_C] at this
    exact this
  have hP0 : evalAt 0 P = 0 := by
    obtain ⟨A₀, B₀, hB₀, h0⟩ := hzero
    rw [hg] at h0
    have hB₀0 : B₀ ≠ 0 := fun h => hB₀ (by simp [h, evalAt])
    have htQ : toK2 Q ≠ 0 := fun h => hQ0 ((toK2_eq_zero_iff _).mp h)
    have htB : toK2 B₀ ≠ 0 := fun h => hB₀0 ((toK2_eq_zero_iff _).mp h)
    have hmul : P * B₀ = MvPolynomial.X 0 * A₀ * Q :=
      toK2_injective (by simpa only [toK2, map_mul] using (div_eq_div_iff htQ htB).mp h0)
    have hev := congrArg (evalAt 0) hmul
    simp only [evalAt, map_mul, MvPolynomial.eval_X, Fin.cases_zero, zero_mul] at hev
    exact (mul_eq_zero.mp hev).resolve_right hB₀
  let p : Polynomial ℂ := Polynomial.C q₀⁻¹ * slice P
  have hp0 : p.eval 0 = 0 := by
    simp [p, hslice_eval, hP0]
  obtain ⟨A₁, B₁, hB₁, h1⟩ := hinf
  rw [hg] at h1
  have hB₁0 : B₁ ≠ 0 := fun h => hB₁ (by simp [h, evalAt])
  have htQ : toK2 Q ≠ 0 := fun h => hQ0 ((toK2_eq_zero_iff _).mp h)
  have huB : utToK B₁ ≠ 0 := fun h => hB₁0 (utToK_injective (h.trans (map_zero _).symm))
  have hrelK : (toK2 P - toK2 Q) * utToK B₁ = toK2 Q * utToK (MvPolynomial.X 0 * A₁) := by
    have h1' : (toK2 P - toK2 Q) / toK2 Q = utToK (MvPolynomial.X 0 * A₁) / utToK B₁ := by
      rwa [sub_div, div_self htQ]
    rw [mul_comm (toK2 Q)]
    exact (div_eq_div_iff htQ huB).mp h1'
  let N : ℕ := max B₁.totalDegree (MvPolynomial.X 0 * A₁).totalDegree
  have hlift_eval : ∀ (R : Poly2), R.totalDegree ≤ N → ∀ (u : ℂ), u ≠ 0 →
      evalAt u⁻¹ (liftUTPoly N R) = (u⁻¹) ^ N * evalAt u R := by
    intro R hRN u hu
    classical
    conv_rhs => rw [R.as_sum]
    simp only [liftUTPoly, evalAt, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : s 0 ≤ N := le_trans (deg0_le_totalDegree hs) hRN
    rw [monomial_fin2_map (MvPolynomial.eval (Fin.cases u (fun _ => (0 : ℂ)))) R s,
      map_mul, map_mul, map_pow, map_pow]
    have h1eq : (1 : Fin 2) = Fin.succ 0 := rfl
    simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, h1eq, Fin.cases_zero, Fin.cases_succ]
    have hup : (u⁻¹) ^ (N - s 0) = (u⁻¹) ^ N * u ^ s 0 := by
      have hsp : (u⁻¹) ^ N = (u⁻¹) ^ (N - s 0) * (u⁻¹) ^ s 0 := by
        rw [← pow_add, Nat.sub_add_cancel hs0]
      rw [hsp, mul_assoc, ← mul_pow, inv_mul_cancel₀ hu, one_pow, mul_one]
    rw [hup]
    ring
  have hpoly : (P - Q) * liftUTPoly N B₁ = Q * liftUTPoly N (MvPolynomial.X 0 * A₁) := by
    apply toK2_injective
    simp only [toK2, map_mul, map_sub]
    change (toK2 P - toK2 Q) * toK2 (liftUTPoly N B₁) =
      toK2 Q * toK2 (liftUTPoly N (MvPolynomial.X 0 * A₁))
    rw [← liftUTPoly_toK2 N B₁ (le_max_left _ _),
      ← liftUTPoly_toK2 N _ (le_max_right _ _)]
    linear_combination (xK ^ N) * hrelK
  have hpoint : ∀ u : ℂ, u ≠ 0 →
      (slice B₁).eval u * (p.eval u⁻¹ - 1) = u * (slice A₁).eval u := by
    intro u hu
    have hev := congrArg (evalAt u⁻¹) hpoly
    simp only [evalAt, map_mul, map_sub] at hev
    change (evalAt u⁻¹ P - evalAt u⁻¹ Q) * evalAt u⁻¹ (liftUTPoly N B₁) =
      evalAt u⁻¹ Q * evalAt u⁻¹ (liftUTPoly N (MvPolynomial.X 0 * A₁)) at hev
    rw [hlift_eval B₁ (le_max_left _ _) u hu,
      hlift_eval _ (le_max_right _ _) u hu] at hev
    have hQu : evalAt u⁻¹ Q = q₀ := by
      rw [← hslice_eval Q u⁻¹, hq_eq, Polynomial.eval_C]
    have hPu : evalAt u⁻¹ P = q₀ * p.eval u⁻¹ := by
      simp [p, hslice_eval, ← mul_assoc, mul_inv_cancel₀ hq₀]
    have hXA : evalAt u (MvPolynomial.X 0 * A₁) = u * (slice A₁).eval u := by
      rw [hslice_eval]; simp [evalAt]
    rw [hQu, hPu, hXA, ← hslice_eval B₁ u] at hev
    have hfac : (q₀ * (u⁻¹) ^ N) *
        ((slice B₁).eval u * (p.eval u⁻¹ - 1) - u * (slice A₁).eval u) = 0 := by
      linear_combination hev
    have hnz : q₀ * (u⁻¹) ^ N ≠ 0 := mul_ne_zero hq₀ (pow_ne_zero _ (inv_ne_zero hu))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hnz)
  let deg : ℕ := p.natDegree
  let revP : Polynomial ℂ :=
    Finset.sum (Finset.range (deg + 1)) fun k =>
      Polynomial.C (p.coeff k) * Polynomial.X ^ (deg - k)
  have hrev : ∀ u : ℂ, u ≠ 0 → u ^ deg * p.eval u⁻¹ = revP.eval u := by
    intro u hu
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    simp only [revP, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hup : u ^ deg * (u⁻¹) ^ k = u ^ (deg - k) := by
      have hsp : u ^ deg = u ^ (deg - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [hsp, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
    calc u ^ deg * (p.coeff k * (u⁻¹) ^ k)
        = p.coeff k * (u ^ deg * (u⁻¹) ^ k) := by ring
      _ = p.coeff k * u ^ (deg - k) := by rw [hup]
  let bigF : Polynomial ℂ :=
    slice B₁ * (revP - Polynomial.X ^ deg) - Polynomial.X ^ (deg + 1) * slice A₁
  have hbigF_roots : ∀ n : ℕ, bigF.eval ((n : ℂ) + 1) = 0 := by
    intro n
    set u : ℂ := (n : ℂ) + 1
    have hu : u ≠ 0 := Nat.cast_add_one_ne_zero n
    have hcalc : (slice B₁).eval u * (revP.eval u - u ^ deg) =
        u ^ (deg + 1) * (slice A₁).eval u := by
      rw [← hrev u hu]
      calc (slice B₁).eval u * (u ^ deg * p.eval u⁻¹ - u ^ deg)
          = u ^ deg * ((slice B₁).eval u * (p.eval u⁻¹ - 1)) := by ring
        _ = u ^ deg * (u * (slice A₁).eval u) := by rw [hpoint u hu]
        _ = u ^ (deg + 1) * (slice A₁).eval u := by rw [pow_succ]; ring
    simp only [bigF, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hcalc
  have hbigF_zero : bigF = 0 := by
    by_contra hne
    have hfin : (bigF.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf_set : (Set.range (fun n : ℕ => ((n : ℂ) + 1))).Infinite :=
      Set.infinite_range_of_injective fun m n hmn =>
        Nat.cast_injective (add_right_cancel hmn)
    refine hinf_set (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hbigF_roots n))
  have hev0 := congrArg (Polynomial.eval 0) hbigF_zero
  simp only [bigF, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (Nat.succ_ne_zero deg), zero_mul, sub_zero,
    Polynomial.eval_zero] at hev0
  have hb₁0 : (slice B₁).eval 0 ≠ 0 := by rwa [hslice_eval]
  have hrev0 : revP.eval 0 = (0 : ℂ) ^ deg :=
    sub_eq_zero.mp ((mul_eq_zero.mp hev0).resolve_left hb₁0)
  have hrev0_coeff : revP.eval 0 = p.coeff deg := by
    simp only [revP, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hterm : ∀ k ∈ Finset.range (deg + 1),
        p.coeff k * (0 : ℂ) ^ (deg - k) = if k = deg then p.coeff deg else 0 := by
      intro k hk
      have hkd : k ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hke : k = deg
      · subst hke; simp
      · rw [if_neg hke, zero_pow (by omega), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  rw [hrev0_coeff] at hrev0
  rcases Nat.eq_zero_or_pos deg with hd_zero | hd_pos
  · have hc0 : p.coeff 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero] at hp0
    rw [hd_zero, hc0, pow_zero] at hrev0
    exact zero_ne_one hrev0
  · rw [zero_pow (Nat.pos_iff_ne_zero.mp hd_pos)] at hrev0
    have hp_zero : p = 0 := Polynomial.leadingCoeff_eq_zero.mp hrev0
    have : deg = 0 := by simp [deg, hp_zero]
    omega

/-! ### Section 3: The Hirzebruch surface `𝔽₁` as a cubic scroll in `ℙ⁴_ℂ` -/

noncomputable abbrev P4 : Type := MvPolynomial (Fin 4) ℂ

def p4W : Fin 4 → ℕ := ![1, 2, 1, 1]

noncomputable def scrollGen : Fin 5 → P4 :=
  ![MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3,
    MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2,
    MvPolynomial.X 1 * MvPolynomial.X 2,
    MvPolynomial.X 1 * MvPolynomial.X 3]

lemma scrollGen_wHomog (i : Fin 5) :
    MvPolynomial.IsWeightedHomogeneous p4W (scrollGen i) 3 := by
  have h0 : MvPolynomial.IsWeightedHomogeneous p4W (MvPolynomial.X 0 : P4) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p4W 0
  have h1 : MvPolynomial.IsWeightedHomogeneous p4W (MvPolynomial.X 1 : P4) 2 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p4W 1
  have h2 : MvPolynomial.IsWeightedHomogeneous p4W (MvPolynomial.X 2 : P4) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p4W 2
  have h3 : MvPolynomial.IsWeightedHomogeneous p4W (MvPolynomial.X 3 : P4) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p4W 3
  fin_cases i
  · change MvPolynomial.IsWeightedHomogeneous p4W
      (MvPolynomial.X 0 * (MvPolynomial.X 2 ^ 2)) (1 + (1 + 1))
    rw [sq]; exact h0.mul (h2.mul h2)
  · change MvPolynomial.IsWeightedHomogeneous p4W
      (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3) ((1 + 1) + 1)
    exact (h0.mul h2).mul h3
  · change MvPolynomial.IsWeightedHomogeneous p4W
      (MvPolynomial.X 0 * (MvPolynomial.X 3 ^ 2)) (1 + (1 + 1))
    rw [sq]; exact h0.mul (h3.mul h3)
  · change MvPolynomial.IsWeightedHomogeneous p4W
      (MvPolynomial.X 1 * MvPolynomial.X 2) (2 + 1)
    exact h1.mul h2
  · change MvPolynomial.IsWeightedHomogeneous p4W
      (MvPolynomial.X 1 * MvPolynomial.X 3) (2 + 1)
    exact h1.mul h3

noncomputable abbrev RScroll : Type :=
  (MvPolynomial.aeval (R := ℂ) scrollGen).range

noncomputable abbrev scrollGrading : ℕ → Submodule ℂ RScroll :=
  rangeGrading p4W scrollGen 3

noncomputable instance instScrollGradedAlgebra : GradedAlgebra scrollGrading :=
  rangeGradedAlgebra (by norm_num : 0 < 3) scrollGen_wHomog

noncomputable def tS (i : Fin 5) : RScroll :=
  ⟨scrollGen i, ⟨MvPolynomial.X i, by simp⟩⟩

lemma tS_mem (i : Fin 5) : tS i ∈ scrollGrading 1 := by
  change MvPolynomial.IsWeightedHomogeneous p4W (scrollGen i) (3 * 1)
  simpa using scrollGen_wHomog i

lemma tS_ne_zero (i : Fin 5) : tS i ≠ 0 := by
  intro h
  have hv : MvPolynomial.eval (fun _ => (1 : ℂ)) (tS i).val = 0 := by
    rw [h]; exact map_zero _
  have h1 : MvPolynomial.eval (fun _ => (1 : ℂ)) (scrollGen i) = 1 := by
    fin_cases i <;> simp [scrollGen]
  exact one_ne_zero (h1.symm.trans hv)

lemma tS_rel_02 : tS 0 * tS 2 = tS 1 ^ 2 := by
  apply Subtype.ext; change scrollGen 0 * scrollGen 2 = scrollGen 1 ^ 2
  simp only [scrollGen, Matrix.cons_val]; ring

lemma tS_rel_04 : tS 0 * tS 4 = tS 1 * tS 3 := by
  apply Subtype.ext; change scrollGen 0 * scrollGen 4 = scrollGen 1 * scrollGen 3
  simp only [scrollGen, Matrix.cons_val]; ring

lemma tS_rel_14 : tS 1 * tS 4 = tS 2 * tS 3 := by
  apply Subtype.ext; change scrollGen 1 * scrollGen 4 = scrollGen 2 * scrollGen 3
  simp only [scrollGen, Matrix.cons_val]; ring

noncomputable abbrev F1 : Scheme.{0} := Proj scrollGrading

noncomputable def scrollQuotHom : projGrading 4 →+*ᵍ scrollGrading :=
  rangeQuotHom (by norm_num : 0 < 3) scrollGen_wHomog

lemma scrollQuotHom_surj :
    ∀ n : ℕ, ∀ b ∈ scrollGrading n, ∃ a ∈ projGrading 4 n, scrollQuotHom a = b :=
  rangeQuotHom_graded_surj (by norm_num : 0 < 3) scrollGen_wHomog

noncomputable def ιF1 : F1 ⟶ projectiveSpace 4 :=
  Proj.map scrollQuotHom (irrelevant_le_of_graded_surj scrollQuotHom scrollQuotHom_surj)

lemma closedImm_ιF1 : IsClosedImmersion ιF1 :=
  isClosedImmersion_projMap scrollQuotHom scrollQuotHom_surj

noncomputable def πF1 : F1 ⟶ baseC :=
  ιF1 ≫ projectiveSpaceToC 4

/-- Helper: if all generators `⟨g i, _⟩` lie in a homogeneous ideal `I`, then `irrelevant ≤ I`. -/
lemma irrelevant_le_of_gens_mem {N M : ℕ} {w : Fin M → ℕ}
    {g : Fin (N + 1) → MvPolynomial (Fin M) ℂ} {k : ℕ} (hk : 0 < k)
    (hg : ∀ i : Fin (N + 1), MvPolynomial.IsWeightedHomogeneous w (g i) k)
    (instGA : GradedAlgebra (rangeGrading w g k))
    (I : HomogeneousIdeal (rangeGrading w g k))
    (hgen : ∀ i : Fin (N + 1),
      (⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ : (MvPolynomial.aeval (R := ℂ) g).range) ∈ I) :
    HomogeneousIdeal.irrelevant (rangeGrading w g k) ≤ I := by
  let _ := instGA
  let ℬ := rangeGrading w g k
  intro b hb
  have hb0 : (DirectSum.decompose ℬ b 0 : (MvPolynomial.aeval (R := ℂ) g).range) = 0 := hb
  classical
  let supp := (DirectSum.decompose ℬ b).support
  have hsum : b = ∑ n ∈ supp, (DirectSum.decompose ℬ b n : _) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℬ b]
  rw [hsum]
  refine Ideal.sum_mem I.toIdeal fun n _ => ?_
  by_cases hn0 : n = 0
  · subst hn0; rw [hb0]; exact Ideal.zero_mem _
  · obtain ⟨f, hf, hfb⟩ := rangeQuotHom_graded_surj hk hg n
      (DirectSum.decompose ℬ b n).1 (DirectSum.decompose ℬ b n).2
    rw [← hfb]
    have hsum_f : f = ∑ u ∈ f.support, MvPolynomial.monomial u (f.coeff u) := f.as_sum
    rw [hsum_f, map_sum]
    refine Ideal.sum_mem I.toIdeal fun u hu => ?_
    have hud : (Finsupp.weight 1) u = n := hf (MvPolynomial.mem_support_iff.mp hu)
    obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), 0 < u i := by
      by_contra hall
      push Not at hall
      have h0 : (Finsupp.weight 1) u = 0 := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_eq_zero fun j _ => by simp [Nat.eq_zero_of_le_zero (hall j)]
      exact hn0 (hud.symm.trans h0)
    have hfac' : MvPolynomial.monomial u (f.coeff u) =
        MvPolynomial.X i * MvPolynomial.monomial (u - Finsupp.single i 1) (f.coeff u) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hi)]
    have hx_eq : (MvPolynomial.aeval (R := ℂ) g).rangeRestrict (MvPolynomial.X i) =
        ⟨g i, ⟨MvPolynomial.X i, by simp⟩⟩ := Subtype.ext (MvPolynomial.aeval_X g i)
    rw [hfac', map_mul, hx_eq]
    exact Ideal.mul_mem_right _ I.toIdeal (hgen i)

/-- The four chart denominators `t₃, t₄, t₀, t₂` covering `𝔽₁`. -/
noncomputable def chartDen : Fin 4 → RScroll :=
  ![tS 3, tS 4, tS 0, tS 2]

lemma chartDen_mem (k : Fin 4) : chartDen k ∈ scrollGrading 1 := by
  fin_cases k <;> exact tS_mem _

lemma chartDen_ne_zero (k : Fin 4) : chartDen k ≠ 0 := by
  fin_cases k <;> exact tS_ne_zero _

noncomputable def chartU (k : Fin 4) : F1.Opens :=
  Proj.basicOpen scrollGrading (chartDen k)

lemma chartU_isAffine (k : Fin 4) : IsAffineOpen (chartU k) :=
  Proj.isAffineOpen_basicOpen scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one

lemma chartU_covers (x : F1) : ∃ k : Fin 4, x ∈ chartU k := by
  by_contra hall
  push Not at hall
  have hmem : ∀ k : Fin 4, chartDen k ∈ x.asHomogeneousIdeal := fun k => by
    have hk := hall k
    change chartDen k ∉ x.asHomogeneousIdeal → False at hk
    by_contra h; exact hk h
  have ht1 : tS 1 ∈ x.asHomogeneousIdeal := by
    have hsq : tS 1 ^ 2 ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [← tS_rel_02]; exact Ideal.mul_mem_right _ _ (hmem 2)
    exact x.isPrime.mem_of_pow_mem 2 hsq
  refine x.not_irrelevant_le
    (irrelevant_le_of_gens_mem (by norm_num : 0 < 3) scrollGen_wHomog instScrollGradedAlgebra
      x.asHomogeneousIdeal ?_)
  intro i
  fin_cases i
  · exact hmem 2
  · exact ht1
  · exact hmem 3
  · exact hmem 0
  · exact hmem 1

lemma chartU_iSup : (⨆ k : Fin 4, chartU k) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk⟩ := chartU_covers x
  exact Opens.mem_iSup.mpr ⟨k, hk⟩

/-- General algebraic helper: in `Away 𝒜 s`, `eval₂Hom cHom ![a₀/s, a₁/s]` maps `X j` to `aⱼ/s`. -/
noncomputable def chartCoords (k : Fin 4) :
    Fin 2 → HomogeneousLocalization.Away scrollGrading (chartDen k) :=
  match k with
  | 0 => ![mkAway scrollGrading (chartDen_mem 0) 1 (tS 0) (tS_mem 0),
           mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4)]
  | 1 => ![mkAway scrollGrading (chartDen_mem 1) 1 (tS 3) (tS_mem 3),
           mkAway scrollGrading (chartDen_mem 1) 1 (tS 2) (tS_mem 2)]
  | 2 => ![mkAway scrollGrading (chartDen_mem 2) 1 (tS 3) (tS_mem 3),
           mkAway scrollGrading (chartDen_mem 2) 1 (tS 1) (tS_mem 1)]
  | 3 => ![mkAway scrollGrading (chartDen_mem 3) 1 (tS 4) (tS_mem 4),
           mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1)]

lemma mkAway_ratio_mul {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜]
    {s a b c : A} (hs : s ∈ 𝒜 1) (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 1)
    (heq : a * b = c * s) :
    mkAway 𝒜 hs 1 a ha * mkAway 𝒜 hs 1 b hb = mkAway 𝒜 hs 1 c hc := by
  rw [← mkAway_mul 𝒜 hs ha hb, ← mkAway_cancel 𝒜 hs hc]
  exact mkAway_congr 𝒜 hs rfl heq _ _

lemma mkAway_self {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜] {s : A} (hs : s ∈ 𝒜 1) :
    mkAway 𝒜 hs 1 s hs = 1 := by
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  rw [← mkAway_one 𝒜 hs h1, ← mkAway_cancel 𝒜 hs h1]
  exact mkAway_congr 𝒜 hs rfl (one_mul s).symm _ _

noncomputable def chartRingEquiv :
    ∀ k : Fin 4, Poly2 ≃+* HomogeneousLocalization.Away scrollGrading (chartDen k)
  | 0 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (chartDen 0))).comp (algebraMap ℂ (scrollGrading 0))
    have h01 : mkAway scrollGrading (chartDen_mem 0) 1 (tS 0) (tS_mem 0) *
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4) =
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 1) (tS_mem 1) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 0) (tS_mem 0) (tS_mem 4) (tS_mem 1) tS_rel_04
    have h11 : mkAway scrollGrading (chartDen_mem 0) 1 (tS 1) (tS_mem 1) *
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4) =
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 2) (tS_mem 2) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 0) (tS_mem 1) (tS_mem 4) (tS_mem 2) tS_rel_14
    refine awayRingEquiv (by norm_num : 0 < 3) scrollGen_wHomog instScrollGradedAlgebra
      (chartDen 0) (chartDen_mem 0) (chartCoords 0) ?_ ![MvPolynomial.X 0, 1, 1, MvPolynomial.X 1]
      ?_ ?_
    · intro i; fin_cases i
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH (chartCoords 0) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 0) _ = _
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          exact h01.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2, by
          change MvPolynomial.eval₂Hom cH (chartCoords 0) _ = _
          rw [sq, ← mul_assoc, map_mul, map_mul, MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_X']
          exact ((congrArg (· * _) h01).trans h11).trans
            (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 0) 1 = _
          rw [map_one]; exact (mkAway_self scrollGrading (chartDen_mem 0)).symm⟩
      · exact ⟨MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 0) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
    · change MvPolynomial.aeval _ (scrollGen 3) = 1; simp [scrollGen]
    · intro j; fin_cases j
      · exact ⟨tS 0, tS_mem 0, rfl, by
          change MvPolynomial.aeval _ (scrollGen 0) = _; simp [scrollGen]⟩
      · exact ⟨tS 4, tS_mem 4, rfl, by
          change MvPolynomial.aeval _ (scrollGen 4) = _; simp [scrollGen]⟩
  | 1 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (chartDen 1))).comp (algebraMap ℂ (scrollGrading 0))
    have h10 : mkAway scrollGrading (chartDen_mem 1) 1 (tS 2) (tS_mem 2) *
        mkAway scrollGrading (chartDen_mem 1) 1 (tS 3) (tS_mem 3) =
        mkAway scrollGrading (chartDen_mem 1) 1 (tS 1) (tS_mem 1) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 1) (tS_mem 2) (tS_mem 3) (tS_mem 1)
        tS_rel_14.symm
    have h00 : mkAway scrollGrading (chartDen_mem 1) 1 (tS 1) (tS_mem 1) *
        mkAway scrollGrading (chartDen_mem 1) 1 (tS 3) (tS_mem 3) =
        mkAway scrollGrading (chartDen_mem 1) 1 (tS 0) (tS_mem 0) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 1) (tS_mem 1) (tS_mem 3) (tS_mem 0)
        tS_rel_04.symm
    refine awayRingEquiv (by norm_num : 0 < 3) scrollGen_wHomog instScrollGradedAlgebra
      (chartDen 1) (chartDen_mem 1) (chartCoords 1) ?_ ![MvPolynomial.X 1, 1, MvPolynomial.X 0, 1]
      ?_ ?_
    · intro i; fin_cases i
      · exact ⟨MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2, by
          change MvPolynomial.eval₂Hom cH (chartCoords 1) _ = _
          rw [sq, ← mul_assoc, map_mul, map_mul, MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_X']
          exact ((congrArg (· * _) h10).trans h00).trans
            (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 1 * MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH (chartCoords 1) _ = _
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          exact h10.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 1) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH (chartCoords 1) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 1) 1 = _
          rw [map_one]; exact (mkAway_self scrollGrading (chartDen_mem 1)).symm⟩
    · change MvPolynomial.aeval _ (scrollGen 4) = 1; simp [scrollGen]
    · intro j; fin_cases j
      · exact ⟨tS 3, tS_mem 3, rfl, by
          change MvPolynomial.aeval _ (scrollGen 3) = _; simp [scrollGen]⟩
      · exact ⟨tS 2, tS_mem 2, rfl, by
          change MvPolynomial.aeval _ (scrollGen 2) = _; simp [scrollGen]⟩
  | 2 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (chartDen 2))).comp (algebraMap ℂ (scrollGrading 0))
    have h11 : mkAway scrollGrading (chartDen_mem 2) 1 (tS 1) (tS_mem 1) *
        mkAway scrollGrading (chartDen_mem 2) 1 (tS 1) (tS_mem 1) =
        mkAway scrollGrading (chartDen_mem 2) 1 (tS 2) (tS_mem 2) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 2) (tS_mem 1) (tS_mem 1) (tS_mem 2)
        (by change tS 1 * tS 1 = tS 2 * tS 0; rw [← sq, ← tS_rel_02, mul_comm])
    have h01 : mkAway scrollGrading (chartDen_mem 2) 1 (tS 3) (tS_mem 3) *
        mkAway scrollGrading (chartDen_mem 2) 1 (tS 1) (tS_mem 1) =
        mkAway scrollGrading (chartDen_mem 2) 1 (tS 4) (tS_mem 4) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 2) (tS_mem 3) (tS_mem 1) (tS_mem 4)
        (by change tS 3 * tS 1 = tS 4 * tS 0; rw [mul_comm (tS 3), ← tS_rel_04, mul_comm])
    refine awayRingEquiv (by norm_num : 0 < 3) scrollGen_wHomog instScrollGradedAlgebra
      (chartDen 2) (chartDen_mem 2) (chartCoords 2) ?_ ![1, MvPolynomial.X 0, 1, MvPolynomial.X 1]
      ?_ ?_
    · intro i; fin_cases i
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 2) 1 = _
          rw [map_one]; exact (mkAway_self scrollGrading (chartDen_mem 2)).symm⟩
      · exact ⟨MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 2) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨MvPolynomial.X 1 ^ 2, by
          change MvPolynomial.eval₂Hom cH (chartCoords 2) _ = _
          rw [sq, map_mul, MvPolynomial.eval₂Hom_X']
          exact h11.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH (chartCoords 2) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 2) _ = _
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          exact h01.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
    · change MvPolynomial.aeval _ (scrollGen 0) = 1; simp [scrollGen]
    · intro j; fin_cases j
      · exact ⟨tS 3, tS_mem 3, rfl, by
          change MvPolynomial.aeval _ (scrollGen 3) = _; simp [scrollGen]⟩
      · exact ⟨tS 1, tS_mem 1, rfl, by
          change MvPolynomial.aeval _ (scrollGen 1) = _; simp [scrollGen]⟩
  | 3 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (chartDen 3))).comp (algebraMap ℂ (scrollGrading 0))
    have h11 : mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1) *
        mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1) =
        mkAway scrollGrading (chartDen_mem 3) 1 (tS 0) (tS_mem 0) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 3) (tS_mem 1) (tS_mem 1) (tS_mem 0)
        (by change tS 1 * tS 1 = tS 0 * tS 2; rw [← sq, ← tS_rel_02])
    have h01 : mkAway scrollGrading (chartDen_mem 3) 1 (tS 4) (tS_mem 4) *
        mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1) =
        mkAway scrollGrading (chartDen_mem 3) 1 (tS 3) (tS_mem 3) :=
      mkAway_ratio_mul scrollGrading (chartDen_mem 3) (tS_mem 4) (tS_mem 1) (tS_mem 3)
        (by change tS 4 * tS 1 = tS 3 * tS 2; rw [mul_comm (tS 4), tS_rel_14, mul_comm])
    refine awayRingEquiv (by norm_num : 0 < 3) scrollGen_wHomog instScrollGradedAlgebra
      (chartDen 3) (chartDen_mem 3) (chartCoords 3) ?_ ![1, MvPolynomial.X 0, MvPolynomial.X 1, 1]
      ?_ ?_
    · intro i; fin_cases i
      · exact ⟨MvPolynomial.X 1 ^ 2, by
          change MvPolynomial.eval₂Hom cH (chartCoords 3) _ = _
          rw [sq, map_mul, MvPolynomial.eval₂Hom_X']
          exact h11.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 3) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 3) 1 = _
          rw [map_one]; exact (mkAway_self scrollGrading (chartDen_mem 3)).symm⟩
      · exact ⟨MvPolynomial.X 0 * MvPolynomial.X 1, by
          change MvPolynomial.eval₂Hom cH (chartCoords 3) _ = _
          rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
          exact h01.trans (mkAway_congr scrollGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH (chartCoords 3) _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr scrollGrading _ rfl rfl _ _⟩
    · change MvPolynomial.aeval _ (scrollGen 2) = 1; simp [scrollGen]
    · intro j; fin_cases j
      · exact ⟨tS 4, tS_mem 4, rfl, by
          change MvPolynomial.aeval _ (scrollGen 4) = _; simp [scrollGen]⟩
      · exact ⟨tS 1, tS_mem 1, rfl, by
          change MvPolynomial.aeval _ (scrollGen 1) = _; simp [scrollGen]⟩

lemma chartRingEquiv_apply (k : Fin 4) (p : Poly2) :
    chartRingEquiv k p =
      MvPolynomial.eval₂Hom
        ((HomogeneousLocalization.fromZeroRingHom scrollGrading
          (Submonoid.powers (chartDen k))).comp (algebraMap ℂ (scrollGrading 0)))
        (chartCoords k) p := by
  fin_cases k <;> rfl

noncomputable def chartSecEquiv (k : Fin 4) : Poly2 ≃+* Γ(F1, chartU k) :=
  (chartRingEquiv k).trans
    (Proj.basicOpenIsoAway scrollGrading (chartDen k) (chartDen_mem k)
      zero_lt_one).commRingCatIsoToRingEquiv

noncomputable def chartIso (k : Fin 4) : (chartU k).toScheme ≅ affinePlane :=
  Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one ≪≫
    Scheme.Spec.mapIso (chartRingEquiv k).toCommRingCatIso.op

lemma basicOpenIsoSpec_inv_over_C (s4 : MvPolynomial (Fin 5) ℂ) (hs4 : s4 ∈ projGrading 4 1)
    (d : RScroll) (hd : d ∈ scrollGrading 1) (heq : scrollQuotHom s4 = d) :
    (Proj.basicOpenIsoSpec scrollGrading d hd zero_lt_one).inv ≫
      (Proj.basicOpen scrollGrading d).ι ≫ πF1 =
    Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom scrollGrading
        (Submonoid.powers d)).comp (algebraMap ℂ (scrollGrading 0)))) := by
  subst heq
  dsimp only [πF1, ιF1, projectiveSpaceToC]
  have h1 := Proj.awayι_comp_map_assoc scrollQuotHom
    (irrelevant_le_of_graded_surj scrollQuotHom scrollQuotHom_surj) zero_lt_one s4 hs4
    (Proj.toSpecZero (projGrading 4) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (projGrading 4 0))))
  refine (Category.assoc _ _ _).symm.trans (h1.trans ?_)
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  have hs0 : scrollQuotHom 1 ∈ Submonoid.powers (scrollQuotHom s4) :=
    ⟨0, by dsimp only; rw [pow_zero, map_one]⟩
  have h1' : (HomogeneousLocalization.Away.map scrollQuotHom s4
      (HomogeneousLocalization.fromZeroRingHom (projGrading 4) (Submonoid.powers s4)
        (algebraMap ℂ (projGrading 4 0) c))).val =
      Localization.mk (scrollQuotHom (algebraMap ℂ (projGrading 4 0) c).1)
        ⟨scrollQuotHom 1, hs0⟩ := rfl
  have h2' : (HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (scrollQuotHom s4)) (algebraMap ℂ (scrollGrading 0) c)).val =
      Localization.mk (algebraMap ℂ RScroll c) 1 := rfl
  refine h1'.trans (Eq.trans ?_ h2'.symm)
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [OneMemClass.coe_one]
  simp only [map_one, one_mul]
  exact Subtype.ext (MvPolynomial.aeval_C scrollGen c)

lemma chartDen_lift (k : Fin 4) :
    ∃ s4 : MvPolynomial (Fin 5) ℂ, s4 ∈ projGrading 4 1 ∧ scrollQuotHom s4 = chartDen k := by
  fin_cases k
  · exact ⟨MvPolynomial.X 3, MvPolynomial.isHomogeneous_X ℂ 3,
      Subtype.ext (MvPolynomial.aeval_X scrollGen 3)⟩
  · exact ⟨MvPolynomial.X 4, MvPolynomial.isHomogeneous_X ℂ 4,
      Subtype.ext (MvPolynomial.aeval_X scrollGen 4)⟩
  · exact ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℂ 0,
      Subtype.ext (MvPolynomial.aeval_X scrollGen 0)⟩
  · exact ⟨MvPolynomial.X 2, MvPolynomial.isHomogeneous_X ℂ 2,
      Subtype.ext (MvPolynomial.aeval_X scrollGen 2)⟩

lemma chartIso_over_C (k : Fin 4) :
    (chartIso k).hom ≫ affinePlaneToC = (chartU k).ι ≫ πF1 := by
  obtain ⟨s4, hs4_deg, hs4_map⟩ := chartDen_lift k
  have hst := basicOpenIsoSpec_inv_over_C s4 hs4_deg (chartDen k) (chartDen_mem k) hs4_map
  let fR : CommRingCat.of Poly2 ⟶
      CommRingCat.of (HomogeneousLocalization.Away scrollGrading (chartDen k)) :=
    (chartRingEquiv k).toCommRingCatIso.hom
  let f0 : CommRingCat.of ℂ ⟶
      CommRingCat.of (HomogeneousLocalization.Away scrollGrading (chartDen k)) :=
    CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom scrollGrading
      (Submonoid.powers (chartDen k))).comp (algebraMap ℂ (scrollGrading 0)))
  let fA : CommRingCat.of ℂ ⟶ CommRingCat.of Poly2 := CommRingCat.ofHom (algebraMap ℂ Poly2)
  have hc : fA ≫ fR = f0 := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    change chartRingEquiv k (MvPolynomial.C c) = _
    rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_C]; rfl
  have hcomp : Spec.map fR ≫ affinePlaneToC = Spec.map f0 :=
    (Spec.map_comp fA fR).symm.trans (congrArg Spec.map hc)
  let isoB := Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one
  have hh : (chartIso k).hom = isoB.hom ≫ Spec.map fR := rfl
  have hA : (isoB.hom ≫ Spec.map fR) ≫ affinePlaneToC =
      isoB.hom ≫ (Spec.map fR ≫ affinePlaneToC) :=
    Category.assoc isoB.hom (Spec.map fR) affinePlaneToC
  have hB : isoB.hom ≫ (isoB.inv ≫ ((chartU k).ι ≫ πF1)) = (chartU k).ι ≫ πF1 :=
    (Category.assoc isoB.hom isoB.inv ((chartU k).ι ≫ πF1)).symm.trans
      ((congrArg (· ≫ ((chartU k).ι ≫ πF1)) isoB.hom_inv_id).trans
        (Category.id_comp ((chartU k).ι ≫ πF1)))
  exact (congrArg (· ≫ affinePlaneToC) hh).trans
    (hA.trans ((congrArg (isoB.hom ≫ ·) (hcomp.trans hst.symm)).trans hB))

lemma basicOpenToSpec_appTop_inv (k : Fin 4)
    (a : HomogeneousLocalization.Away scrollGrading (chartDen k)) :
    (Proj.basicOpenToSpec scrollGrading (chartDen k)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away scrollGrading (chartDen k)))).inv.hom a) =
    (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv.hom
      ((Proj.awayToSection scrollGrading (chartDen k)).hom a) := by
  have h0 := congrArg (fun φ => φ.hom
      ((Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away scrollGrading (chartDen k)))).inv.hom a))
    (Proj.basicOpenToSpec_app_top scrollGrading (chartDen k))
  have h1 := congrArg (fun φ => φ.hom a)
    ((Scheme.ΓSpecIso (CommRingCat.of
      (HomogeneousLocalization.Away scrollGrading (chartDen k)))).inv_hom_id)
  exact h0.trans (congrArg (fun x =>
    (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv.hom
      ((Proj.awayToSection scrollGrading (chartDen k)).hom x)) h1)

lemma chartSecEquiv_C (k : Fin 4) (c : ℂ) :
    chartSecEquiv k (MvPolynomial.C c) = openScalarHom F1 πF1 (chartU k) c := by
  have hov := chartIso_over_C k
  have h1 : openScalarHom F1 πF1 (chartU k) c =
      (chartU k).topIso.hom.hom
        (((chartIso k).hom.appTop.hom.comp affinePlaneToC.appTop.hom)
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
    have htop := congrArg (fun f => f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      hov.symm
    dsimp only [openScalarHom, RingHom.coe_comp, Function.comp_apply]
    have hι : (F1.presheaf.map (homOfLE (le_top : chartU k ≤ ⊤)).op).hom
        (πF1.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) =
        (chartU k).topIso.hom.hom (((chartU k).ι ≫ πF1).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        ← CommRingCat.comp_apply, Scheme.Opens.ι_appTop]
      rfl
    rw [hι, htop, Scheme.Hom.comp_appTop]
    rfl
  have haf : affinePlaneToC.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom (MvPolynomial.C c) := by
    dsimp only [affinePlaneToC]
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [h1, RingHom.comp_apply, haf]
  have hsp : (Spec.map (CommRingCat.ofHom (chartRingEquiv k).toRingHom)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom (MvPolynomial.C c)) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away scrollGrading (chartDen k)))).inv.hom
        (chartRingEquiv k (MvPolynomial.C c)) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
  have hih : (chartIso k).hom.appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom (MvPolynomial.C c)) =
      (Proj.basicOpenToSpec scrollGrading (chartDen k)).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away scrollGrading (chartDen k)))).inv.hom
          (chartRingEquiv k (MvPolynomial.C c))) := by
    change ((Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one).hom ≫
      Spec.map (CommRingCat.ofHom (chartRingEquiv k).toRingHom)).appTop.hom _ = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsp]; rfl
  rw [hih]
  rw [basicOpenToSpec_appTop_inv k (chartRingEquiv k (MvPolynomial.C c))]
  have hti : (chartU k).topIso.hom.hom
      ((Proj.basicOpen scrollGrading (chartDen k)).topIso.inv.hom
        ((Proj.awayToSection scrollGrading (chartDen k)).hom
          (chartRingEquiv k (MvPolynomial.C c)))) =
      (Proj.awayToSection scrollGrading (chartDen k)).hom
        (chartRingEquiv k (MvPolynomial.C c)) := by
    exact congrArg (fun φ => φ.hom
      ((Proj.awayToSection scrollGrading (chartDen k)).hom
        (chartRingEquiv k (MvPolynomial.C c))))
      (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv_hom_id
  exact hti.symm

lemma coordMorphism_chartU (k : Fin 4) :
    coordMorphism F1 πF1 (chartU k)
      (chartSecEquiv k (MvPolynomial.X 0)) (chartSecEquiv k (MvPolynomial.X 1)) =
      (chartIso k).hom := by
  have hev : MvPolynomial.eval₂Hom (openScalarHom F1 πF1 (chartU k))
      (Fin.cases (chartSecEquiv k (MvPolynomial.X 0))
        (fun _ => chartSecEquiv k (MvPolynomial.X 1))) =
      (chartSecEquiv k).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [MvPolynomial.eval₂Hom_C]; exact (chartSecEquiv_C k c).symm
    · intro j; fin_cases j
      · simp
      · rw [MvPolynomial.eval₂Hom_X']; rfl
  unfold coordMorphism
  rw [hev]
  dsimp only [chartIso, chartU, Iso.trans_hom, Scheme.Spec.mapIso_hom,
    Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_inv]
  have hb : (Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one).hom =
      (Proj.basicOpen scrollGrading (chartDen k)).toScheme.toSpecΓ ≫
        Spec.map (Proj.awayToSection scrollGrading (chartDen k) ≫
          (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv) := by
    let A0 := CommRingCat.of (HomogeneousLocalization.Away scrollGrading (chartDen k))
    let Uk := (Proj.basicOpen scrollGrading (chartDen k)).toScheme
    let α : A0 ⟶ Γ(Uk, ⊤) := Proj.awayToSection scrollGrading (chartDen k) ≫
      (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv
    apply (ΓSpec.adjunction.homEquiv Uk (Opposite.op A0)).symm.injective
    apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    have hl : ((ΓSpec.adjunction.homEquiv Uk (Opposite.op A0)).symm
        (Proj.basicOpenToSpec scrollGrading (chartDen k))).unop.hom a = α.hom a :=
      basicOpenToSpec_appTop_inv k a
    have hr : ((ΓSpec.adjunction.homEquiv Uk (Opposite.op A0)).symm
        (Uk.toSpecΓ ≫ Spec.map α)).unop.hom a = α.hom a := by
      change (Uk.toSpecΓ ≫ Spec.map α).appTop.hom ((Scheme.ΓSpecIso A0).inv.hom a) = α.hom a
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have hn : Uk.toSpecΓ.appTop.hom ((Spec.map α).appTop.hom ((Scheme.ΓSpecIso A0).inv.hom a)) =
          Uk.toSpecΓ.appTop.hom ((Scheme.ΓSpecIso Γ(Uk, ⊤)).inv.hom (α.hom a)) :=
        congrArg Uk.toSpecΓ.appTop.hom
          (congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso_inv_naturality α).symm)
      have hu : Uk.toSpecΓ.appTop.hom ((Scheme.ΓSpecIso Γ(Uk, ⊤)).inv.hom (α.hom a)) =
          α.hom a := by
        rw [Scheme.toSpecΓ_appTop]
        exact congrArg (fun φ => φ.hom (α.hom a)) (Scheme.ΓSpecIso Γ(Uk, ⊤)).inv_hom_id
      exact hn.trans hu
    exact hl.trans hr.symm
  rw [hb, Category.assoc]
  change _ = (Proj.basicOpen scrollGrading (chartDen k)).toScheme.toSpecΓ ≫
    (Spec.map (Proj.awayToSection scrollGrading (chartDen k) ≫
        (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv) ≫
      Spec.map (CommRingCat.ofHom (chartRingEquiv k).toRingHom))
  rw [← Spec.map_comp]
  rfl

lemma coordMorphism_chartU_etale (k : Fin 4) :
    Etale (coordMorphism F1 πF1 (chartU k)
      (chartSecEquiv k (MvPolynomial.X 0)) (chartSecEquiv k (MvPolynomial.X 1))) := by
  rw [coordMorphism_chartU k]
  infer_instance

/-- Restricting an étale coordinate morphism to a smaller open `V ≤ U` preserves étaleness. -/
lemma coordMorphism_res_etale {X : Scheme.{0}} {π : X ⟶ baseC}
    {U V : X.Opens} (hVU : V ≤ U) (z₁ z₂ : Γ(X, U))
    (het : Etale (coordMorphism X π U z₁ z₂)) :
    Etale (coordMorphism X π V
      (X.presheaf.map (homOfLE hVU).op z₁) (X.presheaf.map (homOfLE hVU).op z₂)) := by
  have hfac : coordMorphism X π V
      (X.presheaf.map (homOfLE hVU).op z₁) (X.presheaf.map (homOfLE hVU).op z₂) =
      X.homOfLE hVU ≫ coordMorphism X π U z₁ z₂ := by
    dsimp only [coordMorphism]
    let fU : CommRingCat.of Poly2 ⟶ Γ(U.toScheme, ⊤) :=
      CommRingCat.ofHom (U.topIso.inv.hom.comp
        (MvPolynomial.eval₂Hom (openScalarHom X π U) (Fin.cases z₁ (fun _ => z₂))))
    let fV : CommRingCat.of Poly2 ⟶ Γ(V.toScheme, ⊤) :=
      CommRingCat.ofHom (V.topIso.inv.hom.comp
        (MvPolynomial.eval₂Hom (openScalarHom X π V)
          (Fin.cases (X.presheaf.map (homOfLE hVU).op z₁)
            (fun _ => X.presheaf.map (homOfLE hVU).op z₂))))
    let β : Γ(U.toScheme, ⊤) ⟶ Γ(V.toScheme, ⊤) :=
      U.topIso.hom ≫ X.presheaf.map (homOfLE hVU).op ≫ V.topIso.inv
    have happ_res : ∀ s : Γ(U.toScheme, ⊤), (X.homOfLE hVU).appTop.hom s = β.hom s := fun s => by
      have h1 : U.topIso.hom = X.presheaf.map (eqToHom U.ι_image_top.symm).op :=
        Scheme.Opens.topIso_hom U
      have h2 : V.topIso.inv = X.presheaf.map (eqToHom V.ι_image_top).op :=
        Scheme.Opens.topIso_inv V
      have h3 : (X.homOfLE hVU).appTop = X.presheaf.map (homOfLE (by
          rintro _ ⟨y, _, rfl⟩; exact ⟨⟨y.1, hVU y.2⟩, trivial, rfl⟩)).op :=
        Scheme.homOfLE_app hVU ⊤
      have hcomp := (@Functor.map_comp _ _ _ _ X.presheaf
          (op (U.ι ''ᵁ ⊤)) (op U) (op (V.ι ''ᵁ ⊤))
          (eqToHom U.ι_image_top.symm).op
          ((homOfLE hVU).op ≫ (eqToHom V.ι_image_top).op)).trans
        (congrArg (X.presheaf.map (eqToHom U.ι_image_top.symm).op ≫ ·)
          (@Functor.map_comp _ _ _ _ X.presheaf (op U) (op V) (op (V.ι ''ᵁ ⊤))
            (homOfLE hVU).op (eqToHom V.ι_image_top).op))
      have hceq : (X.homOfLE hVU).appTop =
          X.presheaf.map (eqToHom U.ι_image_top.symm).op ≫
            X.presheaf.map (homOfLE hVU).op ≫ X.presheaf.map (eqToHom V.ι_image_top).op :=
        h3.trans ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans hcomp)
      have hβs : β.hom s = (X.presheaf.map (eqToHom V.ι_image_top).op).hom
          ((X.presheaf.map (homOfLE hVU).op).hom
            ((X.presheaf.map (eqToHom U.ι_image_top.symm).op).hom s)) := by
        dsimp only [β, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
        rw [h1, h2]; rfl
      exact (congrArg (fun φ => φ.hom s) hceq).trans hβs.symm
    have hnat : X.homOfLE hVU ≫ U.toScheme.toSpecΓ = V.toScheme.toSpecΓ ≫ Spec.map β := by
      have heq : (X.homOfLE hVU).appTop = β := by
        apply CommRingCat.hom_ext; apply RingHom.ext; exact happ_res
      exact (Scheme.toSpecΓ_naturality (X.homOfLE hVU)).trans
        (congrArg (V.toScheme.toSpecΓ ≫ Spec.map ·) heq)
    have hsc : Spec.map β ≫ Spec.map fU = Spec.map (fU ≫ β) := (Spec.map_comp fU β).symm
    change V.toScheme.toSpecΓ ≫ Spec.map fV = X.homOfLE hVU ≫ U.toScheme.toSpecΓ ≫ Spec.map fU
    rw [← Category.assoc, hnat, Category.assoc, hsc]
    congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    have hmap : ((V.topIso.inv.hom.comp (X.presheaf.map (homOfLE hVU).op).hom).comp
        (U.topIso.hom.hom.comp (U.topIso.inv.hom.comp
          (MvPolynomial.eval₂Hom (openScalarHom X π U)
            (Fin.cases z₁ (fun _ => z₂) : Fin 2 → Γ(X, U))))) : Poly2 →+* Γ(V.toScheme, ⊤)) =
        V.topIso.inv.hom.comp (MvPolynomial.eval₂Hom (openScalarHom X π V)
          (Fin.cases (X.presheaf.map (homOfLE hVU).op z₁)
            (fun _ => X.presheaf.map (homOfLE hVU).op z₂) : Fin 2 → Γ(X, V))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_C, openScalarHom]
        have hih : U.topIso.hom.hom (U.topIso.inv.hom
            ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
              (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)))) =
            (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
              (π.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) := by
          rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl
        rw [hih]
        congr 1
        have hmc : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
            X.presheaf.map (homOfLE hVU).op =
            X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op :=
          (X.presheaf.map_comp _ _).symm
        exact congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(X, V) => φ.hom _) hmc
      · intro j
        have hu : ∀ s : Γ(X, U), U.topIso.hom.hom (U.topIso.inv.hom s) = s := fun s =>
          congrArg (fun φ : Γ(X, U) ⟶ Γ(X, U) => φ.hom s) U.topIso.inv_hom_id
        simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X', hu]
        fin_cases j <;> rfl
    exact (congrArg (fun φ => φ p) hmap).symm
  rw [hfac]
  have _ : Etale (coordMorphism X π U z₁ z₂) := het
  exact inferInstance

/-! ### Integrality and smoothness of `𝔽₁` -/

lemma chartU_nonempty (k : Fin 4) : Nonempty (chartU k) := by
  have _ : Nonempty affinePlane := inferInstance
  exact Nonempty.map (chartIso k).inv.base inferInstance

lemma away_nontrivial_of_ne_zero {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedRing 𝒜] {s : A} (hs : s ≠ 0) :
    Nontrivial (HomogeneousLocalization.Away 𝒜 s) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have hv : (1 : Localization.Away s) = 0 := by
    rw [← HomogeneousLocalization.val_one (𝒜 := 𝒜),
      ← HomogeneousLocalization.val_zero (𝒜 := 𝒜), h]
  rw [← Localization.mk_one, ← Localization.mk_zero 1,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
  obtain ⟨⟨_, m, rfl⟩, hc⟩ := hv
  dsimp only [OneMemClass.coe_one] at hc
  simp only [mul_one, mul_zero] at hc
  exact pow_ne_zero m hs hc

lemma basicOpen_inter_nonempty (k l : Fin 4) :
    Nonempty ↥(chartU k ⊓ chartU l) := by
  have heq : chartU k ⊓ chartU l = Proj.basicOpen scrollGrading (chartDen k * chartDen l) :=
    (Proj.basicOpen_mul scrollGrading (chartDen k) (chartDen l)).symm
  rw [heq]
  have hne : chartDen k * chartDen l ≠ 0 := mul_ne_zero (chartDen_ne_zero k) (chartDen_ne_zero l)
  have _ : Nontrivial (HomogeneousLocalization.Away scrollGrading (chartDen k * chartDen l)) :=
    away_nontrivial_of_ne_zero scrollGrading hne
  have _ : Nonempty (Spec (CommRingCat.of
      (HomogeneousLocalization.Away scrollGrading (chartDen k * chartDen l)))) := inferInstance
  have hdeg : chartDen k * chartDen l ∈ scrollGrading (1 + 1) :=
    SetLike.mul_mem_graded (chartDen_mem k) (chartDen_mem l)
  exact Nonempty.map
    (Proj.basicOpenIsoSpec scrollGrading (chartDen k * chartDen l) hdeg (by norm_num)).inv.base
    inferInstance

lemma chartU_isPreirreducible (k : Fin 4) :
    IsPreirreducible (chartU k : Set F1) := by
  have _ : IsIntegral affinePlane := inferInstance
  have hrange : Set.range ((chartIso k).inv ≫ (chartU k).ι).base = (chartU k : Set F1) := by
    change (((chartIso k).inv ≫ (chartU k).ι).opensRange : Set F1) = (chartU k : Set F1)
    rw [Scheme.Hom.opensRange_comp_of_isIso, (chartU k).opensRange_ι]
  rw [← hrange, ← Set.image_univ]
  exact PreirreducibleSpace.isPreirreducible_univ.image _
    ((chartIso k).inv ≫ (chartU k).ι).continuous.continuousOn

noncomputable instance instIntegralF1 : IsIntegral F1 := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨{ isPreirreducible_univ := ?_, toNonempty := ⟨(chartU_nonempty 0).some.1⟩ }, ?_⟩
  · intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    obtain ⟨k, hxk⟩ := chartU_covers x
    obtain ⟨l, hyl⟩ := chartU_covers y
    obtain ⟨⟨z, hzk, hzl⟩⟩ := basicOpen_inter_nonempty k l
    obtain ⟨w, hwk, hwU, hw0⟩ := chartU_isPreirreducible k U (chartU l) hU (chartU l).isOpen
      ⟨x, hxk, hxU⟩ ⟨z, hzk, hzl⟩
    obtain ⟨q, _, hqU, hqV⟩ := chartU_isPreirreducible l U V hU hV
      ⟨w, hw0, hwU⟩ ⟨y, hyl, hyV⟩
    exact ⟨q, trivial, hqU, hqV⟩
  · refine ⟨fun U => ⟨fun s ⟨n, hsn⟩ => ?_⟩⟩
    refine (TopCat.Presheaf.section_ext F1.sheaf U 0 s fun x hxU => ?_).symm
    obtain ⟨k, hxk⟩ := chartU_covers x
    refine (F1.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ chartU k ≤ U)) x
      ⟨hxU, hxk⟩ 0).symm.trans (Eq.trans ?_
      (F1.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ chartU k ≤ U)) x ⟨hxU, hxk⟩ s))
    congr 1
    have hpow : (F1.presheaf.map (homOfLE (inf_le_left : U ⊓ chartU k ≤ U)).op s) ^ n = 0 := by
      rw [← map_pow, hsn, map_zero]
    let V : (chartU k).toScheme.Opens := (Opens.map (chartU k).ι.base).obj (U ⊓ chartU k)
    have himg : (chartU k).ι ''ᵁ V = U ⊓ chartU k := by
      ext y
      exact ⟨by rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨y, h2⟩, ⟨h1, h2⟩, rfl⟩⟩
    have _ : IsIntegral (chartU k).toScheme := IsIntegral.of_isIso (chartIso k).symm.hom
    have _ : IsReduced Γ((chartU k).toScheme, V) := inferInstance
    let f1 : Γ(F1, U ⊓ chartU k) ≅ Γ(F1, (chartU k).ι ''ᵁ V) :=
      F1.presheaf.mapIso (eqToIso himg).op
    let f2 : Γ((chartU k).toScheme, V) ≅ Γ(F1, (chartU k).ι ''ᵁ V) := (chartU k).ι.appIso V
    let sU : Γ(F1, U ⊓ chartU k) :=
      F1.presheaf.map (homOfLE (inf_le_left : U ⊓ chartU k ≤ U)).op s
    let sV : Γ((chartU k).toScheme, V) := f2.inv.hom (f1.hom.hom sU)
    have hpowV : sV ^ n = 0 := by
      dsimp only [sV, sU]; rw [← map_pow, ← map_pow, hpow, map_zero, map_zero]
    have h0V : sV = 0 := IsNilpotent.eq_zero ⟨n, hpowV⟩
    have h0U : sU = 0 := by
      have h1 := congrArg (fun x => f1.inv.hom (f2.hom.hom x)) h0V
      rw [map_zero, map_zero] at h1
      have h2 : f2.hom.hom sV = f1.hom.hom sU :=
        congrArg (fun φ => φ.hom (f1.hom.hom sU)) f2.inv_hom_id
      have h3 : f1.inv.hom (f1.hom.hom sU) = sU :=
        congrArg (fun φ => φ.hom sU) f1.hom_inv_id
      rw [h2, h3] at h1; exact h1
    change (F1.presheaf.map (homOfLE (inf_le_left : U ⊓ chartU k ≤ U)).op).hom 0 = sU
    rw [map_zero, h0U]

lemma smooth_rel_dim_two_affinePlaneToC :
    SmoothOfRelativeDimension 2 affinePlaneToC := by
  have hid : MvPolynomial.aeval (R := ℂ) (MvPolynomial.X : Fin 2 → Poly2) =
      AlgHom.id ℂ Poly2 := by
    apply MvPolynomial.algHom_ext; intro j; simp
  let gen2 : Algebra.Generators ℂ Poly2 (Fin 2) :=
    Algebra.Generators.ofSurjective (MvPolynomial.X : Fin 2 → Poly2) fun p =>
      ⟨p, congrArg (· p) hid⟩
  have hker : Ideal.span (Set.range (Empty.elim : Empty → gen2.Ring)) = gen2.ker := by
    rw [Set.range_eq_empty, Ideal.span_empty]
    ext p; constructor
    · intro hp
      change p = 0 at hp
      rw [hp]; exact map_zero _
    · intro hp
      have ha : MvPolynomial.aeval (R := ℂ) gen2.val p = 0 :=
        (Algebra.Generators.algebraMap_apply gen2 p).symm.trans hp
      change MvPolynomial.aeval (R := ℂ) (MvPolynomial.X : Fin 2 → Poly2) p = 0 at ha
      rw [hid] at ha; exact ha
  let preP : Algebra.PreSubmersivePresentation ℂ Poly2 (Fin 2) Empty :=
    { toGenerators := gen2
      relation := Empty.elim
      span_range_relation_eq_ker := hker
      map := Empty.elim
      map_inj := fun x => Empty.elim x }
  let P : Algebra.SubmersivePresentation ℂ Poly2 (Fin 2) Empty :=
    { toPreSubmersivePresentation := preP
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
          Matrix.det_isEmpty, map_one]
        exact isUnit_one }
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Poly2 :=
    P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  refine ⟨fun _ => ⟨⊤, isAffineOpen_top baseC, ⊤, isAffineOpen_top affinePlane, trivial,
    le_top, ?_⟩⟩
  let f := (affinePlaneToC.appLE ⊤ ⊤ le_top).hom
  let algC : Algebra ℂ Γ(affinePlane, ⊤) :=
    (f.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
  have hcommC : ∀ c : ℂ,
      (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom (algebraMap ℂ Poly2 c) =
        f ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := fun c => by
    have hnat := congrArg (fun φ => CommRingCat.Hom.hom φ c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ Poly2)))
    have hfeq : f = affinePlaneToC.appTop.hom := by
      have : affinePlaneToC.appLE ⊤ ⊤ le_top = affinePlaneToC.appTop := by
        have htop : affinePlaneToC ⁻¹ᵁ (⊤ : baseC.Opens) = ⊤ := rfl
        have hmap : affinePlane.presheaf.map
            (homOfLE (le_top : (⊤ : affinePlane.Opens) ≤ affinePlaneToC ⁻¹ᵁ ⊤)).op =
            𝟙 _ := by
          have he : (homOfLE (le_top : (⊤ : affinePlane.Opens) ≤ affinePlaneToC ⁻¹ᵁ ⊤)).op =
              𝟙 (op (⊤ : affinePlane.Opens)) := Subsingleton.elim _ _
          exact (congrArg affinePlane.presheaf.map he).trans (affinePlane.presheaf.map_id _)
        dsimp only [Scheme.Hom.appLE]
        exact (congrArg (affinePlaneToC.app ⊤ ≫ ·) hmap).trans (Category.comp_id _)
      exact congrArg CommRingCat.Hom.hom this
    rw [hfeq] at *
    exact hnat
  have hstd2 : @Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ Γ(affinePlane, ⊤) _ _ algC := by
    let _ : Algebra ℂ Γ(affinePlane, ⊤) := algC
    have _ := hstd
    let eAlg : @AlgEquiv ℂ Poly2 Γ(affinePlane, ⊤) _ _ _ _ algC :=
      { toRingEquiv := (Scheme.ΓSpecIso (CommRingCat.of Poly2)).symm.commRingCatIsoToRingEquiv
        commutes' := hcommC }
    exact @Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 2 ℂ Poly2 _ _ _
      Γ(affinePlane, ⊤) _ algC eAlg hstd
  let algB : Algebra Γ(baseC, ⊤) ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.toAlgebra
  have hstd0 : @Algebra.IsStandardSmoothOfRelativeDimension 0 Γ(baseC, ⊤) ℂ _ _ algB := by
    let _ := algB
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algebraMap_bijective
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.bijective
  let _ : Algebra Γ(baseC, ⊤) ℂ := algB
  let _ : Algebra ℂ Γ(affinePlane, ⊤) := algC
  let _ : Algebra Γ(baseC, ⊤) Γ(affinePlane, ⊤) := f.toAlgebra
  have _ : IsScalarTower Γ(baseC, ⊤) ℂ Γ(affinePlane, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      have hidC : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom z) = z :=
        congrArg (fun φ => CommRingCat.Hom.hom φ z) (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id
      exact (congrArg f hidC).symm
  have _ := hstd0; have _ := hstd2
  change Algebra.IsStandardSmoothOfRelativeDimension (2 + 0) Γ(baseC, ⊤) Γ(affinePlane, ⊤)
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans (R := Γ(baseC, ⊤)) (S := ℂ)
    (T := Γ(affinePlane, ⊤)) (n := 0) (m := 2)

lemma f1_smooth_proj : IsSmoothProjectiveSurface F1 πF1 := by
  refine ⟨⟨4, ιF1, closedImm_ιF1, rfl⟩, ?_⟩
  have _ : SmoothOfRelativeDimension 2 affinePlaneToC := smooth_rel_dim_two_affinePlaneToC
  refine ⟨fun x => ?_⟩
  obtain ⟨k, hxk⟩ := chartU_covers x
  have hsm0 : SmoothOfRelativeDimension (0 + 2) ((chartIso k).hom ≫ affinePlaneToC) :=
    inferInstance
  have hsm : SmoothOfRelativeDimension 2 ((chartU k).ι ≫ πF1) := by
    rw [← chartIso_over_C k]; exact (zero_add 2) ▸ hsm0
  obtain ⟨U, hU, V, hV, hxV, he, hstd⟩ :=
    hsm.exists_isStandardSmoothOfRelativeDimension ⟨x, hxk⟩
  have he' : (chartU k).ι ''ᵁ V ≤ (Opens.map πF1.base).obj U := by
    intro y ⟨z, hzV, hzy⟩; subst hzy; exact he hzV
  refine ⟨U, hU, (chartU k).ι ''ᵁ V, hV.image_of_isOpenImmersion (chartU k).ι,
    ⟨⟨x, hxk⟩, hxV, rfl⟩, he', ?_⟩
  let eV : Γ((chartU k).toScheme, V) ≃+* Γ(F1, (chartU k).ι ''ᵁ V) :=
    ((chartU k).ι.appIso V).symm.commRingCatIsoToRingEquiv
  have hcomp : (πF1.appLE U ((chartU k).ι ''ᵁ V) he').hom =
      eV.toRingHom.comp (((chartU k).ι ≫ πF1).appLE U V he).hom := by
    ext s
    change (πF1.appLE U ((chartU k).ι ''ᵁ V) he').hom s =
      ((chartU k).ι.appIso V).inv.hom ((((chartU k).ι ≫ πF1).appLE U V he).hom s)
    have hca : ((chartU k).ι ≫ πF1).appLE U V he =
        πF1.appLE U ((chartU k).ι ''ᵁ V) he' ≫
          (chartU k).ι.appLE ((chartU k).ι ''ᵁ V) V (fun z hz => ⟨z, hz, rfl⟩) :=
      Scheme.Hom.appLE_comp_appLE (chartU k).ι πF1 U ((chartU k).ι ''ᵁ V) V he'
        (fun z hz => ⟨z, hz, rfl⟩)
    rw [hca, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Scheme.Hom.appIso_hom', Iso.hom_inv_id]; rfl
  rw [hcomp]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left
    (((chartU k).ι ≫ πF1).appLE U V he).hom eV hstd

/-! ### Function field `ℂ(x, t) ≃ₐ[ℂ] K(𝔽₁)` and chart coordinate transitions -/

noncomputable def toFF (U : F1.Opens) (hU : Nonempty U) :
    Γ(F1, U) →+* F1.functionField :=
  (@Scheme.germToFunctionField F1 _ U hU).hom

lemma toFF_injective (U : F1.Opens) (hU : Nonempty U) :
    Function.Injective (toFF U hU) :=
  @Scheme.germToFunctionField_injective F1 _ U hU

lemma toFF_res {U V : F1.Opens} (hVU : V ≤ U) (hU : Nonempty U) (hV : Nonempty V)
    (s : Γ(F1, U)) :
    toFF V hV (F1.presheaf.map (homOfLE hVU).op s) = toFF U hU s := by
  dsimp only [toFF, Scheme.germToFunctionField]
  exact F1.presheaf.germ_res_apply (homOfLE hVU) (genericPoint F1) _ s

lemma toFF_openScalar (U : F1.Opens) (hU : Nonempty U) (c : ℂ) :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    toFF U hU (openScalarHom F1 πF1 U c) = algebraMap ℂ F1.functionField c := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  have htop : Nonempty ↥(⊤ : F1.Opens) := ⟨⟨(inferInstance : Nonempty F1).some, trivial⟩⟩
  change toFF U hU ((F1.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    (openScalarHom F1 πF1 ⊤ c)) = toFF ⊤ htop (openScalarHom F1 πF1 ⊤ c)
  exact toFF_res le_top htop hU (openScalarHom F1 πF1 ⊤ c)

noncomputable def ffEquiv :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    K2 ≃ₐ[ℂ] F1.functionField := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  have h0 : Nonempty (chartU 0) := chartU_nonempty 0
  let _ : Nonempty (chartU 0) := h0
  have _ : IsFractionRing Γ(F1, chartU 0) F1.functionField :=
    functionField_isFractionRing_of_isAffineOpen F1 (chartU 0) (chartU_isAffine 0)
  let φ : Poly2 →+* F1.functionField := (toFF (chartU 0) h0).comp (chartSecEquiv 0).toRingHom
  have hφ_inj : Function.Injective φ :=
    (toFF_injective (chartU 0) h0).comp (chartSecEquiv 0).injective
  have hunit : ∀ y : nonZeroDivisors Poly2, IsUnit (φ y) := fun y =>
    IsUnit.mk0 (φ y) fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp y.2 (hφ_inj (h.trans (map_zero φ).symm))
  let ψ : K2 →+* F1.functionField := IsLocalization.lift hunit
  have hψ_surj : Function.Surjective ψ := by
    intro g
    obtain ⟨⟨r, s, hs⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors Γ(F1, chartU 0)) g
    let p : Poly2 := (chartSecEquiv 0).symm r
    let q : Poly2 := (chartSecEquiv 0).symm s
    have hq0 : q ≠ 0 := fun h => mem_nonZeroDivisors_iff_ne_zero.mp hs (by
      have : chartSecEquiv 0 q = 0 := by rw [h, map_zero]
      simpa [q] using this)
    refine ⟨IsLocalization.mk' K2 p ⟨q, mem_nonZeroDivisors_iff_ne_zero.mpr hq0⟩, ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    change toFF (chartU 0) h0 (chartSecEquiv 0 p) =
      toFF (chartU 0) h0 (chartSecEquiv 0 q) *
        IsLocalization.mk' F1.functionField r ⟨s, hs⟩
    simp only [p, q, RingEquiv.apply_symm_apply]
    change algebraMap Γ(F1, chartU 0) F1.functionField r =
      algebraMap Γ(F1, chartU 0) F1.functionField s *
        IsLocalization.mk' F1.functionField r ⟨s, hs⟩
    exact (IsLocalization.mk'_spec' F1.functionField r ⟨s, hs⟩).symm
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩) fun c => ?_
  change ψ (algebraMap Poly2 K2 (MvPolynomial.C c)) = algebraMap ℂ F1.functionField c
  rw [IsLocalization.lift_eq]
  change toFF (chartU 0) h0 (chartSecEquiv 0 (MvPolynomial.C c)) = _
  rw [chartSecEquiv_C 0 c, toFF_openScalar (chartU 0) h0 c]

lemma ffEquiv_toK2 (p : Poly2) :
    ffEquiv (toK2 p) = toFF (chartU 0) (chartU_nonempty 0) (chartSecEquiv 0 p) :=
  IsLocalization.lift_eq _ p

/-- Key homogeneous ratio identity in `K(𝔽₁)`: `(a / c) * (c / b) = a / b`. -/
lemma toFF_mkAway_mul {a b c : RScroll}
    (ha : a ∈ scrollGrading 1) (hb : b ∈ scrollGrading 1) (hc : c ∈ scrollGrading 1)
    (hUb : Nonempty (Proj.basicOpen scrollGrading b))
    (hUc : Nonempty (Proj.basicOpen scrollGrading c)) :
    toFF (Proj.basicOpen scrollGrading c) hUc
        (Proj.awayToSection scrollGrading c (mkAway scrollGrading hc 1 a ha)) *
      toFF (Proj.basicOpen scrollGrading b) hUb
        (Proj.awayToSection scrollGrading b (mkAway scrollGrading hb 1 c hc)) =
      toFF (Proj.basicOpen scrollGrading b) hUb
        (Proj.awayToSection scrollGrading b (mkAway scrollGrading hb 1 a ha)) := by
  let W := Proj.basicOpen scrollGrading (b * c)
  have hWb : W ≤ Proj.basicOpen scrollGrading b :=
    Proj.basicOpen_mono scrollGrading b (b * c) ⟨c, rfl⟩
  have hWc : W ≤ Proj.basicOpen scrollGrading c :=
    Proj.basicOpen_mono scrollGrading c (b * c) ⟨b, mul_comm b c⟩
  have hW : Nonempty W := by
    have heq : W = Proj.basicOpen scrollGrading b ⊓ Proj.basicOpen scrollGrading c :=
      Proj.basicOpen_mul scrollGrading b c
    rw [heq]
    obtain ⟨⟨xb, hxb⟩⟩ := hUb
    obtain ⟨⟨xc, hxc⟩⟩ := hUc
    obtain ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ F1 _ _
      (Proj.basicOpen scrollGrading b).carrier (Proj.basicOpen scrollGrading c).carrier
      (Proj.basicOpen scrollGrading b).isOpen (Proj.basicOpen scrollGrading c).isOpen
      ⟨xb, trivial, hxb⟩ ⟨xc, trivial, hxc⟩
    exact ⟨⟨z, hz⟩⟩
  rw [← toFF_res hWc hUc hW, ← toFF_res hWb hUb hW,
    ← toFF_res hWb hUb hW ((Proj.awayToSection scrollGrading b).hom
      (mkAway scrollGrading hb 1 a ha)), ← map_mul]
  congr 1
  have hr1 : (F1.presheaf.map (homOfLE hWc).op).hom
      ((Proj.awayToSection scrollGrading c).hom (mkAway scrollGrading hc 1 a ha)) =
      (Proj.awayToSection scrollGrading (b * c)).hom
        (HomogeneousLocalization.awayMap scrollGrading hb (mul_comm b c)
          (mkAway scrollGrading hc 1 a ha)) :=
    congrArg (fun φ => CommRingCat.Hom.hom φ (mkAway scrollGrading hc 1 a ha))
      (Proj.awayMap_awayToSection scrollGrading hb (f := c) (mul_comm b c)).symm
  have hr2 : (F1.presheaf.map (homOfLE hWb).op).hom
      ((Proj.awayToSection scrollGrading b).hom (mkAway scrollGrading hb 1 c hc)) =
      (Proj.awayToSection scrollGrading (b * c)).hom
        (HomogeneousLocalization.awayMap scrollGrading hc rfl
          (mkAway scrollGrading hb 1 c hc)) :=
    congrArg (fun φ => CommRingCat.Hom.hom φ (mkAway scrollGrading hb 1 c hc))
      (Proj.awayMap_awayToSection scrollGrading hc (f := b) rfl).symm
  have hr3 : (F1.presheaf.map (homOfLE hWb).op).hom
      ((Proj.awayToSection scrollGrading b).hom (mkAway scrollGrading hb 1 a ha)) =
      (Proj.awayToSection scrollGrading (b * c)).hom
        (HomogeneousLocalization.awayMap scrollGrading hc rfl
          (mkAway scrollGrading hb 1 a ha)) :=
    congrArg (fun φ => CommRingCat.Hom.hom φ (mkAway scrollGrading hb 1 a ha))
      (Proj.awayMap_awayToSection scrollGrading hc (f := b) rfl).symm
  rw [hr1, hr2, hr3, ← map_mul]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  have hbc1 : (b * c) ^ 1 ∈ Submonoid.powers (b * c) := ⟨1, rfl⟩
  have h1v : (HomogeneousLocalization.awayMap scrollGrading hb (mul_comm b c)
      (mkAway scrollGrading hc 1 a ha)).val =
      Localization.mk (a * b) ⟨(b * c) ^ 1, hbc1⟩ := by
    rw [mkAway, HomogeneousLocalization.val_awayMap_mk]; simp only [pow_one]
  have h2v : (HomogeneousLocalization.awayMap scrollGrading hc rfl
      (mkAway scrollGrading hb 1 c hc)).val =
      Localization.mk (c * c) ⟨(b * c) ^ 1, hbc1⟩ := by
    rw [mkAway, HomogeneousLocalization.val_awayMap_mk]; simp only [pow_one]
  have h3v : (HomogeneousLocalization.awayMap scrollGrading hc rfl
      (mkAway scrollGrading hb 1 a ha)).val =
      Localization.mk (a * c) ⟨(b * c) ^ 1, hbc1⟩ := by
    rw [mkAway, HomogeneousLocalization.val_awayMap_mk]; simp only [pow_one]
  rw [h1v, h2v, h3v, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by
    dsimp only [Submonoid.coe_mul]; simp only [OneMemClass.coe_one, one_mul, pow_one]; ring⟩

lemma tK_ne_zero : tK ≠ 0 :=
  fun h => MvPolynomial.X_ne_zero (1 : Fin 2) ((toK2_eq_zero_iff _).mp h)

/-- Image in `K2 = ℂ(x, t)` of the chart coordinates on `chartU k`. -/
noncomputable def chartCoordK (k : Fin 4) : Fin 2 → K2 :=
  match k with
  | 0 => Fin.cases xK (fun _ => tK)
  | 1 => Fin.cases tK⁻¹ (fun _ => xK * tK)
  | 2 => Fin.cases xK⁻¹ (fun _ => tK)
  | 3 => Fin.cases (xK * tK)⁻¹ (fun _ => tK⁻¹)

noncomputable def chartToK (k : Fin 4) : Poly2 →+* K2 :=
  (MvPolynomial.aeval (chartCoordK k)).toRingHom

lemma chartToK_zero (p : Poly2) : chartToK 0 p = toK2 p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : chartToK 0 (MvPolynomial.C c) = algebraMap ℂ K2 c := MvPolynomial.aeval_C _ c
    exact h1.trans (IsScalarTower.algebraMap_apply ℂ Poly2 K2 c).symm
  | add p q hp hq => simp only [toK2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j ih =>
    simp only [toK2, map_mul] at ih ⊢
    rw [ih]; congr 1
    fin_cases j
    · simp [chartToK, chartCoordK, xK, toK2]
    · have hx1 : chartToK 0 (MvPolynomial.X 1) = chartCoordK 0 1 := MvPolynomial.aeval_X _ 1
      exact hx1

lemma chartToK_two (p : Poly2) : chartToK 2 p = utToK p := rfl

lemma chartSecEquiv_eq_away (k : Fin 4) (p : Poly2) :
    chartSecEquiv k p =
      (Proj.awayToSection scrollGrading (chartDen k)).hom (chartRingEquiv k p) := rfl

lemma ffEquiv_chartToK (k : Fin 4) (p : Poly2) :
    ffEquiv (chartToK k p) = toFF (chartU k) (chartU_nonempty k) (chartSecEquiv k p) := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  have hmk0 : ∀ (a : RScroll) (ha : a ∈ scrollGrading 1) (q : Poly2),
      chartRingEquiv 0 q = mkAway scrollGrading (chartDen_mem 0) 1 a ha →
      toFF (chartU 0) (chartU_nonempty 0)
        ((Proj.awayToSection scrollGrading (chartDen 0)).hom
          (mkAway scrollGrading (chartDen_mem 0) 1 a ha)) = ffEquiv (toK2 q) := by
    intro a ha q hq
    rw [ffEquiv_toK2, chartSecEquiv_eq_away, hq]
  have ht0 : toFF (chartU 0) (chartU_nonempty 0)
      ((Proj.awayToSection scrollGrading (chartDen 0)).hom
        (mkAway scrollGrading (chartDen_mem 0) 1 (tS 0) (tS_mem 0))) = ffEquiv xK :=
    hmk0 (tS 0) (tS_mem 0) (MvPolynomial.X 0) (by
      rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']; rfl)
  have ht4 : toFF (chartU 0) (chartU_nonempty 0)
      ((Proj.awayToSection scrollGrading (chartDen 0)).hom
        (mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4))) = ffEquiv tK :=
    hmk0 (tS 4) (tS_mem 4) (MvPolynomial.X 1) (by
      rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']; rfl)
  have ht3 : toFF (chartU 0) (chartU_nonempty 0)
      ((Proj.awayToSection scrollGrading (chartDen 0)).hom
        (mkAway scrollGrading (chartDen_mem 0) 1 (tS 3) (tS_mem 3))) = ffEquiv 1 := by
    have h1 : toK2 1 = 1 := map_one _
    rw [← h1]
    exact hmk0 (tS 3) (tS_mem 3) 1 (by
      rw [chartRingEquiv_apply, map_one]; exact (mkAway_self scrollGrading (chartDen_mem 0)).symm)
  have ht1 : toFF (chartU 0) (chartU_nonempty 0)
      ((Proj.awayToSection scrollGrading (chartDen 0)).hom
        (mkAway scrollGrading (chartDen_mem 0) 1 (tS 1) (tS_mem 1))) = ffEquiv (xK * tK) := by
    have hm : toK2 (MvPolynomial.X 0 * MvPolynomial.X 1) = xK * tK := map_mul _ _ _
    rw [← hm]
    refine hmk0 (tS 1) (tS_mem 1) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_
    rw [chartRingEquiv_apply, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    exact mkAway_ratio_mul scrollGrading (chartDen_mem 0) (tS_mem 0) (tS_mem 4) (tS_mem 1)
      tS_rel_04
  have ht2 : toFF (chartU 0) (chartU_nonempty 0)
      ((Proj.awayToSection scrollGrading (chartDen 0)).hom
        (mkAway scrollGrading (chartDen_mem 0) 1 (tS 2) (tS_mem 2))) =
      ffEquiv (xK * tK ^ 2) := by
    have hm : toK2 (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) = xK * tK ^ 2 := by
      simp [toK2, xK, tK]
    rw [← hm]
    refine hmk0 (tS 2) (tS_mem 2) (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ?_
    rw [chartRingEquiv_apply, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X', sq, ← mul_assoc]
    change mkAway scrollGrading (chartDen_mem 0) 1 (tS 0) (tS_mem 0) *
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4) *
        mkAway scrollGrading (chartDen_mem 0) 1 (tS 4) (tS_mem 4) = _
    rw [mkAway_ratio_mul scrollGrading (chartDen_mem 0) (tS_mem 0) (tS_mem 4) (tS_mem 1)
      tS_rel_04]
    exact mkAway_ratio_mul scrollGrading (chartDen_mem 0) (tS_mem 1) (tS_mem 4) (tS_mem 2)
      tS_rel_14
  have hratio : ∀ (k' : Fin 4) (j : Fin 2),
      toFF (chartU k') (chartU_nonempty k') (chartSecEquiv k' (MvPolynomial.X j)) =
        ffEquiv (chartCoordK k' j) := by
    have hsolve : ∀ {u d r : K2}, d ≠ 0 →
        ∀ g : F1.functionField, g * ffEquiv d = ffEquiv u → r * d = u → g = ffEquiv r := by
      intro u d r hd g hg hrd
      have hfd : ffEquiv d ≠ 0 := fun h => hd (ffEquiv.injective (h.trans (map_zero _).symm))
      apply mul_right_cancel₀ hfd
      rw [hg, ← map_mul, hrd]
    have hx0 := xK_ne_zero
    have ht0' := tK_ne_zero
    have hsec : ∀ (k' : Fin 4) (j : Fin 2) (a : RScroll) (ha : a ∈ scrollGrading 1),
        chartCoords k' j = mkAway scrollGrading (chartDen_mem k') 1 a ha →
        toFF (chartU k') (chartU_nonempty k') (chartSecEquiv k' (MvPolynomial.X j)) *
          toFF (chartU 0) (chartU_nonempty 0)
            ((Proj.awayToSection scrollGrading (chartDen 0)).hom
              (mkAway scrollGrading (chartDen_mem 0) 1 (chartDen k') (chartDen_mem k'))) =
        toFF (chartU 0) (chartU_nonempty 0)
          ((Proj.awayToSection scrollGrading (chartDen 0)).hom
            (mkAway scrollGrading (chartDen_mem 0) 1 a ha)) := by
      intro k' j a ha hcj
      rw [chartSecEquiv_eq_away, chartRingEquiv_apply, MvPolynomial.eval₂Hom_X', hcj]
      exact toFF_mkAway_mul ha (chartDen_mem 0) (chartDen_mem k')
        (chartU_nonempty 0) (chartU_nonempty k')
    intro k' j
    fin_cases k' <;> fin_cases j
    · have h := (hsec 0 0 (tS 0) (tS_mem 0) rfl).trans ht0
      have hd : chartDen 0 = tS 3 := rfl
      simp_rw [hd] at h; rw [ht3] at h; exact hsolve one_ne_zero _ h (mul_one _)
    · have h := (hsec 0 1 (tS 4) (tS_mem 4) rfl).trans ht4
      have hd : chartDen 0 = tS 3 := rfl
      simp_rw [hd] at h; rw [ht3] at h; exact hsolve one_ne_zero _ h (mul_one _)
    · have h := (hsec 1 0 (tS 3) (tS_mem 3) rfl).trans ht3
      have hd : chartDen 1 = tS 4 := rfl
      simp_rw [hd] at h; rw [ht4] at h
      exact hsolve ht0' _ h (inv_mul_cancel₀ ht0')
    · have h := (hsec 1 1 (tS 2) (tS_mem 2) rfl).trans ht2
      have hd : chartDen 1 = tS 4 := rfl
      simp_rw [hd] at h; rw [ht4] at h
      exact hsolve ht0' _ h (by change xK * tK * tK = xK * tK ^ 2; ring)
    · have h := (hsec 2 0 (tS 3) (tS_mem 3) rfl).trans ht3
      have hd : chartDen 2 = tS 0 := rfl
      simp_rw [hd] at h; rw [ht0] at h
      exact hsolve hx0 _ h (inv_mul_cancel₀ hx0)
    · have h := (hsec 2 1 (tS 1) (tS_mem 1) rfl).trans ht1
      have hd : chartDen 2 = tS 0 := rfl
      simp_rw [hd] at h; rw [ht0] at h
      exact hsolve hx0 _ h (by change tK * xK = xK * tK; ring)
    · have h := (hsec 3 0 (tS 4) (tS_mem 4) rfl).trans ht4
      have hd : chartDen 3 = tS 2 := rfl
      simp_rw [hd] at h; rw [ht2] at h
      exact hsolve (mul_ne_zero hx0 (pow_ne_zero 2 ht0')) _ h
        (by change (xK * tK)⁻¹ * (xK * tK ^ 2) = tK; field_simp)
    · have h := (hsec 3 1 (tS 1) (tS_mem 1) rfl).trans ht1
      have hd : chartDen 3 = tS 2 := rfl
      simp_rw [hd] at h; rw [ht2] at h
      exact hsolve (mul_ne_zero hx0 (pow_ne_zero 2 ht0')) _ h
        (by change tK⁻¹ * (xK * tK ^ 2) = xK * tK; field_simp)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : chartToK k (MvPolynomial.C c) = algebraMap ℂ K2 c := MvPolynomial.aeval_C _ c
    rw [hc, ffEquiv.commutes c, chartSecEquiv_C k c,
      toFF_openScalar (chartU k) (chartU_nonempty k) c]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X p₁ j ih =>
    have hxj : chartToK k (MvPolynomial.X j) = chartCoordK k j := MvPolynomial.aeval_X _ j
    simp only [map_mul, ih, hxj, hratio k j]

/-! ### Boundary `B = B₀ + B₁` and affine-plane complement `𝔽₁ \ B ≅ 𝔸²_ℂ` -/

/-- First boundary component `B₀ = F_∞ ≅ ℙ¹_ℂ`, cut out by `t₀ = t₁ = t₃ = 0`. -/
noncomputable def b0Eval : P4 →ₐ[ℂ] Poly2 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 1]

noncomputable def b0GradedHom : scrollGrading →+*ᵍ projGrading 1 where
  toRingHom := b0Eval.toRingHom.comp (MvPolynomial.aeval (R := ℂ) scrollGen).range.val.toRingHom
  map_mem := by
    intro n b hb
    obtain ⟨f, hf, rfl⟩ := scrollQuotHom_surj n b hb
    change MvPolynomial.IsHomogeneous (b0Eval (MvPolynomial.aeval scrollGen f)) n
    have hcomp : b0Eval.comp (MvPolynomial.aeval scrollGen) =
        MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] := by
      apply MvPolynomial.algHom_ext; intro i
      fin_cases i <;> simp [b0Eval, scrollGen]
    change MvPolynomial.IsHomogeneous ((b0Eval.comp (MvPolynomial.aeval scrollGen)) f) n
    rw [hcomp]
    classical
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem (projGrading 1 n) fun u hu => ?_
    have hud : (Finsupp.weight 1) u = n := hf (MvPolynomial.mem_support_iff.mp hu)
    let img : Fin 5 → Poly2 := ![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1]
    have hterm : MvPolynomial.aeval img (MvPolynomial.monomial u (f.coeff u)) =
        MvPolynomial.C (f.coeff u) * ∏ x ∈ u.support, img x ^ u x := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun x _ => by rw [map_pow, MvPolynomial.aeval_X]
    rw [hterm]
    by_cases hzero : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 3 ≠ 0
    · have hprod0 : (∏ x ∈ u.support, img x ^ u x) = 0 := by
        rcases hzero with h | h | h
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [img, zero_pow h])
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [img, zero_pow h])
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [img, zero_pow h])
      rw [hprod0, mul_zero]; exact Submodule.zero_mem _
    · push Not at hzero
      rcases hzero with ⟨hu0, hu1, hu3⟩
      have hprod : (∏ x ∈ u.support, img x ^ u x) =
          MvPolynomial.X 0 ^ u 2 * MvPolynomial.X 1 ^ u 4 := by
        have h1 : u.prod (fun x e => img x ^ e) = ∏ x : Fin 5, img x ^ u x :=
          Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
        change u.prod (fun x e => img x ^ e) = _
        rw [h1, Fin.prod_univ_five]
        simp [img, hu0, hu1, hu3]
      have hn_eq : u 2 + u 4 = n := by
        rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset u (Finset.subset_univ _) _
          (fun _ _ => rfl), Fin.sum_univ_five] at hud
        simpa [hu0, hu1, hu3] using hud
      rw [hprod, ← hn_eq, ← zero_add (u 2 + u 4)]
      refine (MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff u)).mul ?_
      simpa using ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow (u 2)).mul
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow (u 4))

lemma b0GradedHom_surj :
    ∀ n : ℕ, ∀ b ∈ projGrading 1 n, ∃ a ∈ scrollGrading n, b0GradedHom a = b := by
  intro n b hb
  let lift : Poly2 →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 4]
  have hlift_hom : lift b ∈ projGrading 4 n := by
    classical
    rw [b.as_sum, map_sum]
    refine Submodule.sum_mem (projGrading 4 n) fun u hu => ?_
    have hud : u 0 + u 1 = n := by
      have h := hb (MvPolynomial.mem_support_iff.mp hu)
      rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset u (Finset.subset_univ _) _
        (fun _ _ => rfl)] at h
      simpa [Fin.sum_univ_two] using h
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
      Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two, map_mul, map_pow, map_pow, ← hud, ← zero_add (u 0 + u 1)]
    refine (MvPolynomial.isHomogeneous_C (Fin 5) (b.coeff u)).mul ?_
    simpa [lift] using ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 5)).pow (u 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (4 : Fin 5)).pow (u 1))
  refine ⟨scrollQuotHom (lift b), scrollQuotHom.map_mem hlift_hom, ?_⟩
  have hid : (b0Eval.comp (MvPolynomial.aeval scrollGen)).comp lift = AlgHom.id ℂ Poly2 := by
    apply MvPolynomial.algHom_ext; intro j
    fin_cases j <;> simp [lift, b0Eval, scrollGen]
  exact congrArg (fun φ => φ b) hid

noncomputable def ιB0 : projectiveLine ⟶ F1 :=
  Proj.map b0GradedHom (irrelevant_le_of_graded_surj b0GradedHom b0GradedHom_surj)

lemma closedImm_ιB0 : IsClosedImmersion ιB0 :=
  isClosedImmersion_projMap b0GradedHom b0GradedHom_surj

lemma b0GradedHom_tS :
    b0GradedHom (tS 0) = 0 ∧ b0GradedHom (tS 1) = 0 ∧
      b0GradedHom (tS 2) = MvPolynomial.X 0 ∧
      b0GradedHom (tS 3) = 0 ∧ b0GradedHom (tS 4) = MvPolynomial.X 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change b0Eval (scrollGen 0) = 0; simp [b0Eval, scrollGen]
  · change b0Eval (scrollGen 1) = 0; simp [b0Eval, scrollGen]
  · change b0Eval (scrollGen 2) = MvPolynomial.X 0; simp [b0Eval, scrollGen]
  · change b0Eval (scrollGen 3) = 0; simp [b0Eval, scrollGen]
  · change b0Eval (scrollGen 4) = MvPolynomial.X 1; simp [b0Eval, scrollGen]

lemma p1_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (projGrading 1)).toIdeal ≤
      Ideal.span (Set.range (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → Poly2)) := by
  intro p hp
  have hp0 : p.coeff 0 = 0 := by
    have hc : (DirectSum.decompose (projGrading 1) p 0 : Poly2) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (projGrading 1) p).mp hp
    have hsum := congrArg (MvPolynomial.coeff 0)
      (DirectSum.sum_support_decompose (projGrading 1) p).symm
    rw [hsum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : n = 0
    · subst hn; rw [hc, MvPolynomial.coeff_zero]
    · by_contra hne
      have hdeg := (DirectSum.decompose (projGrading 1) p n).2 hne
      simp only [Finsupp.weight_apply, Finsupp.sum_zero_index] at hdeg
      exact hn hdeg.symm
  classical
  have hps : p = ∑ u ∈ p.support, MvPolynomial.monomial u (p.coeff u) := p.as_sum
  rw [hps]
  refine Ideal.sum_mem _ fun u _ => ?_
  by_cases hu0 : u = 0
  · subst hu0
    have hz : p.coeff 0 = 0 := hp0
    rw [hz, map_zero]; exact Ideal.zero_mem _
  · have hex : 0 < u 0 ∨ 0 < u 1 := by
      by_contra h; push Not at h
      apply hu0; ext j
      fin_cases j
      · exact Nat.eq_zero_of_le_zero h.1
      · exact Nat.eq_zero_of_le_zero h.2
    rcases hex with h | h
    · have hfac : MvPolynomial.monomial u (p.coeff u) =
          MvPolynomial.X 0 * MvPolynomial.monomial (u - Finsupp.single 0 1) (p.coeff u) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h)]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
    · have hfac : MvPolynomial.monomial u (p.coeff u) =
          MvPolynomial.X 1 * MvPolynomial.monomial (u - Finsupp.single 1 1) (p.coeff u) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
          add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h)]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)

noncomputable def p1Den : Fin 2 → Poly2 := ![MvPolynomial.X 0, MvPolynomial.X 1]

lemma p1Den_mem (i : Fin 2) : p1Den i ∈ projGrading 1 1 := by
  fin_cases i <;> exact MvPolynomial.isHomogeneous_X ℂ _

noncomputable abbrev p1OpenCover : projectiveLine.OpenCover where
  I₀ := Fin 2
  X i := Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading 1) (p1Den i)))
  f i := Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i) zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i =>
      (inferInstance : IsOpenImmersion (Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i)
        zero_lt_one))⟩
    have htop := Proj.iSup_basicOpen_eq_top (projGrading 1) p1Den p1_irrelevant_le_span
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (htop.ge (Set.mem_univ x))
    have hmem : x ∈ Set.range
        (Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i) zero_lt_one).base := by
      change x ∈ ((Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i)
        zero_lt_one).opensRange).carrier
      rw [Proj.opensRange_awayι]; exact hi
    obtain ⟨y, hy⟩ := hmem
    exact ⟨i, y, hy⟩

lemma awayι_projMap_toC
    {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (q : scrollGrading →+*ᵍ 𝒜)
    (hq : ∀ n : ℕ, ∀ b ∈ 𝒜 n, ∃ a ∈ scrollGrading n, q a = b)
    (hqC : ∀ c : ℂ, q (algebraMap ℂ RScroll c) = algebraMap ℂ A c)
    (s4 : MvPolynomial (Fin 5) ℂ) (hs4 : s4 ∈ projGrading 4 1) :
    Proj.awayι 𝒜 (q (scrollQuotHom s4)) (q.map_mem (scrollQuotHom.map_mem hs4)) zero_lt_one ≫
      Proj.map q (irrelevant_le_of_graded_surj q hq) ≫ πF1 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers (q (scrollQuotHom s4)))).comp (algebraMap ℂ (𝒜 0)))) := by
  rw [Proj.awayι_comp_map_assoc q (irrelevant_le_of_graded_surj q hq) zero_lt_one
      (scrollQuotHom s4) (scrollQuotHom.map_mem hs4)]
  have h2 : Proj.awayι scrollGrading (scrollQuotHom s4) (scrollQuotHom.map_mem hs4)
      zero_lt_one ≫ πF1 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom scrollGrading
          (Submonoid.powers (scrollQuotHom s4))).comp (algebraMap ℂ (scrollGrading 0)))) :=
    (Category.assoc _ _ _).trans
      (basicOpenIsoSpec_inv_over_C s4 hs4 _ (scrollQuotHom.map_mem hs4) rfl)
  rw [h2, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have hs0 : q 1 ∈ Submonoid.powers (q (scrollQuotHom s4)) :=
    ⟨0, by dsimp only; rw [pow_zero, map_one]⟩
  have hv1 : (HomogeneousLocalization.Away.map q (scrollQuotHom s4)
      (HomogeneousLocalization.fromZeroRingHom scrollGrading
        (Submonoid.powers (scrollQuotHom s4))
        (algebraMap ℂ (scrollGrading 0) c))).val =
      Localization.mk (q (algebraMap ℂ RScroll c)) ⟨q 1, hs0⟩ := rfl
  have hv2 : (HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (q (scrollQuotHom s4))) (algebraMap ℂ (𝒜 0) c)).val =
      Localization.mk (algebraMap ℂ A c) 1 := rfl
  dsimp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
  refine hv1.trans (Eq.trans ?_ hv2.symm)
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [OneMemClass.coe_one]
  simp only [map_one, one_mul, hqC c]

lemma ιB0_over_C : projectiveLineToC = ιB0 ≫ πF1 := by
  refine p1OpenCover.hom_ext _ _ fun i => ?_
  have hstep : ∀ (s4 : MvPolynomial (Fin 5) ℂ) (hs4 : s4 ∈ projGrading 4 1)
      (t : Poly2) (ht : t ∈ projGrading 1 1) (heq : b0GradedHom (scrollQuotHom s4) = t),
      Proj.awayι (projGrading 1) t ht zero_lt_one ≫ projectiveLineToC =
        Proj.awayι (projGrading 1) t ht zero_lt_one ≫ ιB0 ≫ πF1 := by
    intro s4 hs4 t ht heq
    subst heq
    have ha := awayι_projMap_toC b0GradedHom b0GradedHom_surj
      (fun c => MvPolynomial.aeval_C _ c) s4 hs4
    unfold ιB0; rw [ha]
    change Proj.awayι (projGrading 1) (b0GradedHom (scrollQuotHom s4)) ht zero_lt_one ≫
      (Proj.toSpecZero (projGrading 1) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (projGrading 1 0)))) = _
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]; rfl
  have h2 : scrollQuotHom (MvPolynomial.X 2) = tS 2 :=
      Subtype.ext (MvPolynomial.aeval_X scrollGen 2)
  have h4 : scrollQuotHom (MvPolynomial.X 4) = tS 4 :=
      Subtype.ext (MvPolynomial.aeval_X scrollGen 4)
  fin_cases i
  · exact hstep (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2) _ (p1Den_mem 0)
      ((congrArg b0GradedHom h2).trans b0GradedHom_tS.2.2.1)
  · exact hstep (MvPolynomial.X 4) (MvPolynomial.isHomogeneous_X ℂ 4) _ (p1Den_mem 1)
      ((congrArg b0GradedHom h4).trans b0GradedHom_tS.2.2.2.2)

/-- Second boundary component `B₁ = S`, the smooth conic `Proj ℂ[w₀², w₀ w₁, w₁²] ≅ ℙ¹_ℂ`. -/
def p2W : Fin 2 → ℕ := ![1, 1]

noncomputable def conicGen : Fin 3 → Poly2 :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2]

lemma conicGen_wHomog (i : Fin 3) :
    MvPolynomial.IsWeightedHomogeneous p2W (conicGen i) 2 := by
  have h0 : MvPolynomial.IsWeightedHomogeneous p2W (MvPolynomial.X 0 : Poly2) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p2W 0
  have h1 : MvPolynomial.IsWeightedHomogeneous p2W (MvPolynomial.X 1 : Poly2) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ p2W 1
  fin_cases i
  · change MvPolynomial.IsWeightedHomogeneous p2W (MvPolynomial.X 0 ^ 2) (1 + 1)
    rw [sq]; exact h0.mul h0
  · change MvPolynomial.IsWeightedHomogeneous p2W (MvPolynomial.X 0 * MvPolynomial.X 1) (1 + 1)
    exact h0.mul h1
  · change MvPolynomial.IsWeightedHomogeneous p2W (MvPolynomial.X 1 ^ 2) (1 + 1)
    rw [sq]; exact h1.mul h1

noncomputable abbrev RConic : Type :=
  (MvPolynomial.aeval (R := ℂ) conicGen).range

noncomputable abbrev conicGrading : ℕ → Submodule ℂ RConic :=
  rangeGrading p2W conicGen 2

noncomputable instance instConicGradedAlgebra : GradedAlgebra conicGrading :=
  rangeGradedAlgebra (by norm_num : 0 < 2) conicGen_wHomog

noncomputable def cG (i : Fin 3) : RConic :=
  ⟨conicGen i, ⟨MvPolynomial.X i, by simp⟩⟩

lemma cG_mem (i : Fin 3) : cG i ∈ conicGrading 1 := by
  change MvPolynomial.IsWeightedHomogeneous p2W (conicGen i) (2 * 1)
  simpa using conicGen_wHomog i

lemma cG_rel : cG 0 * cG 2 = cG 1 ^ 2 := by
  apply Subtype.ext; change conicGen 0 * conicGen 2 = conicGen 1 ^ 2
  simp only [conicGen, Matrix.cons_val]; ring

noncomputable abbrev B1Scheme : Scheme.{0} := Proj conicGrading

noncomputable def b1Eval : P4 →ₐ[ℂ] Poly2 :=
  MvPolynomial.aeval ![1, 0, MvPolynomial.X 0, MvPolynomial.X 1]

lemma b1Eval_scrollGen_mem (i : Fin 5) :
    b1Eval (scrollGen i) ∈ (MvPolynomial.aeval (R := ℂ) conicGen).range := by
  fin_cases i
  · exact ⟨MvPolynomial.X 0, by simp [b1Eval, scrollGen, conicGen]⟩
  · exact ⟨MvPolynomial.X 1, by simp [b1Eval, scrollGen, conicGen]⟩
  · exact ⟨MvPolynomial.X 2, by simp [b1Eval, scrollGen, conicGen]⟩
  · exact ⟨0, by simp [b1Eval, scrollGen]⟩
  · exact ⟨0, by simp [b1Eval, scrollGen]⟩

lemma b1Eval_range (x : RScroll) : b1Eval x.val ∈ (MvPolynomial.aeval (R := ℂ) conicGen).range := by
  obtain ⟨f, hf⟩ := x.2
  suffices ∀ g : MvPolynomial (Fin 5) ℂ,
      b1Eval (MvPolynomial.aeval scrollGen g) ∈ (MvPolynomial.aeval (R := ℂ) conicGen).range by
    rw [← hf]; exact this f
  intro g; induction g using MvPolynomial.induction_on with
  | C c =>
    change b1Eval (MvPolynomial.aeval scrollGen (algebraMap ℂ _ c)) ∈ _
    rw [AlgHom.commutes, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    rw [map_add, map_add]; exact Subalgebra.add_mem (MvPolynomial.aeval (R :=
      ℂ) conicGen).range hp hq
  | mul_X p i ih =>
    rw [map_mul, map_mul]
    have hx : MvPolynomial.aeval (R := ℂ) scrollGen (MvPolynomial.X i) = scrollGen i :=
      MvPolynomial.aeval_X scrollGen i
    rw [hx]; exact Subalgebra.mul_mem _ ih (b1Eval_scrollGen_mem i)

noncomputable def b1RingHom : RScroll →+* RConic where
  toFun x := ⟨b1Eval x.val, b1Eval_range x⟩
  map_one' := Subtype.ext (map_one b1Eval)
  map_mul' x y := Subtype.ext (map_mul b1Eval x.val y.val)
  map_zero' := Subtype.ext (map_zero b1Eval)
  map_add' x y := Subtype.ext (map_add b1Eval x.val y.val)

lemma b1RingHom_tS :
    b1RingHom (tS 0) = cG 0 ∧ b1RingHom (tS 1) = cG 1 ∧ b1RingHom (tS 2) = cG 2 ∧
      b1RingHom (tS 3) = 0 ∧ b1RingHom (tS 4) = 0 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change b1Eval (scrollGen 0) = conicGen 0; simp [b1Eval, scrollGen, conicGen]
  · change b1Eval (scrollGen 1) = conicGen 1; simp [b1Eval, scrollGen, conicGen]
  · change b1Eval (scrollGen 2) = conicGen 2; simp [b1Eval, scrollGen, conicGen]
  · change b1Eval (scrollGen 3) = 0; simp [b1Eval, scrollGen]
  · change b1Eval (scrollGen 4) = 0; simp [b1Eval, scrollGen]

noncomputable def b1GradedHom : scrollGrading →+*ᵍ conicGrading where
  toRingHom := b1RingHom
  map_mem := by
    intro n b hb
    obtain ⟨f, hf, rfl⟩ := scrollQuotHom_surj n b hb
    have hcomp : b1RingHom.comp scrollQuotHom.toRingHom =
        (rangeQuotHom (by norm_num : 0 < 2) conicGen_wHomog).toRingHom.comp
          (MvPolynomial.aeval
            ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
            MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; apply Subtype.ext
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
        change b1Eval (MvPolynomial.aeval scrollGen (algebraMap ℂ _ c)) =
          MvPolynomial.aeval conicGen (algebraMap ℂ _ c)
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
      · intro i; apply Subtype.ext
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
        fin_cases i
        · change b1Eval (MvPolynomial.aeval scrollGen (MvPolynomial.X 0)) =
            MvPolynomial.aeval conicGen (MvPolynomial.X 0)
          simp [b1Eval, scrollGen, conicGen]
        · change b1Eval (MvPolynomial.aeval scrollGen (MvPolynomial.X 1)) =
            MvPolynomial.aeval conicGen (MvPolynomial.X 1)
          simp [b1Eval, scrollGen, conicGen]
        · change b1Eval (MvPolynomial.aeval scrollGen (MvPolynomial.X 2)) =
            MvPolynomial.aeval conicGen (MvPolynomial.X 2)
          simp [b1Eval, scrollGen, conicGen]
        · change b1Eval (MvPolynomial.aeval scrollGen (MvPolynomial.X 3)) =
            MvPolynomial.aeval conicGen 0
          simp [b1Eval, scrollGen]
        · change b1Eval (MvPolynomial.aeval scrollGen (MvPolynomial.X 4)) =
            MvPolynomial.aeval conicGen 0
          simp [b1Eval, scrollGen]
    have hval : b1RingHom (scrollQuotHom f) =
        (rangeQuotHom (by norm_num : 0 < 2) conicGen_wHomog)
          (MvPolynomial.aeval
            (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
              Fin 5 → MvPolynomial (Fin 3) ℂ) f) :=
      congrArg (fun φ => φ f) hcomp
    rw [hval]
    refine (rangeQuotHom (by norm_num : 0 < 2) conicGen_wHomog).map_mem ?_
    classical
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem (projGrading 2 n) fun u hu => ?_
    have hud : (Finsupp.weight 1) u = n := hf (MvPolynomial.mem_support_iff.mp hu)
    let img3 : Fin 5 → MvPolynomial (Fin 3) ℂ :=
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0]
    have hterm3 : MvPolynomial.aeval img3 (MvPolynomial.monomial u (f.coeff u)) =
        MvPolynomial.C (f.coeff u) * ∏ x ∈ u.support, img3 x ^ u x := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
      congr 1; exact Finset.prod_congr rfl fun x _ => by rw [map_pow, MvPolynomial.aeval_X]
    change MvPolynomial.aeval img3 (MvPolynomial.monomial u (f.coeff u)) ∈ projGrading 2 n
    rw [hterm3]
    by_cases hz : u 3 ≠ 0 ∨ u 4 ≠ 0
    · have hp0 : (∏ x ∈ u.support, img3 x ^ u x) = 0 := by
        rcases hz with h | h
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [img3, zero_pow h])
        · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [img3, zero_pow h])
      rw [hp0, mul_zero]; exact Submodule.zero_mem _
    · push Not at hz
      rcases hz with ⟨hu3, hu4⟩
      have hprod : (∏ x ∈ u.support, img3 x ^ u x) =
          MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1 * MvPolynomial.X 2 ^ u 2 := by
        have h1 : u.prod (fun x e => img3 x ^ e) = ∏ x : Fin 5, img3 x ^ u x :=
          Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _)
        change u.prod (fun x e => img3 x ^ e) = _
        rw [h1, Fin.prod_univ_five]
        simp [img3, hu3, hu4, mul_assoc]
      have hn_eq : u 0 + u 1 + u 2 = n := by
        rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset u (Finset.subset_univ _) _
          (fun _ _ => rfl), Fin.sum_univ_five] at hud
        simpa [hu3, hu4, add_assoc] using hud
      rw [hprod, ← hn_eq, ← zero_add (u 0 + u 1 + u 2)]
      refine (MvPolynomial.isHomogeneous_C (Fin 3) (f.coeff u)).mul ?_
      simpa [add_assoc] using (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow (u 0)).mul
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow (u 1))).mul
        ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (u 2))

lemma b1GradedHom_surj :
    ∀ n : ℕ, ∀ b ∈ conicGrading n, ∃ a ∈ scrollGrading n, b1GradedHom a = b := by
  intro n b hb
  obtain ⟨f, hf, rfl⟩ := rangeQuotHom_graded_surj (by norm_num : 0 < 2) conicGen_wHomog n b hb
  let lift : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hlift : lift f ∈ projGrading 4 n := by
    classical
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem (projGrading 4 n) fun u hu => ?_
    have hud : u 0 + u 1 + u 2 = n := by
      have h := hf (MvPolynomial.mem_support_iff.mp hu)
      rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset u (Finset.subset_univ _) _
        (fun _ _ => rfl)] at h
      simpa [Fin.sum_univ_three, add_assoc] using h
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
      Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow,
      ← hud, ← zero_add (u 0 + u 1 + u 2)]
    refine (MvPolynomial.isHomogeneous_C (Fin 5) (f.coeff u)).mul ?_
    simpa [lift, mul_assoc] using (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 5)).pow (u 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 5)).pow (u 1))).mul
      ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 5)).pow (u 2))
  refine ⟨scrollQuotHom (lift f), scrollQuotHom.map_mem hlift, Subtype.ext ?_⟩
  have hid : (b1Eval.comp (MvPolynomial.aeval scrollGen)).comp lift =
      MvPolynomial.aeval conicGen := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [lift, b1Eval, scrollGen, conicGen]
  exact congrArg (fun φ => φ f) hid

noncomputable def ιB1 : B1Scheme ⟶ F1 :=
  Proj.map b1GradedHom (irrelevant_le_of_graded_surj b1GradedHom b1GradedHom_surj)

lemma closedImm_ιB1 : IsClosedImmersion ιB1 :=
  isClosedImmersion_projMap b1GradedHom b1GradedHom_surj

/-! ### Isomorphism `B1Scheme ≅ ℙ¹_ℂ` over `Spec ℂ` -/

noncomputable abbrev Poly1 : Type := MvPolynomial (Fin 1) ℂ

noncomputable def b1Den : Fin 2 → RConic := ![cG 0, cG 2]

lemma b1Den_mem (i : Fin 2) : b1Den i ∈ conicGrading 1 := by
  fin_cases i <;> exact cG_mem _

lemma b1_covers (x : B1Scheme) :
    ∃ i : Fin 2, x ∈ Proj.basicOpen conicGrading (b1Den i) := by
  by_contra hall; push Not at hall
  have h0 : cG 0 ∈ x.asHomogeneousIdeal := by by_contra h; exact hall 0 h
  have h2 : cG 2 ∈ x.asHomogeneousIdeal := by by_contra h; exact hall 1 h
  have h1 : cG 1 ∈ x.asHomogeneousIdeal :=
    x.isPrime.mem_of_pow_mem 2 (cG_rel ▸ Ideal.mul_mem_right _ _ h0)
  refine x.not_irrelevant_le (irrelevant_le_of_gens_mem (by norm_num : 0 < 2) conicGen_wHomog
    instConicGradedAlgebra
    x.asHomogeneousIdeal fun j => ?_)
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

noncomputable abbrev b1OpenCover : B1Scheme.OpenCover where
  I₀ := Fin 2
  X i := Spec (CommRingCat.of (HomogeneousLocalization.Away conicGrading (b1Den i)))
  f i := Proj.awayι conicGrading (b1Den i) (b1Den_mem i) zero_lt_one
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨i, hi⟩ := b1_covers x
    have hmem : x ∈ Set.range
        (Proj.awayι conicGrading (b1Den i) (b1Den_mem i) zero_lt_one).base := by
      change x ∈ ((Proj.awayι conicGrading (b1Den i) (b1Den_mem i) zero_lt_one).opensRange :
        Set B1Scheme)
      rw [Proj.opensRange_awayι]; exact hi
    obtain ⟨y, hy⟩ := hmem
    exact ⟨i, y, hy⟩

noncomputable def b1Coord (i : Fin 2) :
    HomogeneousLocalization.Away conicGrading (b1Den i) :=
  mkAway conicGrading (b1Den_mem i) 1 (cG 1) (cG_mem 1)

noncomputable def b1AwayEquiv :
    ∀ i : Fin 2, Poly1 ≃+* HomogeneousLocalization.Away conicGrading (b1Den i)
  | 0 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom conicGrading
      (Submonoid.powers (b1Den 0))).comp (algebraMap ℂ (conicGrading 0))
    have h11 : b1Coord 0 * b1Coord 0 =
        mkAway conicGrading (b1Den_mem 0) 1 (cG 2) (cG_mem 2) :=
      mkAway_ratio_mul conicGrading (b1Den_mem 0) (cG_mem 1) (cG_mem 1) (cG_mem 2)
        (by change cG 1 * cG 1 = cG 2 * cG 0; rw [← sq, ← cG_rel, mul_comm])
    refine awayRingEquiv (by norm_num : 0 < 2) conicGen_wHomog instConicGradedAlgebra
      (b1Den 0) (b1Den_mem 0) (fun _ => b1Coord 0) ?_ ![1, MvPolynomial.X 0] ?_ ?_
    · intro j; fin_cases j
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH _ 1 = _
          rw [map_one]; exact (mkAway_self conicGrading (b1Den_mem 0)).symm⟩
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH _ _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr conicGrading _ rfl rfl _ _⟩
      · exact ⟨MvPolynomial.X 0 ^ 2, by
          change MvPolynomial.eval₂Hom cH _ _ = _
          rw [sq, map_mul, MvPolynomial.eval₂Hom_X']
          exact h11.trans (mkAway_congr conicGrading _ rfl rfl _ _)⟩
    · change MvPolynomial.aeval _ (conicGen 0) = 1; simp [conicGen]
    · intro j; fin_cases j
      · exact ⟨cG 1, cG_mem 1, rfl, by
          change MvPolynomial.aeval _ (conicGen 1) = _; simp [conicGen]⟩
  | 1 => by
    let cH := (HomogeneousLocalization.fromZeroRingHom conicGrading
      (Submonoid.powers (b1Den 1))).comp (algebraMap ℂ (conicGrading 0))
    have h11 : b1Coord 1 * b1Coord 1 =
        mkAway conicGrading (b1Den_mem 1) 1 (cG 0) (cG_mem 0) :=
      mkAway_ratio_mul conicGrading (b1Den_mem 1) (cG_mem 1) (cG_mem 1) (cG_mem 0)
        (by change cG 1 * cG 1 = cG 0 * cG 2; rw [← sq, ← cG_rel])
    refine awayRingEquiv (by norm_num : 0 < 2) conicGen_wHomog instConicGradedAlgebra
      (b1Den 1) (b1Den_mem 1) (fun _ => b1Coord 1) ?_ ![MvPolynomial.X 0, 1] ?_ ?_
    · intro j; fin_cases j
      · exact ⟨MvPolynomial.X 0 ^ 2, by
          change MvPolynomial.eval₂Hom cH _ _ = _
          rw [sq, map_mul, MvPolynomial.eval₂Hom_X']
          exact h11.trans (mkAway_congr conicGrading _ rfl rfl _ _)⟩
      · exact ⟨MvPolynomial.X 0, by
          change MvPolynomial.eval₂Hom cH _ _ = _
          rw [MvPolynomial.eval₂Hom_X']; exact mkAway_congr conicGrading _ rfl rfl _ _⟩
      · exact ⟨1, by
          change MvPolynomial.eval₂Hom cH _ 1 = _
          rw [map_one]; exact (mkAway_self conicGrading (b1Den_mem 1)).symm⟩
    · change MvPolynomial.aeval _ (conicGen 2) = 1; simp [conicGen]
    · intro j; fin_cases j
      · exact ⟨cG 1, cG_mem 1, rfl, by
          change MvPolynomial.aeval _ (conicGen 1) = _; simp [conicGen]⟩

noncomputable def p1Coord (i : Fin 2) :
    HomogeneousLocalization.Away (projGrading 1) (p1Den i) :=
  match i with
  | 0 => mkAway (projGrading 1) (p1Den_mem 0) 1 (MvPolynomial.X 1) (p1Den_mem 1)
  | 1 => mkAway (projGrading 1) (p1Den_mem 1) 1 (MvPolynomial.X 0) (p1Den_mem 0)

noncomputable def p1AwayHom (i : Fin 2) :
    Poly1 →+* HomogeneousLocalization.Away (projGrading 1) (p1Den i) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (projGrading 1)
      (Submonoid.powers (p1Den i))).comp (algebraMap ℂ (projGrading 1 0)))
    (fun _ => p1Coord i)

lemma p1AwayHom_surj (i : Fin 2) (pt : Fin 2 → Poly1)
    (hpt : pt = if i = 0 then ![1, MvPolynomial.X 0] else ![MvPolynomial.X 0, 1])
    (hpt_den : MvPolynomial.aeval pt (p1Den i) = 1)
    (hunit : ∀ y : Submonoid.powers (p1Den i),
      IsUnit ((MvPolynomial.aeval pt).toRingHom (y : Poly2))) :
    Function.Surjective (p1AwayHom i) := fun z => by
  let cHom : ℂ →+* HomogeneousLocalization.Away (projGrading 1) (p1Den i) :=
    (HomogeneousLocalization.fromZeroRingHom (projGrading 1)
      (Submonoid.powers (p1Den i))).comp (algebraMap ℂ (projGrading 1 0))
  let φ := p1AwayHom i
  have hφC : ∀ c : ℂ, p1AwayHom i (MvPolynomial.C c) = cHom c :=
    fun c => MvPolynomial.eval₂Hom_C _ _ c
  have hφX : p1AwayHom i (MvPolynomial.X 0) = p1Coord i := MvPolynomial.eval₂Hom_X' _ _ 0
  obtain ⟨locLift, hliftS⟩ : ∃ g : Localization.Away (p1Den i) →+* Poly1,
      ∀ x : Poly2, g (algebraMap Poly2 (Localization.Away (p1Den i)) x) =
        MvPolynomial.aeval pt x :=
    ⟨IsLocalization.lift hunit, IsLocalization.lift_eq hunit⟩
  exact (by
    refine ⟨locLift z.val, ?_⟩
    induction z using Quotient.inductionOn' with
    | h nd =>
      obtain ⟨r, hr⟩ := nd.den_mem
      dsimp only at hr
      have hden_ne : nd.den.1 ≠ 0 := by
        rw [← hr]; refine pow_ne_zero r ?_; fin_cases i <;> exact MvPolynomial.X_ne_zero _
      have hden_r : nd.den.1 ∈ projGrading 1 r := by
        rw [← hr]; simpa using SetLike.pow_mem_graded r (p1Den_mem i)
      have hnum : nd.num.1.IsHomogeneous r :=
        (DirectSum.degree_eq_of_mem_mem (projGrading 1) nd.den.2 hden_r hden_ne) ▸ nd.num.2
      have hmr : p1Den i ^ r ∈ Submonoid.powers (p1Den i) := ⟨r, rfl⟩
      have hval_eq : (HomogeneousLocalization.mk nd).val =
          Localization.mk nd.num.1 ⟨p1Den i ^ r, hmr⟩ := by
        rw [HomogeneousLocalization.val_mk]; simp only [hr]
      have hlift_eq : locLift (HomogeneousLocalization.mk nd).val =
          MvPolynomial.aeval pt nd.num.1 := by
        have h1 : (MvPolynomial.aeval pt).toRingHom (p1Den i ^ r) = 1 := by
          rw [map_pow]; change (MvPolynomial.aeval pt (p1Den i)) ^ r = 1; rw [hpt_den, one_pow]
        have hmul : Localization.mk nd.num.1 ⟨p1Den i ^ r, hmr⟩ *
            algebraMap Poly2 (Localization.Away (p1Den i)) (p1Den i ^ r) =
            algebraMap Poly2 (Localization.Away (p1Den i)) nd.num.1 := by
          change Localization.mk nd.num.1 ⟨p1Den i ^ r, hmr⟩ *
              Localization.mk (p1Den i ^ r) 1 = Localization.mk nd.num.1 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by dsimp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
        have hs := congrArg locLift hmul
        rw [map_mul, hliftS, hliftS] at hs
        have h1' : MvPolynomial.aeval pt (p1Den i ^ r) = 1 := h1
        rw [hval_eq]; rwa [h1', mul_one] at hs
      change φ (locLift (HomogeneousLocalization.mk nd).val) = HomogeneousLocalization.mk nd
      rw [hlift_eq]; apply HomogeneousLocalization.val_injective; rw [hval_eq]
      classical
      have hterm : ∀ u ∈ nd.num.1.support,
          (φ (MvPolynomial.aeval pt (MvPolynomial.monomial u (nd.num.1.coeff u)))).val =
            Localization.mk (MvPolynomial.monomial u (nd.num.1.coeff u)) ⟨p1Den i ^ r, hmr⟩ := by
        intro u hu
        have hur : u 0 + u 1 = r := by
          have h := hnum (MvPolynomial.mem_support_iff.mp hu)
          rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset u (Finset.subset_univ _) _
            (fun _ _ => rfl)] at h
          simpa [Fin.sum_univ_two] using h
        have hvc : (φ (algebraMap ℂ Poly1 (nd.num.1.coeff u))).val =
            Localization.mk (MvPolynomial.C (nd.num.1.coeff u)) 1 := by
          change (p1AwayHom i (MvPolynomial.C (nd.num.1.coeff u))).val = _; rw [hφC]; rfl
        have hvx : ∀ e : ℕ, (φ (MvPolynomial.X 0 ^ e)).val = (p1Coord i).val ^ e := fun e => by
          rw [map_pow, hφX]
          induction e with
          | zero => simp [HomogeneousLocalization.val_one]
          | succ m ihm => rw [pow_succ, HomogeneousLocalization.val_mul, ihm, pow_succ]
        let ev : Poly2 →+* Poly1 := (MvPolynomial.aeval pt).toRingHom
        change (φ (ev (MvPolynomial.monomial u (nd.num.1.coeff u)))).val = _
        have hevC : ev (MvPolynomial.C (nd.num.1.coeff u)) =
            algebraMap ℂ Poly1 (nd.num.1.coeff u) := MvPolynomial.aeval_C pt _
        have hevX : ∀ j : Fin 2, ev (MvPolynomial.X j) = pt j := MvPolynomial.aeval_X pt
        rw [MvPolynomial.monomial_eq, ev.map_mul, hevC,
          Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_two, ev.map_mul, ev.map_pow, ev.map_pow, hevX 0, hevX 1]
        have hm1 : p1Den i ^ 1 ∈ Submonoid.powers (p1Den i) := ⟨1, rfl⟩
        fin_cases i
        · have hpt0 : pt = ![1, MvPolynomial.X 0] := hpt.trans (if_pos rfl)
          have hvx0 : (φ (MvPolynomial.X 0 ^ u 1)).val = (p1Coord 0).val ^ u 1 := hvx (u 1)
          rw [hpt0]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [one_pow, one_mul, map_mul, HomogeneousLocalization.val_mul, hvc, hvx0]
          have h0 : (p1Coord 0).val = Localization.mk (MvPolynomial.X 1) ⟨p1Den 0 ^ 1, hm1⟩ := rfl
          have hmu : p1Den 0 ^ u 1 ∈ Submonoid.powers (p1Den 0) := ⟨u 1, rfl⟩
          have hvp : (p1Coord 0).val ^ u 1 =
              Localization.mk (MvPolynomial.X 1 ^ u 1) ⟨p1Den 0 ^ u 1, hmu⟩ := by
            rw [h0, Localization.mk_pow]; simp [pow_one]
          rw [hvp, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          have hd0 : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → Poly2)
              ⟨0, Nat.zero_lt_two⟩ = MvPolynomial.X 0 := rfl
          dsimp only [OneMemClass.coe_one]
          simp only [one_mul, p1Den, hd0, Matrix.cons_val_zero, ← hur, pow_add]; ring
        · have hpt1 : pt = ![MvPolynomial.X 0, 1] :=
            hpt.trans (if_neg Fin.zero_ne_one.symm)
          have hvx1 : (φ (MvPolynomial.X 0 ^ u 0)).val = (p1Coord 1).val ^ u 0 := hvx (u 0)
          rw [hpt1]
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [one_pow, mul_one, map_mul, HomogeneousLocalization.val_mul, hvc, hvx1]
          have h0 : (p1Coord 1).val = Localization.mk (MvPolynomial.X 0) ⟨p1Den 1 ^ 1, hm1⟩ := rfl
          have hmu : p1Den 1 ^ u 0 ∈ Submonoid.powers (p1Den 1) := ⟨u 0, rfl⟩
          have hvp : (p1Coord 1).val ^ u 0 =
              Localization.mk (MvPolynomial.X 0 ^ u 0) ⟨p1Den 1 ^ u 0, hmu⟩ := by
            rw [h0, Localization.mk_pow]; simp [pow_one]
          rw [hvp, Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff,
            Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          have hd1 : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → Poly2)
              ⟨1, Nat.one_lt_two⟩ = MvPolynomial.X 1 := rfl
          dsimp only [OneMemClass.coe_one]
          simp only [one_mul, p1Den, hd1, Matrix.cons_val_one, Matrix.cons_val_zero,
            ← hur, pow_add]; ring
      have hval_sum : ∀ (F : Finset (Fin 2 →₀ ℕ)),
          (∀ u ∈ F, (φ (MvPolynomial.aeval pt (MvPolynomial.monomial u (nd.num.1.coeff u)))).val =
            Localization.mk (MvPolynomial.monomial u (nd.num.1.coeff u)) ⟨p1Den i ^ r, hmr⟩) →
          (∑ u ∈ F, φ (MvPolynomial.aeval pt (MvPolynomial.monomial u (nd.num.1.coeff u)))).val =
            Localization.mk (∑ u ∈ F, MvPolynomial.monomial u (nd.num.1.coeff u))
              ⟨p1Den i ^ r, hmr⟩ := by
        intro F; induction F using Finset.induction_on with
        | empty => intro _; simp [HomogeneousLocalization.val_zero, Localization.mk_zero]
        | insert u F huF ih =>
          intro ht
          rw [Finset.sum_insert huF, Finset.sum_insert huF, HomogeneousLocalization.val_add,
            ht u (Finset.mem_insert_self u F),
            ih (fun v hv => ht v (Finset.mem_insert_of_mem hv)), Localization.add_mk_self]
      have hres := hval_sum nd.num.1.support hterm
      rw [← map_sum, ← map_sum, ← nd.num.1.as_sum] at hres
      exact hres)

lemma p1AwayHom_bijective (i : Fin 2) : Function.Bijective (p1AwayHom i) := by
  let cHom : ℂ →+* HomogeneousLocalization.Away (projGrading 1) (p1Den i) :=
    (HomogeneousLocalization.fromZeroRingHom (projGrading 1)
      (Submonoid.powers (p1Den i))).comp (algebraMap ℂ (projGrading 1 0))
  let pt : Fin 2 → Poly1 := if i = 0 then ![1, MvPolynomial.X 0] else ![MvPolynomial.X 0, 1]
  have hφC : ∀ c : ℂ, p1AwayHom i (MvPolynomial.C c) = cHom c :=
    fun c => MvPolynomial.eval₂Hom_C _ _ c
  let φ := p1AwayHom i
  have hφX : p1AwayHom i (MvPolynomial.X 0) = p1Coord i := MvPolynomial.eval₂Hom_X' _ _ 0
  have hpt_den : MvPolynomial.aeval pt (p1Den i) = 1 := by
    fin_cases i <;> exact MvPolynomial.aeval_X pt _
  have hpt_oth : MvPolynomial.aeval pt (p1Den (1 - i)) = MvPolynomial.X 0 := by
    fin_cases i <;> exact MvPolynomial.aeval_X pt _
  have hunit : ∀ y : Submonoid.powers (p1Den i),
      IsUnit ((MvPolynomial.aeval pt).toRingHom (y : Poly2)) := by
    rintro ⟨_, r, rfl⟩
    have h1 : (MvPolynomial.aeval pt).toRingHom (p1Den i ^ r) = 1 := by
      rw [map_pow]; exact (congrArg (· ^ r) hpt_den).trans (one_pow r)
    rw [h1]; exact isUnit_one
  obtain ⟨locLift, hlift⟩ : ∃ g : Localization.Away (p1Den i) →+* Poly1,
      ∀ x : Poly2, g (algebraMap Poly2 (Localization.Away (p1Den i)) x) =
        MvPolynomial.aeval pt x :=
    ⟨IsLocalization.lift hunit, IsLocalization.lift_eq hunit⟩
  have hX : locLift (p1Coord i).val = MvPolynomial.X 0 := by
    have hmul : (p1Coord i).val * algebraMap Poly2 (Localization.Away (p1Den i)) (p1Den i) =
        algebraMap Poly2 (Localization.Away (p1Den i)) (p1Den (1 - i)) := by
      have hm1 : p1Den i ^ 1 ∈ Submonoid.powers (p1Den i) := ⟨1, rfl⟩
      have hv : (p1Coord i).val = Localization.mk (p1Den (1 - i)) ⟨p1Den i ^ 1, hm1⟩ := by
        fin_cases i <;> rfl
      rw [hv]
      change Localization.mk (p1Den (1 - i)) ⟨p1Den i ^ 1, hm1⟩ *
          Localization.mk (p1Den i) 1 = Localization.mk (p1Den (1 - i)) 1
      rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by dsimp only [Submonoid.coe_mul, OneMemClass.coe_one]; ring⟩
    have hl := congrArg locLift hmul
    rw [map_mul, hlift, hlift] at hl
    change locLift (p1Coord i).val * MvPolynomial.aeval pt (p1Den i) =
      MvPolynomial.aeval pt (p1Den (1 - i)) at hl
    rw [hpt_den, mul_one, hpt_oth] at hl
    exact hl
  have hC : ∀ c : ℂ, locLift (cHom c).val = MvPolynomial.C c := fun c => by
    have hv : (cHom c).val =
        algebraMap Poly2 (Localization.Away (p1Den i)) (MvPolynomial.C c) := rfl
    rw [hv, hlift]
    exact MvPolynomial.aeval_C pt c
  have hleft : ∀ p : Poly1, locLift (φ p).val = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => rw [hφC c]; exact hC c
    | add p₁ p₂ h₁ h₂ => rw [map_add, HomogeneousLocalization.val_add, map_add, h₁, h₂]
    | mul_X p₁ j ih =>
      rw [Subsingleton.elim j 0, map_mul, HomogeneousLocalization.val_mul, map_mul, ih, hφX, hX]
  exact ⟨fun p q h =>
    (hleft p).symm.trans ((congrArg (fun z => locLift z.val) h).trans (hleft q)),
    p1AwayHom_surj i pt rfl hpt_den hunit⟩

noncomputable def p1AwayEquiv (i : Fin 2) :
    Poly1 ≃+* HomogeneousLocalization.Away (projGrading 1) (p1Den i) :=
  RingEquiv.ofBijective (p1AwayHom i) (p1AwayHom_bijective i)

lemma p1AwayEquiv_C (i : Fin 2) (c : ℂ) :
    p1AwayEquiv i (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom (projGrading 1)
        (Submonoid.powers (p1Den i)) (algebraMap ℂ (projGrading 1 0) c) :=
  MvPolynomial.eval₂Hom_C _ _ c

lemma p1AwayEquiv_X (i : Fin 2) : p1AwayEquiv i (MvPolynomial.X 0) = p1Coord i :=
  MvPolynomial.eval₂Hom_X' _ _ 0

/-- Chart transition isomorphism `B1Scheme ≅ ℙ¹_ℂ` over `Spec ℂ`. -/
lemma b1AwayEquiv_C (i : Fin 2) (c : ℂ) :
    b1AwayEquiv i (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom conicGrading
        (Submonoid.powers (b1Den i)) (algebraMap ℂ (conicGrading 0) c) := by
  fin_cases i <;> exact MvPolynomial.eval₂Hom_C _ _ c

lemma b1AwayEquiv_X (i : Fin 2) : b1AwayEquiv i (MvPolynomial.X 0) = b1Coord i := by
  fin_cases i <;> exact MvPolynomial.eval₂Hom_X' _ _ 0

noncomputable def b1P1RingEquiv (i : Fin 2) :
    HomogeneousLocalization.Away (projGrading 1) (p1Den i) ≃+*
      HomogeneousLocalization.Away conicGrading (b1Den i) :=
  (p1AwayEquiv i).symm.trans (b1AwayEquiv i)

lemma b1P1RingEquiv_C (i : Fin 2) (c : ℂ) :
    b1P1RingEquiv i (p1AwayEquiv i (MvPolynomial.C c)) =
      b1AwayEquiv i (MvPolynomial.C c) :=
  congrArg (b1AwayEquiv i) ((p1AwayEquiv i).symm_apply_apply _)

lemma b1P1RingEquiv_symm_C (i : Fin 2) (c : ℂ) :
    (b1P1RingEquiv i).symm (b1AwayEquiv i (MvPolynomial.C c)) =
      p1AwayEquiv i (MvPolynomial.C c) :=
  congrArg (p1AwayEquiv i) ((b1AwayEquiv i).symm_apply_apply _)

lemma b1P1RingEquiv_X (i : Fin 2) :
    b1P1RingEquiv i (p1Coord i) = b1Coord i := by
  rw [← p1AwayEquiv_X i]
  exact (congrArg (b1AwayEquiv i) ((p1AwayEquiv i).symm_apply_apply _)).trans (b1AwayEquiv_X i)

lemma b1P1RingEquiv_symm_X (i : Fin 2) :
    (b1P1RingEquiv i).symm (b1Coord i) = p1Coord i := by
  rw [← b1P1RingEquiv_X i]; exact (b1P1RingEquiv i).symm_apply_apply _

noncomputable def b1ChartIso (i : Fin 2) :
    Spec (CommRingCat.of (HomogeneousLocalization.Away conicGrading (b1Den i))) ≅
      Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading 1) (p1Den i))) :=
  Scheme.Spec.mapIso (b1P1RingEquiv i).toCommRingCatIso.op

lemma b1_coord_inv_mul :
    HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl (b1Coord 0) *
      HomogeneousLocalization.awayMap conicGrading (b1Den_mem 0) (f := b1Den 1)
        (mul_comm (b1Den 0) (b1Den 1)) (b1Coord 1) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  simp only [b1Coord, mkAway, HomogeneousLocalization.val_awayMap_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [Submonoid.coe_mul, OneMemClass.coe_one]
  simp only [one_mul, mul_one, pow_one, b1Den, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (cG 0 * cG 2) * cG_rel.symm

lemma p1_coord_inv_mul :
    HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 1) (f := p1Den 0) rfl (p1Coord 0) *
      HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 0) (f := p1Den 1)
        (mul_comm (p1Den 0) (p1Den 1)) (p1Coord 1) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  simp only [p1Coord, mkAway, HomogeneousLocalization.val_awayMap_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [Submonoid.coe_mul, OneMemClass.coe_one]
  simp only [one_mul, mul_one, pow_one, p1Den, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma p1_isLocElem_eq :
    HomogeneousLocalization.Away.isLocalizationElem (p1Den_mem 0) (p1Den_mem 1) = p1Coord 0 := by
  apply HomogeneousLocalization.val_injective
  dsimp only [HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.mk, p1Coord, mkAway]
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by dsimp only [OneMemClass.coe_one]; simp [p1Den]⟩

lemma b1_isLocElem_eq :
    HomogeneousLocalization.Away.isLocalizationElem (b1Den_mem 0) (b1Den_mem 1) =
      b1Coord 0 ^ 2 := by
  apply HomogeneousLocalization.val_injective
  rw [sq, HomogeneousLocalization.val_mul]
  dsimp only [HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.mk, b1Coord, mkAway]
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [Submonoid.coe_mul, OneMemClass.coe_one]
  simp only [one_mul, pow_one, b1Den, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination cG 0 * cG_rel

lemma away_mul_lift_exists {A B : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] [CommRing B]
    {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (φ : HomogeneousLocalization.Away 𝒜 f →+* B)
    (hunit : IsUnit (φ (HomogeneousLocalization.Away.isLocalizationElem hf hg))) :
    ∃ ψ : HomogeneousLocalization.Away 𝒜 (f * g) →+* B,
      ψ.comp (HomogeneousLocalization.awayMap 𝒜 hg (f := f) rfl) = φ := by
  let a0 := HomogeneousLocalization.awayMap 𝒜 hg (f := f) rfl
  let _ : Algebra (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away 𝒜 (f * g)) := a0.toAlgebra
  have _ : IsLocalization.Away (HomogeneousLocalization.Away.isLocalizationElem hf hg)
      (HomogeneousLocalization.Away 𝒜 (f * g)) :=
    HomogeneousLocalization.Away.isLocalization_mul hf hg rfl one_ne_zero
  have hu : ∀ y : Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem hf hg),
      IsUnit (φ y) := by
    rintro ⟨_, r, rfl⟩; rw [map_pow]; exact hunit.pow r
  exact ⟨IsLocalization.lift hu, RingHom.ext fun z => IsLocalization.lift_eq hu z⟩

lemma b1_away_C_eq (c : ℂ) :
    HomogeneousLocalization.awayMap conicGrading (b1Den_mem 0) (f := b1Den 1)
      (mul_comm (b1Den 0) (b1Den 1)) (b1AwayEquiv 1 (MvPolynomial.C c)) =
    HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl
      (b1AwayEquiv 0 (MvPolynomial.C c)) := by
  rw [b1AwayEquiv_C 1 c, b1AwayEquiv_C 0 c,
    HomogeneousLocalization.awayMap_fromZeroRingHom,
    HomogeneousLocalization.awayMap_fromZeroRingHom]

lemma p1_away_C_eq (c : ℂ) :
    HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 0) (f := p1Den 1)
      (mul_comm (p1Den 0) (p1Den 1)) (p1AwayEquiv 1 (MvPolynomial.C c)) =
    HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 1) (f := p1Den 0) rfl
      (p1AwayEquiv 0 (MvPolynomial.C c)) := by
  rw [p1AwayEquiv_C 1 c, p1AwayEquiv_C 0 c,
    HomogeneousLocalization.awayMap_fromZeroRingHom,
    HomogeneousLocalization.awayMap_fromZeroRingHom]

lemma glue_hom_ext {A0 A1 A01 B0 B1 B01 : Type}
    [CommRing A0] [CommRing A1] [CommRing A01]
    [CommRing B0] [CommRing B1] [CommRing B01]
    (a0 : A0 →+* A01) (a1 : A1 →+* A01) (b0 : B0 →+* B01) (b1 : B1 →+* B01)
    (f0 : A0 →+* B0) (f1 : A1 →+* B1) (ψ : A01 →+* B01)
    (hψ0 : ψ.comp a0 = b0.comp f0)
    (eA1 : Poly1 ≃+* A1)
    (cA0 : ℂ → A0) (cA1 : ℂ → A1) (cB0 : ℂ → B0) (cB1 : ℂ → B1)
    (heA1_C : ∀ c, eA1 (MvPolynomial.C c) = cA1 c)
    (haC : ∀ c, a1 (cA1 c) = a0 (cA0 c))
    (hbC : ∀ c, b1 (cB1 c) = b0 (cB0 c))
    (hf0C : ∀ c, f0 (cA0 c) = cB0 c) (hf1C : ∀ c, f1 (cA1 c) = cB1 c)
    (xA0 : A0) (xA1 : A1) (xB0 : B0) (xB1 : B1)
    (heA1_X : eA1 (MvPolynomial.X 0) = xA1)
    (hf0X : f0 xA0 = xB0) (hf1X : f1 xA1 = xB1)
    (htsA : a0 xA0 * a1 xA1 = 1) (htsB : b0 xB0 * b1 xB1 = 1) :
    ψ.comp a1 = b1.comp f1 := by
  have hψ0_ap : ∀ z, ψ (a0 z) = b0 (f0 z) := fun z => congrArg (fun h => h z) hψ0
  have heq : (ψ.comp a1).comp eA1.toRingHom = (b1.comp f1).comp eA1.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ψ (a1 (eA1 (MvPolynomial.C c))) = b1 (f1 (eA1 (MvPolynomial.C c)))
      rw [heA1_C, haC, hψ0_ap, hf0C, hf1C, hbC]
    · intro j; fin_cases j
      change ψ (a1 (eA1 (MvPolynomial.X 0))) = b1 (f1 (eA1 (MvPolynomial.X 0)))
      rw [heA1_X, hf1X]
      have h0x : ψ (a0 xA0) = b0 xB0 := (hψ0_ap xA0).trans (congrArg b0 hf0X)
      have hmul : b0 xB0 * ψ (a1 xA1) = 1 := by
        rw [← h0x, ← map_mul, htsA, map_one]
      calc ψ (a1 xA1) = 1 * ψ (a1 xA1) := (one_mul _).symm
        _ = (b1 xB1 * b0 xB0) * ψ (a1 xA1) := by rw [mul_comm (b1 xB1), htsB]
        _ = b1 xB1 * (b0 xB0 * ψ (a1 xA1)) := mul_assoc _ _ _
        _ = b1 xB1 * 1 := by rw [hmul]
        _ = b1 xB1 := mul_one _
  apply RingHom.ext; intro z
  have hz := congrArg (fun h => h (eA1.symm z)) heq
  change ψ (a1 (eA1 (eA1.symm z))) = b1 (f1 (eA1 (eA1.symm z))) at hz
  rwa [RingEquiv.apply_symm_apply] at hz

lemma isUnit_of_mul_eq_one_comm {R : Type} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, (mul_comm b a).trans h⟩, rfl⟩

lemma isUnit_comp_apply {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R ≃+* S) {x y : R} {z : S}
    (hx : x = y) (hf : f y = z) (hu : IsUnit (g z)) :
    IsUnit ((g.comp f.toRingHom) x) := by
  rw [hx]; change IsUnit (g (f y)); rwa [hf]

lemma awayMap_awayι_left {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (f g : A) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap 𝒜 hg (f := f) rfl)) ≫
      Proj.awayι 𝒜 f hf zero_lt_one =
    Proj.awayι 𝒜 (f * g) (SetLike.mul_mem_graded hf hg) Nat.zero_lt_two := by
  rw [Proj.SpecMap_awayMap_awayι]

lemma awayMap_awayι_right {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (f g : A) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap 𝒜 hf (f := g) (mul_comm f g))) ≫
      Proj.awayι 𝒜 g hg zero_lt_one =
    Proj.awayι 𝒜 (f * g) (SetLike.mul_mem_graded hf hg) Nat.zero_lt_two := by
  rw [Proj.SpecMap_awayMap_awayι]

lemma graded_glue_sq {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜]
    (ℬ : ℕ → Submodule ℂ B) [GradedAlgebra ℬ]
    (f0 f1 : A) (hf0 : f0 ∈ 𝒜 1) (hf1 : f1 ∈ 𝒜 1)
    (g0 g1 : B) (hg0 : g0 ∈ ℬ 1) (hg1 : g1 ∈ ℬ 1)
    (e0 : HomogeneousLocalization.Away ℬ g0 ≃+* HomogeneousLocalization.Away 𝒜 f0)
    (e1 : HomogeneousLocalization.Away ℬ g1 ≃+* HomogeneousLocalization.Away 𝒜 f1)
    (eA1 : Poly1 ≃+* HomogeneousLocalization.Away 𝒜 f1)
    (cA0 : ℂ → HomogeneousLocalization.Away 𝒜 f0)
    (cA1 : ℂ → HomogeneousLocalization.Away 𝒜 f1)
    (cB0 : ℂ → HomogeneousLocalization.Away ℬ g0)
    (cB1 : ℂ → HomogeneousLocalization.Away ℬ g1)
    (heA1_C : ∀ c, eA1 (MvPolynomial.C c) = cA1 c)
    (haC : ∀ c, HomogeneousLocalization.awayMap 𝒜 hf0 (f := f1) (mul_comm f0 f1) (cA1 c) =
      HomogeneousLocalization.awayMap 𝒜 hf1 (f := f0) rfl (cA0 c))
    (hbC : ∀ c, HomogeneousLocalization.awayMap ℬ hg0 (f := g1) (mul_comm g0 g1) (cB1 c) =
      HomogeneousLocalization.awayMap ℬ hg1 (f := g0) rfl (cB0 c))
    (hf0C : ∀ c, e0.symm (cA0 c) = cB0 c)
    (hf1C : ∀ c, e1.symm (cA1 c) = cB1 c)
    (xA0 : HomogeneousLocalization.Away 𝒜 f0) (xA1 : HomogeneousLocalization.Away 𝒜 f1)
    (xB0 : HomogeneousLocalization.Away ℬ g0) (xB1 : HomogeneousLocalization.Away ℬ g1)
    (hloc : HomogeneousLocalization.Away.isLocalizationElem hf0 hf1 = xA0 ^ 2)
    (heA1_X : eA1 (MvPolynomial.X 0) = xA1)
    (hf0X : e0.symm xA0 = xB0) (hf1X : e1.symm xA1 = xB1)
    (htsA : HomogeneousLocalization.awayMap 𝒜 hf1 (f := f0) rfl xA0 *
      HomogeneousLocalization.awayMap 𝒜 hf0 (f := f1) (mul_comm f0 f1) xA1 = 1)
    (htsB : HomogeneousLocalization.awayMap ℬ hg1 (f := g0) rfl xB0 *
      HomogeneousLocalization.awayMap ℬ hg0 (f := g1) (mul_comm g0 g1) xB1 = 1) :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap ℬ hg1 (f := g0) rfl)) ≫
      Spec.map e0.toCommRingCatIso.inv ≫ Proj.awayι 𝒜 f0 hf0 zero_lt_one =
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap ℬ hg0 (f := g1) (mul_comm g0 g1))) ≫
      Spec.map e1.toCommRingCatIso.inv ≫ Proj.awayι 𝒜 f1 hf1 zero_lt_one := by
  let a0 := HomogeneousLocalization.awayMap 𝒜 hf1 (f := f0) rfl
  let a1 := HomogeneousLocalization.awayMap 𝒜 hf0 (f := f1) (mul_comm f0 f1)
  let b0 := HomogeneousLocalization.awayMap ℬ hg1 (f := g0) rfl
  let b1 := HomogeneousLocalization.awayMap ℬ hg0 (f := g1) (mul_comm g0 g1)
  have hunit : IsUnit ((b0.comp e0.symm.toRingHom)
      (HomogeneousLocalization.Away.isLocalizationElem hf0 hf1)) := by
    rw [hloc, map_pow]
    change IsUnit (b0 (e0.symm xA0) ^ 2)
    rw [hf0X]
    exact (isUnit_of_mul_eq_one_comm htsB).pow 2
  obtain ⟨ψ, hψ0⟩ := away_mul_lift_exists 𝒜 hf0 hf1 (b0.comp e0.symm.toRingHom) hunit
  have hψ1 : ψ.comp a1 = b1.comp e1.symm.toRingHom :=
    glue_hom_ext a0 a1 b0 b1 e0.symm.toRingHom e1.symm.toRingHom ψ hψ0 eA1
      cA0 cA1 cB0 cB1 heA1_C haC hbC hf0C hf1C xA0 xA1 xB0 xB1
      heA1_X hf0X hf1X htsA htsB
  have hc0 : e0.toCommRingCatIso.inv ≫ CommRingCat.ofHom b0 =
      CommRingCat.ofHom a0 ≫ CommRingCat.ofHom ψ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    exact (congrArg (fun φ => φ z) hψ0).symm
  have hc1 : e1.toCommRingCatIso.inv ≫ CommRingCat.ofHom b1 =
      CommRingCat.ofHom a1 ≫ CommRingCat.ofHom ψ := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    exact (congrArg (fun φ => φ z) hψ1).symm
  have hl : Spec.map (CommRingCat.ofHom b0) ≫ Spec.map e0.toCommRingCatIso.inv ≫
      Proj.awayι 𝒜 f0 hf0 zero_lt_one =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι 𝒜 (f0 * f1) (SetLike.mul_mem_graded hf0 hf1) Nat.zero_lt_two := by
    rw [← Spec.map_comp_assoc, hc0, Spec.map_comp_assoc, awayMap_awayι_left]
  have hr : Spec.map (CommRingCat.ofHom b1) ≫ Spec.map e1.toCommRingCatIso.inv ≫
      Proj.awayι 𝒜 f1 hf1 zero_lt_one =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι 𝒜 (f0 * f1) (SetLike.mul_mem_graded hf0 hf1) Nat.zero_lt_two := by
    rw [← Spec.map_comp_assoc, hc1, Spec.map_comp_assoc, awayMap_awayι_right]
  exact hl.trans hr.symm

lemma b1_p1_glue_false :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 1) (f := p1Den 0) rfl)) ≫
      (b1ChartIso 0).inv ≫ b1OpenCover.f 0 =
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 0) (f := p1Den 1)
        (mul_comm _ _))) ≫
      (b1ChartIso 1).inv ≫ b1OpenCover.f 1 :=
  graded_glue_sq conicGrading (projGrading 1)
    (b1Den 0) (b1Den 1) (b1Den_mem 0) (b1Den_mem 1)
    (p1Den 0) (p1Den 1) (p1Den_mem 0) (p1Den_mem 1)
    (b1P1RingEquiv 0) (b1P1RingEquiv 1) (b1AwayEquiv 1)
    (fun c => b1AwayEquiv 0 (MvPolynomial.C c)) (fun c => b1AwayEquiv 1 (MvPolynomial.C c))
    (fun c => p1AwayEquiv 0 (MvPolynomial.C c)) (fun c => p1AwayEquiv 1 (MvPolynomial.C c))
    (fun _ => rfl) b1_away_C_eq p1_away_C_eq (b1P1RingEquiv_symm_C 0) (b1P1RingEquiv_symm_C 1)
    (b1Coord 0) (b1Coord 1) (p1Coord 0) (p1Coord 1)
    b1_isLocElem_eq (b1AwayEquiv_X 1) (b1P1RingEquiv_symm_X 0) (b1P1RingEquiv_symm_X 1)
    b1_coord_inv_mul p1_coord_inv_mul

lemma b1_p1_glue_true_hom :
    ∃ ψ : HomogeneousLocalization.Away (projGrading 1) (p1Den 0 * p1Den 1) →+*
        HomogeneousLocalization.Away conicGrading (b1Den 0 * b1Den 1),
      ψ.comp (HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 1) (f := p1Den 0) rfl) =
        (HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl).comp
          (b1P1RingEquiv 0).toRingHom ∧
      ψ.comp (HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 0) (f := p1Den 1)
          (mul_comm (p1Den 0) (p1Den 1))) =
        (HomogeneousLocalization.awayMap conicGrading (b1Den_mem 0) (f := b1Den 1)
          (mul_comm (b1Den 0) (b1Den 1))).comp
          (b1P1RingEquiv 1).toRingHom :=
  let hunit := isUnit_comp_apply
    (HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl)
    (b1P1RingEquiv 0) p1_isLocElem_eq (b1P1RingEquiv_X 0)
    (isUnit_of_mul_eq_one_comm b1_coord_inv_mul)
  (away_mul_lift_exists (projGrading 1) (p1Den_mem 0) (p1Den_mem 1) _ hunit).elim fun ψ hψ0 =>
    ⟨ψ, hψ0, glue_hom_ext _ _ _ _
      (b1P1RingEquiv 0).toRingHom (b1P1RingEquiv 1).toRingHom ψ hψ0 (p1AwayEquiv 1)
      (fun c => p1AwayEquiv 0 (MvPolynomial.C c)) (fun c => p1AwayEquiv 1 (MvPolynomial.C c))
      (fun c => b1AwayEquiv 0 (MvPolynomial.C c)) (fun c => b1AwayEquiv 1 (MvPolynomial.C c))
      (fun _ => rfl) p1_away_C_eq b1_away_C_eq (b1P1RingEquiv_C 0) (b1P1RingEquiv_C 1)
      (p1Coord 0) (p1Coord 1) (b1Coord 0) (b1Coord 1)
      (p1AwayEquiv_X 1) (b1P1RingEquiv_X 0) (b1P1RingEquiv_X 1)
      p1_coord_inv_mul b1_coord_inv_mul⟩

lemma b1_p1_glue_true :
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl)) ≫
      (b1ChartIso 0).hom ≫ p1OpenCover.f 0 =
    Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.awayMap conicGrading (b1Den_mem 0) (f := b1Den 1)
        (mul_comm _ _))) ≫
      (b1ChartIso 1).hom ≫ p1OpenCover.f 1 := by
  let aP0 := HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 1) (f := p1Den 0) rfl
  let aP1 := HomogeneousLocalization.awayMap (projGrading 1) (p1Den_mem 0) (f := p1Den 1)
    (mul_comm (p1Den 0) (p1Den 1))
  let aC0 := HomogeneousLocalization.awayMap conicGrading (b1Den_mem 1) (f := b1Den 0) rfl
  let aC1 := HomogeneousLocalization.awayMap conicGrading (b1Den_mem 0) (f := b1Den 1)
    (mul_comm (b1Den 0) (b1Den 1))
  obtain ⟨ψ, hψ0, hψ1⟩ := b1_p1_glue_true_hom
  have hl : Spec.map (CommRingCat.ofHom aC0) ≫ (b1ChartIso 0).hom ≫ p1OpenCover.f 0 =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projGrading 1) (p1Den 0 * p1Den 1)
          (SetLike.mul_mem_graded (p1Den_mem 0) (p1Den_mem 1)) Nat.zero_lt_two := by
    have hci : (b1ChartIso 0).hom = Spec.map (b1P1RingEquiv 0).toCommRingCatIso.hom := rfl
    have hc : (b1P1RingEquiv 0).toCommRingCatIso.hom ≫ CommRingCat.ofHom aC0 =
        CommRingCat.ofHom aP0 ≫ CommRingCat.ofHom ψ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      exact (congrArg (fun f => f z) hψ0).symm
    have haw : Spec.map (CommRingCat.ofHom aP0) ≫ p1OpenCover.f 0 =
        Proj.awayι (projGrading 1) (p1Den 0 * p1Den 1)
          (SetLike.mul_mem_graded (p1Den_mem 0) (p1Den_mem 1)) Nat.zero_lt_two := by
      change Spec.map (CommRingCat.ofHom aP0) ≫
        Proj.awayι (projGrading 1) (p1Den 0) (p1Den_mem 0) zero_lt_one = _
      dsimp only [aP0]; rw [Proj.SpecMap_awayMap_awayι]
    rw [hci, ← Spec.map_comp_assoc, hc, Spec.map_comp_assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) haw
  have hr : Spec.map (CommRingCat.ofHom aC1) ≫ (b1ChartIso 1).hom ≫ p1OpenCover.f 1 =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (projGrading 1) (p1Den 0 * p1Den 1)
          (SetLike.mul_mem_graded (p1Den_mem 0) (p1Den_mem 1)) Nat.zero_lt_two := by
    have hci : (b1ChartIso 1).hom = Spec.map (b1P1RingEquiv 1).toCommRingCatIso.hom := rfl
    have hc : (b1P1RingEquiv 1).toCommRingCatIso.hom ≫ CommRingCat.ofHom aC1 =
        CommRingCat.ofHom aP1 ≫ CommRingCat.ofHom ψ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      exact (congrArg (fun f => f z) hψ1).symm
    have haw : Spec.map (CommRingCat.ofHom aP1) ≫ p1OpenCover.f 1 =
        Proj.awayι (projGrading 1) (p1Den 0 * p1Den 1)
          (SetLike.mul_mem_graded (p1Den_mem 0) (p1Den_mem 1)) Nat.zero_lt_two := by
      change Spec.map (CommRingCat.ofHom aP1) ≫
        Proj.awayι (projGrading 1) (p1Den 1) (p1Den_mem 1) zero_lt_one = _
      dsimp only [aP1]; rw [Proj.SpecMap_awayMap_awayι]
    rw [hci, ← Spec.map_comp_assoc, hc, Spec.map_comp_assoc]
    exact congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) haw
  exact hl.trans hr.symm

lemma b1_glue_cond (i j : Fin 2) :
    Limits.pullback.fst (b1OpenCover.f i) (b1OpenCover.f j) ≫
        ((b1ChartIso i).hom ≫ p1OpenCover.f i) =
      Limits.pullback.snd (b1OpenCover.f i) (b1OpenCover.f j) ≫
        ((b1ChartIso j).hom ≫ p1OpenCover.f j) := by
  let fB (l : Fin 2) :
      Spec (CommRingCat.of (HomogeneousLocalization.Away conicGrading (b1Den l))) ⟶ B1Scheme :=
    Proj.awayι conicGrading (b1Den l) (b1Den_mem l) zero_lt_one
  let fP (l : Fin 2) :
      Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading 1) (p1Den l))) ⟶
        Proj (projGrading 1) :=
    Proj.awayι (projGrading 1) (p1Den l) (p1Den_mem l) zero_lt_one
  have hb1c : ∀ a b : Fin 2,
      Limits.pullback.fst (fB a) (fB b) ≫ ((b1ChartIso a).hom ≫ fP a) =
      Limits.pullback.snd (fB a) (fB b) ≫ ((b1ChartIso b).hom ≫ fP b) := by
    have h01 : Limits.pullback.fst (fB 0) (fB 1) ≫ ((b1ChartIso 0).hom ≫ fP 0) =
        Limits.pullback.snd (fB 0) (fB 1) ≫ ((b1ChartIso 1).hom ≫ fP 1) := by
      rw [← cancel_epi (Proj.pullbackAwayιIso conicGrading (b1Den_mem 0) zero_lt_one
          (b1Den_mem 1) zero_lt_one rfl).inv,
        Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
      exact b1_p1_glue_true
    have hdiag : ∀ i : Fin 2,
        Limits.pullback.fst (fB i) (fB i) = Limits.pullback.snd (fB i) (fB i) := fun i => by
      rw [← cancel_mono (fB i), Limits.pullback.condition]
    have h10 : Limits.pullback.fst (fB 1) (fB 0) ≫ ((b1ChartIso 1).hom ≫ fP 1) =
        Limits.pullback.snd (fB 1) (fB 0) ≫ ((b1ChartIso 0).hom ≫ fP 0) := by
      rw [← cancel_epi (Limits.pullbackSymmetry (fB 1) (fB 0)).inv,
        Limits.pullbackSymmetry_inv_comp_fst_assoc, Limits.pullbackSymmetry_inv_comp_snd_assoc]
      exact h01.symm
    intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg (· ≫ ((b1ChartIso 0).hom ≫ fP 0)) (hdiag 0)
    · exact h01
    · exact h10
    · exact congrArg (· ≫ ((b1ChartIso 1).hom ≫ fP 1)) (hdiag 1)
  exact hb1c i j

noncomputable def b1IsoP1 : B1Scheme ≅ projectiveLine := by
  let fB (i : Fin 2) :
      Spec (CommRingCat.of (HomogeneousLocalization.Away conicGrading (b1Den i))) ⟶ B1Scheme :=
    Proj.awayι conicGrading (b1Den i) (b1Den_mem i) zero_lt_one
  let fP (i : Fin 2) :
      Spec (CommRingCat.of (HomogeneousLocalization.Away (projGrading 1) (p1Den i))) ⟶
        Proj (projGrading 1) :=
    Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i) zero_lt_one
  have hp1c : ∀ i j : Fin 2,
      Limits.pullback.fst (fP i) (fP j) ≫ ((b1ChartIso i).inv ≫ fB i) =
      Limits.pullback.snd (fP i) (fP j) ≫ ((b1ChartIso j).inv ≫ fB j) := by
    have h01 : Limits.pullback.fst (fP 0) (fP 1) ≫ ((b1ChartIso 0).inv ≫ fB 0) =
        Limits.pullback.snd (fP 0) (fP 1) ≫ ((b1ChartIso 1).inv ≫ fB 1) := by
      rw [← cancel_epi (Proj.pullbackAwayιIso (projGrading 1) (p1Den_mem 0) zero_lt_one
          (p1Den_mem 1) zero_lt_one rfl).inv,
        Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
      exact b1_p1_glue_false
    have hdiag : ∀ i : Fin 2,
        Limits.pullback.fst (fP i) (fP i) = Limits.pullback.snd (fP i) (fP i) := fun i => by
      rw [← cancel_mono (fP i), Limits.pullback.condition]
    have h10 : Limits.pullback.fst (fP 1) (fP 0) ≫ ((b1ChartIso 1).inv ≫ fB 1) =
        Limits.pullback.snd (fP 1) (fP 0) ≫ ((b1ChartIso 0).inv ≫ fB 0) := by
      rw [← cancel_epi (Limits.pullbackSymmetry (fP 1) (fP 0)).inv,
        Limits.pullbackSymmetry_inv_comp_fst_assoc, Limits.pullbackSymmetry_inv_comp_snd_assoc]
      exact h01.symm
    intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg (· ≫ ((b1ChartIso 0).inv ≫ fB 0)) (hdiag 0)
    · exact h01
    · exact h10
    · exact congrArg (· ≫ ((b1ChartIso 1).inv ≫ fB 1)) (hdiag 1)
  let hom : B1Scheme ⟶ projectiveLine :=
    b1OpenCover.glueMorphisms (fun i => (b1ChartIso i).hom ≫ p1OpenCover.f i) b1_glue_cond
  let inv : projectiveLine ⟶ B1Scheme :=
    p1OpenCover.glueMorphisms (fun i => (b1ChartIso i).inv ≫ b1OpenCover.f i) hp1c
  exact
    { hom := hom
      inv := inv
      hom_inv_id := b1OpenCover.hom_ext _ _ fun i => by
        have h1 : b1OpenCover.f i ≫ hom = (b1ChartIso i).hom ≫ p1OpenCover.f i :=
          b1OpenCover.ι_glueMorphisms _ _ i
        have h2 : p1OpenCover.f i ≫ inv = (b1ChartIso i).inv ≫ b1OpenCover.f i :=
          p1OpenCover.ι_glueMorphisms _ _ i
        rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, Iso.hom_inv_id,
          Category.id_comp, Category.comp_id]
      inv_hom_id := p1OpenCover.hom_ext _ _ fun i => by
        have h1 : p1OpenCover.f i ≫ inv = (b1ChartIso i).inv ≫ b1OpenCover.f i :=
          p1OpenCover.ι_glueMorphisms _ _ i
        have h2 : b1OpenCover.f i ≫ hom = (b1ChartIso i).hom ≫ p1OpenCover.f i :=
          b1OpenCover.ι_glueMorphisms _ _ i
        rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, Iso.inv_hom_id,
          Category.id_comp, Category.comp_id] }

lemma b1IsoP1_over_C : b1IsoP1.hom ≫ projectiveLineToC = ιB1 ≫ πF1 := by
  refine b1OpenCover.hom_ext _ _ fun i => ?_
  have hhom : b1OpenCover.f i ≫ b1IsoP1.hom = (b1ChartIso i).hom ≫ p1OpenCover.f i :=
    b1OpenCover.ι_glueMorphisms (fun j => (b1ChartIso j).hom ≫ p1OpenCover.f j) b1_glue_cond i
  rw [← Category.assoc, hhom, Category.assoc]
  have hp1 : p1OpenCover.f i ≫ projectiveLineToC =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (projGrading 1)
          (Submonoid.powers (p1Den i))).comp (algebraMap ℂ (projGrading 1 0)))) := by
    change Proj.awayι (projGrading 1) (p1Den i) (p1Den_mem i) zero_lt_one ≫
      (Proj.toSpecZero (projGrading 1) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (projGrading 1 0)))) = _
    rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]; rfl
  have hb1 : b1OpenCover.f i ≫ ιB1 ≫ πF1 =
      Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom conicGrading
          (Submonoid.powers (b1Den i))).comp (algebraMap ℂ (conicGrading 0)))) := by
    have hstep : ∀ (s4 : MvPolynomial (Fin 5) ℂ) (hs4 : s4 ∈ projGrading 4 1)
        (d : RConic) (hd : d ∈ conicGrading 1) (heq : b1GradedHom (scrollQuotHom s4) = d),
        Proj.awayι conicGrading d hd zero_lt_one ≫ ιB1 ≫ πF1 =
          Spec.map (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom conicGrading
              (Submonoid.powers d)).comp (algebraMap ℂ (conicGrading 0)))) := by
      intro s4 hs4 d hd heq; subst heq
      exact awayι_projMap_toC b1GradedHom b1GradedHom_surj (fun c => Subtype.ext
        (MvPolynomial.aeval_C _ c)) s4 hs4
    fin_cases i
    · exact hstep (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0) _ _
        ((congrArg b1GradedHom (Subtype.ext (MvPolynomial.aeval_X scrollGen 0))).trans
          b1RingHom_tS.1)
    · exact hstep (MvPolynomial.X 2) (MvPolynomial.isHomogeneous_X ℂ 2) _ _
        ((congrArg b1GradedHom (Subtype.ext (MvPolynomial.aeval_X scrollGen 2))).trans
          b1RingHom_tS.2.2.1)
  rw [hp1, hb1]
  let fE : CommRingCat.of (HomogeneousLocalization.Away (projGrading 1) (p1Den i)) ⟶
      CommRingCat.of (HomogeneousLocalization.Away conicGrading (b1Den i)) :=
    (b1P1RingEquiv i).toCommRingCatIso.hom
  have hch : (b1ChartIso i).hom = Spec.map fE := rfl
  rw [hch, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  have hpc : HomogeneousLocalization.fromZeroRingHom (projGrading 1)
      (Submonoid.powers (p1Den i)) (algebraMap ℂ (projGrading 1 0) c) =
      p1AwayEquiv i (MvPolynomial.C c) := (p1AwayEquiv_C i c).symm
  change b1AwayEquiv i ((p1AwayEquiv i).symm
    (HomogeneousLocalization.fromZeroRingHom (projGrading 1)
      (Submonoid.powers (p1Den i)) (algebraMap ℂ (projGrading 1 0) c))) = _
  rw [hpc, RingEquiv.symm_apply_apply]
  exact b1AwayEquiv_C i c

/-! ### Support, disjointness, and local equations of `B₀` and `B₁` -/

lemma range_ιB0_iff (x : F1) :
    x ∈ Set.range ιB0.base ↔
      tS 0 ∈ x.asHomogeneousIdeal ∧ tS 1 ∈ x.asHomogeneousIdeal ∧
        tS 3 ∈ x.asHomogeneousIdeal := by
  constructor
  · rintro ⟨q, rfl⟩
    have hmem : ∀ i : Fin 5, b0GradedHom (tS i) = 0 →
        tS i ∈ (ιB0.base q).asHomogeneousIdeal := by
      intro i hi
      change b0GradedHom (tS i) ∈ q.asHomogeneousIdeal
      rw [hi]; exact Ideal.zero_mem _
    exact ⟨hmem 0 b0GradedHom_tS.1, hmem 1 b0GradedHom_tS.2.1, hmem 3 b0GradedHom_tS.2.2.2.1⟩
  · rintro ⟨h0, h1, h3⟩
    have hker : RingHom.ker b0GradedHom.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
      intro b hb
      have hdecomp : ∀ n : ℕ, (DirectSum.decompose scrollGrading b n).1 ∈
          x.asHomogeneousIdeal.toIdeal := by
        intro n
        have hbn_ker : b0GradedHom (DirectSum.decompose scrollGrading b n).1 = 0 := by
          have hproj : GradedRing.proj (projGrading 1) n (b0GradedHom b) = 0 := by
            change b0GradedHom b = 0 at hb; rw [hb]; exact map_zero _
          have hsum : b = ∑ m ∈ (DirectSum.decompose scrollGrading b).support,
              (DirectSum.decompose scrollGrading b m).1 := by
            conv_lhs => rw [← DirectSum.sum_support_decompose scrollGrading b]
          conv_lhs at hproj => rw [hsum, map_sum, map_sum]
          classical
          have hsingle : ∑ m ∈ (DirectSum.decompose scrollGrading b).support,
              GradedRing.proj (projGrading 1) n
                (b0GradedHom (DirectSum.decompose scrollGrading b m).1) =
              b0GradedHom (DirectSum.decompose scrollGrading b n).1 := by
            by_cases hn : n ∈ (DirectSum.decompose scrollGrading b).support
            · rw [Finset.sum_eq_single n]
              · exact DirectSum.decompose_of_mem_same (projGrading 1)
                  (b0GradedHom.map_mem (DirectSum.decompose scrollGrading b n).2)
              · intro m _ hmn
                exact DirectSum.decompose_of_mem_ne (projGrading 1)
                  (b0GradedHom.map_mem (DirectSum.decompose scrollGrading b m).2) hmn
              · intro h; exact absurd hn h
            · refine (Finset.sum_eq_zero fun m hm => ?_).trans ?_
              · exact DirectSum.decompose_of_mem_ne (projGrading 1)
                  (b0GradedHom.map_mem (DirectSum.decompose scrollGrading b m).2)
                  (fun h => hn (h ▸ hm))
              · have hz : DirectSum.decompose scrollGrading b n = 0 :=
                  DFinsupp.notMem_support_iff.mp hn
                rw [hz, ZeroMemClass.coe_zero, map_zero]
          exact hsingle.symm.trans hproj
        obtain ⟨f, hf, hfb⟩ := scrollQuotHom_surj n
          (DirectSum.decompose scrollGrading b n).1 (DirectSum.decompose scrollGrading b n).2
        rw [← hfb]
        have hf0 : MvPolynomial.aeval
            (![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] : Fin 5 → Poly2) f = 0 := by
          have hcomp : b0Eval.comp (MvPolynomial.aeval scrollGen) =
              MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [b0Eval, scrollGen]
          have : (b0Eval.comp (MvPolynomial.aeval scrollGen)) f = 0 := by
            rw [← hfb] at hbn_ker; exact hbn_ker
          rwa [hcomp] at this
        let splitF : MvPolynomial (Fin 5) ℂ :=
          MvPolynomial.aeval
            (![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] : Fin 5 → MvPolynomial (Fin 5) ℂ) f
        have hsplit0 : splitF = 0 := by
          have heq : splitF = MvPolynomial.aeval
              (![MvPolynomial.X 2, MvPolynomial.X 4] : Fin 2 → MvPolynomial (Fin 5) ℂ)
              (MvPolynomial.aeval
                (![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] : Fin 5 → Poly2) f) := by
            have hc : (MvPolynomial.aeval
                (![MvPolynomial.X 2, MvPolynomial.X 4] : Fin 2 → MvPolynomial (Fin 5) ℂ)).comp
                (MvPolynomial.aeval
                  (![0, 0, MvPolynomial.X 0, 0, MvPolynomial.X 1] : Fin 5 → Poly2)) =
                MvPolynomial.aeval ![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] := by
              apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
            exact (congrArg (· f) hc).symm
          rw [heq, hf0, map_zero]
        have hdiff : scrollQuotHom (f - splitF) ∈ x.asHomogeneousIdeal.toIdeal := by
          classical
          have hfs : f = ∑ u ∈ f.support, MvPolynomial.monomial u (f.coeff u) := f.as_sum
          have hsub_eq : f - splitF = ∑ u ∈ f.support,
              (MvPolynomial.monomial u (f.coeff u) -
                MvPolynomial.aeval
                  (![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] :
                    Fin 5 → MvPolynomial (Fin 5) ℂ)
                  (MvPolynomial.monomial u (f.coeff u))) := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← hfs]
          rw [hsub_eq, map_sum]
          refine Ideal.sum_mem _ fun u _ => ?_
          by_cases hz : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 3 ≠ 0
          · have hsp0 : MvPolynomial.aeval
                (![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] : Fin 5 → MvPolynomial (Fin 5) ℂ)
                (MvPolynomial.monomial u (f.coeff u)) = 0 := by
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
              simp_rw [map_pow, MvPolynomial.aeval_X]
              have hp0 : (∏ i ∈ u.support,
                  (![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] :
                    Fin 5 → MvPolynomial (Fin 5) ℂ) i ^ u i) = 0 := by
                rcases hz with h | h | h
                · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [zero_pow h])
                · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [zero_pow h])
                · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h) (by simp [zero_pow h])
              rw [hp0, mul_zero]
            rw [hsp0, sub_zero]
            rcases hz with h | h | h
            · have hf1 : MvPolynomial.monomial u (f.coeff u) =
                  MvPolynomial.X 0 * MvPolynomial.monomial (u - Finsupp.single 0 1) (f.coeff u) :=
                    by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
              have hx0e : scrollQuotHom (MvPolynomial.X 0) = tS 0 :=
                  Subtype.ext (MvPolynomial.aeval_X scrollGen 0)
              rw [hf1, map_mul, hx0e]; exact Ideal.mul_mem_right _ _ h0
            · have hf1 : MvPolynomial.monomial u (f.coeff u) =
                  MvPolynomial.X 1 * MvPolynomial.monomial (u - Finsupp.single 1 1) (f.coeff u) :=
                    by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
              have hx1e : scrollQuotHom (MvPolynomial.X 1) = tS 1 :=
                  Subtype.ext (MvPolynomial.aeval_X scrollGen 1)
              rw [hf1, map_mul, hx1e]; exact Ideal.mul_mem_right _ _ h1
            · have hf1 : MvPolynomial.monomial u (f.coeff u) =
                  MvPolynomial.X 3 * MvPolynomial.monomial (u - Finsupp.single 3 1) (f.coeff u) :=
                    by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
              have hx3e : scrollQuotHom (MvPolynomial.X 3) = tS 3 :=
                  Subtype.ext (MvPolynomial.aeval_X scrollGen 3)
              rw [hf1, map_mul, hx3e]; exact Ideal.mul_mem_right _ _ h3
          · push Not at hz
            rcases hz with ⟨hu0, hu1, hu3⟩
            have hsame : MvPolynomial.aeval
                (![0, 0, MvPolynomial.X 2, 0, MvPolynomial.X 4] : Fin 5 → MvPolynomial (Fin 5) ℂ)
                (MvPolynomial.monomial u (f.coeff u)) = MvPolynomial.monomial u (f.coeff u) := by
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
              congr 1; refine Finset.prod_congr rfl fun j hj => ?_
              have hne : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
              fin_cases j
              · exact absurd hu0 hne
              · exact absurd hu1 hne
              · simp
              · exact absurd hu3 hne
              · simp
            rw [hsame, sub_self, map_zero]; exact Ideal.zero_mem _
        rwa [hsplit0, sub_zero] at hdiff
      classical
      have hsum : b = ∑ n ∈ (DirectSum.decompose scrollGrading b).support,
          (DirectSum.decompose scrollGrading b n).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose scrollGrading b]
      rw [hsum]; exact Ideal.sum_mem _ fun n _ => hdecomp n
    have hsurj : Function.Surjective b0GradedHom.toRingHom := fun p => by
      classical
      have hsum : p = ∑ n ∈ (DirectSum.decompose (projGrading 1) p).support,
          (DirectSum.decompose (projGrading 1) p n).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose (projGrading 1) p]
      choose a _ ha using fun n => b0GradedHom_surj n
        (DirectSum.decompose (projGrading 1) p n).1 (DirectSum.decompose (projGrading 1) p n).2
      refine ⟨∑ n ∈ (DirectSum.decompose (projGrading 1) p).support, a n, ?_⟩
      rw [map_sum]; conv_rhs => rw [hsum]
      exact Finset.sum_congr rfl fun n _ => ha n
    let Q : HomogeneousIdeal (projGrading 1) :=
      HomogeneousIdeal.map b0GradedHom x.asHomogeneousIdeal
    have hcomap : Q.toIdeal.comap b0GradedHom.toRingHom = x.asHomogeneousIdeal.toIdeal := by
      ext b; constructor
      · intro hb
        change b0GradedHom b ∈ Ideal.map b0GradedHom.toRingHom x.asHomogeneousIdeal.toIdeal at hb
        rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hb
        obtain ⟨a, ha, hab⟩ := hb
        have hsub : b - a ∈ x.asHomogeneousIdeal.toIdeal :=
          hker (by change b0GradedHom.toRingHom (b - a) = 0; rw [map_sub, hab]; exact sub_self _)
        simpa using Ideal.add_mem _ hsub ha
      · intro hb; exact Ideal.mem_map_of_mem _ hb
    have hQ_prime : Q.toIdeal.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top ?_, fun {p₁ p₂} hp => ?_⟩
      · rw [← hcomap, htop]; rfl
      · obtain ⟨a₁, rfl⟩ := hsurj p₁
        obtain ⟨a₂, rfl⟩ := hsurj p₂
        have hmul : a₁ * a₂ ∈ x.asHomogeneousIdeal.toIdeal := by
          rw [← hcomap]; change b0GradedHom (a₁ * a₂) ∈ Q.toIdeal; rwa [map_mul]
        rcases x.isPrime.mem_or_mem hmul with h | h
        · exact Or.inl (Ideal.mem_map_of_mem _ h)
        · exact Or.inr (Ideal.mem_map_of_mem _ h)
    have hQ_nirr : ¬ HomogeneousIdeal.irrelevant (projGrading 1) ≤ Q := by
      intro hle
      have hx2 : tS 2 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap]; change b0GradedHom (tS 2) ∈ Q.toIdeal
        rw [b0GradedHom_tS.2.2.1]
        apply hle
        change (DirectSum.decompose (projGrading 1) (MvPolynomial.X 0) 0 : Poly2) = 0
        exact DirectSum.decompose_of_mem_ne (projGrading 1)
          (MvPolynomial.isHomogeneous_X ℂ 0) one_ne_zero
      have hx4 : tS 4 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap]; change b0GradedHom (tS 4) ∈ Q.toIdeal
        rw [b0GradedHom_tS.2.2.2.2]
        apply hle
        change (DirectSum.decompose (projGrading 1) (MvPolynomial.X 1) 0 : Poly2) = 0
        exact DirectSum.decompose_of_mem_ne (projGrading 1)
          (MvPolynomial.isHomogeneous_X ℂ 1) one_ne_zero
      refine x.not_irrelevant_le (irrelevant_le_of_gens_mem (by norm_num : 0 < 3)
        scrollGen_wHomog instScrollGradedAlgebra x.asHomogeneousIdeal fun i => ?_)
      fin_cases i
      · exact h0
      · exact h1
      · exact hx2
      · exact h3
      · exact hx4
    refine ⟨⟨Q, hQ_prime, hQ_nirr⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext ?_)⟩
    exact hcomap

lemma range_ιB1_iff (x : F1) :
    x ∈ Set.range ιB1.base ↔
      tS 3 ∈ x.asHomogeneousIdeal ∧ tS 4 ∈ x.asHomogeneousIdeal := by
  constructor
  · rintro ⟨q, rfl⟩
    have h3 : tS 3 ∈ (ιB1.base q).asHomogeneousIdeal := by
      change b1GradedHom (tS 3) ∈ q.asHomogeneousIdeal
      rw [show b1GradedHom (tS 3) = 0 from b1RingHom_tS.2.2.2.1]; exact Ideal.zero_mem _
    have h4 : tS 4 ∈ (ιB1.base q).asHomogeneousIdeal := by
      change b1GradedHom (tS 4) ∈ q.asHomogeneousIdeal
      rw [show b1GradedHom (tS 4) = 0 from b1RingHom_tS.2.2.2.2]; exact Ideal.zero_mem _
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩
    have hker : RingHom.ker b1GradedHom.toRingHom ≤ x.asHomogeneousIdeal.toIdeal := by
      intro b hb
      have hdecomp : ∀ n : ℕ, (DirectSum.decompose scrollGrading b n).1 ∈
          x.asHomogeneousIdeal.toIdeal := by
        intro n
        have hbn_ker : b1GradedHom (DirectSum.decompose scrollGrading b n).1 = 0 := by
          have hproj : GradedRing.proj conicGrading n (b1GradedHom b) = 0 := by
            change b1GradedHom b = 0 at hb; rw [hb]; exact map_zero _
          classical
          have hsum : b = ∑ m ∈ (DirectSum.decompose scrollGrading b).support,
              (DirectSum.decompose scrollGrading b m).1 := by
            conv_lhs => rw [← DirectSum.sum_support_decompose scrollGrading b]
          conv_lhs at hproj => rw [hsum, map_sum, map_sum]
          have hsingle : ∑ m ∈ (DirectSum.decompose scrollGrading b).support,
              GradedRing.proj conicGrading n
                (b1GradedHom (DirectSum.decompose scrollGrading b m).1) =
              b1GradedHom (DirectSum.decompose scrollGrading b n).1 := by
            by_cases hn : n ∈ (DirectSum.decompose scrollGrading b).support
            · rw [Finset.sum_eq_single n]
              · exact DirectSum.decompose_of_mem_same conicGrading
                  (b1GradedHom.map_mem (DirectSum.decompose scrollGrading b n).2)
              · intro m _ hmn
                exact DirectSum.decompose_of_mem_ne conicGrading
                  (b1GradedHom.map_mem (DirectSum.decompose scrollGrading b m).2) hmn
              · intro h; exact absurd hn h
            · refine (Finset.sum_eq_zero fun m hm => ?_).trans ?_
              · exact DirectSum.decompose_of_mem_ne conicGrading
                  (b1GradedHom.map_mem (DirectSum.decompose scrollGrading b m).2)
                  (fun h => hn (h ▸ hm))
              · have hz : DirectSum.decompose scrollGrading b n = 0 :=
                  DFinsupp.notMem_support_iff.mp hn
                rw [hz, ZeroMemClass.coe_zero, map_zero]
          exact hsingle.symm.trans hproj
        obtain ⟨f, hf, hfb⟩ := scrollQuotHom_surj n
          (DirectSum.decompose scrollGrading b n).1 (DirectSum.decompose scrollGrading b n).2
        rw [← hfb]
        let f0 : MvPolynomial (Fin 5) ℂ :=
          MvPolynomial.aeval
            (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
              Fin 5 → MvPolynomial (Fin 5) ℂ) f
        have hf0_zero : scrollQuotHom f0 = 0 := by
          apply Subtype.ext
          change MvPolynomial.aeval scrollGen f0 = 0
          have hlift : ∀ g : MvPolynomial (Fin 5) ℂ,
              (∀ u ∈ g.support, u 0 + u 1 + u 2 = n ∧ u 3 = 0 ∧ u 4 = 0) →
              MvPolynomial.aeval scrollGen g =
                MvPolynomial.X 0 ^ n *
                  MvPolynomial.aeval (![MvPolynomial.X 2, MvPolynomial.X 3] : Fin 2 → P4)
                    (b1Eval (MvPolynomial.aeval scrollGen g)) := by
            intro g hg
            classical
            conv_lhs => rw [g.as_sum]
            conv_rhs => rw [g.as_sum]
            rw [map_sum, map_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u hu => ?_
            rcases hg u hu with ⟨hun, hu3, hu4⟩
            rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul,
              show MvPolynomial.C (g.coeff u) = algebraMap ℂ _ (g.coeff u) from rfl,
              AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
              Finsupp.prod_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_five]
            simp only [hu3, hu4, pow_zero, mul_one, map_mul, map_pow, MvPolynomial.aeval_X,
              scrollGen, Matrix.cons_val, b1Eval, one_mul, ← hun]
            change algebraMap ℂ P4 (g.coeff u) * _ =
              MvPolynomial.X 0 ^ (u 0 + u 1 + u 2) * (algebraMap ℂ P4 (g.coeff u) * _)
            ring
          have hf0_supp : ∀ u ∈ f0.support, u 0 + u 1 + u 2 = n ∧ u 3 = 0 ∧ u 4 = 0 := by
            classical
            have hsub : f0 = ∑ u ∈ f.support.filter (fun u => u 3 = 0 ∧ u 4 = 0),
                MvPolynomial.monomial u (f.coeff u) := by
              dsimp only [f0]
              conv_lhs => rw [f.as_sum]
              rw [map_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hz : u 3 = 0 ∧ u 4 = 0
              · rw [if_pos hz, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
                  Finsupp.prod, map_prod]
                congr 1; refine Finset.prod_congr rfl fun j hj => ?_
                have hne : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
                fin_cases j
                · simp
                · simp
                · simp
                · exact absurd hz.1 hne
                · exact absurd hz.2 hne
              · rw [if_neg hz, MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
                have hp0 : (∏ j ∈ u.support,
                    (MvPolynomial.aeval (R := ℂ)
                      (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
                        Fin 5 → MvPolynomial (Fin 5) ℂ)) (MvPolynomial.X j) ^ u j) = 0 := by
                  by_cases h3' : u 3 = 0
                  · have h4' : u 4 ≠ 0 := fun h => hz ⟨h3', h⟩
                    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h4')
                      (by simp [zero_pow h4'])
                  · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h3')
                      (by simp [zero_pow h3'])
                let ev5 : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
                  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0]
                have hpeq : (∏ j ∈ u.support, ev5 (MvPolynomial.X j ^ u j)) = 0 :=
                  (Finset.prod_congr rfl fun j _ =>
                    map_pow ev5.toRingHom
                      (MvPolynomial.X j : MvPolynomial (Fin 5) ℂ) (u j)).trans hp0
                change ev5 (MvPolynomial.C (f.coeff u)) *
                  (∏ j ∈ u.support, ev5 (MvPolynomial.X j ^ u j)) = 0
                rw [hpeq, mul_zero]
            intro u hu
            have hcoeff : f0.coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
            rw [hsub, MvPolynomial.coeff_sum] at hcoeff
            obtain ⟨v, hv, hvu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
            rw [MvPolynomial.coeff_monomial] at hvu
            by_cases hveq : v = u
            · subst hveq
              rw [Finset.mem_filter] at hv
              have hdeg : (Finsupp.weight 1) v = n := hf (MvPolynomial.mem_support_iff.mp hv.1)
              rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset v (Finset.subset_univ _) _
                (fun _ _ => rfl), Fin.sum_univ_five] at hdeg
              exact ⟨by simpa [hv.2.1, hv.2.2, add_assoc] using hdeg, hv.2.1, hv.2.2⟩
            · exact absurd (if_neg hveq) hvu
          have hb1_f0 : b1Eval (MvPolynomial.aeval scrollGen f0) = 0 := by
            have hsame : b1Eval (MvPolynomial.aeval scrollGen f0) =
                b1Eval (MvPolynomial.aeval scrollGen f) := by
              have hc : (b1Eval.comp (MvPolynomial.aeval scrollGen)).comp
                  (MvPolynomial.aeval
                    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0]) =
                  b1Eval.comp (MvPolynomial.aeval scrollGen) := by
                apply MvPolynomial.algHom_ext; intro i
                fin_cases i <;> simp [b1Eval, scrollGen]
              exact congrArg (· f) hc
            rw [hsame]
            rw [← hfb] at hbn_ker
            exact congrArg Subtype.val hbn_ker
          rw [hlift f0 hf0_supp, hb1_f0, map_zero, mul_zero]
        have hdiff : scrollQuotHom (f - f0) ∈ x.asHomogeneousIdeal.toIdeal := by
          classical
          have hfs : f = ∑ u ∈ f.support, MvPolynomial.monomial u (f.coeff u) := f.as_sum
          have heq : f - f0 = ∑ u ∈ f.support,
              (MvPolynomial.monomial u (f.coeff u) -
                MvPolynomial.aeval
                  (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
                    Fin 5 → MvPolynomial (Fin 5) ℂ)
                  (MvPolynomial.monomial u (f.coeff u))) := by
            rw [Finset.sum_sub_distrib, ← map_sum, ← hfs]
          rw [heq, map_sum]
          refine Ideal.sum_mem _ fun u _ => ?_
          by_cases hz : u 3 = 0 ∧ u 4 = 0
          · have hsame : MvPolynomial.aeval
                (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
                  Fin 5 → MvPolynomial (Fin 5) ℂ) (MvPolynomial.monomial u (f.coeff u)) =
                MvPolynomial.monomial u (f.coeff u) := by
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
              congr 1; refine Finset.prod_congr rfl fun j hj => ?_
              have hne : u j ≠ 0 := Finsupp.mem_support_iff.mp hj
              fin_cases j
              · simp
              · simp
              · simp
              · exact absurd hz.1 hne
              · exact absurd hz.2 hne
            rw [hsame, sub_self, map_zero]; exact Ideal.zero_mem _
          · have hsp0 : MvPolynomial.aeval
                (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
                  Fin 5 → MvPolynomial (Fin 5) ℂ) (MvPolynomial.monomial u (f.coeff u)) = 0 := by
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
              have hp0 : (∏ j ∈ u.support,
                  (![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0] :
                    Fin 5 → MvPolynomial (Fin 5) ℂ) j ^ u j) = 0 := by
                by_cases h3' : u 3 = 0
                · have h4' : u 4 ≠ 0 := fun h => hz ⟨h3', h⟩
                  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h4')
                    (by simp [zero_pow h4'])
                · exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h3')
                    (by simp [zero_pow h3'])
              let ev5 : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
                MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, 0]
              have hpeq : (∏ j ∈ u.support, ev5 (MvPolynomial.X j ^ u j)) = 0 :=
                (Finset.prod_congr rfl fun j _ => by
                  rw [map_pow, MvPolynomial.aeval_X]).trans hp0
              change ev5 (MvPolynomial.C (f.coeff u)) *
                (∏ j ∈ u.support, ev5 (MvPolynomial.X j ^ u j)) = 0
              rw [hpeq, mul_zero]
            rw [hsp0, sub_zero]
            by_cases h3' : u 3 = 0
            · have h4' : 0 < u 4 := Nat.pos_of_ne_zero fun h => hz ⟨h3', h⟩
              have hf1 : MvPolynomial.monomial u (f.coeff u) =
                  MvPolynomial.X 4 * MvPolynomial.monomial (u - Finsupp.single 4 1) (f.coeff u) :=
                    by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h4')]
              have hx4e : scrollQuotHom (MvPolynomial.X 4) = tS 4 :=
                  Subtype.ext (MvPolynomial.aeval_X scrollGen 4)
              rw [hf1, map_mul, hx4e]; exact Ideal.mul_mem_right _ _ h4
            · have h3p : 0 < u 3 := Nat.pos_of_ne_zero h3'
              have hf1 : MvPolynomial.monomial u (f.coeff u) =
                  MvPolynomial.X 3 * MvPolynomial.monomial (u - Finsupp.single 3 1) (f.coeff u) :=
                    by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
                  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h3p)]
              have hx3e : scrollQuotHom (MvPolynomial.X 3) = tS 3 :=
                  Subtype.ext (MvPolynomial.aeval_X scrollGen 3)
              rw [hf1, map_mul, hx3e]; exact Ideal.mul_mem_right _ _ h3
        rw [map_sub, hf0_zero, sub_zero] at hdiff
        exact hdiff
      classical
      have hsum : b = ∑ n ∈ (DirectSum.decompose scrollGrading b).support,
          (DirectSum.decompose scrollGrading b n).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose scrollGrading b]
      rw [hsum]; exact Ideal.sum_mem _ fun n _ => hdecomp n
    have hsurj : Function.Surjective b1GradedHom.toRingHom := fun p => by
      classical
      have hsum : p = ∑ n ∈ (DirectSum.decompose conicGrading p).support,
          (DirectSum.decompose conicGrading p n).1 := by
        conv_lhs => rw [← DirectSum.sum_support_decompose conicGrading p]
      choose a _ ha using fun n => b1GradedHom_surj n
        (DirectSum.decompose conicGrading p n).1 (DirectSum.decompose conicGrading p n).2
      refine ⟨∑ n ∈ (DirectSum.decompose conicGrading p).support, a n, ?_⟩
      rw [map_sum]; conv_rhs => rw [hsum]
      exact Finset.sum_congr rfl fun n _ => ha n
    let Q : HomogeneousIdeal conicGrading :=
      HomogeneousIdeal.map b1GradedHom x.asHomogeneousIdeal
    have hcomap : Q.toIdeal.comap b1GradedHom.toRingHom = x.asHomogeneousIdeal.toIdeal := by
      ext b; constructor
      · intro hb
        change b1GradedHom b ∈ Ideal.map b1GradedHom.toRingHom x.asHomogeneousIdeal.toIdeal at hb
        rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hb
        obtain ⟨a, ha, hab⟩ := hb
        have hsub : b - a ∈ x.asHomogeneousIdeal.toIdeal :=
          hker (by change b1GradedHom.toRingHom (b - a) = 0; rw [map_sub, hab]; exact sub_self _)
        simpa using Ideal.add_mem _ hsub ha
      · intro hb; exact Ideal.mem_map_of_mem _ hb
    have hQ_prime : Q.toIdeal.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top ?_, fun {p₁ p₂} hp => ?_⟩
      · rw [← hcomap, htop]; rfl
      · obtain ⟨a₁, rfl⟩ := hsurj p₁
        obtain ⟨a₂, rfl⟩ := hsurj p₂
        have hmul : a₁ * a₂ ∈ x.asHomogeneousIdeal.toIdeal := by
          rw [← hcomap]; change b1GradedHom (a₁ * a₂) ∈ Q.toIdeal; rwa [map_mul]
        rcases x.isPrime.mem_or_mem hmul with h | h
        · exact Or.inl (Ideal.mem_map_of_mem _ h)
        · exact Or.inr (Ideal.mem_map_of_mem _ h)
    have hQ_nirr : ¬ HomogeneousIdeal.irrelevant conicGrading ≤ Q := by
      intro hle
      have hcg : ∀ j : Fin 3, cG j ∈ Q.toIdeal := fun j =>
        hle (show (DirectSum.decompose conicGrading (cG j) 0 : RConic) = 0 from
          DirectSum.decompose_of_mem_ne conicGrading (cG_mem j) one_ne_zero)
      have hx0 : tS 0 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap]; change b1RingHom (tS 0) ∈ Q.toIdeal; rw [b1RingHom_tS.1]; exact hcg 0
      have hx1 : tS 1 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap]; change b1RingHom (tS 1) ∈ Q.toIdeal; rw [b1RingHom_tS.2.1]; exact hcg 1
      have hx2 : tS 2 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [← hcomap]; change b1RingHom (tS 2) ∈ Q.toIdeal; rw [b1RingHom_tS.2.2.1]; exact hcg 2
      refine x.not_irrelevant_le (irrelevant_le_of_gens_mem (by norm_num : 0 < 3)
        scrollGen_wHomog instScrollGradedAlgebra x.asHomogeneousIdeal fun i => ?_)
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
      · exact h3
      · exact h4
    exact ⟨⟨Q, hQ_prime, hQ_nirr⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

/-- Kernel criterion for `ComponentCutOutBy` on a `Proj.basicOpen` chart `ℂ[X 0, X 1]`. -/
lemma poly2_ker_span_X {R : Type} [CommRing R] (φ : Poly2 →+* R) (j : Fin 2)
    (hkill : φ (MvPolynomial.X j) = 0)
    (hinj : Function.Injective (Polynomial.eval₂RingHom
      (φ.comp MvPolynomial.C) (φ (MvPolynomial.X (1 - j))))) :
    RingHom.ker φ = Ideal.span {MvPolynomial.X j} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hp => by
    rw [Set.mem_singleton_iff.mp hp]; exact hkill)
  intro p hp
  let red : Poly2 →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (if j = 0 then ![0, Polynomial.X] else ![Polynomial.X, 0])
  have hfact : (Polynomial.eval₂RingHom (φ.comp MvPolynomial.C)
      (φ (MvPolynomial.X (1 - j)))).comp red = φ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [red]
    · intro r; fin_cases j <;> fin_cases r
      · simp [red]; exact hkill.symm
      · simp [red]
      · simp [red]
      · simp [red]; exact hkill.symm
  have hred0 : red p = 0 := hinj (by
    rw [map_zero, ← RingHom.comp_apply, hfact]; exact hp)
  let liftP : Polynomial ℂ →+* Poly2 :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (1 - j))
  have hmod : ∀ q : Poly2, q - liftP (red q) ∈ Ideal.span ({MvPolynomial.X j} : Set Poly2) := by
    intro q; induction q using MvPolynomial.induction_on with
    | C c => simp [red, liftP]
    | add p₁ p₂ h₁ h₂ =>
      have : p₁ + p₂ - liftP (red (p₁ + p₂)) =
          (p₁ - liftP (red p₁)) + (p₂ - liftP (red p₂)) := by
        simp only [map_add]; ring
      rw [this]; exact Ideal.add_mem _ h₁ h₂
    | mul_X p₁ r ih =>
      by_cases hrj : r = j
      · subst hrj
        have hr0 : red (MvPolynomial.X r) = 0 := by fin_cases r <;> simp [red]
        rw [map_mul, hr0, mul_zero, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ p₁ (Ideal.subset_span (Set.mem_singleton _))
      · have hlr : liftP (red (MvPolynomial.X r)) = MvPolynomial.X r := by
          fin_cases j <;> fin_cases r
          · exact absurd rfl hrj
          · simp [red, liftP]
          · simp [red, liftP]
          · exact absurd rfl hrj
        have : p₁ * MvPolynomial.X r - liftP (red (p₁ * MvPolynomial.X r)) =
            (p₁ - liftP (red p₁)) * MvPolynomial.X r := by
          rw [map_mul, map_mul, hlr]; ring
        rw [this]; exact Ideal.mul_mem_right _ _ ih
  have hres := hmod p
  rwa [hred0, map_zero, sub_zero] at hres

lemma cutOutBy_of_projMap
    {B : Type} [CommRing B] [Algebra ℂ B] {ℬ : ℕ → Submodule ℂ B} [GradedAlgebra ℬ]
    (q : scrollGrading →+*ᵍ ℬ)
    (hq : ∀ n : ℕ, ∀ b ∈ ℬ n, ∃ a ∈ scrollGrading n, q a = b)
    (hqC : ∀ c : ℂ, q (algebraMap ℂ RScroll c) = algebraMap ℂ B c)
    (k : Fin 4) (j : Fin 2)
    (hkill : HomogeneousLocalization.Away.map q (chartDen k)
      (chartRingEquiv k (MvPolynomial.X j)) = 0)
    (eB : Poly1 ≃+* HomogeneousLocalization.Away ℬ (q (chartDen k)))
    (heC : ∀ c : ℂ, eB (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers (q (chartDen k)))
        (algebraMap ℂ (ℬ 0) c))
    (heX : eB (MvPolynomial.X 0) =
      HomogeneousLocalization.Away.map q (chartDen k)
        (chartRingEquiv k (MvPolynomial.X (1 - j)))) :
    ComponentCutOutBy (Proj.map q (irrelevant_le_of_graded_surj q hq)) (chartU k)
      (chartSecEquiv k (MvPolynomial.X j)) := by
  let f := Proj.map q (irrelevant_le_of_graded_surj q hq)
  let awayF : HomogeneousLocalization.Away scrollGrading (chartDen k) →+*
      HomogeneousLocalization.Away ℬ (q (chartDen k)) :=
    HomogeneousLocalization.Away.map q (chartDen k)
  let isoB := Proj.basicOpenIsoAway ℬ (q (chartDen k)) (q.map_mem (chartDen_mem k)) zero_lt_one
  have hcomm : ∀ p : Poly2,
      (f.app (chartU k)).hom (chartSecEquiv k p) = isoB.hom.hom (awayF (chartRingEquiv k p)) := by
    intro p
    exact congrArg (fun φ => CommRingCat.Hom.hom φ (chartRingEquiv k p))
      (Proj.awayToSection_comp_appLE q (irrelevant_le_of_graded_surj q hq) (chartDen_mem k))
  let φ : Poly2 →+* HomogeneousLocalization.Away ℬ (q (chartDen k)) :=
    awayF.comp (chartRingEquiv k).toRingHom
  have hker_φ : RingHom.ker φ = Ideal.span {MvPolynomial.X j} := by
    refine poly2_ker_span_X φ j hkill ?_
    intro P Q hPQ
    let toPoly1 : Polynomial ℂ →+* Poly1 :=
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
    have hcomp : eB.toRingHom.comp toPoly1 =
        Polynomial.eval₂RingHom (φ.comp MvPolynomial.C) (φ (MvPolynomial.X (1 - j))) := by
      apply Polynomial.ringHom_ext
      · intro c
        have htC : toPoly1 (Polynomial.C c) = MvPolynomial.C c := Polynomial.eval₂_C _ _
        have hrC : (Polynomial.eval₂RingHom (φ.comp MvPolynomial.C)
            (φ (MvPolynomial.X (1 - j)))) (Polynomial.C c) = φ (MvPolynomial.C c) :=
          Polynomial.eval₂_C _ _
        rw [RingHom.comp_apply, htC, hrC]
        change eB (MvPolynomial.C c) = φ (MvPolynomial.C c)
        rw [heC]
        change _ = awayF (chartRingEquiv k (MvPolynomial.C c))
        rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_C]
        apply HomogeneousLocalization.val_injective
        have hv1 : (HomogeneousLocalization.fromZeroRingHom ℬ
            (Submonoid.powers (q (chartDen k))) (algebraMap ℂ (ℬ 0) c)).val =
            Localization.mk (algebraMap ℂ B c) 1 := rfl
        have hv2 : (awayF (HomogeneousLocalization.fromZeroRingHom scrollGrading
            (Submonoid.powers (chartDen k)) (algebraMap ℂ (scrollGrading 0) c))).val =
            Localization.mk (q (algebraMap ℂ RScroll c))
              ⟨q 1, (⟨0, by dsimp only; rw [pow_zero, map_one]⟩ :
                q 1 ∈ Submonoid.powers (q (chartDen k)))⟩ := rfl
        refine hv1.trans (Eq.trans ?_ hv2.symm)
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        dsimp only [OneMemClass.coe_one]; simp only [map_one, one_mul, hqC c]
      · have htX : toPoly1 Polynomial.X = MvPolynomial.X 0 := Polynomial.eval₂_X _ _
        have hrX : (Polynomial.eval₂RingHom (φ.comp MvPolynomial.C)
            (φ (MvPolynomial.X (1 - j)))) Polynomial.X = φ (MvPolynomial.X (1 - j)) :=
          Polynomial.eval₂_X _ _
        rw [RingHom.comp_apply, htX, hrX]; exact heX
    have h1 : toPoly1 P = toPoly1 Q := eB.injective (by
      change (eB.toRingHom.comp toPoly1) P = (eB.toRingHom.comp toPoly1) Q
      rw [hcomp]; exact hPQ)
    let fromPoly1 : Poly1 →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    have hret : fromPoly1.comp toPoly1 = RingHom.id (Polynomial ℂ) := by
      apply Polynomial.ringHom_ext <;> simp [toPoly1, fromPoly1]
    exact (congrArg (· P) hret).symm.trans ((congrArg fromPoly1 h1).trans (congrArg (· Q) hret))
  have hisoB_inj : Function.Injective isoB.hom.hom :=
    isoB.commRingCatIsoToRingEquiv.injective
  ext s; constructor
  · intro hs
    let p := (chartSecEquiv k).symm s
    have hsp : chartSecEquiv k p = s := RingEquiv.apply_symm_apply _ s
    have hp : p ∈ RingHom.ker φ := hisoB_inj (by
      rw [map_zero]; change isoB.hom.hom (awayF (chartRingEquiv k p)) = 0
      rw [← hcomm, hsp]; exact hs)
    rw [hker_φ, Ideal.mem_span_singleton] at hp
    obtain ⟨r, hpr⟩ := hp
    rw [← hsp, hpr, map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨chartSecEquiv k r, rfl⟩
  · intro hs
    rw [Ideal.mem_span_singleton] at hs
    obtain ⟨r, rfl⟩ := hs
    change (f.app (chartU k)).hom _ = 0
    let p := (chartSecEquiv k).symm r
    have hrp : r = chartSecEquiv k p := (RingEquiv.apply_symm_apply _ r).symm
    have hkx : (f.app (chartU k)).hom (chartSecEquiv k (MvPolynomial.X j)) = 0 := by
      rw [hcomm (MvPolynomial.X j), hkill, map_zero]; rfl
    rw [hrp, map_mul, hkx, zero_mul]

lemma b0_disj_0 : ComponentDisjoint ιB0 (chartU 0) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hU; exact hU (((range_ιB0_iff x).mp hx)).2.2

lemma b0_disj_2 : ComponentDisjoint ιB0 (chartU 2) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hU; exact hU (((range_ιB0_iff x).mp hx)).1

lemma b1_disj_0 : ComponentDisjoint ιB1 (chartU 0) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hU; exact hU (((range_ιB1_iff x).mp hx)).1

lemma b1_disj_1 : ComponentDisjoint ιB1 (chartU 1) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hU; exact hU (((range_ιB1_iff x).mp hx)).2

noncomputable def awayCongr {B : Type} [CommRing B] [Algebra ℂ B]
    (ℬ : ℕ → Submodule ℂ B) [GradedAlgebra ℬ] {s₁ s₂ : B} (h : s₁ = s₂) :
    HomogeneousLocalization.Away ℬ s₁ ≃+* HomogeneousLocalization.Away ℬ s₂ :=
  h ▸ RingEquiv.refl _

lemma awayCongr_fromZero {B : Type} [CommRing B] [Algebra ℂ B]
    (ℬ : ℕ → Submodule ℂ B) [GradedAlgebra ℬ] {s₁ s₂ : B} (h : s₁ = s₂) (c : ℬ 0) :
    awayCongr ℬ h (HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s₁) c) =
      HomogeneousLocalization.fromZeroRingHom ℬ (Submonoid.powers s₂) c := by
  subst h; rfl

lemma awayCongr_mk1 {B : Type} [CommRing B] [Algebra ℂ B]
    (ℬ : ℕ → Submodule ℂ B) [GradedAlgebra ℬ] {s₁ s₂ a₁ a₂ : B}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hs₁ : s₁ ∈ ℬ 1) (hs₂ : s₂ ∈ ℬ 1)
    (ha₁ : a₁ ∈ ℬ 1) (ha₂ : a₂ ∈ ℬ 1) :
    awayCongr ℬ hs (mkAway ℬ hs₁ 1 a₁ ha₁) = mkAway ℬ hs₂ 1 a₂ ha₂ := by
  subst hs; subst ha; rfl

lemma b0_cut_1 :
    ComponentCutOutBy ιB0 (chartU 1) (chartSecEquiv 1 (MvPolynomial.X 0)) := by
  have hd : p1Den 1 = b0GradedHom (chartDen 1) := b0GradedHom_tS.2.2.2.2.symm
  refine cutOutBy_of_projMap b0GradedHom b0GradedHom_surj (fun c => MvPolynomial.aeval_C _ c) 1 0 ?_
    ((p1AwayEquiv 1).trans (awayCongr (projGrading 1) hd)) ?_ ?_
  · rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    change Localization.mk (b0GradedHom (tS 3)) _ = _
    rw [b0GradedHom_tS.2.2.2.1, HomogeneousLocalization.val_zero, Localization.mk_zero]
  · intro c
    simp only [RingEquiv.trans_apply]
    rw [p1AwayEquiv_C 1 c]
    exact awayCongr_fromZero (projGrading 1) hd _
  · simp only [RingEquiv.trans_apply]
    rw [p1AwayEquiv_X 1, chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    refine (awayCongr_mk1 (projGrading 1) hd b0GradedHom_tS.2.2.1.symm (p1Den_mem 1)
      (b0GradedHom.map_mem (chartDen_mem 1)) (p1Den_mem 0)
      (b0GradedHom.map_mem (tS_mem 2))).trans ?_
    apply HomogeneousLocalization.val_injective
    have hrhs : (HomogeneousLocalization.Away.map b0GradedHom (chartDen 1)
        (chartCoords 1 (1 - 0))).val =
        Localization.mk (b0GradedHom (tS 2))
          ⟨b0GradedHom (chartDen 1 ^ 1),
            (⟨1, by dsimp only; rw [pow_one, pow_one]⟩ :
              b0GradedHom (chartDen 1 ^ 1) ∈
                Submonoid.powers (b0GradedHom (chartDen 1)))⟩ := rfl
    rw [hrhs, mkAway, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩; dsimp only [OneMemClass.coe_one]; simp only [pow_one, one_mul]

lemma b0_cut_3 :
    ComponentCutOutBy ιB0 (chartU 3) (chartSecEquiv 3 (MvPolynomial.X 1)) := by
  have hd : p1Den 0 = b0GradedHom (chartDen 3) := b0GradedHom_tS.2.2.1.symm
  refine cutOutBy_of_projMap b0GradedHom b0GradedHom_surj (fun c => MvPolynomial.aeval_C _ c) 3 1 ?_
    ((p1AwayEquiv 0).trans (awayCongr (projGrading 1) hd)) ?_ ?_
  · rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    change Localization.mk (b0GradedHom (tS 1)) _ = _
    rw [b0GradedHom_tS.2.1, HomogeneousLocalization.val_zero, Localization.mk_zero]
  · intro c
    simp only [RingEquiv.trans_apply]
    rw [p1AwayEquiv_C 0 c]
    exact awayCongr_fromZero (projGrading 1) hd _
  · simp only [RingEquiv.trans_apply]
    rw [p1AwayEquiv_X 0, chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    refine (awayCongr_mk1 (projGrading 1) hd b0GradedHom_tS.2.2.2.2.symm (p1Den_mem 0)
      (b0GradedHom.map_mem (chartDen_mem 3)) (p1Den_mem 1)
      (b0GradedHom.map_mem (tS_mem 4))).trans ?_
    apply HomogeneousLocalization.val_injective
    have hrhs : (HomogeneousLocalization.Away.map b0GradedHom (chartDen 3)
        (chartCoords 3 (1 - 1))).val =
        Localization.mk (b0GradedHom (tS 4))
          ⟨b0GradedHom (chartDen 3 ^ 1),
            (⟨1, by dsimp only; rw [pow_one, pow_one]⟩ :
              b0GradedHom (chartDen 3 ^ 1) ∈
                Submonoid.powers (b0GradedHom (chartDen 3)))⟩ := rfl
    rw [hrhs, mkAway, HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩; dsimp only [OneMemClass.coe_one]; simp only [pow_one, one_mul]

lemma b1_cut_2 :
    ComponentCutOutBy ιB1 (chartU 2) (chartSecEquiv 2 (MvPolynomial.X 0)) := by
  have hd : b1Den 0 = b1GradedHom (chartDen 2) := b1RingHom_tS.1.symm
  refine cutOutBy_of_projMap b1GradedHom b1GradedHom_surj (fun c => Subtype.ext
    (MvPolynomial.aeval_C _ c)) 2 0 ?_
    ((b1AwayEquiv 0).trans (awayCongr conicGrading hd)) ?_ ?_
  · rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    change Localization.mk (b1GradedHom (tS 3)) _ = _
    rw [show b1GradedHom (tS 3) = 0 from b1RingHom_tS.2.2.2.1,
      HomogeneousLocalization.val_zero, Localization.mk_zero]
  · intro c
    simp only [RingEquiv.trans_apply]
    change awayCongr conicGrading hd (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact awayCongr_fromZero conicGrading hd _
  · simp only [RingEquiv.trans_apply]
    change awayCongr conicGrading hd (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)) = _
    rw [MvPolynomial.eval₂Hom_X',
      chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    refine (awayCongr_mk1 conicGrading hd b1RingHom_tS.2.1.symm (b1Den_mem 0)
      (b1GradedHom.map_mem (chartDen_mem 2)) (cG_mem 1) (b1GradedHom.map_mem (tS_mem 1))).trans ?_
    apply HomogeneousLocalization.val_injective
    have hs1 : b1GradedHom (chartDen 2 ^ 1) ∈
        Submonoid.powers (b1GradedHom (chartDen 2)) :=
      ⟨1, by dsimp only; rw [pow_one, pow_one]⟩
    have hrhs : (HomogeneousLocalization.Away.map b1GradedHom (chartDen 2)
        (chartCoords 2 1)).val =
        Localization.mk (b1GradedHom (tS 1)) ⟨b1GradedHom (chartDen 2 ^ 1), hs1⟩ := rfl
    change (mkAway _ _ _ _ _).val =
      (HomogeneousLocalization.Away.map b1GradedHom (chartDen 2) (chartCoords 2 1)).val
    dsimp only [mkAway]
    rw [hrhs, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩; dsimp only [OneMemClass.coe_one]; simp only [pow_one, one_mul]; rfl

lemma b1_cut_3 :
    ComponentCutOutBy ιB1 (chartU 3) (chartSecEquiv 3 (MvPolynomial.X 0)) := by
  have hd : b1Den 1 = b1GradedHom (chartDen 3) := b1RingHom_tS.2.2.1.symm
  refine cutOutBy_of_projMap b1GradedHom b1GradedHom_surj (fun c => Subtype.ext
    (MvPolynomial.aeval_C _ c)) 3 0 ?_
    ((b1AwayEquiv 1).trans (awayCongr conicGrading hd)) ?_ ?_
  · rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    change Localization.mk (b1GradedHom (tS 4)) _ = _
    rw [show b1GradedHom (tS 4) = 0 from b1RingHom_tS.2.2.2.2,
      HomogeneousLocalization.val_zero, Localization.mk_zero]
  · intro c
    simp only [RingEquiv.trans_apply]
    change awayCongr conicGrading hd (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval₂Hom_C]
    exact awayCongr_fromZero conicGrading hd _
  · simp only [RingEquiv.trans_apply]
    change awayCongr conicGrading hd (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)) = _
    rw [MvPolynomial.eval₂Hom_X',
      chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    refine (awayCongr_mk1 conicGrading hd b1RingHom_tS.2.1.symm (b1Den_mem 1)
      (b1GradedHom.map_mem (chartDen_mem 3)) (cG_mem 1) (b1GradedHom.map_mem (tS_mem 1))).trans ?_
    have hs1 : b1GradedHom (chartDen 3 ^ 1) ∈
        Submonoid.powers (b1GradedHom (chartDen 3)) :=
      ⟨1, by dsimp only; rw [pow_one, pow_one]⟩
    have hc31 : chartCoords 3 1 = mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1) := rfl
    have h10 : (1 : Fin 2) - 0 = 1 := rfl
    rw [h10, hc31]
    apply HomogeneousLocalization.val_injective
    have hrhs : (HomogeneousLocalization.Away.map b1GradedHom (chartDen 3)
        (mkAway scrollGrading (chartDen_mem 3) 1 (tS 1) (tS_mem 1))).val =
        Localization.mk (b1GradedHom (tS 1)) ⟨b1GradedHom (chartDen 3 ^ 1), hs1⟩ := rfl
    dsimp only [mkAway] at hrhs ⊢
    rw [hrhs, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩; dsimp only [OneMemClass.coe_one]; simp only [pow_one, one_mul]; rfl

noncomputable def f1Boundary : RationalSNCBoundary F1 πF1 where
  Idx := Fin 2
  fintypeIdx := inferInstance
  comp i := match i with | 0 => projectiveLine | 1 => B1Scheme
  ι i := match i with | 0 => ιB0 | 1 => ιB1
  closedImm i := by fin_cases i; exacts [closedImm_ιB0, closedImm_ιB1]
  rational i := by
    fin_cases i
    · exact ⟨Iso.refl projectiveLine, by simpa using ιB0_over_C⟩
    · exact ⟨b1IsoP1, b1IsoP1_over_C⟩
  distinct i j hij := by
    have hne01 : Set.range ιB0.base ≠ Set.range ιB1.base := by
      intro heq
      have _ : Nontrivial (HomogeneousLocalization.Away (projGrading 1) (p1Den 1)) :=
        away_nontrivial_of_ne_zero (projGrading 1) (MvPolynomial.X_ne_zero 1)
      have hneP : Nonempty (Spec (CommRingCat.of
          (HomogeneousLocalization.Away (projGrading 1) (p1Den 1)))) := inferInstance
      let q : projectiveLine := p1OpenCover.f 1 hneP.some
      have hq1 : ιB0.base q ∈ chartU 1 := by
        have hmem : q ∈ Proj.basicOpen (projGrading 1) (p1Den 1) := by
          have hr : (Proj.awayι (projGrading 1) (p1Den 1) (p1Den_mem 1) zero_lt_one).opensRange =
              Proj.basicOpen (projGrading 1) (p1Den 1) :=
            Proj.opensRange_awayι (projGrading 1) (p1Den 1) (p1Den_mem 1) zero_lt_one
          change q ∈ (Proj.basicOpen (projGrading 1) (p1Den 1)).carrier
          rw [← hr]; exact ⟨hneP.some, rfl⟩
        change b0GradedHom (tS 4) ∉ q.asHomogeneousIdeal
        rw [b0GradedHom_tS.2.2.2.2]; exact hmem
      have hmem1 : ιB0.base q ∈ Set.range ιB1.base ∩ (chartU 1 : Set F1) :=
        ⟨heq ▸ ⟨q, rfl⟩, hq1⟩
      rw [b1_disj_1] at hmem1
      exact hmem1
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hne01
    · exact hne01.symm
    · exact absurd rfl hij
  snc x := by
    obtain ⟨k, hxk⟩ := chartU_covers x
    fin_cases k
    · refine ⟨chartU 0, chartSecEquiv 0 (MvPolynomial.X 0), chartSecEquiv 0 (MvPolynomial.X 1),
        hxk, chartU_isAffine 0, coordMorphism_chartU_etale 0, ⟨SNCChartType.zero fun i => ?_⟩⟩
      fin_cases i; exacts [b0_disj_0, b1_disj_0]
    · refine ⟨chartU 1, chartSecEquiv 1 (MvPolynomial.X 0), chartSecEquiv 1 (MvPolynomial.X 1),
        hxk, chartU_isAffine 1, coordMorphism_chartU_etale 1,
        ⟨SNCChartType.one 0 b0_cut_1 fun j hj => ?_⟩⟩
      fin_cases j
      · exact absurd rfl hj
      · exact b1_disj_1
    · refine ⟨chartU 2, chartSecEquiv 2 (MvPolynomial.X 0), chartSecEquiv 2 (MvPolynomial.X 1),
        hxk, chartU_isAffine 2, coordMorphism_chartU_etale 2,
        ⟨SNCChartType.one 1 b1_cut_2 fun j hj => ?_⟩⟩
      fin_cases j
      · exact b0_disj_2
      · exact absurd rfl hj
    · refine ⟨chartU 3, chartSecEquiv 3 (MvPolynomial.X 0), chartSecEquiv 3 (MvPolynomial.X 1),
        hxk, chartU_isAffine 3, coordMorphism_chartU_etale 3,
        ⟨SNCChartType.two 1 0 Fin.zero_ne_one.symm b1_cut_3 b0_cut_3 fun r hr1 hr0 => ?_⟩⟩
      fin_cases r
      · exact absurd rfl hr0
      · exact absurd rfl hr1

lemma f1_complement : IsAffinePlaneComplement f1Boundary := by
  refine ⟨chartU 0, chartIso 0, ?_, chartIso_over_C 0⟩
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  constructor
  · intro hx (i : Fin 2)
    fin_cases i
    · exact fun h => hx (((range_ιB0_iff x).mp h)).2.2
    · exact fun h => hx (((range_ιB1_iff x).mp h)).1
  · intro (hnot : ∀ i : Fin 2, x ∉ Set.range (f1Boundary.ι i).base)
    change tS 3 ∉ x.asHomogeneousIdeal
    intro ht3
    have hnb1 : ¬ (tS 3 ∈ x.asHomogeneousIdeal ∧ tS 4 ∈ x.asHomogeneousIdeal) :=
      fun h => hnot 1 ((range_ιB1_iff x).mpr h)
    have ht4 : tS 4 ∉ x.asHomogeneousIdeal := fun h => hnb1 ⟨ht3, h⟩
    have ht0 : tS 0 ∈ x.asHomogeneousIdeal := by
      have hm : tS 0 * tS 4 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [tS_rel_04]; exact Ideal.mul_mem_left _ _ ht3
      exact (x.isPrime.mem_or_mem hm).resolve_right ht4
    have ht1 : tS 1 ∈ x.asHomogeneousIdeal := by
      have hm : tS 1 * tS 4 ∈ x.asHomogeneousIdeal.toIdeal := by
        rw [tS_rel_14]; exact Ideal.mul_mem_left _ _ ht3
      exact (x.isPrime.mem_or_mem hm).resolve_right ht4
    exact hnot 0 ((range_ιB0_iff x).mpr ⟨ht0, ht1, ht3⟩)

/-! ### Section 4b: Big and nef Cartier divisor `C = S` on `𝔽₁` -/

noncomputable instance instFFAlgebra : Algebra ℂ F1.functionField :=
  functionFieldAlgebra F1 πF1

/-- Glue two sections on opens `U, V ⊆ F1` that have the same image in `K(𝔽₁)`. -/
noncomputable def glueTwoSections (U V : F1.Opens) (hU : Nonempty U) (hV : Nonempty V)
    (sU : Γ(F1, U)) (sV : Γ(F1, V)) (heq : toFF U hU sU = toFF V hV sV) :
    Γ(F1, U ⊔ V) := by
  let fam : Bool → F1.Opens := fun b => if b then U else V
  let sf : ∀ b : Bool, F1.presheaf.obj (op (fam b)) := fun b =>
    match b with | true => sU | false => sV
  have hcompat : TopCat.Presheaf.IsCompatible F1.presheaf fam sf := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · rfl
    · have hne : Nonempty ↥(fam false ⊓ fam true) := by
        obtain ⟨⟨xV, hxV⟩⟩ := hV; obtain ⟨⟨xU, hxU⟩⟩ := hU
        obtain ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ F1 _ _
          (V : Set F1) (U : Set F1) V.isOpen U.isOpen ⟨xV, trivial, hxV⟩ ⟨xU, trivial, hxU⟩
        exact ⟨⟨z, hz⟩⟩
      apply toFF_injective _ hne
      have h1 := toFF_res (inf_le_left : V ⊓ U ≤ V) hV hne sV
      have h2 := toFF_res (inf_le_right : V ⊓ U ≤ U) hU hne sU
      exact h1.trans (heq.symm.trans h2.symm)
    · have hne : Nonempty ↥(fam true ⊓ fam false) := by
        obtain ⟨⟨xU, hxU⟩⟩ := hU; obtain ⟨⟨xV, hxV⟩⟩ := hV
        obtain ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ F1 _ _
          (U : Set F1) (V : Set F1) U.isOpen V.isOpen ⟨xU, trivial, hxU⟩ ⟨xV, trivial, hxV⟩
        exact ⟨⟨z, hz⟩⟩
      apply toFF_injective _ hne
      have h1 := toFF_res (inf_le_left : U ⊓ V ≤ U) hU hne sU
      have h2 := toFF_res (inf_le_right : U ⊓ V ≤ V) hV hne sV
      exact h1.trans (heq.trans h2.symm)
    · rfl
  have hsup : iSup fam = U ⊔ V := by
    apply le_antisymm
    · refine iSup_le fun b => ?_; cases b; exacts [le_sup_right, le_sup_left]
    · exact sup_le (le_iSup fam true) (le_iSup fam false)
  have hgl := ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F1.presheaf).mp
    F1.sheaf.property) fam sf (fun b₁ b₂ => hcompat b₁ b₂)
  exact F1.presheaf.map (eqToHom hsup.symm).op (Classical.choose hgl)

lemma toFF_glueTwoSections (U V : F1.Opens) (hU : Nonempty U) (hV : Nonempty V)
    (hUV : Nonempty ↥(U ⊔ V)) (sU : Γ(F1, U)) (sV : Γ(F1, V))
    (heq : toFF U hU sU = toFF V hV sV) :
    toFF (U ⊔ V) hUV (glueTwoSections U V hU hV sU sV heq) = toFF U hU sU := by
  rw [← toFF_res (le_sup_left : U ≤ U ⊔ V) hUV hU]
  congr 1
  let fam : Bool → F1.Opens := fun b => if b then U else V
  let sf : ∀ b : Bool, F1.presheaf.obj (op (fam b)) := fun b =>
    match b with | true => sU | false => sV
  have hgl : ∃ g : F1.presheaf.obj (op (iSup fam)),
      (∀ b : Bool, F1.presheaf.map (Opens.leSupr fam b).op g = sf b) ∧
      ∀ y, (∀ b : Bool, F1.presheaf.map (Opens.leSupr fam b).op y = sf b) → y = g :=
    ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F1.presheaf).mp F1.sheaf.property)
      fam sf (by
        intro b₁ b₂; cases b₁ <;> cases b₂
        · rfl
        · have hne : Nonempty ↥(fam false ⊓ fam true) := by
            obtain ⟨⟨xV, hxV⟩⟩ := hV; obtain ⟨⟨xU, hxU⟩⟩ := hU
            obtain ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ F1 _ _
              (V : Set F1) (U : Set F1) V.isOpen U.isOpen ⟨xV, trivial, hxV⟩ ⟨xU, trivial, hxU⟩
            exact ⟨⟨z, hz⟩⟩
          apply toFF_injective _ hne
          exact (toFF_res (inf_le_left : V ⊓ U ≤ V) hV hne sV).trans
            (heq.symm.trans (toFF_res (inf_le_right : V ⊓ U ≤ U) hU hne sU).symm)
        · have hne : Nonempty ↥(fam true ⊓ fam false) := by
            obtain ⟨⟨xU, hxU⟩⟩ := hU; obtain ⟨⟨xV, hxV⟩⟩ := hV
            obtain ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ F1 _ _
              (U : Set F1) (V : Set F1) U.isOpen V.isOpen ⟨xU, trivial, hxU⟩ ⟨xV, trivial, hxV⟩
            exact ⟨⟨z, hz⟩⟩
          apply toFF_injective _ hne
          exact (toFF_res (inf_le_left : U ⊓ V ≤ U) hU hne sU).trans
            (heq.trans (toFF_res (inf_le_right : U ⊓ V ≤ V) hV hne sV).symm)
        · rfl)
  dsimp only [glueTwoSections]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact (Classical.choose_spec hgl).1 true

noncomputable def divU : Fin 3 → F1.Opens
  | 0 => chartU 2
  | 1 => chartU 3
  | 2 => chartU 0 ⊔ chartU 1

lemma divU_nonempty (a : Fin 3) : Nonempty (divU a) := by
  fin_cases a
  · exact chartU_nonempty 2
  · exact chartU_nonempty 3
  · exact ⟨⟨(chartU_nonempty 0).some.1, Or.inl (chartU_nonempty 0).some.2⟩⟩

noncomputable def divF : Fin 3 → (F1.functionField)ˣ
  | 0 => Units.mk0 (ffEquiv xK⁻¹) fun h =>
      inv_ne_zero xK_ne_zero (ffEquiv.injective (h.trans (map_zero _).symm))
  | 1 => Units.mk0 (ffEquiv (xK * tK)⁻¹) fun h =>
      inv_ne_zero (mul_ne_zero xK_ne_zero tK_ne_zero)
        (ffEquiv.injective (h.trans (map_zero _).symm))
  | 2 => 1

/-- Basepoint-free regular ratios `f a / f b ∈ Γ(𝔽₁, divU a)` for all `a, b : Fin 3`. -/
lemma regRatio_glue_0 :
    toFF (chartU 0) (chartU_nonempty 0) (chartSecEquiv 0 (MvPolynomial.X 0)) =
      toFF (chartU 1) (chartU_nonempty 1)
        (chartSecEquiv 1 (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  rw [← ffEquiv_chartToK 0, ← ffEquiv_chartToK 1]; congr 1
  have h0 : chartToK 0 (MvPolynomial.X 0) = xK := by rw [chartToK_zero]; rfl
  have h1 : chartToK 1 (MvPolynomial.X 0 * MvPolynomial.X 1) = tK⁻¹ * (xK * tK) := by
    rw [map_mul]
    have ha : chartToK 1 (MvPolynomial.X 0) = tK⁻¹ := MvPolynomial.aeval_X _ 0
    have hb : chartToK 1 (MvPolynomial.X 1) = xK * tK := MvPolynomial.aeval_X _ 1
    rw [ha, hb]
  rw [h0, h1]; have := tK_ne_zero; field_simp

lemma regRatio_glue_1 :
    toFF (chartU 0) (chartU_nonempty 0)
        (chartSecEquiv 0 (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      toFF (chartU 1) (chartU_nonempty 1) (chartSecEquiv 1 (MvPolynomial.X 1)) := by
  rw [← ffEquiv_chartToK 0, ← ffEquiv_chartToK 1]; congr 1; rw [chartToK_zero]
  have ha : toK2 (MvPolynomial.X 0 * MvPolynomial.X 1) = xK * tK := map_mul _ _ _
  have hb : chartToK 1 (MvPolynomial.X 1) = xK * tK := MvPolynomial.aeval_X _ 1
  rw [ha, hb]

noncomputable def regRatio : ∀ (a : Fin 3), Fin 3 → Γ(F1, divU a)
  | 0, 0 => 1
  | 0, 1 => chartSecEquiv 2 (MvPolynomial.X 1)
  | 0, 2 => chartSecEquiv 2 (MvPolynomial.X 0)
  | 1, 0 => chartSecEquiv 3 (MvPolynomial.X 1)
  | 1, 1 => 1
  | 1, 2 => chartSecEquiv 3 (MvPolynomial.X 0)
  | 2, 0 => glueTwoSections (chartU 0) (chartU 1) (chartU_nonempty 0) (chartU_nonempty 1)
      (chartSecEquiv 0 (MvPolynomial.X 0))
      (chartSecEquiv 1 (MvPolynomial.X 0 * MvPolynomial.X 1)) regRatio_glue_0
  | 2, 1 => glueTwoSections (chartU 0) (chartU 1) (chartU_nonempty 0) (chartU_nonempty 1)
      (chartSecEquiv 0 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (chartSecEquiv 1 (MvPolynomial.X 1)) regRatio_glue_1
  | 2, 2 => 1

lemma toFF_regRatio (a b : Fin 3) :
    toFF (divU a) (divU_nonempty a) (regRatio a b) = (divF a).val / (divF b).val := by
  have hx := xK_ne_zero
  have ht := tK_ne_zero
  fin_cases a <;> fin_cases b
  · change toFF _ _ 1 = (divF 0).val / (divF 0).val
    rw [map_one, div_self (Units.ne_zero _)]
  · change toFF (chartU 2) _ (chartSecEquiv 2 (MvPolynomial.X 1)) =
      ffEquiv xK⁻¹ / ffEquiv (xK * tK)⁻¹
    rw [← ffEquiv_chartToK 2, ← map_div₀]; congr 1
    rw [show chartToK 2 (MvPolynomial.X 1) = tK from MvPolynomial.aeval_X _ 1]; field_simp
  · change toFF (chartU 2) _ (chartSecEquiv 2 (MvPolynomial.X 0)) = ffEquiv xK⁻¹ / 1
    rw [← ffEquiv_chartToK 2, div_one]; congr 1
    exact MvPolynomial.aeval_X _ 0
  · change toFF (chartU 3) _ (chartSecEquiv 3 (MvPolynomial.X 1)) =
      ffEquiv (xK * tK)⁻¹ / ffEquiv xK⁻¹
    rw [← ffEquiv_chartToK 3, ← map_div₀]; congr 1
    rw [show chartToK 3 (MvPolynomial.X 1) = tK⁻¹ from MvPolynomial.aeval_X _ 1]; field_simp
  · change toFF _ _ 1 = (divF 1).val / (divF 1).val
    rw [map_one, div_self (Units.ne_zero _)]
  · change toFF (chartU 3) _ (chartSecEquiv 3 (MvPolynomial.X 0)) =
      ffEquiv (xK * tK)⁻¹ / 1
    rw [← ffEquiv_chartToK 3, div_one]; congr 1
    exact MvPolynomial.aeval_X _ 0
  · exact (toFF_glueTwoSections (chartU 0) (chartU 1) (chartU_nonempty 0)
      (chartU_nonempty 1) (divU_nonempty 2) (chartSecEquiv 0 (MvPolynomial.X 0))
      (chartSecEquiv 1 (MvPolynomial.X 0 * MvPolynomial.X 1)) regRatio_glue_0).trans (by
        change toFF (chartU 0) _ (chartSecEquiv 0 (MvPolynomial.X 0)) = 1 / ffEquiv xK⁻¹
        rw [← ffEquiv_chartToK 0, chartToK_zero, ← map_one ffEquiv, ← map_div₀ ffEquiv]
        exact congrArg ffEquiv (by change xK = 1 / xK⁻¹; field_simp))
  · exact (toFF_glueTwoSections (chartU 0) (chartU 1) (chartU_nonempty 0)
      (chartU_nonempty 1) (divU_nonempty 2)
      (chartSecEquiv 0 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (chartSecEquiv 1 (MvPolynomial.X 1)) regRatio_glue_1).trans (by
    change toFF (chartU 0) _ (chartSecEquiv 0 (MvPolynomial.X 0 * MvPolynomial.X 1)) =
      1 / ffEquiv (xK * tK)⁻¹
    rw [← ffEquiv_chartToK 0, chartToK_zero, ← map_one ffEquiv, ← map_div₀ ffEquiv]
    exact congrArg ffEquiv (by
      have hm : toK2 (MvPolynomial.X 0 * MvPolynomial.X 1) = xK * tK := map_mul _ _ _
      rw [hm]; field_simp))
  · change toFF _ _ 1 = (1 : F1.functionField) / 1
    rw [map_one, div_one]

noncomputable def f1Divisor : CartierDivisor F1 where
  Idx := Fin 3
  U := divU
  nonempty := divU_nonempty
  covers x := by
    obtain ⟨k, hxk⟩ := chartU_covers x
    fin_cases k
    · exact ⟨2, Or.inl hxk⟩
    · exact ⟨2, Or.inr hxk⟩
    · exact ⟨0, hxk⟩
    · exact ⟨1, hxk⟩
  f := divF
  compat a b hab := by
    let uab : Γ(F1, divU a ⊓ divU b) := F1.presheaf.map (homOfLE inf_le_left).op (regRatio a b)
    let uba : Γ(F1, divU a ⊓ divU b) := F1.presheaf.map (homOfLE inf_le_right).op (regRatio b a)
    have hmul : uab * uba = 1 := toFF_injective _ hab (by
      rw [map_mul, map_one, toFF_res inf_le_left (divU_nonempty a) hab,
        toFF_res inf_le_right (divU_nonempty b) hab, toFF_regRatio, toFF_regRatio,
        div_mul_div_cancel₀ (Units.ne_zero _), div_self (Units.ne_zero _)])
    exact ⟨⟨uab, uba, hmul, mul_comm uba uab ▸ hmul⟩,
      (toFF_res inf_le_left (divU_nonempty a) hab (regRatio a b)).trans (toFF_regRatio a b)⟩

lemma f1_nef : IsNef F1 πF1 f1Divisor := by
  intro Γ _ _ πΓ hcurve ν _ a₀ ha₀
  obtain ⟨⟨N, ιΓ, hclΓ, _⟩, _⟩ := hcurve
  have _ : IsClosedImmersion ιΓ := hclΓ
  have _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra
  have _ : NoetherianSpace Γ :=
      @noetherianSpace_of_closedImm_proj N MvPolynomial.gradedAlgebra Γ ιΓ hclΓ
  let V₀ : Γ.Opens := (Opens.map ν.base).obj (f1Divisor.U a₀)
  have hnonneg : ∀ p : Γ, 0 ≤ pullbackMultiplicity f1Divisor ν a₀ ha₀ p := by
    intro p
    dsimp only [pullbackMultiplicity]
    set a : Fin 3 := Classical.choose (f1Divisor.covers (ν.base p))
    have hpa : p ∈ (Opens.map ν.base).obj (f1Divisor.U a) :=
      Classical.choose_spec (f1Divisor.covers (ν.base p))
    set Va : Γ.Opens := (Opens.map ν.base).obj (f1Divisor.U a)
    have hneV : Nonempty ↥(Va ⊓ V₀) :=
      let ⟨z, _, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (Va : Set Γ) (V₀ : Set Γ)
        Va.isOpen V₀.isOpen ⟨p, trivial, hpa⟩ (let ⟨q, hq⟩ := ha₀; ⟨q, trivial, hq⟩)
      ⟨⟨z, hz⟩⟩
    have hneU : Nonempty ↥(f1Divisor.U a ⊓ f1Divisor.U a₀) :=
      let ⟨q, hq⟩ := hneV; ⟨⟨ν.base q, hq⟩⟩
    set u : (Γ(F1, f1Divisor.U a ⊓ f1Divisor.U a₀))ˣ :=
      Classical.choose (f1Divisor.compat a a₀ hneU)
    have hu_spec : toFF _ hneU u.val = (divF a).val / (divF a₀).val :=
      Classical.choose_spec (f1Divisor.compat a a₀ hneU)
    have hu_eq : u.val =
        F1.presheaf.map (homOfLE inf_le_left).op (regRatio a a₀) :=
      toFF_injective _ hneU (hu_spec.trans ((toFF_res inf_le_left (divU_nonempty a) hneU _).trans
        (toFF_regRatio a a₀)).symm)
    let s : Γ(Γ, Va) := (ν.app (f1Divisor.U a)).hom (regRatio a a₀)
    have hres : Γ.presheaf.map (homOfLE (inf_le_left : Va ⊓ V₀ ≤ Va)).op s =
        (ν.app (f1Divisor.U a ⊓ f1Divisor.U a₀)).hom u.val := by
      rw [hu_eq]
      exact (congrArg (fun φ => φ.hom (regRatio a a₀))
        (ν.naturality (homOfLE (inf_le_left : f1Divisor.U a ⊓ f1Divisor.U a₀ ≤
          f1Divisor.U a)).op)).symm
    have hgerm : @Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV
        ((ν.app (f1Divisor.U a ⊓ f1Divisor.U a₀)).hom u.val) =
        @Scheme.germToFunctionField Γ _ Va ⟨⟨p, hpa⟩⟩ s := by
      rw [← hres]
      exact Γ.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint Γ) _ s
    have hunit_g : IsUnit (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV
        ((ν.app (f1Divisor.U a ⊓ f1Divisor.U a₀)).hom u.val)) :=
      ((Units.map (ν.app (f1Divisor.U a ⊓ f1Divisor.U a₀)).hom.toMonoidHom u).isUnit).map
        (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV).hom
    change 0 ≤ Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV ((ν.app (f1Divisor.U a ⊓
      f1Divisor.U a₀)).hom u.val)) p
    rw [hgerm]
    exact ord_nonneg_of_regular Va hpa s (hgerm ▸ hunit_g.ne_zero)
  have hzero_on_V0 : ∀ p : Γ, p ∈ V₀ → pullbackMultiplicity f1Divisor ν a₀ ha₀ p = 0 := by
    intro p hp0
    dsimp only [pullbackMultiplicity]
    set a : Fin 3 := Classical.choose (f1Divisor.covers (ν.base p))
    have hpa : p ∈ (Opens.map ν.base).obj (f1Divisor.U a) :=
      Classical.choose_spec (f1Divisor.covers (ν.base p))
    set Va : Γ.Opens := (Opens.map ν.base).obj (f1Divisor.U a)
    have hp : p ∈ Va ⊓ V₀ := ⟨hpa, hp0⟩
    have hneV : Nonempty ↥(Va ⊓ V₀) := ⟨⟨p, hp⟩⟩
    have hneU : Nonempty ↥(f1Divisor.U a ⊓ f1Divisor.U a₀) :=
      let ⟨q, hq⟩ := hneV; ⟨⟨ν.base q, hq⟩⟩
    set u : (Γ(F1, f1Divisor.U a ⊓ f1Divisor.U a₀))ˣ :=
      Classical.choose (f1Divisor.compat a a₀ hneU)
    let v : (Γ(Γ, Va ⊓ V₀))ˣ :=
      Units.map (ν.app (f1Divisor.U a ⊓ f1Divisor.U a₀)).hom.toMonoidHom u
    by_cases hc : Order.coheight p = 1
    · let _ : Nonempty ↥(Va ⊓ V₀) := hneV
      have h1 : 0 ≤ Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV v.val) p :=
        ord_nonneg_of_regular (Va ⊓ V₀) hp v.val
          ((v.isUnit.map (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV).hom).ne_zero)
      have h2 : 0 ≤ Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV (v⁻¹).val) p :=
        ord_nonneg_of_regular (Va ⊓ V₀) hp (v⁻¹).val
          (((v⁻¹).isUnit.map (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV).hom).ne_zero)
      have hord1 : Scheme.ord (1 : Γ.functionField) p = 0 := by
        have h11 := Scheme.ord_mul (x := p)
          (one_ne_zero : (1 : Γ.functionField) ≠ 0) one_ne_zero
        rw [one_mul] at h11; omega
      have hsum0 : Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV v.val) p +
          Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV (v⁻¹).val) p = 0 := by
        rw [← Scheme.ord_mul
          ((v.isUnit.map (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV).hom).ne_zero)
          (((v⁻¹).isUnit.map (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV).hom).ne_zero),
          ← map_mul, Units.mul_inv, map_one, hord1]
      change Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV v.val) p = 0
      omega
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hc _
  have hsupp : Function.support (pullbackMultiplicity f1Divisor ν a₀ ha₀) ⊆
      {p : Γ | p ∉ V₀ ∧ Order.coheight p = 1} := by
    intro p hp
    rw [Function.mem_support] at hp
    refine ⟨fun hp0 => hp (hzero_on_V0 p hp0), ?_⟩
    by_contra hc
    exact hp (Scheme.ord_eq_zero_of_coheight_neq_one hc _)
  exact ⟨(finite_coheight_one_compl V₀ ha₀).subset hsupp, finsum_nonneg hnonneg⟩

/-! ### Closed points on `chartU k` and rational regularity at a point -/

/-- Closed point of `chartU k` with coordinates `v : Fin 2 → ℂ`. -/
noncomputable def chartPoint (k : Fin 4) (v : Fin 2 → ℂ) : F1 :=
  (chartU k).ι.base ((chartIso k).inv.base
    ⟨RingHom.ker (MvPolynomial.eval v),
      RingHom.ker_isPrime (MvPolynomial.eval v)⟩)

lemma chartPoint_mem (k : Fin 4) (v : Fin 2 → ℂ) : chartPoint k v ∈ chartU k := by
  dsimp only [chartPoint]
  exact ((chartIso k).inv.base _).2

lemma chartPoint_mem_basicOpen (k : Fin 4) (v : Fin 2 → ℂ) (q : Poly2) :
    chartPoint k v ∈ F1.basicOpen (chartSecEquiv k q) ↔ MvPolynomial.eval v q ≠ 0 := by
  let pt : affinePlane :=
    ⟨RingHom.ker (MvPolynomial.eval v), RingHom.ker_isPrime (MvPolynomial.eval v)⟩
  let uPt : (chartU k).toScheme := (chartIso k).inv.base pt
  have h1 : chartPoint k v ∈ F1.basicOpen (chartSecEquiv k q) ↔
      uPt ∈ (chartU k).toScheme.basicOpen (((chartU k).ι.app (chartU k)).hom (chartSecEquiv k q)) :=
        by
    change uPt ∈ (Opens.map (chartU k).ι.base).obj (F1.basicOpen (chartSecEquiv k q)) ↔ _
    rw [Scheme.preimage_basicOpen]
  have h1' : (chartU k).toScheme.basicOpen
        (((chartU k).ι.app (chartU k)).hom (chartSecEquiv k q)) =
      (chartU k).toScheme.basicOpen ((chartU k).topIso.inv.hom (chartSecEquiv k q)) := by
    have h1a : (chartU k).ι.app (chartU k) = F1.presheaf.map (eqToHom (by
        ext x; exact ⟨by rintro ⟨y, _, rfl⟩; exact y.2,
          fun hx => ⟨⟨x, hx⟩, hx, rfl⟩⟩)).op := Scheme.Opens.ι_app_self (chartU k)
    have h2a : (chartU k).topIso.inv =
        F1.presheaf.map (eqToHom (chartU k).ι_image_top).op :=
      Scheme.Opens.topIso_inv (chartU k)
    have hres : ((chartU k).ι.app (chartU k)).hom (chartSecEquiv k q) =
        ((chartU k).toScheme.presheaf.map
          (homOfLE (le_top : (chartU k).ι ⁻¹ᵁ chartU k ≤ ⊤)).op).hom
          ((chartU k).topIso.inv.hom (chartSecEquiv k q)) := by
      have hle : (chartU k).ι ''ᵁ ((chartU k).ι ⁻¹ᵁ chartU k) ≤ (chartU k).ι ''ᵁ ⊤ := by
        rintro _ ⟨y, _, rfl⟩; exact ⟨y, trivial, rfl⟩
      have hcomp := @Functor.map_comp _ _ _ _ F1.presheaf
        (op (chartU k)) (op ((chartU k).ι ''ᵁ ⊤))
        (op ((chartU k).ι ''ᵁ ((chartU k).ι ⁻¹ᵁ chartU k)))
        (eqToHom (chartU k).ι_image_top).op (homOfLE hle).op
      have hceq : (chartU k).ι.app (chartU k) =
          F1.presheaf.map (eqToHom (chartU k).ι_image_top).op ≫
            F1.presheaf.map (homOfLE hle).op :=
        h1a.trans ((congrArg F1.presheaf.map (Subsingleton.elim _ _)).trans hcomp)
      have hca : (F1.presheaf.map (eqToHom (chartU k).ι_image_top).op ≫
          F1.presheaf.map (homOfLE hle).op).hom (chartSecEquiv k q) =
          (F1.presheaf.map (homOfLE hle).op).hom
            ((F1.presheaf.map (eqToHom (chartU k).ι_image_top).op).hom
              (chartSecEquiv k q)) := rfl
      have h2ap : (F1.presheaf.map (eqToHom (chartU k).ι_image_top).op).hom
          (chartSecEquiv k q) = (chartU k).topIso.inv.hom (chartSecEquiv k q) :=
        congrArg (fun φ => φ.hom (chartSecEquiv k q)) h2a.symm
      have h3ap : (F1.presheaf.map (homOfLE hle).op).hom
          ((chartU k).topIso.inv.hom (chartSecEquiv k q)) =
          ((chartU k).toScheme.presheaf.map
            (homOfLE (le_top : (chartU k).ι ⁻¹ᵁ chartU k ≤ ⊤)).op).hom
            ((chartU k).topIso.inv.hom (chartSecEquiv k q)) := rfl
      exact (congrArg (fun φ => φ.hom (chartSecEquiv k q)) hceq).trans
        (hca.trans ((congrArg (F1.presheaf.map (homOfLE hle).op).hom h2ap).trans h3ap))
    rw [hres, Scheme.basicOpen_res]
    exact inf_eq_right.mpr (fun y _ => y.2)
  rw [h1, h1']
  have h2 : uPt ∈ (chartU k).toScheme.basicOpen ((chartU k).topIso.inv.hom (chartSecEquiv k q)) ↔
      pt ∈ affinePlane.basicOpen
        (((chartIso k).inv.appTop).hom ((chartU k).topIso.inv.hom (chartSecEquiv k q))) := by
    have hpre := Scheme.preimage_basicOpen (chartIso k).inv
      ((chartU k).topIso.inv.hom (chartSecEquiv k q))
    exact Iff.of_eq (congrArg (fun W : affinePlane.Opens => pt ∈ W) hpre)
  rw [h2]
  have happ : ((chartIso k).inv.appTop).hom ((chartU k).topIso.inv.hom (chartSecEquiv k q)) =
      (Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom q := by
    have hiso : (chartIso k).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Poly2)).inv.hom q) =
        (chartU k).topIso.inv.hom (chartSecEquiv k q) := by
      let fRing : CommRingCat.of Poly2 ⟶
          CommRingCat.of (HomogeneousLocalization.Away scrollGrading (chartDen k)) :=
        (chartRingEquiv k).toCommRingCatIso.hom
      have hsp := congrArg (fun φ => φ.hom q)
        (Scheme.ΓSpecIso_inv_naturality fRing).symm
      change ((Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one).hom ≫
        Spec.map (CommRingCat.ofHom (chartRingEquiv k).toRingHom)).appTop.hom _ = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact (congrArg (Proj.basicOpenToSpec scrollGrading (chartDen k)).appTop.hom hsp).trans
        (basicOpenToSpec_appTop_inv k (chartRingEquiv k q))
    rw [← hiso, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
      Scheme.Hom.id_appTop]; rfl
  rw [happ, AlgebraicGeometry.basicOpen_eq_of_affine]
  exact Iff.rfl

/-- Every section `r ∈ Γ(𝔽₁, V)` on an open `V ∋ chartPoint k v` equals
`chartToK k P / chartToK k Q` in `K2` for some `P, Q : Poly2` with `eval v Q ≠ 0`. -/
lemma exists_basicOpen_chartPoint (k : Fin 4) (v : Fin 2 → ℂ)
    {V : F1.Opens} (hxV : chartPoint k v ∈ V) :
    ∃ q : Poly2, MvPolynomial.eval v q ≠ 0 ∧
      F1.basicOpen (chartSecEquiv k q) ≤ V ⊓ chartU k := by
  have hx : chartPoint k v ∈ V ⊓ chartU k := ⟨hxV, chartPoint_mem k v⟩
  obtain ⟨r, hrle, hxr⟩ :=
    (chartU_isAffine k).exists_basicOpen_le ⟨chartPoint k v, hx⟩ (chartPoint_mem k v)
  refine ⟨(chartSecEquiv k).symm r, ?_, ?_⟩
  · rw [← chartPoint_mem_basicOpen, RingEquiv.apply_symm_apply]; exact hxr
  · rw [RingEquiv.apply_symm_apply]; exact hrle

lemma chartToK_ne_zero (k : Fin 4) {q : Poly2} (hq : q ≠ 0) :
    chartToK k q ≠ 0 := by
  intro h0
  have h1 : toFF (chartU k) (chartU_nonempty k) (chartSecEquiv k q) = 0 := by
    rw [← ffEquiv_chartToK, h0, map_zero]
  exact hq ((chartSecEquiv k).injective
    ((toFF_injective _ (chartU_nonempty k) (h1.trans (map_zero _).symm)).trans (map_zero _).symm))

lemma section_to_ratio_at_chartPoint (k : Fin 4) (v : Fin 2 → ℂ)
    {V : F1.Opens} (hxV : chartPoint k v ∈ V) (r : Γ(F1, V)) :
    ∃ P Q : Poly2, MvPolynomial.eval v Q ≠ 0 ∧
      ffEquiv.symm (toFF V ⟨⟨chartPoint k v, hxV⟩⟩ r) = chartToK k P / chartToK k Q := by
  obtain ⟨q, hqv, hle⟩ := exists_basicOpen_chartPoint k v hxV
  let s : Γ(F1, chartU k) := chartSecEquiv k q
  let W : F1.Opens := F1.basicOpen s
  have hW_mem : chartPoint k v ∈ W := (chartPoint_mem_basicOpen k v q).mpr hqv
  have hW_ne : Nonempty W := ⟨⟨chartPoint k v, hW_mem⟩⟩
  have hWV : W ≤ V := hle.trans inf_le_left
  have hWU : W ≤ chartU k := F1.basicOpen_le s
  let _ : Algebra Γ(F1, chartU k) Γ(F1, W) := (F1.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have _ : IsLocalization.Away s Γ(F1, W) := (chartU_isAffine k).isLocalization_basicOpen s
  obtain ⟨⟨a, _, m, rfl⟩, ha⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers s) (F1.presheaf.map (homOfLE hWV).op r)
  dsimp only at ha
  have hmul : F1.presheaf.map (homOfLE hWU).op (s ^ m) *
      F1.presheaf.map (homOfLE hWV).op r = F1.presheaf.map (homOfLE hWU).op a := by
    rw [← ha]; exact IsLocalization.mk'_spec' Γ(F1, W) a ⟨s ^ m, (⟨m,
      rfl⟩ : s ^ m ∈ Submonoid.powers s)⟩
  let P : Poly2 := (chartSecEquiv k).symm a
  let Q : Poly2 := q ^ m
  have hQv : MvPolynomial.eval v Q ≠ 0 := by rw [map_pow]; exact pow_ne_zero m hqv
  have hQ0 : Q ≠ 0 := fun h => hQv (by rw [h, map_zero])
  refine ⟨P, Q, hQv, ?_⟩
  have hff := congrArg (toFF W hW_ne) hmul
  rw [map_mul, toFF_res hWU (chartU_nonempty k) hW_ne,
    toFF_res hWV ⟨⟨chartPoint k v, hxV⟩⟩ hW_ne,
    toFF_res hWU (chartU_nonempty k) hW_ne] at hff
  have hsQ : s ^ m = chartSecEquiv k Q := (map_pow (chartSecEquiv k) q m).symm
  have haP : a = chartSecEquiv k P := (RingEquiv.apply_symm_apply _ a).symm
  rw [hsQ, haP, ← ffEquiv_chartToK, ← ffEquiv_chartToK] at hff
  apply eq_div_of_mul_eq (chartToK_ne_zero k hQ0)
  rw [mul_comm]
  apply ffEquiv.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hff]

/-! ### Bigness of `C = S` (`h⁰(𝔽₁, 𝒪(m C)) = (m + 1)(m + 2)/2 ≥ m² / 2`) -/

lemma exists_reduced_poly2 (a b : Poly2) (hb : b ≠ 0) :
    ∃ P Q : Poly2, Q ≠ 0 ∧ IsRelPrime P Q ∧ toK2 a / toK2 b = toK2 P / toK2 Q := by
  have hrec : ∀ (n : ℕ) (x y : Poly2), y ≠ 0 →
      (UniqueFactorizationMonoid.factors y).card ≤ n →
      ∃ P Q d : Poly2, x = d * P ∧ y = d * Q ∧ IsRelPrime P Q := by
    intro n; induction n with
    | zero =>
      intro x y hy hcard
      refine ⟨x, y, 1, (one_mul x).symm, (one_mul y).symm, fun w _ hwy => ?_⟩
      by_contra hnu
      obtain ⟨q, hq_irr, hqw⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun h0 => hy (zero_dvd_iff.mp (h0 ▸ hwy)))
      obtain ⟨q', hq', _⟩ :=
        UniqueFactorizationMonoid.exists_mem_factors_of_dvd hy hq_irr (dvd_trans hqw hwy)
      have hpos : 0 < (UniqueFactorizationMonoid.factors y).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨q', hq'⟩
      omega
    | succ k ih =>
      intro x y hy hcard
      by_cases hrel : IsRelPrime x y
      · exact ⟨x, y, 1, (one_mul x).symm, (one_mul y).symm, hrel⟩
      · simp only [IsRelPrime, not_forall] at hrel
        obtain ⟨w, ⟨x₁, rfl⟩, ⟨y₁, rfl⟩, hnu⟩ := hrel
        have hw0 : w ≠ 0 := left_ne_zero_of_mul hy
        have hy₁0 : y₁ ≠ 0 := right_ne_zero_of_mul hy
        have hmul_fac := UniqueFactorizationMonoid.factors_mul hw0 hy₁0
        have hcard_eq : (UniqueFactorizationMonoid.factors (w * y₁)).card =
            (UniqueFactorizationMonoid.factors w).card +
              (UniqueFactorizationMonoid.factors y₁).card := by
          rw [← Multiset.card_add]; exact Multiset.card_eq_card_of_rel hmul_fac
        obtain ⟨q, hq_irr, hqw⟩ := WfDvdMonoid.exists_irreducible_factor hnu hw0
        obtain ⟨q', hq', _⟩ :=
          UniqueFactorizationMonoid.exists_mem_factors_of_dvd hw0 hq_irr hqw
        have hw_pos : 0 < (UniqueFactorizationMonoid.factors w).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨q', hq'⟩
        obtain ⟨P, Q, d, hx₁, hy₁, hPQ⟩ := ih x₁ y₁ hy₁0 (by omega)
        exact ⟨P, Q, w * d, by rw [hx₁, mul_assoc], by rw [hy₁, mul_assoc], hPQ⟩
  obtain ⟨P, Q, d, rfl, rfl, hPQ⟩ :=
    hrec (UniqueFactorizationMonoid.factors b).card a b hb le_rfl
  have hd0 : toK2 d ≠ 0 := fun h => left_ne_zero_of_mul hb ((toK2_eq_zero_iff d).mp h)
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hb
  refine ⟨P, Q, hQ0, hPQ, ?_⟩
  simp only [toK2, map_mul] at hd0 ⊢
  exact mul_div_mul_left _ _ hd0

/-- A rational function `h ∈ ℂ(x, t)` that is regular at every point `v ∈ ℂ²` is a polynomial. -/
lemma poly_of_regular_on_C2 (h : K2)
    (hreg : ∀ v : Fin 2 → ℂ, ∃ A B : Poly2, MvPolynomial.eval v B ≠ 0 ∧ h = toK2 A / toK2 B) :
    ∃ F : Poly2, h = toK2 F := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly2) h
  dsimp only at *
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hmk : IsLocalization.mk' K2 a ⟨b, hb⟩ = toK2 a / toK2 b := by
    rw [eq_div_iff (fun h => hb0 ((toK2_eq_zero_iff b).mp h))]
    exact IsLocalization.mk'_spec K2 a ⟨b, hb⟩
  obtain ⟨P, Q, hQ0, hPQ, hred⟩ := exists_reduced_poly2 a b hb0
  have hQ_unit : IsUnit Q := by
    by_contra hnu
    obtain ⟨q, hq_irr, hqQ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQ0
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hP_not : P ∉ Ideal.span ({q} : Set Poly2) := by
      rw [Ideal.mem_span_singleton]
      exact fun hqP => hq_irr.not_isUnit (hPQ hqP hqQ)
    have hrad : (Ideal.span ({q} : Set Poly2)).radical = Ideal.span ({q} : Set Poly2) :=
      ((Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime).radical
    rw [← hrad, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff] at hP_not
    push Not at hP_not
    obtain ⟨v, hvq, hvP⟩ := hP_not
    have hQv : MvPolynomial.eval v Q = 0 := by
      obtain ⟨w, rfl⟩ := hqQ
      have hqv0 : MvPolynomial.eval v q = 0 := hvq q (Ideal.subset_span (Set.mem_singleton q))
      rw [map_mul, hqv0, zero_mul]
    obtain ⟨A, B, hvB, hAB⟩ := hreg v
    rw [hmk, hred] at hAB
    have hBQ : toK2 P * toK2 B = toK2 A * toK2 Q :=
      (div_eq_div_iff (fun h => hQ0 ((toK2_eq_zero_iff Q).mp h))
        (fun h => hvB (by rw [(toK2_eq_zero_iff B).mp h, map_zero]))).mp hAB
    have hpoly : P * B = A * Q := toK2_injective (by simpa only [toK2, map_mul] using hBQ)
    have hev := congrArg (MvPolynomial.eval v) hpoly
    rw [map_mul, map_mul, hQv, mul_zero] at hev
    exact mul_ne_zero hvP hvB hev
  obtain ⟨u, rfl⟩ := hQ_unit
  refine ⟨P * (u⁻¹ : Poly2ˣ).val, ?_⟩
  rw [hmk, hred]
  have hu : toK2 u.val * toK2 (u⁻¹ : Poly2ˣ).val = 1 := by
    change algebraMap Poly2 K2 u.val * algebraMap Poly2 K2 (u⁻¹ : Poly2ˣ).val = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hunz : toK2 u.val ≠ 0 := fun h => one_ne_zero (by rw [← hu, h, zero_mul])
  change toK2 P / toK2 u.val = toK2 (P * (u⁻¹ : Poly2ˣ).val)
  rw [div_eq_iff hunz]
  have hm : toK2 (P * (u⁻¹ : Poly2ˣ).val) = toK2 P * toK2 (u⁻¹ : Poly2ˣ).val := map_mul _ _ _
  rw [hm, mul_assoc, mul_comm (toK2 (u⁻¹ : Poly2ˣ).val), hu, mul_one]

lemma dvd_X0_pow_iff (D : ℕ) (R : Poly2) :
    MvPolynomial.X 0 ^ D ∣ R ↔ ∀ u ∈ R.support, D ≤ u 0 := by
  constructor
  · rintro ⟨S, rfl⟩ u hu
    have hc : (MvPolynomial.X 0 ^ D * S).coeff u ≠ 0 := MvPolynomial.mem_support_iff.mp hu
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul'] at hc
    by_contra hlt; push Not at hlt
    have hnle : ¬ Finsupp.single (0 : Fin 2) D ≤ u :=
        fun h => not_le_of_gt hlt (by simpa using h (0 : Fin 2))
    rw [if_neg hnle] at hc; exact hc rfl
  · intro hall
    classical
    refine ⟨∑ u ∈ R.support, MvPolynomial.monomial (u - Finsupp.single 0 D) (R.coeff u), ?_⟩
    have hRs : R = ∑ u ∈ R.support, MvPolynomial.monomial u (R.coeff u) := R.as_sum
    conv_lhs => rw [hRs]
    symm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hall u hu))]

lemma prime_X0_not_dvd_of_eval0 {Q : Poly2}
    (hQ : MvPolynomial.eval (0 : Fin 2 → ℂ) Q ≠ 0) :
    ¬ (MvPolynomial.X 0 ∣ Q) := by
  rintro ⟨S, rfl⟩
  apply hQ; simp

lemma prime_pow_dvd_of_mul_dvd {D : ℕ} {Q R : Poly2}
    (hQ : ¬ MvPolynomial.X 0 ∣ Q) (hdvd : MvPolynomial.X 0 ^ D ∣ Q * R) :
    MvPolynomial.X 0 ^ D ∣ R := by
  have hp : Prime (MvPolynomial.X 0 : Poly2) := by
    rw [← Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)]
    let ev0 : Poly2 →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
    have hker : Ideal.span ({MvPolynomial.X 0} : Set Poly2) = RingHom.ker ev0 :=
      (poly2_ker_span_X ev0 0 (by simp [ev0]) (by
        have hid : Polynomial.eval₂RingHom (ev0.comp MvPolynomial.C)
            (ev0 (MvPolynomial.X (1 - 0))) = RingHom.id (Polynomial ℂ) := by
          apply Polynomial.ringHom_ext <;> simp [ev0]
        rw [hid]; exact Function.injective_id)).symm
    rw [hker]; exact RingHom.ker_isPrime ev0
  induction D generalizing R with
  | zero => simp
  | succ k ih =>
    have h1 : MvPolynomial.X 0 ∣ Q * R := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hdvd
    obtain ⟨R₁, rfl⟩ := (hp.dvd_or_dvd h1).resolve_left hQ
    rw [pow_succ'] at hdvd; rw [pow_succ']
    have hqr : Q * (MvPolynomial.X 0 * R₁) = MvPolynomial.X 0 * (Q * R₁) := by ring
    rw [hqr] at hdvd
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd))

noncomputable def triMonom (ab : ℕ × ℕ) :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    F1.functionField :=
  ffEquiv (xK ^ ab.1 * tK ^ ab.2)

lemma triMonom_mem (m : ℕ) {ab : ℕ × ℕ} (hab : ab ∈ triFinset m) :
    triMonom ab ∈ divisorSectionSpace F1 πF1 f1Divisor (m : ℤ) := by
  simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  rcases ab with ⟨a, b⟩
  have ham : a ≤ m := by omega
  have hba : b ≤ a := hab.2
  have hx0 := xK_ne_zero
  have ht0 := tK_ne_zero
  intro x (idx : Fin 3) hidx
  fin_cases idx
  · refine ⟨chartU 2, hidx,
      chartSecEquiv 2 (MvPolynomial.X 0 ^ (m - a) * MvPolynomial.X 1 ^ b), ?_⟩
    change toFF (chartU 2) _ _ = ffEquiv (xK ^ a * tK ^ b) * ((divF 0) ^ (m : ℤ)).val
    rw [← ffEquiv_chartToK 2]
    change ffEquiv (chartToK 2 _) = ffEquiv (xK ^ a * tK ^ b) * (ffEquiv xK⁻¹) ^ m
    rw [← map_pow, ← map_mul]; congr 1
    simp only [map_mul, map_pow]
    have h0 : chartToK 2 (MvPolynomial.X 0) = xK⁻¹ := MvPolynomial.aeval_X _ 0
    have h1 : chartToK 2 (MvPolynomial.X 1) = tK := MvPolynomial.aeval_X _ 1
    rw [h0, h1]
    have hsplit : (xK⁻¹) ^ m = (xK⁻¹) ^ (m - a) * (xK⁻¹) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel ham]
    rw [hsplit]
    have hcan : xK ^ a * (xK⁻¹) ^ a = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    calc (xK⁻¹) ^ (m - a) * tK ^ b
        = (xK ^ a * (xK⁻¹) ^ a) * (xK⁻¹) ^ (m - a) * tK ^ b := by rw [hcan, one_mul]
      _ = xK ^ a * tK ^ b * ((xK⁻¹) ^ (m - a) * (xK⁻¹) ^ a) := by ring
  · refine ⟨chartU 3, hidx,
      chartSecEquiv 3 (MvPolynomial.X 0 ^ (m - a) * MvPolynomial.X 1 ^ (a - b)), ?_⟩
    change toFF (chartU 3) _ _ = ffEquiv (xK ^ a * tK ^ b) * ((divF 1) ^ (m : ℤ)).val
    rw [← ffEquiv_chartToK 3]
    change ffEquiv (chartToK 3 _) = ffEquiv (xK ^ a * tK ^ b) * (ffEquiv (xK * tK)⁻¹) ^ m
    rw [← map_pow, ← map_mul]; congr 1
    simp only [map_mul, map_pow]
    have h0 : chartToK 3 (MvPolynomial.X 0) = (xK * tK)⁻¹ := MvPolynomial.aeval_X _ 0
    have h1 : chartToK 3 (MvPolynomial.X 1) = tK⁻¹ := MvPolynomial.aeval_X _ 1
    rw [h0, h1, mul_inv_rev, mul_pow, mul_pow]
    have hsx : (xK⁻¹) ^ m = (xK⁻¹) ^ (m - a) * (xK⁻¹) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel ham]
    have hst : (tK⁻¹) ^ m = (tK⁻¹) ^ (m - a) * (tK⁻¹) ^ (a - b) * (tK⁻¹) ^ b := by
      rw [← pow_add, ← pow_add, show m - a + (a - b) + b = m by omega]
    have hcx : xK ^ a * (xK⁻¹) ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    have hct : tK ^ b * (tK⁻¹) ^ b = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
    rw [hsx, hst]
    calc (tK⁻¹) ^ (m - a) * (xK⁻¹) ^ (m - a) * (tK⁻¹) ^ (a - b)
        = (xK ^ a * (xK⁻¹) ^ a) * (tK ^ b * (tK⁻¹) ^ b) *
            ((tK⁻¹) ^ (m - a) * (xK⁻¹) ^ (m - a) * (tK⁻¹) ^ (a - b)) := by
          rw [hcx, hct, one_mul, one_mul]
      _ = xK ^ a * tK ^ b *
            ((tK⁻¹) ^ (m - a) * (tK⁻¹) ^ (a - b) * (tK⁻¹) ^ b *
              ((xK⁻¹) ^ (m - a) * (xK⁻¹) ^ a)) := by ring
  · rcases hidx with hxU0 | hxU1
    · refine ⟨chartU 0, hxU0, chartSecEquiv 0 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b), ?_⟩
      change toFF (chartU 0) _ _ =
        ffEquiv (xK ^ a * tK ^ b) * ((1 : (F1.functionField)ˣ) ^ (m : ℤ)).val
      rw [one_zpow, Units.val_one, mul_one, ← ffEquiv_chartToK 0, chartToK_zero]
      congr 1; simp [toK2, xK, tK]
    · refine ⟨chartU 1, hxU1,
        chartSecEquiv 1 (MvPolynomial.X 0 ^ (a - b) * MvPolynomial.X 1 ^ a), ?_⟩
      change toFF (chartU 1) _ _ =
        ffEquiv (xK ^ a * tK ^ b) * ((1 : (F1.functionField)ˣ) ^ (m : ℤ)).val
      rw [one_zpow, Units.val_one, mul_one, ← ffEquiv_chartToK 1]; congr 1
      simp only [map_mul, map_pow]
      have h0 : chartToK 1 (MvPolynomial.X 0) = tK⁻¹ := MvPolynomial.aeval_X _ 0
      have h1 : chartToK 1 (MvPolynomial.X 1) = xK * tK := MvPolynomial.aeval_X _ 1
      rw [h0, h1, mul_pow]
      have hst : tK ^ a = tK ^ (a - b) * tK ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
      have hct : (tK⁻¹) ^ (a - b) * tK ^ (a - b) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
      rw [hst]
      calc (tK⁻¹) ^ (a - b) * (xK ^ a * (tK ^ (a - b) * tK ^ b))
          = ((tK⁻¹) ^ (a - b) * tK ^ (a - b)) * (xK ^ a * tK ^ b) := by ring
        _ = xK ^ a * tK ^ b := by rw [hct, one_mul]

lemma divisorSection_mem_span (m : ℕ) {g : F1.functionField}
    (hg : g ∈ divisorSectionSpace F1 πF1 f1Divisor (m : ℤ)) :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    g ∈ Submodule.span ℂ (Set.range fun ab : triFinset m => triMonom ab.1) := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  obtain ⟨F, hF⟩ : ∃ F : Poly2, ffEquiv.symm g = toK2 F := by
    refine poly_of_regular_on_C2 (ffEquiv.symm g) fun v => ?_
    obtain ⟨V, hxV, r, hr⟩ := hg (chartPoint 0 v) (2 : Fin 3) (Or.inl (chartPoint_mem 0 v))
    have h1 : ((f1Divisor.f (2 : Fin 3)) ^ (m : ℤ)).val = 1 := by
      change ((1 : (F1.functionField)ˣ) ^ (m : ℤ)).val = 1; simp
    rw [h1, mul_one] at hr
    obtain ⟨P, Q, hQv, hPQ⟩ := section_to_ratio_at_chartPoint 0 v hxV r
    refine ⟨P, Q, hQv, ?_⟩
    rw [← chartToK_zero P, ← chartToK_zero Q, ← hPQ]; congr 1; exact hr.symm
  have hba_all : ∀ u ∈ F.support, u 1 ≤ u 0 := by
    obtain ⟨V, hxV, r, hr⟩ := hg (chartPoint 1 0) (2 : Fin 3) (Or.inr (chartPoint_mem 1 0))
    have h1 : ((f1Divisor.f (2 : Fin 3)) ^ (m : ℤ)).val = 1 := by
      change ((1 : (F1.functionField)ˣ) ^ (m : ℤ)).val = 1; simp
    rw [h1, mul_one] at hr
    obtain ⟨P₁, Q₁, hQ₁v, hPQ₁⟩ := section_to_ratio_at_chartPoint 1 0 hxV r
    have hFeq : toK2 F = chartToK 1 P₁ / chartToK 1 Q₁ := by
      rw [← hF, ← hPQ₁]; congr 1; exact hr.symm
    let D := F.totalDegree
    classical
    let liftSY : Poly2 := ∑ u ∈ F.support,
      MvPolynomial.C (F.coeff u) * MvPolynomial.X 0 ^ (D + u 0 - u 1) * MvPolynomial.X 1 ^ (u 0)
    have hlift : chartToK 1 (MvPolynomial.X 0 ^ D) * toK2 F = chartToK 1 liftSY := by
      conv_lhs => rw [F.as_sum]
      simp only [toK2, map_sum, Finset.mul_sum, liftSY]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu1D : u 1 ≤ D := by
        have hle := MvPolynomial.le_totalDegree hu
        rw [Finsupp.sum_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => rfl),
          Fin.sum_univ_two] at hle
        omega
      rw [monomial_fin2_map (algebraMap Poly2 K2) F u]
      simp only [map_mul, map_pow]
      have h0 : chartToK 1 (MvPolynomial.X 0) = tK⁻¹ := MvPolynomial.aeval_X _ 0
      have h1 : chartToK 1 (MvPolynomial.X 1) = xK * tK := MvPolynomial.aeval_X _ 1
      have hc : chartToK 1 (MvPolynomial.C (F.coeff u)) =
          algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) :=
        (MvPolynomial.aeval_C _ _).trans (IsScalarTower.algebraMap_apply ℂ Poly2 K2 _).symm
      rw [h0, h1, hc, mul_pow]
      have ht_eq : (tK⁻¹) ^ D * tK ^ u 1 = (tK⁻¹) ^ (D - u 1) := by
        have hsp : (tK⁻¹) ^ D = (tK⁻¹) ^ (D - u 1) * (tK⁻¹) ^ u 1 := by
          rw [← pow_add, Nat.sub_add_cancel hu1D]
        rw [hsp, mul_assoc, ← mul_pow, inv_mul_cancel₀ tK_ne_zero, one_pow, mul_one]
      have hts : (tK⁻¹) ^ (D + u 0 - u 1) * tK ^ u 0 = (tK⁻¹) ^ (D - u 1) := by
        have hadd : D + u 0 - u 1 = (D - u 1) + u 0 := by omega
        rw [hadd, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ tK_ne_zero, one_pow, mul_one]
      change (tK⁻¹) ^ D * (_ * (xK ^ u 0 * tK ^ u 1)) = _
      calc (tK⁻¹) ^ D * (algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) *
              (xK ^ u 0 * tK ^ u 1))
          = algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) * xK ^ u 0 *
              ((tK⁻¹) ^ D * tK ^ u 1) := by ring
        _ = algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) * xK ^ u 0 *
              ((tK⁻¹) ^ (D + u 0 - u 1) * tK ^ u 0) := by rw [ht_eq, hts]
        _ = algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) *
              (tK⁻¹) ^ (D + u 0 - u 1) * (xK ^ u 0 * tK ^ u 0) := by ring
    have hQ10 : Q₁ ≠ 0 := fun h => hQ₁v (by rw [h, map_zero])
    have hpoly : Q₁ * liftSY = MvPolynomial.X 0 ^ D * P₁ := by
      have hinj : Function.Injective (chartToK 1) := fun p q h =>
        (chartSecEquiv 1).injective (toFF_injective _ (chartU_nonempty 1) (by
          rw [← ffEquiv_chartToK, ← ffEquiv_chartToK, h]))
      apply hinj
      rw [map_mul, map_mul, ← hlift]
      have hmul : toK2 F * chartToK 1 Q₁ = chartToK 1 P₁ :=
        (eq_div_iff (chartToK_ne_zero 1 hQ10)).mp hFeq
      calc chartToK 1 Q₁ * (chartToK 1 (MvPolynomial.X 0 ^ D) * toK2 F)
          = chartToK 1 (MvPolynomial.X 0 ^ D) * (toK2 F * chartToK 1 Q₁) := by ring
        _ = chartToK 1 (MvPolynomial.X 0 ^ D) * chartToK 1 P₁ := by rw [hmul]
    have hdvd : MvPolynomial.X 0 ^ D ∣ liftSY :=
      prime_pow_dvd_of_mul_dvd (prime_X0_not_dvd_of_eval0 hQ₁v) ⟨P₁, hpoly⟩
    intro u hu
    have hmap_inj : ∀ v₁ v₂ : Fin 2 →₀ ℕ, v₁ ∈ F.support → v₂ ∈ F.support →
        D + v₁ 0 - v₁ 1 = D + v₂ 0 - v₂ 1 → v₁ 0 = v₂ 0 → v₁ = v₂ := by
      intro v₁ v₂ hv₁ hv₂ h0 h1
      have hd₁ : v₁ 1 ≤ D := le_trans (by
        have := MvPolynomial.le_totalDegree hv₁
        rw [Finsupp.sum_of_support_subset v₁ (Finset.subset_univ _) _ (fun _ _ => rfl),
          Fin.sum_univ_two] at this; omega) le_rfl
      have hd₂ : v₂ 1 ≤ D := le_trans (by
        have := MvPolynomial.le_totalDegree hv₂
        rw [Finsupp.sum_of_support_subset v₂ (Finset.subset_univ _) _ (fun _ _ => rfl),
          Fin.sum_univ_two] at this; omega) le_rfl
      ext j; fin_cases j
      · exact h1
      · change v₁ 1 = v₂ 1; omega
    let w : Fin 2 →₀ ℕ := Finsupp.single 0 (D + u 0 - u 1) + Finsupp.single 1 (u 0)
    have hmon_eq : ∀ v : Fin 2 →₀ ℕ,
        (MvPolynomial.C (F.coeff v) * MvPolynomial.X 0 ^ (D + v 0 - v 1) *
          MvPolynomial.X 1 ^ (v 0) : Poly2) =
        MvPolynomial.monomial (Finsupp.single 0 (D + v 0 - v 1) + Finsupp.single 1 (v 0))
          (F.coeff v) := fun v => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
    have hcoeff : liftSY.coeff w = F.coeff u := by
      simp only [liftSY, MvPolynomial.coeff_sum, hmon_eq, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro v hv hvu
        refine if_neg fun heq => hvu (hmap_inj v u hv hu ?_ ?_)
        · simpa [w] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        · simpa [w] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      · intro h; exact absurd hu h
    have hw_supp : w ∈ liftSY.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp hu)
    have hDle : D ≤ w 0 := (dvd_X0_pow_iff D liftSY).mp hdvd w hw_supp
    have hw0 : w 0 = D + u 0 - u 1 := by simp [w]
    have hu1D : u 1 ≤ D := by
      have := MvPolynomial.le_totalDegree hu
      rw [Finsupp.sum_of_support_subset u (Finset.subset_univ _) _ (fun _ _ => rfl),
        Fin.sum_univ_two] at this; omega
    omega
  have ham_all : ∀ u ∈ F.support, u 0 ≤ m := by
    obtain ⟨V, hxV, r, hr⟩ := hg (chartPoint 2 0) (0 : Fin 3) (chartPoint_mem 2 0)
    obtain ⟨P₂, Q₂, hQ₂v, hPQ₂⟩ := section_to_ratio_at_chartPoint 2 0 hxV r
    have hFeq : toK2 F * (xK⁻¹) ^ m = chartToK 2 P₂ / chartToK 2 Q₂ := by
      rw [← hPQ₂]
      have hrr : toFF V ⟨⟨chartPoint 2 0, hxV⟩⟩ r = g * ffEquiv ((xK⁻¹) ^ m) :=
        hr.trans (congrArg (g * ·) (map_pow ffEquiv xK⁻¹ m).symm)
      rw [hrr]
      have hgf : g = ffEquiv (toK2 F) := by rw [← hF, AlgEquiv.apply_symm_apply]
      rw [hgf, ← map_mul, AlgEquiv.symm_apply_apply]
    let E := F.totalDegree
    classical
    let liftU : Poly2 := ∑ u ∈ F.support,
      MvPolynomial.C (F.coeff u) * MvPolynomial.X 0 ^ (E + m - u 0) * MvPolynomial.X 1 ^ (u 1)
    have hlift : chartToK 2 (MvPolynomial.X 0 ^ E) * (toK2 F * (xK⁻¹) ^ m) =
        chartToK 2 liftU := by
      conv_lhs => rw [F.as_sum]
      simp only [toK2, map_sum, Finset.sum_mul, Finset.mul_sum, liftU]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu0E : u 0 ≤ E := deg0_le_totalDegree hu
      rw [monomial_fin2_map (algebraMap Poly2 K2) F u]
      simp only [map_mul, map_pow]
      have h0 : chartToK 2 (MvPolynomial.X 0) = xK⁻¹ := MvPolynomial.aeval_X _ 0
      have h1 : chartToK 2 (MvPolynomial.X 1) = tK := MvPolynomial.aeval_X _ 1
      have hc : chartToK 2 (MvPolynomial.C (F.coeff u)) =
          algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) :=
        (MvPolynomial.aeval_C _ _).trans (IsScalarTower.algebraMap_apply ℂ Poly2 K2 _).symm
      rw [h0, h1, hc]
      have hux : (xK⁻¹) ^ E * xK ^ u 0 * (xK⁻¹) ^ m = (xK⁻¹) ^ (E + m - u 0) := by
        have hsp : (xK⁻¹) ^ (E + m) = (xK⁻¹) ^ (E + m - u 0) * (xK⁻¹) ^ u 0 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc (xK⁻¹) ^ E * xK ^ u 0 * (xK⁻¹) ^ m
            = ((xK⁻¹) ^ E * (xK⁻¹) ^ m) * xK ^ u 0 := by ring
          _ = (xK⁻¹) ^ (E + m - u 0) * ((xK⁻¹) ^ u 0 * xK ^ u 0) := by
              rw [← pow_add, hsp, mul_assoc]
          _ = (xK⁻¹) ^ (E + m - u 0) := by
              rw [← mul_pow, inv_mul_cancel₀ xK_ne_zero, one_pow, mul_one]
      change (xK⁻¹) ^ E * (_ * (xK ^ u 0 * tK ^ u 1) * (xK⁻¹) ^ m) = _
      calc (xK⁻¹) ^ E * (algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) *
              (xK ^ u 0 * tK ^ u 1) * (xK⁻¹) ^ m)
          = algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) *
              ((xK⁻¹) ^ E * xK ^ u 0 * (xK⁻¹) ^ m) * tK ^ u 1 := by ring
        _ = algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u)) *
              (xK⁻¹) ^ (E + m - u 0) * tK ^ u 1 := by rw [hux]
    have hQ20 : Q₂ ≠ 0 := fun h => hQ₂v (by rw [h, map_zero])
    have hpoly : Q₂ * liftU = MvPolynomial.X 0 ^ E * P₂ := by
      apply utToK_injective
      simp only [← chartToK_two, map_mul]
      rw [← hlift]
      have hmul : toK2 F * (xK⁻¹) ^ m * chartToK 2 Q₂ = chartToK 2 P₂ :=
        (eq_div_iff (chartToK_ne_zero 2 hQ20)).mp hFeq
      calc chartToK 2 Q₂ * (chartToK 2 (MvPolynomial.X 0 ^ E) * (toK2 F * (xK⁻¹) ^ m))
          = chartToK 2 (MvPolynomial.X 0 ^ E) * (toK2 F * (xK⁻¹) ^ m * chartToK 2 Q₂) := by ring
        _ = chartToK 2 (MvPolynomial.X 0 ^ E) * chartToK 2 P₂ := by rw [hmul]
    have hdvd : MvPolynomial.X 0 ^ E ∣ liftU :=
      prime_pow_dvd_of_mul_dvd (prime_X0_not_dvd_of_eval0 hQ₂v) ⟨P₂, hpoly⟩
    intro u hu
    let w : Fin 2 →₀ ℕ := Finsupp.single 0 (E + m - u 0) + Finsupp.single 1 (u 1)
    have hcoeff : liftU.coeff w = F.coeff u := by
      dsimp only [liftU]
      rw [MvPolynomial.coeff_sum]
      have hmc : ∀ v : Fin 2 →₀ ℕ,
          (MvPolynomial.C (F.coeff v) * MvPolynomial.X 0 ^ (E + m - v 0) *
            MvPolynomial.X 1 ^ (v 1) : Poly2).coeff w =
          if Finsupp.single 0 (E + m - v 0) + Finsupp.single 1 (v 1) = w then F.coeff v else 0 := by
        intro v
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one,
          MvPolynomial.coeff_monomial]
      simp_rw [hmc]
      rw [Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro v hv hvu
        refine if_neg fun heq => hvu ?_
        have hv0E : v 0 ≤ E := deg0_le_totalDegree hv
        have hu0E : u 0 ≤ E := deg0_le_totalDegree hu
        have h0 : E + m - v 0 = E + m - u 0 := by
          simpa [w] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        have h1 : v 1 = u 1 := by
          simpa [w] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        ext j; fin_cases j
        · change v 0 = u 0; omega
        · exact h1
      · intro h; exact absurd hu h
    have hw_supp : w ∈ liftU.support :=
      MvPolynomial.mem_support_iff.mpr (hcoeff ▸ MvPolynomial.mem_support_iff.mp hu)
    have hEle : E ≤ w 0 := (dvd_X0_pow_iff E liftU).mp hdvd w hw_supp
    have hw0 : w 0 = E + m - u 0 := by simp [w]
    have hu0E : u 0 ≤ E := deg0_le_totalDegree hu
    omega
  have hgf : g = ffEquiv (toK2 F) := by rw [← hF, AlgEquiv.apply_symm_apply]
  rw [hgf]
  classical
  have hFs : F = ∑ u ∈ F.support, MvPolynomial.monomial u (F.coeff u) := F.as_sum
  rw [hFs]
  simp only [toK2, map_sum]
  refine Submodule.sum_mem _ fun u hu => ?_
  have hab : (u 0, u 1) ∈ triFinset m := by
    have h1 := ham_all u hu; have h2 := hba_all u hu
    simp only [triFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, h2⟩
  have hterm : ffEquiv (algebraMap Poly2 K2 (MvPolynomial.monomial u (F.coeff u))) =
      F.coeff u • triMonom (u 0, u 1) := by
    rw [monomial_fin2_map (algebraMap Poly2 K2) F u, map_mul]
    have hc : ffEquiv (algebraMap Poly2 K2 (MvPolynomial.C (F.coeff u))) =
        algebraMap ℂ F1.functionField (F.coeff u) := by
      change ffEquiv (algebraMap Poly2 K2 (algebraMap ℂ Poly2 (F.coeff u))) = _
      rw [← IsScalarTower.algebraMap_apply ℂ Poly2 K2]; exact ffEquiv.commutes _
    rw [hc, ← Algebra.smul_def]; rfl
  rw [hterm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(u 0, u 1), hab⟩, rfl⟩)

lemma f1_big : IsBig F1 πF1 f1Divisor := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  refine ⟨1 / 2, by norm_num, 1, fun m _ => ?_⟩
  let S := divisorSectionSpace F1 πF1 f1Divisor (m : ℤ)
  have hlin : LinearIndependent ℂ (fun ab : triFinset m => (⟨triMonom ab.1,
      triMonom_mem m ab.2⟩ : S)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg (fun z : S => ffEquiv.symm z.1) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, map_sum,
      map_smul, map_zero, triMonom, AlgEquiv.symm_apply_apply] at hval
    have hpoly : (∑ ab : triFinset m,
        MvPolynomial.C (c ab) * (MvPolynomial.X 0 ^ ab.1.1 * MvPolynomial.X 1 ^ ab.1.2) :
        Poly2) = 0 := toK2_injective (by
      change algebraMap Poly2 K2 _ = algebraMap Poly2 K2 0
      rw [map_zero, ← hval]
      simp only [map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun ab _ => ?_
      change algebraMap Poly2 K2 (MvPolynomial.C (c ab)) * (xK ^ ab.1.1 * tK ^ ab.1.2) =
        c ab • (xK ^ ab.1.1 * tK ^ ab.1.2)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ Poly2 K2]; rfl)
    intro ab
    let u : Fin 2 →₀ ℕ := Finsupp.single 0 ab.1.1 + Finsupp.single 1 ab.1.2
    have hcu := congrArg (MvPolynomial.coeff u) hpoly
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcu
    have hmon : ∀ p : triFinset m,
        (MvPolynomial.C (c p) *
          (MvPolynomial.X 0 ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2) : Poly2) =
        MvPolynomial.monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (c p) := fun p => by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        mul_one, MvPolynomial.C_mul_monomial, mul_one]
    have hmc : ∀ p : triFinset m,
        (MvPolynomial.C (c p) *
          (MvPolynomial.X 0 ^ p.1.1 * MvPolynomial.X 1 ^ p.1.2) : Poly2).coeff u =
        if Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2 = u then c p else 0 := fun p => by
      rw [hmon p, MvPolynomial.coeff_monomial]
    simp_rw [hmc] at hcu
    rw [Finset.sum_eq_single ab] at hcu
    · rw [if_pos rfl] at hcu; exact hcu
    · intro p _ hp
      refine if_neg fun heq => hp (Subtype.ext (Prod.ext ?_ ?_))
      · simpa [u] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      · simpa [u] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    · intro h; exact absurd (Finset.mem_univ ab) h
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range fun ab : triFinset m =>
      (⟨triMonom ab.1, triMonom_mem m ab.2⟩ : S)) := by
    rintro ⟨g, hg⟩ _
    have hsp := divisorSection_mem_span m hg
    have hmap : Submodule.map S.subtype
        (Submodule.span ℂ (Set.range fun ab : triFinset m =>
          (⟨triMonom ab.1, triMonom_mem m ab.2⟩ : S))) =
        Submodule.span ℂ (Set.range fun ab : triFinset m => triMonom ab.1) := by
      rw [Submodule.map_span]
      congr 1; ext z; constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩; exact ⟨⟨triMonom p.1, triMonom_mem m p.2⟩, ⟨p, rfl⟩, rfl⟩
    have hmem : g ∈ Submodule.map S.subtype
        (Submodule.span ℂ (Set.range fun ab : triFinset m =>
          (⟨triMonom ab.1, triMonom_mem m ab.2⟩ : S))) := hmap.symm ▸ hsp
    obtain ⟨y, hy, hyg⟩ := hmem
    have heq : y = ⟨g, hg⟩ := Subtype.ext hyg
    exact heq ▸ hy
  let b : Module.Basis (triFinset m) ℂ S := Module.Basis.mk hlin htop
  have hfin : Module.Finite ℂ S := Module.Finite.of_basis b
  have hrk : Module.finrank ℂ S = (triFinset m).card := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_coe]
  refine ⟨hfin, ?_⟩
  rw [hrk]; exact half_sq_le_card_triFinset m

/-! ### Section 5b: Cocycle `ω₀ = x⁻¹ dx`, stalk evaluation, and `OMA.disproof` -/

/-- Localization of `ComponentCutOutBy` to a principal open `X.basicOpen r ≤ U` for any closed
immersion `ι : Z ⟶ X` and affine open `U`. -/
lemma cutOutBy_basicOpen {X Z : Scheme.{0}} {ι : Z ⟶ X} (hι : IsClosedImmersion ι)
    {U : X.Opens} (hU : IsAffineOpen U) {z : Γ(X, U)}
    (hcut : ComponentCutOutBy ι U z) (r : Γ(X, U)) :
    ComponentCutOutBy ι (X.basicOpen r)
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op z) := by
  let _ : IsClosedImmersion ι := hι
  let W : X.Opens := X.basicOpen r
  have hWU : W ≤ U := X.basicOpen_le r
  let UZ : Z.Opens := (Opens.map ι.base).obj U
  have hUZ : IsAffineOpen UZ := hU.preimage ι
  let rZ : Γ(Z, UZ) := (ι.app U).hom r
  have hpre : (Opens.map ι.base).obj W = Z.basicOpen rZ :=
    Scheme.preimage_basicOpen ι r
  let _ : Algebra Γ(X, U) Γ(X, W) := (X.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have _ : IsLocalization.Away r Γ(X, W) := hU.isLocalization_basicOpen r
  let _ : Algebra Γ(Z, UZ) Γ(Z, Z.basicOpen rZ) :=
    (Z.presheaf.map (homOfLE (Z.basicOpen_le rZ)).op).hom.toAlgebra
  have _ : IsLocalization.Away rZ Γ(Z, Z.basicOpen rZ) := hUZ.isLocalization_basicOpen rZ
  let eZ : Γ(Z, (Opens.map ι.base).obj W) ≃+* Γ(Z, Z.basicOpen rZ) :=
    (Z.presheaf.mapIso (eqToIso hpre).op).symm.commRingCatIsoToRingEquiv
  have hcomm : ∀ a : Γ(X, U),
      eZ ((ι.app W).hom (algebraMap Γ(X, U) Γ(X, W) a)) =
        algebraMap Γ(Z, UZ) Γ(Z, Z.basicOpen rZ) ((ι.app U).hom a) := by
    intro a
    change (Z.presheaf.map (eqToHom hpre.symm).op).hom
        ((ι.app W).hom ((X.presheaf.map (homOfLE hWU).op).hom a)) =
      (Z.presheaf.map (homOfLE (Z.basicOpen_le rZ)).op).hom ((ι.app U).hom a)
    have hnat := congrArg (fun φ => CommRingCat.Hom.hom φ a) (ι.naturality (homOfLE hWU).op)
    change (Z.presheaf.map (eqToHom hpre.symm).op).hom
      (((X.presheaf.map (homOfLE hWU).op) ≫ ι.app W).hom a) = _
    rw [hnat, CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hs => by
    rw [Set.mem_singleton_iff.mp hs]
    apply eZ.injective
    rw [map_zero]
    change eZ ((ι.app W).hom (algebraMap Γ(X, U) Γ(X, W) z)) = 0
    rw [hcomm]
    have hz0 : (ι.app U).hom z = 0 :=
        show z ∈ RingHom.ker (ι.app U).hom by
          rw [hcut]; exact Ideal.subset_span (Set.mem_singleton z)
    rw [hz0, map_zero])
  intro s hs
  obtain ⟨⟨a, _, m, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) s
  let rm : Submonoid.powers r := ⟨r ^ m, m, rfl⟩
  have hmul : algebraMap Γ(X, U) Γ(X, W) (r ^ m) *
      IsLocalization.mk' Γ(X, W) a rm = algebraMap Γ(X, U) Γ(X, W) a :=
    IsLocalization.mk'_spec' Γ(X, W) a rm
  have ha0 : algebraMap Γ(Z, UZ) Γ(Z, Z.basicOpen rZ) ((ι.app U).hom a) = 0 := by
    have hsm : IsLocalization.mk' Γ(X, W) a rm ∈ RingHom.ker (ι.app W).hom := hs
    change (ι.app W).hom _ = 0 at hsm
    rw [← hcomm, ← hmul, map_mul, hsm, mul_zero, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers rZ)
    Γ(Z, Z.basicOpen rZ) _).mp ha0
  dsimp only [rZ] at hn
  rw [← map_pow, ← map_mul] at hn
  have hmem : r ^ n * a ∈ Ideal.span ({z} : Set Γ(X, U)) := by rw [← hcut]; exact hn
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  rw [Ideal.mem_span_singleton]
  refine ⟨IsLocalization.mk' Γ(X, W) b (⟨r ^ (n + m), n + m, rfl⟩ : Submonoid.powers r), ?_⟩
  change IsLocalization.mk' Γ(X, W) a ⟨r ^ m, (⟨m, rfl⟩ : r ^ m ∈ Submonoid.powers r)⟩ =
    algebraMap Γ(X, U) Γ(X, W) z * IsLocalization.mk' Γ(X, W) b ⟨r ^ (n + m), (⟨n + m,
      rfl⟩ : r ^ (n + m) ∈ Submonoid.powers r)⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← hb, IsLocalization.mk'_eq_iff_eq]
  simp only [pow_add]; ring

/-- If `x ∈ U \ range ι.base` for an affine open `U` and closed immersion `ι` with
`ComponentCutOutBy ι U z`, then `x ∈ X.basicOpen z`. -/
lemma mem_basicOpen_of_not_mem_range {X Z : Scheme.{0}} {ι : Z ⟶ X}
    (hι : IsClosedImmersion ι) {U : X.Opens} (hU : IsAffineOpen U) {z : Γ(X, U)}
    (hcut : ComponentCutOutBy ι U z) {x : X} (hxU : x ∈ U) (hxZ : x ∉ Set.range ι.base) :
    x ∈ X.basicOpen z := by
  by_contra hnot
  let _ : IsClosedImmersion ι := hι
  let UZ : Z.Opens := (Opens.map ι.base).obj U
  have hUZ : IsAffineOpen UZ := hU.preimage ι
  obtain ⟨p, hpx⟩ : ∃ p : Spec Γ(X, U), hU.fromSpec.base p = x := by
    have hmem : x ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hxU
    exact hmem
  have hzp : z ∈ p.asIdeal := by
    by_contra hzn
    apply hnot
    rw [← hpx]
    have : p ∈ (Opens.map hU.fromSpec.base).obj (X.basicOpen z) := by
      rw [hU.fromSpec_preimage_basicOpen]; exact hzn
    exact this
  have hker_le : RingHom.ker (ι.app U).hom ≤ p.asIdeal := by
    rw [hcut]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzp)
  have hsurj : Function.Surjective (ι.app U).hom :=
    ι.app_surjective U hU
  let qI : Ideal Γ(Z, UZ) := Ideal.map (ι.app U).hom p.asIdeal
  have hcomap : qI.comap (ι.app U).hom = p.asIdeal := by
    ext a; constructor
    · intro ha
      change (ι.app U).hom a ∈ Ideal.map (ι.app U).hom p.asIdeal at ha
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at ha
      obtain ⟨b, hb, hab⟩ := ha
      have hsub : a - b ∈ p.asIdeal :=
          hker_le (show (ι.app U).hom (a - b) = 0 by rw [map_sub, hab, sub_self])
      simpa using p.asIdeal.add_mem hsub hb
    · exact Ideal.mem_map_of_mem _
  have hqP : qI.IsPrime := by
    refine ⟨fun htop => p.isPrime.ne_top (by rw [← hcomap, htop]; rfl), fun {a b} hab => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj a; obtain ⟨b', rfl⟩ := hsurj b
    rw [← map_mul] at hab
    rcases p.isPrime.mem_or_mem (show a' * b' ∈ p.asIdeal by rw [← hcomap]; exact hab) with h | h
    · exact Or.inl (Ideal.mem_map_of_mem _ h)
    · exact Or.inr (Ideal.mem_map_of_mem _ h)
  let q : Spec Γ(Z, UZ) := ⟨qI, hqP⟩
  have hmap_eq : hUZ.fromSpec ≫ ι = Spec.map (ι.app U) ≫ hU.fromSpec := by
    have h := (IsAffineOpen.SpecMap_appLE_fromSpec ι hU hUZ le_rfl).symm
    have happ : ι.appLE U UZ le_rfl = ι.app U := by
      dsimp only [Scheme.Hom.appLE]
      rw [Subsingleton.elim (homOfLE _) (𝟙 _), op_id, Z.presheaf.map_id, Category.comp_id]
    rwa [happ] at h
  apply hxZ
  refine ⟨hUZ.fromSpec.base q, ?_⟩
  have := congrArg (fun f => f.base q) hmap_eq
  dsimp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp,
    Function.comp_apply] at this
  rw [this, ← hpx]; congr 1
  exact PrimeSpectrum.ext hcomap

/-- The two-open cover `V₀ = U₀ ⊔ U₁`, `V₁ = U₂ ⊔ U₃` of `𝔽₁` and the cocycle `ω₀ = x⁻¹ dx`. -/
noncomputable def covV0 : F1.Opens := chartU 0 ⊔ chartU 1
noncomputable def covV1 : F1.Opens := chartU 2 ⊔ chartU 3

lemma covV_sup : covV0 ⊔ covV1 = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨k, hxk⟩ := chartU_covers x
  fin_cases k
  · exact Or.inl (Or.inl hxk)
  · exact Or.inl (Or.inr hxk)
  · exact Or.inr (Or.inl hxk)
  · exact Or.inr (Or.inr hxk)

lemma covV0_nonempty : Nonempty covV0 :=
  ⟨⟨(chartU_nonempty 0).some.1, Or.inl (chartU_nonempty 0).some.2⟩⟩

lemma covV1_nonempty : Nonempty covV1 :=
  ⟨⟨(chartU_nonempty 2).some.1, Or.inl (chartU_nonempty 2).some.2⟩⟩

lemma covV01_nonempty : Nonempty ↥(covV0 ⊓ covV1) := by
  obtain ⟨⟨z, hz0, hz2⟩⟩ := basicOpen_inter_nonempty 0 2
  exact ⟨⟨z, Or.inl hz0, Or.inl hz2⟩⟩

noncomputable def omegaRaw : RatOneForms F1 πF1 :=
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  ffEquiv xK⁻¹ • ratDiff F1 πF1 (ffEquiv xK)

lemma chartU0_inf_V1_le : chartU 0 ⊓ covV1 ≤ chartU 0 ⊓ chartU 2 := by
  rintro x ⟨hx0, hx2 | hx3⟩
  · exact ⟨hx0, hx2⟩
  · refine ⟨hx0, ?_⟩
    change tS 0 ∉ x.asHomogeneousIdeal; intro ht0
    have ht1 : tS 1 ∈ x.asHomogeneousIdeal :=
      x.isPrime.mem_of_pow_mem 2 (tS_rel_02 ▸ Ideal.mul_mem_right _ _ ht0)
    have h23 : tS 2 * tS 3 ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [← tS_rel_14]; exact Ideal.mul_mem_right _ x.asHomogeneousIdeal.toIdeal ht1
    exact (x.isPrime.mem_or_mem h23).elim hx3 hx0

lemma chartU1_inf_V1_le : chartU 1 ⊓ covV1 ≤ chartU 1 ⊓ chartU 3 := by
  rintro x ⟨hx1, hx2 | hx3⟩
  · refine ⟨hx1, ?_⟩
    change tS 2 ∉ x.asHomogeneousIdeal; intro ht2
    have ht1 : tS 1 ∈ x.asHomogeneousIdeal :=
      x.isPrime.mem_of_pow_mem 2 (tS_rel_02 ▸ Ideal.mul_mem_left _ _ ht2)
    have h04 : tS 0 * tS 4 ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [tS_rel_04]; exact Ideal.mul_mem_right _ _ ht1
    exact (x.isPrime.mem_or_mem h04).elim hx2 hx1
  · exact ⟨hx1, hx3⟩

lemma proj_basicOpen_coord_eq (k l : Fin 4) (j : Fin 2)
    (helem : HomogeneousLocalization.Away.isLocalizationElem (chartDen_mem k) (chartDen_mem l) =
      chartRingEquiv k (MvPolynomial.X j)) :
    F1.basicOpen (chartSecEquiv k (MvPolynomial.X j)) = chartU k ⊓ chartU l := by
  let f := Proj.awayι scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one
  let isoS := Proj.basicOpenIsoSpec scrollGrading (chartDen k) (chartDen_mem k) zero_lt_one
  let isoG := Scheme.ΓSpecIso (CommRingCat.of
    (HomogeneousLocalization.Away scrollGrading (chartDen k)))
  have happ : isoS.inv.appTop.hom
      ((Proj.basicOpen scrollGrading (chartDen k)).topIso.inv.hom
        (chartSecEquiv k (MvPolynomial.X j))) =
      isoG.inv.hom (chartRingEquiv k (MvPolynomial.X j)) := by
    have h1 : isoS.hom.appTop.hom (isoG.inv.hom (chartRingEquiv k (MvPolynomial.X j))) =
        (Proj.basicOpen scrollGrading (chartDen k)).topIso.inv.hom
          (chartSecEquiv k (MvPolynomial.X j)) :=
      basicOpenToSpec_appTop_inv k (chartRingEquiv k (MvPolynomial.X j))
    rw [← h1, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have hpreL : (Opens.map f.base).obj (F1.basicOpen (chartSecEquiv k (MvPolynomial.X j))) =
      PrimeSpectrum.basicOpen (chartRingEquiv k (MvPolynomial.X j)) := by
    let Uk : F1.Opens := Proj.basicOpen scrollGrading (chartDen k)
    let s0 : Γ(F1, Uk) := chartSecEquiv k (MvPolynomial.X j)
    have hres : (Uk.ι.app Uk).hom s0 =
        (Uk.toScheme.presheaf.map (homOfLE (le_top : Uk.ι ⁻¹ᵁ Uk ≤ ⊤)).op).hom
          (Uk.topIso.inv.hom s0) := by
      have h1a : Uk.ι.app Uk = F1.presheaf.map (eqToHom (by
          ext x; exact ⟨by rintro ⟨y, _, rfl⟩; exact y.2,
            fun hx => ⟨⟨x, hx⟩, hx, rfl⟩⟩)).op := Scheme.Opens.ι_app_self Uk
      have h2a : Uk.topIso.inv = F1.presheaf.map (eqToHom Uk.ι_image_top).op :=
        Scheme.Opens.topIso_inv Uk
      have hle : Uk.ι ''ᵁ (Uk.ι ⁻¹ᵁ Uk) ≤ Uk.ι ''ᵁ ⊤ := by
        rintro _ ⟨y, _, rfl⟩; exact ⟨y, trivial, rfl⟩
      have hcomp := @Functor.map_comp _ _ _ _ F1.presheaf
        (op Uk) (op (Uk.ι ''ᵁ ⊤)) (op (Uk.ι ''ᵁ (Uk.ι ⁻¹ᵁ Uk)))
        (eqToHom Uk.ι_image_top).op (homOfLE hle).op
      have hceq : Uk.ι.app Uk =
          F1.presheaf.map (eqToHom Uk.ι_image_top).op ≫
            F1.presheaf.map (homOfLE hle).op :=
        h1a.trans ((congrArg F1.presheaf.map (Subsingleton.elim _ _)).trans hcomp)
      have hca : (F1.presheaf.map (eqToHom Uk.ι_image_top).op ≫
          F1.presheaf.map (homOfLE hle).op).hom s0 =
          (F1.presheaf.map (homOfLE hle).op).hom
            ((F1.presheaf.map (eqToHom Uk.ι_image_top).op).hom s0) := rfl
      have h2ap : (F1.presheaf.map (eqToHom Uk.ι_image_top).op).hom s0 =
          Uk.topIso.inv.hom s0 := congrArg (fun φ => φ.hom s0) h2a.symm
      have h3ap : (F1.presheaf.map (homOfLE hle).op).hom (Uk.topIso.inv.hom s0) =
          (Uk.toScheme.presheaf.map (homOfLE (le_top : Uk.ι ⁻¹ᵁ Uk ≤ ⊤)).op).hom
            (Uk.topIso.inv.hom s0) := rfl
      exact (congrArg (fun φ => φ.hom s0) hceq).trans
        (hca.trans ((congrArg (F1.presheaf.map (homOfLE hle).op).hom h2ap).trans h3ap))
    change (Opens.map isoS.inv.base).obj ((Opens.map Uk.ι.base).obj (F1.basicOpen s0)) = _
    rw [Scheme.preimage_basicOpen, hres, Scheme.basicOpen_res,
      inf_eq_right.mpr (fun y _ => y.2), Scheme.preimage_basicOpen]
    change (Spec _).basicOpen (isoS.inv.appTop.hom _) = _
    rw [happ, AlgebraicGeometry.basicOpen_eq_of_affine]
  have hpreR : (Opens.map f.base).obj (chartU l) =
      PrimeSpectrum.basicOpen (chartRingEquiv k (MvPolynomial.X j)) := by
    rw [← helem]
    exact Proj.awayι_preimage_basicOpen scrollGrading (chartDen_mem k) zero_lt_one
      (chartDen_mem l) zero_lt_one
  ext x; constructor
  · intro hx
    have hxk : x ∈ chartU k := F1.basicOpen_le _ hx
    have hmem : x ∈ Set.range f.base := by
      change x ∈ f.opensRange.carrier; rw [Proj.opensRange_awayι]; exact hxk
    obtain ⟨p, rfl⟩ := hmem
    refine ⟨hxk, ?_⟩
    change p ∈ (Opens.map f.base).obj (chartU l)
    rw [hpreR, ← hpreL]; exact hx
  · rintro ⟨hxk, hxl⟩
    have hmem : x ∈ Set.range f.base := by
      change x ∈ f.opensRange.carrier; rw [Proj.opensRange_awayι]; exact hxk
    obtain ⟨p, rfl⟩ := hmem
    change p ∈ (Opens.map f.base).obj (F1.basicOpen (chartSecEquiv k (MvPolynomial.X j)))
    rw [hpreL, ← hpreR]; exact hxl

lemma chartU0_basicOpen_X0 :
    F1.basicOpen (chartSecEquiv 0 (MvPolynomial.X 0)) = chartU 0 ⊓ chartU 2 :=
  proj_basicOpen_coord_eq 0 2 0 (by
    rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    dsimp only [HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.mk, chartCoords, mkAway,
      Fin.isValue, Matrix.cons_val_zero]
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by dsimp only [OneMemClass.coe_one]; simp [chartDen]⟩)

lemma chartU1_basicOpen_X1 :
    F1.basicOpen (chartSecEquiv 1 (MvPolynomial.X 1)) = chartU 1 ⊓ chartU 3 :=
  proj_basicOpen_coord_eq 1 3 1 (by
    rw [chartRingEquiv_apply, MvPolynomial.eval₂Hom_X']
    apply HomogeneousLocalization.val_injective
    dsimp only [HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.mk, chartCoords, mkAway,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by dsimp only [OneMemClass.coe_one]; simp [chartDen]⟩)

noncomputable def omegaCocycle :
    twistedLogOneFormSubgroup F1 πF1 f1Boundary f1Divisor (covV0 ⊓ covV1) := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  refine ⟨fun _ => omegaRaw, fun _ x ⟨hxV0, hxV1⟩ (a : Fin 3) _ => ?_⟩
  rcases hxV0 with hx0 | hx1
  · have hx02 : x ∈ chartU 0 ⊓ chartU 2 := chartU0_inf_V1_le ⟨hx0, hxV1⟩
    let W : F1.Opens := chartU 0 ⊓ chartU 2
    have hW_eq : W = F1.basicOpen (chartSecEquiv 0 (MvPolynomial.X 0)) :=
      chartU0_basicOpen_X0.symm
    have hW_aff : IsAffineOpen W := by
      change IsAffineOpen (Proj.basicOpen scrollGrading (chartDen 0) ⊓
        Proj.basicOpen scrollGrading (chartDen 2))
      rw [← Proj.basicOpen_mul]
      exact Proj.isAffineOpen_basicOpen scrollGrading _
        (SetLike.mul_mem_graded (chartDen_mem 0) (chartDen_mem 2)) (by norm_num)
    let z₁ : Γ(F1, W) := F1.presheaf.map (homOfLE inf_le_left).op
      (chartSecEquiv 0 (MvPolynomial.X 0))
    let z₂ : Γ(F1, W) := F1.presheaf.map (homOfLE inf_le_left).op
      (chartSecEquiv 0 (MvPolynomial.X 1))
    let z₁inv : Γ(F1, W) := F1.presheaf.map (homOfLE inf_le_right).op
      (chartSecEquiv 2 (MvPolynomial.X 0))
    have hWne : Nonempty W := ⟨⟨x, hx02⟩⟩
    have hz₁K : toFF W hWne z₁ = ffEquiv xK := by
      rw [toFF_res inf_le_left (chartU_nonempty 0) hWne, ← ffEquiv_chartToK 0, chartToK_zero]; rfl
    have hz₂K : toFF W hWne z₂ = ffEquiv tK := by
      rw [toFF_res inf_le_left (chartU_nonempty 0) hWne, ← ffEquiv_chartToK 0, chartToK_zero]; rfl
    have hz₁iK : toFF W hWne z₁inv = ffEquiv xK⁻¹ := by
      rw [toFF_res inf_le_right (chartU_nonempty 2) hWne, ← ffEquiv_chartToK 2]
      exact congrArg ffEquiv (MvPolynomial.aeval_X _ 0)
    have hdisj : ∀ i : Fin 2, ComponentDisjoint (f1Boundary.ι i) W := fun i => by
      have hsub : Set.range (f1Boundary.ι i).base ∩ (W : Set F1) ⊆
          Set.range (f1Boundary.ι i).base ∩ (chartU 0 : Set F1) :=
        Set.inter_subset_inter_right _ inf_le_left
      refine Set.subset_eq_empty hsub ?_
      fin_cases i; exacts [b0_disj_0, b1_disj_0]
    refine AddSubgroup.subset_closure ⟨W, hx02, z₁, z₂, SNCChartType.zero hdisj, hW_aff,
      coordMorphism_res_etale inf_le_left _ _ (coordMorphism_chartU_etale 0), ?_⟩
    have hxnz := xK_ne_zero
    fin_cases a
    · refine ⟨1, 0, ?_⟩
      change (ffEquiv xK⁻¹)⁻¹ • (ffEquiv xK⁻¹ • ratDiff F1 πF1 (ffEquiv xK)) =
        toFF W hWne 1 • ratDiff F1 πF1 (toFF W hWne z₁) +
          toFF W hWne 0 • ratDiff F1 πF1 (toFF W hWne z₂)
      rw [map_one, map_zero, zero_smul, add_zero, one_smul, hz₁K, smul_smul,
        inv_mul_cancel₀ (fun h => inv_ne_zero hxnz (ffEquiv.injective (h.trans (map_zero _).symm))),
        one_smul]
    · refine ⟨z₂, 0, ?_⟩
      change (ffEquiv (xK * tK)⁻¹)⁻¹ • (ffEquiv xK⁻¹ • ratDiff F1 πF1 (ffEquiv xK)) =
        toFF W hWne z₂ • ratDiff F1 πF1 (toFF W hWne z₁) +
          toFF W hWne 0 • ratDiff F1 πF1 (toFF W hWne z₂)
      rw [map_zero, zero_smul, add_zero, hz₁K, hz₂K, smul_smul, ← map_inv₀, ← map_mul]
      congr 1; exact congrArg ffEquiv (by field_simp)
    · refine ⟨z₁inv, 0, ?_⟩
      change (1 : F1.functionField) • (ffEquiv xK⁻¹ • ratDiff F1 πF1 (ffEquiv xK)) =
        toFF W hWne z₁inv • ratDiff F1 πF1 (toFF W hWne z₁) +
          toFF W hWne 0 • ratDiff F1 πF1 (toFF W hWne z₂)
      rw [map_zero, zero_smul, add_zero, one_smul, hz₁K, hz₁iK]
  · have hx13 : x ∈ chartU 1 ⊓ chartU 3 := chartU1_inf_V1_le ⟨hx1, hxV1⟩
    let W : F1.Opens := F1.basicOpen (chartSecEquiv 1 (MvPolynomial.X 1))
    have hW_eq : W = chartU 1 ⊓ chartU 3 := chartU1_basicOpen_X1
    have hxW : x ∈ W := hW_eq.symm ▸ hx13
    have hWU1 : W ≤ chartU 1 := F1.basicOpen_le _
    have hWU3 : W ≤ chartU 3 := hW_eq.le.trans inf_le_right
    have hW_aff : IsAffineOpen W := (chartU_isAffine 1).basicOpen _
    let sSec : Γ(F1, W) := F1.presheaf.map (homOfLE hWU1).op
      (chartSecEquiv 1 (MvPolynomial.X 0))
    let ySec : Γ(F1, W) := F1.presheaf.map (homOfLE hWU1).op
      (chartSecEquiv 1 (MvPolynomial.X 1))
    let yInv : Γ(F1, W) := F1.presheaf.map (homOfLE hWU3).op
      (chartSecEquiv 3 (MvPolynomial.X 0))
    have hWne : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hsK : toFF W hWne sSec = ffEquiv tK⁻¹ := by
      rw [toFF_res hWU1 (chartU_nonempty 1) hWne, ← ffEquiv_chartToK 1]
      exact congrArg ffEquiv (MvPolynomial.aeval_X _ 0)
    have hyK : toFF W hWne ySec = ffEquiv (xK * tK) := by
      rw [toFF_res hWU1 (chartU_nonempty 1) hWne, ← ffEquiv_chartToK 1]
      exact congrArg ffEquiv (MvPolynomial.aeval_X _ 1)
    have hyiK : toFF W hWne yInv = ffEquiv (xK * tK)⁻¹ := by
      rw [toFF_res hWU3 (chartU_nonempty 3) hWne, ← ffEquiv_chartToK 3]
      exact congrArg ffEquiv (MvPolynomial.aeval_X _ 0)
    have hcutW : ComponentCutOutBy ιB0 W sSec :=
      cutOutBy_basicOpen closedImm_ιB0 (chartU_isAffine 1) b0_cut_1
        (chartSecEquiv 1 (MvPolynomial.X 1))
    have hdisjW : ∀ j : Fin 2, j ≠ 0 → ComponentDisjoint (f1Boundary.ι j) W := fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · exact Set.subset_eq_empty (Set.inter_subset_inter_right _ hWU1) b1_disj_1
    refine AddSubgroup.subset_closure ⟨W, hxW, sSec, ySec,
      SNCChartType.one (0 : Fin 2) hcutW hdisjW,
      hW_aff, coordMorphism_res_etale hWU1 _ _ (coordMorphism_chartU_etale 1), ?_⟩
    have hxnz := xK_ne_zero
    have htnz := tK_ne_zero
    have homega_sy : omegaRaw =
        (ffEquiv tK⁻¹)⁻¹ • ratDiff F1 πF1 (ffEquiv tK⁻¹) +
          ffEquiv (xK * tK)⁻¹ • ratDiff F1 πF1 (ffEquiv (xK * tK)) := by
      have hx_eq : ffEquiv xK = ffEquiv tK⁻¹ * ffEquiv (xK * tK) := by
        rw [← map_mul]; exact congrArg ffEquiv (by field_simp)
      have hleib : ratDiff F1 πF1 (ffEquiv xK) =
          ffEquiv tK⁻¹ • ratDiff F1 πF1 (ffEquiv (xK * tK)) +
            ffEquiv (xK * tK) • ratDiff F1 πF1 (ffEquiv tK⁻¹) := by
        rw [hx_eq]; exact (KaehlerDifferential.D ℂ F1.functionField).leibniz (ffEquiv tK⁻¹) (ffEquiv
          (xK * tK))
      dsimp only [omegaRaw]
      rw [hleib, smul_add, smul_smul, smul_smul, add_comm]
      congr 2
      · simp only [← map_inv₀, ← map_mul]; exact congrArg ffEquiv (by field_simp)
      · simp only [← map_mul]; exact congrArg ffEquiv (by field_simp)
    fin_cases a
    · refine ⟨ySec * sSec, sSec, ?_⟩
      change (ffEquiv xK⁻¹)⁻¹ • omegaRaw =
        (toFF W hWne (ySec * sSec) * (toFF W hWne sSec)⁻¹) • ratDiff F1 πF1 (toFF W hWne sSec) +
          toFF W hWne sSec • ratDiff F1 πF1 (toFF W hWne ySec)
      rw [homega_sy, smul_add, smul_smul, smul_smul, (toFF W hWne).map_mul, hsK, hyK]
      congr 2
      · simp only [← map_inv₀, ← map_mul]; exact congrArg ffEquiv (by field_simp)
      · simp only [← map_inv₀, ← map_mul]; exact congrArg ffEquiv (by field_simp)
    · refine ⟨ySec, 1, ?_⟩
      change (ffEquiv (xK * tK)⁻¹)⁻¹ • omegaRaw =
        (toFF W hWne ySec * (toFF W hWne sSec)⁻¹) • ratDiff F1 πF1 (toFF W hWne sSec) +
          toFF W hWne 1 • ratDiff F1 πF1 (toFF W hWne ySec)
      rw [homega_sy, smul_add, smul_smul, smul_smul, (toFF W hWne).map_one, hsK, hyK]
      congr 2
      · simp only [← map_inv₀, ← map_mul]; exact congrArg ffEquiv (by field_simp)
      · simp only [← map_inv₀, ← map_mul, ← map_one ffEquiv.toRingHom]
        exact congrArg ffEquiv (by field_simp)
    · refine ⟨1, yInv, ?_⟩
      change (1 : F1.functionField) • omegaRaw =
        (toFF W hWne 1 * (toFF W hWne sSec)⁻¹) • ratDiff F1 πF1 (toFF W hWne sSec) +
          toFF W hWne yInv • ratDiff F1 πF1 (toFF W hWne ySec)
      rw [one_smul, homega_sy, map_one, one_mul, hsK, hyK, hyiK]

/-! ### Euler derivation pairing on `RatOneForms F1 πF1` and stalk bounds -/

noncomputable def eulerFF :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    Derivation ℂ F1.functionField F1.functionField :=
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  { toFun := fun g => ffEquiv (eulerDeriv (ffEquiv.symm g))
    map_add' := fun x y => by simp only [map_add]
    map_smul' := fun c x => by
      change ffEquiv (eulerDeriv (ffEquiv.symm (c • x))) = c • ffEquiv (eulerDeriv (ffEquiv.symm x))
      rw [Algebra.smul_def, map_mul]
      have hcs : ffEquiv.symm (algebraMap ℂ F1.functionField c) = algebraMap ℂ K2 c :=
        ffEquiv.injective (by rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes])
      rw [hcs, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, map_mul,
        AlgEquiv.commutes, ← Algebra.smul_def]
    map_one_eq_zero' := by
      change ffEquiv (eulerDeriv (ffEquiv.symm 1)) = 0
      rw [map_one, Derivation.map_one_eq_zero, map_zero]
    leibniz' := fun a b => by
      change ffEquiv (eulerDeriv (ffEquiv.symm (a * b))) =
        a * ffEquiv (eulerDeriv (ffEquiv.symm b)) + b * ffEquiv (eulerDeriv (ffEquiv.symm a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }

noncomputable def pairEuler :
    let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
    RatOneForms F1 πF1 →ₗ[F1.functionField] F1.functionField :=
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  eulerFF.liftKaehlerDifferential

lemma pairEuler_ratDiff (g : F1.functionField) :
    pairEuler (ratDiff F1 πF1 g) = eulerFF g := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  exact eulerFF.liftKaehlerDifferential_comp_D g

lemma pairEuler_omegaRaw :
    ffEquiv.symm (pairEuler omegaRaw) = 1 := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  dsimp only [omegaRaw]
  rw [map_smul, pairEuler_ratDiff]
  change ffEquiv.symm (ffEquiv xK⁻¹ * ffEquiv (eulerDeriv (ffEquiv.symm (ffEquiv xK)))) = 1
  rw [AlgEquiv.symm_apply_apply, eulerDeriv_xK, ← map_mul, AlgEquiv.symm_apply_apply,
    inv_mul_cancel₀ xK_ne_zero]

lemma eulerDeriv_ratio_U0 (P Q : Poly2) (hQ : Q ≠ 0) :
    eulerDeriv (toK2 P / toK2 Q) =
      toK2 (MvPolynomial.X 0 *
        (Q * MvPolynomial.pderiv 0 P - P * MvPolynomial.pderiv 0 Q)) / toK2 (Q ^ 2) := by
  have hQ0 : toK2 Q ≠ 0 := fun h => hQ ((toK2_eq_zero_iff Q).mp h)
  have hmul : eulerDeriv (toK2 Q * (toK2 P / toK2 Q)) = eulerDeriv (toK2 P) := by
    rw [mul_div_cancel₀ _ hQ0]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eulerDeriv_toK2, eulerDeriv_toK2] at hmul
  have hsolve : eulerDeriv (toK2 P / toK2 Q) =
      (toK2 Q * toK2 (eulerPoly P) - toK2 P * toK2 (eulerPoly Q)) / (toK2 Q ^ 2) := by
    rw [eq_div_iff (pow_ne_zero 2 hQ0)]
    have hmul' : toK2 Q * eulerDeriv (toK2 P / toK2 Q) +
        (toK2 P / toK2 Q) * toK2 (eulerPoly Q) = toK2 (eulerPoly P) := hmul
    have hq := congrArg (toK2 Q * ·) hmul'
    have hcan : toK2 Q * (toK2 P / toK2 Q * toK2 (eulerPoly Q)) =
        toK2 P * toK2 (eulerPoly Q) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hQ0]
    linear_combination hq - hcan
  rw [hsolve]
  congr 1
  · have hP : eulerPoly P = MvPolynomial.X 0 * MvPolynomial.pderiv 0 P := rfl
    have hQe : eulerPoly Q = MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q := rfl
    rw [hP, hQe]
    simp only [toK2, map_mul, map_sub]; ring
  · simp only [toK2, map_pow]

lemma eulerDeriv_ratio_U2 (P Q : Poly2) (hQ : Q ≠ 0) :
    eulerDeriv (utToK P / utToK Q) =
      utToK (P * eulerPoly Q - Q * eulerPoly P) / utToK (Q ^ 2) := by
  have hQ0 : utToK Q ≠ 0 := fun h => hQ (utToK_injective (h.trans (map_zero _).symm))
  have hmul : eulerDeriv (utToK Q * (utToK P / utToK Q)) = eulerDeriv (utToK P) := by
    rw [mul_div_cancel₀ _ hQ0]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eulerDeriv_utToK, eulerDeriv_utToK] at hmul
  rw [map_pow, eq_div_iff (pow_ne_zero 2 hQ0)]
  have hrhs : utToK (P * eulerPoly Q - Q * eulerPoly P) =
      utToK P * utToK (eulerPoly Q) - utToK Q * utToK (eulerPoly P) := by
    simp only [map_sub, map_mul]
  rw [hrhs]
  have hq := congrArg (utToK Q * ·) hmul
  have hcan : utToK Q * (utToK P / utToK Q * -utToK (eulerPoly Q)) =
      -(utToK P * utToK (eulerPoly Q)) := by
    rw [← mul_assoc, mul_div_cancel₀ _ hQ0]; ring
  linear_combination hq - hcan

/-- Pairing with `eulerFF` on `logOneFormStalk f1Boundary (chartPoint 0 ![c, 0])` yields a rational
function `X 0 * A / B` with `evalAt c B ≠ 0`. -/
lemma stalk_pairEuler_U0 (c : ℂ) {ω : RatOneForms F1 πF1}
    (hω : ω ∈ logOneFormStalk f1Boundary (chartPoint 0 (Fin.cases c (fun _ => (0 : ℂ))))) :
    ∃ A B : Poly2, evalAt c B ≠ 0 ∧
      ffEquiv.symm (pairEuler ω) = toK2 (MvPolynomial.X 0 * A) / toK2 B := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  let v : Fin 2 → ℂ := Fin.cases c (fun _ => (0 : ℂ))
  let pt : F1 := chartPoint 0 v
  let good : RatOneForms F1 πF1 → Prop := fun τ =>
    ∃ A B : Poly2, evalAt c B ≠ 0 ∧
      ffEquiv.symm (pairEuler τ) = toK2 (MvPolynomial.X 0 * A) / toK2 B
  have hadd : ∀ {τ₁ τ₂}, good τ₁ → good τ₂ → good (τ₁ + τ₂) := by
    rintro τ₁ τ₂ ⟨A₁, B₁, hB₁, h₁⟩ ⟨A₂, B₂, hB₂, h₂⟩
    refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, by
      simp only [evalAt, map_mul]; exact mul_ne_zero hB₁ hB₂, ?_⟩
    have hB₁0 : toK2 B₁ ≠ 0 := fun h => hB₁ (by rw [(toK2_eq_zero_iff B₁).mp h]; exact map_zero _)
    have hB₂0 : toK2 B₂ ≠ 0 := fun h => hB₂ (by rw [(toK2_eq_zero_iff B₂).mp h]; exact map_zero _)
    rw [map_add, map_add, h₁, h₂, div_add_div _ _ hB₁0 hB₂0]
    congr 1
    · simp only [toK2, map_mul, map_add]; ring
    · exact (map_mul (algebraMap Poly2 K2) B₁ B₂).symm
  have hterm_reg : ∀ (U : F1.Opens) (hx : pt ∈ U) (a z : Γ(F1, U)),
      ∃ A B : Poly2, evalAt c B ≠ 0 ∧
        ffEquiv.symm (toFF U ⟨⟨pt, hx⟩⟩ a * eulerFF (toFF U ⟨⟨pt, hx⟩⟩ z)) =
          toK2 (MvPolynomial.X 0 * A) / toK2 B := by
    intro U hx a z
    obtain ⟨Pa, Qa, hQa, ha⟩ := section_to_ratio_at_chartPoint 0 v hx a
    obtain ⟨Pz, Qz, hQz, hz⟩ := section_to_ratio_at_chartPoint 0 v hx z
    simp only [chartToK_zero] at ha hz
    have hQz0 : Qz ≠ 0 := fun h => hQz (by rw [h, map_zero])
    refine ⟨Pa * (Qz * MvPolynomial.pderiv 0 Pz - Pz * MvPolynomial.pderiv 0 Qz),
      Qa * Qz ^ 2, by
        simp only [evalAt, map_mul, map_pow]; exact mul_ne_zero hQa (pow_ne_zero 2 hQz), ?_⟩
    rw [map_mul, ha]
    have hez : ffEquiv.symm (eulerFF (toFF U ⟨⟨pt, hx⟩⟩ z)) = eulerDeriv (toK2 Pz / toK2 Qz) := by
      rw [← hz]; exact AlgEquiv.symm_apply_apply _ _
    rw [hez, eulerDeriv_ratio_U0 Pz Qz hQz0, div_mul_div_comm]
    congr 1
    · simp only [toK2, map_mul]; ring
    · exact (map_mul (algebraMap Poly2 K2) Qa (Qz ^ 2)).symm
  have hterm_log : ∀ (U : F1.Opens) (hx : pt ∈ U) (hU : IsAffineOpen U)
      (i : Fin 2) (a z : Γ(F1, U)), ComponentCutOutBy (f1Boundary.ι i) U z →
      ∃ A B : Poly2, evalAt c B ≠ 0 ∧
        ffEquiv.symm ((toFF U ⟨⟨pt, hx⟩⟩ a * (toFF U ⟨⟨pt, hx⟩⟩ z)⁻¹) *
          eulerFF (toFF U ⟨⟨pt, hx⟩⟩ z)) = toK2 (MvPolynomial.X 0 * A) / toK2 B := by
    intro U hx hU i a z hcut
    have hnot : pt ∉ Set.range (f1Boundary.ι i).base := by
      have h0 : pt ∈ chartU 0 := chartPoint_mem 0 v
      intro hr
      fin_cases i
      · have hm : pt ∈ Set.range ιB0.base ∩ (chartU 0 : Set F1) := ⟨hr, h0⟩
        rw [b0_disj_0] at hm; exact hm
      · have hm : pt ∈ Set.range ιB1.base ∩ (chartU 0 : Set F1) := ⟨hr, h0⟩
        rw [b1_disj_0] at hm; exact hm
    have hxz : pt ∈ F1.basicOpen z :=
      mem_basicOpen_of_not_mem_range (f1Boundary.closedImm i) hU hcut hx hnot
    let _ : Algebra Γ(F1, U) Γ(F1, F1.basicOpen z) :=
      (F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op).hom.toAlgebra
    have _ : IsLocalization.Away z Γ(F1, F1.basicOpen z) := hU.isLocalization_basicOpen z
    let zSub : Submonoid.powers z := ⟨z, 1, pow_one z⟩
    let zInv : Γ(F1, F1.basicOpen z) := IsLocalization.mk' Γ(F1, F1.basicOpen z) 1 zSub
    have hzInvK : toFF (F1.basicOpen z) ⟨⟨pt, hxz⟩⟩ zInv = (toFF U ⟨⟨pt, hx⟩⟩ z)⁻¹ := by
      have hmul : F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op z * zInv = 1 :=
        (IsLocalization.mk'_spec' Γ(F1, F1.basicOpen z) 1 zSub).trans (map_one _)
      have hff := congrArg (toFF (F1.basicOpen z) ⟨⟨pt, hxz⟩⟩) hmul
      rw [map_mul, map_one, toFF_res (F1.basicOpen_le z) ⟨⟨pt, hx⟩⟩ ⟨⟨pt, hxz⟩⟩] at hff
      have hnz : toFF U ⟨⟨pt, hx⟩⟩ z ≠ 0 := fun h => one_ne_zero (by rw [← hff, h, zero_mul])
      exact mul_left_cancel₀ hnz (hff.trans (mul_inv_cancel₀ hnz).symm)
    let a' : Γ(F1, F1.basicOpen z) :=
      F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op a * zInv
    let z' : Γ(F1, F1.basicOpen z) :=
      F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op z
    obtain ⟨A, B, hB, hAB⟩ := hterm_reg (F1.basicOpen z) hxz a' z'
    refine ⟨A, B, hB, Eq.trans ?_ hAB⟩
    have ha' : toFF (F1.basicOpen z) ⟨⟨pt, hxz⟩⟩ a' =
        toFF U ⟨⟨pt, hx⟩⟩ a * (toFF U ⟨⟨pt, hx⟩⟩ z)⁻¹ := by
      dsimp only [a']
      rw [map_mul, toFF_res (F1.basicOpen_le z) ⟨⟨pt, hx⟩⟩ ⟨⟨pt, hxz⟩⟩, hzInvK]
    have hz' : toFF (F1.basicOpen z) ⟨⟨pt, hxz⟩⟩ z' = toFF U ⟨⟨pt, hx⟩⟩ z :=
      toFF_res (F1.basicOpen_le z) ⟨⟨pt, hx⟩⟩ ⟨⟨pt, hxz⟩⟩ z
    rw [← ha', ← hz']
  refine AddSubgroup.closure_induction (p := fun τ _ => good τ) ?_ ?_ (fun _ _ _ _ => hadd) ?_ hω
  · rintro τ ⟨U, hx, z₁, z₂, ct, hU, _, a₁, a₂, hgen⟩
    cases ct with
    | zero _ =>
      dsimp only at hgen; rw [hgen]
      refine hadd ?_ ?_
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]; exact hterm_reg U hx a₁ z₁
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]; exact hterm_reg U hx a₂ z₂
    | one i hcut _ =>
      dsimp only at hgen; rw [hgen]
      refine hadd ?_ ?_
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]
        exact hterm_log U hx hU i a₁ z₁ hcut
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]; exact hterm_reg U hx a₂ z₂
    | two i j _ hc₁ hc₂ _ =>
      dsimp only at hgen; rw [hgen]
      refine hadd ?_ ?_
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]
        exact hterm_log U hx hU i a₁ z₁ hc₁
      · unfold good; rw [map_smul, pairEuler_ratDiff, smul_eq_mul]
        exact hterm_log U hx hU j a₂ z₂ hc₂
  · exact ⟨0, 1, by simp [evalAt], by simp [toK2]⟩
  · rintro τ _ ⟨A, B, hB, h⟩
    refine ⟨-A, B, hB, ?_⟩
    rw [map_neg, map_neg, h, mul_neg, ← neg_div]; congr 1; exact (map_neg _ _).symm

/-- Pairing with `eulerFF` on `logOneFormStalk f1Boundary (chartPoint 2 0)` yields a rational
function `utToK A / utToK B` regular at `(u, t) = (0, 0)`. -/
lemma stalk_pairEuler_U2 {ω : RatOneForms F1 πF1}
    (hω : ω ∈ logOneFormStalk f1Boundary (chartPoint 2 0)) :
    ∃ A B : Poly2, evalAt 0 B ≠ 0 ∧
      ffEquiv.symm (pairEuler ω) = utToK A / utToK B := by
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  let v0 : Fin 2 → ℂ := 0
  have hv0_eq : ∀ B : Poly2, MvPolynomial.eval v0 B = evalAt 0 B := fun B => by
    have hfn : v0 = Fin.cases (0 : ℂ) (fun _ => (0 : ℂ)) := by funext j; fin_cases j <;> rfl
    unfold evalAt; rw [hfn]
  let q0 : F1 := chartPoint 2 v0
  let reg : K2 → Prop := fun h => ∃ A B : Poly2, evalAt 0 B ≠ 0 ∧ h = utToK A / utToK B
  have reg_zero : reg 0 := ⟨0, 1, by simp [evalAt], by simp⟩
  have reg_neg : ∀ {h}, reg h → reg (-h) := by
    rintro h ⟨A, B, hB, rfl⟩; exact ⟨-A, B, hB, by rw [map_neg, ← neg_div]⟩
  have reg_add : ∀ {h₁ h₂}, reg h₁ → reg h₂ → reg (h₁ + h₂) := by
    rintro h₁ h₂ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    have h1 : utToK B₁ ≠ 0 :=
        fun h => hB₁ (by rw [utToK_injective (h.trans (map_zero _).symm)]; exact map_zero _)
    have h2 : utToK B₂ ≠ 0 :=
        fun h => hB₂ (by rw [utToK_injective (h.trans (map_zero _).symm)]; exact map_zero _)
    refine ⟨A₁ * B₂ + B₁ * A₂, B₁ * B₂, by
      simp only [evalAt, map_mul]; exact mul_ne_zero hB₁ hB₂, ?_⟩
    rw [div_add_div _ _ h1 h2, map_add, map_mul, map_mul, map_mul]
  have reg_mul : ∀ {h₁ h₂}, reg h₁ → reg h₂ → reg (h₁ * h₂) := by
    rintro h₁ h₂ ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ * A₂, B₁ * B₂, by
      simp only [evalAt, map_mul]
      exact mul_ne_zero hB₁ hB₂, by rw [div_mul_div_comm, map_mul, map_mul]⟩
  have reg_sec : ∀ (V : F1.Opens) (hx : q0 ∈ V) (r : Γ(F1, V)),
      reg (ffEquiv.symm (toFF V ⟨⟨q0, hx⟩⟩ r)) := by
    intro V hx r
    obtain ⟨A, B, hB, hr⟩ := section_to_ratio_at_chartPoint 2 v0 hx r
    exact ⟨A, B, hv0_eq B ▸ hB, hr⟩
  have reg_deriv : ∀ {h}, reg h → reg (eulerDeriv h) := by
    rintro h ⟨A, B, hB, rfl⟩
    have hB0 : B ≠ 0 := fun h => hB (by rw [h]; exact map_zero _)
    refine ⟨A * eulerPoly B - B * eulerPoly A, B ^ 2, ?_, eulerDeriv_ratio_U2 A B hB0⟩
    rw [evalAt, map_pow]; exact pow_ne_zero 2 hB
  have hlog : ∀ (U : F1.Opens) (hx : q0 ∈ U) (hU : IsAffineOpen U)
      (i : Fin 2) (z : Γ(F1, U)), ComponentCutOutBy (f1Boundary.ι i) U z →
      reg (ffEquiv.symm ((toFF U ⟨⟨q0, hx⟩⟩ z)⁻¹ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z))) := by
    intro U hx hU i z hcut
    fin_cases i
    · have hnot : q0 ∉ Set.range ιB0.base := fun hr => by
        have hm : q0 ∈ Set.range ιB0.base ∩ (chartU 2 : Set F1) := ⟨hr, chartPoint_mem 2 v0⟩
        rw [b0_disj_2] at hm; exact hm
      have hxz : q0 ∈ F1.basicOpen z :=
        mem_basicOpen_of_not_mem_range closedImm_ιB0 hU hcut hx hnot
      let _ : Algebra Γ(F1, U) Γ(F1, F1.basicOpen z) :=
        (F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op).hom.toAlgebra
      have _ : IsLocalization.Away z Γ(F1, F1.basicOpen z) := hU.isLocalization_basicOpen z
      let zSub : Submonoid.powers z := ⟨z, 1, pow_one z⟩
      let zInv : Γ(F1, F1.basicOpen z) := IsLocalization.mk' Γ(F1, F1.basicOpen z) 1 zSub
      have hzInvK : toFF (F1.basicOpen z) ⟨⟨q0, hxz⟩⟩ zInv = (toFF U ⟨⟨q0, hx⟩⟩ z)⁻¹ := by
        have hmul : F1.presheaf.map (homOfLE (F1.basicOpen_le z)).op z * zInv = 1 :=
          (IsLocalization.mk'_spec' Γ(F1, F1.basicOpen z) 1 zSub).trans (map_one _)
        have hff := congrArg (toFF (F1.basicOpen z) ⟨⟨q0, hxz⟩⟩) hmul
        rw [map_mul, map_one, toFF_res (F1.basicOpen_le z) ⟨⟨q0, hx⟩⟩ ⟨⟨q0, hxz⟩⟩] at hff
        have hnz : toFF U ⟨⟨q0, hx⟩⟩ z ≠ 0 := fun h => one_ne_zero (by rw [← hff, h, zero_mul])
        exact mul_left_cancel₀ hnz (hff.trans (mul_inv_cancel₀ hnz).symm)
      rw [map_mul, ← hzInvK]
      refine reg_mul (reg_sec (F1.basicOpen z) hxz zInv) ?_
      have hed0 : ffEquiv.symm (eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z)) =
          eulerDeriv (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ z)) := AlgEquiv.symm_apply_apply _ _
      rw [hed0]
      exact reg_deriv (reg_sec U hx z)
    · -- `i = 1`: compare `ComponentCutOutBy ιB1 U z` and `b1_cut_2` on nested basic opens at `q0`
      obtain ⟨b₂, hb₂v, hb₂_le⟩ := exists_basicOpen_chartPoint 2 v0 hx
      let W₂ : F1.Opens := F1.basicOpen (chartSecEquiv 2 b₂)
      have hqW₂ : q0 ∈ W₂ := (chartPoint_mem_basicOpen 2 v0 b₂).mpr hb₂v
      have hW₂U : W₂ ≤ U := hb₂_le.trans inf_le_left
      obtain ⟨r₁, hW₁_le, hqW₁⟩ := hU.exists_basicOpen_le ⟨q0, hqW₂⟩ hx
      let W₁ : F1.Opens := F1.basicOpen r₁
      have hW₁U2 : W₁ ≤ chartU 2 := hW₁_le.trans (F1.basicOpen_le _)
      have hcutW₁ : ComponentCutOutBy ιB1 W₁ (F1.presheaf.map (homOfLE (F1.basicOpen_le r₁)).op z)
          :=
        cutOutBy_basicOpen closedImm_ιB1 hU hcut r₁
      have hcutW₂ : ComponentCutOutBy ιB1 W₂
          (F1.presheaf.map (homOfLE (F1.basicOpen_le _)).op (chartSecEquiv 2 (MvPolynomial.X 0))) :=
        cutOutBy_basicOpen closedImm_ιB1 (chartU_isAffine 2) b1_cut_2 (chartSecEquiv 2 b₂)
      have hu_in_W₁ : F1.presheaf.map (homOfLE hW₁U2).op (chartSecEquiv 2 (MvPolynomial.X 0)) ∈
          Ideal.span {F1.presheaf.map (homOfLE (F1.basicOpen_le r₁)).op z} := by
        rw [← hcutW₁]
        change (ιB1.app W₁).hom _ = 0
        have hnat := congrArg (fun φ => φ.hom (chartSecEquiv 2 (MvPolynomial.X 0)))
          (ιB1.naturality (homOfLE hW₁U2).op)
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
        rw [hnat]
        have hu0 : (ιB1.app (chartU 2)).hom (chartSecEquiv 2 (MvPolynomial.X 0)) = 0 :=
          show _ ∈ RingHom.ker (ιB1.app (chartU 2)).hom by
            rw [b1_cut_2]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [hu0, map_zero]
      have hz_in_W₂ : F1.presheaf.map (homOfLE hW₂U).op z ∈
          Ideal.span {F1.presheaf.map (homOfLE (F1.basicOpen_le _)).op
            (chartSecEquiv 2 (MvPolynomial.X 0))} := by
        rw [← hcutW₂]
        change (ιB1.app W₂).hom _ = 0
        have hnat := congrArg (fun φ => φ.hom z) (ιB1.naturality (homOfLE hW₂U).op)
        dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
        rw [hnat]
        have hz0 : (ιB1.app U).hom z = 0 := show z ∈ RingHom.ker (ιB1.app U).hom by
          have hc1 : ComponentCutOutBy ιB1 U z := hcut
          rw [hc1]; exact Ideal.subset_span (Set.mem_singleton _)
        rw [hz0, map_zero]
      rw [Ideal.mem_span_singleton] at hu_in_W₁ hz_in_W₂
      obtain ⟨s₁, hs₁⟩ := hu_in_W₁
      obtain ⟨s₂, hs₂⟩ := hz_in_W₂
      let zK : K2 := ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ z)
      let w₁K : K2 := ffEquiv.symm (toFF W₁ ⟨⟨q0, hqW₁⟩⟩ s₁)
      let w₂K : K2 := ffEquiv.symm (toFF W₂ ⟨⟨q0, hqW₂⟩⟩ s₂)
      have hu_eq : xK⁻¹ = zK * w₁K := by
        have hff := congrArg (fun t => ffEquiv.symm (toFF W₁ ⟨⟨q0, hqW₁⟩⟩ t)) hs₁
        rw [map_mul, map_mul, toFF_res hW₁U2 (chartU_nonempty 2) ⟨⟨q0, hqW₁⟩⟩,
          toFF_res (F1.basicOpen_le r₁) ⟨⟨q0, hx⟩⟩ ⟨⟨q0, hqW₁⟩⟩,
          ← ffEquiv_chartToK 2, AlgEquiv.symm_apply_apply] at hff
        have hx20 : chartToK 2 (MvPolynomial.X 0) = xK⁻¹ := MvPolynomial.aeval_X _ 0
        rwa [hx20] at hff
      have hz_eq : zK = xK⁻¹ * w₂K := by
        have hff := congrArg (fun t => ffEquiv.symm (toFF W₂ ⟨⟨q0, hqW₂⟩⟩ t)) hs₂
        rw [map_mul, map_mul, toFF_res hW₂U ⟨⟨q0, hx⟩⟩ ⟨⟨q0, hqW₂⟩⟩,
          toFF_res (F1.basicOpen_le _) (chartU_nonempty 2) ⟨⟨q0, hqW₂⟩⟩,
          ← ffEquiv_chartToK 2, AlgEquiv.symm_apply_apply] at hff
        have hx20 : chartToK 2 (MvPolynomial.X 0) = xK⁻¹ := MvPolynomial.aeval_X _ 0
        rwa [hx20] at hff
      have hw12 : w₂K * w₁K = 1 := mul_left_cancel₀ (inv_ne_zero xK_ne_zero) (by
        rw [mul_one, ← mul_assoc, ← hz_eq, ← hu_eq])
      have hlog_eq : zK⁻¹ * eulerDeriv zK = -(1 : K2) + w₁K * eulerDeriv w₂K := by
        have hdu : eulerDeriv xK⁻¹ = -xK⁻¹ := by
          have : xK⁻¹ = utToK (MvPolynomial.X 0) := by simp [utToK]
          rw [this, eulerDeriv_utToK]
          have he : eulerPoly (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [eulerPoly]
          rw [he]
        rw [hz_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hdu, mul_inv_rev, inv_inv]
        have hw2nz : w₂K ≠ 0 := fun h => one_ne_zero (by rw [← hw12, h, zero_mul])
        have hw2inv : w₂K⁻¹ = w₁K :=
            mul_left_cancel₀ hw2nz ((mul_inv_cancel₀ hw2nz).trans hw12.symm)
        rw [hw2inv]
        have hxnz := xK_ne_zero
        calc w₁K * xK * (xK⁻¹ * eulerDeriv w₂K + w₂K * -xK⁻¹)
            = -(w₂K * w₁K) * (xK * xK⁻¹) + (xK * xK⁻¹) * (w₁K * eulerDeriv w₂K) := by ring
          _ = -1 + w₁K * eulerDeriv w₂K := by
              rw [hw12, mul_inv_cancel₀ hxnz, mul_one, one_mul]
      have hgoal : ffEquiv.symm ((toFF U ⟨⟨q0, hx⟩⟩ z)⁻¹ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z)) =
          zK⁻¹ * eulerDeriv zK := by
        rw [map_mul, map_inv₀]
        congr 1; exact AlgEquiv.symm_apply_apply ffEquiv (eulerDeriv zK)
      rw [hgoal, hlog_eq]
      refine reg_add (reg_neg ⟨1, 1, by simp [evalAt], by simp⟩)
        (reg_mul (reg_sec W₁ hqW₁ s₁) (reg_deriv (reg_sec W₂ hqW₂ s₂)))
  refine AddSubgroup.closure_induction
    (p := fun τ _ => reg (ffEquiv.symm (pairEuler τ))) ?_ ?_
    (fun _ _ _ _ h₁ h₂ => by rw [map_add, map_add]; exact reg_add h₁ h₂)
    (fun _ _ h => by rw [map_neg, map_neg]; exact reg_neg h) hω
  · rintro τ ⟨U, hx, z₁, z₂, ct, hU, _, a₁, a₂, hgen⟩
    cases ct with
    | zero _ =>
      dsimp only at hgen
      rw [hgen, map_add, map_smul, map_smul, map_add, pairEuler_ratDiff, pairEuler_ratDiff,
        smul_eq_mul, smul_eq_mul]
      change reg (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₁ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₁)) +
        ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₂ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₂)))
      have hed : ∀ r : Γ(F1, U), ffEquiv.symm (eulerFF (toFF U ⟨⟨q0, hx⟩⟩ r)) =
          eulerDeriv (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ r)) := fun _ => AlgEquiv.symm_apply_apply _ _
      rw [map_mul, map_mul, hed z₁, hed z₂]
      exact reg_add (reg_mul (reg_sec U hx a₁) (reg_deriv (reg_sec U hx z₁)))
        (reg_mul (reg_sec U hx a₂) (reg_deriv (reg_sec U hx z₂)))
    | one i hc _ =>
      dsimp only at hgen
      rw [hgen, map_add, map_smul, map_smul, map_add, pairEuler_ratDiff, pairEuler_ratDiff,
        smul_eq_mul, smul_eq_mul, mul_assoc]
      change reg (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₁ *
          ((toFF U ⟨⟨q0, hx⟩⟩ z₁)⁻¹ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₁))) +
        ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₂ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₂)))
      have hed : ffEquiv.symm (eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₂)) =
          eulerDeriv (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ z₂)) := AlgEquiv.symm_apply_apply _ _
      have hne : Nonempty U.carrier := ⟨⟨q0, hx⟩⟩
      have hm1 : ffEquiv.symm (toFF U hne a₁ * ((toFF U hne z₁)⁻¹ * eulerFF (toFF U hne z₁))) =
          ffEquiv.symm (toFF U hne a₁) *
            ffEquiv.symm ((toFF U hne z₁)⁻¹ * eulerFF (toFF U hne z₁)) := map_mul _ _ _
      have hm2 : ffEquiv.symm (toFF U hne a₂ * eulerFF (toFF U hne z₂)) =
          ffEquiv.symm (toFF U hne a₂) * ffEquiv.symm (eulerFF (toFF U hne z₂)) := map_mul _ _ _
      rw [hm1, hm2, hed]
      exact reg_add (reg_mul (reg_sec U hx a₁) (hlog U hx hU i z₁ hc))
        (reg_mul (reg_sec U hx a₂) (reg_deriv (reg_sec U hx z₂)))
    | two i j _ hc₁ hc₂ _ =>
      dsimp only at hgen
      rw [hgen, map_add, map_smul, map_smul, map_add, pairEuler_ratDiff, pairEuler_ratDiff,
        smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
      change reg (ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₁ *
          ((toFF U ⟨⟨q0, hx⟩⟩ z₁)⁻¹ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₁))) +
        ffEquiv.symm (toFF U ⟨⟨q0, hx⟩⟩ a₂ *
          ((toFF U ⟨⟨q0, hx⟩⟩ z₂)⁻¹ * eulerFF (toFF U ⟨⟨q0, hx⟩⟩ z₂))))
      have hne : Nonempty U.carrier := ⟨⟨q0, hx⟩⟩
      have hm1 : ffEquiv.symm (toFF U hne a₁ * ((toFF U hne z₁)⁻¹ * eulerFF (toFF U hne z₁))) =
          ffEquiv.symm (toFF U hne a₁) *
            ffEquiv.symm ((toFF U hne z₁)⁻¹ * eulerFF (toFF U hne z₁)) := map_mul _ _ _
      have hm2 : ffEquiv.symm (toFF U hne a₂ * ((toFF U hne z₂)⁻¹ * eulerFF (toFF U hne z₂))) =
          ffEquiv.symm (toFF U hne a₂) *
            ffEquiv.symm ((toFF U hne z₂)⁻¹ * eulerFF (toFF U hne z₂)) := map_mul _ _ _
      rw [hm1, hm2]
      exact reg_add (reg_mul (reg_sec U hx a₁) (hlog U hx hU i z₁ hc₁))
        (reg_mul (reg_sec U hx a₂) (hlog U hx hU j z₂ hc₂))
  · rw [map_zero, map_zero]; exact reg_zero

end Mo39590

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite OMA.S_mo_39590 Mo39590 in
/-- Disproof of MathOverflow 39590: on the Hirzebruch surface `X = 𝔽₁ = 𝔸²_ℂ ∪ (F_∞ + S)` with
big and nef Cartier divisor `C = S`, `H¹(X, Ω¹_X(log B) ⊗ 𝒪_X(-C))` is non-trivial. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39590.main) := by
  intro hmain
  let _ : Algebra ℂ F1.functionField := functionFieldAlgebra F1 πF1
  let ℱ := twistedLogOneFormSheaf F1 πF1 f1Boundary f1Divisor
  have hsub : Subsingleton (CategoryTheory.Sheaf.H ℱ 1) :=
    hmain F1 πF1 f1_smooth_proj f1Boundary f1_complement f1Divisor f1_big f1_nef
  obtain ⟨η₀, η₁, hsplit⟩ :=
    mayer_vietoris_split ℱ hsub covV0 covV1 covV_sup omegaCocycle
  have hform : η₀.val ⟨covV0_nonempty⟩ - η₁.val ⟨covV1_nonempty⟩ = omegaRaw :=
    congrFun (congrArg Subtype.val hsplit) ⟨covV01_nonempty⟩
  let g₀ : K2 := ffEquiv.symm (pairEuler (η₀.val ⟨covV0_nonempty⟩))
  have hg₁ : ffEquiv.symm (pairEuler (η₁.val ⟨covV1_nonempty⟩)) = g₀ - 1 := by
    have hp := congrArg (fun τ => ffEquiv.symm (pairEuler τ)) hform
    rw [map_sub, map_sub, pairEuler_omegaRaw] at hp
    change g₀ - ffEquiv.symm (pairEuler (η₁.val ⟨covV1_nonempty⟩)) = 1 at hp
    linear_combination -hp
  have hreg : ∀ c : ℂ, ∃ A B : Poly2, evalAt c B ≠ 0 ∧ g₀ = toK2 A / toK2 B := by
    intro c
    let pt := chartPoint 0 (Fin.cases c (fun _ => (0 : ℂ)))
    have hmem : ((divF 2).inv : F1.functionField) • η₀.val ⟨covV0_nonempty⟩ ∈
        logOneFormStalk f1Boundary pt :=
      η₀.property covV0_nonempty pt (Or.inl (chartPoint_mem 0 _)) (2 : Fin 3) (Or.inl
        (chartPoint_mem 0 _))
    change (1 : F1.functionField) • η₀.val ⟨covV0_nonempty⟩ ∈ _ at hmem
    rw [one_smul] at hmem
    obtain ⟨A, B, hB, hAB⟩ := stalk_pairEuler_U0 c hmem
    exact ⟨MvPolynomial.X 0 * A, B, hB, hAB⟩
  have hzero : ∃ A₀ B₀ : Poly2, evalAt 0 B₀ ≠ 0 ∧
      g₀ = toK2 (MvPolynomial.X 0 * A₀) / toK2 B₀ := by
    let pt := chartPoint 0 (Fin.cases (0 : ℂ) (fun _ => (0 : ℂ)))
    have hmem : ((divF 2).inv : F1.functionField) • η₀.val ⟨covV0_nonempty⟩ ∈
        logOneFormStalk f1Boundary pt :=
      η₀.property covV0_nonempty pt (Or.inl (chartPoint_mem 0 _)) (2 : Fin 3) (Or.inl
        (chartPoint_mem 0 _))
    change (1 : F1.functionField) • η₀.val ⟨covV0_nonempty⟩ ∈ _ at hmem
    rw [one_smul] at hmem
    exact stalk_pairEuler_U0 0 hmem
  have hinf : ∃ A₁ B₁ : Poly2, evalAt 0 B₁ ≠ 0 ∧
      g₀ - 1 = utToK (MvPolynomial.X 0 * A₁) / utToK B₁ := by
    let q0 := chartPoint 2 0
    have hmem : ((divF 0).inv : F1.functionField) • η₁.val ⟨covV1_nonempty⟩ ∈
        logOneFormStalk f1Boundary q0 :=
      η₁.property covV1_nonempty q0 (Or.inl (chartPoint_mem 2 0)) (0 : Fin 3) (chartPoint_mem 2 0)
    obtain ⟨A₁, B₁, hB₁, hAB₁⟩ := stalk_pairEuler_U2 hmem
    refine ⟨A₁, B₁, hB₁, ?_⟩
    have hlhs : ffEquiv.symm (pairEuler
        (((divF 0).inv : F1.functionField) • η₁.val ⟨covV1_nonempty⟩)) = xK * (g₀ - 1) := by
      rw [map_smul, smul_eq_mul, map_mul, hg₁]
      congr 1
      change ffEquiv.symm (ffEquiv xK⁻¹)⁻¹ = xK
      rw [← map_inv₀, AlgEquiv.symm_apply_apply, inv_inv]
    rw [hlhs] at hAB₁
    have hu : utToK (MvPolynomial.X 0) = xK⁻¹ := by simp [utToK]
    rw [map_mul, hu, mul_div_assoc, ← hAB₁, ← mul_assoc, inv_mul_cancel₀ xK_ne_zero, one_mul]
  exact no_rational_euler_split g₀ hreg hzero hinf
