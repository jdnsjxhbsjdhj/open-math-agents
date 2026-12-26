import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H2`:
over a left and right Noetherian domain `R` of left Krull dimension at most `1`,
if `1 ≤ n` and every simple left `R`-module has projective dimension at most `n`,
then `leftGlobalDim R < ⊤` (in fact `leftGlobalDim R ≤ n`).
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((h k hlt a).trans (h k hlt b).symm)

private lemma shortExact_submodule (R : Type) [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype N)
    (Submodule.mkQ_surjective N)
  change Function.Exact N.subtype N.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma hasProjectiveDimensionLE_of_isFiniteLength {R : Type} [Ring R] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    {M : Type} [AddCommGroup M] [Module R M] (hfl : IsFiniteLength R M) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction hfl with
  | @of_subsingleton M _ _ _ =>
    have : CategoryTheory.Projective (ModuleCat.of R M) :=
      ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R M) 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hS : (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact :=
      shortExact_submodule R N
    have hQ : HasProjectiveDimensionLE (ModuleCat.of R (M ⧸ N)) n :=
      (projDim_le_iff (ModuleCat.of R (M ⧸ N)) n).mp (hsimp (M ⧸ N))
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) ih hQ

private lemma isArtinian_quotient_of_domain_krull1 {R : Type} [Ring R] [IsDomain R]
    (hkrull : HasKrullDevLe 1 (Set.univ : Set (Submodule R R)))
    (I : Submodule R R) (hI : I ≠ ⊥) :
    IsArtinian R (R ⧸ I) := by
  rw [isArtinian_iff]
  have hne : ∃ c ∈ I, c ≠ (0 : R) := by
    by_contra h
    push Not at h
    apply hI
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
  obtain ⟨c, hcI, hc0⟩ := hne
  let a : ℕ → Submodule R R := fun i => Submodule.span R ({c ^ i} : Set R)
  have ha_anti : ∀ i, a (i + 1) ≤ a i := by
    intro i
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hkrull a (fun _ => Set.mem_univ _) ha_anti
  have hN0 : HasKrullDevLe 0 {x ∈ (Set.univ : Set (Submodule R R)) | a (N + 1) ≤ x ∧ x ≤ a N} :=
    hN N le_rfl
  let mulR : R →ₗ[R] R :=
    { toFun := fun x => x * c ^ N
      map_add' := fun x y => add_mul x y (c ^ N)
      map_smul' := fun r x => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  have hmulR_inj : Function.Injective mulR := by
    intro x y hxy
    exact mul_right_cancel₀ (pow_ne_zero N hc0) hxy
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  let b : ℕ → Submodule R R := fun i => Submodule.comap I.mkQ (f i)
  have hb_strict : ∀ i, b (i + 1) < b i := by
    intro i
    have hlt : f (i + 1) < f i := f.map_rel_iff.mpr (Nat.lt_succ_self i)
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
    intro heq
    have hmap : Submodule.map I.mkQ (b (i + 1)) = Submodule.map I.mkQ (b i) := congrArg _ heq
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective I),
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective I)] at hmap
    exact hlt.ne hmap
  let d : ℕ → Submodule R R := fun i => Submodule.map mulR (b i)
  have hd_mem : ∀ i, d i ∈ {x ∈ (Set.univ : Set (Submodule R R)) | a (N + 1) ≤ x ∧ x ≤ a N} := by
    intro i
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      refine ⟨c, ?_, ?_⟩
      · change I.mkQ c ∈ f i
        have h0 : I.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hcI
        rw [h0]
        exact (f i).zero_mem
      · change c * c ^ N = c ^ (N + 1)
        rw [pow_succ']
    · rintro y ⟨x, _, rfl⟩
      change x * c ^ N ∈ Submodule.span R ({c ^ N} : Set R)
      exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
  have hd_anti : ∀ i, d (i + 1) ≤ d i := fun i => Submodule.map_mono (hb_strict i).le
  obtain ⟨M, hM⟩ := hN0 d hd_mem hd_anti
  have heq : d (M + 1) = d M := hM M le_rfl
  have hb_eq : b (M + 1) = b M := Submodule.map_injective_of_injective hmulR_inj heq
  exact (hb_strict M).ne hb_eq

private lemma injective_of_cyclic_ext1 (R : Type) [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R,
      letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N 1)) :
    CategoryTheory.Injective N := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hBaer : Module.Baer R N := by
    intro I g
    let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)
    have hS : S.ShortExact := shortExact_submodule R I
    have hsub1 : Subsingleton (Ext.{0} S.X₃ N 1) := h I
    let x₁ : Ext.{0} S.X₁ N 0 := Ext.mk₀ (ModuleCat.ofHom g)
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N x₁ (add_zero 1) hx₁
    let g' : R →ₗ[R] N := (Ext.homEquiv₀ x₂).hom
    refine ⟨g', fun r hr => ?_⟩
    have hcomp : S.f ≫ Ext.homEquiv₀ x₂ = ModuleCat.ofHom g := by
      apply Ext.homEquiv₀.symm.injective
      have h1 : Ext.homEquiv₀.symm (S.f ≫ Ext.homEquiv₀ x₂) =
          (Ext.mk₀ S.f).comp (Ext.mk₀ (Ext.homEquiv₀ x₂)) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]; rfl
      rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
      rfl
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) ⟨r, hr⟩
  have : Module.Injective R N := hBaer.injective
  exact Module.injective_object_of_injective_module R N

private lemma subsingleton_ext_of_cyclic (R : Type) [Ring R] :
    ∀ (n : ℕ) (N : ModuleCat.{0} R),
      (∀ (I : Submodule R R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N k)) →
      ∀ (M : ModuleCat.{0} R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} M N k) := by
  intro n
  induction n with
  | zero =>
    intro N hN M k hk
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    have : CategoryTheory.Injective N := injective_of_cyclic_ext1 R N (fun I => hN I 1 Nat.zero_lt_one)
    cases k with
    | zero => omega
    | succ m => exact Ext.subsingleton_of_injective M N m
  | succ n ih =>
    intro N hN
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    obtain ⟨pres⟩ := EnoughInjectives.presentation N
    let E : ModuleCat.{0} R := pres.J
    have : CategoryTheory.Injective E := pres.injective
    let f : N ⟶ E := pres.f
    have : Mono f := pres.mono
    have injf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp ‹_›
    let S : ShortComplex (ModuleCat.{0} R) :=
      ModuleCat.shortComplexOfCompEqZero _ _ f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have exactS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      f.hom.exact_map_mkQ_range injf (Submodule.mkQ_surjective _)
    have hC_cyclic : ∀ (I : Submodule R R) (k : ℕ), n < k →
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₃ k) := by
      intro I k hk
      refine subsingleton_of_forall_eq 0 fun x₃ => ?_
      have hsubN : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₁ (k + 1)) :=
        hN I (k + 1) (Nat.succ_lt_succ hk)
      have hx₃ : x₃.comp exactS.extClass rfl = 0 := Subsingleton.elim _ 0
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) exactS x₃ rfl hx₃
      cases k with
      | zero => omega
      | succ m =>
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
        rw [← hx₂, hx₂0, Ext.zero_comp]
    have hC_all := ih S.X₃ hC_cyclic
    intro M k hk
    cases k with
    | zero => omega
    | succ k₀ =>
      have hk₀ : n < k₀ := Nat.lt_of_succ_lt_succ hk
      refine subsingleton_of_forall_eq 0 fun x₁ => ?_
      have hx₁ : x₁.comp (Ext.mk₀ S.f) (add_zero (k₀ + 1)) = 0 := Ext.eq_zero_of_injective _
      obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ M exactS x₁ hx₁ rfl
      have hsubC : Subsingleton (Ext.{0} M S.X₃ k₀) := hC_all M k₀ hk₀
      have hx₃0 : x₃ = 0 := Subsingleton.elim x₃ 0
      rw [← hx₃, hx₃0, Ext.zero_comp]

private lemma leftGlobalDim_le_of_cyclic {R : Type} [Ring R] (n : ℕ)
    (hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) :
    leftGlobalDim R ≤ (n : ℕ∞) := by
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    by_contra hle
    exact hlt (Nat.cast_le.mpr (Nat.le_of_not_lt hle))
  have hsub := subsingleton_ext_of_cyclic R n N
    (fun I j hj => by
      have := hcyc I
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj N)
    M k hnk
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

theorem h2_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro R _ _ _ n _ hdom hkrull hsimp
  have : IsDomain R := hdom
  have hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    intro I
    by_cases hI : I = ⊥
    · have e : (R ⧸ I) ≃ₗ[R] R := Submodule.quotEquivOfEqBot I hI
      have : Module.Projective R (R ⧸ I) := Module.Projective.of_equiv e.symm
      have : CategoryTheory.Projective (ModuleCat.of R (R ⧸ I)) :=
        ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (R ⧸ I))
      exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R (R ⧸ I)) 1 (n + 1)
        (Nat.succ_le_succ (Nat.zero_le n))
    · have : IsArtinian R (R ⧸ I) := isArtinian_quotient_of_domain_krull1 hkrull I hI
      have hfl : IsFiniteLength R (R ⧸ I) :=
        isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
      exact hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl
  exact lt_of_le_of_lt (leftGlobalDim_le_of_cyclic n hcyc) (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H2.h2_proof
