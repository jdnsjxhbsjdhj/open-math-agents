import OMAReductions.R_mo_289562_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H4_R1_H1

private lemma subsingleton_ext_of_projDim_le {R : Type} [Ring R]
    {M : ModuleCat.{0} R} {n : ℕ} (h : projDim R M ≤ (n : ℕ∞))
    (N : ModuleCat.{0} R) {k : ℕ} (hk : n < k) :
    letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    Subsingleton (Ext.{0} M N k) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  by_contra hns
  have hnt : Nontrivial (Ext.{0} M N k) := not_subsingleton_iff_nontrivial.mp hns
  have hle : (k : ℕ∞) ≤ projDim R M :=
    le_iSup_of_le N (le_iSup_of_le k (le_iSup_of_le hnt le_rfl))
  exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr hk)

private lemma shortExact_submodule (R : Type) [Ring R] (I : Submodule R R) :
    (ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype I)
    (Submodule.mkQ_surjective I)
  change Function.Exact I.subtype I.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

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

end OMA.P_mo_289562_R1_H4_R1_H1

open OMA.P_mo_289562_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1.H1 := by
  intro R _ n hcyc
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
    omega
  have hsub : letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} M N k) :=
    subsingleton_ext_of_cyclic R n N
      (fun I j hj => subsingleton_ext_of_projDim_le (hcyc I) N hj) M k hnk
  exact false_of_nontrivial_of_subsingleton (Ext.{0} M N k)
