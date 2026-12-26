import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H1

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

private lemma exists_section_of_subsingleton_ext1 {R : Type} [Ring R]
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (h0 : letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
          Subsingleton (Ext.{0} S.X₃ S.X₁ 1)) :
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hx₃ : (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) = 0 :=
    Subsingleton.elim _ 0
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) hx₃
  refine ⟨Ext.homEquiv₀ x₂, ?_⟩
  apply Ext.homEquiv₀.symm.injective
  have h1 : Ext.homEquiv₀.symm (Ext.homEquiv₀ x₂ ≫ S.g) =
      (Ext.mk₀ (Ext.homEquiv₀ x₂)).comp (Ext.mk₀ S.g) (add_zero 0) := by
    rw [Ext.mk₀_comp_mk₀]; rfl
  rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
  rfl

private lemma shortExact_submodule (R : Type) [Ring R] (I : Submodule R R) :
    (ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype I)
    (Submodule.mkQ_surjective I)
  change Function.Exact I.subtype I.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma projective_of_subsingleton_ext1 {R : Type} [Ring R] (M : ModuleCat.{0} R)
    (h : ∀ N : ModuleCat.{0} R,
      letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} M N 1)) :
    Module.Projective R M := by
  let S := M.projectiveShortComplex
  have hS : S.ShortExact := M.shortExact_projectiveShortComplex
  obtain ⟨sec, hsec⟩ := exists_section_of_subsingleton_ext1 hS (h S.X₁)
  exact Module.Projective.of_split sec.hom S.g.hom (ModuleCat.hom_ext_iff.mp hsec)

private lemma projective_submodule_of_leftGlobalDim_le_one (R : Type) [Ring R]
    (hgd : leftGlobalDim R ≤ (1 : ℕ∞)) (I : Submodule R R) :
    Module.Projective R I := by
  apply projective_of_subsingleton_ext1 (ModuleCat.of R I)
  intro Y
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)
  have hS : S.ShortExact := shortExact_submodule R I
  have hpd : projDim R S.X₃ ≤ (1 : ℕ∞) := (le_iSup (projDim R) S.X₃).trans hgd
  have hsub2 : Subsingleton (Ext.{0} S.X₃ Y 2) :=
    subsingleton_ext_of_projDim_le hpd Y (by omega)
  have hx₁ : hS.extClass.comp x₁ (by rfl : 1 + 1 = 2) = 0 := Subsingleton.elim _ 0
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (by rfl : 1 + 1 = 2) hx₁
  have hProjR : Projective S.X₂ := (ModuleCat.of R R).projective_of_categoryTheory_projective
  have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
  rw [← hx₂, hx₂0, Ext.comp_zero]
  rfl

private lemma eventually_essential_of_antitone (R : Type) [Ring R] [IsNoetherianRing R]
    (a : ℕ → Submodule R R) (ha : ∀ i, a (i + 1) ≤ a i) :
    ∃ N, ∀ i, N ≤ i → ∀ c : Submodule R R, c ≤ a i → c ⊓ a (i + 1) = ⊥ → c = ⊥ := by
  have ha_anti : Antitone a := antitone_nat_of_succ_le ha
  by_contra h
  push Not at h
  have step : ∀ n : ℕ, ∃ p : ℕ × Submodule R R,
      n ≤ p.1 ∧ p.2 ≤ a p.1 ∧ p.2 ⊓ a (p.1 + 1) = ⊥ ∧ p.2 ≠ ⊥ := fun n => by
    obtain ⟨i, hi, c, hca, hci, hc0⟩ := h n
    exact ⟨⟨i, c⟩, hi, hca, hci, hc0⟩
  choose f hf_ge hf_le hf_inf hf_ne using step
  let g : ℕ → ℕ × Submodule R R := Nat.rec (f 0) (fun _ p => f (p.1 + 1))
  let idx : ℕ → ℕ := fun k => (g k).1
  let c : ℕ → Submodule R R := fun k => (g k).2
  have hidx_step : ∀ k, idx k + 1 ≤ idx (k + 1) := fun k => hf_ge ((g k).1 + 1)
  have hc_le : ∀ k, c k ≤ a (idx k) := fun k => by
    cases k with
    | zero => exact hf_le 0
    | succ k => exact hf_le ((g k).1 + 1)
  have hc_inf : ∀ k, c k ⊓ a (idx k + 1) = ⊥ := fun k => by
    cases k with
    | zero => exact hf_inf 0
    | succ k => exact hf_inf ((g k).1 + 1)
  have hc_ne : ∀ k, c k ≠ ⊥ := fun k => by
    cases k with
    | zero => exact hf_ne 0
    | succ k => exact hf_ne ((g k).1 + 1)
  let d : ℕ → Submodule R R := Nat.rec ⊥ (fun k dk => dk ⊔ c k)
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun k => le_sup_left
  have hd_disj : ∀ k, d k ⊓ a (idx k) = ⊥ := by
    intro k
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [eq_bot_iff]
      rintro x ⟨hx_d, hx_a⟩
      rcases Submodule.mem_sup.mp hx_d with ⟨u, hu, v, hv, rfl⟩
      have ha_step : a (idx (k + 1)) ≤ a (idx k + 1) := ha_anti (hidx_step k)
      have ha_step' : a (idx (k + 1)) ≤ a (idx k) := ha_step.trans (ha (idx k))
      have hu_a : u ∈ a (idx k) := by
        have hv_a : v ∈ a (idx k) := hc_le k hv
        have hxa : u + v ∈ a (idx k) := ha_step' hx_a
        simpa using (a (idx k)).sub_mem hxa hv_a
      have hu0 : u = 0 := by
        have : u ∈ d k ⊓ a (idx k) := ⟨hu, hu_a⟩
        rw [ih] at this
        exact this
      subst hu0
      simp only [zero_add] at hx_a ⊢
      have : v ∈ c k ⊓ a (idx k + 1) := ⟨hv, ha_step hx_a⟩
      rw [hc_inf k] at this
      exact this
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨d, hd_mono⟩
  have hdN : d (N + 1) = d N := (hN (N + 1) (Nat.le_succ N)).symm.trans (hN N le_rfl)
  have hcN_le : c N ≤ d N := hdN ▸ (le_sup_right : c N ≤ d N ⊔ c N)
  have hcN_bot : c N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ d N ⊓ a (idx N) := ⟨hcN_le hx, hc_le N hx⟩
    rw [hd_disj N] at this
    exact this
  exact hc_ne N hcN_bot

private lemma exists_dual_basis_of_fg_projective {R : Type} [Ring R] (P : Submodule R R)
    [IsNoetherianRing R] [Module.Projective R P] :
    ∃ (n : ℕ) (v : Fin n → P) (φ : Fin n → (P →ₗ[R] R)),
      ∀ x : P, (∑ j, φ j x • v j) = x := by
  have hfg : P.FG := IsNoetherian.noetherian P
  have hfin : Module.Finite R P := Module.Finite.iff_fg.mpr hfg
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := P)
  let p : (Fin n → R) →ₗ[R] P :=
    { toFun := fun f => ∑ j, f j • v j
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul] }
  have hp_surj : Function.Surjective p := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨f, rfl⟩ := hx
    exact ⟨f, rfl⟩
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp_surj
  refine ⟨n, v, fun j => (LinearMap.proj j).comp i, fun x => ?_⟩
  have hx := LinearMap.congr_fun hi x
  simpa [p] using hx

private lemma isNoetherian_dual_of_fg_projective (R : Type) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (P : Submodule R R) [Module.Projective R P] :
    IsNoetherian Rᵐᵒᵖ (P →ₗ[R] R) := by
  obtain ⟨n, v, φ, hφ⟩ := exists_dual_basis_of_fg_projective P
  let Ψ : (Fin n → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (P →ₗ[R] R) :=
    { toFun := fun w =>
        { toFun := fun x => ∑ j, φ j x * (w j).unop
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r x => by simp [Finset.mul_sum, mul_assoc] }
      map_add' := fun w₁ w₂ => by
        ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext x
        change (∑ j, φ j x * (r * w j).unop) = (∑ j, φ j x * (w j).unop) * r.unop
        simp [MulOpposite.unop_mul, Finset.sum_mul, mul_assoc] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro f
    refine ⟨fun j => MulOpposite.op (f (v j)), ?_⟩
    ext x
    change (∑ j, φ j x * f (v j)) = f x
    calc
      (∑ j, φ j x * f (v j)) = ∑ j, f (φ j x • v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
      _ = f (∑ j, φ j x • v j) := (map_sum f _ _).symm
      _ = f x := by rw [hφ x]
  exact isNoetherian_of_surjective Ψ (LinearMap.range_eq_top.mpr hΨ_surj)

private def dualRes {R : Type} [Ring R] {A B : Submodule R R} (hAB : A ≤ B) :
    (B →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (A →ₗ[R] R) where
  toFun f := f.comp (Submodule.inclusion hAB)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma dualRes_injective_of_essential {R : Type} [Ring R]
    (hproj : ∀ I : Submodule R R, Module.Projective R I)
    {K B L : Submodule R R} (hKB : K ≤ B) (hBL : B ≤ L)
    (hess : ∀ c : Submodule R R, c ≤ L → c ⊓ K = ⊥ → c = ⊥) :
    Function.Injective (dualRes hKB) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  have hfK : ∀ x : K, f (Submodule.inclusion hKB x) = 0 := fun x =>
    LinearMap.congr_fun hf x
  let I : Submodule R R := LinearMap.range f
  have : Module.Projective R I := hproj I
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  let C : Submodule R R := Submodule.map B.subtype (LinearMap.range s)
  have hCL : C ≤ L := by
    rintro z ⟨b, _, rfl⟩
    exact hBL b.2
  have hCK : C ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨b, ⟨y, rfl⟩, rfl⟩, hzK⟩
    have hfy : f (s y) = (y : R) := congrArg Subtype.val (LinearMap.congr_fun hs y)
    have hfz : f (s y) = 0 := by
      have hseq : s y = Submodule.inclusion hKB ⟨(s y : R), hzK⟩ := by ext; rfl
      rw [hseq]
      exact hfK ⟨(s y : R), hzK⟩
    have hy0 : y = 0 := Subtype.ext (hfy.symm.trans hfz)
    simp [hy0]
  have hCbot : C = ⊥ := hess C hCL hCK
  ext b
  let y : I := f.rangeRestrict b
  have hsy_mem : (s y : R) ∈ C := ⟨s y, ⟨y, rfl⟩, rfl⟩
  rw [hCbot] at hsy_mem
  have hsy0 : s y = 0 := Subtype.ext hsy_mem
  have hy0 : y = 0 := by
    have := LinearMap.congr_fun hs y
    rw [LinearMap.comp_apply, LinearMap.id_apply, hsy0, map_zero] at this
    exact this.symm
  exact congrArg Subtype.val hy0

private lemma hasKrullDevLe_zero_interval_of_essential (R : Type) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hproj : ∀ I : Submodule R R, Module.Projective R I)
    {K L : Submodule R R} (hKL : K ≤ L)
    (hess : ∀ c : Submodule R R, c ≤ L → c ⊓ K = ⊥ → c = ⊥) :
    HasKrullDevLe 0 {x : Submodule R R | K ≤ x ∧ x ≤ L} := by
  intro b hb_mem hb_anti
  have : Module.Projective R K := hproj K
  have : IsNoetherian Rᵐᵒᵖ (K →ₗ[R] R) := isNoetherian_dual_of_fg_projective R K
  let M : ℕ → Submodule Rᵐᵒᵖ (K →ₗ[R] R) :=
    fun k => LinearMap.range (dualRes (hb_mem k).1)
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun k => by
    rintro _ ⟨f, rfl⟩
    refine ⟨dualRes (hb_anti k) f, ?_⟩
    ext x
    rfl
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨M, hM_mono⟩
  refine ⟨N, fun k hk => ?_⟩
  apply le_antisymm (hb_anti k)
  have hMk : M (k + 1) = M k := (hN (k + 1) (Nat.le_succ_of_le hk)).symm.trans (hN k hk)
  have hsurj : Function.Surjective (dualRes (hb_anti k)) := by
    intro g
    have hg : dualRes (hb_mem (k + 1)).1 g ∈ M k := hMk ▸ ⟨g, rfl⟩
    obtain ⟨f, hf⟩ := hg
    refine ⟨f, ?_⟩
    apply dualRes_injective_of_essential hproj (hb_mem (k + 1)).1 (hb_mem (k + 1)).2 hess
    exact hf
  have : Module.Projective R (b (k + 1)) := hproj (b (k + 1))
  obtain ⟨m, v, ψ, hψ⟩ := exists_dual_basis_of_fg_projective (b (k + 1))
  choose Ψ hΨ using fun j => hsurj (ψ j)
  let ι : b (k + 1) →ₗ[R] b k := Submodule.inclusion (hb_anti k)
  let q : b k →ₗ[R] b k :=
    { toFun := fun x => ∑ j, Ψ j x • ι (v j)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul] }
  have hq_mem : ∀ x : b k, (q x : R) ∈ b (k + 1) := fun x => by
    have hval : (q x : R) = ∑ j, Ψ j x • (v j : R) := by
      simp [q, ι]
    rw [hval]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (v j).2
  have hq_id : ∀ y : b (k + 1), q (ι y) = ι y := fun y => by
    change (∑ j, Ψ j (ι y) • ι (v j)) = ι y
    have h1 : ∀ j, Ψ j (ι y) = ψ j y := fun j => LinearMap.congr_fun (hΨ j) y
    simp_rw [h1, ← map_smul, ← map_sum, hψ y]
  let C : Submodule R R := Submodule.map (b k).subtype (LinearMap.ker q)
  have hCL : C ≤ L := by
    rintro z ⟨x, _, rfl⟩
    exact (hb_mem k).2 x.2
  have hCK : C ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨x, hxker, rfl⟩, hzK⟩
    have hx_mem : (x : R) ∈ b (k + 1) := (hb_mem (k + 1)).1 hzK
    let y : b (k + 1) := ⟨(x : R), hx_mem⟩
    have hxy : ι y = x := Subtype.ext rfl
    have hqx : q x = x := by rw [← hxy, hq_id y]
    have hx0 : x = 0 := hqx.symm.trans hxker
    exact congrArg Subtype.val hx0
  have hCbot : C = ⊥ := hess C hCL hCK
  intro r hr
  let x : b k := ⟨r, hr⟩
  let qx' : b (k + 1) := ⟨(q x : R), hq_mem x⟩
  have hqq : q (q x) = q x := by
    have h1 : ι qx' = q x := Subtype.ext rfl
    rw [← h1, hq_id qx']
  have hker : x - q x ∈ LinearMap.ker q := by
    change q (x - q x) = 0
    rw [map_sub, hqq, sub_self]
  have hmemC : ((x - q x : b k) : R) ∈ C := ⟨x - q x, hker, rfl⟩
  rw [hCbot] at hmemC
  have hsub0 : r - (q x : R) = 0 := hmemC
  have hreq : r = (q x : R) := sub_eq_zero.mp hsub0
  rw [hreq]
  exact hq_mem x

private lemma hasKrullDevLe_one_of_leftGlobalDim_le_one (R : Type) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hgd : leftGlobalDim R ≤ (1 : ℕ∞)) :
    HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) := by
  have hproj : ∀ I : Submodule R R, Module.Projective R I :=
    projective_submodule_of_leftGlobalDim_le_one R hgd
  intro a _ ha
  obtain ⟨N, hN⟩ := eventually_essential_of_antitone R a ha
  refine ⟨N, fun i hi => ?_⟩
  have h1 := hasKrullDevLe_zero_interval_of_essential R hproj (ha i) (hN i hi)
  simpa using h1

private lemma hasKrullDevLe_of_orderMap {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂] :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂} (f : L₁ → L₂),
      (∀ x ∈ S₁, f x ∈ S₂) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, f x ≤ f y ↔ x ≤ y) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => le_antisymm (hanti i) ?_⟩
      exact (hiff _ (ha i) _ (ha (i + 1))).mp (le_of_eq (hN i hi).symm)
  | k + 1, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => ?_⟩
      refine hasKrullDevLe_of_orderMap k f ?_ ?_ (hN i hi)
      · rintro x ⟨hxS, hlo, hhi⟩
        exact ⟨hmem x hxS,
          (hiff _ (ha (i + 1)) _ hxS).mpr hlo,
          (hiff _ hxS _ (ha i)).mpr hhi⟩
      · intro x hx y hy
        exact hiff x hx.1 y hy.1

private lemma hasKrullDevLe_succ {L : Type} [PartialOrder L] :
    ∀ {k : ℕ} {S : Set L}, HasKrullDevLe k S → HasKrullDevLe (k + 1) S
  | 0, _, hS => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS a ha hanti
      refine ⟨N, fun i hi b hb _ => ⟨0, fun j _ => ?_⟩⟩
      have heq : a (i + 1) = a i := hN i hi
      have hb1 : b (j + 1) = a i := le_antisymm (hb (j + 1)).2.2 (heq ▸ (hb (j + 1)).2.1)
      have hb0 : b j = a i := le_antisymm (hb j).2.2 (heq ▸ (hb j).2.1)
      exact hb1.trans hb0.symm
  | k + 1, _, hS => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS a ha hanti
      exact ⟨N, fun i hi => hasKrullDevLe_succ (hN i hi)⟩

private lemma hasKrullDevLe_of_le {L : Type} [PartialOrder L] {k₁ k₂ : ℕ} {S : Set L}
    (hle : k₁ ≤ k₂) (h : HasKrullDevLe k₁ S) : HasKrullDevLe k₂ S := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasKrullDevLe_succ ih

private lemma mul_pow_mem_of_regL {R : Type} [Ring R] (P : Submodule R R) (c : R)
    (hcregL : ∀ x : R, x * c ∈ P → x ∈ P) :
    ∀ (m : ℕ) (x : R), x * c ^ m ∈ P → x ∈ P
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
      apply mul_pow_mem_of_regL P c hcregL m x
      apply hcregL
      simpa [pow_succ, mul_assoc] using hx

private def mulRightMap {R : Type} [Ring R] (d : R) : R →ₗ[R] R where
  toFun r := r * d
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _

private lemma hasKrullDevLe_regular_drop {R : Type} [Ring R]
    (P : Submodule R R) (c : R) (hcregL : ∀ x : R, x * c ∈ P → x ∈ P)
    (k : ℕ) (hk : HasKrullDevLe (k + 1) (Set.univ : Set (Submodule R R))) :
    HasKrullDevLe k {I : Submodule R R | P ≤ I ∧ c ∈ I} := by
  let a : ℕ → Submodule R R := fun i => P ⊔ Submodule.span R {c ^ i}
  have ha_anti : ∀ i, a (i + 1) ≤ a i := fun i => by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_sup_right ?_
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hk a (fun _ => Set.mem_univ _) ha_anti
  have hInt := hN N le_rfl
  let f : Submodule R R → Submodule R R := fun I => P ⊔ I.map (mulRightMap (c ^ N))
  refine hasKrullDevLe_of_orderMap k f ?_ ?_ hInt
  · rintro I ⟨hPI, hcI⟩
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_sup_right ⟨c, hcI, ?_⟩
      change c * c ^ N = c ^ (N + 1)
      rw [← pow_succ']
    · refine sup_le le_sup_left ?_
      rintro _ ⟨r, _, rfl⟩
      refine Submodule.mem_sup_right ?_
      change r * c ^ N ∈ Submodule.span R {c ^ N}
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · rintro I ⟨hPI, _⟩ J ⟨hPJ, _⟩
    constructor
    · intro hle r hrI
      have hmem : r * c ^ N ∈ f J := hle (Submodule.mem_sup_right ⟨r, hrI, rfl⟩)
      rcases Submodule.mem_sup.mp hmem with ⟨p, hpP, _, ⟨s, hsJ, rfl⟩, heq⟩
      have hsub : (r - s) * c ^ N ∈ P := by
        have h1 : (r - s) * c ^ N = p := by
          rw [sub_mul, sub_eq_iff_eq_add]
          simpa [mulRightMap, add_comm] using heq.symm
        rw [h1]
        exact hpP
      have hrs : r - s ∈ P := mul_pow_mem_of_regL P c hcregL N (r - s) hsub
      have hrsJ : r - s ∈ J := hPJ hrs
      simpa using J.add_mem hrsJ hsJ
    · intro hIJ
      exact sup_le_sup_left (Submodule.map_mono hIJ) P

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H1

open OMA.P_mo_289562_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1.H1 := by
  intro R _ _ _ n hn hgd P _ _ _ c hcregL _
  have hk1 : HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) :=
    hasKrullDevLe_one_of_leftGlobalDim_le_one R hgd
  have h0 : HasKrullDevLe 0 {I : Submodule R R | P ≤ I ∧ c ∈ I} :=
    hasKrullDevLe_regular_drop P c hcregL 0 hk1
  exact hasKrullDevLe_of_le (Nat.zero_le (n - 1)) h0
