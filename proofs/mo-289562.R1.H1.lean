import OMAReductions.R_mo_289562_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

private lemma hasProjDimLT_of_leftGlobalDim_le {R : Type} [Ring R] {n : ℕ}
    (hgd : leftGlobalDim R ≤ n) (M : ModuleCat.{0} R) : HasProjectiveDimensionLT M (n + 1) := by
  let _ := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  exact .mk fun k hk N e => of_not_not fun he => not_lt_of_ge ((le_iSup_of_le M (le_iSup_of_le N
    (le_iSup_of_le k (le_iSup_of_le (nontrivial_of_ne e 0 he) le_rfl))) :
      (k : ℕ∞) ≤ leftGlobalDim R).trans hgd) (Nat.cast_lt.mpr hk)

private lemma shortExact_submodule (R : Type) [Ring R] (I : Submodule R R) :
    (ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype I)
    (Submodule.mkQ_surjective I)
  change Function.Exact I.subtype I.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma exists_isCompl_of_leftGlobalDim_le_zero (R : Type) [Ring R]
    (hgd : leftGlobalDim R ≤ (0 : ℕ)) (I : Submodule R R) :
    ∃ J : Submodule R R, IsCompl I J := by
  have : Module.Projective R (R ⧸ I) := (IsProjective.iff_projective _).mpr
    (projective_iff_hasProjectiveDimensionLT_one.mpr (hasProjDimLT_of_leftGlobalDim_le hgd _))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
  have hsec_comp : ∀ x : R ⧸ I, I.mkQ (f x) = x := LinearMap.congr_fun hf
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro r ⟨hrI, ⟨y, rfl⟩⟩
    have hy : y = 0 := by
      rw [← hsec_comp y]
      exact (Submodule.Quotient.mk_eq_zero I).mpr hrI
    simp [hy]
  · rw [codisjoint_iff, eq_top_iff]
    intro r _
    rw [← sub_add_cancel r (f (I.mkQ r))]
    exact Submodule.add_mem_sup ((Submodule.Quotient.mk_eq_zero I).mp (by
      change I.mkQ (r - f (I.mkQ r)) = 0
      rw [map_sub, hsec_comp, sub_self])) ⟨_, rfl⟩

private lemma projective_submodule_of_leftGlobalDim_le_one (R : Type) [Ring R]
    (hgd : leftGlobalDim R ≤ (1 : ℕ)) (I : Submodule R R) :
    Module.Projective R I :=
  (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr
    ((shortExact_submodule R I).hasProjectiveDimensionLT_X₁ 1
      (projective_iff_hasProjectiveDimensionLT_one.mp
        (ModuleCat.of R R).projective_of_categoryTheory_projective)
      (hasProjDimLT_of_leftGlobalDim_le hgd _)))

private lemma eventually_essential_of_antitone (R : Type) [Ring R] [IsNoetherianRing R]
    (a : ℕ → Submodule R R) (ha : ∀ i, a (i + 1) ≤ a i) :
    ∃ N, ∀ i, N ≤ i → ∀ c : Submodule R R, c ≤ a i → c ⊓ a (i + 1) = ⊥ → c = ⊥ := by
  obtain ⟨d, ⟨N, hN⟩, hd⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {d : Submodule R R | ∃ i, d ⊓ a i = ⊥} ⟨⊥, 0, bot_inf_eq _⟩
  refine ⟨N, fun i hi c hc hci => ?_⟩
  have hdi : d ⊓ a i = ⊥ := eq_bot_mono (inf_le_inf_left d (antitone_nat_of_succ_le ha hi)) hN
  refine eq_bot_mono (le_inf (not_not.mp fun h => hd _ ⟨i + 1, ?_⟩ (right_lt_sup.mpr h)) hc) hdi
  rw [← inf_of_le_right (ha i), ← inf_assoc, sup_inf_assoc_of_le _ hc, hdi, sup_bot_eq, hci]

private lemma exists_dual_basis_of_fg_projective {R : Type} [Ring R] (P : Submodule R R)
    [IsNoetherianRing R] [Module.Projective R P] :
    ∃ (n : ℕ) (v : Fin n → P) (φ : Fin n → (P →ₗ[R] R)),
      ∀ x : P, (∑ j, φ j x • v j) = x := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R P
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact ⟨n, fun j => p fun k => if j = k then 1 else 0, fun j => (LinearMap.proj j).comp i,
    fun x => (p.pi_apply_eq_sum_univ (i x)).symm.trans (LinearMap.congr_fun hi x)⟩

private lemma isNoetherian_dual_of_fg_projective (R : Type) [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (P : Submodule R R) [Module.Projective R P] :
    IsNoetherian Rᵐᵒᵖ (P →ₗ[R] R) := by
  obtain ⟨n, v, φ, hφ⟩ := exists_dual_basis_of_fg_projective P
  refine isNoetherian_of_surjective (Fintype.linearCombination Rᵐᵒᵖ φ) (LinearMap.range_eq_top.mpr
    fun f => ⟨fun j => MulOpposite.op (f (v j)), LinearMap.ext fun x => ?_⟩)
  rw [Fintype.linearCombination_apply, ← congrArg f (hφ x), map_sum]
  simp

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
  have := hproj I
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
    have hfz : f (s y) = 0 := hfK ⟨_, hzK⟩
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
    {K L : Submodule R R}
    (hess : ∀ c : Submodule R R, c ≤ L → c ⊓ K = ⊥ → c = ⊥) :
    HasKrullDevLe 0 {x : Submodule R R | K ≤ x ∧ x ≤ L} := by
  intro b hb_mem hb_anti
  have := hproj K
  have := isNoetherian_dual_of_fg_projective R K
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
  have hsurj : Function.Surjective (dualRes (hb_anti k)) := fun g => by
    obtain ⟨f, hf⟩ : dualRes (hb_mem (k + 1)).1 g ∈ M k := hMk ▸ ⟨g, rfl⟩
    exact ⟨f, dualRes_injective_of_essential hproj (hb_mem (k + 1)).1 (hb_mem (k + 1)).2 hess hf⟩
  have := hproj (b (k + 1))
  obtain ⟨m, v, ψ, hψ⟩ := exists_dual_basis_of_fg_projective (b (k + 1))
  choose Ψ hΨ using fun j => hsurj (ψ j)
  let ι : b (k + 1) →ₗ[R] b k := Submodule.inclusion (hb_anti k)
  let q' := Fintype.linearCombination R v ∘ₗ LinearMap.pi Ψ
  let q := ι ∘ₗ q'
  have hq_mem : ∀ x : b k, (q x : R) ∈ b (k + 1) := fun x => (q' x).2
  have hq_id : ∀ y : b (k + 1), q (ι y) = ι y := fun y => by
    change ι (∑ j, Ψ j (ι y) • v j) = ι y
    have h1 : ∀ j, Ψ j (ι y) = ψ j y := fun j => LinearMap.congr_fun (hΨ j) y
    simp_rw [h1, hψ y]
  let C : Submodule R R := Submodule.map (b k).subtype (LinearMap.ker q)
  have hCL : C ≤ L := by
    rintro z ⟨x, _, rfl⟩
    exact (hb_mem k).2 x.2
  have hCK : C ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨x, hxker, rfl⟩, hzK⟩
    exact congrArg Subtype.val ((hq_id ⟨_, (hb_mem (k + 1)).1 hzK⟩ : q x = x).symm.trans hxker)
  have hCbot : C = ⊥ := hess C hCL hCK
  intro r hr
  let x : b k := ⟨r, hr⟩
  have hqq : q (q x) = q x := hq_id (q' x)
  have hmemC : ((x - q x : b k) : R) ∈ C :=
    ⟨x - q x, LinearMap.mem_ker.mpr (by rw [map_sub, hqq, sub_self]), rfl⟩
  rw [hCbot] at hmemC
  rw [show r = (q x : R) from sub_eq_zero.mp hmemC]
  exact hq_mem x

end OMA.P_mo_289562_R1_H1

open OMA.P_mo_289562_R1_H1 in
theorem OMA.solution : OMA.R_mo_289562_R1.H1 := by
  intro R _ _ _ n hn hgd
  match n with
  | 0 =>
    intro a _ ha
    obtain ⟨N, hN⟩ := eventually_essential_of_antitone R a ha
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨c, hc⟩ := exists_isCompl_of_leftGlobalDim_le_zero R hgd (a (i + 1))
    exact eq_of_le_of_inf_le_of_le_sup (ha i)
      ((hN i hi (a i ⊓ c) inf_le_left (hc.disjoint.symm.mono_left inf_le_right).eq_bot).trans_le
        bot_le) (le_top.trans hc.sup_eq_top.ge)
  | 1 =>
    intro a _ ha
    obtain ⟨N, hN⟩ := eventually_essential_of_antitone R a ha
    exact ⟨N, fun i hi => by
      simpa using hasKrullDevLe_zero_interval_of_essential R
        (projective_submodule_of_leftGlobalDim_le_one R hgd) (hN i hi)⟩
  | _ + 2 => omega
