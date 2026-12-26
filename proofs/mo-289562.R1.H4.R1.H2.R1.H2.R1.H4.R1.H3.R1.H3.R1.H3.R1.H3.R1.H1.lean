import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1`
(McConnell-Robson Theorem 7.3.7 / Kaplansky-Rees-Small change of rings for a normal regular
element in the Jacobson radical):
If `T` is left Noetherian, `x ∈ Ring.jacobson T` is a normal left-regular element generating a
two-sided ideal `I = Ideal.span {x}`, and `leftGlobalDim (T ⧸ I) ≤ d`, then every finitely
generated `x`-torsion-free left `T`-module `K` satisfies `pd_T(K) ≤ pd_{T ⧸ I}(K ⧸ xK) ≤ d`,
hence every cyclic left `T`-module `T ⧸ J` satisfies `pd_T(T ⧸ J) ≤ d + 1 < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

section NormalReg

variable {T : Type} [Ring T] {x : T} {I : Ideal T} [I.IsTwoSided]

def xSubmodule (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (M : Type) [AddCommGroup M] [Module T M] : Submodule T M where
  carrier := {m : M | ∃ y : M, m = x • y}
  zero_mem' := ⟨0, (smul_zero x).symm⟩
  add_mem' := by
    rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
    exact ⟨y₁ + y₂, (smul_add x y₁ y₂).symm⟩
  smul_mem' := by
    rintro s _ ⟨y, rfl⟩
    rcases hx_norm s with ⟨t, ht⟩
    exact ⟨t • y, by rw [smul_smul, ht, mul_smul]⟩

lemma mem_xSubmodule_of_mem_I (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M : Type} [AddCommGroup M] [Module T M] {r : T} (hr : r ∈ I) (m : M) :
    r • m ∈ xSubmodule hx_norm M := by
  rw [hI, Submodule.mem_span_singleton] at hr
  rcases hr with ⟨s, rfl⟩
  rcases hx_norm s with ⟨t, ht⟩
  refine ⟨t • m, ?_⟩
  change (s * x) • m = x • (t • m)
  rw [ht, mul_smul]

lemma mem_I_iff_exists_mul (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) (r : T) :
    r ∈ I ↔ ∃ t : T, r = x * t := by
  constructor
  · intro hr
    rw [hI, Submodule.mem_span_singleton] at hr
    rcases hr with ⟨s, rfl⟩
    rcases hx_norm s with ⟨t, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    have hxI : x ∈ I := by
      rw [hI]
      exact Ideal.subset_span rfl
    exact Ideal.IsTwoSided.mul_mem_of_left t hxI

def quotModule (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (M : Type) [AddCommGroup M] [Module T M] :
    Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) where
  smul r q := Quotient.liftOn₂' r q
    (fun a m => Submodule.Quotient.mk (a • m)) (by
      intro a₁ m₁ a₂ m₂ ha hm
      apply (Submodule.Quotient.eq _).mpr
      have ha' : a₁ - a₂ ∈ I := (Submodule.Quotient.eq I).mp (Quotient.sound ha)
      have hm' : m₁ - m₂ ∈ xSubmodule hx_norm M :=
        (Submodule.Quotient.eq (xSubmodule hx_norm M)).mp (Quotient.sound hm)
      have hdecomp : a₁ • m₁ - a₂ • m₂ = (a₁ - a₂) • m₁ + a₂ • (m₁ - m₂) := by
        rw [sub_smul, smul_sub]
        abel
      rw [hdecomp]
      exact (xSubmodule hx_norm M).add_mem
        (mem_xSubmodule_of_mem_I hx_norm hI ha' m₁)
        ((xSubmodule hx_norm M).smul_mem a₂ hm'))
  one_smul q := Quotient.inductionOn' q fun m => by
    change Submodule.Quotient.mk ((1 : T) • m) = Submodule.Quotient.mk m
    rw [one_smul]
  mul_smul r₁ r₂ q := Quotient.inductionOn₃' r₁ r₂ q fun a₁ a₂ m => by
    change Submodule.Quotient.mk ((a₁ * a₂) • m) = Submodule.Quotient.mk (a₁ • (a₂ • m))
    rw [mul_smul]
  smul_zero r := Quotient.inductionOn' r fun a => by
    change Submodule.Quotient.mk (a • (0 : M)) = Submodule.Quotient.mk 0
    rw [smul_zero]
  smul_add r q₁ q₂ := Quotient.inductionOn₃' r q₁ q₂ fun a m₁ m₂ => by
    change Submodule.Quotient.mk (a • (m₁ + m₂)) =
      Submodule.Quotient.mk (a • m₁) + Submodule.Quotient.mk (a • m₂)
    rw [smul_add, Submodule.Quotient.mk_add]
  add_smul r₁ r₂ q := Quotient.inductionOn₃' r₁ r₂ q fun a₁ a₂ m => by
    change Submodule.Quotient.mk ((a₁ + a₂) • m) =
      Submodule.Quotient.mk (a₁ • m) + Submodule.Quotient.mk (a₂ • m)
    rw [add_smul, Submodule.Quotient.mk_add]
  zero_smul q := Quotient.inductionOn' q fun m => by
    change Submodule.Quotient.mk ((0 : T) • m) = Submodule.Quotient.mk 0
    rw [zero_smul]

def quotMap (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (f : M →ₗ[T] N) :
    @LinearMap (T ⧸ I) (T ⧸ I) _ _ (RingHom.id (T ⧸ I))
      (M ⧸ xSubmodule hx_norm M) (N ⧸ xSubmodule hx_norm N) _ _
      (quotModule hx_norm hI M) (quotModule hx_norm hI N) := by
  letI : Module (T ⧸ I) (M ⧸ xSubmodule hx_norm M) := quotModule hx_norm hI M
  letI : Module (T ⧸ I) (N ⧸ xSubmodule hx_norm N) := quotModule hx_norm hI N
  refine
    { toFun := fun q => Quotient.liftOn' q (fun m => Submodule.Quotient.mk (f m)) (by
        intro m₁ m₂ hm
        apply (Submodule.Quotient.eq _).mpr
        have hm' : m₁ - m₂ ∈ xSubmodule hx_norm M :=
          (Submodule.Quotient.eq (xSubmodule hx_norm M)).mp (Quotient.sound hm)
        rcases hm' with ⟨y, hy⟩
        exact ⟨f y, by rw [← map_sub, hy, map_smul]⟩)
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun m₁ m₂ => by
        change Submodule.Quotient.mk (f (m₁ + m₂)) =
          Submodule.Quotient.mk (f m₁) + Submodule.Quotient.mk (f m₂)
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r q => Quotient.inductionOn₂' r q fun a m => by
        change Submodule.Quotient.mk (f (a • m)) = Submodule.Quotient.mk (a • f m)
        rw [map_smul] }

lemma projective_quot_fin (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) (n : ℕ) :
    @Projective (ModuleCat.{0} (T ⧸ I)) _
      (@ModuleCat.of (T ⧸ I) _ ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) _
        (quotModule hx_norm hI (Fin n → T))) := by
  letI : Module (T ⧸ I) ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) :=
    quotModule hx_norm hI (Fin n → T)
  let φ : ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) →ₗ[T ⧸ I] (Fin n → T ⧸ I) :=
    { toFun := fun q => Quotient.liftOn' q (fun v j => Ideal.Quotient.mk I (v j)) (by
        intro v₁ v₂ hv
        funext j
        apply (Submodule.Quotient.eq I).mpr
        have hv' : v₁ - v₂ ∈ xSubmodule hx_norm (Fin n → T) :=
          (Submodule.Quotient.eq (xSubmodule hx_norm (Fin n → T))).mp (Quotient.sound hv)
        rcases hv' with ⟨w, hw⟩
        have hcomp : v₁ j - v₂ j = x * w j := congrFun hw j
        exact (mem_I_iff_exists_mul hx_norm hI (v₁ j - v₂ j)).mpr ⟨w j, hcomp⟩)
      map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun v₁ v₂ => by
        funext j
        exact map_add (Ideal.Quotient.mk I) (v₁ j) (v₂ j)
      map_smul' := fun r q => Quotient.inductionOn₂' r q fun a v => by
        funext j
        exact map_mul (Ideal.Quotient.mk I) a (v j) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun v₁ v₂ h => ?_) hq
      apply (Submodule.Quotient.eq _).mpr
      have hmem : ∀ j, ∃ t : T, v₁ j - v₂ j = x * t := fun j => by
        have hj : Ideal.Quotient.mk I (v₁ j) = Ideal.Quotient.mk I (v₂ j) := congrFun h j
        exact (mem_I_iff_exists_mul hx_norm hI _).mp ((Submodule.Quotient.eq I).mp hj)
      choose w hw using hmem
      exact ⟨w, funext hw⟩
    · intro g
      have hex : ∀ j, ∃ t : T, Ideal.Quotient.mk I t = g j := fun j =>
        Ideal.Quotient.mk_surjective (g j)
      choose v hv using hex
      exact ⟨Submodule.Quotient.mk v, funext hv⟩
  let e := LinearEquiv.ofBijective φ hbij
  have hfree : Module.Projective (T ⧸ I) (Fin n → T ⧸ I) := inferInstance
  have hproj : Module.Projective (T ⧸ I) ((Fin n → T) ⧸ xSubmodule hx_norm (Fin n → T)) :=
    Module.Projective.of_equiv e.symm
  exact (IsProjective.iff_projective _).mp hproj

lemma base_case_projective [IsNoetherianRing T]
    (hx_jac : x ∈ Ring.jacobson T)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K]
    (hxK : ∀ k : K, x • k = 0 → k = 0)
    (hprojK : HasProjectiveDimensionLE
      (@ModuleCat.of (T ⧸ I) _ (K ⧸ xSubmodule hx_norm K) _ (quotModule hx_norm hI K)) 0) :
    HasProjectiveDimensionLE (ModuleCat.of T K) 0 := by
  letI : Module (T ⧸ I) (K ⧸ xSubmodule hx_norm K) := quotModule hx_norm hI K
  rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
  let P := Fin n → T
  let L : Submodule T P := LinearMap.ker p
  letI : Module (T ⧸ I) (P ⧸ xSubmodule hx_norm P) := quotModule hx_norm hI P
  letI : Module (T ⧸ I) (L ⧸ xSubmodule hx_norm L) := quotModule hx_norm hI L
  let iBar : (L ⧸ xSubmodule hx_norm L) →ₗ[T ⧸ I] (P ⧸ xSubmodule hx_norm P) :=
    quotMap hx_norm hI L.subtype
  let pBar : (P ⧸ xSubmodule hx_norm P) →ₗ[T ⧸ I] (K ⧸ xSubmodule hx_norm K) :=
    quotMap hx_norm hI p
  have hiBar_inj : Function.Injective iBar := by
    intro z₁ z₂ hz
    refine Quotient.inductionOn₂' z₁ z₂ (fun l₁ l₂ h => ?_) hz
    apply (Submodule.Quotient.eq _).mpr
    have h' : l₁.1 - l₂.1 ∈ xSubmodule hx_norm P := (Submodule.Quotient.eq _).mp h
    rcases h' with ⟨v, hv⟩
    have hpv : p v = 0 := by
      apply hxK
      rw [← map_smul, ← hv, map_sub, l₁.2, l₂.2, sub_self]
    exact ⟨⟨v, hpv⟩, Subtype.ext hv⟩
  have hpBar_surj : Function.Surjective pBar := by
    intro q
    refine Quotient.inductionOn' q fun k => ?_
    rcases hp k with ⟨v, rfl⟩
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  have hexactBar : ∀ u, pBar u = 0 → ∃ z, iBar z = u := by
    intro u hu
    refine Quotient.inductionOn' u (fun v h => ?_) hu
    have h' : p v ∈ xSubmodule hx_norm K := (Submodule.Quotient.mk_eq_zero _).mp h
    rcases h' with ⟨k, hk⟩
    rcases hp k with ⟨w, rfl⟩
    have hl : v - x • w ∈ L := by
      show p (v - x • w) = 0
      rw [map_sub, map_smul, hk, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨v - x • w, hl⟩, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-w, ?_⟩
    change (v - x • w) - v = x • (-w)
    rw [smul_neg]
    abel
  have hKproj : Projective (ModuleCat.of (T ⧸ I) (K ⧸ xSubmodule hx_norm K)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hprojK
  haveI : Epi (ModuleCat.ofHom pBar) := (ModuleCat.epi_iff_surjective _).mpr hpBar_surj
  let sCat : ModuleCat.of (T ⧸ I) (K ⧸ xSubmodule hx_norm K) ⟶
      ModuleCat.of (T ⧸ I) (P ⧸ xSubmodule hx_norm P) :=
    Projective.factorThru (𝟙 _) (ModuleCat.ofHom pBar)
  have hsCat : ∀ y, pBar (sCat.hom y) = y := fun y =>
    congrArg (fun φ => φ.hom y) (Projective.factorThru_comp (𝟙 _) (ModuleCat.ofHom pBar))
  have hker_sub : ∀ u : P ⧸ xSubmodule hx_norm P, ∃ z, iBar z = u - sCat.hom (pBar u) := fun u =>
    hexactBar (u - sCat.hom (pBar u)) (by rw [map_sub, hsCat, sub_self])
  choose qFun hqFun using hker_sub
  have hqBar_iBar : ∀ z, qFun (iBar z) = z := fun z => by
    apply hiBar_inj
    rw [hqFun]
    have hp0 : pBar (iBar z) = 0 := Quotient.inductionOn' z fun l => by
      show Submodule.Quotient.mk (p l.1) = 0
      rw [l.2, Submodule.Quotient.mk_zero]
    rw [hp0, map_zero, sub_zero]
  have hqFun_add : ∀ u₁ u₂, qFun (u₁ + u₂) = qFun u₁ + qFun u₂ := fun u₁ u₂ => by
    apply hiBar_inj
    rw [map_add, hqFun, hqFun, hqFun, map_add, map_add]
    abel
  have hqFun_smul : ∀ (r : T ⧸ I) u, qFun (r • u) = r • qFun u := fun r u => by
    apply hiBar_inj
    rw [map_smul, hqFun, hqFun, map_smul, map_smul, smul_sub]
  have hbasis_lift : ∀ j : Fin n, ∃ l : L,
      Submodule.Quotient.mk l = qFun (Submodule.Quotient.mk (Pi.single j (1 : T))) := fun j =>
    Submodule.Quotient.mk_surjective _ _
  choose lBasis hlBasis using hbasis_lift
  let f : P →ₗ[T] L :=
    { toFun := fun v => ∑ j : Fin n, v j • lBasis j
      map_add' := fun v₁ v₂ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_smul (v₁ j) (v₂ j) (lBasis j)
      map_smul' := fun a v => by
        change ∑ j : Fin n, (a * v j) • lBasis j = a • ∑ j : Fin n, v j • lBasis j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_smul a (v j) (lBasis j) }
  have hf_mod : ∀ v : P, Submodule.Quotient.mk (f v) = qFun (Submodule.Quotient.mk v) := by
    intro v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : T) := by
      funext k
      simp [Pi.single_apply]
    calc Submodule.Quotient.mk (f v)
        = ∑ j : Fin n, (Ideal.Quotient.mk I (v j)) • Submodule.Quotient.mk (lBasis j) := by
          change (xSubmodule hx_norm L).mkQ (∑ j : Fin n, v j • lBasis j) = _
          rw [map_sum]
          rfl
      _ = ∑ j : Fin n, (Ideal.Quotient.mk I (v j)) • qFun (Submodule.Quotient.mk (Pi.single j (1 : T))) := by
          simp_rw [hlBasis]
      _ = qFun (∑ j : Fin n, (Ideal.Quotient.mk I (v j)) • Submodule.Quotient.mk (Pi.single j (1 : T))) := by
          have hsum : ∀ (s : Finset (Fin n)) (u : Fin n → P ⧸ xSubmodule hx_norm P),
              qFun (∑ j ∈ s, u j) = ∑ j ∈ s, qFun (u j) := by
            intro s u
            induction s using Finset.cons_induction with
            | empty =>
              apply hiBar_inj
              rw [Finset.sum_empty, Finset.sum_empty, hqFun, map_zero, map_zero, sub_zero, map_zero]
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, hqFun_add, ih]
          rw [hsum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hqFun_smul]
      _ = qFun (Submodule.Quotient.mk v) := by
          congr 1
          conv_rhs => rw [hv]
          change _ = (xSubmodule hx_norm P).mkQ (∑ j : Fin n, v j • Pi.single j (1 : T))
          rw [map_sum]
          rfl
  let g : L →ₗ[T] L := f.comp L.subtype
  have hg_mod : ∀ l : L, l - g l ∈ xSubmodule hx_norm L := fun l => by
    apply (Submodule.Quotient.eq _).mp
    change Submodule.Quotient.mk l = Submodule.Quotient.mk (f l.1)
    rw [hf_mod l.1]
    exact (hqBar_iBar (Submodule.Quotient.mk l)).symm
  have : IsNoetherian T P := inferInstance
  have : IsNoetherian T L := inferInstance
  have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
  have hg_surj : Function.Surjective g := by
    let Q := L ⧸ LinearMap.range g
    haveI : Module.Finite T Q := Module.Finite.of_surjective (LinearMap.range g).mkQ
      (Submodule.mkQ_surjective _)
    have hfgQ : (⊤ : Submodule T Q).FG := Module.Finite.fg_top
    have hleQ : (⊤ : Submodule T Q) ≤ Ring.jacobson T • (⊤ : Submodule T Q) := by
      intro q _
      refine Quotient.inductionOn' q fun l => ?_
      rcases hg_mod l with ⟨l', hl'⟩
      have hdecomp : l = g l + x • l' := by
        rw [← hl']
        abel
      have hmk : (Submodule.Quotient.mk l : Q) = x • (Submodule.Quotient.mk l' : Q) := by
        conv_lhs => rw [hdecomp]
        rw [Submodule.Quotient.mk_add]
        have hzero : (Submodule.Quotient.mk (g l) : Q) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨l, rfl⟩
        rw [hzero, zero_add]
        rfl
      change (Submodule.Quotient.mk l : Q) ∈ _
      rw [hmk]
      exact Submodule.smul_mem_smul hx_jac trivial
    have hbot : (⊤ : Submodule T Q) = ⊥ :=
      Submodule.FG.eq_bot_of_le_jacobson_smul hfgQ hleQ
    intro l
    have h0 : (Submodule.Quotient.mk l : Q) = 0 := by
      have : (Submodule.Quotient.mk l : Q) ∈ (⊥ : Submodule T Q) := by
        rw [← hbot]
        trivial
      exact this
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hg_bij : Function.Bijective g :=
    IsNoetherian.bijective_of_surjective_endomorphism g hg_surj
  let gEquiv : L ≃ₗ[T] L := LinearEquiv.ofBijective g hg_bij
  let r : P →ₗ[T] L := gEquiv.symm.toLinearMap.comp f
  have hr_id : ∀ l : L, r l.1 = l := fun l => gEquiv.symm_apply_apply l
  have hsec_ex : ∀ k : K, ∃ v : P, p v = k := hp
  choose vOf hvOf using hsec_ex
  have hsec_indep : ∀ v₁ v₂ : P, p v₁ = p v₂ → v₁ - (r v₁).1 = v₂ - (r v₂).1 := by
    intro v₁ v₂ h12
    have hmem : v₁ - v₂ ∈ L := by
      show p (v₁ - v₂) = 0
      rw [map_sub, h12, sub_self]
    have hrsub : (r (v₁ - v₂)).1 = v₁ - v₂ := congrArg Subtype.val (hr_id ⟨v₁ - v₂, hmem⟩)
    rw [map_sub] at hrsub
    change (r v₁).1 - (r v₂).1 = v₁ - v₂ at hrsub
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact hrsub.symm
  let sec : K →ₗ[T] P :=
    { toFun := fun k => vOf k - (r (vOf k)).1
      map_add' := fun k₁ k₂ => by
        have h12 : p (vOf (k₁ + k₂)) = p (vOf k₁ + vOf k₂) := by
          rw [map_add, hvOf, hvOf, hvOf]
        rw [hsec_indep _ _ h12, map_add]
        change (vOf k₁ + vOf k₂) - ((r (vOf k₁)).1 + (r (vOf k₂)).1) = _
        abel
      map_smul' := fun a k => by
        have ha : p (vOf (a • k)) = p (a • vOf k) := by
          rw [map_smul, hvOf, hvOf]
        rw [hsec_indep _ _ ha, map_smul]
        change a • vOf k - a • (r (vOf k)).1 = a • (vOf k - (r (vOf k)).1)
        rw [smul_sub] }
  have hret : Retract (ModuleCat.of T K) (ModuleCat.of T P) :=
    { i := ModuleCat.ofHom sec
      r := ModuleCat.ofHom p
      retract := by
        ext k
        show p (vOf k - (r (vOf k)).1) = k
        rw [map_sub, hvOf, (r (vOf k)).2, sub_zero] }
  have hPproj : Projective (ModuleCat.of T P) :=
    (IsProjective.iff_projective P).mp inferInstance
  haveI : HasProjectiveDimensionLE (ModuleCat.of T P) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.mp hPproj
  exact hret.hasProjectiveDimensionLT 1

lemma pd_le_of_quot_pd_le [IsNoetherianRing T]
    (hx_jac : x ∈ Ring.jacobson T)
    (hx_reg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T)) :
    ∀ (m : ℕ) (K : Type) [AddCommGroup K] [Module T K] [Module.Finite T K],
      (∀ k : K, x • k = 0 → k = 0) →
      HasProjectiveDimensionLE
        (@ModuleCat.of (T ⧸ I) _ (K ⧸ xSubmodule hx_norm K) _ (quotModule hx_norm hI K)) m →
      HasProjectiveDimensionLE (ModuleCat.of T K) m := by
  intro m
  induction m with
  | zero =>
    intro K _ _ _ hxK hK
    exact base_case_projective hx_jac hx_norm hI K hxK hK
  | succ m ih =>
    intro K _ _ _ hxK hK
    let _ : Module (T ⧸ I) (K ⧸ xSubmodule hx_norm K) := quotModule hx_norm hI K
    rcases Module.Finite.exists_fin' T K with ⟨n, p, hp⟩
    let P := Fin n → T
    let L : Submodule T P := LinearMap.ker p
    have : IsNoetherian T P := inferInstance
    have : IsNoetherian T L := inferInstance
    have : Module.Finite T L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have hxL : ∀ l : L, x • l = 0 → l = 0 := fun l hl => by
      apply Subtype.ext
      funext j
      exact hx_reg (l.1 j) (congrFun (congrArg Subtype.val hl) j)
    let _ : Module (T ⧸ I) (P ⧸ xSubmodule hx_norm P) := quotModule hx_norm hI P
    let _ : Module (T ⧸ I) (L ⧸ xSubmodule hx_norm L) := quotModule hx_norm hI L
    let iBar : (L ⧸ xSubmodule hx_norm L) →ₗ[T ⧸ I] (P ⧸ xSubmodule hx_norm P) :=
      quotMap hx_norm hI L.subtype
    let pBar : (P ⧸ xSubmodule hx_norm P) →ₗ[T ⧸ I] (K ⧸ xSubmodule hx_norm K) :=
      quotMap hx_norm hI p
    have hiBar_inj : Function.Injective iBar := by
      intro z₁ z₂ hz
      refine Quotient.inductionOn₂' z₁ z₂ (fun l₁ l₂ h => ?_) hz
      apply (Submodule.Quotient.eq _).mpr
      have h' : l₁.1 - l₂.1 ∈ xSubmodule hx_norm P := (Submodule.Quotient.eq _).mp h
      rcases h' with ⟨v, hv⟩
      have hpv : p v = 0 := by
        apply hxK
        rw [← map_smul, ← hv, map_sub, l₁.2, l₂.2, sub_self]
      exact ⟨⟨v, hpv⟩, Subtype.ext hv⟩
    have hpBar_surj : Function.Surjective pBar := by
      intro q
      refine Quotient.inductionOn' q fun k => ?_
      rcases hp k with ⟨v, rfl⟩
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hcomp_lin : pBar.comp iBar = 0 := LinearMap.ext fun z => by
      refine Quotient.inductionOn' z fun l => ?_
      change Submodule.Quotient.mk (p l.1) = 0
      rw [l.2, Submodule.Quotient.mk_zero]
    have hcompBar : ModuleCat.ofHom iBar ≫ ModuleCat.ofHom pBar = 0 :=
      ModuleCat.hom_ext hcomp_lin
    have hexactBar : Function.Exact iBar pBar := by
      intro u
      constructor
      · intro hu
        refine Quotient.inductionOn' u (fun v h => ?_) hu
        have h' : p v ∈ xSubmodule hx_norm K := (Submodule.Quotient.mk_eq_zero _).mp h
        rcases h' with ⟨k, hk⟩
        rcases hp k with ⟨w, rfl⟩
        have hl : v - x • w ∈ L := by
          show p (v - x • w) = 0
          rw [map_sub, map_smul, hk, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨v - x • w, hl⟩, ?_⟩
        apply (Submodule.Quotient.eq _).mpr
        refine ⟨-w, ?_⟩
        change (v - x • w) - v = x • (-w)
        rw [smul_neg]
        abel
      · rintro ⟨z, rfl⟩
        exact Quotient.inductionOn' z fun l => by
          show Submodule.Quotient.mk (p l.1) = 0
          rw [l.2, Submodule.Quotient.mk_zero]
    let CBar : ShortComplex (ModuleCat.{0} (T ⧸ I)) :=
      ShortComplex.mk (ModuleCat.ofHom iBar) (ModuleCat.ofHom pBar) hcompBar
    have hCBar : CBar.ShortExact :=
      ModuleCat.shortComplex_shortExact CBar hexactBar hiBar_inj hpBar_surj
    have hPBar_proj : Projective CBar.X₂ := projective_quot_fin hx_norm hI n
    have hLBar : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) (L ⧸ xSubmodule hx_norm L)) m :=
      (hCBar.hasProjectiveDimensionLT_X₃_iff m hPBar_proj).mp hK
    have hL : HasProjectiveDimensionLE (ModuleCat.of T L) m := ih L hxL hLBar
    have hcompT : ModuleCat.ofHom L.subtype ≫ ModuleCat.ofHom p = 0 := by
      ext l
      exact l.2
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom L.subtype) (ModuleCat.ofHom p) hcompT
    have hCT : CT.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨l, rfl⟩
          exact l.2
      · exact Subtype.val_injective
      · exact hp
    have hP_proj : Projective CT.X₂ :=
      (IsProjective.iff_projective P).mp inferInstance
    exact (hCT.hasProjectiveDimensionLT_X₃_iff m hP_proj).mpr hL

lemma cyclic_pd_lt_top [IsNoetherianRing T]
    (hx_jac : x ∈ Ring.jacobson T)
    (hx_reg : ∀ a : T, x * a = 0 → a = 0)
    (hx_norm : ∀ s : T, ∃ t : T, s * x = x * t)
    (hI : I = Ideal.span ({x} : Set T))
    (hgd : leftGlobalDim (T ⧸ I) < ⊤)
    (J : Ideal T) :
    projDim T (ModuleCat.of T (T ⧸ J)) < ⊤ := by
  rcases (WithTop.ne_top_iff_exists.mp hgd.ne) with ⟨d, hd⟩
  have hgd_le : leftGlobalDim (T ⧸ I) ≤ (d : ℕ∞) := le_of_eq hd.symm
  have : IsNoetherian T J := inferInstance
  have : Module.Finite T J := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian J)
  have hxJ : ∀ a : J, x • a = 0 → a = 0 := fun a ha =>
    Subtype.ext (hx_reg a.1 (congrArg Subtype.val ha))
  letI : Module (T ⧸ I) (J ⧸ xSubmodule hx_norm J) := quotModule hx_norm hI J
  have hJBar : HasProjectiveDimensionLE
      (ModuleCat.of (T ⧸ I) (J ⧸ xSubmodule hx_norm J)) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le (T ⧸ I) d hgd_le _
  have hJ : HasProjectiveDimensionLE (ModuleCat.of T J) d :=
    pd_le_of_quot_pd_le hx_jac hx_reg hx_norm hI d J hxJ hJBar
  have hcomp : ModuleCat.ofHom J.subtype ≫ ModuleCat.ofHom J.mkQ = 0 := by
    ext a
    exact (Submodule.Quotient.mk_eq_zero J).mpr a.2
  let C : ShortComplex (ModuleCat.{0} T) :=
    ShortComplex.mk (ModuleCat.ofHom J.subtype) (ModuleCat.ofHom J.mkQ) hcomp
  have hC : C.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro a
      constructor
      · intro ha
        exact ⟨⟨a, (Submodule.Quotient.mk_eq_zero J).mp ha⟩, rfl⟩
      · rintro ⟨b, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero J).mpr b.2
    · exact Subtype.val_injective
    · exact Submodule.mkQ_surjective J
  have hR_proj : Projective C.X₂ := (IsProjective.iff_projective T).mp inferInstance
  have hQ : HasProjectiveDimensionLE (ModuleCat.of T (T ⧸ J)) (d + 1) :=
    (hC.hasProjectiveDimensionLT_X₃_iff d hR_proj).mpr hJ
  have hle : projDim T (ModuleCat.of T (T ⧸ J)) ≤ ((d + 1 : ℕ) : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T _ (d + 1)).mp hQ
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top (d + 1))

end NormalReg

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro R _ _ _ hnorm J
  rcases hnorm with ⟨x, I, htwo, hx_jac, hx_reg, hx_norm, hI, hgd⟩
  letI : I.IsTwoSided := htwo
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.cyclic_pd_lt_top
    hx_jac hx_reg hx_norm hI hgd J
