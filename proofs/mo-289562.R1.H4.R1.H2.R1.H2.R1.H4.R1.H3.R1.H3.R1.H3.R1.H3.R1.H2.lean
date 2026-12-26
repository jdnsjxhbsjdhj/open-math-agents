import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`
(McConnell-Robson Theorem 7.5.3 / Fossum-Griffith-Reiten triangular Peirce corner bound):
If `T` is left Noetherian with an idempotent `e` satisfying `(1 - e) * s * e = 0`,
`I₁ = {s | s * e = 0}`, `I₂ = {s | (1 - e) * s = 0}`, `leftGlobalDim (T ⧸ I₁) ≤ a`, and
`leftGlobalDim (T ⧸ I₂) ≤ b`, then every finitely generated left `T`-module `X` (in particular
every cyclic module `T ⧸ J`) has `pd_T(X) ≤ a + 1 + b < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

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

section Transfer

variable {T Q : Type} [Ring T] [Ring Q]

lemma hasProjectiveDimensionLE_restrict_fin (p : T →+* Q) (c : ℕ)
    (hQ : HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q Q)) c) :
    ∀ m : ℕ, HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) c := by
  intro m
  induction m with
  | zero =>
    letI : Module T (Fin 0 → Q) := Module.compHom (Fin 0 → Q) p
    have hproj : Module.Projective T (Fin 0 → Q) := Module.Projective.of_free
    have hP : Projective ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin 0 → Q))) :=
      (IsProjective.iff_projective _).mp hproj
    haveI : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin 0 → Q))) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hasProjectiveDimensionLT_of_ge _ 1 (c + 1) (Nat.succ_le_succ (Nat.zero_le c))
  | succ m ih =>
    let fT : ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q Q)) →ₗ[T]
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin (m + 1) → Q))) :=
      { toFun := fun q => Fin.cons (α := fun _ => Q) q (fun _ => 0)
        map_add' := fun q₁ q₂ => by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            change (0 : Q) = (0 : Q) + (0 : Q)
            rw [add_zero]
        map_smul' := fun r q => by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            change (0 : Q) = p r * (0 : Q)
            rw [mul_zero] }
    let gT : ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin (m + 1) → Q))) →ₗ[T]
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) :=
      { toFun := fun v => Fin.tail (α := fun _ => Q) v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcompT : ModuleCat.ofHom fT ≫ ModuleCat.ofHom gT = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      exact Fin.tail_cons (α := fun _ => Q) q (fun _ => 0)
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom fT) (ModuleCat.ofHom gT) hcompT
    have hexactT : Function.Exact fT gT := by
      intro v
      constructor
      · intro hv
        refine ⟨v 0, ?_⟩
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        have hj : v j.succ = 0 := congrFun hv j
        exact hj.symm
      · rintro ⟨q, rfl⟩
        exact Fin.tail_cons (α := fun _ => Q) q (fun _ => 0)
    have hinjT : Function.Injective fT := by
      intro q₁ q₂ hq
      exact congrFun hq 0
    have hsurjT : Function.Surjective gT := by
      intro w
      exact ⟨Fin.cons (α := fun _ => Q) 0 w, Fin.tail_cons (α := fun _ => Q) 0 w⟩
    have hCT : CT.ShortExact :=
      ModuleCat.shortComplex_shortExact CT hexactT hinjT hsurjT
    exact hCT.hasProjectiveDimensionLT_X₂ (c + 1) hQ ih

lemma hasProjectiveDimensionLE_restrict_of_fg (p : T →+* Q) [IsNoetherianRing Q] (c : ℕ)
    (hQ : HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q Q)) c) :
    ∀ (k : ℕ) (X : ModuleCat.{0} Q) [Module.Finite Q X] [HasProjectiveDimensionLE X k],
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} p).obj X) (c + k) := by
  intro k
  induction k with
  | zero =>
    intro X _ _
    rcases Module.Finite.exists_fin' Q X with ⟨m, f, hf⟩
    haveI : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    haveI : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
    let s : X ⟶ ModuleCat.of Q (Fin m → Q) := Projective.factorThru (𝟙 X) (ModuleCat.ofHom f)
    have hret : Retract X (ModuleCat.of Q (Fin m → Q)) :=
      { i := s
        r := ModuleCat.ofHom f
        retract := Projective.factorThru_comp (𝟙 X) (ModuleCat.ofHom f) }
    have hretT : Retract ((ModuleCat.restrictScalars.{0} p).obj X)
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) :=
      hret.map (ModuleCat.restrictScalars.{0} p)
    haveI : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) c :=
      hasProjectiveDimensionLE_restrict_fin p c hQ m
    exact hretT.hasProjectiveDimensionLT (c + 1)
  | succ k ih =>
    intro X _ _
    rcases Module.Finite.exists_fin' Q X with ⟨m, f, hf⟩
    let K : Submodule Q (Fin m → Q) := LinearMap.ker f
    have : IsNoetherian Q (Fin m → Q) := inferInstance
    have : IsNoetherian Q K := inferInstance
    have : Module.Finite Q K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hcomp : ModuleCat.ofHom K.subtype ≫ ModuleCat.ofHom f = 0 := by
      ext v
      exact v.2
    let C : ShortComplex (ModuleCat.{0} Q) :=
      ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom f) hcomp
    have hC : C.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨w, rfl⟩
          exact w.2
      · exact Subtype.val_injective
      · exact hf
    have hP : Projective C.X₂ := (IsProjective.iff_projective (Fin m → Q)).mp inferInstance
    haveI : HasProjectiveDimensionLE (ModuleCat.of Q K) k :=
      (hC.hasProjectiveDimensionLT_X₃_iff k hP).mp inferInstance
    have hKT : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q K)) (c + k) := ih (ModuleCat.of Q K)
    haveI : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) c :=
      hasProjectiveDimensionLE_restrict_fin p c hQ m
    have hFT : HasProjectiveDimensionLT
        ((ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of Q (Fin m → Q))) (c + k + 2) :=
      hasProjectiveDimensionLT_of_ge _ (c + 1) (c + k + 2) (by omega)
    let CT := C.map (ModuleCat.restrictScalars.{0} p)
    have hCT : CT.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨w, rfl⟩
          exact w.2
      · exact Subtype.val_injective
      · exact hf
    exact hCT.hasProjectiveDimensionLT_X₃ (c + k + 1) hKT hFT

end Transfer

section QuotDescend

variable {T : Type} [Ring T] {I : Ideal T} [I.IsTwoSided]

def descendModule {M : Type} [AddCommGroup M] [Module T M]
    (hann : ∀ r ∈ I, ∀ m : M, r • m = 0) : Module (T ⧸ I) M where
  smul q m := Quotient.liftOn' q (fun r => r • m) (by
    intro r₁ r₂ hr
    have hr' : r₁ - r₂ ∈ I := (Submodule.Quotient.eq I).mp (Quotient.sound hr)
    have h0 : (r₁ - r₂) • m = 0 := hann (r₁ - r₂) hr' m
    rw [sub_smul, sub_eq_zero] at h0
    exact h0)
  one_smul m := one_smul T m
  mul_smul q₁ q₂ m := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => mul_smul r₁ r₂ m
  smul_zero q := Quotient.inductionOn' q fun r => smul_zero r
  smul_add q m₁ m₂ := Quotient.inductionOn' q fun r => smul_add r m₁ m₂
  add_smul q₁ q₂ m := Quotient.inductionOn₂' q₁ q₂ fun r₁ r₂ => add_smul r₁ r₂ m
  zero_smul m := zero_smul T m

lemma restrict_descend_iso {M : Type} [AddCommGroup M] [Module T M]
    (hann : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    Nonempty ((ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj
      (@ModuleCat.of (T ⧸ I) _ M _ (descendModule hann)) ≅ ModuleCat.of T M) := by
  letI : Module (T ⧸ I) M := descendModule hann
  let f : ((ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj (ModuleCat.of (T ⧸ I) M)) ≃ₗ[T] M :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨f.toModuleIso⟩

lemma finite_descendModule {M : Type} [AddCommGroup M] [Module T M] [Module.Finite T M]
    (hann : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    @Module.Finite (T ⧸ I) M _ _ (descendModule hann) := by
  classical
  letI : Module (T ⧸ I) M := descendModule hann
  rcases @Module.Finite.exists_fin T M _ _ _ _ with ⟨n, s, hs⟩
  refine ⟨⟨Finset.univ.image s, ?_⟩⟩
  rw [eq_top_iff]
  intro m _
  have hm : m ∈ Submodule.span T (Set.range s) := by
    rw [hs]; trivial
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
    (fun r x _ hx => ?_) hm
  · rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem s (Finset.mem_univ j)))
  · change Ideal.Quotient.mk I r • x ∈ _
    exact Submodule.smul_mem _ (Ideal.Quotient.mk I r) hx

lemma pd_le_of_annihilated [IsNoetherianRing (T ⧸ I)]
    (c d : ℕ)
    (hQ : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj (ModuleCat.of (T ⧸ I) (T ⧸ I))) c)
    (hgd : leftGlobalDim (T ⧸ I) ≤ (d : ℕ∞))
    (M : Type) [AddCommGroup M] [Module T M] [Module.Finite T M]
    (hann : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    HasProjectiveDimensionLE (ModuleCat.of T M) (c + d) := by
  letI : Module (T ⧸ I) M := descendModule hann
  haveI : Module.Finite (T ⧸ I) M := finite_descendModule hann
  haveI : HasProjectiveDimensionLE (ModuleCat.of (T ⧸ I) M) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le (T ⧸ I) d hgd (ModuleCat.of (T ⧸ I) M)
  haveI : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk I)).obj (ModuleCat.of (T ⧸ I) M)) (c + d) :=
    hasProjectiveDimensionLE_restrict_of_fg (Ideal.Quotient.mk I) c hQ d (ModuleCat.of (T ⧸ I) M)
  rcases restrict_descend_iso hann with ⟨eIso⟩
  exact hasProjectiveDimensionLT_of_iso eIso (c + d + 1)

end QuotDescend

section Peirce

variable {T : Type} [Ring T] {e : T}

def eSubmodule (htri : ∀ s : T, (1 - e) * s * e = 0)
    (X : Type) [AddCommGroup X] [Module T X] : Submodule T X where
  carrier := {y : X | e • y = y}
  zero_mem' := smul_zero e
  add_mem' := by
    intro y₁ y₂ h₁ h₂
    change e • (y₁ + y₂) = y₁ + y₂
    rw [smul_add, h₁, h₂]
  smul_mem' := by
    intro s y hy
    change e • (s • y) = s • y
    have hse : e * s * e = s * e := by
      have h0 := htri s
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h0
      exact h0.symm
    calc e • (s • y) = e • (s • (e • y)) := by rw [hy]
      _ = (e * s * e) • y := by rw [smul_smul, smul_smul, mul_assoc]
      _ = (s * e) • y := by rw [hse]
      _ = s • (e • y) := by rw [mul_smul]
      _ = s • y := by rw [hy]

lemma peirce_cyclic_pd_lt_top [IsNoetherianRing T]
    {I₁ I₂ : Ideal T} [I₁.IsTwoSided] [I₂.IsTwoSided]
    (he : e * e = e)
    (htri : ∀ s : T, (1 - e) * s * e = 0)
    (hI₁ : ∀ s : T, s ∈ I₁ ↔ s * e = 0)
    (hI₂ : ∀ s : T, s ∈ I₂ ↔ (1 - e) * s = 0)
    (hgd₁ : leftGlobalDim (T ⧸ I₁) < ⊤)
    (hgd₂ : leftGlobalDim (T ⧸ I₂) < ⊤)
    (J : Ideal T) :
    projDim T (ModuleCat.of T (T ⧸ J)) < ⊤ := by
  rcases (WithTop.ne_top_iff_exists.mp hgd₁.ne) with ⟨a, ha⟩
  rcases (WithTop.ne_top_iff_exists.mp hgd₂.ne) with ⟨b, hb⟩
  have hgd₁_le : leftGlobalDim (T ⧸ I₁) ≤ (a : ℕ∞) := le_of_eq ha.symm
  have hgd₂_le : leftGlobalDim (T ⧸ I₂) ≤ (b : ℕ∞) := le_of_eq hb.symm
  let pA : T →+* T ⧸ I₁ := Ideal.Quotient.mk I₁
  let pB : T →+* T ⧸ I₂ := Ideal.Quotient.mk I₂
  have : IsNoetherianRing (T ⧸ I₁) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_surjective pA.toSemilinearMap
      (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective))
  have : IsNoetherianRing (T ⧸ I₂) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_surjective pB.toSemilinearMap
      (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective))
  have hA_pd0 : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} pA).obj (ModuleCat.of (T ⧸ I₁) (T ⧸ I₁))) 0 := by
    let secA : ((ModuleCat.restrictScalars.{0} pA).obj (ModuleCat.of (T ⧸ I₁) (T ⧸ I₁))) →ₗ[T] T :=
      { toFun := fun q => Quotient.liftOn' q (fun s => s * e) (by
          intro s₁ s₂ hs
          have hs' : s₁ - s₂ ∈ I₁ := (Submodule.Quotient.eq I₁).mp (Quotient.sound hs)
          have h0 : (s₁ - s₂) * e = 0 := (hI₁ _).mp hs'
          rw [sub_mul, sub_eq_zero] at h0
          exact h0)
        map_add' := fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ => add_mul s₁ s₂ e
        map_smul' := fun r q => Quotient.inductionOn' q fun s => mul_assoc r s e }
    let retA : T →ₗ[T] ((ModuleCat.restrictScalars.{0} pA).obj (ModuleCat.of (T ⧸ I₁) (T ⧸ I₁))) :=
      { toFun := pA
        map_add' := map_add pA
        map_smul' := fun r s => map_mul pA r s }
    have hretA : Retract
        ((ModuleCat.restrictScalars.{0} pA).obj (ModuleCat.of (T ⧸ I₁) (T ⧸ I₁)))
        (ModuleCat.of T T) :=
      { i := ModuleCat.ofHom secA
        r := ModuleCat.ofHom retA
        retract := by
          ext q
          refine Quotient.inductionOn' q fun s => ?_
          show pA (s * e) = pA s
          apply (Submodule.Quotient.eq I₁).mpr
          rw [hI₁, sub_mul, mul_assoc, he, sub_self] }
    have hP : Projective (ModuleCat.of T T) :=
      (IsProjective.iff_projective T).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of T T) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hretA.hasProjectiveDimensionLT 1
  have hB_pd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} pB).obj (ModuleCat.of (T ⧸ I₂) (T ⧸ I₂))) (a + 1) := by
    have hI₁_proj : Projective (ModuleCat.of T I₁) := by
      let rI₁ : T →ₗ[T] I₁ :=
        { toFun := fun s => ⟨s * (1 - e), (hI₁ _).mpr (by rw [mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero])⟩
          map_add' := fun s₁ s₂ => Subtype.ext (add_mul s₁ s₂ (1 - e))
          map_smul' := fun r s => Subtype.ext (mul_assoc r s (1 - e)) }
      have hretI₁ : Retract (ModuleCat.of T I₁) (ModuleCat.of T T) :=
        { i := ModuleCat.ofHom I₁.subtype
          r := ModuleCat.ofHom rI₁
          retract := by
            ext ⟨s, hs⟩
            show s * (1 - e) = s
            rw [mul_sub, mul_one, (hI₁ s).mp hs, sub_zero] }
      have hP : Projective (ModuleCat.of T T) :=
        (IsProjective.iff_projective T).mp inferInstance
      have : HasProjectiveDimensionLE (ModuleCat.of T T) 0 :=
        projective_iff_hasProjectiveDimensionLT_one.mp hP
      have h0 : HasProjectiveDimensionLE (ModuleCat.of T I₁) 0 :=
        hretI₁.hasProjectiveDimensionLT 1
      exact projective_iff_hasProjectiveDimensionLT_one.mpr h0
    let gB : I₁ →ₗ[T] ((ModuleCat.restrictScalars.{0} pB).obj (ModuleCat.of (T ⧸ I₂) (T ⧸ I₂))) :=
      { toFun := fun s => pB s.1
        map_add' := fun s₁ s₂ => map_add pB s₁.1 s₂.1
        map_smul' := fun r s => map_mul pB r s.1 }
    have hgB_surj : Function.Surjective gB := by
      intro q
      refine Quotient.inductionOn' q fun s => ?_
      have hmem : s * (1 - e) ∈ I₁ :=
        (hI₁ _).mpr (by rw [mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero])
      refine ⟨⟨s * (1 - e), hmem⟩, ?_⟩
      show pB (s * (1 - e)) = pB s
      apply (Submodule.Quotient.eq I₂).mpr
      rw [hI₂, mul_sub, mul_sub, mul_one, mul_sub, ← mul_assoc, htri s, sub_zero, sub_self]
    let K : Submodule T I₁ := LinearMap.ker gB
    have : IsNoetherian T I₁ := inferInstance
    have : IsNoetherian T K := inferInstance
    have : Module.Finite T K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hannK : ∀ r ∈ I₁, ∀ k : K, r • k = 0 := by
      intro r hr k
      apply Subtype.ext
      apply Subtype.ext
      have hkI₂ : k.1.1 ∈ I₂ := (Submodule.Quotient.mk_eq_zero I₂).mp k.2
      have h1ek : (1 - e) * k.1.1 = 0 := (hI₂ _).mp hkI₂
      have hek : e * k.1.1 = k.1.1 := by
        rw [sub_mul, one_mul, sub_eq_zero] at h1ek
        exact h1ek.symm
      have hre : r * e = 0 := (hI₁ r).mp hr
      show r * k.1.1 = 0
      calc r * k.1.1 = r * (e * k.1.1) := by rw [hek]
        _ = (r * e) * k.1.1 := by rw [mul_assoc]
        _ = 0 := by rw [hre, zero_mul]
    have hK_pd : HasProjectiveDimensionLE (ModuleCat.of T K) a := by
      have h := pd_le_of_annihilated 0 a hA_pd0 hgd₁_le K hannK
      simpa using h
    have hcompB : ModuleCat.ofHom K.subtype ≫ ModuleCat.ofHom gB = 0 := by
      ext k
      exact k.2
    let CB : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom gB) hcompB
    have hCB : CB.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨w, rfl⟩
          exact w.2
      · exact Subtype.val_injective
      · exact hgB_surj
    exact (hCB.hasProjectiveDimensionLT_X₃_iff a hI₁_proj).mpr hK_pd
  let X := T ⧸ J
  have : IsNoetherian T X := isNoetherian_of_surjective J.mkQ
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective J))
  let E : Submodule T X := eSubmodule htri X
  have : IsNoetherian T E := inferInstance
  have : Module.Finite T E := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian E)
  have hannE : ∀ r ∈ I₁, ∀ y : E, r • y = 0 := by
    intro r hr y
    apply Subtype.ext
    have hre : r * e = 0 := (hI₁ r).mp hr
    show r • y.1 = 0
    calc r • y.1 = r • (e • y.1) := by rw [y.2]
      _ = (r * e) • y.1 := by rw [smul_smul]
      _ = 0 := by rw [hre, zero_smul]
  have hE_pd : HasProjectiveDimensionLE (ModuleCat.of T E) a := by
    have h := pd_le_of_annihilated 0 a hA_pd0 hgd₁_le E hannE
    simpa using h
  let Q := X ⧸ E
  have : Module.Finite T X := Module.Finite.of_surjective J.mkQ (Submodule.mkQ_surjective J)
  have : Module.Finite T Q := Module.Finite.of_surjective E.mkQ (Submodule.mkQ_surjective E)
  have hannQ : ∀ r ∈ I₂, ∀ q : Q, r • q = 0 := by
    intro r hr q
    refine Quotient.inductionOn' q fun x => ?_
    have h1er : (1 - e) * r = 0 := (hI₂ r).mp hr
    have her : e * r = r := by
      rw [sub_mul, one_mul, sub_eq_zero] at h1er
      exact h1er.symm
    change (Submodule.Quotient.mk (r • x) : Q) = 0
    apply (Submodule.Quotient.mk_eq_zero E).mpr
    show e • (r • x) = r • x
    rw [smul_smul, her]
  have hQ_pd : HasProjectiveDimensionLE (ModuleCat.of T Q) (a + 1 + b) :=
    pd_le_of_annihilated (a + 1) b hB_pd hgd₂_le Q hannQ
  have hE_pd' : HasProjectiveDimensionLE (ModuleCat.of T E) (a + 1 + b) :=
    hasProjectiveDimensionLT_of_ge (ModuleCat.of T E) (a + 1) (a + 1 + b + 1) (by omega)
  have hcompX : ModuleCat.ofHom E.subtype ≫ ModuleCat.ofHom E.mkQ = 0 := by
    ext y
    exact (Submodule.Quotient.mk_eq_zero E).mpr y.2
  let CX : ShortComplex (ModuleCat.{0} T) :=
    ShortComplex.mk (ModuleCat.ofHom E.subtype) (ModuleCat.ofHom E.mkQ) hcompX
  have hCX : CX.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      constructor
      · intro hx
        exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero E).mp hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero E).mpr y.2
    · exact Subtype.val_injective
    · exact Submodule.mkQ_surjective E
  have hX_pd : HasProjectiveDimensionLE (ModuleCat.of T X) (a + 1 + b) :=
    hCX.hasProjectiveDimensionLT_X₂ (a + 1 + b + 1) hE_pd' hQ_pd
  have hle : projDim T (ModuleCat.of T X) ≤ ((a + 1 + b : ℕ) : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T _ (a + 1 + b)).mp hX_pd
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top (a + 1 + b))

end Peirce

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro R _ _ _ hpeirce J
  rcases hpeirce with ⟨e, I₁, I₂, htwo₁, htwo₂, he, _, _, htri, hI₁, hI₂, hgd₁, hgd₂⟩
  letI : I₁.IsTwoSided := htwo₁
  letI : I₂.IsTwoSided := htwo₂
  exact OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.peirce_cyclic_pd_lt_top
    he htri hI₁ hI₂ hgd₁ hgd₂ J
