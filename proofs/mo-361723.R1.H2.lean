import OMAReductions.R_mo_361723_R1
import Mathlib

-- Credit: @GusEllerm

open CategoryTheory Limits AlgebraicTopology OMA.S_mo_361723
open scoped BigOperators

section Helpers

/-! ### Part 1: Concrete `Finsupp` model for singular chains -/

private abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private noncomputable def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Δ n, Δ (n + 1)) :=
  (SimplexCategory.toTop₀.map (SimplexCategory.δ i)).hom

private abbrev FreeChain (X : Type) [TopologicalSpace X] (n : ℕ) := C(Δ n, X) →₀ ℤ

private noncomputable def freeMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : FreeChain X n →ₗ[ℤ] FreeChain Y n :=
  Finsupp.lsum ℤ fun σ => Finsupp.lsingle (f.comp σ)

@[simp]
private lemma freeMap_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (σ : C(Δ n, X)) (a : ℤ) :
    freeMap f n (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
  simp [freeMap]

private lemma freeMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (c : FreeChain X n) :
    freeMap (g.comp f) n c = freeMap g n (freeMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    simp [ContinuousMap.comp_assoc]

private lemma freeMap_id {X : Type} [TopologicalSpace X] (n : ℕ) (c : FreeChain X n) :
    freeMap (ContinuousMap.id X) n c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp

private noncomputable def freeDiff (X : Type) [TopologicalSpace X] (n : ℕ) :
    FreeChain X (n + 1) →ₗ[ℤ] FreeChain X n :=
  Finsupp.lsum ℤ fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • Finsupp.lsingle (σ.comp (faceMap i))

@[simp]
private lemma freeDiff_single {X : Type} [TopologicalSpace X] (n : ℕ)
    (σ : C(Δ (n + 1), X)) (a : ℤ) :
    freeDiff X n (Finsupp.single σ a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (σ.comp (faceMap i)) a := by
  simp only [freeDiff, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply]

private lemma freeDiff_freeMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : FreeChain X (n + 1)) :
    freeDiff Y n (freeMap f (n + 1) c) = freeMap f n (freeDiff X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    simp only [freeMap_single, freeDiff_single, map_sum, map_zsmul, ContinuousMap.comp_assoc]

private noncomputable abbrev singC (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)

private noncomputable abbrev singH (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X

private lemma toSSetObjEquiv_δ (X : TopCat.{0}) {n : ℕ} (i : Fin (n + 2))
    (x : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk (n + 1)))) :
    TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n)) ((TopCat.toSSet.obj X).δ i x) =
      (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk (n + 1))) x).comp (faceMap i) := by
  ext t
  rfl

private noncomputable def freeChainIso (X : TopCat.{0}) (n : ℕ) :
    (singC X).X n ≅ ModuleCat.of ℤ (FreeChain X n) :=
  let S := TopCat.toSSet.obj X
  let e : S.obj (.op (SimplexCategory.mk n)) ≃ C(Δ n, X) :=
    TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))
  let c1 : IsColimit (S.chainComplexXCofan (ModuleCat.of ℤ ℤ) n) :=
    S.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n
  let c2 : IsColimit (ModuleCat.finsuppCocone ℤ ℤ (S.obj (.op (SimplexCategory.mk n)))) :=
    ModuleCat.finsuppCoconeIsColimit ℤ ℤ (S.obj (.op (SimplexCategory.mk n)))
  (c1.coconePointUniqueUpToIso c2) ≪≫
    (LinearEquiv.toModuleIso (Finsupp.domLCongr e))

private lemma ι_freeChainIso_hom (X : TopCat.{0}) (n : ℕ)
    (x : (TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) x ≫ (freeChainIso X n).hom =
      ModuleCat.ofHom (Finsupp.lsingle (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n)) x)) := by
  let S := TopCat.toSSet.obj X
  let c1 := S.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n
  let c2 := ModuleCat.finsuppCoconeIsColimit ℤ ℤ (S.obj (.op (SimplexCategory.mk n)))
  have hfac : S.ιChainComplex (R := ModuleCat.of ℤ ℤ) x ≫
      (c1.coconePointUniqueUpToIso c2).hom =
      ModuleCat.ofHom (Finsupp.lsingle x) := by
    simpa [ModuleCat.finsuppCocone, SSet.chainComplexXCofan] using
      c1.comp_coconePointUniqueUpToIso_hom c2 ⟨x⟩
  change (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) x ≫ (c1.coconePointUniqueUpToIso c2).hom) ≫
    (LinearEquiv.toModuleIso (Finsupp.domLCongr
      (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))))).hom = _
  rw [hfac]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (Finsupp.domLCongr (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n))) :
      ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk n)) →₀ ℤ) ≃ₗ[ℤ] FreeChain X n)
      (Finsupp.single x a) =
    Finsupp.single (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk n)) x) a
  exact Finsupp.domLCongr_single (R := ℤ) _ x a

private lemma d_freeChainIso_hom (X : TopCat.{0}) (n : ℕ) :
    (singC X).d (n + 1) n ≫ (freeChainIso X n).hom =
      (freeChainIso X (n + 1)).hom ≫ ModuleCat.ofHom (freeDiff X n) := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp,
    ← Category.assoc, ι_freeChainIso_hom]
  have hstep : ∀ i : Fin (n + 2),
      (((-1 : ℤ) ^ i.val) •
        (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) ((TopCat.toSSet.obj X).δ i x)) ≫
          (freeChainIso X n).hom =
      ((-1 : ℤ) ^ i.val) • ModuleCat.ofHom
        (Finsupp.lsingle ((TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk (n + 1))) x).comp (faceMap i))) := by
    intro i
    rw [Preadditive.zsmul_comp, ι_freeChainIso_hom, toSSetObjEquiv_δ]
  simp_rw [hstep]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, freeDiff_single, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

private lemma exact_freeDiff_iff_isZero_singH (X : TopCat.{0}) (m : ℕ) :
    IsZero (singH X (m + 1)) ↔
      ∀ z : FreeChain X (m + 1), freeDiff X m z = 0 →
        ∃ c : FreeChain X (m + 2), freeDiff X (m + 1) c = z := by
  have h1 : IsZero (singH X (m + 1)) ↔ (singC X).ExactAt (m + 1) :=
    ((singC X).exactAt_iff_isZero_homology (m + 1)).symm
  rw [h1, HomologicalComplex.exactAt_iff' (singC X) (m + 2) (m + 1) m (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  change (∀ x : (singC X).X (m + 1), (singC X).d (m + 1) m x = 0 →
      ∃ y : (singC X).X (m + 2), (singC X).d (m + 2) (m + 1) y = x) ↔ _
  have hd1 := d_freeChainIso_hom X m
  have hd2 := d_freeChainIso_hom X (m + 1)
  constructor
  · intro hex z hz
    let x := (freeChainIso X (m + 1)).inv z
    have hx : (singC X).d (m + 1) m x = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (freeChainIso X m).hom).1
      rw [map_zero]
      have hcomp := congrArg (fun g => g x) hd1
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hcomp
      rw [hcomp]
      have hinv : (freeChainIso X (m + 1)).hom x = z := by
        change ((freeChainIso X (m + 1)).inv ≫ (freeChainIso X (m + 1)).hom) z = z
        simp
      rw [hinv, hz]
    obtain ⟨y, hy⟩ := hex x hx
    refine ⟨(freeChainIso X (m + 2)).hom y, ?_⟩
    have hcomp := congrArg (fun g => g y) hd2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hcomp
    rw [← hcomp, hy]
    change ((freeChainIso X (m + 1)).inv ≫ (freeChainIso X (m + 1)).hom) z = z
    simp
  · intro hex x hx
    let z := (freeChainIso X (m + 1)).hom x
    have hz : freeDiff X m z = 0 := by
      have hcomp := congrArg (fun g => g x) hd1
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hcomp
      rw [← hcomp, hx, map_zero]
    obtain ⟨c, hc⟩ := hex z hz
    refine ⟨(freeChainIso X (m + 2)).inv c, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (freeChainIso X (m + 1)).hom).1
    have hcomp := congrArg (fun g => g ((freeChainIso X (m + 2)).inv c)) hd2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hcomp
    rw [hcomp]
    have hinv : (freeChainIso X (m + 2)).hom ((freeChainIso X (m + 2)).inv c) = c := by
      change ((freeChainIso X (m + 2)).inv ≫ (freeChainIso X (m + 2)).hom) c = c
      simp
    rw [hinv, hc]

/-! ### Part 2: Augmentation and degree-0 exactness for path-connected spaces -/

private noncomputable def aug (X : Type) [TopologicalSpace X] : FreeChain X 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => LinearMap.id

@[simp]
private lemma aug_single {X : Type} [TopologicalSpace X] (σ : C(Δ 0, X)) (a : ℤ) :
    aug X (Finsupp.single σ a) = a := by
  simp [aug]

private lemma aug_freeMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : FreeChain X 0) :
    aug Y (freeMap f 0 c) = aug X c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp

private lemma aug_freeDiff {X : Type} [TopologicalSpace X] (u : FreeChain X 1) :
    aug X (freeDiff X 0 u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    rw [freeDiff_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      map_add, map_neg, aug_single, add_neg_cancel]

private lemma exists_freeDiff_of_aug_eq_zero {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] (b : FreeChain X 0) (hb : aug X b = 0) :
    ∃ d : FreeChain X 1, freeDiff X 0 d = b := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let σ₀ : C(Δ 0, X) := ContinuousMap.const (Δ 0) x₀
  have hpath : ∀ σ : C(Δ 0, X), ∃ γ : C(Δ 1, X),
      freeDiff X 0 (Finsupp.single γ 1) = Finsupp.single σ 1 - Finsupp.single σ₀ 1 := by
    intro σ
    let pt : Δ 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    have hjoin : Joined x₀ (σ pt) := PathConnectedSpace.joined x₀ (σ pt)
    obtain ⟨p⟩ := hjoin
    let coord1 : C(Δ 1, unitInterval) :=
      ⟨fun t => ⟨t.1 1, t.2.1 1, by
        have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
        linarith [t.2.1 0]⟩,
       Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩
    let γ : C(Δ 1, X) := p.toContinuousMap.comp coord1
    refine ⟨γ, ?_⟩
    rw [freeDiff_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul]
    have h0 : γ.comp (faceMap (0 : Fin 2)) = σ := by
      ext t
      have ht : t = pt := Subsingleton.elim t pt
      subst ht
      have hcoord : coord1 (faceMap (0 : Fin 2) pt) = 1 := by
        apply Subtype.ext
        change FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (0 : Fin 2)) pt.1 1 = 1
        rw [FunOnFinite.linearMap_apply_apply]
        simp [pt]
        decide
      change p (coord1 (faceMap (0 : Fin 2) pt)) = σ pt
      rw [hcoord, p.target]
    have h1 : γ.comp (faceMap (1 : Fin 2)) = σ₀ := by
      ext t
      have ht : t = pt := Subsingleton.elim t pt
      subst ht
      have hcoord : coord1 (faceMap (1 : Fin 2) pt) = 0 := by
        apply Subtype.ext
        change FunOnFinite.linearMap ℝ ℝ (Fin.succAbove (1 : Fin 2)) pt.1 1 = 0
        rw [FunOnFinite.linearMap_apply_apply]
        simp [pt]
      change p (coord1 (faceMap (1 : Fin 2) pt)) = x₀
      rw [hcoord, p.source]
    rw [h0, h1, sub_eq_add_neg]
  classical
  let pick : C(Δ 0, X) → C(Δ 1, X) := fun σ => Classical.choose (hpath σ)
  let d : FreeChain X 1 := ∑ σ ∈ b.support, Finsupp.single (pick σ) (b σ)
  refine ⟨d, ?_⟩
  have hd : freeDiff X 0 d =
      ∑ σ ∈ b.support, (b σ) • (Finsupp.single σ 1 - Finsupp.single σ₀ 1) := by
    simp only [d, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hspec := Classical.choose_spec (hpath σ)
    have hsm : Finsupp.single (pick σ) (b σ) = (b σ) • Finsupp.single (pick σ) 1 := by
      simp [Finsupp.smul_single]
    rw [hsm, map_zsmul, hspec]
  rw [hd]
  have hsplit :
      (∑ σ ∈ b.support, (b σ) • (Finsupp.single σ 1 - Finsupp.single σ₀ 1)) =
        (∑ σ ∈ b.support, Finsupp.single σ (b σ)) -
          (∑ σ ∈ b.support, b σ) • Finsupp.single σ₀ 1 := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.sum_smul]
  rw [hsplit]
  have hsum_b : ∑ σ ∈ b.support, Finsupp.single σ (b σ) = b := Finsupp.sum_single b
  have haug_b : ∑ σ ∈ b.support, b σ = aug X b := by
    simp [aug, Finsupp.lsum_apply, Finsupp.sum]
  rw [hsum_b, haug_b, hb, zero_smul, sub_zero]

private lemma pathConnectedSpace_of_singH0_iso_int (X : TopCat.{0})
    (h0 : Nonempty (singH X 0 ≅ ModuleCat.of ℤ ℤ)) :
    PathConnectedSpace X := by
  obtain ⟨e0⟩ := h0
  let iso0 : (∐ fun _ : ZerothHomotopy X => ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ ℤ :=
    (TopCat.singularHomology₀Iso X (ModuleCat.of ℤ ℤ)).symm ≪≫ e0
  let isoF : ModuleCat.of ℤ (ZerothHomotopy X →₀ ℤ) ≅ ModuleCat.of ℤ ℤ :=
    ((ModuleCat.finsuppCoconeIsColimit ℤ ℤ (ZerothHomotopy X)).coconePointUniqueUpToIso
      (coproductIsCoproduct _)) ≪≫ iso0
  let φ : (ZerothHomotopy X →₀ ℤ) ≃ₗ[ℤ] ℤ := isoF.toLinearEquiv
  have hne : Nonempty (ZerothHomotopy X) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h01 : (0 : ℤ) = 1 := by
      have _ : Subsingleton (ZerothHomotopy X →₀ ℤ) := inferInstance
      have h := congrArg φ (Subsingleton.elim (φ.symm 0) (φ.symm 1))
      simp at h
    omega
  have hsub : Subsingleton (ZerothHomotopy X) := by
    constructor
    intro a b
    by_contra hab
    let p : ℤ := φ (Finsupp.single a 1)
    let q : ℤ := φ (Finsupp.single b 1)
    have hp : p ≠ 0 := by
      intro h
      have := φ.injective (h.trans (map_zero φ).symm)
      exact (Finsupp.single_ne_zero.mpr one_ne_zero) this
    let v : ZerothHomotopy X →₀ ℤ := q • Finsupp.single a 1 - p • Finsupp.single b 1
    have hv0 : φ v = 0 := by
      simp only [v, map_sub, map_zsmul, smul_eq_mul, p, q]
      ring
    have hv : v = 0 := φ.injective (hv0.trans (map_zero φ).symm)
    have hvb : v b = 0 := by rw [hv]; rfl
    simp [v, hab] at hvb
    exact hp hvb
  obtain ⟨q₀⟩ := hne
  obtain ⟨x₀, _⟩ := Quot.exists_rep q₀
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  have hq : (Quotient.mk (pathSetoid X) x : ZerothHomotopy X) =
      Quotient.mk (pathSetoid X) y := hsub.elim _ _
  exact Quotient.exact hq

/-! ### Part 3: Affine barycentric subdivision `sd` and chain homotopy `T` -/

private abbrev AffSimp (m n : ℕ) := Fin (n + 1) → Δ m

private abbrev AffChain (m n : ℕ) := AffSimp m n →₀ ℤ

private def affEvalPt {m n : ℕ} (v : AffSimp m n) (t : Δ n) : Δ m :=
  ⟨fun r => ∑ i : Fin (n + 1), t.1 i * (v i).1 r,
   fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 r),
   by
     rw [Finset.sum_comm]
     calc
       ∑ i : Fin (n + 1), ∑ r : Fin (m + 1), t.1 i * (v i).1 r
           = ∑ i : Fin (n + 1), t.1 i * ∑ r : Fin (m + 1), (v i).1 r := by
             refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
       _ = ∑ i : Fin (n + 1), t.1 i := by
             refine Finset.sum_congr rfl fun i _ => by rw [(v i).2.2, mul_one]
       _ = 1 := t.2.2⟩

private noncomputable def affMap {m n : ℕ} (v : AffSimp m n) : C(Δ n, Δ m) :=
  ⟨affEvalPt v, Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _⟩

private lemma affMap_comp_affMap {k m n : ℕ} (u : AffSimp k m) (v : AffSimp m n) :
    (affMap u).comp (affMap v) = affMap (fun i => affEvalPt u (v i)) := by
  ext t r
  change ∑ j : Fin (m + 1), (∑ i : Fin (n + 1), t.1 i * (v i).1 j) * (u j).1 r =
    ∑ i : Fin (n + 1), t.1 i * (∑ j : Fin (m + 1), (v i).1 j * (u j).1 r)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma affMap_comp_faceMap {m n : ℕ} (v : AffSimp m (n + 1)) (i : Fin (n + 2)) :
    (affMap v).comp (faceMap i) = affMap (fun j => v (Fin.succAbove i j)) := by
  ext t r
  change ∑ k : Fin (n + 2),
      FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i) t.1 k * (v k).1 r =
    ∑ j : Fin (n + 1), t.1 j * (v (Fin.succAbove i j)).1 r
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.succAbove i)
    (fun j _ => Finset.mem_univ (Fin.succAbove i j))]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

private def stdVerts (n : ℕ) : AffSimp n n :=
  fun i => ⟨Pi.single i (1 : ℝ),
    fun r => by by_cases h : r = i <;> simp [h],
    by simp⟩

private lemma affMap_stdVerts (n : ℕ) : affMap (stdVerts n) = ContinuousMap.id (Δ n) := by
  ext t r
  change ∑ i : Fin (n + 1), t.1 i * ((Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) r) = t.1 r
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir
    simp [Pi.single_eq_of_ne (Ne.symm hir)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private noncomputable def barycenter (n : ℕ) : Δ n :=
  ⟨fun _ => (1 : ℝ) / ((n : ℝ) + 1),
   fun _ => by positivity,
   by
     simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
     push_cast
     field_simp⟩

private noncomputable def affEval {m n : ℕ} : AffChain m n →ₗ[ℤ] FreeChain (Δ m) n :=
  Finsupp.lsum ℤ fun v => Finsupp.lsingle (affMap v)

@[simp]
private lemma affEval_single {m n : ℕ} (v : AffSimp m n) (a : ℤ) :
    affEval (Finsupp.single v a) = Finsupp.single (affMap v) a := by
  simp [affEval]

private noncomputable def affDiff {m n : ℕ} : AffChain m (n + 1) →ₗ[ℤ] AffChain m n :=
  Finsupp.lsum ℤ fun v =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • Finsupp.lsingle (fun j => v (Fin.succAbove i j))

@[simp]
private lemma affDiff_single {m n : ℕ} (v : AffSimp m (n + 1)) (a : ℤ) :
    affDiff (Finsupp.single v a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • Finsupp.single (fun j => v (Fin.succAbove i j)) a := by
  simp only [affDiff, Finsupp.lsum_single, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply]

private lemma freeDiff_affEval {m n : ℕ} (c : AffChain m (n + 1)) :
    freeDiff (Δ m) n (affEval c) = affEval (affDiff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp only [affEval_single, freeDiff_single, affDiff_single, map_sum, map_zsmul,
      affMap_comp_faceMap]

private noncomputable def affPush {k m n : ℕ} (u : AffSimp k m) :
    AffChain m n →ₗ[ℤ] AffChain k n :=
  Finsupp.lsum ℤ fun v => Finsupp.lsingle (fun i => affEvalPt u (v i))

@[simp]
private lemma affPush_single {k m n : ℕ} (u : AffSimp k m) (v : AffSimp m n) (a : ℤ) :
    affPush u (Finsupp.single v a) = Finsupp.single (fun i => affEvalPt u (v i)) a := by
  simp [affPush]

private lemma affEval_affPush {k m n : ℕ} (u : AffSimp k m) (c : AffChain m n) :
    affEval (affPush u c) = freeMap (affMap u) n (affEval c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp [affMap_comp_affMap]

private lemma affDiff_affPush {k m n : ℕ} (u : AffSimp k m) (c : AffChain m (n + 1)) :
    affDiff (affPush u c) = affPush u (affDiff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp only [affPush_single, affDiff_single, map_sum, map_zsmul]

private lemma affPush_comp {r k m n : ℕ} (w : AffSimp r k) (u : AffSimp k m)
    (c : AffChain m n) :
    affPush w (affPush u c) = affPush (fun i => affEvalPt w (u i)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp only [affPush_single]
    congr 1
    funext i
    have h := congrArg (fun f => f (v i)) (affMap_comp_affMap w u)
    exact h

private lemma affPush_stdVerts {m n : ℕ} (c : AffChain m n) :
    affPush (stdVerts m) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp only [affPush_single]
    congr 1
    funext i
    have h := congrArg (fun f => f (v i)) (affMap_stdVerts m)
    exact h

private lemma affEvalPt_stdVerts_succAbove {n : ℕ} (i : Fin (n + 2)) (x : Δ n) :
    affEvalPt (fun j => stdVerts (n + 1) (Fin.succAbove i j)) x = faceMap i x := by
  have h := congrArg (fun f => f x) (affMap_comp_faceMap (stdVerts (n + 1)) i)
  rw [affMap_stdVerts] at h
  exact h.symm

private lemma alternating_double_sum_zero {G : Type*} [AddCommGroup G] {n : ℕ}
    (F : Fin (n + 3) → Fin (n + 2) → G)
    (hsim : ∀ (i : Fin (n + 2)) (j : Fin (n + 2)), i ≤ j →
      F j.succ i = F i.castSucc j) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (i.val + j.val)) • F i j) = 0 := by
  let P : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p => p.1.val ≤ p.2.val
  let Q : Finset (Fin (n + 3) × Fin (n + 2)) :=
    Finset.univ.filter fun p => p.2.val < p.1.val
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have hunion : P ∪ Q = Finset.univ := by
    ext p
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.sum_product', Finset.univ_product_univ, ← hunion, Finset.sum_union hdisj]
  have hbij :
      (∑ p ∈ Q, ((-1 : ℤ) ^ (p.1.val + p.2.val)) • F p.1 p.2) =
        - ∑ p ∈ P, ((-1 : ℤ) ^ (p.1.val + p.2.val)) • F p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        intro h0; rw [h0] at hp; exact Nat.not_lt_zero _ hp)))
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      ext
      · have h1 := congrArg Fin.val heq.2
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Fin.val_pred] at h1
        omega
      · have h2 := congrArg Fin.val heq.1
        simpa using h2
    · intro q hq
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2.succ, q.1.castLT (by omega)), ?_, ?_⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castLT]
        omega
      · ext <;> simp
    · intro p hp
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p.1 ≠ 0 := by intro h0; rw [h0] at hp; exact Nat.not_lt_zero _ hp
      let j : Fin (n + 2) := p.1.pred hp1
      have hj : j.succ = p.1 := Fin.succ_pred p.1 hp1
      have hle : p.2 ≤ j := by
        change p.2.val ≤ j.val
        simp only [j, Fin.val_pred]
        omega
      have hF : F p.1 p.2 = F p.2.castSucc j := by
        rw [← hj]
        exact hsim p.2 j hle
      rw [hF]
      have hpow : (-1 : ℤ) ^ (p.1.val + p.2.val) = -((-1 : ℤ) ^ (p.2.castSucc.val + j.val)) := by
        have hval : p.1.val + p.2.val = (p.2.castSucc.val + j.val) + 1 := by
          simp only [Fin.val_castSucc, j, Fin.val_pred]
          omega
        rw [hval, pow_succ, mul_neg_one]
      rw [hpow, neg_zsmul]
  rw [hbij, add_neg_cancel]

private lemma succAbove_succAbove_of_le {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (k : Fin (n + 1)) :
    Fin.succAbove i.castSucc (Fin.succAbove j k) = Fin.succAbove j.succ (Fin.succAbove i k) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> simp_all <;> omega

private lemma affDiff_affDiff {m n : ℕ} (c : AffChain m (n + 2)) :
    affDiff (affDiff c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    simp only [affDiff_single, map_sum, map_zsmul]
    simp_rw [Finset.smul_sum, smul_smul]
    have hpow : ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
        (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val = (-1 : ℤ) ^ (i.val + j.val) := fun i j =>
      (pow_add (-1 : ℤ) i.val j.val).symm
    simp_rw [hpow]
    refine alternating_double_sum_zero
      (fun i j => Finsupp.single (fun k => v (Fin.succAbove i (Fin.succAbove j k))) a) ?_
    intro i j hij
    congr 1
    funext k
    congr 1
    exact (succAbove_succAbove_of_le hij k).symm

private noncomputable def cone {m n : ℕ} (b : Δ m) : AffChain m n →ₗ[ℤ] AffChain m (n + 1) :=
  Finsupp.lsum ℤ fun v => Finsupp.lsingle (Fin.cons b v)

@[simp]
private lemma cone_single {m n : ℕ} (b : Δ m) (v : AffSimp m n) (a : ℤ) :
    cone b (Finsupp.single v a) = Finsupp.single (Fin.cons b v) a := by
  simp [cone]

private lemma affDiff_cone_zero {m : ℕ} (b : Δ m) (v : AffSimp m 0) (a : ℤ) :
    affDiff (cone b (Finsupp.single v a)) =
      Finsupp.single v a - Finsupp.single (fun _ => b) a := by
  rw [cone_single, affDiff_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    sub_eq_add_neg]
  have h0 : (fun j : Fin 1 => (Fin.cons b v : AffSimp m 1) (Fin.succAbove (0 : Fin 2) j)) = v := by
    funext j; fin_cases j; rfl
  have h1 : (fun j : Fin 1 => (Fin.cons b v : AffSimp m 1) (Fin.succAbove (1 : Fin 2) j)) = fun _ => b := by
    funext j; fin_cases j; rfl
  rw [h0, h1]

private lemma affDiff_cone_succ {m n : ℕ} (b : Δ m) (c : AffChain m (n + 1)) :
    affDiff (cone b c) = c - cone b (affDiff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v a =>
    rw [cone_single, affDiff_single, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, affDiff_single, map_sum, map_zsmul, cone_single, sub_eq_add_neg]
    have h0 : (fun j : Fin (n + 2) => (Fin.cons b v : AffSimp m (n + 2))
        (Fin.succAbove (0 : Fin (n + 3)) j)) = v := by
      funext j; simp
    rw [h0]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (fun j : Fin (n + 2) => (Fin.cons b v : AffSimp m (n + 2))
        (Fin.succAbove i.succ j)) =
        Fin.cons b (fun j => v (Fin.succAbove i j)) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        have h0' : Fin.succAbove i.succ (0 : Fin (n + 2)) = 0 := by
          ext; simp [Fin.succAbove]
        rw [h0', Fin.cons_zero, Fin.cons_zero]
      | succ k =>
        have hs' : Fin.succAbove i.succ k.succ = (Fin.succAbove i k).succ := by
          ext; simp [Fin.succAbove]; split_ifs <;> simp_all
        rw [hs', Fin.cons_succ, Fin.cons_succ]
    rw [hi]

private noncomputable def sdUniv : (n : ℕ) → AffChain n n
  | 0 => Finsupp.single (stdVerts 0) 1
  | n + 1 =>
    cone (barycenter (n + 1))
      (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        affPush (fun j => stdVerts (n + 1) (Fin.succAbove i j)) (sdUniv n))

private lemma affDiff_sdUniv : ∀ n : ℕ,
    affDiff (sdUniv (n + 1)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        affPush (fun j => stdVerts (n + 1) (Fin.succAbove i j)) (sdUniv n) := by
  intro n
  cases n with
  | zero =>
    dsimp only [sdUniv]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      affPush_single, map_add, map_neg, affDiff_cone_zero]
    abel
  | succ m =>
    rw [sdUniv, affDiff_cone_succ]
    have hzero :
        affDiff (∑ i : Fin (m + 3), ((-1 : ℤ) ^ i.val) •
          affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j)) (sdUniv (m + 1))) = 0 := by
      simp only [map_sum, map_zsmul, affDiff_affPush, affDiff_sdUniv m]
      simp_rw [Finset.smul_sum, smul_smul, affPush_comp]
      have hpow : ∀ (i : Fin (m + 3)) (j : Fin (m + 2)),
          (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val = (-1 : ℤ) ^ (i.val + j.val) := fun i j =>
        (pow_add (-1 : ℤ) i.val j.val).symm
      simp_rw [hpow]
      refine alternating_double_sum_zero
        (fun i j => affPush (fun k => affEvalPt (fun r => stdVerts (m + 2) (Fin.succAbove i r))
          (stdVerts (m + 1) (Fin.succAbove j k))) (sdUniv m)) ?_
      intro i j hij
      congr 2
      funext k
      have heval : ∀ (a : Fin (m + 3)) (b : Fin (m + 2)),
          affEvalPt (fun r => stdVerts (m + 2) (Fin.succAbove a r)) (stdVerts (m + 1) b) =
            stdVerts (m + 2) (Fin.succAbove a b) := by
        intro a b
        ext r
        change ∑ q : Fin (m + 2), ((Pi.single b (1 : ℝ) : Fin (m + 2) → ℝ) q) *
          (stdVerts (m + 2) (Fin.succAbove a q)).1 r = (stdVerts (m + 2) (Fin.succAbove a b)).1 r
        rw [Finset.sum_eq_single b]
        · simp
        · intro q _ hqb; simp [Pi.single_eq_of_ne hqb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [heval, heval, succAbove_succAbove_of_le hij]
    change _ - cone (barycenter (m + 2))
      (affDiff (∑ i : Fin (m + 3), ((-1 : ℤ) ^ i.val) •
        affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j)) (sdUniv (m + 1)))) = _
    rw [hzero, map_zero, sub_zero]

private noncomputable def hUniv : (n : ℕ) → AffChain n (n + 1)
  | 0 => 0
  | n + 1 =>
    cone (barycenter (n + 1))
      (Finsupp.single (stdVerts (n + 1)) 1 - sdUniv (n + 1) -
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
          affPush (fun j => stdVerts (n + 1) (Fin.succAbove i j)) (hUniv n))

private lemma affDiff_hUniv : ∀ n : ℕ,
    affDiff (hUniv (n + 1)) +
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        affPush (fun j => stdVerts (n + 1) (Fin.succAbove i j)) (hUniv n) =
      Finsupp.single (stdVerts (n + 1)) 1 - sdUniv (n + 1) := by
  intro n
  induction n with
  | zero =>
    dsimp only [hUniv]
    simp only [map_zero, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
    rw [affDiff_cone_succ]
    have hbd : affDiff (Finsupp.single (stdVerts 1) 1 - sdUniv 1) = 0 := by
      rw [map_sub, affDiff_sdUniv 0, affDiff_single]
      have hEq :
          (∑ i : Fin 2, ((-1 : ℤ) ^ i.val) •
            affPush (fun j => stdVerts 1 (Fin.succAbove i j)) (sdUniv 0)) =
            ∑ i : Fin 2, ((-1 : ℤ) ^ i.val) •
              Finsupp.single (fun j => stdVerts 1 (Fin.succAbove i j)) 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [sdUniv, affPush_single]
        congr 1
        funext j
        fin_cases j
        ext r
        simp [affEvalPt, stdVerts]
      rw [hEq, sub_self]
    rw [hbd, map_zero, sub_zero]
  | succ m ih =>
    rw [hUniv, affDiff_cone_succ]
    have hbd :
        affDiff (Finsupp.single (stdVerts (m + 2)) 1 - sdUniv (m + 2) -
          ∑ i : Fin (m + 3), ((-1 : ℤ) ^ i.val) •
            affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j)) (hUniv (m + 1))) = 0 := by
      simp only [map_sub, map_sum, map_zsmul, affDiff_affPush, affDiff_sdUniv (m + 1), affDiff_single]
      have hih :
          ∀ i : Fin (m + 3),
            affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j)) (affDiff (hUniv (m + 1))) =
              affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j))
                (Finsupp.single (stdVerts (m + 1)) 1 - sdUniv (m + 1)) -
              ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
                affPush (fun r => stdVerts (m + 2) (Fin.succAbove i r))
                  (affPush (fun k => stdVerts (m + 1) (Fin.succAbove j k)) (hUniv m)) := by
        intro i
        have h' : affDiff (hUniv (m + 1)) =
            (Finsupp.single (stdVerts (m + 1)) 1 - sdUniv (m + 1)) -
              ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
                affPush (fun k => stdVerts (m + 1) (Fin.succAbove j k)) (hUniv m) :=
          eq_sub_of_add_eq ih
        rw [h', map_sub, map_sum]
        simp only [map_zsmul]
      simp_rw [hih, smul_sub, Finset.sum_sub_distrib, map_sub, smul_sub, Finset.sum_sub_distrib]
      have hstd : ∀ i : Fin (m + 3),
          affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j))
            (Finsupp.single (stdVerts (m + 1)) 1) =
            Finsupp.single (fun j => stdVerts (m + 2) (Fin.succAbove i j)) 1 := by
        intro i
        rw [affPush_single]
        congr 1
        funext j
        ext r
        change ∑ q : Fin (m + 2), ((Pi.single j (1 : ℝ) : Fin (m + 2) → ℝ) q) *
          (stdVerts (m + 2) (Fin.succAbove i q)).1 r = (stdVerts (m + 2) (Fin.succAbove i j)).1 r
        rw [Finset.sum_eq_single j]
        · simp
        · intro q _ hqj; simp [Pi.single_eq_of_ne hqj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hstd]
      have hdouble :
          (∑ i : Fin (m + 3), ((-1 : ℤ) ^ i.val) •
            ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) •
              affPush (fun r => stdVerts (m + 2) (Fin.succAbove i r))
                (affPush (fun k => stdVerts (m + 1) (Fin.succAbove j k)) (hUniv m))) = 0 := by
        simp only [Finset.smul_sum, smul_smul, affPush_comp]
        have hpow : ∀ (i : Fin (m + 3)) (j : Fin (m + 2)),
            (-1 : ℤ) ^ i.val * (-1 : ℤ) ^ j.val = (-1 : ℤ) ^ (i.val + j.val) := fun i j =>
          (pow_add (-1 : ℤ) i.val j.val).symm
        simp_rw [hpow]
        refine alternating_double_sum_zero
          (fun i j => affPush (fun k => affEvalPt (fun r => stdVerts (m + 2) (Fin.succAbove i r))
            (stdVerts (m + 1) (Fin.succAbove j k))) (hUniv m)) ?_
        intro i j hij
        congr 2
        funext k
        have heval : ∀ (a : Fin (m + 3)) (b : Fin (m + 2)),
            affEvalPt (fun r => stdVerts (m + 2) (Fin.succAbove a r)) (stdVerts (m + 1) b) =
              stdVerts (m + 2) (Fin.succAbove a b) := by
          intro a b
          ext r
          change ∑ q : Fin (m + 2), ((Pi.single b (1 : ℝ) : Fin (m + 2) → ℝ) q) *
            (stdVerts (m + 2) (Fin.succAbove a q)).1 r = (stdVerts (m + 2) (Fin.succAbove a b)).1 r
          rw [Finset.sum_eq_single b]
          · simp
          · intro q _ hqb; simp [Pi.single_eq_of_ne hqb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [heval, heval, succAbove_succAbove_of_le hij]
      rw [hdouble, sub_zero]
      abel
    change (_ - cone (barycenter (m + 2))
      (affDiff (Finsupp.single (stdVerts (m + 2)) 1 - sdUniv (m + 2) -
        ∑ i : Fin (m + 3), ((-1 : ℤ) ^ i.val) •
          affPush (fun j => stdVerts (m + 2) (Fin.succAbove i j)) (hUniv (m + 1))))) + _ = _
    rw [hbd, map_zero, sub_zero, sub_add_cancel]

/-! ### Part 4: Diameter shrink of barycentric subdivision -/

private lemma dist_le_of_coord_bound {m : ℕ} {x y : Δ m} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ r : Fin (m + 1), |x.1 r - y.1 r| ≤ D) : dist x y ≤ D := by
  change dist x.1 y.1 ≤ D
  rw [dist_pi_le_iff hD]
  intro r
  simpa [Real.dist_eq] using h r

private lemma coord_dist_le_dist {m : ℕ} (x y : Δ m) (r : Fin (m + 1)) :
    |x.1 r - y.1 r| ≤ dist x y := by
  change |x.1 r - y.1 r| ≤ dist x.1 y.1
  have h := dist_le_pi_dist x.1 y.1 r
  simpa [Real.dist_eq] using h

private lemma affEvalPt_barycenter_dist {m n : ℕ} (u : AffSimp m n) {D : ℝ} (hD : 0 ≤ D)
    (hu : ∀ i j : Fin (n + 1), dist (u i) (u j) ≤ D) (x : Δ n) :
    dist (affEvalPt u x) (affEvalPt u (barycenter n)) ≤ ((n : ℝ) / ((n : ℝ) + 1)) * D := by
  apply dist_le_of_coord_bound (by positivity)
  intro r
  have hvert : ∀ i : Fin (n + 1),
      |(u i).1 r - (affEvalPt u (barycenter n)).1 r| ≤ ((n : ℝ) / ((n : ℝ) + 1)) * D := by
    intro i
    have hrew : (u i).1 r - (affEvalPt u (barycenter n)).1 r =
        ((1 : ℝ) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), ((u i).1 r - (u j).1 r) := by
      change (u i).1 r - ∑ j : Fin (n + 1), ((1 : ℝ) / ((n : ℝ) + 1)) * (u j).1 r = _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← Finset.mul_sum]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ j : Fin (n + 1), ((u i).1 r - (u j).1 r)| ≤ (n : ℝ) * D := by
      calc
        |∑ j : Fin (n + 1), ((u i).1 r - (u j).1 r)|
            = |∑ j ∈ Finset.univ.erase i, ((u i).1 r - (u j).1 r)| := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
        _ ≤ ∑ j ∈ Finset.univ.erase i, |(u i).1 r - (u j).1 r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, D :=
              Finset.sum_le_sum fun j _ => (coord_dist_le_dist (u i) (u j) r).trans (hu i j)
        _ = (n : ℝ) * D := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
    calc
      (1 : ℝ) / ((n : ℝ) + 1) * |∑ j : Fin (n + 1), ((u i).1 r - (u j).1 r)|
          ≤ (1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) * D) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((n : ℝ) / ((n : ℝ) + 1)) * D := by ring
  have hcomb : (affEvalPt u x).1 r - (affEvalPt u (barycenter n)).1 r =
      ∑ i : Fin (n + 1), x.1 i * ((u i).1 r - (affEvalPt u (barycenter n)).1 r) := by
    change (∑ i : Fin (n + 1), x.1 i * (u i).1 r) - (affEvalPt u (barycenter n)).1 r = _
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.2.2, one_mul]
  rw [hcomb]
  calc
    |∑ i : Fin (n + 1), x.1 i * ((u i).1 r - (affEvalPt u (barycenter n)).1 r)|
        ≤ ∑ i : Fin (n + 1), |x.1 i * ((u i).1 r - (affEvalPt u (barycenter n)).1 r)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (n + 1), x.1 i * |(u i).1 r - (affEvalPt u (barycenter n)).1 r| := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (x.2.1 i)]
    _ ≤ ∑ i : Fin (n + 1), x.1 i * (((n : ℝ) / ((n : ℝ) + 1)) * D) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hvert i) (x.2.1 i)
    _ = ((n : ℝ) / ((n : ℝ) + 1)) * D := by
          rw [← Finset.sum_mul, x.2.2, one_mul]

private lemma affEvalPt_dist_le {m n : ℕ} (v : AffSimp m n) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ i j : Fin (n + 1), dist (v i) (v j) ≤ D) (x y : Δ n) :
    dist (affEvalPt v x) (affEvalPt v y) ≤ D := by
  apply dist_le_of_coord_bound hD
  intro r
  have hdiff : (affEvalPt v x).1 r - (affEvalPt v y).1 r =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * ((v i).1 r - (v j).1 r) := by
    have h1 : (affEvalPt v x).1 r = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * (v i).1 r := by
      change ∑ i : Fin (n + 1), x.1 i * (v i).1 r = _
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        x.1 i * (v i).1 r = x.1 i * (∑ j : Fin (n + 1), y.1 j) * (v i).1 r := by rw [y.2.2, mul_one]
        _ = ∑ j : Fin (n + 1), x.1 i * y.1 j * (v i).1 r := by
          rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : (affEvalPt v y).1 r = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * (v j).1 r := by
      change ∑ j : Fin (n + 1), y.1 j * (v j).1 r = _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        y.1 j * (v j).1 r = (∑ i : Fin (n + 1), x.1 i) * y.1 j * (v j).1 r := by rw [x.2.2, one_mul]
        _ = ∑ i : Fin (n + 1), x.1 i * y.1 j * (v j).1 r := by
          rw [Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc
    |∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * ((v i).1 r - (v j).1 r)|
        ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |x.1 i * y.1 j * ((v i).1 r - (v j).1 r)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * |(v i).1 r - (v j).1 r| := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (x.2.1 i) (y.2.1 j))]
    _ ≤ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x.1 i * y.1 j * D :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((coord_dist_le_dist (v i) (v j) r).trans (hv i j))
              (mul_nonneg (x.2.1 i) (y.2.1 j))
    _ = D := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, y.2.2, mul_one, x.2.2, one_mul]

private lemma mem_support_affPush {k m n : ℕ} (u : AffSimp k m) (c : AffChain m n)
    {w : AffSimp k n} (hw : w ∈ (affPush u c).support) :
    ∃ v ∈ c.support, w = fun i => affEvalPt u (v i) := by
  classical
  have hsum : affPush u c = ∑ v ∈ c.support, Finsupp.single (fun i => affEvalPt u (v i)) (c v) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, affPush_single]
  rw [hsum] at hw
  obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  exact ⟨v, hv, Finset.mem_singleton.mp (Finsupp.support_single_subset hvw)⟩

private lemma mem_support_cone {m n : ℕ} (b : Δ m) (c : AffChain m n)
    {w : AffSimp m (n + 1)} (hw : w ∈ (cone b c).support) :
    ∃ v ∈ c.support, w = Fin.cons b v := by
  classical
  have hsum : cone b c = ∑ v ∈ c.support, Finsupp.single (Fin.cons b v) (c v) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, cone_single]
  rw [hsum] at hw
  obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  exact ⟨v, hv, Finset.mem_singleton.mp (Finsupp.support_single_subset hvw)⟩

private lemma sdUniv_diam_bound : ∀ (n : ℕ) (v : AffSimp n n),
    v ∈ (sdUniv n).support →
    ∀ (m : ℕ) (u : AffSimp m n) (D : ℝ), 0 ≤ D →
      (∀ i j : Fin (n + 1), dist (u i) (u j) ≤ D) →
      ∀ a b : Fin (n + 1),
        dist (affEvalPt u (v a)) (affEvalPt u (v b)) ≤ ((n : ℝ) / ((n : ℝ) + 1)) * D := by
  intro n
  induction n with
  | zero =>
    intro v _ m u D _ _ a b
    fin_cases a; fin_cases b
    simp [dist_self]
  | succ k ih =>
    intro v hv m u D hD hu a b
    obtain ⟨v', hv', rfl⟩ := mem_support_cone (barycenter (k + 1)) _ hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv')
    have hvi' : v' ∈ (affPush (fun j => stdVerts (k + 1) (Fin.succAbove i j)) (sdUniv k)).support :=
      Finsupp.support_smul hvi
    obtain ⟨z, hz, rfl⟩ := mem_support_affPush _ (sdUniv k) hvi'
    have hcomp : ∀ r : Fin (k + 1),
        affEvalPt u (affEvalPt (fun j => stdVerts (k + 1) (Fin.succAbove i j)) (z r)) =
          affEvalPt (fun j => u (Fin.succAbove i j)) (z r) := by
      intro r
      have h1 : affEvalPt u (affEvalPt (fun j => stdVerts (k + 1) (Fin.succAbove i j)) (z r)) =
          affEvalPt (fun j => affEvalPt u (stdVerts (k + 1) (Fin.succAbove i j))) (z r) :=
        congrArg (fun f => f (z r))
          (affMap_comp_affMap u (fun j => stdVerts (k + 1) (Fin.succAbove i j)))
      rw [h1]
      congr 1
      funext j
      ext q
      change ∑ p : Fin (k + 2), ((Pi.single (Fin.succAbove i j) (1 : ℝ) : Fin (k + 2) → ℝ) p) *
        (u p).1 q = (u (Fin.succAbove i j)).1 q
      rw [Finset.sum_eq_single (Fin.succAbove i j)]
      · simp
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => simp [dist_self]; positivity
      | succ b' =>
        rw [Fin.cons_zero, Fin.cons_succ, dist_comm]
        exact affEvalPt_barycenter_dist u hD hu _
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        rw [Fin.cons_succ, Fin.cons_zero]
        exact affEvalPt_barycenter_dist u hD hu _
      | succ b' =>
        rw [Fin.cons_succ, Fin.cons_succ, hcomp a', hcomp b']
        have hstep := ih z hz m (fun j => u (Fin.succAbove i j)) D hD
          (fun p q => hu _ _) a' b'
        have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_right hfrac hD)

/-! ### Part 5: Subdivision operator `sdOp`, homotopy `hOp`, and Lebesgue-number splitting -/

private noncomputable def sdOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    FreeChain X n →ₗ[ℤ] FreeChain X n :=
  Finsupp.lsum ℤ fun σ => LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (freeMap σ n (affEval (sdUniv n)))

private noncomputable def hOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    FreeChain X n →ₗ[ℤ] FreeChain X (n + 1) :=
  Finsupp.lsum ℤ fun σ => LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (freeMap σ (n + 1) (affEval (hUniv n)))

private lemma sdOp_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Δ n, X)) (a : ℤ) :
    sdOp X n (Finsupp.single σ a) = a • freeMap σ n (affEval (sdUniv n)) := by
  simp [sdOp]

private lemma hOp_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Δ n, X)) (a : ℤ) :
    hOp X n (Finsupp.single σ a) = a • freeMap σ (n + 1) (affEval (hUniv n)) := by
  simp [hOp]

private lemma freeDiff_sdOp (X : Type) [TopologicalSpace X] (n : ℕ) (c : FreeChain X (n + 1)) :
    freeDiff X n (sdOp X (n + 1) c) = sdOp X n (freeDiff X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    rw [sdOp_single, freeDiff_single, map_zsmul, freeDiff_freeMap, freeDiff_affEval,
      affDiff_sdUniv, map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, sdOp_single, affEval_affPush, ← freeMap_comp,
      smul_comm]
    congr 2
    have hmap : σ.comp (affMap (fun j => stdVerts (n + 1) (Fin.succAbove i j))) =
        σ.comp (faceMap i) := by
      congr 1
      rw [← affMap_comp_faceMap (stdVerts (n + 1)) i, affMap_stdVerts]
      rfl
    rw [hmap]

private lemma homotopy_sdOp (X : Type) [TopologicalSpace X] (n : ℕ) (c : FreeChain X (n + 1)) :
    freeDiff X (n + 1) (hOp X (n + 1) c) + hOp X n (freeDiff X n c) = c - sdOp X (n + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc
      (freeDiff X (n + 1) (hOp X (n + 1) x) + freeDiff X (n + 1) (hOp X (n + 1) y)) +
          (hOp X n (freeDiff X n x) + hOp X n (freeDiff X n y))
          = (freeDiff X (n + 1) (hOp X (n + 1) x) + hOp X n (freeDiff X n x)) +
              (freeDiff X (n + 1) (hOp X (n + 1) y) + hOp X n (freeDiff X n y)) := by abel
      _ = (x - sdOp X (n + 1) x) + (y - sdOp X (n + 1) y) := by rw [hx, hy]
      _ = (x + y) - (sdOp X (n + 1) x + sdOp X (n + 1) y) := by abel
  | single σ a =>
    rw [hOp_single, freeDiff_single, sdOp_single, map_zsmul, freeDiff_freeMap, freeDiff_affEval,
      map_sum]
    have hterm :
        (∑ i : Fin (n + 2), hOp X n (((-1 : ℤ) ^ i.val) • Finsupp.single (σ.comp (faceMap i)) a)) =
          a • freeMap σ (n + 1) (affEval
            (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
              affPush (fun j => stdVerts (n + 1) (Fin.succAbove i j)) (hUniv n))) := by
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul, map_zsmul, hOp_single, affEval_affPush, ← freeMap_comp, smul_comm]
      congr 2
      have hmap : σ.comp (affMap (fun j => stdVerts (n + 1) (Fin.succAbove i j))) =
          σ.comp (faceMap i) := by
        congr 1
        rw [← affMap_comp_faceMap (stdVerts (n + 1)) i, affMap_stdVerts]
        rfl
      rw [hmap]
    rw [hterm, ← smul_add, ← map_add, ← map_add, affDiff_hUniv n, map_sub, map_sub, smul_sub,
      affEval_single, affMap_stdVerts, freeMap_single]
    simp [Finsupp.smul_single]

private lemma sdOp_iter_homologous {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : FreeChain X (n + 1)) (hz : freeDiff X n z = 0) (k : ℕ) :
    ∃ c : FreeChain X (n + 2), z - (sdOp X (n + 1))^[k] z = freeDiff X (n + 1) c := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hz_iter : freeDiff X n ((sdOp X (n + 1))^[k] z) = 0 := by
      clear hc c
      induction k with
      | zero => exact hz
      | succ j ihj =>
        rw [Function.iterate_succ_apply', freeDiff_sdOp, ihj, map_zero]
    have hstep := homotopy_sdOp X n ((sdOp X (n + 1))^[k] z)
    rw [hz_iter, map_zero, add_zero] at hstep
    refine ⟨c + hOp X (n + 1) ((sdOp X (n + 1))^[k] z), ?_⟩
    rw [Function.iterate_succ_apply', map_add, ← hc, hstep]
    abel

private lemma sdOp_aff_iter_support (n : ℕ) (k : ℕ) :
    ∀ (τ : C(Δ n, Δ n)), τ ∈ ((sdOp (Δ n) n)^[k] (Finsupp.single (ContinuousMap.id (Δ n)) 1)).support →
      ∃ u : AffSimp n n, τ = affMap u ∧
        ∀ i j : Fin (n + 1), dist (u i) (u j) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ k := by
  induction k with
  | zero =>
    intro τ hτ
    simp only [Function.iterate_zero, id_eq] at hτ
    have hτ' : τ = ContinuousMap.id (Δ n) :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    subst hτ'
    refine ⟨stdVerts n, (affMap_stdVerts n).symm, fun i j => ?_⟩
    rw [pow_zero]
    apply dist_le_of_coord_bound zero_le_one
    intro r
    have h0i : 0 ≤ (stdVerts n i).1 r := (stdVerts n i).2.1 r
    have h1i : (stdVerts n i).1 r ≤ 1 := by
      have := Finset.single_le_sum (fun q _ => (stdVerts n i).2.1 q) (Finset.mem_univ r)
      linarith [(stdVerts n i).2.2]
    have h0j : 0 ≤ (stdVerts n j).1 r := (stdVerts n j).2.1 r
    have h1j : (stdVerts n j).1 r ≤ 1 := by
      have := Finset.single_le_sum (fun q _ => (stdVerts n j).2.1 q) (Finset.mem_univ r)
      linarith [(stdVerts n j).2.2]
    rw [abs_le]
    constructor <;> linarith
  | succ k ih =>
    intro τ hτ
    classical
    rw [Function.iterate_succ_apply'] at hτ
    set prev := (sdOp (Δ n) n)^[k] (Finsupp.single (ContinuousMap.id (Δ n)) 1)
    have hsum : sdOp (Δ n) n prev =
        ∑ σ ∈ prev.support, (prev σ) • freeMap σ n (affEval (sdUniv n)) := by
      conv_lhs => rw [← Finsupp.sum_single prev]
      simp only [Finsupp.sum, map_sum, sdOp_single]
    rw [hsum] at hτ
    obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
    have hτσ' : τ ∈ (freeMap σ n (affEval (sdUniv n))).support := Finsupp.support_smul hτσ
    have hsum2 : freeMap σ n (affEval (sdUniv n)) =
        ∑ v ∈ (sdUniv n).support, Finsupp.single (σ.comp (affMap v)) (sdUniv n v) := by
      conv_lhs => rw [← Finsupp.sum_single (sdUniv n)]
      simp only [Finsupp.sum, map_sum, affEval_single, freeMap_single]
    rw [hsum2] at hτσ'
    obtain ⟨v, hv, hτv⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτσ')
    have hτv' : τ = σ.comp (affMap v) :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hτv)
    obtain ⟨u, rfl, hu⟩ := ih σ hσ
    refine ⟨fun i => affEvalPt u (v i), ?_, ?_⟩
    · rw [hτv', affMap_comp_affMap]
    · intro a b
      rw [pow_succ']
      exact sdUniv_diam_bound n v hv n u (((n : ℝ) / ((n : ℝ) + 1)) ^ k) (by positivity) hu a b

private lemma freeMap_sdOp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : FreeChain X n) :
    freeMap f n (sdOp X n c) = sdOp Y n (freeMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    simp [sdOp_single, ← freeMap_comp]

private lemma freeMap_sdOp_iter {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (k : ℕ) (c : FreeChain X n) :
    freeMap f n ((sdOp X n)^[k] c) = (sdOp Y n)^[k] (freeMap f n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', freeMap_sdOp, ih]

private lemma exists_small_subdivision {X : Type} [TopologicalSpace X]
    {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = Set.univ)
    (n : ℕ) (z : FreeChain X n) :
    ∃ K : ℕ, ∀ τ ∈ ((sdOp X n)^[K] z).support, Set.range τ ⊆ U ∨ Set.range τ ⊆ W := by
  classical
  have hsingle : ∀ σ : C(Δ n, X), ∃ k : ℕ, ∀ m : ℕ, k ≤ m →
      ∀ τ ∈ ((sdOp X n)^[m] (Finsupp.single σ 1)).support,
        Set.range τ ⊆ U ∨ Set.range τ ⊆ W := by
    intro σ
    have hcomp : IsCompact (Set.univ : Set (Δ n)) := isCompact_univ
    let cover : Bool → Set (Δ n) := fun b => if b then σ ⁻¹' U else σ ⁻¹' W
    have hopen : ∀ b : Bool, IsOpen (cover b) := by
      intro b; cases b <;> simp [cover, hW.preimage σ.continuous, hU.preimage σ.continuous]
    have hsub : (Set.univ : Set (Δ n)) ⊆ ⋃ b : Bool, cover b := by
      intro x _
      have hx : σ x ∈ U ∪ W := by rw [hcov]; trivial
      rcases hx with hxU | hxW
      · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨false, hxW⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp hopen hsub
    have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlim : Filter.Tendsto (fun k : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ k)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ_pos
    refine ⟨k, fun m hm τ hτ => ?_⟩
    have hpush : (sdOp X n)^[m] (Finsupp.single σ 1) =
        freeMap σ n ((sdOp (Δ n) n)^[m] (Finsupp.single (ContinuousMap.id (Δ n)) 1)) := by
      rw [freeMap_sdOp_iter, freeMap_single]
      rfl
    rw [hpush] at hτ
    set base := (sdOp (Δ n) n)^[m] (Finsupp.single (ContinuousMap.id (Δ n)) 1)
    have hsum : freeMap σ n base = ∑ ρ ∈ base.support, Finsupp.single (σ.comp ρ) (base ρ) := by
      conv_lhs => rw [← Finsupp.sum_single base]
      simp only [Finsupp.sum, map_sum, freeMap_single]
    rw [hsum] at hτ
    obtain ⟨ρ, hρ, hτρ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
    have hτρ' : τ = σ.comp ρ :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hτρ)
    obtain ⟨u, rfl, hu⟩ := sdOp_aff_iter_support n m ρ hρ
    have hpow_lt : ((n : ℝ) / ((n : ℝ) + 1)) ^ m < δ := by
      have hdist := hk m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    let x₀ : Δ n := affEvalPt u (stdVerts n 0)
    obtain ⟨b, hb⟩ := hleb x₀ (Set.mem_univ x₀)
    have hrange : Set.range (affMap u) ⊆ cover b := by
      rintro _ ⟨t, rfl⟩
      apply hb
      rw [Metric.mem_ball]
      have hle := affEvalPt_dist_le u (by positivity) hu t (stdVerts n 0)
      exact hle.trans_lt hpow_lt
    cases b with
    | true =>
      left
      rintro _ ⟨t, rfl⟩
      rw [hτρ']
      exact hrange ⟨t, rfl⟩
    | false =>
      right
      rintro _ ⟨t, rfl⟩
      rw [hτρ']
      exact hrange ⟨t, rfl⟩
  let kOf : C(Δ n, X) → ℕ := fun σ => Classical.choose (hsingle σ)
  let K : ℕ := z.support.sup kOf
  refine ⟨K, fun τ hτ => ?_⟩
  have hsum : (sdOp X n)^[K] z =
      ∑ σ ∈ z.support, (z σ) • (sdOp X n)^[K] (Finsupp.single σ 1) := by
    have hiter_map : ∀ m (a b : FreeChain X n),
        (sdOp X n)^[m] (a + b) = (sdOp X n)^[m] a + (sdOp X n)^[m] b := by
      intro m
      induction m with
      | zero => intro a b; rfl
      | succ m ihm => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihm, map_add]
    have hiter_zero : ∀ m, (sdOp X n)^[m] 0 = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
    have hiter_smul : ∀ m (r : ℤ) (a : FreeChain X n),
        (sdOp X n)^[m] (r • a) = r • (sdOp X n)^[m] a := by
      intro m
      induction m with
      | zero => intro r a; rfl
      | succ m ihm => intro r a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ihm, map_zsmul]
    have hiter_sum : ∀ m (s : Finset (C(Δ n, X))) (g : C(Δ n, X) → FreeChain X n),
        (sdOp X n)^[m] (∑ σ ∈ s, g σ) = ∑ σ ∈ s, (sdOp X n)^[m] (g σ) := by
      intro m s g
      induction s using Finset.induction_on with
      | empty => simp [hiter_zero]
      | insert a s ha ihs => simp [Finset.sum_insert ha, hiter_map, ihs]
    conv_lhs => rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum]
    rw [hiter_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : Finsupp.single σ (z σ) = (z σ) • Finsupp.single σ 1 := by
      simp [Finsupp.smul_single]
    rw [h1, hiter_smul]
  rw [hsum] at hτ
  obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  have hτσ' : τ ∈ ((sdOp X n)^[K] (Finsupp.single σ 1)).support := Finsupp.support_smul hτσ
  exact Classical.choose_spec (hsingle σ) K (Finset.le_sup (f := kOf) hσ) τ hτσ'

/-! ### Part 6: Support lifting and direct Mayer-Vietoris vanishing -/

private lemma freeMap_subtype_injective {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ) :
    Function.Injective (freeMap (ContinuousMap.restrict S (ContinuousMap.id X)) n) := by
  let incl : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : incl = ContinuousMap.restrict S (ContinuousMap.id X) := by ext; rfl
  rw [← hincl]
  have hcomp_inj : Function.Injective (fun σ : C(Δ n, S) => incl.comp σ) := by
    intro σ₁ σ₂ h
    ext t
    exact congrArg (fun f => f t) h
  intro a b hab
  have hdom : ∀ c : FreeChain S n, freeMap incl n c = Finsupp.mapDomain (fun σ => incl.comp σ) c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, Finsupp.mapDomain_add]
    | single σ r => simp [Finsupp.mapDomain_single]
  rw [hdom a, hdom b] at hab
  exact Finsupp.mapDomain_injective hcomp_inj hab

private lemma lift_supported_chain {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (c : FreeChain X n) (hc : ∀ σ ∈ c.support, Set.range σ ⊆ S) :
    ∃ c₀ : FreeChain S n, freeMap ⟨Subtype.val, continuous_subtype_val⟩ n c₀ = c := by
  classical
  let incl : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmem : ∀ σ ∈ c.support, ∃ σ₀ : C(Δ n, S), incl.comp σ₀ = σ := by
    intro σ hσ
    refine ⟨⟨fun t => ⟨σ t, hc σ hσ ⟨t, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩, ?_⟩
    ext t; rfl
  let c₀ : FreeChain S n :=
    ∑ σ ∈ c.support.attach, Finsupp.single (Classical.choose (hmem σ.1 σ.2)) (c σ.1)
  refine ⟨c₀, ?_⟩
  simp only [c₀, map_sum, freeMap_single]
  trans ∑ σ ∈ c.support.attach, Finsupp.single σ.1 (c σ.1)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Classical.choose_spec (hmem σ.1 σ.2)]
  · rw [Finset.sum_attach (f := fun σ => Finsupp.single σ (c σ))]
    exact Finsupp.sum_single c

private lemma support_freeDiff_subset {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ)
    (c : FreeChain X (n + 1)) (hc : ∀ σ ∈ c.support, Set.range σ ⊆ S) :
    ∀ τ ∈ (freeDiff X n c).support, Set.range τ ⊆ S := by
  classical
  have hsum : freeDiff X n c =
      ∑ σ ∈ c.support, ∑ i : Fin (n + 2),
        ((-1 : ℤ) ^ i.val) • Finsupp.single (σ.comp (faceMap i)) (c σ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    simp only [Finsupp.sum, map_sum, freeDiff_single]
  intro τ hτ
  rw [hsum] at hτ
  obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  obtain ⟨i, _, hτi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτσ)
  have hτi' : τ ∈ (Finsupp.single (σ.comp (faceMap i)) (c σ)).support :=
    Finsupp.support_smul hτi
  have hτi'' : τ = σ.comp (faceMap i) :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hτi')
  subst hτi''
  rintro _ ⟨t, rfl⟩
  exact hc σ hσ ⟨faceMap i t, rfl⟩

private lemma isZero_singH_of_open_cover {X : Type} [TopologicalSpace X]
    {U W : Set X} (hU : IsOpen U) (hW : IsOpen W) (hcov : U ∪ W = Set.univ)
    (hUW_pc : PathConnectedSpace ↥(U ∩ W))
    (hU_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥U) k))
    (hW_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥W) k))
    (hUW_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥(U ∩ W)) k))
    (n : ℕ) (hn : 0 < n) :
    IsZero (singH (TopCat.of X) n) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [exact_freeDiff_iff_isZero_singH (TopCat.of X) m]
  intro z hz
  obtain ⟨K, hK⟩ := exists_small_subdivision hU hW hcov (m + 1) z
  obtain ⟨c, hc⟩ := sdOp_iter_homologous m z hz K
  set z' := (sdOp X (m + 1))^[K] z
  have hz' : freeDiff X m z' = 0 := by
    have hdiff0 : freeDiff X m (freeDiff X (m + 1) c) = 0 := by
      have hcd := (singC (TopCat.of X)).d_comp_d (m + 2) (m + 1) m
      have hd1 := d_freeChainIso_hom (TopCat.of X) m
      have hd2 := d_freeChainIso_hom (TopCat.of X) (m + 1)
      let y := (freeChainIso (TopCat.of X) (m + 2)).inv c
      have h1 : (freeChainIso (TopCat.of X) (m + 2)).hom y = c := by
        change ((freeChainIso (TopCat.of X) (m + 2)).inv ≫ (freeChainIso (TopCat.of X) (m + 2)).hom) c = c
        simp
      have h2 := congrArg (fun g => g y) (by
        calc
          (freeChainIso (TopCat.of X) (m + 2)).hom ≫
              ModuleCat.ofHom (freeDiff X (m + 1)) ≫ ModuleCat.ofHom (freeDiff X m)
              = ((freeChainIso (TopCat.of X) (m + 2)).hom ≫
                  ModuleCat.ofHom (freeDiff X (m + 1))) ≫ ModuleCat.ofHom (freeDiff X m) := by
                rw [Category.assoc]
          _ = ((singC (TopCat.of X)).d (m + 2) (m + 1) ≫
                (freeChainIso (TopCat.of X) (m + 1)).hom) ≫ ModuleCat.ofHom (freeDiff X m) := by
                rw [← hd2]
          _ = (singC (TopCat.of X)).d (m + 2) (m + 1) ≫ (singC (TopCat.of X)).d (m + 1) m ≫
                (freeChainIso (TopCat.of X) m).hom := by rw [Category.assoc, ← hd1]
          _ = 0 := by rw [← Category.assoc, hcd, zero_comp] :
        (freeChainIso (TopCat.of X) (m + 2)).hom ≫
          ModuleCat.ofHom (freeDiff X (m + 1)) ≫ ModuleCat.ofHom (freeDiff X m) = 0)
      simpa [h1] using h2
    have hz'_eq : z' = z - freeDiff X (m + 1) c := by
      have := congrArg (fun t => z - t) hc
      simpa [sub_sub_cancel] using this
    rw [hz'_eq, map_sub, hz, hdiff0, sub_zero]
  let u : FreeChain X (m + 1) := Finsupp.filter (fun σ : C(Δ (m + 1), X) => Set.range σ ⊆ U) z'
  let w : FreeChain X (m + 1) := z' - u
  have hu_supp : ∀ σ ∈ u.support, Set.range σ ⊆ U := by
    intro σ hσ
    have hσ' : u σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    by_contra hnot
    exact hσ' (Finsupp.filter_apply_neg (fun σ : C(Δ (m + 1), X) => Set.range σ ⊆ U) z' hnot)
  have hw_supp : ∀ σ ∈ w.support, Set.range σ ⊆ W := by
    intro σ hσ
    have hw_ne : w σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    by_cases hUσ : Set.range σ ⊆ U
    · exfalso
      apply hw_ne
      change z' σ - u σ ≠ 0 at hw_ne
      have huσ : u σ = z' σ :=
        Finsupp.filter_apply_pos (fun σ : C(Δ (m + 1), X) => Set.range σ ⊆ U) z' hUσ
      change z' σ - u σ = 0
      rw [huσ, sub_self]
    · have hz'_ne : z' σ ≠ 0 := by
        intro h0
        apply hw_ne
        have huσ : u σ = 0 :=
          Finsupp.filter_apply_neg (fun σ : C(Δ (m + 1), X) => Set.range σ ⊆ U) z' hUσ
        change z' σ - u σ = 0
        rw [h0, huσ, sub_self]
      rcases hK σ (Finsupp.mem_support_iff.mpr hz'_ne) with h1 | h2
      · exact (hUσ h1).elim
      · exact h2
  let iU : C(↥U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iW : C(↥W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iUW : C(↥(U ∩ W), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let jU : C(↥(U ∩ W), ↥U) := ⟨fun x => ⟨x.1, x.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let jW : C(↥(U ∩ W), ↥W) := ⟨fun x => ⟨x.1, x.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  obtain ⟨u₀, hu₀⟩ := lift_supported_chain U (m + 1) u hu_supp
  obtain ⟨w₀, hw₀⟩ := lift_supported_chain W (m + 1) w hw_supp
  have hdu_eq_neg_dw : freeDiff X m u = - freeDiff X m w := by
    have : freeDiff X m u + freeDiff X m w = 0 := by
      rw [← map_add]
      have : u + w = z' := add_sub_cancel u z'
      rw [this, hz']
    exact eq_neg_of_add_eq_zero_left this
  have hb_supp : ∀ τ ∈ (freeDiff X m u).support, Set.range τ ⊆ U ∩ W := by
    intro τ hτ
    have hτU : Set.range τ ⊆ U := support_freeDiff_subset U m u hu_supp τ hτ
    have hτW : Set.range τ ⊆ W := by
      have hτ' : τ ∈ (freeDiff X m w).support := by
        rw [hdu_eq_neg_dw, Finsupp.support_neg] at hτ
        exact hτ
      exact support_freeDiff_subset W m w hw_supp τ hτ'
    exact Set.subset_inter hτU hτW
  obtain ⟨b₀, hb₀⟩ := lift_supported_chain (U ∩ W) m (freeDiff X m u) hb_supp
  have hjU_b₀ : freeMap jU m b₀ = freeDiff (↥U) m u₀ := by
    apply freeMap_subtype_injective U m
    have h1 : iU.comp jU = iUW := by ext; rfl
    change freeMap iU m (freeMap jU m b₀) = freeMap iU m (freeDiff (↥U) m u₀)
    rw [← freeMap_comp, h1, hb₀, ← freeDiff_freeMap, hu₀]
  have hjW_b₀ : freeMap jW m b₀ = - freeDiff (↥W) m w₀ := by
    apply freeMap_subtype_injective W m
    have h1 : iW.comp jW = iUW := by ext; rfl
    change freeMap iW m (freeMap jW m b₀) = freeMap iW m (- freeDiff (↥W) m w₀)
    rw [← freeMap_comp, h1, hb₀, map_neg, ← freeDiff_freeMap, hw₀, hdu_eq_neg_dw]
  have hd₀ : ∃ d₀ : FreeChain (↥(U ∩ W)) (m + 1), freeDiff (↥(U ∩ W)) m d₀ = b₀ := by
    cases m with
    | zero =>
      apply exists_freeDiff_of_aug_eq_zero
      rw [← aug_freeMap jU b₀, hjU_b₀, aug_freeDiff]
    | succ k =>
      have hUWk := (exact_freeDiff_iff_isZero_singH (TopCat.of ↥(U ∩ W)) k).mp
        (hUW_zero (k + 1) (Nat.succ_pos k))
      apply hUWk b₀
      apply freeMap_subtype_injective (U ∩ W) k
      change freeMap iUW k (freeDiff (↥(U ∩ W)) k b₀) = freeMap iUW k 0
      rw [map_zero, ← freeDiff_freeMap, hb₀]
      -- freeDiff X k (freeDiff X (k + 1) u) = 0
      have hcd := (singC (TopCat.of X)).d_comp_d (k + 2) (k + 1) k
      have hd1 := d_freeChainIso_hom (TopCat.of X) k
      have hd2 := d_freeChainIso_hom (TopCat.of X) (k + 1)
      let y := (freeChainIso (TopCat.of X) (k + 2)).inv u
      have h1 : (freeChainIso (TopCat.of X) (k + 2)).hom y = u := by
        change ((freeChainIso (TopCat.of X) (k + 2)).inv ≫ (freeChainIso (TopCat.of X) (k + 2)).hom) u = u
        simp
      have h2 := congrArg (fun g => g y) (by
        calc
          (freeChainIso (TopCat.of X) (k + 2)).hom ≫
              ModuleCat.ofHom (freeDiff X (k + 1)) ≫ ModuleCat.ofHom (freeDiff X k)
              = ((freeChainIso (TopCat.of X) (k + 2)).hom ≫
                  ModuleCat.ofHom (freeDiff X (k + 1))) ≫ ModuleCat.ofHom (freeDiff X k) := by
                rw [Category.assoc]
          _ = ((singC (TopCat.of X)).d (k + 2) (k + 1) ≫
                (freeChainIso (TopCat.of X) (k + 1)).hom) ≫ ModuleCat.ofHom (freeDiff X k) := by
                rw [← hd2]
          _ = (singC (TopCat.of X)).d (k + 2) (k + 1) ≫ (singC (TopCat.of X)).d (k + 1) k ≫
                (freeChainIso (TopCat.of X) k).hom := by rw [Category.assoc, ← hd1]
          _ = 0 := by rw [← Category.assoc, hcd, zero_comp] :
        (freeChainIso (TopCat.of X) (k + 2)).hom ≫
          ModuleCat.ofHom (freeDiff X (k + 1)) ≫ ModuleCat.ofHom (freeDiff X k) = 0)
      simpa [h1] using h2
  obtain ⟨d₀, hd₀⟩ := hd₀
  have hu_cyc : freeDiff (↥U) m (u₀ - freeMap jU (m + 1) d₀) = 0 := by
    rw [map_sub, freeDiff_freeMap, hd₀, hjU_b₀, sub_self]
  have hw_cyc : freeDiff (↥W) m (w₀ + freeMap jW (m + 1) d₀) = 0 := by
    rw [map_add, freeDiff_freeMap, hd₀, hjW_b₀, add_neg_cancel]
  obtain ⟨α₀, hα₀⟩ := (exact_freeDiff_iff_isZero_singH (TopCat.of ↥U) m).mp
    (hU_zero (m + 1) (Nat.succ_pos m)) _ hu_cyc
  obtain ⟨β₀, hβ₀⟩ := (exact_freeDiff_iff_isZero_singH (TopCat.of ↥W) m).mp
    (hW_zero (m + 1) (Nat.succ_pos m)) _ hw_cyc
  refine ⟨c + freeMap iU (m + 2) α₀ + freeMap iW (m + 2) β₀, ?_⟩
  rw [map_add, map_add, freeDiff_freeMap, freeDiff_freeMap, hα₀, hβ₀,
    map_sub, map_add, hu₀, hw₀, ← freeMap_comp, ← freeMap_comp]
  have h1 : iU.comp jU = iUW := by ext; rfl
  have h2 : iW.comp jW = iUW := by ext; rfl
  rw [h1, h2]
  have hzuw : freeDiff X (m + 1) c + (u + w) = z := by
    have : u + w = z' := add_sub_cancel u z'
    rw [this, ← hc]
    abel
  calc
    freeDiff X (m + 1) c + (u - freeMap iUW (m + 1) d₀) + (w + freeMap iUW (m + 1) d₀)
        = freeDiff X (m + 1) c + (u + w) := by abel
    _ = z := hzuw

/-! ### Part 7: Homotopy equivalences for the suspension of a clique realization -/

private lemma singH_iso_of_homotopy_equiv {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : TopCat.Homotopy (f ≫ g) (𝟙 X)) (hgf : TopCat.Homotopy (g ≫ f) (𝟙 Y)) (n : ℕ) :
    Nonempty (singH X n ≅ singH Y n) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
  have h1 : F.map f ≫ F.map g = 𝟙 (F.obj X) := by
    rw [← F.map_comp]
    have h := hfg.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
    change HomologicalComplex.homologyMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (f ≫ g)) n =
      𝟙 (HomologicalComplex.homology (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj X) n)
    rw [h]
    simp
  have h2 : F.map g ≫ F.map f = 𝟙 (F.obj Y) := by
    rw [← F.map_comp]
    have h := hgf.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n
    change HomologicalComplex.homologyMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (g ≫ f)) n =
      𝟙 (HomologicalComplex.homology (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).obj Y) n)
    rw [h]
    simp
  exact ⟨{ hom := F.map f, inv := F.map g, hom_inv_id := h1, inv_hom_id := h2 }⟩

private lemma isZero_singH_of_contractible_two_step {X : TopCat.{0}}
    (r : X ⟶ X) (x₀ : X)
    (h1 : TopCat.Homotopy (𝟙 X) r)
    (h2 : TopCat.Homotopy r (TopCat.ofHom (ContinuousMap.const X x₀)))
    (n : ℕ) (hn : 0 < n) :
    IsZero (singH X n) := by
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let f : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x₀)
  have hfg : TopCat.Homotopy (f ≫ g) (𝟙 X) :=
    (h1.trans h2).symm
  have hgf : TopCat.Homotopy (g ≫ f) (𝟙 pt) := by
    have : g ≫ f = 𝟙 pt := by ext
    rw [this]
    exact TopCat.Homotopy.refl _
  obtain ⟨iso⟩ := singH_iso_of_homotopy_equiv f g hfg hgf n
  have hpt : IsZero (singH pt n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
      (ModuleCat.of ℤ ℤ) pt (Nat.pos_iff_ne_zero.mp hn)
  exact hpt.of_iso iso

private lemma suspension_adj_inr_false_true {V : Type} (G : SimpleGraph V) (b₁ b₂ : Bool) :
    ¬ (suspension G).Adj (Sum.inr b₁) (Sum.inr b₂) := by
  simp [suspension, SimpleGraph.fromRel]

private lemma suspension_adj_inl_inr {V : Type} (G : SimpleGraph V) (v : V) (b : Bool) :
    (suspension G).Adj (Sum.inl v) (Sum.inr b) := by
  simp [suspension, SimpleGraph.fromRel]

private lemma suspension_adj_inl_inl {V : Type} (G : SimpleGraph V) (v w : V) :
    (suspension G).Adj (Sum.inl v) (Sum.inl w) ↔ G.Adj v w := by
  simp [suspension, SimpleGraph.fromRel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl h⟩

private lemma susp_poles_not_both_pos {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : ↥(cliqueRealization (suspension G))) :
    x.1 (Sum.inr false) = 0 ∨ x.1 (Sum.inr true) = 0 := by
  by_contra h
  push Not at h
  have h1 : 0 < x.1 (Sum.inr false) := lt_of_le_of_ne (x.2.1.1 _) (Ne.symm h.1)
  have h2 : 0 < x.1 (Sum.inr true) := lt_of_le_of_ne (x.2.1.1 _) (Ne.symm h.2)
  have hadj := x.2.2 (Sum.inr false) (Sum.inr true) (fun h => Bool.false_ne_true (Sum.inr.inj h)) h1 h2
  exact suspension_adj_inr_false_true G false true hadj

private lemma susp_pole_open_contractible {V : Type} [Fintype V] (G : SimpleGraph V) (b : Bool)
    (n : ℕ) (hn : 0 < n) :
    IsZero (singH (TopCat.of ↥({x : ↥(cliqueRealization (suspension G)) | x.1 (Sum.inr (!b)) < 1})) n) := by
  classical
  let X : Type := ↥(cliqueRealization (suspension G))
  let U : Set X := {x : X | x.1 (Sum.inr (!b)) < 1}
  let eB : X :=
    ⟨fun w : V ⊕ Bool => if w = Sum.inr b then (1 : ℝ) else 0,
      ⟨fun w => by dsimp only; split_ifs <;> norm_num, by simp⟩,
      fun w₁ w₂ hne h₁ h₂ => by
        have hw₁ : w₁ = Sum.inr b := by
          by_contra hc; simp [hc] at h₁
        have hw₂ : w₂ = Sum.inr b := by
          by_contra hc; simp [hc] at h₂
        exact (hne (hw₁.trans hw₂.symm)).elim⟩
  have heB_mem : eB ∈ U := by
    change (if (Sum.inr (!b) : V ⊕ Bool) = Sum.inr b then (1 : ℝ) else 0) < 1
    have hne : (Sum.inr (!b) : V ⊕ Bool) ≠ Sum.inr b := by
      intro h; have := Sum.inr.inj h; cases b <;> cases this
    simp [hne]
  have hden_pos : ∀ x : U, 0 < 1 - x.1.1 (Sum.inr (!b)) := fun x => sub_pos.mpr x.2
  let rFun : U → U := fun x =>
    ⟨⟨fun w => if w = Sum.inr (!b) then 0 else x.1.1 w / (1 - x.1.1 (Sum.inr (!b))),
      ⟨fun w => by
        dsimp only
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (x.1.2.1.1 w) (le_of_lt (hden_pos x)),
       by
         have hsum := x.1.2.1.2
         have hsplit : (∑ w : V ⊕ Bool, if w = Sum.inr (!b) then (0 : ℝ) else x.1.1 w / (1 - x.1.1 (Sum.inr (!b)))) =
             (∑ w ∈ Finset.univ.erase (Sum.inr (!b)), x.1.1 w) / (1 - x.1.1 (Sum.inr (!b))) := by
           rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inr (!b))), if_pos rfl, zero_add,
             Finset.sum_div]
           refine Finset.sum_congr rfl fun w hw => ?_
           rw [if_neg (Finset.ne_of_mem_erase hw)]
         rw [hsplit]
         have herase : ∑ w ∈ Finset.univ.erase (Sum.inr (!b)), x.1.1 w = 1 - x.1.1 (Sum.inr (!b)) := by
           have := Finset.add_sum_erase Finset.univ x.1.1 (Finset.mem_univ (Sum.inr (!b)))
           linarith
         rw [herase, div_self (ne_of_gt (hden_pos x))]⟩,
      fun w₁ w₂ hne h₁ h₂ => by
        have hw₁ : w₁ ≠ Sum.inr (!b) := by intro h; simp [h] at h₁
        have hw₂ : w₂ ≠ Sum.inr (!b) := by intro h; simp [h] at h₂
        simp only [if_neg hw₁, if_neg hw₂] at h₁ h₂
        have hx₁ : 0 < x.1.1 w₁ := (div_pos_iff_of_pos_right (hden_pos x)).mp h₁
        have hx₂ : 0 < x.1.1 w₂ := (div_pos_iff_of_pos_right (hden_pos x)).mp h₂
        exact x.1.2.2 w₁ w₂ hne hx₁ hx₂⟩,
     by change (if Sum.inr (!b) = Sum.inr (!b) then (0 : ℝ) else _) < 1; simp⟩
  have hr_cont : Continuous rFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
    by_cases hw : w = Sum.inr (!b)
    · simp only [hw, ↓reduceIte]
      exact continuous_const
    · simp only [hw, ↓reduceIte]
      exact ((continuous_apply w).comp (continuous_subtype_val.comp continuous_subtype_val)).div
        (continuous_const.sub ((continuous_apply (Sum.inr (!b))).comp
          (continuous_subtype_val.comp continuous_subtype_val)))
        (fun x => ne_of_gt (hden_pos x))
  let r : TopCat.of ↥U ⟶ TopCat.of ↥U := TopCat.ofHom ⟨rFun, hr_cont⟩
  have h1 : TopCat.Homotopy (𝟙 (TopCat.of ↥U)) r :=
    { toFun := fun ⟨t, x⟩ =>
        ⟨⟨fun w => (1 - (t : ℝ)) * x.1.1 w + (t : ℝ) * (rFun x).1.1 w,
          ⟨fun w => add_nonneg
            (mul_nonneg (sub_nonneg.mpr t.2.2) (x.1.2.1.1 w))
            (mul_nonneg t.2.1 ((rFun x).1.2.1.1 w)),
           by
             rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
               x.1.2.1.2, (rFun x).1.2.1.2]
             ring⟩,
          fun w₁ w₂ hne h₁ h₂ => by
            have hpos_of : ∀ w, 0 < (1 - (t : ℝ)) * x.1.1 w + (t : ℝ) * (rFun x).1.1 w →
                0 < x.1.1 w := by
              intro w hw
              by_contra hx0
              have hx_eq : x.1.1 w = 0 := le_antisymm (not_lt.mp hx0) (x.1.2.1.1 w)
              have hr_eq : (rFun x).1.1 w = 0 := by
                change (if w = Sum.inr (!b) then 0 else x.1.1 w / (1 - x.1.1 (Sum.inr (!b)))) = 0
                split_ifs <;> simp [hx_eq]
              rw [hx_eq, hr_eq] at hw
              simp at hw
            exact x.1.2.2 w₁ w₂ hne (hpos_of w₁ h₁) (hpos_of w₂ h₂)⟩,
         by
           change (1 - (t : ℝ)) * x.1.1 (Sum.inr (!b)) + (t : ℝ) * (rFun x).1.1 (Sum.inr (!b)) < 1
           have hr0 : (rFun x).1.1 (Sum.inr (!b)) = 0 := by
             change (if Sum.inr (!b) = Sum.inr (!b) then (0 : ℝ) else _) = 0
             simp
           rw [hr0, mul_zero, add_zero]
           have hx1 : x.1.1 (Sum.inr (!b)) < 1 := x.2
           have ht0 : 0 ≤ (t : ℝ) := t.2.1
           have ht1 : (t : ℝ) ≤ 1 := t.2.2
           have hx0 : 0 ≤ x.1.1 (Sum.inr (!b)) := x.1.2.1.1 _
           nlinarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply w).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply w).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp (hr_cont.comp continuous_snd)))))
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w; simp
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w
        change (1 - (1 : ℝ)) * x.1.1 w + (1 : ℝ) * (rFun x).1.1 w = (rFun x).1.1 w
        ring }
  have h2 : TopCat.Homotopy r (TopCat.ofHom (ContinuousMap.const (TopCat.of ↥U) ⟨eB, heB_mem⟩)) :=
    { toFun := fun ⟨t, x⟩ =>
        ⟨⟨fun w => (1 - (t : ℝ)) * (rFun x).1.1 w + (t : ℝ) * eB.1 w,
          ⟨fun w => add_nonneg
            (mul_nonneg (sub_nonneg.mpr t.2.2) ((rFun x).1.2.1.1 w))
            (mul_nonneg t.2.1 (eB.2.1.1 w)),
           by
             rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
               (rFun x).1.2.1.2, eB.2.1.2]
             ring⟩,
          fun w₁ w₂ hne h₁ h₂ => by
            have hnotnb : ∀ w, 0 < (1 - (t : ℝ)) * (rFun x).1.1 w + (t : ℝ) * eB.1 w →
                w ≠ Sum.inr (!b) := by
              intro w hw hwb
              subst hwb
              have hr0 : (rFun x).1.1 (Sum.inr (!b)) = 0 := by
                change (if Sum.inr (!b) = Sum.inr (!b) then (0 : ℝ) else _) = 0; simp
              have he0 : eB.1 (Sum.inr (!b)) = 0 := by
                change (if (Sum.inr (!b) : V ⊕ Bool) = Sum.inr b then (1 : ℝ) else 0) = 0
                have hne' : (Sum.inr (!b) : V ⊕ Bool) ≠ Sum.inr b := by
                  intro h; have := Sum.inr.inj h; cases b <;> cases this
                simp [hne']
              rw [hr0, he0] at hw; simp at hw
            by_cases hw₁ : w₁ = Sum.inr b
            · subst hw₁
              cases w₂ with
              | inl v => exact (suspension_adj_inl_inr G v b).symm
              | inr b₂ =>
                have : b₂ ≠ b := fun h => hne (by rw [h])
                have hb₂ : b₂ = !b := by cases b <;> cases b₂ <;> simp_all
                exact (hnotnb (Sum.inr b₂) h₂ (by rw [hb₂])).elim
            · by_cases hw₂ : w₂ = Sum.inr b
              · subst hw₂
                cases w₁ with
                | inl v => exact suspension_adj_inl_inr G v b
                | inr b₁ =>
                  have : b₁ ≠ b := fun h => hne (by rw [h])
                  have hb₁ : b₁ = !b := by cases b <;> cases b₁ <;> simp_all
                  exact (hnotnb (Sum.inr b₁) h₁ (by rw [hb₁])).elim
              · have he1 : eB.1 w₁ = 0 := by
                  change (if w₁ = Sum.inr b then (1 : ℝ) else 0) = 0
                  simp [hw₁]
                have he2 : eB.1 w₂ = 0 := by
                  change (if w₂ = Sum.inr b then (1 : ℝ) else 0) = 0
                  simp [hw₂]
                dsimp only at h₁ h₂
                rw [he1, mul_zero, add_zero] at h₁
                rw [he2, mul_zero, add_zero] at h₂
                have hr1 : 0 < (rFun x).1.1 w₁ :=
                  pos_of_mul_pos_right h₁ (sub_nonneg.mpr t.2.2)
                have hr2 : 0 < (rFun x).1.1 w₂ :=
                  pos_of_mul_pos_right h₂ (sub_nonneg.mpr t.2.2)
                exact (rFun x).1.2.2 w₁ w₂ hne hr1 hr2⟩,
         by
           change (1 - (t : ℝ)) * (rFun x).1.1 (Sum.inr (!b)) + (t : ℝ) * eB.1 (Sum.inr (!b)) < 1
           have hr0 : (rFun x).1.1 (Sum.inr (!b)) = 0 := by
             change (if Sum.inr (!b) = Sum.inr (!b) then (0 : ℝ) else _) = 0; simp
           have he0 : eB.1 (Sum.inr (!b)) = 0 := by
             change (if (Sum.inr (!b) : V ⊕ Bool) = Sum.inr b then (1 : ℝ) else 0) = 0
             have hne' : (Sum.inr (!b) : V ⊕ Bool) ≠ Sum.inr b := by
               intro h; have := Sum.inr.inj h; cases b <;> cases this
             simp [hne']
           rw [hr0, he0]; norm_num⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply w).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp (hr_cont.comp continuous_snd))))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w
        change (1 - (0 : ℝ)) * (rFun x).1.1 w + (0 : ℝ) * eB.1 w = (rFun x).1.1 w
        ring
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w
        change (1 - (1 : ℝ)) * (rFun x).1.1 w + (1 : ℝ) * eB.1 w = eB.1 w
        ring }
  exact isZero_singH_of_contractible_two_step r ⟨eB, heB_mem⟩ h1 h2 n hn

private lemma susp_inter_homotopy_equiv {V : Type} [Fintype V] (G : SimpleGraph V) :
    let X : Type := ↥(cliqueRealization (suspension G))
    let U : Set X := {x : X | x.1 (Sum.inr false) < 1}
    let W : Set X := {x : X | x.1 (Sum.inr true) < 1}
    (∀ n : ℕ, Nonempty (singH (TopCat.of ↥(U ∩ W)) n ≅ graphHomology G n)) ∧
    (PathConnectedSpace ↥(cliqueRealization G) → PathConnectedSpace ↥(U ∩ W)) := by
  intro X U W
  have hden_pos : ∀ x : ↥(U ∩ W), 0 < 1 - x.1.1 (Sum.inr false) - x.1.1 (Sum.inr true) := by
    intro x
    have hx1 : x.1.1 (Sum.inr false) < 1 := x.2.1
    have hx2 : x.1.1 (Sum.inr true) < 1 := x.2.2
    rcases susp_poles_not_both_pos G x.1 with h0 | h0
    · linarith
    · linarith
  have hsum_V : ∀ x : X,
      (∑ v : V, x.1 (Sum.inl v)) = 1 - x.1 (Sum.inr false) - x.1 (Sum.inr true) := by
    intro x
    have h := x.2.1.2
    rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
    linarith
  let inclFun : cliqueRealization G → ↥(U ∩ W) := fun y =>
    ⟨⟨Sum.elim y.1 (fun _ => 0),
      ⟨fun w => by cases w with | inl v => exact y.2.1.1 v | inr _ => exact le_refl 0,
       by rw [Fintype.sum_sum_type]; simp [y.2.1.2]⟩,
      fun w₁ w₂ hne h₁ h₂ => by
        cases w₁ with
        | inr _ => simp at h₁
        | inl v₁ =>
          cases w₂ with
          | inr _ => simp at h₂
          | inl v₂ =>
            exact (suspension_adj_inl_inl G v₁ v₂).mpr
              (y.2.2 v₁ v₂ (fun h => hne (by rw [h])) h₁ h₂)⟩,
     ⟨by change (0 : ℝ) < 1; norm_num, by change (0 : ℝ) < 1; norm_num⟩⟩
  let retrFun : ↥(U ∩ W) → cliqueRealization G := fun x =>
    ⟨fun v => x.1.1 (Sum.inl v) / (1 - x.1.1 (Sum.inr false) - x.1.1 (Sum.inr true)),
     ⟨fun v => div_nonneg (x.1.2.1.1 _) (le_of_lt (hden_pos x)),
      by rw [← Finset.sum_div, hsum_V x.1, div_self (ne_of_gt (hden_pos x))]⟩,
     fun v₁ v₂ hne h₁ h₂ => by
       have hx₁ : 0 < x.1.1 (Sum.inl v₁) := (div_pos_iff_of_pos_right (hden_pos x)).mp h₁
       have hx₂ : 0 < x.1.1 (Sum.inl v₂) := (div_pos_iff_of_pos_right (hden_pos x)).mp h₂
       exact (suspension_adj_inl_inl G v₁ v₂).mp
         (x.1.2.2 (Sum.inl v₁) (Sum.inl v₂) (fun h => hne (Sum.inl.inj h)) hx₁ hx₂)⟩
  have hincl_cont : Continuous inclFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
    cases w with
    | inl v => exact (continuous_apply v).comp continuous_subtype_val
    | inr _ => exact continuous_const
  have hretr_cont : Continuous retrFun := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact ((continuous_apply (Sum.inl v)).comp (continuous_subtype_val.comp continuous_subtype_val)).div
      ((continuous_const.sub ((continuous_apply (Sum.inr false)).comp
          (continuous_subtype_val.comp continuous_subtype_val))).sub
        ((continuous_apply (Sum.inr true)).comp
          (continuous_subtype_val.comp continuous_subtype_val)))
      (fun x => ne_of_gt (hden_pos x))
  let f : TopCat.of ↥(U ∩ W) ⟶ TopCat.of ↥(cliqueRealization G) :=
    TopCat.ofHom ⟨retrFun, hretr_cont⟩
  let g : TopCat.of ↥(cliqueRealization G) ⟶ TopCat.of ↥(U ∩ W) :=
    TopCat.ofHom ⟨inclFun, hincl_cont⟩
  have hgf_eq : g ≫ f = 𝟙 (TopCat.of ↥(cliqueRealization G)) := by
    ext y v
    change y.1 v / (1 - 0 - 0) = y.1 v
    simp
  have hgf : TopCat.Homotopy (g ≫ f) (𝟙 (TopCat.of ↥(cliqueRealization G))) := by
    rw [hgf_eq]
    exact TopCat.Homotopy.refl _
  have hfg : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of ↥(U ∩ W))) :=
    { toFun := fun ⟨t, x⟩ =>
        ⟨⟨fun w => (1 - (t : ℝ)) * (inclFun (retrFun x)).1.1 w + (t : ℝ) * x.1.1 w,
          ⟨fun w => add_nonneg
            (mul_nonneg (sub_nonneg.mpr t.2.2) ((inclFun (retrFun x)).1.2.1.1 w))
            (mul_nonneg t.2.1 (x.1.2.1.1 w)),
           by
             rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
               (inclFun (retrFun x)).1.2.1.2, x.1.2.1.2]
             ring⟩,
          fun w₁ w₂ hne h₁ h₂ => by
            have hpos_of : ∀ w, 0 < (1 - (t : ℝ)) * (inclFun (retrFun x)).1.1 w + (t : ℝ) * x.1.1 w →
                0 < x.1.1 w := by
              intro w hw
              by_contra hx0
              have hx_eq : x.1.1 w = 0 := le_antisymm (not_lt.mp hx0) (x.1.2.1.1 w)
              have hi_eq : (inclFun (retrFun x)).1.1 w = 0 := by
                cases w with
                | inl v =>
                  change x.1.1 (Sum.inl v) / _ = 0
                  rw [hx_eq, zero_div]
                | inr _ => rfl
              rw [hx_eq, hi_eq] at hw
              simp at hw
            exact x.1.2.2 w₁ w₂ hne (hpos_of w₁ h₁) (hpos_of w₂ h₂)⟩,
         ⟨by
            change (1 - (t : ℝ)) * 0 + (t : ℝ) * x.1.1 (Sum.inr false) < 1
            rw [mul_zero, zero_add]
            have hx0 : 0 ≤ x.1.1 (Sum.inr false) := x.1.2.1.1 _
            have hx1 : x.1.1 (Sum.inr false) < 1 := x.2.1
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            nlinarith,
          by
            change (1 - (t : ℝ)) * 0 + (t : ℝ) * x.1.1 (Sum.inr true) < 1
            rw [mul_zero, zero_add]
            have hx0 : 0 ≤ x.1.1 (Sum.inr true) := x.1.2.1.1 _
            have hx1 : x.1.1 (Sum.inr true) < 1 := x.2.2
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            nlinarith⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun w => ?_) _) _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply w).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp
              ((hincl_cont.comp hretr_cont).comp continuous_snd))))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply w).comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w; simp [f, g]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext w; simp }
  refine ⟨fun n => singH_iso_of_homotopy_equiv f g hfg hgf n, fun hpc => ?_⟩
  obtain ⟨y₀⟩ := hpc.nonempty
  refine ⟨⟨inclFun y₀⟩, fun x₁ x₂ => ?_⟩
  have hto : ∀ x : ↥(U ∩ W), Joined (inclFun y₀) x := fun x => by
    have h1 : Joined (inclFun y₀) (inclFun (retrFun x)) :=
      (hpc.joined y₀ (retrFun x)).map hincl_cont
    have h2 : Joined (inclFun (retrFun x)) x :=
      ⟨{ toFun := fun t => hfg (t, x)
         continuous_toFun := hfg.continuous.comp (continuous_id.prodMk continuous_const)
         source' := hfg.map_zero_left x
         target' := hfg.map_one_left x }⟩
    exact h1.trans h2
  exact (hto x₁).symm.trans (hto x₂)

end Helpers

theorem OMA.solution : OMA.R_mo_361723_R1.H2 := by
  intro V _ G h0 hpos n hn
  let X : Type := ↥(cliqueRealization (suspension G))
  let U : Set X := {x : X | x.1 (Sum.inr false) < 1}
  let W : Set X := {x : X | x.1 (Sum.inr true) < 1}
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_apply (Sum.inr false)).comp continuous_subtype_val) continuous_const
  have hW_open : IsOpen W :=
    isOpen_lt ((continuous_apply (Sum.inr true)).comp continuous_subtype_val) continuous_const
  have hcov : U ∪ W = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    rcases susp_poles_not_both_pos G x with h | h
    · left; change x.1 (Sum.inr false) < 1; linarith
    · right; change x.1 (Sum.inr true) < 1; linarith
  have hpcG : PathConnectedSpace ↥(cliqueRealization G) :=
    pathConnectedSpace_of_singH0_iso_int (TopCat.of ↥(cliqueRealization G)) h0
  obtain ⟨hiso_UW, hpc_UW_of⟩ := susp_inter_homotopy_equiv G
  have hpc_UW : PathConnectedSpace ↥(U ∩ W) := hpc_UW_of hpcG
  have hU_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥U) k) := fun k hk =>
    susp_pole_open_contractible G true k hk
  have hW_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥W) k) := fun k hk =>
    susp_pole_open_contractible G false k hk
  have hUW_zero : ∀ k : ℕ, 0 < k → IsZero (singH (TopCat.of ↥(U ∩ W)) k) := by
    intro k hk
    obtain ⟨iso⟩ := hiso_UW k
    exact (hpos k hk).of_iso iso
  exact isZero_singH_of_open_cover hU_open hW_open hcov hpc_UW
    hU_zero hW_zero hUW_zero n hn
