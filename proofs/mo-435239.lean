import OMAStatements.S_mo_435239
import Mathlib

noncomputable section

universe u

namespace OMA.P_mo_435239

open OMA.S_mo_435239

private lemma whitneyFst_cont {X : Type u} [TopologicalSpace X] (E F : ComplexVecBundle X) :
    @Continuous (Σ x, E.Fiber x × F.Fiber x) (Σ x, E.Fiber x) (whitneyTop E F) E.topSpace
      (fun p => ⟨p.1, p.2.1⟩) :=
  @Continuous.comp _ _ _ (whitneyTop E F) (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace)
    E.topSpace _ _ (@continuous_fst _ _ E.topSpace F.topSpace)
    (@continuous_induced_dom _ _
      (fun p : Σ x, E.Fiber x × F.Fiber x =>
        ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
      (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace))

private lemma whitneySnd_cont {X : Type u} [TopologicalSpace X] (E F : ComplexVecBundle X) :
    @Continuous (Σ x, E.Fiber x × F.Fiber x) (Σ x, F.Fiber x) (whitneyTop E F) F.topSpace
      (fun p => ⟨p.1, p.2.2⟩) :=
  @Continuous.comp _ _ _ (whitneyTop E F) (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace)
    F.topSpace _ _ (@continuous_snd _ _ E.topSpace F.topSpace)
    (@continuous_induced_dom _ _
      (fun p : Σ x, E.Fiber x × F.Fiber x =>
        ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x)))
      (@instTopologicalSpaceProd _ _ E.topSpace F.topSpace))
open scoped ComplexConjugate

/-! ### Section A. Grothendieck-group helpers for `K₀` and `K⁰` -/

private lemma projClass_eq_of_equiv {R : Type u} [CommRing R] {P Q : FGProjMod R}
    (e : P.Carrier ≃ₗ[R] Q.Carrier) : projClass P = projClass Q :=
  congrArg Algebra.GrothendieckAddGroup.of (Quotient.sound ⟨e⟩)

private lemma projClass_zero (R : Type u) [CommRing R] :
    projClass (FGProjMod.zero R) = 0 :=
  (Algebra.GrothendieckAddGroup.of (M := FGProjMonoid R)).map_zero

private lemma projClass_sum {R : Type u} [CommRing R] (P Q : FGProjMod R) :
    projClass (P.sum Q) = projClass P + projClass Q :=
  (Algebra.GrothendieckAddGroup.of (M := FGProjMonoid R)).map_add
    (Quotient.mk (fgProjSetoid R) P) (Quotient.mk (fgProjSetoid R) Q)

private lemma projClass_eq_of_stable {R : Type u} [CommRing R] {P Q S : FGProjMod R}
    (e : (P.Carrier × S.Carrier) ≃ₗ[R] (Q.Carrier × S.Carrier)) :
    projClass P = projClass Q := by
  have h : projClass (P.sum S) = projClass (Q.sum S) := projClass_eq_of_equiv e
  rw [projClass_sum, projClass_sum] at h
  exact add_right_cancel h

private def freeFGProj (R : Type u) [CommRing R] (k : ℕ) : FGProjMod R where
  Carrier := ULift.{u} (Fin k) → R

private def fgProjOfSplit {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] (k : ℕ)
    (α : M →ₗ[R] (ULift.{u} (Fin k) → R))
    (β : (ULift.{u} (Fin k) → R) →ₗ[R] M)
    (hβα : ∀ m : M, β (α m) = m) : FGProjMod R :=
  letI : Module.Finite R M := Module.Finite.of_surjective β (fun m => ⟨α m, hβα m⟩)
  letI : Module.Projective R M := Module.Projective.of_split α β (LinearMap.ext hβα)
  { Carrier := M }

private lemma bundleClass_eq_of_iso {X : Type u} [TopologicalSpace X]
    {E F : ComplexVecBundle X} (φ : VecBundleIso E F) :
    bundleClass E = bundleClass F :=
  congrArg Algebra.GrothendieckAddGroup.of (Quotient.sound ⟨φ⟩)

private lemma bundleClass_zero (X : Type u) [TopologicalSpace X] :
    bundleClass (zeroBundle X) = 0 :=
  (Algebra.GrothendieckAddGroup.of (M := VecBundleMonoid X)).map_zero

private lemma bundleClass_sum {X : Type u} [TopologicalSpace X]
    (E F : ComplexVecBundle X) :
    bundleClass (whitneySum E F) = bundleClass E + bundleClass F :=
  (Algebra.GrothendieckAddGroup.of (M := VecBundleMonoid X)).map_add
    (Quotient.mk (vecBundleSetoid X) E) (Quotient.mk (vecBundleSetoid X) F)

/-! ### Section B. Partition of unity on compact `T₂` spaces and Serre–Swan `K⁰(X) →+ K₀(C(X))` -/

private lemma exists_shrunk_cover {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {k : ℕ} (U : Fin k → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, closure (V i) ⊆ U i) ∧
      ∀ x : X, ∃ i, x ∈ V i := by
  have step : ∀ n : ℕ, n ≤ k →
      ∃ V : Fin k → Set X, (∀ i, IsOpen (V i)) ∧
        (∀ i : Fin k, i.1 < n → closure (V i) ⊆ U i) ∧
        (∀ i : Fin k, n ≤ i.1 → V i = U i) ∧
        ∀ x : X, ∃ i, x ∈ V i := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨U, hU, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, hcov⟩
    | succ m ih =>
      obtain ⟨V, hVo, hVcl, hVeq, hVcov⟩ := ih (Nat.le_of_succ_le hn)
      let j : Fin k := ⟨m, hn⟩
      let G : Set X := ⋃ (i : Fin k) (_ : i ≠ j), V i
      have hGo : IsOpen G := isOpen_iUnion fun i => isOpen_iUnion fun _ => hVo i
      have hsub : Gᶜ ⊆ U j := by
        intro x hx
        obtain ⟨i, hi⟩ := hVcov x
        by_cases hij : i = j
        · rw [hij, hVeq j (le_refl m)] at hi; exact hi
        · exact absurd (Set.mem_iUnion₂.mpr ⟨i, hij, hi⟩) hx
      obtain ⟨W, hWo, hGW, hWcl⟩ := normal_exists_closure_subset hGo.isClosed_compl (hU j) hsub
      refine ⟨fun i => if i = j then W else V i, ?_, ?_, ?_, ?_⟩
      · intro i; by_cases hij : i = j <;> simp [hij, hWo, hVo i]
      · intro i hi
        by_cases hij : i = j
        · simpa [hij] using hWcl
        · have him : i.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (Fin.val_ne_of_ne hij)
          simpa [hij] using hVcl i him
      · intro i hi
        have hij : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_gt hi)
        simp [hij, hVeq i (Nat.le_of_succ_le hi)]
      · intro x
        by_cases hxG : x ∈ G
        · obtain ⟨i, hij, hi⟩ := Set.mem_iUnion₂.mp hxG
          exact ⟨i, by simp [hij, hi]⟩
        · exact ⟨j, by simp [hGW hxG]⟩
  obtain ⟨V, hVo, hVcl, _, hVcov⟩ := step k (le_refl k)
  exact ⟨V, hVo, fun i => hVcl i i.2, hVcov⟩

private lemma exists_partition_of_unity {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {k : ℕ} (U : Fin k → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ (ρ : Fin k → C(X, ℝ)) (K : Fin k → Set X),
      (∀ i, IsClosed (K i) ∧ K i ⊆ U i) ∧
      (∀ i x, 0 ≤ ρ i x) ∧
      (∀ i x, x ∉ K i → ρ i x = 0) ∧
      ∀ x, ∑ i : Fin k, ρ i x = 1 := by
  obtain ⟨V, hVo, hVcl, hVcov⟩ := exists_shrunk_cover U hU hcov
  obtain ⟨W, _, hWcl, hWcov⟩ := exists_shrunk_cover V hVo hVcov
  have hex : ∀ i : Fin k, ∃ g : C(X, ℝ),
      (∀ x, 0 ≤ g x) ∧ (∀ x ∈ W i, g x = 1) ∧ (∀ x, x ∉ V i → g x = 0) := by
    intro i
    have hdisj : Disjoint (V i)ᶜ (closure (W i)) :=
      (Set.disjoint_compl_right_iff_subset.mpr (hWcl i)).symm
    obtain ⟨g, hg0, hg1, hgr⟩ :=
      exists_continuous_zero_one_of_isClosed (hVo i).isClosed_compl isClosed_closure hdisj
    exact ⟨g, fun x => (hgr x).1, fun x hx => hg1 (subset_closure hx), fun x hx => hg0 hx⟩
  choose g hg0 hg1 hgsupp using hex
  have hsum_pos : ∀ x : X, 0 < ∑ i : Fin k, g i x := by
    intro x
    obtain ⟨i₀, hi₀⟩ := hWcov x
    have hle : g i₀ x ≤ ∑ i : Fin k, g i x :=
      Finset.single_le_sum (fun i _ => hg0 i x) (Finset.mem_univ i₀)
    linarith [hg1 i₀ x hi₀]
  let ρ : Fin k → C(X, ℝ) := fun i =>
    ⟨fun x => g i x / ∑ j : Fin k, g j x,
     (g i).continuous.div (continuous_finsetSum _ fun j _ => (g j).continuous)
       (fun x => ne_of_gt (hsum_pos x))⟩
  refine ⟨ρ, fun i => closure (V i), fun i => ⟨isClosed_closure, hVcl i⟩, ?_, ?_, ?_⟩
  · intro i x; exact div_nonneg (hg0 i x) (le_of_lt (hsum_pos x))
  · intro i x hx
    have hxV : x ∉ V i := fun h => hx (subset_closure h)
    change g i x / _ = 0
    rw [hgsupp i x hxV, zero_div]
  · intro x
    change ∑ i : Fin k, g i x / (∑ j : Fin k, g j x) = 1
    rw [← Finset.sum_div, div_self (ne_of_gt (hsum_pos x))]

private lemma continuousAt_of_subtype_open {X : Type u} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] {U : Set X} (hU : IsOpen U)
    {f : X → Z} {g : U → Z} (hg : Continuous g) (heq : ∀ q : U, g q = f q.1)
    {x : X} (hx : x ∈ U) : ContinuousAt f x := by
  have hgo : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg.congr heq
  exact hgo.continuousAt (hU.mem_nhds hx)

private lemma continuous_glue_open_closed {X : Type u} {Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z]
    {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (f z₀ : X → Z) (hfU : Continuous (fun p : U => f p.1))
    (hz₀ : Continuous z₀) (hoff : ∀ x, x ∉ K → f x = z₀ x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxU : x ∈ U
  · exact continuousAt_of_subtype_open hU hfU (fun _ => rfl) hxU
  · have hxK : x ∈ Kᶜ := fun h => hxU (hKU h)
    refine hz₀.continuousAt.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact (hoff y hy).symm

private lemma bundle_section_zero_cont {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) :
    Continuous (fun x : X => (⟨x, (0 : E.Fiber x)⟩ : Σ x, E.Fiber x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨ι, fι, U, hU, hx₀, φ, _, hφinv⟩ := E.locally_trivial x₀
  let _ : Fintype ι := fι
  refine continuousAt_of_subtype_open hU
    (hφinv.comp (continuous_id.prodMk (continuous_const (y := (0 : ι → ℂ)))))
    (fun q => by simp) hx₀

private lemma bundle_section_add_cont {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) {s₁ s₂ : ∀ x, E.Fiber x}
    (h₁ : Continuous (fun x : X => (⟨x, s₁ x⟩ : Σ x, E.Fiber x)))
    (h₂ : Continuous (fun x : X => (⟨x, s₂ x⟩ : Σ x, E.Fiber x))) :
    Continuous (fun x : X => (⟨x, s₁ x + s₂ x⟩ : Σ x, E.Fiber x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨ι, fι, U, hU, hx₀, φ, hφ, hφinv⟩ := E.locally_trivial x₀
  let _ : Fintype ι := fι
  have hc₁ : Continuous (fun q : U => φ q.1 q.2 (s₁ q.1)) :=
    hφ.comp (Continuous.subtype_mk (h₁.comp continuous_subtype_val) fun q => q.2)
  have hc₂ : Continuous (fun q : U => φ q.1 q.2 (s₂ q.1)) :=
    hφ.comp (Continuous.subtype_mk (h₂.comp continuous_subtype_val) fun q => q.2)
  refine continuousAt_of_subtype_open hU
    (hφinv.comp (continuous_id.prodMk (hc₁.add hc₂)))
    (fun q => by simp [← map_add]) hx₀

private lemma bundle_section_smul_cont {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) (f : C(X, ℂ)) {s₁ : ∀ x, E.Fiber x}
    (h₁ : Continuous (fun x : X => (⟨x, s₁ x⟩ : Σ x, E.Fiber x))) :
    Continuous (fun x : X => (⟨x, f x • s₁ x⟩ : Σ x, E.Fiber x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨ι, fι, U, hU, hx₀, φ, hφ, hφinv⟩ := E.locally_trivial x₀
  let _ : Fintype ι := fι
  have hc₁ : Continuous (fun q : U => φ q.1 q.2 (s₁ q.1)) :=
    hφ.comp (Continuous.subtype_mk (h₁.comp continuous_subtype_val) fun q => q.2)
  refine continuousAt_of_subtype_open hU
    (hφinv.comp (continuous_id.prodMk
      ((f.continuous.comp continuous_subtype_val).smul hc₁)))
    (fun q => by simp [← map_smul]) hx₀

private instance instZeroSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : Zero (SectionSpace E) :=
  ⟨⟨fun _ => 0, bundle_section_zero_cont E⟩⟩

private instance instAddSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : Add (SectionSpace E) :=
  ⟨fun s₁ s₂ => ⟨fun x => s₁.1 x + s₂.1 x, bundle_section_add_cont E s₁.2 s₂.2⟩⟩

private instance instNegSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : Neg (SectionSpace E) :=
  ⟨fun s₁ => ⟨fun x => -s₁.1 x, by simpa using bundle_section_smul_cont E (-1) s₁.2⟩⟩

private instance instSubSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : Sub (SectionSpace E) :=
  ⟨fun s₁ s₂ => s₁ + -s₂⟩

private instance instAddCommGroupSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : AddCommGroup (SectionSpace E) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  sub := Sub.sub
  add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => add_zero _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
  add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance instModuleSection {X : Type u} [TopologicalSpace X]
    (E : ComplexVecBundle X) : Module C(X, ℂ) (SectionSpace E) where
  smul f s := ⟨fun x => f x • s.1 x, bundle_section_smul_cont E f s.2⟩
  one_smul _ := Subtype.ext (funext fun _ => one_smul ℂ _)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => mul_smul _ _ _)
  smul_zero _ := Subtype.ext (funext fun _ => smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (funext fun _ => add_smul _ _ _)
  zero_smul _ := Subtype.ext (funext fun _ => zero_smul ℂ _)

private lemma section_sum_apply {X : Type u} [TopologicalSpace X]
    {E : ComplexVecBundle X} {α : Type*} (s : Finset α) (f : α → SectionSpace E) (x : X) :
    (∑ a ∈ s, f a).1 x = ∑ a ∈ s, (f a).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact congrArg ((f a).1 x + ·) ih

private def sectionFGProj {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : ComplexVecBundle X) : FGProjMod C(X, ℂ) := by
  classical
  choose ι fι U hUopen hxU φ hφ hφinv using fun x : X => E.locally_trivial x
  let _ : ∀ x, Fintype (ι x) := fι
  have hex_pts : ∃ pts : Finset X, (Set.univ : Set X) ⊆ ⋃ x ∈ pts, U x :=
    isCompact_univ.elim_finite_subcover U hUopen (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let pts : Finset X := hex_pts.choose
  have hpts : (Set.univ : Set X) ⊆ ⋃ x ∈ pts, U x := hex_pts.choose_spec
  let k := Fintype.card pts
  let pt : Fin k ≃ pts := (Fintype.equivFin pts).symm
  let Ui : Fin k → Set X := fun i => U (pt i).1
  have hUi : ∀ i, IsOpen (Ui i) := fun i => hUopen (pt i).1
  have hUicov : ∀ x : X, ∃ i, x ∈ Ui i := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hpts (Set.mem_univ x))
    exact ⟨pt.symm ⟨y, hy⟩, by simpa [Ui] using hxy⟩
  have hpu := exists_partition_of_unity Ui hUi hUicov
  let ρ : Fin k → C(X, ℝ) := hpu.choose
  let K : Fin k → Set X := hpu.choose_spec.choose
  have hK := hpu.choose_spec.choose_spec.1
  have hρ0 := hpu.choose_spec.choose_spec.2.1
  have hρsupp := hpu.choose_spec.choose_spec.2.2.1
  have hρsum := hpu.choose_spec.choose_spec.2.2.2
  let sq : Fin k → C(X, ℂ) := fun i =>
    ⟨fun x => (Real.sqrt (ρ i x) : ℂ),
     Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (ρ i).continuous)⟩
  have hsq_off : ∀ i x, x ∉ K i → sq i x = 0 := fun i x hx => by
    change (Real.sqrt (ρ i x) : ℂ) = 0
    rw [hρsupp i x hx, Real.sqrt_zero, Complex.ofReal_zero]
  have hsq_sum : ∀ x, ∑ i : Fin k, sq i x * sq i x = 1 := fun x => by
    have h1 : ∀ i : Fin k, sq i x * sq i x = (ρ i x : ℂ) := fun i => by
      change (Real.sqrt (ρ i x) : ℂ) * (Real.sqrt (ρ i x) : ℂ) = (ρ i x : ℂ)
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ0 i x)]
    simp_rw [h1]
    rw [← Complex.ofReal_sum, hρsum x, Complex.ofReal_one]
  let J : Type := Σ i : Fin k, ι (pt i).1
  let eJ : ULift.{u} (Fin (Fintype.card J)) ≃ J :=
    Equiv.ulift.trans (Fintype.equivFin J).symm
  let αFun : SectionSpace E → (ULift.{u} (Fin (Fintype.card J)) → C(X, ℂ)) := fun s idx =>
    let i := (eJ idx).1
    let j := (eJ idx).2
    ⟨fun x => if hx : x ∈ Ui i then sq i x * φ (pt i).1 x hx (s.1 x) j else 0,
     continuous_glue_open_closed (hUi i) (hK i).1 (hK i).2 _ (fun _ => 0)
       (by
         have hsub : Continuous (fun q : Ui i =>
             sq i q.1 * φ (pt i).1 q.1 q.2 (s.1 q.1) j) :=
           ((sq i).continuous.comp continuous_subtype_val).mul
             ((continuous_apply j).comp ((hφ (pt i).1).comp
               (Continuous.subtype_mk (s.2.comp continuous_subtype_val) fun q => q.2)))
         exact hsub.congr fun q => by simp [q.2])
       continuous_const
       (fun x hx => by by_cases h : x ∈ Ui i <;> simp [h, hsq_off i x hx])⟩
  let α : SectionSpace E →ₗ[C(X, ℂ)] (ULift.{u} (Fin (Fintype.card J)) → C(X, ℂ)) :=
    { toFun := αFun
      map_add' := fun s₁ s₂ => funext fun idx => ContinuousMap.ext fun x => by
        change (if hx : x ∈ Ui (eJ idx).1 then
            sq (eJ idx).1 x * φ (pt (eJ idx).1).1 x hx (s₁.1 x + s₂.1 x) (eJ idx).2 else 0) =
          (if hx : x ∈ Ui (eJ idx).1 then
            sq (eJ idx).1 x * φ (pt (eJ idx).1).1 x hx (s₁.1 x) (eJ idx).2 else 0) +
          (if hx : x ∈ Ui (eJ idx).1 then
            sq (eJ idx).1 x * φ (pt (eJ idx).1).1 x hx (s₂.1 x) (eJ idx).2 else 0)
        split_ifs with hx
        · rw [map_add, Pi.add_apply, mul_add]
        · simp
      map_smul' := fun f s => funext fun idx => ContinuousMap.ext fun x => by
        change (if hx : x ∈ Ui (eJ idx).1 then
            sq (eJ idx).1 x * φ (pt (eJ idx).1).1 x hx (f x • s.1 x) (eJ idx).2 else 0) =
          f x * (if hx : x ∈ Ui (eJ idx).1 then
            sq (eJ idx).1 x * φ (pt (eJ idx).1).1 x hx (s.1 x) (eJ idx).2 else 0)
        split_ifs with hx
        · rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
        · simp }
  let βTerm : (ULift.{u} (Fin (Fintype.card J)) → C(X, ℂ)) → Fin k → SectionSpace E :=
    fun g i =>
      ⟨fun x => if hx : x ∈ Ui i then
          sq i x • (φ (pt i).1 x hx).symm (fun j => g (eJ.symm ⟨i, j⟩) x)
        else 0,
       continuous_glue_open_closed (hUi i) (hK i).1 (hK i).2 _
         (fun x => (⟨x, (0 : E.Fiber x)⟩ : Σ x, E.Fiber x))
         (by
           have hvec : Continuous (fun q : Ui i =>
               sq i q.1 • (fun j : ι (pt i).1 => g (eJ.symm ⟨i, j⟩) q.1)) :=
             ((sq i).continuous.comp continuous_subtype_val).smul
               (continuous_pi fun j => (g (eJ.symm ⟨i, j⟩)).continuous.comp continuous_subtype_val)
           have hsub : Continuous (fun q : Ui i =>
               (⟨q.1, (φ (pt i).1 q.1 q.2).symm
                 (sq i q.1 • fun j => g (eJ.symm ⟨i, j⟩) q.1)⟩ : Σ x, E.Fiber x)) :=
             (hφinv (pt i).1).comp (continuous_id.prodMk hvec)
           exact hsub.congr fun q => by simp only [map_smul, dif_pos q.2])
         (bundle_section_zero_cont E)
         (fun x hx => by by_cases h : x ∈ Ui i <;> simp [h, hsq_off i x hx])⟩
  let β : (ULift.{u} (Fin (Fintype.card J)) → C(X, ℂ)) →ₗ[C(X, ℂ)] SectionSpace E :=
    { toFun := fun g => ∑ i : Fin k, βTerm g i
      map_add' := fun g₁ g₂ => Subtype.ext (funext fun x => by
        change (∑ i, βTerm (g₁ + g₂) i).1 x = (∑ i, βTerm g₁ i).1 x + (∑ i, βTerm g₂ i).1 x
        rw [section_sum_apply, section_sum_apply, section_sum_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [βTerm]; split_ifs with hx
        · change sq i x • (φ _ x hx).symm ((fun j => g₁ _ x) + (fun j => g₂ _ x)) = _
          rw [map_add, smul_add]
        · simp)
      map_smul' := fun f g => Subtype.ext (funext fun x => by
        change (∑ i, βTerm (f • g) i).1 x = f x • (∑ i, βTerm g i).1 x
        rw [section_sum_apply, section_sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [βTerm]; split_ifs with hx
        · change sq i x • (φ _ x hx).symm (f x • fun j => g _ x) = _
          rw [map_smul, smul_comm]
        · simp) }
  refine fgProjOfSplit (SectionSpace E) (Fintype.card J) α β fun s => ?_
  apply Subtype.ext; funext x
  change (∑ i : Fin k, βTerm (αFun s) i).1 x = s.1 x
  rw [section_sum_apply]
  have hterm : ∀ i : Fin k, (βTerm (αFun s) i).1 x = (sq i x * sq i x) • s.1 x := fun i => by
    dsimp only [βTerm, αFun]
    by_cases hx : x ∈ Ui i
    · have harg : (fun j : ι (pt i).1 => α s (eJ.symm ⟨i, j⟩) x) =
          sq i x • φ (pt i).1 x hx (s.1 x) := by
        funext j
        change (if hx' : x ∈ Ui (eJ (eJ.symm ⟨i, j⟩)).1 then
          sq (eJ (eJ.symm ⟨i, j⟩)).1 x *
            φ (pt (eJ (eJ.symm ⟨i, j⟩)).1).1 x hx' (s.1 x) (eJ (eJ.symm ⟨i, j⟩)).2
          else 0) = sq i x * φ (pt i).1 x hx (s.1 x) j
        rw [Equiv.apply_symm_apply]; exact dif_pos hx
      change (if hx' : x ∈ Ui i then
        sq i x • (φ (pt i).1 x hx').symm (fun j => α s (eJ.symm ⟨i, j⟩) x) else 0) = _
      rw [dif_pos hx, harg, map_smul, LinearEquiv.symm_apply_apply, mul_smul]
    · have hk : x ∉ K i := fun h => hx ((hK i).2 h)
      simp [dif_neg hx, hsq_off i x hk]
  simp_rw [hterm, ← Finset.sum_smul, hsq_sum x, one_smul]

private lemma sectionFGProj_isSection {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : ComplexVecBundle X) :
    IsSectionModule E (sectionFGProj E) :=
  ⟨id, Function.bijective_id, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private lemma projClass_eq_of_isSection {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {E : ComplexVecBundle X} {P : FGProjMod C(X, ℂ)}
    (hP : IsSectionModule E P) : projClass P = projClass (sectionFGProj E) := by
  obtain ⟨e, hbij, hadd, hsmul⟩ := hP
  let lin : P.Carrier →ₗ[C(X, ℂ)] SectionSpace E :=
    { toFun := e
      map_add' := fun p q => Subtype.ext (funext (hadd p q))
      map_smul' := fun f p => Subtype.ext (funext (hsmul f p)) }
  exact projClass_eq_of_equiv (LinearEquiv.ofBijective lin hbij)

private def sectionIsoEquiv {X : Type u} [TopologicalSpace X]
    {E F : ComplexVecBundle X} (φ : VecBundleIso E F) :
    SectionSpace E ≃ₗ[C(X, ℂ)] SectionSpace F where
  toFun s := ⟨fun x => φ.equiv x (s.1 x), φ.continuous_toFun.comp s.2⟩
  invFun s := ⟨fun x => (φ.equiv x).symm (s.1 x), φ.continuous_invFun.comp s.2⟩
  left_inv s := Subtype.ext (funext fun x => (φ.equiv x).symm_apply_apply (s.1 x))
  right_inv s := Subtype.ext (funext fun x => (φ.equiv x).apply_symm_apply (s.1 x))
  map_add' s₁ s₂ := Subtype.ext (funext fun x => map_add (φ.equiv x) (s₁.1 x) (s₂.1 x))
  map_smul' f s := Subtype.ext (funext fun x => map_smul (φ.equiv x) (f x) (s.1 x))

private def sectionWhitneyEquiv {X : Type u} [TopologicalSpace X]
    (E F : ComplexVecBundle X) :
    SectionSpace (whitneySum E F) ≃ₗ[C(X, ℂ)] (SectionSpace E × SectionSpace F) where
  toFun s :=
    have hd : Continuous (fun x : X =>
        ((⟨x, (s.1 x).1⟩ : Σ x, E.Fiber x), (⟨x, (s.1 x).2⟩ : Σ x, F.Fiber x))) :=
      @Continuous.comp X (Σ x, (whitneySum E F).Fiber x) _ _ (whitneyTop E F) _ _ _
        (@continuous_induced_dom _ _
          (fun p : Σ x, E.Fiber x × F.Fiber x =>
            ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x))) _) s.2
    (⟨fun x => (s.1 x).1, continuous_fst.comp hd⟩,
     ⟨fun x => (s.1 x).2, continuous_snd.comp hd⟩)
  invFun p :=
    ⟨fun x => (p.1.1 x, p.2.1 x),
     (@continuous_induced_rng _ _ _
       (fun p : Σ x, E.Fiber x × F.Fiber x =>
         ((⟨p.1, p.2.1⟩ : Σ x, E.Fiber x), (⟨p.1, p.2.2⟩ : Σ x, F.Fiber x))) _ _).mpr
       (p.1.2.prodMk p.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def sectionZeroEquiv (X : Type u) [TopologicalSpace X] :
    SectionSpace (zeroBundle X) ≃ₗ[C(X, ℂ)] PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨fun _ => show (zeroBundle X).Fiber _ from PUnit.unit,
    continuous_induced_rng.mpr continuous_id⟩
  left_inv s := Subtype.ext (funext fun x =>
    show PUnit.unit = (s.1 x : PUnit.{u + 1}) from Subsingleton.elim _ _)
  right_inv u := Subsingleton.elim _ u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def swanMonoidHom (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : VecBundleMonoid X →+ K0 C(X, ℂ) where
  toFun := Quotient.lift (fun E => projClass (sectionFGProj E))
    fun _ _ ⟨φ⟩ => projClass_eq_of_equiv (sectionIsoEquiv φ)
  map_zero' := (projClass_eq_of_equiv (sectionZeroEquiv X)).trans (projClass_zero C(X, ℂ))
  map_add' a b := Quotient.inductionOn₂ a b fun E F =>
    (projClass_eq_of_equiv (sectionWhitneyEquiv E F)).trans
      (projClass_sum (sectionFGProj E) (sectionFGProj F))

private noncomputable def swanHom (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : KTop0 X →+ K0 C(X, ℂ) :=
  Algebra.GrothendieckAddGroup.lift (swanMonoidHom X)

private lemma swanHom_bundleClass {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (E : ComplexVecBundle X) :
    swanHom X (bundleClass E) = projClass (sectionFGProj E) :=
  by
    exact DFunLike.congr_fun
      (Algebra.GrothendieckAddGroup.lift.symm_apply_apply (swanMonoidHom X))
      (Quotient.mk (vecBundleSetoid X) E : VecBundleMonoid X)

private lemma existsUnique_swanHom (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    ∃! swan : KTop0 X →+ K0 C(X, ℂ), IsSwanHom X swan := by
  refine ⟨swanHom X, fun E => ⟨sectionFGProj E, sectionFGProj_isSection E, swanHom_bundleClass E⟩,
    ?_⟩
  intro σ hσ
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  apply AddMonoidHom.ext; intro a
  refine Quotient.inductionOn a fun E => ?_
  obtain ⟨P, hP, hσE⟩ := hσ E
  change σ (bundleClass E) = swanHom X (bundleClass E)
  rw [hσE, swanHom_bundleClass, projClass_eq_of_isSection hP]

/-! ### Section C. Kato–Nagy projection bundles, Moore–Penrose inverses, Atiyah–Jänich index -/

private lemma isUnit_of_coercive_sa {A : Hilb →L[ℂ] Hilb} (hsa : A.adjoint = A)
    {δ : ℝ} (hδ : 0 < δ)
    (hco : ∀ v : Hilb, δ * ‖v‖ ^ 2 ≤ RCLike.re (@inner ℂ Hilb _ v (A v))) :
    IsUnit A := by
  have hlow : ∀ v : Hilb, δ * ‖v‖ ≤ ‖A v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : δ * ‖v‖ ^ 2 ≤ ‖v‖ * ‖A v‖ :=
        (hco v).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm v (A v)))
      nlinarith
  have hinj : Function.Injective A := by
    intro u v huv
    have h0 : ‖A (u - v)‖ = 0 := by rw [map_sub, huv, sub_self, norm_zero]
    have : ‖u - v‖ ≤ 0 := by nlinarith [hlow (u - v), norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  let R : Submodule ℂ Hilb := LinearMap.range A.toLinearMap
  have hclosed : IsClosed (R : Set Hilb) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq hy
    choose v hv using hseq
    have hcau : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : δ * ‖v m - v n‖ ≤ ‖A (v m - v n)‖ := hlow (v m - v n)
      have h2 : ‖A (v m - v n)‖ < δ * ε := by
        have hmn : A (v m - v n) = seq m - seq n := by
          rw [map_sub]; exact congrArg₂ (· - ·) (hv m) (hv n)
        rw [hmn, ← dist_eq_norm]; exact hN m hm n hn
      rw [dist_eq_norm]
      have : δ * ‖v m - v n‖ < δ * ε := lt_of_le_of_lt h1 h2
      exact lt_of_mul_lt_mul_left this (le_of_lt hδ)
    obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hcau
    have hAv : Filter.Tendsto (fun n => seq n) Filter.atTop (nhds (A v₀)) := by
      have h := A.continuous.continuousAt.tendsto.comp hv₀
      exact h.congr fun n => hv n
    exact ⟨v₀, tendsto_nhds_unique hAv hy⟩
  have _ : CompleteSpace R := hclosed.isComplete.completeSpace_coe
  have hsurj : Function.Surjective A := by
    intro y
    have hmem : y - (R.starProjection y) ∈ Rᗮ := by
      exact R.sub_starProjection_mem_orthogonal y
    set w := y - R.starProjection y
    have h0 : @inner ℂ Hilb _ (A w) w = 0 :=
      (Submodule.mem_orthogonal R w).mp hmem (A w) ⟨w, rfl⟩
    have h0' : @inner ℂ Hilb _ w (A w) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left A w w, hsa, h0]
    have hw0 : w = 0 := by
      have hc := hco w; rw [h0', map_zero] at hc
      have : ‖w‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))
    have hyR : y ∈ R := by
      have : y = R.starProjection y := sub_eq_zero.mp hw0
      rw [this]; exact Submodule.starProjection_apply_mem R y
    exact hyR
  let e : Hilb ≃L[ℂ] Hilb := LinearEquiv.toContinuousLinearEquivOfContinuous
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩) A.continuous
  exact ⟨⟨A, (e.symm : Hilb →L[ℂ] Hilb),
    ContinuousLinearMap.ext fun v => e.apply_symm_apply v,
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v⟩, rfl⟩

private lemma clm_inv_mul {A : Hilb →L[ℂ] Hilb} (h : IsUnit A) :
    Ring.inverse A * A = 1 ∧ A * Ring.inverse A = 1 :=
  ⟨Ring.inverse_mul_cancel A h, Ring.mul_inverse_cancel A h⟩

private lemma continuous_clm_inverse {Y : Type*} [TopologicalSpace Y]
    {A : Y → Hilb →L[ℂ] Hilb} (hA : Continuous A) (hu : ∀ y, IsUnit (A y)) :
    Continuous (fun y => Ring.inverse (A y)) :=
  continuous_iff_continuousAt.mpr fun y => by
    have h1 : ContinuousAt Ring.inverse ((hu y).unit : Hilb →L[ℂ] Hilb) :=
      NormedRing.inverse_continuousAt (hu y).unit
    rw [IsUnit.unit_spec] at h1
    exact h1.comp hA.continuousAt

private def katoU (P Q : Hilb →L[ℂ] Hilb) : Hilb →L[ℂ] Hilb :=
  P * Q + (1 - P) * (1 - Q)

private lemma katoU_identities {P Q : Hilb →L[ℂ] Hilb} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoU P Q * katoU Q P = 1 - (P - Q) * (P - Q) ∧
    katoU Q P * katoU P Q = 1 - (P - Q) * (P - Q) ∧
    katoU P Q * Q = P * Q ∧
    P * katoU P Q = P * Q := by
  have expand : ∀ {A B : Hilb →L[ℂ] Hilb}, A * A = A → B * B = B →
      katoU A B * katoU B A = 1 - (A - B) * (A - B) := fun {A B} hA hB => by
    have h1 : (A * B) * (B * A) = A * B * A := by rw [← mul_assoc, mul_assoc A B B, hB]
    have h2 : (1 - A) * (1 - B) = 1 - A - B + A * B := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    have h3 : (1 - B) * (1 - A) = 1 - B - A + B * A := by
      simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    dsimp only [katoU]; rw [h2, h3]
    have hB' : ∀ X, B * (B * X) = B * X := fun X => by rw [← mul_assoc, hB]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hA, hB, hB']
    abel
  have hQP_sq : (Q - P) * (Q - P) = (P - Q) * (P - Q) := by
    have : Q - P = -(P - Q) := by abel
    rw [this, neg_mul_neg]
  refine ⟨expand hP hQ, (expand hQ hP).trans (by rw [hQP_sq]), ?_, ?_⟩
  · simp only [katoU, add_mul, sub_mul, mul_sub, one_mul, mul_assoc, hQ, sub_self, add_zero]
  · have hP' : ∀ X, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hP]
    simp only [katoU, mul_add, mul_sub, sub_mul, mul_one, one_mul, hP, hP',
      sub_self, add_zero]

private lemma katoU_isUnit {P Q : Hilb →L[ℂ] Hilb} (hP : P * P = P) (hQ : Q * Q = Q)
    (hnorm : ‖P - Q‖ < 1) : IsUnit (katoU P Q) := by
  obtain ⟨h1, h2, _, _⟩ := katoU_identities hP hQ
  have hsq : ‖(P - Q) * (P - Q)‖ < 1 :=
    (norm_mul_le _ _).trans_lt (by nlinarith [norm_nonneg (P - Q)])
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hsq
  let uinv : Hilb →L[ℂ] Hilb := (u⁻¹ : (Hilb →L[ℂ] Hilb)ˣ)
  refine ⟨⟨katoU P Q, katoU Q P * uinv, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, h1, ← hu]; exact u.mul_inv
  · have hcomm : u.1 * katoU Q P = katoU Q P * u.1 := by
      calc u.1 * katoU Q P = (katoU Q P * katoU P Q) * katoU Q P := by rw [hu, h2]
        _ = katoU Q P * (katoU P Q * katoU Q P) := by rw [mul_assoc]
        _ = katoU Q P * u.1 := by rw [h1, hu]
    have hinv_comm : katoU Q P * uinv = uinv * katoU Q P := by
      calc katoU Q P * uinv
          = uinv * (u.1 * katoU Q P) * uinv := by rw [← mul_assoc, u.inv_mul, one_mul]
        _ = uinv * (katoU Q P * u.1) * uinv := by rw [hcomm]
        _ = uinv * katoU Q P := by rw [mul_assoc, mul_assoc, u.mul_inv, mul_one]
    rw [hinv_comm]
    calc uinv * katoU Q P * katoU P Q
        = uinv * (katoU Q P * katoU P Q) := by rw [mul_assoc]
      _ = 1 := by rw [h2, ← hu]; exact u.inv_mul

private lemma katoU_intertwine {P Q : Hilb →L[ℂ] Hilb} (hP : P * P = P) (hQ : Q * Q = Q)
    (hnorm : ‖P - Q‖ < 1) :
    katoU P Q * Q = P * katoU P Q ∧
    Q * Ring.inverse (katoU P Q) = Ring.inverse (katoU P Q) * P := by
  obtain ⟨_, _, h3, h4⟩ := katoU_identities hP hQ
  have hPQ : katoU P Q * Q = P * katoU P Q := h3.trans h4.symm
  obtain ⟨hinvL, hinvR⟩ := clm_inv_mul (katoU_isUnit hP hQ hnorm)
  refine ⟨hPQ, ?_⟩
  calc Q * Ring.inverse (katoU P Q)
      = Ring.inverse (katoU P Q) * (katoU P Q * Q) * Ring.inverse (katoU P Q) := by
        rw [← mul_assoc, hinvL, one_mul]
    _ = Ring.inverse (katoU P Q) * (P * katoU P Q) * Ring.inverse (katoU P Q) := by rw [hPQ]
    _ = Ring.inverse (katoU P Q) * P := by rw [mul_assoc, mul_assoc, hinvR, mul_one]

private def projSub (P : Hilb →L[ℂ] Hilb) : Submodule ℂ Hilb :=
  LinearMap.range P.toLinearMap

private lemma mem_projSub_iff {P : Hilb →L[ℂ] Hilb} (hP : P * P = P) (v : Hilb) :
    v ∈ projSub P ↔ P v = v :=
  ⟨fun ⟨u, hu⟩ => hu ▸ DFunLike.congr_fun hP u, fun hv => ⟨v, hv⟩⟩

private def katoEquiv {P Q : Hilb →L[ℂ] Hilb} (hP : P * P = P) (hQ : Q * Q = Q)
    (hnorm : ‖P - Q‖ < 1) : projSub Q ≃ₗ[ℂ] projSub P :=
  have h1 := (katoU_intertwine hP hQ hnorm).1
  have h2 := (katoU_intertwine hP hQ hnorm).2
  have hL := (clm_inv_mul (katoU_isUnit hP hQ hnorm)).1
  have hR := (clm_inv_mul (katoU_isUnit hP hQ hnorm)).2
  { toFun := fun v => ⟨katoU P Q v.1, (mem_projSub_iff hP _).mpr <| by
      have hv := (mem_projSub_iff hQ v.1).mp v.2
      have h1v : katoU P Q (Q v.1) = P (katoU P Q v.1) := DFunLike.congr_fun h1 v.1
      rw [hv] at h1v; exact h1v.symm⟩
    invFun := fun w => ⟨Ring.inverse (katoU P Q) w.1, (mem_projSub_iff hQ _).mpr <| by
      have hw := (mem_projSub_iff hP w.1).mp w.2
      have h2w : Q (Ring.inverse (katoU P Q) w.1) = Ring.inverse (katoU P Q) (P w.1) :=
        DFunLike.congr_fun h2 w.1
      rw [hw] at h2w; exact h2w⟩
    left_inv := fun v => Subtype.ext (by simpa using DFunLike.congr_fun hL v.1)
    right_inv := fun w => Subtype.ext (by simpa using DFunLike.congr_fun hR w.1)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }

private def uliftLinearEquiv (V : Type) [AddCommGroup V] [Module ℂ V] :
    ULift.{u} V ≃ₗ[ℂ] V where
  toFun v := v.down
  invFun v := ULift.up v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance instAddCommGroupULiftProj (P : Hilb →L[ℂ] Hilb) :
    AddCommGroup (ULift.{u} (projSub P)) := ULift.addCommGroup

private instance instModuleULiftProj (P : Hilb →L[ℂ] Hilb) :
    Module ℂ (ULift.{u} (projSub P)) := ULift.module'

private abbrev projBundleTop {X : Type u} [TopologicalSpace X]
    (P : C(X, Hilb →L[ℂ] Hilb)) :
    TopologicalSpace (Σ x : X, ULift.{u} (projSub (P x))) :=
  TopologicalSpace.induced
    (fun p : Σ x : X, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1))
    instTopologicalSpaceProd

private lemma katoEquiv_apply_val {A B : Hilb →L[ℂ] Hilb}
    (hA : A * A = A) (hB : B * B = B) (hn : ‖A - B‖ < 1) (y : projSub B) :
    ((katoEquiv hA hB hn) y).1 = katoU A B y.1 := by
  rfl

private lemma katoEquiv_symm_val {A B : Hilb →L[ℂ] Hilb}
    (hA : A * A = A) (hB : B * B = B) (hn : ‖A - B‖ < 1) (y : projSub A) :
    ((katoEquiv hA hB hn).symm y).1 = Ring.inverse (katoU A B) y.1 := by
  rfl

private def projBundle {X : Type u} [TopologicalSpace X]
    (P : C(X, Hilb →L[ℂ] Hilb)) (hP : ∀ x, P x * P x = P x)
    (hfin : ∀ x, Module.Finite ℂ (projSub (P x))) : ComplexVecBundle X where
  Fiber x := ULift.{u} (projSub (P x))
  topSpace := projBundleTop P
  continuous_proj :=
    @Continuous.comp (Σ x : X, ULift.{u} (projSub (P x))) (X × Hilb) X
      (projBundleTop P) _ _ (fun p => (p.1, p.2.down.1)) Prod.fst continuous_fst
      (@continuous_induced_dom _ _
        (fun p : Σ x : X, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _)
  locally_trivial x₀ := by
    have _ : Module.Finite ℂ (projSub (P x₀)) := hfin x₀
    let r := Module.finrank ℂ (projSub (P x₀))
    let b : Module.Basis (Fin r) ℂ (projSub (P x₀)) := Module.finBasis ℂ (projSub (P x₀))
    let U : Set X := {x : X | ‖P x - P x₀‖ < 1}
    have hU : IsOpen U :=
      isOpen_lt (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const
    have hx₀ : x₀ ∈ U := by simp [U]
    let φ : ∀ x, x ∈ U → ULift.{u} (projSub (P x)) ≃ₗ[ℂ] (Fin r → ℂ) := fun x hx =>
      (uliftLinearEquiv (projSub (P x))).trans
        (((katoEquiv (hP x) (hP x₀) hx).symm).trans b.equivFun)
    have hkU_cont : Continuous (fun x : X => katoU (P x) (P x₀)) :=
      (P.continuous.mul continuous_const).add
        ((continuous_const.sub P.continuous).mul continuous_const)
    have hinvU : Continuous (fun q : U => Ring.inverse (katoU (P q.1) (P x₀))) :=
      continuous_clm_inverse (hkU_cont.comp continuous_subtype_val)
        (fun q => katoU_isUnit (hP q.1) (hP x₀) q.2)
    have hcoord_cont : ∀ i : Fin r, Continuous (fun v : Hilb =>
        b.equivFun ⟨P x₀ v, ⟨v, rfl⟩⟩ i) := fun i => by
      let li : projSub (P x₀) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp b.equivFun.toLinearMap
      exact li.continuous_of_finiteDimensional.comp
        ((P x₀).continuous.subtype_mk fun v => ⟨v, rfl⟩)
    have hd : @Continuous (Σ x : X, ULift.{u} (projSub (P x))) (X × Hilb) (projBundleTop P) _
        (fun p => (p.1, p.2.down.1)) :=
      @continuous_induced_dom _ _
        (fun p : Σ x : X, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _
    have hsubd : @Continuous {q : Σ x : X, ULift.{u} (projSub (P x)) // q.1 ∈ U} (X × Hilb)
        (@instTopologicalSpaceSubtype _ _ (projBundleTop P)) _
        (fun p => (p.1.1, p.1.2.down.1)) :=
      @Continuous.comp {q : Σ x : X, ULift.{u} (projSub (P x)) // q.1 ∈ U}
        (Σ x : X, ULift.{u} (projSub (P x))) (X × Hilb)
        (@instTopologicalSpaceSubtype _ _ (projBundleTop P)) (projBundleTop P) _
        Subtype.val (fun p => (p.1, p.2.down.1)) hd
        (@continuous_subtype_val (Σ x : X, ULift.{u} (projSub (P x)))
          (projBundleTop P) (fun q => q.1 ∈ U))
    refine ⟨Fin r, inferInstance, U, hU, hx₀, φ, ?_, ?_⟩
    · let tSub : TopologicalSpace {q : Σ x, ULift.{u} (projSub (P x)) // q.1 ∈ U} :=
        @instTopologicalSpaceSubtype _ _ (projBundleTop P)
      refine @continuous_pi _ _ _ tSub _ _ fun i => ?_
      have hpX : @Continuous _ U tSub _ (fun p => ⟨p.1.1, p.2⟩) :=
        @Continuous.subtype_mk _ _ _ tSub _ _
          (@Continuous.comp _ _ _ tSub _ _ _ _ continuous_fst hsubd) fun p => p.2
      have hpV : @Continuous _ Hilb tSub _ (fun p => p.1.2.down.1) :=
        @Continuous.comp _ _ _ tSub _ _ _ _ continuous_snd hsubd
      have happ : @Continuous _ Hilb tSub _
          (fun p => Ring.inverse (katoU (P p.1.1) (P x₀)) p.1.2.down.1) := by
        let _ := tSub
        exact Continuous.clm_apply (hinvU.comp hpX) hpV
      refine (@Continuous.comp _ _ _ tSub _ _ _ _ (hcoord_cont i) happ).congr fun p => ?_
      have hval := katoEquiv_symm_val (hP p.1.1) (hP x₀) p.2 p.1.2.down
      have hfix := (mem_projSub_iff (hP x₀) _).mp
        ((katoEquiv (hP p.1.1) (hP x₀) p.2).symm p.1.2.down).2
      rw [hval] at hfix
      exact congrArg (fun z : projSub (P x₀) => b.equivFun z i)
        (Subtype.ext (hfix.trans hval.symm))
    · rw [continuous_induced_rng]
      refine Continuous.prodMk (continuous_subtype_val.comp continuous_fst) ?_
      have hsum : Continuous (fun q : U × (Fin r → ℂ) => (b.equivFun.symm q.2).1) := by
        have h1 : ∀ c : Fin r → ℂ, (b.equivFun.symm c).1 = ∑ i : Fin r, c i • (b i).1 := fun c => by
          rw [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum]
          exact Finset.sum_congr rfl fun _ _ => rfl
        simp_rw [h1]
        exact continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_snd).smul continuous_const
      exact ((hkU_cont.comp (continuous_subtype_val.comp continuous_fst)).clm_apply hsum).congr
        fun q => (katoEquiv_apply_val (hP q.1.1) (hP x₀) q.1.2 (b.equivFun.symm q.2)).symm

private lemma proj_local_finiteRank {X : Type u} [TopologicalSpace X]
    (P : C(X, Hilb →L[ℂ] Hilb)) (hP : ∀ x, P x * P x = P x)
    (hfin : ∀ x, Module.Finite ℂ (projSub (P x))) (x₀ : X) :
    ∃ (r : ℕ) (U : Set X) (u w : Fin r → C(U, Hilb)),
      IsOpen U ∧ x₀ ∈ U ∧
      ∀ (q : U) (v : Hilb),
        P q.1 v = ∑ j : Fin r, (@inner ℂ Hilb _ (w j q) v) • u j q := by
  have _ : Module.Finite ℂ (projSub (P x₀)) := hfin x₀
  let r := Module.finrank ℂ (projSub (P x₀))
  let b : Module.Basis (Fin r) ℂ (projSub (P x₀)) := Module.finBasis ℂ (projSub (P x₀))
  let U : Set X := {x : X | ‖P x - P x₀‖ < 1}
  have hU : IsOpen U :=
    isOpen_lt (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const
  have hx₀ : x₀ ∈ U := by simp [U]
  have hd : ∀ j : Fin r, ∃ d : Hilb, ∀ z : Hilb,
      b.equivFun ⟨P x₀ z, ⟨z, rfl⟩⟩ j = @inner ℂ Hilb _ d z := fun j => by
    let lj : projSub (P x₀) →ₗ[ℂ] ℂ := (LinearMap.proj j).comp b.equivFun.toLinearMap
    let ljC : projSub (P x₀) →L[ℂ] ℂ := { lj with cont := lj.continuous_of_finiteDimensional }
    let fj : Hilb →L[ℂ] ℂ := ljC.comp ((P x₀).codRestrict (projSub (P x₀)) fun z => ⟨z, rfl⟩)
    exact ⟨(InnerProductSpace.toDual ℂ Hilb).symm fj,
      fun z => (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := Hilb) (x := z) (y := fj)).symm⟩
  choose d hd using hd
  have hkU_cont : Continuous (fun q : U => katoU (P q.1) (P x₀)) :=
    ((P.continuous.comp continuous_subtype_val).mul continuous_const).add
      ((continuous_const.sub (P.continuous.comp continuous_subtype_val)).mul continuous_const)
  have hinvU : Continuous (fun q : U => Ring.inverse (katoU (P q.1) (P x₀))) :=
    continuous_clm_inverse hkU_cont (fun q => katoU_isUnit (hP q.1) (hP x₀) q.2)
  let u : Fin r → C(U, Hilb) := fun j =>
    ⟨fun q => katoU (P q.1) (P x₀) (b j).1, hkU_cont.clm_apply continuous_const⟩
  let w : Fin r → C(U, Hilb) := fun j =>
    ⟨fun q => (Ring.inverse (katoU (P q.1) (P x₀)) * P q.1).adjoint (d j),
     (ContinuousLinearMap.adjoint.continuous.comp
       (hinvU.mul (P.continuous.comp continuous_subtype_val))).clm_apply continuous_const⟩
  refine ⟨r, U, u, w, hU, hx₀, fun q v => ?_⟩
  let pv : projSub (P q.1) := ⟨P q.1 v, ⟨v, rfl⟩⟩
  let z : projSub (P x₀) := (katoEquiv (hP q.1) (hP x₀) q.2).symm pv
  have hz_eq : z = ∑ j : Fin r, b.equivFun z j • b j := (b.sum_equivFun z).symm
  have hpv1 : P q.1 v = katoU (P q.1) (P x₀) z.1 := by
    have h := congrArg Subtype.val ((katoEquiv (hP q.1) (hP x₀) q.2).apply_symm_apply pv)
    exact ((katoEquiv_apply_val (hP q.1) (hP x₀) q.2 z).symm.trans h).symm
  have hzs : z.1 = ∑ j : Fin r, b.equivFun z j • (b j).1 := by
    conv_lhs => rw [hz_eq]
    rw [AddSubmonoidClass.coe_finsetSum]; rfl
  rw [hpv1, hzs, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]; congr 1
  have hzfix : (⟨P x₀ z.1, ⟨z.1, rfl⟩⟩ : projSub (P x₀)) = z :=
    Subtype.ext ((mem_projSub_iff (hP x₀) z.1).mp z.2)
  rw [← hzfix, hd j z.1]
  have hzv : z.1 = (Ring.inverse (katoU (P q.1) (P x₀)) * P q.1) v :=
    katoEquiv_symm_val (hP q.1) (hP x₀) q.2 pv
  change @inner ℂ Hilb _ (d j) z.1 = _
  rw [hzv, ← ContinuousLinearMap.adjoint_inner_left]; rfl

private def projBundleIsoOfClose {X : Type u} [TopologicalSpace X]
    {P Q : C(X, Hilb →L[ℂ] Hilb)} (hP : ∀ x, P x * P x = P x) (hQ : ∀ x, Q x * Q x = Q x)
    (hfinP : ∀ x, Module.Finite ℂ (projSub (P x)))
    (hfinQ : ∀ x, Module.Finite ℂ (projSub (Q x)))
    (hclose : ∀ x, ‖P x - Q x‖ < 1) :
    VecBundleIso (projBundle Q hQ hfinQ) (projBundle P hP hfinP) where
  equiv x :=
    (uliftLinearEquiv _).trans
      ((katoEquiv (hP x) (hQ x) (hclose x)).trans (uliftLinearEquiv _).symm)
  continuous_toFun := by
    have h1 : Continuous (fun p : Σ x, (projBundle Q hQ hfinQ).Fiber x => (p.1, p.2.down.1)) :=
      @continuous_induced_dom _ _
        (fun p : Σ x, ULift.{u} (projSub (Q x)) => (p.1, p.2.down.1)) _
    have hkU : Continuous (fun x : X => katoU (P x) (Q x)) :=
      (P.continuous.mul Q.continuous).add
        ((continuous_const.sub P.continuous).mul (continuous_const.sub Q.continuous))
    exact (continuous_induced_rng (f :=
      fun p : Σ x, (projBundle P hP hfinP).Fiber x => (p.1, p.2.down.1))).mpr
      (((continuous_fst.comp h1).prodMk
        ((hkU.comp (continuous_fst.comp h1)).clm_apply (continuous_snd.comp h1))).congr
        fun p => Prod.ext rfl (katoEquiv_apply_val (hP p.1) (hQ p.1) (hclose p.1) p.2.down).symm)
  continuous_invFun := by
    have h1 : Continuous (fun p : Σ x, (projBundle P hP hfinP).Fiber x => (p.1, p.2.down.1)) :=
      @continuous_induced_dom _ _
        (fun p : Σ x, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _
    have hkInv : Continuous (fun x : X => Ring.inverse (katoU (P x) (Q x))) :=
      continuous_clm_inverse
        ((P.continuous.mul Q.continuous).add
          ((continuous_const.sub P.continuous).mul (continuous_const.sub Q.continuous)))
        (fun x => katoU_isUnit (hP x) (hQ x) (hclose x))
    exact (continuous_induced_rng (f :=
      fun p : Σ x, (projBundle Q hQ hfinQ).Fiber x => (p.1, p.2.down.1))).mpr
      (((continuous_fst.comp h1).prodMk
        ((hkInv.comp (continuous_fst.comp h1)).clm_apply (continuous_snd.comp h1))).congr
        fun p => Prod.ext rfl (katoEquiv_symm_val (hP p.1) (hQ p.1) (hclose p.1) p.2.down).symm)

private lemma projBundle_homotopy {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (P : C(unitInterval × X, Hilb →L[ℂ] Hilb))
    (hP : ∀ tx, P tx * P tx = P tx)
    (hfin : ∀ tx, Module.Finite ℂ (projSub (P tx))) :
    let slice : unitInterval → C(X, Hilb →L[ℂ] Hilb) := fun t =>
      ⟨fun x => P (t, x), P.continuous.comp (continuous_const.prodMk continuous_id)⟩
    bundleClass (projBundle (slice 0) (fun x => hP (0, x)) (fun x => hfin (0, x))) =
      bundleClass (projBundle (slice 1) (fun x => hP (1, x)) (fun x => hfin (1, x))) := by
  classical
  intro slice
  by_cases hempty : IsEmpty X
  · have _ : IsEmpty X := hempty
    refine bundleClass_eq_of_iso
      { equiv := fun x => IsEmpty.elim hempty x
        continuous_toFun := ⟨fun _ _ => by
          convert isOpen_empty; exact Set.eq_empty_of_forall_notMem fun p _ => hempty.false p.1⟩
        continuous_invFun := ⟨fun _ _ => by
          convert isOpen_empty; exact Set.eq_empty_of_forall_notMem fun p _ => hempty.false p.1⟩ }
  have hloc : ∀ x : X, ∃ (δ : ℝ) (U : Set X), 0 < δ ∧ IsOpen U ∧ x ∈ U ∧
      ∀ (t₁ t₂ : unitInterval) (y : X), y ∈ U → dist t₁ t₂ < δ →
        ‖P (t₁, y) - P (t₂, y)‖ < 1 := by
    intro x
    have hpt : ∀ t : unitInterval, ∃ (r : ℝ) (V : Set X), 0 < r ∧ IsOpen V ∧ x ∈ V ∧
        ∀ (s : unitInterval) (y : X), dist s t < r → y ∈ V →
          ‖P (s, y) - P (t, x)‖ < 1 / 2 := fun t => by
      have hmem : P ⁻¹' Metric.ball (P (t, x)) (1 / 2) ∈ nhds (t, x) :=
        P.continuous.continuousAt (Metric.ball_mem_nhds _ (by norm_num))
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hmem
      obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp hA
      obtain ⟨V, hVB, hVo, hxV⟩ := mem_nhds_iff.mp hB
      refine ⟨r, V, hr, hVo, hxV, fun s y hs hy => ?_⟩
      have := hAB (Set.mk_mem_prod (hrA hs) (hVB hy))
      simpa [Metric.mem_ball, dist_eq_norm] using this
    choose r V hr hVo hxV hball using hpt
    obtain ⟨ts, hts⟩ := isCompact_univ.elim_finite_subcover
      (fun t => Metric.ball t (r t / 2)) (fun t => Metric.isOpen_ball)
      (fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (half_pos (hr t))⟩)
    have hts_ne : ts.Nonempty := by
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.mp (hts (Set.mem_univ (0 : unitInterval)))
      exact ⟨t, ht⟩
    let δ : ℝ := ts.inf' hts_ne (fun t => r t / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hts_ne).mpr fun t _ => half_pos (hr t)
    let U : Set X := ⋂ t ∈ ts, V t
    have hUo : IsOpen U := isOpen_biInter_finset fun t _ => hVo t
    have hxU : x ∈ U := Set.mem_iInter₂.mpr fun t _ => hxV t
    refine ⟨δ, U, hδ, hUo, hxU, fun t₁ t₂ y hy hdist => ?_⟩
    obtain ⟨t₀, ht₀, ht₁⟩ := Set.mem_iUnion₂.mp (hts (Set.mem_univ t₁))
    rw [Metric.mem_ball] at ht₁
    have hδle : δ ≤ r t₀ / 2 := Finset.inf'_le _ ht₀
    have ht₂ : dist t₂ t₀ < r t₀ := by
      have := dist_triangle_left t₂ t₀ t₁
      have := dist_comm t₁ t₂
      linarith
    have hyV : y ∈ V t₀ := Set.mem_iInter₂.mp hy t₀ ht₀
    have h1 := hball t₀ t₁ y (by linarith [hr t₀]) hyV
    have h2 := hball t₀ t₂ y ht₂ hyV
    calc ‖P (t₁, y) - P (t₂, y)‖
        = ‖(P (t₁, y) - P (t₀, x)) - (P (t₂, y) - P (t₀, x))‖ := by congr 1; abel
      _ ≤ ‖P (t₁, y) - P (t₀, x)‖ + ‖P (t₂, y) - P (t₀, x)‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  choose δ U hδ hUo hxU hclose using hloc
  obtain ⟨xs, hxs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  obtain ⟨x_any⟩ := not_isEmpty_iff.mp hempty
  have hxs_ne : xs.Nonempty := by
    obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hxs (Set.mem_univ x_any))
    exact ⟨x, hx⟩
  let δ₀ : ℝ := xs.inf' hxs_ne δ
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hxs_ne).mpr fun x _ => hδ x
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
  have hNpos : 0 < N + 1 := Nat.succ_pos N
  let pt : ℕ → unitInterval := fun k =>
    ⟨min 1 ((k : ℝ) / ((N + 1 : ℕ) : ℝ)),
     ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hchain : ∀ k : ℕ, k ≤ N + 1 →
      bundleClass (projBundle (slice 0) (fun x => hP (0, x)) (fun x => hfin (0, x))) =
        bundleClass (projBundle (slice (pt k)) (fun x => hP (pt k, x))
          (fun x => hfin (pt k, x))) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : pt 0 = 0 := Subtype.ext (by simp [pt])
      simp [h0]
    | succ m ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      refine bundleClass_eq_of_iso (projBundleIsoOfClose _ _ _ _ fun y => ?_)
      obtain ⟨x₀, hx₀, hyU⟩ := Set.mem_iUnion₂.mp (hxs (Set.mem_univ y))
      refine hclose x₀ (pt (m + 1)) (pt m) y hyU ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
      have hm0 : ((m : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
      have hd : dist (pt (m + 1)) (pt m) = 1 / ((N + 1 : ℕ) : ℝ) := by
        change |min 1 (((m + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) -
          min 1 (((m : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))| = _
        rw [min_eq_right hm1, min_eq_right hm0]
        have hsub : ((m + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) -
            ((m : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hsub, abs_of_pos (by positivity)]
      rw [hd]
      have hN' : 1 / ((N + 1 : ℕ) : ℝ) < δ₀ := by push_cast; exact hN
      exact lt_of_lt_of_le hN' (Finset.inf'_le δ hx₀)
  have h1 : pt (N + 1) = 1 := Subtype.ext (by
    change min 1 (((N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) = 1
    rw [div_self (by positivity), min_self])
  simpa [h1] using hchain (N + 1) (le_refl _)

private lemma starProj_props (W : Submodule ℂ Hilb) [W.HasOrthogonalProjection] :
    let PW : Hilb →L[ℂ] Hilb := W.starProjection
    let QW : Hilb →L[ℂ] Hilb := 1 - PW
    PW * PW = PW ∧ PW.adjoint = PW ∧ QW * QW = QW ∧ QW.adjoint = QW ∧
    PW * QW = 0 ∧ QW * PW = 0 ∧ (∀ v, QW v = 0 ↔ v ∈ W) ∧ (∀ v, PW v = v ↔ v ∈ W) ∧
    (∀ v, QW v ∈ Wᗮ) := by
  intro PW QW
  have hPW_idem : PW * PW = PW := ContinuousLinearMap.ext fun v => by
    change W.starProjection (W.starProjection v) = W.starProjection v
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W v)
  have hPW_sa : PW.adjoint = PW :=
    ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right, W.inner_starProjection_left_eq_right]
  have hQW_idem : QW * QW = QW := by
    simp only [QW, sub_mul, mul_sub, one_mul, mul_one, hPW_idem]; abel
  have hQW_sa : QW.adjoint = QW := by
    change (star (1 - PW) : Hilb →L[ℂ] Hilb) = 1 - PW
    rw [star_sub, star_one]; exact congrArg (1 - ·) hPW_sa
  have hPQ : PW * QW = 0 := by simp [QW, mul_sub, hPW_idem]
  have hQP : QW * PW = 0 := by simp [QW, sub_mul, hPW_idem]
  have hPfix : ∀ v, PW v = v ↔ v ∈ W := fun v => Submodule.starProjection_eq_self_iff
  have hQzero : ∀ v, QW v = 0 ↔ v ∈ W := fun v => by
    change v - PW v = 0 ↔ v ∈ W
    rw [sub_eq_zero, eq_comm]; exact hPfix v
  have hQorth : ∀ v, QW v ∈ Wᗮ := fun v => by
    exact W.sub_starProjection_mem_orthogonal v
  exact ⟨hPW_idem, hPW_sa, hQW_idem, hQW_sa, hPQ, hQP, hQzero, hPfix, hQorth⟩

private lemma finite_of_ker_range {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    [Module.Finite ℂ (LinearMap.ker f)] [Module.Finite ℂ W] :
    Module.Finite ℂ V := by
  have _ : Module.Finite ℂ (LinearMap.range f) := inferInstance
  have _ : Module.Finite ℂ (V ⧸ LinearMap.ker f) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

private lemma mp_pointwise_unit (F : Hilb →L[ℂ] Hilb) (W : Submodule ℂ Hilb) [Module.Finite ℂ W]
    (htrans : ∀ y : Hilb, ∃ u : Hilb, y - F u ∈ W) :
    let PW := W.starProjection
    let QW := (1 : Hilb →L[ℂ] Hilb) - PW
    let S := QW * F
    let A := S * S.adjoint + PW
    A.adjoint = A ∧ IsUnit A := by
  have _ : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨hPW_idem, hPW_sa, hQW_idem, hQW_sa, hPW_QW, _, hQzero, _, hQorth⟩ := starProj_props W
  set PW := W.starProjection
  set QW := (1 : Hilb →L[ℂ] Hilb) - PW
  set S := QW * F
  set A := S * S.adjoint + PW
  have hadj_mul : ∀ B C : Hilb →L[ℂ] Hilb, (B * C).adjoint = C.adjoint * B.adjoint :=
    fun B C => star_mul B C
  have hA_sa : A.adjoint = A := by
    simp only [A, map_add, hadj_mul, ContinuousLinearMap.adjoint_adjoint, hPW_sa]
  refine ⟨hA_sa, ?_⟩
  let Sres : Hilb →L[ℂ] Wᗮ := S.codRestrict Wᗮ fun v => hQorth (F v)
  have hsurj : Function.Surjective Sres := by
    intro ⟨y, hy⟩
    obtain ⟨u, hu⟩ := htrans y
    refine ⟨u, Subtype.ext ?_⟩
    have h1 : QW (y - F u) = 0 := (hQzero _).mpr hu
    rw [map_sub, sub_eq_zero] at h1
    have h2 : QW y = y := by
      change y - PW y = y; rw [W.starProjection_apply_eq_zero_iff.mpr hy, sub_zero]
    exact h1.symm.trans h2
  obtain ⟨C, hCpos, hopen⟩ := Sres.exists_preimage_norm_le hsurj
  have hSadj_bound : ∀ v : Hilb, ‖QW v‖ ≤ C * ‖S.adjoint v‖ := fun v => by
    by_cases h0 : QW v = 0
    · rw [h0, norm_zero]; positivity
    · have hpos : 0 < ‖QW v‖ := norm_pos_iff.mpr h0
      obtain ⟨u, hu, hunorm⟩ := hopen ⟨QW v, hQorth v⟩
      have hSu : S u = QW v := congrArg Subtype.val hu
      have h1 : ‖QW v‖ ^ 2 = ‖@inner ℂ Hilb _ (QW v) (QW v)‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖QW v‖ ^ 2 = ‖((‖QW v‖ : ℂ) ^ 2)‖
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have h2 : @inner ℂ Hilb _ (QW v) (QW v) = @inner ℂ Hilb _ (S.adjoint v) u := by
        have hqq : QW (QW v) = QW v := DFunLike.congr_fun hQW_idem v
        have hstep : @inner ℂ Hilb _ v (QW (QW v)) = @inner ℂ Hilb _ (QW v) (QW v) := by
          rw [← ContinuousLinearMap.adjoint_inner_left QW, hQW_sa]
        rw [hqq] at hstep
        rw [← hstep, ← hSu, ContinuousLinearMap.adjoint_inner_left S u v]
      have h3 : ‖QW v‖ ^ 2 ≤ ‖S.adjoint v‖ * (C * ‖QW v‖) :=
        calc ‖QW v‖ ^ 2 = ‖@inner ℂ Hilb _ (S.adjoint v) u‖ := h1.trans (congrArg norm h2)
          _ ≤ ‖S.adjoint v‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ ‖S.adjoint v‖ * (C * ‖QW v‖) :=
              mul_le_mul_of_nonneg_left hunorm (norm_nonneg _)
      have h4 : ‖QW v‖ * ‖QW v‖ ≤ (C * ‖S.adjoint v‖) * ‖QW v‖ := by
        calc ‖QW v‖ * ‖QW v‖ = ‖QW v‖ ^ 2 := (sq _).symm
          _ ≤ ‖S.adjoint v‖ * (C * ‖QW v‖) := h3
          _ = (C * ‖S.adjoint v‖) * ‖QW v‖ := by ring
      exact le_of_mul_le_mul_right h4 hpos
  let c : ℝ := min 1 (1 / C ^ 2)
  have hc : 0 < c := lt_min one_pos (by positivity)
  refine isUnit_of_coercive_sa hA_sa hc fun v => ?_
  have hdecomp : v = PW v + QW v := by change v = PW v + (v - PW v); abel
  have horth : @inner ℂ Hilb _ (PW v) (QW v) = 0 := by
    rw [← hPW_sa, ContinuousLinearMap.adjoint_inner_left PW]
    change @inner ℂ Hilb _ v ((PW * QW) v) = 0
    rw [hPW_QW, zero_apply, inner_zero_right]
  have hpyth : ‖v‖ ^ 2 = ‖PW v‖ ^ 2 + ‖QW v‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (PW v) (QW v) horth
    linarith
  have hre : (@inner ℂ Hilb _ v (A v)).re = ‖S.adjoint v‖ ^ 2 + ‖PW v‖ ^ 2 := by
    change (@inner ℂ Hilb _ v (S (S.adjoint v) + PW v)).re = _
    rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left S]
    have hpp : PW (PW v) = PW v := DFunLike.congr_fun hPW_idem v
    have hpw_in : @inner ℂ Hilb _ v (PW v) = @inner ℂ Hilb _ (PW v) (PW v) := by
      have hs : @inner ℂ Hilb _ v (PW (PW v)) = @inner ℂ Hilb _ (PW v) (PW v) := by
        rw [← ContinuousLinearMap.adjoint_inner_left PW, hPW_sa]
      rwa [hpp] at hs
    rw [hpw_in, Complex.add_re]
    change RCLike.re (@inner ℂ Hilb _ (S.adjoint v) (S.adjoint v)) +
      RCLike.re (@inner ℂ Hilb _ (PW v) (PW v)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hqle : c * ‖QW v‖ ^ 2 ≤ ‖S.adjoint v‖ ^ 2 := by
    have hc2 : c ≤ 1 / C ^ 2 := min_le_right _ _
    calc c * ‖QW v‖ ^ 2 ≤ (1 / C ^ 2) * ‖QW v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      _ ≤ (1 / C ^ 2) * (C * ‖S.adjoint v‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sq_le_sq' (by linarith [norm_nonneg (QW v), hSadj_bound v]) (hSadj_bound v)
      _ = ‖S.adjoint v‖ ^ 2 := by field_simp
  have hple : c * ‖PW v‖ ^ 2 ≤ ‖PW v‖ ^ 2 := by
    have hc1 : c ≤ 1 := min_le_left _ _
    nlinarith [sq_nonneg ‖PW v‖]
  change c * ‖v‖ ^ 2 ≤ (@inner ℂ Hilb _ v (A v)).re
  rw [hre, hpyth]; linarith

private lemma moore_penrose_ker_finite (S₀ : FredholmOp) (W : Submodule ℂ Hilb)
    [Module.Finite ℂ W] (Q : Hilb →L[ℂ] Hilb)
    (hmem : ∀ v : Hilb, v ∈ projSub Q ↔ S₀.1 v ∈ W) :
    Module.Finite ℂ (projSub Q) := by
  have _ : Module.Finite ℂ (LinearMap.ker S₀.1.toLinearMap) := S₀.2.1
  let res : projSub Q →ₗ[ℂ] W :=
    { toFun := fun v => ⟨S₀.1 v.1, (hmem v.1).mp v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let km : LinearMap.ker res →ₗ[ℂ] LinearMap.ker S₀.1.toLinearMap :=
    { toFun := fun u => ⟨u.1.1, congrArg Subtype.val u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have _ : Module.Finite ℂ (LinearMap.ker res) :=
    Module.Finite.of_injective km fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker S₀.1.toLinearMap => z.1) h))
  exact finite_of_ker_range res

private lemma mp_algebra (F PW QW Ainv : Hilb →L[ℂ] Hilb)
    (hPW_idem : PW * PW = PW) (hPW_sa : PW.adjoint = PW)
    (hQW_idem : QW * QW = QW) (hQW_sa : QW.adjoint = QW)
    (hPQ : PW * QW = 0) (hQP : QW * PW = 0)
    (hQW_def : QW = 1 - PW)
    (hL : Ainv * ((QW * F) * (QW * F).adjoint + PW) = 1)
    (hR : ((QW * F) * (QW * F).adjoint + PW) * Ainv = 1) :
    (QW * F) * ((QW * F).adjoint * Ainv) = QW ∧
    ((QW * F).adjoint * Ainv) * PW = 0 ∧
    ((QW * F).adjoint * Ainv) * (QW * F) * ((QW * F).adjoint * Ainv) = (QW * F).adjoint * Ainv ∧
    (QW * F) * ((QW * F).adjoint * Ainv) * (QW * F) = QW * F ∧
    (1 - ((QW * F).adjoint * Ainv) * (QW * F)) * (1 - ((QW * F).adjoint * Ainv) * (QW * F)) =
      1 - ((QW * F).adjoint * Ainv) * (QW * F) ∧
    (1 - ((QW * F).adjoint * Ainv) * (QW * F)).adjoint =
      1 - ((QW * F).adjoint * Ainv) * (QW * F) := by
  have hadj_mul : ∀ B C : Hilb →L[ℂ] Hilb, (B * C).adjoint = C.adjoint * B.adjoint := star_mul
  set S := QW * F
  set A := S * S.adjoint + PW
  set R := S.adjoint * Ainv
  set P := (1 : Hilb →L[ℂ] Hilb) - R * S
  have hPS : PW * S = 0 := by
    change PW * (QW * F) = 0; rw [← mul_assoc, hPQ, zero_mul]
  have hSadjP : S.adjoint * PW = 0 := by
    calc S.adjoint * PW = (F.adjoint * QW.adjoint) * PW := by rw [hadj_mul]
      _ = F.adjoint * (QW * PW) := by rw [hQW_sa, mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]
  have hAP : A * PW = PW := by
    simp only [A, add_mul, mul_assoc, hSadjP, mul_zero, zero_add, hPW_idem]
  have hAinvP : Ainv * PW = PW := by
    calc Ainv * PW = Ainv * (A * PW) := by rw [hAP]
      _ = (Ainv * A) * PW := (mul_assoc _ _ _).symm
      _ = PW := by rw [hL, one_mul]
  have hRPW : R * PW = 0 := by
    change S.adjoint * Ainv * PW = 0; rw [mul_assoc, hAinvP, hSadjP]
  have hPA : PW * A = PW := by
    simp only [A, mul_add, ← mul_assoc, hPS, zero_mul, zero_add, hPW_idem]
  have hPAinv : PW * Ainv = PW := by
    calc PW * Ainv = (PW * A) * Ainv := by rw [hPA]
      _ = PW * (A * Ainv) := mul_assoc _ _ _
      _ = PW := by rw [hR, mul_one]
  have hSR : S * R = QW := by
    rw [hQW_def]
    calc S * (S.adjoint * Ainv) = (A - PW) * Ainv := by
          simp only [A, add_sub_cancel_right, mul_assoc]
      _ = A * Ainv - PW * Ainv := sub_mul A PW Ainv
      _ = 1 - PW := by rw [hR, hPAinv]
  have hQS : QW * S = S := by
    change QW * (QW * F) = QW * F; rw [← mul_assoc, hQW_idem]
  have hRSR : R * S * R = R := by
    rw [mul_assoc, hSR]; change S.adjoint * Ainv * QW = S.adjoint * Ainv
    have hAinvQ : Ainv * QW = Ainv - PW := by
      rw [hQW_def, mul_sub, mul_one, hAinvP]
    rw [mul_assoc, hAinvQ, mul_sub, hSadjP, sub_zero]
  have hSRS : S * R * S = S := by rw [hSR, hQS]
  have hP_idem : P * P = P := by
    simp only [P, sub_mul, mul_sub, one_mul, mul_one]
    have : (R * S) * (R * S) = R * S := by rw [← mul_assoc, hRSR]
    rw [this]; abel
  have hA_sa : A.adjoint = A := by
    simp only [A, map_add, hadj_mul, ContinuousLinearMap.adjoint_adjoint, hPW_sa]
  have h1 : A * Ainv.adjoint = 1 := by
    have := congrArg (star : (Hilb →L[ℂ] Hilb) → (Hilb →L[ℂ] Hilb)) hL
    rw [star_mul, star_one] at this
    change A.adjoint * Ainv.adjoint = 1 at this
    rwa [hA_sa] at this
  have hAinv_sa : Ainv.adjoint = Ainv := by
    calc Ainv.adjoint = (Ainv * A) * Ainv.adjoint := by rw [hL, one_mul]
      _ = Ainv * (A * Ainv.adjoint) := mul_assoc _ _ _
      _ = Ainv := by rw [h1, mul_one]
  have hP_sa : P.adjoint = P := by
    have h1adj : (1 : Hilb →L[ℂ] Hilb).adjoint = 1 := star_one _
    simp only [P, R, map_sub, h1adj, hadj_mul, hAinv_sa, ContinuousLinearMap.adjoint_adjoint,
      mul_assoc]
  exact ⟨hSR, hRPW, hRSR, hSRS, hP_idem, hP_sa⟩

private lemma moore_penrose_family {X : Type u} [TopologicalSpace X]
    (T : C(X, FredholmOp)) (W : Submodule ℂ Hilb) [Module.Finite ℂ W]
    (htrans : ∀ (x : X) (y : Hilb), ∃ u : Hilb, y - (T x).1 u ∈ W) :
    ∃ (R P : C(X, Hilb →L[ℂ] Hilb)),
      (∀ x, (((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1) * R x =
        (1 : Hilb →L[ℂ] Hilb) - W.starProjection) ∧
      (∀ x, R x * W.starProjection = 0) ∧
      (∀ x, R x * (((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1) * R x = R x) ∧
      (∀ x, (((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1) * R x *
        (((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1) =
        ((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1) ∧
      (∀ x, P x = 1 - R x * (((1 : Hilb →L[ℂ] Hilb) - W.starProjection) * (T x).1)) ∧
      (∀ x, P x * P x = P x) ∧
      (∀ x, (P x).adjoint = P x) ∧
      (∀ x v, v ∈ projSub (P x) ↔ (T x).1 v ∈ W) ∧
      (∀ x, Module.Finite ℂ (projSub (P x))) := by
  obtain ⟨hPW_idem, hPW_sa, hQW_idem, hQW_sa, hPQ, hQP, hQzero, _, _⟩ := starProj_props W
  let PW : Hilb →L[ℂ] Hilb := W.starProjection
  let QW : Hilb →L[ℂ] Hilb := 1 - PW
  let S : C(X, Hilb →L[ℂ] Hilb) :=
    ⟨fun x => QW * (T x).1, continuous_const.mul (continuous_subtype_val.comp T.continuous)⟩
  let A : C(X, Hilb →L[ℂ] Hilb) :=
    ⟨fun x => S x * (S x).adjoint + PW,
     (S.continuous.mul (ContinuousLinearMap.adjoint.continuous.comp S.continuous)).add
       continuous_const⟩
  have hA_unit : ∀ x, IsUnit (A x) :=
    fun x => (mp_pointwise_unit (T x).1 W (htrans x)).2
  let R : C(X, Hilb →L[ℂ] Hilb) :=
    ⟨fun x => (S x).adjoint * Ring.inverse (A x),
     (ContinuousLinearMap.adjoint.continuous.comp S.continuous).mul
       (continuous_clm_inverse A.continuous hA_unit)⟩
  let P : C(X, Hilb →L[ℂ] Hilb) :=
    ⟨fun x => 1 - R x * S x, continuous_const.sub (R.continuous.mul S.continuous)⟩
  have halg := fun x =>
    mp_algebra (T x).1 PW QW (Ring.inverse (A x)) hPW_idem hPW_sa hQW_idem hQW_sa hPQ hQP rfl
      (clm_inv_mul (hA_unit x)).1 (clm_inv_mul (hA_unit x)).2
  have hP_mem : ∀ x v, v ∈ projSub (P x) ↔ (T x).1 v ∈ W := fun x v => by
    have hPid : P x * P x = P x := (halg x).2.2.2.2.1
    rw [mem_projSub_iff hPid, ← hQzero ((T x).1 v)]
    change v - R x (S x v) = v ↔ S x v = 0
    rw [sub_eq_self]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    have h1 := congrArg (S x) h; rw [map_zero] at h1
    have h2 : S x (R x (S x v)) = S x v := DFunLike.congr_fun (halg x).2.2.2.1 v
    exact h2.symm.trans h1
  exact ⟨R, P, fun x => (halg x).1, fun x => (halg x).2.1, fun x => (halg x).2.2.1,
    fun x => (halg x).2.2.2.1, fun _ => rfl, fun x => (halg x).2.2.2.2.1,
    fun x => (halg x).2.2.2.2.2, hP_mem,
    fun x => moore_penrose_ker_finite (T x) W (P x) (hP_mem x)⟩

/-! ### Section C2. Transverse coordinate subspaces and Atiyah–Jänich `∃! indAJ` -/

private def stdBasisVec (k : ℕ) : Hilb := lp.single 2 k (1 : ℂ)

private def coordSub (n : ℕ) : Submodule ℂ Hilb :=
  Submodule.span ℂ (Set.range fun i : Fin n => stdBasisVec i.1)

private instance instFiniteCoordSub (n : ℕ) : Module.Finite ℂ (coordSub n) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

private lemma coordSub_mono {n m : ℕ} (h : n ≤ m) : coordSub n ≤ coordSub m :=
  Submodule.span_mono fun _ ⟨i, hi⟩ => ⟨⟨i.1, lt_of_lt_of_le i.2 h⟩, hi⟩

private lemma hilb_approx_coordSub (v : Hilb) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ w ∈ coordSub n, ‖w - v‖ < ε := by
  have hsum : HasSum (fun k : ℕ => lp.single 2 k (v k)) v :=
    lp.hasSum_single (by norm_num) v
  have htend := hsum.tendsto_sum_nat
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨n, ∑ k ∈ Finset.range n, v k • stdBasisVec k, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  · have heq : (∑ k ∈ Finset.range n, v k • stdBasisVec k) =
        ∑ k ∈ Finset.range n, lp.single 2 k (v k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ext m; simp only [stdBasisVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]; split_ifs <;> ring
    rw [heq, ← dist_eq_norm]; exact hn n (le_refl n)

private lemma exists_coordSub_transverse_pt (S : Hilb →L[ℂ] Hilb) (hS : IsFredholm S) :
    ∃ n : ℕ, ∀ y : Hilb, ∃ u : Hilb, y - S u ∈ coordSub n := by
  let M : Submodule ℂ Hilb := LinearMap.range S.toLinearMap
  have _ : CompleteSpace M := hS.2.1.isComplete.completeSpace_coe
  have _ : Module.Finite ℂ (Hilb ⧸ M) := hS.2.2
  have hinj : Function.Injective ((Submodule.mkQ M).comp Mᗮ.subtype) := by
    intro ⟨w, hw⟩ ⟨w', hw'⟩ h
    apply Subtype.ext
    have hmem : w - w' ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact sub_eq_zero.mpr h
    have horth : w - w' ∈ Mᗮ := Mᗮ.sub_mem hw hw'
    have h0 : @inner ℂ Hilb _ (w - w') (w - w') = 0 :=
      (Submodule.mem_orthogonal M _).mp horth _ hmem
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have _ : Module.Finite ℂ Mᗮ := Module.Finite.of_injective _ hinj
  let r := Module.finrank ℂ Mᗮ
  by_cases hr0 : r = 0
  · refine ⟨0, fun y => ?_⟩
    have hbot : Mᗮ = ⊥ := Submodule.finrank_eq_zero.mp hr0
    obtain ⟨_, _, _, _, _, _, _, _, hQorth⟩ := starProj_props M
    have h0 : (1 - M.starProjection) y = 0 := by
      have := hQorth y; rwa [hbot, Submodule.mem_bot] at this
    have hyM : y ∈ M := by
      have : y = M.starProjection y := sub_eq_zero.mp h0
      rw [this]; exact Submodule.starProjection_apply_mem M y
    obtain ⟨u, rfl⟩ := hyM
    exact ⟨u, by simp⟩
  · have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    let b : Module.Basis (Fin r) ℂ Mᗮ := Module.finBasis ℂ Mᗮ
    let eL : Mᗮ →L[ℂ] (Fin r → ℂ) :=
      { b.equivFun.toLinearMap with cont := b.equivFun.toLinearMap.continuous_of_finiteDimensional }
    obtain ⟨_, _, _, _, _, _, _, _, hQorth⟩ := starProj_props M
    let qM : Hilb →L[ℂ] Mᗮ := (1 - M.starProjection).codRestrict Mᗮ hQorth
    let ε : ℝ := 1 / (2 * (r : ℝ) * (‖eL.comp qM‖ + 1))
    have hε : 0 < ε := by positivity
    choose ni wi hwi hdist using fun i : Fin r => hilb_approx_coordSub (b i).1 hε
    let n : ℕ := Finset.univ.sup ni
    have hwin : ∀ i : Fin r, wi i ∈ coordSub n := fun i =>
      coordSub_mono (Finset.le_sup (Finset.mem_univ i)) (hwi i)
    let Φlin : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      { toFun := fun c => eL (qM (∑ i : Fin r, c i • wi i))
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
        map_smul' := fun a c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul,
            RingHom.id_apply] }
    let Φ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) :=
      { Φlin with cont := Φlin.continuous_of_finiteDimensional }
    have hdiff : ‖1 - Φ‖ < 1 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun c => ?_).trans_lt
        (by norm_num)
      have hbi : ∀ i : Fin r, qM (b i).1 = b i := fun i => Subtype.ext <| by
        change (b i).1 - M.starProjection (b i).1 = (b i).1
        rw [M.starProjection_apply_eq_zero_iff.mpr (b i).2, sub_zero]
      have hc_eq : c = eL (qM (∑ i : Fin r, c i • (b i).1)) := by
        rw [map_sum, map_sum]
        simp_rw [map_smul, hbi]
        change c = ∑ i : Fin r, c i • b.equivFun (b i)
        ext j; simp [Finsupp.single_apply]
      have h1 : (1 - Φ) c = (eL.comp qM) (∑ i : Fin r, c i • ((b i).1 - wi i)) := by
        change c - eL (qM (∑ i, c i • wi i)) = eL (qM (∑ i, c i • ((b i).1 - wi i)))
        conv_lhs => enter [1]; rw [hc_eq]
        rw [← map_sub, ← map_sub]; congr 2
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => (smul_sub (c i) (b i).1 (wi i)).symm
      rw [h1]
      calc ‖(eL.comp qM) (∑ i, c i • ((b i).1 - wi i))‖
          ≤ ‖eL.comp qM‖ * ‖∑ i, c i • ((b i).1 - wi i)‖ := (eL.comp qM).le_opNorm _
        _ ≤ ‖eL.comp qM‖ * ∑ i : Fin r, ‖c i • ((b i).1 - wi i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ ‖eL.comp qM‖ * ∑ _i : Fin r, ‖c‖ * ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
            rw [norm_smul, norm_sub_rev]
            exact mul_le_mul (norm_le_pi_norm c i) (le_of_lt (hdist i))
              (norm_nonneg _) (norm_nonneg c)
        _ = (‖eL.comp qM‖ * ((r : ℝ) * ε)) * ‖c‖ := by
            simp [Finset.sum_const]; ring
        _ ≤ (1 / 2) * ‖c‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)
            have hlt : ‖eL.comp qM‖ ≤ ‖eL.comp qM‖ + 1 := by linarith
            have hpos : 0 < ‖eL.comp qM‖ + 1 := by positivity
            dsimp only [ε]
            calc ‖eL.comp qM‖ * ((r : ℝ) * (1 / (2 * (r : ℝ) * (‖eL.comp qM‖ + 1))))
                = ‖eL.comp qM‖ / (2 * (‖eL.comp qM‖ + 1)) := by field_simp
              _ ≤ (‖eL.comp qM‖ + 1) / (2 * (‖eL.comp qM‖ + 1)) := by gcongr
              _ = 1 / 2 := by field_simp
    obtain ⟨uΦ, huΦ⟩ := isUnit_one_sub_of_norm_lt_one hdiff
    have hΦeq : (uΦ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) = Φ := by rw [huΦ]; abel
    refine ⟨n, fun y => ?_⟩
    let c : Fin r → ℂ := ((uΦ⁻¹ : ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) (eL (qM y))
    have hΦc : Φ c = eL (qM y) := by
      rw [← hΦeq]; exact DFunLike.congr_fun uΦ.val_inv (eL (qM y))
    have hqeq : qM (∑ i : Fin r, c i • wi i) = qM y := b.equivFun.injective hΦc
    have hsubM : y - ∑ i : Fin r, c i • wi i ∈ M := by
      have h0 : (1 - M.starProjection) (y - ∑ i, c i • wi i) = 0 := by
        have := congrArg Subtype.val hqeq
        change (1 - M.starProjection) (∑ i, c i • wi i) = (1 - M.starProjection) y at this
        rw [map_sub, this, sub_self]
      have : y - ∑ i, c i • wi i = M.starProjection (y - ∑ i, c i • wi i) := sub_eq_zero.mp h0
      rw [this]; exact Submodule.starProjection_apply_mem M _
    obtain ⟨u, hu⟩ := hsubM
    refine ⟨u, ?_⟩
    have : y - S u = ∑ i : Fin r, c i • wi i := by
      change S u = y - ∑ i, c i • wi i at hu; rw [hu]; abel
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hwin i)

private lemma exists_uniform_coordSub {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : C(X, FredholmOp)) :
    ∃ n : ℕ, ∀ (x : X) (y : Hilb), ∃ u : Hilb, y - (T x).1 u ∈ coordSub n := by
  classical
  by_cases hempty : IsEmpty X
  · exact ⟨0, fun x => IsEmpty.elim hempty x⟩
  have hloc : ∀ x₀ : X, ∃ (n : ℕ) (U : Set X), IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ y : Hilb, ∃ u : Hilb, y - (T x).1 u ∈ coordSub n := fun x₀ => by
    obtain ⟨n, hn⟩ := exists_coordSub_transverse_pt (T x₀).1 (T x₀).2
    let Tconst : C(Unit, FredholmOp) := ⟨fun _ => T x₀, continuous_const⟩
    obtain ⟨R, _, hSR, _, _, _, _, _, _, _, _⟩ :=
      moore_penrose_family Tconst (coordSub n) (fun _ => hn)
    let R₀ : Hilb →L[ℂ] Hilb := R ()
    let PW : Hilb →L[ℂ] Hilb := (coordSub n).starProjection
    let QW : Hilb →L[ℂ] Hilb := 1 - PW
    obtain ⟨_, _, hQW_idem, hQW_sa, _, _, hQzero, _, _⟩ := starProj_props (coordSub n)
    have hQW_norm : ‖QW‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      by_cases hq : QW v = 0
      · simp [hq]
      · have h1 : ‖QW v‖ ^ 2 = ‖@inner ℂ Hilb _ (QW v) (QW v)‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          change ‖QW v‖ ^ 2 = ‖((‖QW v‖ : ℂ) ^ 2)‖
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        have h2 : @inner ℂ Hilb _ (QW v) (QW v) = @inner ℂ Hilb _ v (QW v) := by
          have hqq : QW (QW v) = QW v := DFunLike.congr_fun hQW_idem v
          have hs : @inner ℂ Hilb _ v (QW (QW v)) = @inner ℂ Hilb _ (QW v) (QW v) := by
            rw [← ContinuousLinearMap.adjoint_inner_left QW, hQW_sa]
          rw [hqq] at hs; exact hs.symm
        have h3 : ‖QW v‖ ^ 2 ≤ ‖v‖ * ‖QW v‖ := by rw [h1, h2]; exact norm_inner_le_norm _ _
        have hqp : 0 < ‖QW v‖ := norm_pos_iff.mpr hq
        nlinarith
    let U : Set X := {x : X | ‖(T x).1 - (T x₀).1‖ < 1 / (‖R₀‖ + 1)}
    have hUo : IsOpen U := isOpen_lt
      (continuous_norm.comp ((continuous_subtype_val.comp T.continuous).sub continuous_const))
      continuous_const
    have hxU : x₀ ∈ U := by simp [U]; positivity
    refine ⟨n, U, hUo, hxU, fun x hx y => ?_⟩
    let Δ : Hilb →L[ℂ] Hilb := QW * ((T x₀).1 - (T x).1) * R₀
    have hΔ : ‖Δ‖ < 1 := by
      have h1 : ‖Δ‖ ≤ ‖QW‖ * ‖(T x₀).1 - (T x).1‖ * ‖R₀‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖(T x₀).1 - (T x).1‖ < 1 / (‖R₀‖ + 1) := by rw [norm_sub_rev]; exact hx
      have h3 : ‖QW‖ * ‖(T x₀).1 - (T x).1‖ ≤ ‖(T x₀).1 - (T x).1‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hQW_norm
      have h4 : ‖(T x₀).1 - (T x).1‖ * ‖R₀‖ < 1 := by
        calc ‖(T x₀).1 - (T x).1‖ * ‖R₀‖
            ≤ (1 / (‖R₀‖ + 1)) * ‖R₀‖ :=
              mul_le_mul_of_nonneg_right (le_of_lt h2) (norm_nonneg _)
          _ < (1 / (‖R₀‖ + 1)) * (‖R₀‖ + 1) := by
              refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) h4)
    obtain ⟨uB, huB⟩ := isUnit_one_sub_of_norm_lt_one hΔ
    let z : Hilb := ((uB⁻¹ : (Hilb →L[ℂ] Hilb)ˣ) : Hilb →L[ℂ] Hilb) (QW y)
    have hBz : (1 - Δ) z = QW y := by rw [← huB]; exact DFunLike.congr_fun uB.val_inv (QW y)
    refine ⟨R₀ z, (hQzero _).mp ?_⟩
    have hcalc : QW ((1 - Δ) z) = QW ((T x).1 (R₀ z)) := by
      have h0 : QW * (T x₀).1 * R₀ = QW := hSR ()
      have h1 : QW * (1 - Δ) = QW * (T x).1 * R₀ := by
        dsimp only [Δ]
        have h0' : QW * (QW * ((T x₀).1 * R₀)) = QW := by
          calc QW * (QW * ((T x₀).1 * R₀)) = (QW * QW) * (T x₀).1 * R₀ := by
                simp only [mul_assoc]
            _ = QW := by rw [hQW_idem, h0]
        have hstep1 : QW * (1 - (QW * (T x₀).1 * R₀ - QW * (T x).1 * R₀)) =
            QW - QW * (QW * ((T x₀).1 * R₀)) + QW * (QW * ((T x).1 * R₀)) := by
          simp only [mul_sub, mul_one, mul_assoc]; abel
        have hsub : QW * ((T x₀).1 - (T x).1) * R₀ =
            QW * (T x₀).1 * R₀ - QW * (T x).1 * R₀ := by rw [mul_sub, sub_mul]
        rw [hsub, hstep1, h0', sub_self, zero_add]
        rw [← mul_assoc, ← mul_assoc, hQW_idem]
      exact DFunLike.congr_fun h1 z
    rw [map_sub, ← hcalc, hBz]
    change QW y - QW (QW y) = 0
    rw [show QW (QW y) = (QW * QW) y from rfl, hQW_idem, sub_self]
  choose ni Ui hUo hxU htr using hloc
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover Ui hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨pts.sup ni, fun x y => ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := Set.mem_iUnion₂.mp (hpts (Set.mem_univ x))
  obtain ⟨u, hu⟩ := htr x₀ x hx y
  exact ⟨u, coordSub_mono (Finset.le_sup hx₀) hu⟩

private def constProjBundle (X : Type u) [TopologicalSpace X]
    (W : Submodule ℂ Hilb) [Module.Finite ℂ W] : ComplexVecBundle X :=
  have h := starProj_props W
  have hfin : Module.Finite ℂ (projSub W.starProjection) := by
    have heq : projSub W.starProjection = W := by
      ext v; rw [mem_projSub_iff h.1]; exact h.2.2.2.2.2.2.2.1 v
    rw [heq]; infer_instance
  projBundle ⟨fun _ => W.starProjection, continuous_const⟩ (fun _ => h.1) (fun _ => hfin)

private def ajDatumOfTransverse {X : Type u} [TopologicalSpace X]
    (T : C(X, FredholmOp)) (W : Submodule ℂ Hilb) [hfinW : Module.Finite ℂ W]
    (htrans : ∀ (x : X) (y : Hilb), ∃ u : Hilb, y - (T x).1 u ∈ W) :
    AtiyahJanichDatum T :=
  let mp := moore_penrose_family T W htrans
  let P : C(X, Hilb →L[ℂ] Hilb) := mp.choose_spec.choose
  have hP := mp.choose_spec.choose_spec.2.2.2.2.2.1
  have hmem := mp.choose_spec.choose_spec.2.2.2.2.2.2.2.1
  have hfin := mp.choose_spec.choose_spec.2.2.2.2.2.2.2.2
  have hW := starProj_props W
  { W := W
    finite_W := hfinW
    transverse := htrans
    kerBundle := projBundle P hP hfin
    kerEmbed := fun x => (projSub (P x)).subtype.comp (uliftLinearEquiv _).toLinearMap
    kerEmbed_inj := fun _ _ _ h => ULift.ext _ _ (Subtype.ext h)
    kerEmbed_range := fun x => by
      ext v; constructor
      · rintro ⟨w, rfl⟩; exact (hmem x w.down.1).mp w.down.2
      · intro hv; exact ⟨ULift.up ⟨v, (hmem x v).mpr hv⟩, rfl⟩
    kerEmbed_inducing := ⟨rfl⟩
    trivBundle := constProjBundle X W
    trivEmbed := fun _ =>
      (uliftLinearEquiv _).trans
        { toFun := fun v => ⟨v.1, (hW.2.2.2.2.2.2.2.1 v.1).mp ((mem_projSub_iff hW.1 v.1).mp v.2)⟩
          invFun := fun w => ⟨w.1, (mem_projSub_iff hW.1 w.1).mpr ((hW.2.2.2.2.2.2.2.1 w.1).mpr w.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    trivEmbed_inducing := ⟨rfl⟩ }

private lemma ajDatum_eq_canonical {X : Type u} [TopologicalSpace X]
    {T : C(X, FredholmOp)} (d : AtiyahJanichDatum T) :
    let _ : Module.Finite ℂ d.W := d.finite_W
    ∀ (P : C(X, Hilb →L[ℂ] Hilb)) (hP : ∀ x, P x * P x = P x)
      (hfin : ∀ x, Module.Finite ℂ (projSub (P x))),
      (∀ x v, v ∈ projSub (P x) ↔ (T x).1 v ∈ d.W) →
      bundleClass d.kerBundle - bundleClass d.trivBundle =
        bundleClass (projBundle P hP hfin) - bundleClass (constProjBundle X d.W) := by
  intro _ P hP hfin hmem
  have hker : bundleClass d.kerBundle = bundleClass (projBundle P hP hfin) := by
    have hsub : ∀ x (v : d.kerBundle.Fiber x), d.kerEmbed x v ∈ projSub (P x) := fun x v =>
      (hmem x _).mpr (by change d.kerEmbed x v ∈ {u : Hilb | (T x).1 u ∈ d.W}; rw [← d.kerEmbed_range x]; exact ⟨v, rfl⟩)
    let eqv : ∀ x, d.kerBundle.Fiber x ≃ₗ[ℂ] (projBundle P hP hfin).Fiber x := fun x =>
      LinearEquiv.ofBijective
        { toFun := fun v => ULift.up ⟨d.kerEmbed x v, hsub x v⟩
          map_add' := fun u v => ULift.ext _ _ (Subtype.ext (map_add (d.kerEmbed x) u v))
          map_smul' := fun c v => ULift.ext _ _ (Subtype.ext (map_smul (d.kerEmbed x) c v)) }
        ⟨fun u v h => d.kerEmbed_inj x (congrArg (fun z : ULift _ => z.down.1) h),
         fun w => by
           have : w.down.1 ∈ Set.range (d.kerEmbed x) := by
             rw [d.kerEmbed_range x]; exact (hmem x w.down.1).mp w.down.2
           obtain ⟨v, hv⟩ := this
           exact ⟨v, ULift.ext _ _ (Subtype.ext hv)⟩⟩
    have hinv_val : ∀ x (w : (projBundle P hP hfin).Fiber x),
        d.kerEmbed x ((eqv x).symm w) = w.down.1 := fun x w =>
      congrArg (fun z : ULift (projSub (P x)) => z.down.1) ((eqv x).apply_symm_apply w)
    refine bundleClass_eq_of_iso
      { equiv := eqv
        continuous_toFun := (@continuous_induced_rng _ _ _
          (fun p : Σ x, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _ _).mpr
          d.kerEmbed_inducing.continuous
        continuous_invFun := d.kerEmbed_inducing.continuous_iff.mpr <| by
          have hc : Continuous (fun p : Σ x, (projBundle P hP hfin).Fiber x =>
              (p.1, p.2.down.1)) :=
            @continuous_induced_dom _ _
              (fun p : Σ x, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _
          exact hc.congr fun p => Prod.ext rfl (hinv_val p.1 p.2).symm }
  have htriv : bundleClass d.trivBundle = bundleClass (constProjBundle X d.W) := by
    have hW := starProj_props d.W
    have hmemW : ∀ v, v ∈ projSub d.W.starProjection ↔ v ∈ d.W := fun v =>
      (mem_projSub_iff hW.1 v).trans (hW.2.2.2.2.2.2.2.1 v)
    let wEq : d.W ≃ₗ[ℂ] ULift.{u} (projSub d.W.starProjection) :=
      { toFun := fun w => ULift.up ⟨w.1, (hmemW w.1).mpr w.2⟩
        invFun := fun z => ⟨z.down.1, (hmemW z.down.1).mp z.down.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine bundleClass_eq_of_iso
      { equiv := fun x => (d.trivEmbed x).trans wEq
        continuous_toFun := (@continuous_induced_rng _ _ _
          (fun p : Σ x, ULift.{u} (projSub d.W.starProjection) => (p.1, p.2.down.1)) _ _).mpr
          d.trivEmbed_inducing.continuous
        continuous_invFun := d.trivEmbed_inducing.continuous_iff.mpr <|
          (continuous_induced_dom (f :=
            fun p : Σ x, (constProjBundle X d.W).Fiber x => (p.1, p.2.down.1))).congr
            fun p => Prod.ext rfl (congrArg Subtype.val
              ((d.trivEmbed p.1).apply_symm_apply (wEq.symm p.2)).symm) }
  rw [hker, htriv]

private lemma ajIndex_le_eq {X : Type u} [TopologicalSpace X]
    (T : C(X, FredholmOp)) (W₁ W₂ : Submodule ℂ Hilb)
    [Module.Finite ℂ W₁] [Module.Finite ℂ W₂] (hle : W₁ ≤ W₂)
    (htr₁ : ∀ x y, ∃ u, y - (T x).1 u ∈ W₁) (htr₂ : ∀ x y, ∃ u, y - (T x).1 u ∈ W₂) :
    let d₁ := ajDatumOfTransverse T W₁ htr₁
    let d₂ := ajDatumOfTransverse T W₂ htr₂
    bundleClass d₁.kerBundle - bundleClass d₁.trivBundle =
      bundleClass d₂.kerBundle - bundleClass d₂.trivBundle := by
  intro d₁ d₂
  let W' : Submodule ℂ Hilb := W₂ ⊓ W₁ᗮ
  have _ : Module.Finite ℂ W' := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  obtain ⟨R₁, P₁, hSR₁, _, hRSR₁, _, hP₁def, hP₁, _, hmem₁, hfin₁⟩ :=
    moore_penrose_family T W₁ htr₁
  obtain ⟨_, P₂, _, _, _, _, _, hP₂, _, hmem₂, hfin₂⟩ :=
    moore_penrose_family T W₂ htr₂
  rw [ajDatum_eq_canonical d₁ P₁ hP₁ hfin₁ hmem₁,
      ajDatum_eq_canonical d₂ P₂ hP₂ hfin₂ hmem₂]
  let PW₁ : Hilb →L[ℂ] Hilb := W₁.starProjection
  let QW₁ : Hilb →L[ℂ] Hilb := 1 - PW₁
  let PW' : Hilb →L[ℂ] Hilb := W'.starProjection
  have h1 := starProj_props W₁
  have h2 := starProj_props W₂
  have h' := starProj_props W'
  have hdecomp : ∀ w ∈ W₂, w = PW₁ w + QW₁ w ∧ PW₁ w ∈ W₁ ∧ QW₁ w ∈ W' := fun w hw => by
    have hp : PW₁ w ∈ W₁ := Submodule.starProjection_apply_mem W₁ w
    have hq : QW₁ w = w - PW₁ w := rfl
    refine ⟨by rw [hq]; abel, hp, ?_⟩
    exact ⟨by rw [hq]; exact W₂.sub_mem hw (hle hp), h1.2.2.2.2.2.2.2.2 w⟩
  have hW'mem : ∀ v, v ∈ projSub PW' ↔ v ∈ W' := fun v =>
    (mem_projSub_iff h'.1 v).trans (h'.2.2.2.2.2.2.2.1 v)
  have hW₁mem : ∀ v, v ∈ projSub PW₁ ↔ v ∈ W₁ := fun v =>
    (mem_projSub_iff h1.1 v).trans (h1.2.2.2.2.2.2.2.1 v)
  have hW₂mem : ∀ v, v ∈ projSub W₂.starProjection ↔ v ∈ W₂ := fun v =>
    (mem_projSub_iff h2.1 v).trans (h2.2.2.2.2.2.2.2.1 v)
  have htriv_iso : bundleClass (constProjBundle X W₂) =
      bundleClass (constProjBundle X W₁) + bundleClass (constProjBundle X W') := by
    rw [← bundleClass_sum]
    refine bundleClass_eq_of_iso
      { equiv := fun _ =>
          { toFun := fun v =>
              let hd := hdecomp v.down.1 ((hW₂mem _).mp v.down.2)
              (ULift.up ⟨PW₁ v.down.1, (hW₁mem _).mpr hd.2.1⟩,
               ULift.up ⟨QW₁ v.down.1, (hW'mem _).mpr hd.2.2⟩)
            invFun := fun p =>
              ULift.up ⟨p.1.down.1 + p.2.down.1, (hW₂mem _).mpr
                (W₂.add_mem (hle ((hW₁mem _).mp p.1.down.2)) ((hW'mem _).mp p.2.down.2).1)⟩
            left_inv := fun v => ULift.ext _ _ (Subtype.ext (by change PW₁ _ + (v.down.1 - PW₁ _) = _; abel))
            right_inv := fun p => by
              have hp1 : PW₁ p.1.down.1 = p.1.down.1 :=
                (h1.2.2.2.2.2.2.2.1 _).mpr ((hW₁mem _).mp p.1.down.2)
              have hp2 : PW₁ p.2.down.1 = 0 :=
                W₁.starProjection_apply_eq_zero_iff.mpr ((hW'mem _).mp p.2.down.2).2
              have hq1 : QW₁ p.1.down.1 = 0 := by
                change p.1.down.1 - PW₁ p.1.down.1 = 0; rw [hp1, sub_self]
              have hq2 : QW₁ p.2.down.1 = p.2.down.1 := by
                change p.2.down.1 - PW₁ p.2.down.1 = p.2.down.1; rw [hp2, sub_zero]
              exact Prod.ext
                (ULift.ext _ _ (Subtype.ext (by
                  change PW₁ (p.1.down.1 + p.2.down.1) = p.1.down.1
                  rw [map_add, hp1, hp2, add_zero])))
                (ULift.ext _ _ (Subtype.ext (by
                  change QW₁ (p.1.down.1 + p.2.down.1) = p.2.down.1
                  rw [map_add, hq1, hq2, zero_add])))
            map_add' := fun u v => Prod.ext
              (ULift.ext _ _ (Subtype.ext (map_add PW₁ u.down.1 v.down.1)))
              (ULift.ext _ _ (Subtype.ext (map_add QW₁ u.down.1 v.down.1)))
            map_smul' := fun c v => Prod.ext
              (ULift.ext _ _ (Subtype.ext (map_smul PW₁ c v.down.1)))
              (ULift.ext _ _ (Subtype.ext (map_smul QW₁ c v.down.1))) }
        continuous_toFun := by
          have hd : Continuous (fun p : Σ x, (constProjBundle X W₂).Fiber x => (p.1, p.2.down.1)) :=
            @continuous_induced_dom _ _
              (fun p : Σ x, ULift.{u} (projSub W₂.starProjection) => (p.1, p.2.down.1)) _
          refine (@continuous_induced_rng _ _ _
            (fun p : Σ x, (constProjBundle X W₁).Fiber x × (constProjBundle X W').Fiber x =>
              ((⟨p.1, p.2.1⟩ : Σ x, _), (⟨p.1, p.2.2⟩ : Σ x, _))) _ _).mpr (Continuous.prodMk ?_ ?_)
          · exact (@continuous_induced_rng _ _ _
              (fun p : Σ x, ULift.{u} (projSub PW₁) => (p.1, p.2.down.1)) _ _).mpr
              ((continuous_fst.comp hd).prodMk (PW₁.continuous.comp (continuous_snd.comp hd)))
          · exact (@continuous_induced_rng _ _ _
              (fun p : Σ x, ULift.{u} (projSub PW') => (p.1, p.2.down.1)) _ _).mpr
              ((continuous_fst.comp hd).prodMk (QW₁.continuous.comp (continuous_snd.comp hd)))
        continuous_invFun := by
          let E₁ := constProjBundle X W₁
          let E' := constProjBundle X W'
          let _ : TopologicalSpace (Σ x, E₁.Fiber x × E'.Fiber x) := whitneyTop E₁ E'
          have hf1 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => (p.1, p.2.1.down.1)) :=
            @Continuous.comp _ _ (X × Hilb) (whitneyTop E₁ E') E₁.topSpace _ _ _
              (@continuous_induced_dom _ _ (fun p : Σ x, E₁.Fiber x => (p.1, p.2.down.1)) _)
              (whitneyFst_cont E₁ E')
          have hf2 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => (p.1, p.2.2.down.1)) :=
            @Continuous.comp _ _ (X × Hilb) (whitneyTop E₁ E') E'.topSpace _ _ _
              (@continuous_induced_dom _ _ (fun p : Σ x, E'.Fiber x => (p.1, p.2.down.1)) _)
              (whitneySnd_cont E₁ E')
          exact (@continuous_induced_rng (Σ x, (constProjBundle X W₂).Fiber x) (X × Hilb) _
            (fun p => (p.1, p.2.down.1)) _ _ (whitneyTop E₁ E')).mpr
            ((continuous_fst.comp hf1).prodMk
              ((continuous_snd.comp hf1).add (continuous_snd.comp hf2))) }
  have hker_iso : bundleClass (projBundle P₂ hP₂ hfin₂) =
      bundleClass (projBundle P₁ hP₁ hfin₁) + bundleClass (constProjBundle X W') := by
    rw [← bundleClass_sum]
    have hinv_mem : ∀ x (u : Hilb) (w : Hilb),
        u ∈ projSub (P₁ x) → w ∈ W' → u + R₁ x w ∈ projSub (P₂ x) := fun x u w hu hw => by
      rw [hmem₂]; rw [map_add]
      refine W₂.add_mem (hle ((hmem₁ x u).mp hu)) ?_
      have hsr : QW₁ ((T x).1 (R₁ x w)) = QW₁ w := DFunLike.congr_fun (hSR₁ x) w
      have hqw : QW₁ w = w := by
        change w - PW₁ w = w
        rw [W₁.starProjection_apply_eq_zero_iff.mpr hw.2, sub_zero]
      rw [hqw] at hsr
      have heq : (T x).1 (R₁ x w) = PW₁ ((T x).1 (R₁ x w)) + QW₁ ((T x).1 (R₁ x w)) := by
        change _ = PW₁ _ + (_ - PW₁ _); abel
      rw [heq, hsr]
      exact W₂.add_mem (hle (Submodule.starProjection_apply_mem W₁ _)) hw.1
    refine bundleClass_eq_of_iso
      { equiv := fun x =>
          { toFun := fun v =>
              (ULift.up ⟨P₁ x v.down.1, ⟨v.down.1, rfl⟩⟩,
               ULift.up ⟨QW₁ ((T x).1 v.down.1),
                 (hW'mem _).mpr (hdecomp _ ((hmem₂ x _).mp v.down.2)).2.2⟩)
            invFun := fun p =>
              ULift.up ⟨p.1.down.1 + R₁ x p.2.down.1,
                hinv_mem x _ _ p.1.down.2 ((hW'mem _).mp p.2.down.2)⟩
            left_inv := fun v => ULift.ext _ _ (Subtype.ext (by
              change P₁ x v.down.1 + R₁ x (QW₁ ((T x).1 v.down.1)) = v.down.1
              have hdef : P₁ x v.down.1 = v.down.1 - R₁ x (QW₁ ((T x).1 v.down.1)) := by
                rw [hP₁def x]; rfl
              rw [hdef]; abel))
            right_inv := fun p => by
              have hu : P₁ x p.1.down.1 = p.1.down.1 := (mem_projSub_iff (hP₁ x) _).mp p.1.down.2
              have hPR : P₁ x (R₁ x p.2.down.1) = 0 := by
                rw [hP₁def x]
                change R₁ x p.2.down.1 - (R₁ x * (QW₁ * (T x).1) * R₁ x) p.2.down.1 = 0
                rw [hRSR₁ x, sub_self]
              have hTu : QW₁ ((T x).1 p.1.down.1) = 0 :=
                (h1.2.2.2.2.2.2.1 _).mpr ((hmem₁ x _).mp p.1.down.2)
              have hw := (hW'mem _).mp p.2.down.2
              have hTR : QW₁ ((T x).1 (R₁ x p.2.down.1)) = p.2.down.1 := by
                have := DFunLike.congr_fun (hSR₁ x) p.2.down.1
                change QW₁ ((T x).1 (R₁ x p.2.down.1)) = p.2.down.1 - PW₁ p.2.down.1 at this
                rwa [W₁.starProjection_apply_eq_zero_iff.mpr hw.2, sub_zero] at this
              exact Prod.ext
                (ULift.ext _ _ (Subtype.ext (by change P₁ x (p.1.down.1 + R₁ x p.2.down.1) = p.1.down.1; rw [map_add, hu, hPR, add_zero])))
                (ULift.ext _ _ (Subtype.ext (by change QW₁ ((T x).1 (p.1.down.1 + R₁ x p.2.down.1)) = p.2.down.1; rw [map_add, map_add, hTu, hTR, zero_add])))
            map_add' := fun u v => Prod.ext
              (ULift.ext _ _ (Subtype.ext (map_add (P₁ x) u.down.1 v.down.1)))
              (ULift.ext _ _ (Subtype.ext (by change QW₁ ((T x).1 (u.down.1 + v.down.1)) = QW₁ ((T x).1 u.down.1) + QW₁ ((T x).1 v.down.1); rw [map_add, map_add])))
            map_smul' := fun c v => Prod.ext
              (ULift.ext _ _ (Subtype.ext (map_smul (P₁ x) c v.down.1)))
              (ULift.ext _ _ (Subtype.ext (by change QW₁ ((T x).1 (c • v.down.1)) = c • QW₁ ((T x).1 v.down.1); rw [map_smul, map_smul]))) }
        continuous_toFun := by
          have hd : Continuous (fun p : Σ x, (projBundle P₂ hP₂ hfin₂).Fiber x =>
              (p.1, p.2.down.1)) :=
            @continuous_induced_dom _ _
              (fun p : Σ x, ULift.{u} (projSub (P₂ x)) => (p.1, p.2.down.1)) _
          have hpX := continuous_fst.comp hd
          have hpV := continuous_snd.comp hd
          refine (@continuous_induced_rng _ _ _
            (fun p : Σ x, (projBundle P₁ hP₁ hfin₁).Fiber x × (constProjBundle X W').Fiber x =>
              ((⟨p.1, p.2.1⟩ : Σ x, _), (⟨p.1, p.2.2⟩ : Σ x, _))) _ _).mpr (Continuous.prodMk ?_ ?_)
          · exact (@continuous_induced_rng _ _ _
              (fun p : Σ x, ULift.{u} (projSub (P₁ x)) => (p.1, p.2.down.1)) _ _).mpr
              (hpX.prodMk ((P₁.continuous.comp hpX).clm_apply hpV))
          · exact (@continuous_induced_rng _ _ _
              (fun p : Σ x, ULift.{u} (projSub PW') => (p.1, p.2.down.1)) _ _).mpr
              (hpX.prodMk (QW₁.continuous.comp
                (((continuous_subtype_val.comp T.continuous).comp hpX).clm_apply hpV)))
        continuous_invFun := by
          let E₁ := projBundle P₁ hP₁ hfin₁
          let E' := constProjBundle X W'
          let _ : TopologicalSpace (Σ x, E₁.Fiber x × E'.Fiber x) := whitneyTop E₁ E'
          have hf1 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => (p.1, p.2.1.down.1)) :=
            @Continuous.comp _ _ (X × Hilb) (whitneyTop E₁ E') E₁.topSpace _ _ _
              (@continuous_induced_dom _ _ (fun p : Σ x, E₁.Fiber x => (p.1, p.2.down.1)) _)
              (whitneyFst_cont E₁ E')
          have hf2 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => (p.1, p.2.2.down.1)) :=
            @Continuous.comp _ _ (X × Hilb) (whitneyTop E₁ E') E'.topSpace _ _ _
              (@continuous_induced_dom _ _ (fun p : Σ x, E'.Fiber x => (p.1, p.2.down.1)) _)
              (whitneySnd_cont E₁ E')
          have hpX : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => p.1) :=
            continuous_fst.comp hf1
          have hv1 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => p.2.1.down.1) :=
            continuous_snd.comp hf1
          have hv2 : Continuous (fun p : Σ x, E₁.Fiber x × E'.Fiber x => p.2.2.down.1) :=
            continuous_snd.comp hf2
          exact (@continuous_induced_rng (Σ x, (projBundle P₂ hP₂ hfin₂).Fiber x) (X × Hilb) _
            (fun p => (p.1, p.2.down.1)) _ _ (whitneyTop E₁ E')).mpr
            (hpX.prodMk (hv1.add ((R₁.continuous.comp hpX).clm_apply hv2))) }
  change bundleClass (projBundle P₁ hP₁ hfin₁) - bundleClass (constProjBundle X W₁) =
    bundleClass (projBundle P₂ hP₂ hfin₂) - bundleClass (constProjBundle X W₂)
  rw [hker_iso, htriv_iso]; abel

private lemma ajIndex_unique {X : Type u} [TopologicalSpace X]
    {T : C(X, FredholmOp)} {w₁ w₂ : KTop0 X}
    (h₁ : IsAtiyahJanichIndex T w₁) (h₂ : IsAtiyahJanichIndex T w₂) : w₁ = w₂ := by
  obtain ⟨d₁, rfl⟩ := h₁
  obtain ⟨d₂, rfl⟩ := h₂
  have _ : Module.Finite ℂ d₁.W := d₁.finite_W
  have _ : Module.Finite ℂ d₂.W := d₂.finite_W
  let W : Submodule ℂ Hilb := d₁.W ⊔ d₂.W
  have htr : ∀ x y, ∃ u, y - (T x).1 u ∈ W := fun x y => by
    obtain ⟨u, hu⟩ := d₁.transverse x y
    exact ⟨u, Submodule.mem_sup_left hu⟩
  obtain ⟨_, P₁, _, _, _, _, _, hP₁, _, hm₁, hf₁⟩ := moore_penrose_family T d₁.W d₁.transverse
  obtain ⟨_, P₂, _, _, _, _, _, hP₂, _, hm₂, hf₂⟩ := moore_penrose_family T d₂.W d₂.transverse
  have hc₁ : bundleClass d₁.kerBundle - bundleClass d₁.trivBundle =
      bundleClass (ajDatumOfTransverse T d₁.W d₁.transverse).kerBundle -
        bundleClass (ajDatumOfTransverse T d₁.W d₁.transverse).trivBundle :=
    (ajDatum_eq_canonical d₁ P₁ hP₁ hf₁ hm₁).trans
      (ajDatum_eq_canonical (ajDatumOfTransverse T d₁.W d₁.transverse) P₁ hP₁ hf₁ hm₁).symm
  have hc₂ : bundleClass d₂.kerBundle - bundleClass d₂.trivBundle =
      bundleClass (ajDatumOfTransverse T d₂.W d₂.transverse).kerBundle -
        bundleClass (ajDatumOfTransverse T d₂.W d₂.transverse).trivBundle :=
    (ajDatum_eq_canonical d₂ P₂ hP₂ hf₂ hm₂).trans
      (ajDatum_eq_canonical (ajDatumOfTransverse T d₂.W d₂.transverse) P₂ hP₂ hf₂ hm₂).symm
  rw [hc₁, hc₂,
      ajIndex_le_eq T d₁.W W le_sup_left d₁.transverse htr,
      ajIndex_le_eq T d₂.W W le_sup_right d₂.transverse htr]

private lemma ajIndex_exists {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (T : C(X, FredholmOp)) : ∃ w : KTop0 X, IsAtiyahJanichIndex T w := by
  obtain ⟨n, hn⟩ := exists_uniform_coordSub T
  let d := ajDatumOfTransverse T (coordSub n) hn
  exact ⟨bundleClass d.kerBundle - bundleClass d.trivBundle, ⟨d, rfl⟩⟩

private lemma ajIndex_of_homotopic {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {T₀ T₁ : C(X, FredholmOp)} (hH : ContinuousMap.Homotopic T₀ T₁)
    {w₀ w₁ : KTop0 X} (h₀ : IsAtiyahJanichIndex T₀ w₀) (h₁ : IsAtiyahJanichIndex T₁ w₁) :
    w₀ = w₁ := by
  obtain ⟨H⟩ := hH
  obtain ⟨n, hn⟩ := exists_uniform_coordSub H.toContinuousMap
  obtain ⟨_, P, _, _, _, _, _, hP, _, hmem, hfin⟩ :=
    moore_penrose_family H.toContinuousMap (coordSub n) hn
  let slice : unitInterval → C(X, Hilb →L[ℂ] Hilb) := fun t =>
    ⟨fun x => P (t, x), P.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have htr₀ : ∀ x y, ∃ u, y - (T₀ x).1 u ∈ coordSub n := fun x y => by
    simpa [H.apply_zero] using hn (0, x) y
  have htr₁ : ∀ x y, ∃ u, y - (T₁ x).1 u ∈ coordSub n := fun x y => by
    simpa [H.apply_one] using hn (1, x) y
  let d₀ := ajDatumOfTransverse T₀ (coordSub n) htr₀
  let d₁ := ajDatumOfTransverse T₁ (coordSub n) htr₁
  have hw₀ : w₀ = bundleClass (projBundle (slice 0) (fun x => hP (0, x)) (fun x => hfin (0, x))) -
      bundleClass (constProjBundle X (coordSub n)) :=
    (ajIndex_unique h₀ ⟨d₀, rfl⟩).trans
      (ajDatum_eq_canonical d₀ (slice 0) _ _ fun x v => by
        change v ∈ projSub (P (0, x)) ↔ (T₀ x).1 v ∈ coordSub n
        simpa [H.apply_zero] using hmem (0, x) v)
  have hw₁ : w₁ = bundleClass (projBundle (slice 1) (fun x => hP (1, x)) (fun x => hfin (1, x))) -
      bundleClass (constProjBundle X (coordSub n)) :=
    (ajIndex_unique h₁ ⟨d₁, rfl⟩).trans
      (ajDatum_eq_canonical d₁ (slice 1) _ _ fun x v => by
        change v ∈ projSub (P (1, x)) ↔ (T₁ x).1 v ∈ coordSub n
        simpa [H.apply_one] using hmem (1, x) v)
  rw [hw₀, hw₁, projBundle_homotopy P hP hfin]

private lemma existsUnique_indAJ (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ∃! indAJ : FredholmHomotopyClasses X → KTop0 X,
      ∀ T : C(X, FredholmOp), IsAtiyahJanichIndex T (indAJ (homotopyClass T)) := by
  let fn : C(X, FredholmOp) → KTop0 X := fun T => (ajIndex_exists T).choose
  have hfn : ∀ T, IsAtiyahJanichIndex T (fn T) := fun T => (ajIndex_exists T).choose_spec
  let indAJ : FredholmHomotopyClasses X → KTop0 X :=
    Quotient.lift fn fun T₀ T₁ h => ajIndex_of_homotopic h (hfn T₀) (hfn T₁)
  refine ⟨indAJ, hfn, fun g hg => funext fun c => ?_⟩
  refine Quotient.inductionOn c fun T => ?_
  exact ajIndex_unique (hg T) (hfn T)


/-! ### Section D. Standard Hilbert `C(X)`-module `ℋ_{C(X)}` and Exel's index -/

private lemma dini_uniform {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → C(X, ℝ)) (g : C(X, ℝ))
    (hmono : ∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x : X, f n x ≤ f m x)
    (hpt : ∀ x : X, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto f Filter.atTop (nhds g) := by
  have hle : ∀ n x, f n x ≤ g x := fun n x =>
    ge_of_tendsto (hpt x) (Filter.eventually_atTop.mpr ⟨n, fun m hm => hmono hm x⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  let U : ℕ → Set X := fun n => {x : X | g x - f n x < ε / 2}
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    isOpen_lt (g.continuous.sub (f n).continuous) continuous_const
  have hcov : (Set.univ : Set X) ⊆ ⋃ n : ℕ, U n := by
    intro x _
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (hpt x)) (ε / 2) hε2
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have h := hn n (le_refl n)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle n x)), neg_sub] at h
    exact h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
  let N : ℕ := s.sup id
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hnorm : ‖f n - g‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ hε2.le).mpr fun x => ?_
    obtain ⟨k, hks, hxk⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    have hkn : k ≤ n := le_trans (Finset.le_sup (f := id) hks) hn
    have hfk : f k x ≤ f n x := hmono hkn x
    have hsub : g x - f n x < ε / 2 := lt_of_le_of_lt (by linarith) hxk
    change |f n x - g x| ≤ ε / 2
    rw [abs_of_nonpos (sub_nonpos.mpr (hle n x)), neg_sub]
    exact le_of_lt hsub
  linarith

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma hilb_hasSum_norm_sq (v : Hilb) :
    HasSum (fun n : ℕ => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) v
  have hrp : ∀ r : ℝ, 0 ≤ r → r ^ (2 : ENNReal).toReal = r ^ 2 := fun r _ => by
    change r ^ (2 : ℝ) = r ^ 2; exact Real.rpow_natCast r 2
  have hfn : (fun n : ℕ => ‖v n‖ ^ (2 : ENNReal).toReal) = fun n => ‖v n‖ ^ 2 :=
    funext fun n => hrp ‖v n‖ (norm_nonneg _)
  rw [hfn, hrp ‖v‖ (norm_nonneg v)] at h
  exact h

private lemma hilb_coord_cont (n : ℕ) : Continuous (fun v : Hilb => v n) := by
  let L : Hilb →ₗ[ℂ] ℂ :=
    { toFun := fun v => v n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (L.mkContinuous 1 fun v => by
    rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) v n).continuous

private lemma hilb_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Hilb) (k : ℕ) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  refine Finset.induction_on s rfl fun j s hjs ih => ?_
  rw [Finset.sum_insert hjs, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hjs]

private def hilbTrunc {X : Type u} [TopologicalSpace X] (ξ : ℕ → C(X, ℂ)) (N : ℕ) : C(X, Hilb) where
  toFun x := ∑ n ∈ Finset.range N, ξ n x • stdBasisVec n
  continuous_toFun :=
    continuous_finsetSum _ fun n _ => (ξ n).continuous.smul continuous_const

private lemma cmap_eval_cont {X : Type u} [TopologicalSpace X] [CompactSpace X] (x : X) :
    Continuous (fun f : C(X, ℂ) => f x) :=
  continuous_eval_const x

private lemma stdSeq_memℓp {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ξ : StdHilbertMod X) (x : X) : Memℓp (fun n : ℕ => ξ.1 n x) 2 := by
  obtain ⟨s, hs⟩ := ξ.2
  have hev : Filter.Tendsto
      (fun N => ((∑ n ∈ Finset.range N, star (ξ.1 n) * ξ.1 n) x).re)
      Filter.atTop (nhds (s x).re) :=
    (Complex.continuous_re.tendsto _).comp
      (((cmap_eval_cont x).tendsto s).comp hs)
  have hsimp : ∀ N, ((∑ n ∈ Finset.range N, star (ξ.1 n) * ξ.1 n) x).re =
      ∑ n ∈ Finset.range N, ‖ξ.1 n x‖ ^ 2 := fun N => by
    have : (∑ n ∈ Finset.range N, star (ξ.1 n) * ξ.1 n) x =
        ((∑ n ∈ Finset.range N, ‖ξ.1 n x‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      change star (ξ.1 n x) * ξ.1 n x = ((‖ξ.1 n x‖ ^ 2 : ℝ) : ℂ)
      exact star_mul_self_eq_norm_sq _
    rw [this, Complex.ofReal_re]
  simp_rw [hsimp] at hev
  have hsum : HasSum (fun n : ℕ => ‖ξ.1 n x‖ ^ (2 : ENNReal).toReal) (s x).re := by
    have hfn : (fun n : ℕ => ‖ξ.1 n x‖ ^ (2 : ENNReal).toReal) = fun n => ‖ξ.1 n x‖ ^ 2 :=
      funext fun n => Real.rpow_natCast ‖ξ.1 n x‖ 2
    rw [hfn]
    exact hasSum_iff_tendsto_nat_of_nonneg (fun n => sq_nonneg _) _ |>.mpr hev
  exact memℓp_gen hsum.summable

private lemma stdSeq_trunc_uniform {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ξ : StdHilbertMod X) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      ‖(⟨fun k => ξ.1 k x, stdSeq_memℓp ξ x⟩ : Hilb) - hilbTrunc ξ.1 n x‖ ≤ ε := by
  obtain ⟨s, hs⟩ := ξ.2
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn x => ?_⟩
  set v : Hilb := ⟨fun k => ξ.1 k x, stdSeq_memℓp ξ x⟩
  have hsum_v : HasSum (fun k : ℕ => ‖ξ.1 k x‖ ^ 2) (‖v‖ ^ 2) := hilb_hasSum_norm_sq v
  have hev : Filter.Tendsto (fun M => ∑ k ∈ Finset.range M, ‖ξ.1 k x‖ ^ 2)
      Filter.atTop (nhds (s x).re) := by
    have h0 := (Complex.continuous_re.tendsto _).comp
      (((cmap_eval_cont x).tendsto s).comp hs)
    refine h0.congr fun M => ?_
    have hcx : (∑ k ∈ Finset.range M, star (ξ.1 k) * ξ.1 k) x =
        ((∑ k ∈ Finset.range M, ‖ξ.1 k x‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => star_mul_self_eq_norm_sq _
    change ((∑ k ∈ Finset.range M, star (ξ.1 k) * ξ.1 k) x).re = _
    rw [hcx, Complex.ofReal_re]
  have hsx : (s x).re = ‖v‖ ^ 2 :=
    tendsto_nhds_unique hev hsum_v.tendsto_sum_nat
  set w : Hilb := v - hilbTrunc ξ.1 n x
  have hw_coord : ∀ k : ℕ, ‖w k‖ ^ 2 = if k < n then 0 else ‖ξ.1 k x‖ ^ 2 := fun k => by
    have htr : (hilbTrunc ξ.1 n x) k = if k < n then ξ.1 k x else 0 := by
      change (∑ j ∈ Finset.range n, ξ.1 j x • stdBasisVec j) k = _
      have : (∑ j ∈ Finset.range n, ξ.1 j x • stdBasisVec j) k =
          ∑ j ∈ Finset.range n, (if j = k then ξ.1 j x else 0) := by
        rw [hilb_sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [stdBasisVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply, Pi.single_apply]
        by_cases hkj : k = j
        · rw [if_pos hkj, if_pos hkj.symm, mul_one]
        · rw [if_neg hkj, if_neg (Ne.symm hkj), mul_zero]
      rw [this]
      by_cases hkn : k < n
      · rw [Finset.sum_eq_single k (fun j _ hjk => if_neg hjk)
          (fun hk => absurd (Finset.mem_range.mpr hkn) hk), if_pos rfl, if_pos hkn]
      · rw [if_neg hkn]; refine Finset.sum_eq_zero fun j hj => if_neg ?_
        exact ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_of_not_gt hkn))
    change ‖ξ.1 k x - (hilbTrunc ξ.1 n x) k‖ ^ 2 = _
    rw [htr]; split_ifs <;> simp
  have hsum_w : HasSum (fun k : ℕ => ‖w k‖ ^ 2) (‖w‖ ^ 2) := hilb_hasSum_norm_sq w
  have hsum_split : HasSum (fun k : ℕ => ‖w k‖ ^ 2)
      ((s x).re - ∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2) := by
    have h1' : HasSum (fun k : ℕ => if k < n then ‖ξ.1 k x‖ ^ 2 else 0)
        (∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2) := by
      have h0 : HasSum (fun k : ℕ => if k < n then ‖ξ.1 k x‖ ^ 2 else 0)
          (∑ k ∈ Finset.range n, if k < n then ‖ξ.1 k x‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero
          (fun k hk => if_neg (by simpa [Finset.mem_range] using hk))
      rwa [Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)] at h0
    have hsub := hsum_v.sub h1'
    rw [← hsx] at hsub
    refine hsub.congr_fun fun k => ?_
    rw [hw_coord k]; split_ifs <;> ring
  have hwnorm : ‖w‖ ^ 2 = (s x).re - ∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2 :=
    hsum_w.unique hsum_split
  have hdist : ‖(∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) - s‖ < ε ^ 2 := by
    simpa [dist_eq_norm] using hN n hn
  have hpt_le : (s x).re - ∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2 ≤ ε ^ 2 := by
    have hre : (s x).re - ∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2 =
        ((s - ∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) x).re := by
      have : (∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) x =
          ((∑ k ∈ Finset.range n, ‖ξ.1 k x‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ => star_mul_self_eq_norm_sq _
      change _ = (s x - (∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) x).re
      rw [this, Complex.sub_re, Complex.ofReal_re]
    rw [hre]
    calc ((s - ∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) x).re
        ≤ ‖(s - ∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) x‖ := Complex.re_le_norm _
      _ ≤ ‖s - ∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k‖ := ContinuousMap.norm_coe_le_norm _ x
      _ = ‖(∑ k ∈ Finset.range n, star (ξ.1 k) * ξ.1 k) - s‖ := norm_sub_rev _ _
      _ ≤ ε ^ 2 := le_of_lt hdist
  have hsq : ‖w‖ ^ 2 ≤ ε ^ 2 := by rw [hwnorm]; exact hpt_le
  nlinarith [norm_nonneg w]

private abbrev stdToContFun {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ξ : StdHilbertMod X) (x : X) : Hilb :=
  ⟨fun k => ξ.1 k x, stdSeq_memℓp ξ x⟩

private def stdToCont {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ξ : StdHilbertMod X) : C(X, Hilb) where
  toFun := stdToContFun ξ
  continuous_toFun := continuous_iff_continuousAt.mpr fun x₀ =>
    Metric.tendsto_nhds.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := stdSeq_trunc_uniform ξ (ε / 3) (by linarith)
      have hNx := hN N (le_refl N)
      have hev : ∀ᶠ x in nhds x₀, dist (hilbTrunc ξ.1 N x) (hilbTrunc ξ.1 N x₀) < ε / 3 :=
        Metric.tendsto_nhds.mp (hilbTrunc ξ.1 N).continuous.continuousAt (ε / 3) (by linarith)
      refine hev.mono fun x h2 => ?_
      have h1 : dist (stdToContFun ξ x) (hilbTrunc ξ.1 N x) ≤ ε / 3 := by
        rw [dist_eq_norm]; exact hNx x
      have h3 : dist (hilbTrunc ξ.1 N x₀) (stdToContFun ξ x₀) ≤ ε / 3 := by
        rw [dist_comm, dist_eq_norm]; exact hNx x₀
      linarith [dist_triangle4 (stdToContFun ξ x)
        (hilbTrunc ξ.1 N x) (hilbTrunc ξ.1 N x₀) (stdToContFun ξ x₀)]

private def contToStd {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (ψ : C(X, Hilb)) : StdHilbertMod X :=
  let ξ : ℕ → C(X, ℂ) := fun n => ⟨fun x => ψ x n, (hilb_coord_cont n).comp ψ.continuous⟩
  ⟨ξ, by
    let f : ℕ → C(X, ℝ) := fun N =>
      ⟨fun x => ∑ n ∈ Finset.range N, ‖ψ x n‖ ^ 2,
       continuous_finsetSum _ fun n _ => ((ξ n).continuous.norm).pow 2⟩
    let g : C(X, ℝ) := ⟨fun x => ‖ψ x‖ ^ 2, ψ.continuous.norm.pow 2⟩
    have hmono : ∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x : X, f n x ≤ f m x := fun n m hnm x =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun _ _ _ => sq_nonneg _
    have hpt : ∀ x, Filter.Tendsto (fun N => f N x) Filter.atTop (nhds (g x)) :=
      fun x => (hilb_hasSum_norm_sq (ψ x)).tendsto_sum_nat
    have hunif := dini_uniform f g hmono hpt
    let ofR : C(X, ℝ) → C(X, ℂ) := fun h =>
      ⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩
    have hofR : Continuous ofR := by
      rw [Metric.continuous_iff]; intro h₁ ε hε
      refine ⟨ε, hε, fun h₂ hd => ?_⟩
      rw [dist_eq_norm] at hd ⊢
      have heq : ‖ofR h₂ - ofR h₁‖ = ‖h₂ - h₁‖ := by
        apply le_antisymm
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
          change ‖((h₂ x : ℂ) - (h₁ x : ℂ))‖ ≤ ‖h₂ - h₁‖
          rw [← Complex.ofReal_sub, Complex.norm_real]
          exact ContinuousMap.norm_coe_le_norm (h₂ - h₁) x
        · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
          have h := ContinuousMap.norm_coe_le_norm (ofR h₂ - ofR h₁) x
          change ‖((h₂ x : ℂ) - (h₁ x : ℂ))‖ ≤ _ at h
          rwa [← Complex.ofReal_sub, Complex.norm_real] at h
      rwa [heq]
    refine ⟨ofR g, ((hofR.tendsto g).comp hunif).congr fun N => ?_⟩
    ext x
    change ((∑ n ∈ Finset.range N, ‖ψ x n‖ ^ 2 : ℝ) : ℂ) =
      (∑ n ∈ Finset.range N, star (ξ n) * ξ n) x
    rw [ContinuousMap.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ => (star_mul_self_eq_norm_sq (ψ x n)).symm⟩

private def stdEquiv (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    StdHilbertMod X ≃ C(X, Hilb) where
  toFun := stdToCont
  invFun := contToStd
  left_inv _ := Subtype.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)
  right_inv _ := ContinuousMap.ext fun _ => lp.ext (funext fun _ => rfl)

private abbrev Mod (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) : Type u :=
  C(X, Hilb) × (Fin m → C(X, ℂ))

private def extEquiv (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) :
    ExtHilbertMod X m ≃ Mod X m :=
  (stdEquiv X).prodCongr (Equiv.refl _)

private def modSmul {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (f : C(X, ℂ)) (u : Mod X m) : Mod X m :=
  (⟨fun x => f x • u.1 x, f.continuous.smul u.1.continuous⟩, fun i => f * u.2 i)

private def modInner {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : Mod X m) : C(X, ℂ) where
  toFun x := @inner ℂ Hilb _ (u.1 x) (v.1 x) + ∑ i : Fin m, star (u.2 i x) * v.2 i x
  continuous_toFun :=
    (continuous_inner.comp (u.1.continuous.prodMk v.1.continuous)).add
      (continuous_finsetSum _ fun i _ =>
        (continuous_star.comp (u.2 i).continuous).mul (v.2 i).continuous)

private lemma hasExtInner_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : ExtHilbertMod X m) (g : C(X, ℂ)) :
    HasExtInner u v g ↔ g = modInner (extEquiv X m u) (extEquiv X m v) := by
  have htend : HasExtInner u v (modInner (extEquiv X m u) (extEquiv X m v)) := by
    rw [HasExtInner, Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖(stdToCont v.1)‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := stdSeq_trunc_uniform u.1 (ε / (2 * M)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖((∑ k ∈ Finset.range n, star (u.1.1 k) * v.1.1 k) +
        ∑ i : Fin m, star (u.2 i) * v.2 i) -
        modInner (extEquiv X m u) (extEquiv X m v)‖ ≤ ε / 2 := by
      refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_
      have htrunc_in : @inner ℂ Hilb _ (hilbTrunc u.1.1 n x) (stdToCont v.1 x) =
          ∑ k ∈ Finset.range n, star (u.1.1 k x) * v.1.1 k x := by
        change @inner ℂ Hilb _ (∑ k ∈ Finset.range n, u.1.1 k x • stdBasisVec k)
          (stdToCont v.1 x) = _
        rw [sum_inner]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_left]
        have h1 : @inner ℂ Hilb _ (stdBasisVec k) (stdToCont v.1 x) = v.1.1 k x := by
          have hs := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ => ℂ) k (1 : ℂ) (stdToCont v.1 x)
          rw [stdBasisVec, hs]; simp only [RCLike.inner_apply, map_one, mul_one]; rfl
        rw [h1]; rfl
      have hval : (((∑ k ∈ Finset.range n, star (u.1.1 k) * v.1.1 k) +
          ∑ i : Fin m, star (u.2 i) * v.2 i) -
          modInner (extEquiv X m u) (extEquiv X m v)) x =
          -@inner ℂ Hilb _ (stdToCont u.1 x - hilbTrunc u.1.1 n x) (stdToCont v.1 x) := by
        have hlhs : (((∑ k ∈ Finset.range n, star (u.1.1 k) * v.1.1 k) +
            ∑ i : Fin m, star (u.2 i) * v.2 i) -
            modInner (extEquiv X m u) (extEquiv X m v)) x =
            ((∑ k ∈ Finset.range n, star (u.1.1 k x) * v.1.1 k x) +
              ∑ i : Fin m, star (u.2 i x) * v.2 i x) -
            (@inner ℂ Hilb _ (stdToCont u.1 x) (stdToCont v.1 x) +
              ∑ i : Fin m, star (u.2 i x) * v.2 i x) := by
          simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.coe_sum,
            Finset.sum_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply]; rfl
        rw [hlhs, inner_sub_left, htrunc_in]; ring
      rw [hval, norm_neg]
      calc ‖@inner ℂ Hilb _ (stdToCont u.1 x - hilbTrunc u.1.1 n x) (stdToCont v.1 x)‖
          ≤ ‖stdToCont u.1 x - hilbTrunc u.1.1 n x‖ * ‖stdToCont v.1 x‖ :=
            norm_inner_le_norm _ _
        _ ≤ (ε / (2 * M)) * M := by
            refine mul_le_mul (hN n hn x) ?_ (norm_nonneg _) (by positivity)
            linarith [ContinuousMap.norm_coe_le_norm (stdToCont v.1) x]
        _ = ε / 2 := by field_simp
    linarith
  exact ⟨fun h => tendsto_nhds_unique h htend, fun h => h ▸ htend⟩

private lemma modInner_self_apply {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) (x : X) :
    modInner u u x = ((‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 : ℝ) : ℂ) := by
  change @inner ℂ Hilb _ (u.1 x) (u.1 x) + ∑ i : Fin m, star (u.2 i x) * u.2 i x = _
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  · push_cast; rfl
  · exact Finset.sum_congr rfl fun i _ => star_mul_self_eq_norm_sq (u.2 i x)

private lemma modInner_conj_symm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : Mod X m) : star (modInner u v) = modInner v u := by
  ext x
  change starRingEnd ℂ (@inner ℂ Hilb _ (u.1 x) (v.1 x) +
      ∑ i : Fin m, star (u.2 i x) * v.2 i x) =
    @inner ℂ Hilb _ (v.1 x) (u.1 x) + ∑ i : Fin m, star (v.2 i x) * u.2 i x
  rw [map_add, inner_conj_symm, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change star (star (u.2 i x) * v.2 i x) = star (v.2 i x) * u.2 i x
  rw [star_mul, star_star, mul_comm]

private lemma modInner_add_right {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : Mod X m) : modInner u (v + w) = modInner u v + modInner u w := by
  ext x
  change @inner ℂ Hilb _ (u.1 x) (v.1 x + w.1 x) +
      ∑ i : Fin m, star (u.2 i x) * (v.2 i x + w.2 i x) =
    (@inner ℂ Hilb _ (u.1 x) (v.1 x) + ∑ i : Fin m, star (u.2 i x) * v.2 i x) +
    (@inner ℂ Hilb _ (u.1 x) (w.1 x) + ∑ i : Fin m, star (u.2 i x) * w.2 i x)
  simp_rw [inner_add_right, mul_add, Finset.sum_add_distrib]; ring

private lemma modInner_add_left {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : Mod X m) : modInner (u + v) w = modInner u w + modInner v w := by
  rw [← modInner_conj_symm, modInner_add_right, star_add, modInner_conj_symm, modInner_conj_symm]

private lemma modInner_zero_right {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : modInner u 0 = 0 := by
  ext x; change @inner ℂ Hilb _ (u.1 x) 0 + ∑ i : Fin m, star (u.2 i x) * 0 = 0; simp

private lemma modInner_zero_left {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : modInner 0 u = 0 := by
  rw [← modInner_conj_symm, modInner_zero_right, star_zero]

private lemma modInner_smul_right {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (f : C(X, ℂ)) (u v : Mod X m) : modInner u (modSmul f v) = f * modInner u v := by
  ext x
  change @inner ℂ Hilb _ (u.1 x) (f x • v.1 x) +
      ∑ i : Fin m, star (u.2 i x) * (f x * v.2 i x) =
    f x * (@inner ℂ Hilb _ (u.1 x) (v.1 x) + ∑ i : Fin m, star (u.2 i x) * v.2 i x)
  rw [inner_smul_right, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

private lemma modInner_smul_left {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (f : C(X, ℂ)) (u v : Mod X m) : modInner (modSmul f u) v = star f * modInner u v := by
  rw [← modInner_conj_symm, modInner_smul_right, star_mul, modInner_conj_symm, mul_comm]

private lemma modInner_csmul_right {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (c : ℂ) (u v : Mod X m) : modInner u (c • v) = c • modInner u v := by
  have : c • v = modSmul (ContinuousMap.const X c) v := by
    refine Prod.ext (ContinuousMap.ext fun _ => rfl) (funext fun i => ContinuousMap.ext fun _ => rfl)
  rw [this, modInner_smul_right]; ext x; rfl

private lemma modInner_sub_right {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : Mod X m) : modInner u (v - w) = modInner u v - modInner u w := by
  have : v = (v - w) + w := (sub_add_cancel v w).symm
  conv_rhs => enter [1]; rw [this]
  rw [modInner_add_right, add_sub_cancel_right]

private lemma modInner_sub_left {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : Mod X m) : modInner (u - v) w = modInner u w - modInner v w := by
  rw [← modInner_conj_symm, modInner_sub_right, star_sub, modInner_conj_symm, modInner_conj_symm]

private lemma modInner_self_eq_zero {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    {u : Mod X m} (h : modInner u u = 0) : u = 0 := by
  have hpt : ∀ x, ‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 = 0 := fun x => by
    have hx := congrArg (fun g : C(X, ℂ) => (g x).re) h
    rw [modInner_self_apply, Complex.ofReal_re] at hx; exact hx
  refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => ContinuousMap.ext fun x => ?_)
  · have hsum0 : 0 ≤ ∑ j : Fin m, ‖u.2 j x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : ‖u.1 x‖ ^ 2 = 0 := le_antisymm (by linarith [hpt x]) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · have hle : ‖u.2 i x‖ ^ 2 ≤ ∑ j : Fin m, ‖u.2 j x‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin m => ‖u.2 j x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : ‖u.2 i x‖ ^ 2 = 0 :=
      le_antisymm (by linarith [hpt x, sq_nonneg ‖u.1 x‖]) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma eq_zero_of_forall_modInner {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} {z : Mod X m} (h : ∀ u, modInner u z = 0) : z = 0 :=
  modInner_self_eq_zero (h z)

private def modNorm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : ℝ :=
  Real.sqrt ‖modInner u u‖

private lemma modNorm_nonneg {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : 0 ≤ modNorm u :=
  Real.sqrt_nonneg _

private lemma modNorm_sq {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : modNorm u ^ 2 = ‖modInner u u‖ :=
  Real.sq_sqrt (norm_nonneg _)

private lemma modNorm_zero {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ} :
    modNorm (0 : Mod X m) = 0 := by
  simp [modNorm, modInner_zero_right]

private lemma modNorm_neg {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : modNorm (-u) = modNorm u := by
  have : modInner (-u) (-u) = modInner u u := by
    ext x; simp [modInner_self_apply]
  simp [modNorm, this]

private lemma modInner_pt_le_sq {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) (x : X) :
    ‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 ≤ modNorm u ^ 2 := by
  rw [modNorm_sq]
  have h := ContinuousMap.norm_coe_le_norm (modInner u u) x
  have hnn : 0 ≤ ‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rwa [modInner_self_apply, Complex.norm_real, Real.norm_of_nonneg hnn] at h

private lemma modNorm_le_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) {r : ℝ} (hr : 0 ≤ r) :
    modNorm u ≤ r ↔ ∀ x : X, ‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 ≤ r ^ 2 := by
  refine ⟨fun h x => le_trans (modInner_pt_le_sq u x) (pow_le_pow_left₀ (modNorm_nonneg u) h 2),
    fun h => ?_⟩
  have hnorm : ‖modInner u u‖ ≤ r ^ 2 := by
    refine (ContinuousMap.norm_le _ (sq_nonneg r)).mpr fun x => ?_
    have hnn : 0 ≤ ‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [modInner_self_apply, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact h x
  rw [← Real.sqrt_sq hr]
  exact Real.sqrt_le_sqrt hnorm

private lemma norm_modInner_le {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : Mod X m) : ‖modInner u v‖ ≤ modNorm u * modNorm v := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (modNorm_nonneg u) (modNorm_nonneg v))).mpr fun x => ?_
  have hcs_fin : (∑ i : Fin m, ‖u.2 i x‖ * ‖v.2 i x‖) ^ 2 ≤
      (∑ i : Fin m, ‖u.2 i x‖ ^ 2) * (∑ i : Fin m, ‖v.2 i x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u.2 i x‖) (fun i => ‖v.2 i x‖)
  set a₁ := ‖u.1 x‖
  set b₁ := ‖v.1 x‖
  set A := ∑ i : Fin m, ‖u.2 i x‖ ^ 2
  set B := ∑ i : Fin m, ‖v.2 i x‖ ^ 2
  set S := ∑ i : Fin m, ‖u.2 i x‖ * ‖v.2 i x‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h1 : ‖modInner u v x‖ ≤ a₁ * b₁ + S := by
    change ‖@inner ℂ Hilb _ (u.1 x) (v.1 x) + ∑ i : Fin m, star (u.2 i x) * v.2 i x‖ ≤ _
    refine le_trans (norm_add_le _ _) (add_le_add (norm_inner_le_norm _ _) ?_)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_star]
  have h2 : (a₁ * b₁ + S) ^ 2 ≤ (a₁ ^ 2 + A) * (b₁ ^ 2 + B) := by
    have hS_le : S ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA, ← Real.sqrt_sq hS]; exact Real.sqrt_le_sqrt hcs_fin
    have hdiff : 0 ≤ (a₁ * Real.sqrt B - b₁ * Real.sqrt A) ^ 2 := sq_nonneg _
    have hcross : 2 * (a₁ * b₁) * (Real.sqrt A * Real.sqrt B) ≤ a₁ ^ 2 * B + b₁ ^ 2 * A := by
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      nlinarith
    have hab : 0 ≤ a₁ * b₁ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have h3 : (a₁ ^ 2 + A) * (b₁ ^ 2 + B) ≤ (modNorm u * modNorm v) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (modInner_pt_le_sq u x) (modInner_pt_le_sq v x)
      (by positivity) (sq_nonneg _)
  have htot : ‖modInner u v x‖ ^ 2 ≤ (modNorm u * modNorm v) ^ 2 :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) (le_trans h2 h3)
  have hmn : 0 ≤ modNorm u * modNorm v := mul_nonneg (modNorm_nonneg u) (modNorm_nonneg v)
  rw [← Real.sqrt_sq (norm_nonneg (modInner u v x)), ← Real.sqrt_sq hmn]
  exact Real.sqrt_le_sqrt htot

private lemma modNorm_add_le {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v : Mod X m) : modNorm (u + v) ≤ modNorm u + modNorm v := by
  have hexp : modInner (u + v) (u + v) =
      modInner u u + modInner u v + modInner v u + modInner v v := by
    rw [modInner_add_left, modInner_add_right, modInner_add_right]; abel
  have hsq : modNorm (u + v) ^ 2 ≤ (modNorm u + modNorm v) ^ 2 := by
    rw [modNorm_sq, hexp]
    calc ‖modInner u u + modInner u v + modInner v u + modInner v v‖
        ≤ ‖modInner u u‖ + ‖modInner u v‖ + ‖modInner v u‖ + ‖modInner v v‖ := by
          linarith [norm_add_le (modInner u u + modInner u v + modInner v u) (modInner v v),
            norm_add_le (modInner u u + modInner u v) (modInner v u),
            norm_add_le (modInner u u) (modInner u v)]
      _ ≤ modNorm u ^ 2 + modNorm u * modNorm v + modNorm v * modNorm u + modNorm v ^ 2 := by
          rw [← modNorm_sq u, ← modNorm_sq v]
          linarith [norm_modInner_le u v, norm_modInner_le v u]
      _ = (modNorm u + modNorm v) ^ 2 := by ring
  have hnn : 0 ≤ modNorm u + modNorm v := add_nonneg (modNorm_nonneg u) (modNorm_nonneg v)
  rw [← Real.sqrt_sq (modNorm_nonneg _), ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

private lemma modNorm_smul_le {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (f : C(X, ℂ)) (u : Mod X m) : modNorm (modSmul f u) ≤ ‖f‖ * modNorm u := by
  refine (modNorm_le_iff _ (mul_nonneg (norm_nonneg f) (modNorm_nonneg u))).mpr fun x => ?_
  have h1 : ‖(modSmul f u).1 x‖ ^ 2 + ∑ i : Fin m, ‖(modSmul f u).2 i x‖ ^ 2 =
      ‖f x‖ ^ 2 * (‖u.1 x‖ ^ 2 + ∑ i : Fin m, ‖u.2 i x‖ ^ 2) := by
    change ‖f x • u.1 x‖ ^ 2 + ∑ i : Fin m, ‖f x * u.2 i x‖ ^ 2 = _
    rw [norm_smul, mul_pow, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]
  rw [h1, mul_pow]
  exact mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f x) 2)
    (modInner_pt_le_sq u x)
    (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (sq_nonneg _)

private lemma norm_le_modNorm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : ‖u‖ ≤ modNorm u := by
  refine max_le ?_ ?_
  · refine (ContinuousMap.norm_le _ (modNorm_nonneg u)).mpr fun x => ?_
    have h : ‖u.1 x‖ ^ 2 ≤ modNorm u ^ 2 :=
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (modInner_pt_le_sq u x)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (modNorm_nonneg u)]
    exact Real.sqrt_le_sqrt h
  · refine (pi_norm_le_iff_of_nonneg (modNorm_nonneg u)).mpr fun i => ?_
    refine (ContinuousMap.norm_le _ (modNorm_nonneg u)).mpr fun x => ?_
    have h : ‖u.2 i x‖ ^ 2 ≤ modNorm u ^ 2 := by
      have hi : ‖u.2 i x‖ ^ 2 ≤ ∑ j : Fin m, ‖u.2 j x‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin m => ‖u.2 j x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [modInner_pt_le_sq u x, sq_nonneg ‖u.1 x‖]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (modNorm_nonneg u)]
    exact Real.sqrt_le_sqrt h

private lemma modNorm_le_sqrt_norm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : Mod X m) : modNorm u ≤ Real.sqrt (m + 1 : ℝ) * ‖u‖ := by
  refine (modNorm_le_iff u (by positivity)).mpr fun x => ?_
  have h1 : ‖u.1 x‖ ≤ ‖u‖ :=
    le_trans (ContinuousMap.norm_coe_le_norm u.1 x) (le_max_left _ _)
  have h2 : ∀ i : Fin m, ‖u.2 i x‖ ≤ ‖u‖ := fun i =>
    le_trans (ContinuousMap.norm_coe_le_norm (u.2 i) x)
      (le_trans (norm_le_pi_norm u.2 i) (le_max_right _ _))
  have hs : ∑ i : Fin m, ‖u.2 i x‖ ^ 2 ≤ (m : ℝ) * ‖u‖ ^ 2 := by
    calc ∑ i : Fin m, ‖u.2 i x‖ ^ 2
        ≤ ∑ _i : Fin m, ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h2 i) 2
      _ = (m : ℝ) * ‖u‖ ^ 2 := by simp [Finset.sum_const]
  rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg (u.1 x)) h1 2]

private lemma continuous_modNorm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ} :
    Continuous (modNorm : Mod X m → ℝ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let C : ℝ := Real.sqrt (m + 1 : ℝ)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨ε / C, div_pos hε hC, fun v hvu => ?_⟩
  rw [Real.dist_eq]
  have h1 : modNorm v - modNorm u ≤ modNorm (v - u) := by
    have := modNorm_add_le (v - u) u; rw [sub_add_cancel] at this; linarith
  have h2 : modNorm u - modNorm v ≤ modNorm (v - u) := by
    have := modNorm_add_le (u - v) v; rw [sub_add_cancel] at this
    have hn : modNorm (u - v) = modNorm (v - u) := by
      rw [← modNorm_neg (u - v), neg_sub]
    linarith
  have habs : |modNorm v - modNorm u| ≤ modNorm (v - u) := abs_le.mpr ⟨by linarith, h1⟩
  have hlt : C * ‖v - u‖ < ε := by
    rw [dist_eq_norm] at hvu
    calc C * ‖v - u‖ < C * (ε / C) := mul_lt_mul_of_pos_left hvu hC
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)
  exact lt_of_le_of_lt (le_trans habs (modNorm_le_sqrt_norm (v - u))) hlt

private lemma continuous_modInner_right {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (u : Mod X m) : Continuous (fun v : Mod X m => modInner u v) := by
  let C : ℝ := modNorm u * Real.sqrt (m + 1 : ℝ)
  let L : Mod X m →ₗ[ℂ] C(X, ℂ) :=
    { toFun := fun v => modInner u v
      map_add' := fun v w => modInner_add_right u v w
      map_smul' := fun c v => modInner_csmul_right c u v }
  exact (L.mkContinuous C fun v => by
    calc ‖modInner u v‖ ≤ modNorm u * modNorm v := norm_modInner_le u v
      _ ≤ modNorm u * (Real.sqrt (m + 1 : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (modNorm_le_sqrt_norm v) (modNorm_nonneg u)
      _ = C * ‖v‖ := by ring).continuous

private lemma continuous_modInner_left {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (v : Mod X m) : Continuous (fun u : Mod X m => modInner u v) := by
  have heq : (fun u : Mod X m => modInner u v) = fun u => star (modInner v u) :=
    funext fun u => (modInner_conj_symm v u).symm
  rw [heq]; exact continuous_star.comp (continuous_modInner_right v)

/-- `C(X)`-module wrapper on `Mod X m` (avoiding any `Module` diamond with `Prod`). -/
private structure CMod (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) : Type u where
  val : Mod X m

private instance {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ} :
    AddCommGroup (CMod X m) where
  zero := ⟨0⟩
  add u v := ⟨u.1 + v.1⟩
  neg u := ⟨-u.1⟩
  sub u v := ⟨u.1 - v.1⟩
  add_assoc u v w := congrArg CMod.mk (add_assoc u.1 v.1 w.1)
  zero_add u := congrArg CMod.mk (zero_add u.1)
  add_zero u := congrArg CMod.mk (add_zero u.1)
  neg_add_cancel u := congrArg CMod.mk (neg_add_cancel u.1)
  sub_eq_add_neg u v := congrArg CMod.mk (sub_eq_add_neg u.1 v.1)
  add_comm u v := congrArg CMod.mk (add_comm u.1 v.1)
  nsmul n u := ⟨n • u.1⟩
  nsmul_zero u := congrArg CMod.mk (zero_nsmul u.1)
  nsmul_succ n u := congrArg CMod.mk (succ_nsmul u.1 n)
  zsmul n u := ⟨n • u.1⟩
  zsmul_zero' u := congrArg CMod.mk (zero_zsmul u.1)
  zsmul_succ' n u := congrArg CMod.mk (SubNegMonoid.zsmul_succ' n u.1)
  zsmul_neg' n u := congrArg CMod.mk (SubNegMonoid.zsmul_neg' n u.1)

private instance {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ} :
    Module C(X, ℂ) (CMod X m) where
  smul f u := ⟨modSmul f u.1⟩
  one_smul u := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => one_smul ℂ (u.1.1 x))
    (funext fun i => one_mul (u.1.2 i))
  mul_smul f g u := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => mul_smul (f x) (g x) (u.1.1 x))
    (funext fun i => mul_assoc f g (u.1.2 i))
  smul_zero f := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => smul_zero (f x))
    (funext fun _ => mul_zero f)
  smul_add f u v := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => smul_add (f x) (u.1.1 x) (v.1.1 x))
    (funext fun i => mul_add f (u.1.2 i) (v.1.2 i))
  add_smul f g u := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => add_smul (f x) (g x) (u.1.1 x))
    (funext fun i => add_mul f g (u.1.2 i))
  zero_smul u := congrArg CMod.mk <| Prod.ext
    (ContinuousMap.ext fun x => zero_smul ℂ (u.1.1 x))
    (funext fun i => zero_mul (u.1.2 i))

/-- Rectangular adjointable operators `Mod X m₁ → Mod X m₂`. -/
private structure ModHom (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (m₁ m₂ : ℕ) : Type u where
  toFun : Mod X m₁ → Mod X m₂
  adjFun : Mod X m₂ → Mod X m₁
  is_adj : ∀ (u : Mod X m₂) (v : Mod X m₁), modInner u (toFun v) = modInner (adjFun u) v

private def ModHom.adj {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) : ModHom X m₂ m₁ where
  toFun := S.adjFun
  adjFun := S.toFun
  is_adj u v := by
    rw [← modInner_conj_symm, ← S.is_adj, modInner_conj_symm]

private def ModHom.id (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) :
    ModHom X m m :=
  ⟨_root_.id, _root_.id, fun _ _ => rfl⟩

private def ModHom.zero (X : Type u) [TopologicalSpace X] [CompactSpace X] (m₁ m₂ : ℕ) :
    ModHom X m₁ m₂ :=
  ⟨fun _ => 0, fun _ => 0, fun u v => by rw [modInner_zero_right, modInner_zero_left]⟩

private def ModHom.comp {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ m₃ : ℕ}
    (S : ModHom X m₂ m₃) (R : ModHom X m₁ m₂) : ModHom X m₁ m₃ where
  toFun v := S.toFun (R.toFun v)
  adjFun u := R.adjFun (S.adjFun u)
  is_adj u v := (S.is_adj u (R.toFun v)).trans (R.is_adj (S.adjFun u) v)

private def ModHom.add {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S R : ModHom X m₁ m₂) : ModHom X m₁ m₂ where
  toFun v := S.toFun v + R.toFun v
  adjFun u := S.adjFun u + R.adjFun u
  is_adj u v := by rw [modInner_add_right, modInner_add_left, S.is_adj, R.is_adj]

private def ModHom.sub {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S R : ModHom X m₁ m₂) : ModHom X m₁ m₂ where
  toFun v := S.toFun v - R.toFun v
  adjFun u := S.adjFun u - R.adjFun u
  is_adj u v := by rw [modInner_sub_right, modInner_sub_left, S.is_adj, R.is_adj]

private lemma ModHom.map_add {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) (v w : Mod X m₁) : S.toFun (v + w) = S.toFun v + S.toFun w := by
  refine sub_eq_zero.mp (eq_zero_of_forall_modInner fun u => ?_)
  rw [modInner_sub_right, modInner_add_right, S.is_adj, S.is_adj, S.is_adj,
    modInner_add_right, sub_self]

private lemma ModHom.map_zero {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) : S.toFun 0 = 0 := by
  refine eq_zero_of_forall_modInner fun u => ?_
  rw [S.is_adj, modInner_zero_right]

private lemma ModHom.map_sub {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) (v w : Mod X m₁) : S.toFun (v - w) = S.toFun v - S.toFun w := by
  have := S.map_add (v - w) w
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

private lemma ModHom.map_smul {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) (f : C(X, ℂ)) (v : Mod X m₁) :
    S.toFun (modSmul f v) = modSmul f (S.toFun v) := by
  refine sub_eq_zero.mp (eq_zero_of_forall_modInner fun u => ?_)
  rw [modInner_sub_right, S.is_adj, modInner_smul_right, modInner_smul_right, S.is_adj, sub_self]

private lemma ModHom.map_csmul {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) (c : ℂ) (v : Mod X m₁) : S.toFun (c • v) = c • S.toFun v := by
  have h1 : c • v = modSmul (ContinuousMap.const X c) v :=
    Prod.ext (ContinuousMap.ext fun _ => rfl) (funext fun _ => ContinuousMap.ext fun _ => rfl)
  have h2 : c • S.toFun v = modSmul (ContinuousMap.const X c) (S.toFun v) :=
    Prod.ext (ContinuousMap.ext fun _ => rfl) (funext fun _ => ContinuousMap.ext fun _ => rfl)
  rw [h1, h2, S.map_smul]

private def ModHom.toCModLin {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) : CMod X m₁ →ₗ[C(X, ℂ)] CMod X m₂ where
  toFun v := ⟨S.toFun v.1⟩
  map_add' v w := congrArg CMod.mk (S.map_add v.1 w.1)
  map_smul' f v := congrArg CMod.mk (S.map_smul f v.1)

private def ModHom.toCLM {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) : Mod X m₁ →L[ℂ] Mod X m₂ :=
  let g : Mod X m₁ →ₗ[ℂ] Mod X m₂ :=
    { toFun := S.toFun
      map_add' := S.map_add
      map_smul' := S.map_csmul }
  { g with
    cont := g.continuous_of_seq_closed_graph fun seq v y hv hy => by
      refine sub_eq_zero.mp (eq_zero_of_forall_modInner fun u => ?_)
      have h1 : Filter.Tendsto (fun n => modInner u (S.toFun (seq n))) Filter.atTop
          (nhds (modInner u y)) :=
        ((continuous_modInner_right u).tendsto y).comp hy
      have h2 : Filter.Tendsto (fun n => modInner (S.adjFun u) (seq n)) Filter.atTop
          (nhds (modInner (S.adjFun u) v)) :=
        ((continuous_modInner_right (S.adjFun u)).tendsto v).comp hv
      have h2' : Filter.Tendsto (fun n => modInner u (S.toFun (seq n))) Filter.atTop
          (nhds (modInner u (S.toFun v))) := by
        simpa only [S.is_adj] using h2
      rw [modInner_sub_right, show g v = S.toFun v from rfl, tendsto_nhds_unique h1 h2', sub_self] }

private def ModBound {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S : ModHom X m₁ m₂) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v : Mod X m₁, modNorm (S.toFun v) ≤ C * modNorm v

private lemma ModHom.exists_bound {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} (S : ModHom X m₁ m₂) : ∃ C : ℝ, ModBound S C := by
  refine ⟨Real.sqrt (m₂ + 1 : ℝ) * ‖S.toCLM‖, by positivity, fun v => ?_⟩
  calc modNorm (S.toFun v)
      ≤ Real.sqrt (m₂ + 1 : ℝ) * ‖S.toCLM v‖ := modNorm_le_sqrt_norm _
    _ ≤ Real.sqrt (m₂ + 1 : ℝ) * (‖S.toCLM‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (S.toCLM.le_opNorm v) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (m₂ + 1 : ℝ) * (‖S.toCLM‖ * modNorm v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_le_modNorm v) (norm_nonneg _))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (m₂ + 1 : ℝ) * ‖S.toCLM‖) * modNorm v := by ring

private lemma ModBound.adj {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    {S : ModHom X m₁ m₂} {C : ℝ} (h : ModBound S C) : ModBound S.adj C := by
  refine ⟨h.1, fun u => ?_⟩
  by_cases h0 : modNorm (S.adjFun u) = 0
  · change modNorm (S.adjFun u) ≤ C * modNorm u
    rw [h0]; exact mul_nonneg h.1 (modNorm_nonneg u)
  · have hpos : 0 < modNorm (S.adjFun u) :=
      lt_of_le_of_ne (modNorm_nonneg _) (Ne.symm h0)
    have hsq : modNorm (S.adjFun u) * modNorm (S.adjFun u) ≤
        (C * modNorm u) * modNorm (S.adjFun u) := by
      calc modNorm (S.adjFun u) * modNorm (S.adjFun u)
          = ‖modInner (S.adjFun u) (S.adjFun u)‖ := by
            rw [← sq, modNorm_sq]
        _ = ‖modInner u (S.toFun (S.adjFun u))‖ := by rw [S.is_adj]
        _ ≤ modNorm u * modNorm (S.toFun (S.adjFun u)) := norm_modInner_le _ _
        _ ≤ modNorm u * (C * modNorm (S.adjFun u)) :=
            mul_le_mul_of_nonneg_left (h.2 (S.adjFun u)) (modNorm_nonneg u)
        _ = (C * modNorm u) * modNorm (S.adjFun u) := by ring
    exact le_of_mul_le_mul_right hsq hpos

private lemma ModBound.comp {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ m₃ : ℕ}
    {S : ModHom X m₂ m₃} {R : ModHom X m₁ m₂} {C₁ C₂ : ℝ}
    (hS : ModBound S C₁) (hR : ModBound R C₂) : ModBound (S.comp R) (C₁ * C₂) :=
  ⟨mul_nonneg hS.1 hR.1, fun v =>
    calc modNorm (S.toFun (R.toFun v))
        ≤ C₁ * modNorm (R.toFun v) := hS.2 _
      _ ≤ C₁ * (C₂ * modNorm v) := mul_le_mul_of_nonneg_left (hR.2 v) hS.1
      _ = (C₁ * C₂) * modNorm v := by ring⟩

private def modIter {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (A : ModHom X m m) : ℕ → ModHom X m m
  | 0 => ModHom.id X m
  | n + 1 => A.comp (modIter A n)

private lemma modIter_adj {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (A : ModHom X m m) : ∀ n v, (modIter A n).adjFun v = (modIter A.adj n).toFun v
  | 0, _ => rfl
  | n + 1, v => by
    have hcomm : ∀ k w, (modIter A.adj k).toFun (A.adjFun w) =
        A.adjFun ((modIter A.adj k).toFun w) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro w; exact congrArg A.adjFun (ih w)
    change (modIter A n).adjFun (A.adjFun v) = A.adjFun ((modIter A.adj n).toFun v)
    rw [modIter_adj A n (A.adjFun v), hcomm n v]

private lemma modHom_neumann {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (A : ModHom X m m) {θ : ℝ} (hA : ModBound A θ) (hθ : θ < 1) :
    ∃ Z : ModHom X m m,
      (∀ v, ((ModHom.id X m).sub A).toFun (Z.toFun v) = v) ∧
      (∀ v, Z.toFun (((ModHom.id X m).sub A).toFun v) = v) ∧
      ∀ (P : ModHom X m m), (∀ v, P.toFun (A.toFun v) = A.toFun v) →
        ∀ u, P.toFun u = u → P.toFun (Z.toFun u) = Z.toFun u := by
  have hpow : ∀ (B : ModHom X m m), ModBound B θ → ∀ n, ModBound (modIter B n) (θ ^ n) := by
    intro B hB n; induction n with
    | zero => exact ⟨by norm_num, fun v => by simp [modIter, ModHom.id]⟩
    | succ n ih => simpa [modIter, pow_succ'] using hB.comp ih
  have hsumm : ∀ (B : ModHom X m m), ModBound B θ → ∀ v,
      Summable (fun n => (modIter B n).toFun v) := fun B hB v =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hA.1 hθ).mul_right (modNorm v))
      fun n => le_trans (norm_le_modNorm _) ((hpow B hB n).2 v)
  let Z : ModHom X m m :=
    { toFun := fun v => ∑' n, (modIter A n).toFun v
      adjFun := fun u => ∑' n, (modIter A.adj n).toFun u
      is_adj := fun u v => by
        have h1 := ((continuous_modInner_right u).tendsto _).comp
          (hsumm A hA v).hasSum.tendsto_sum_nat
        have h2 := ((continuous_modInner_left v).tendsto _).comp
          (hsumm A.adj hA.adj u).hasSum.tendsto_sum_nat
        have hfn : ∀ N, modInner u (∑ n ∈ Finset.range N, (modIter A n).toFun v) =
            modInner (∑ n ∈ Finset.range N, (modIter A.adj n).toFun u) v := by
          intro N; induction N with
          | zero => simp [modInner_zero_right, modInner_zero_left]
          | succ N ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, modInner_add_right,
              modInner_add_left, ih, (modIter A N).is_adj, modIter_adj]
        exact tendsto_nhds_unique h1 (h2.congr fun N => (hfn N).symm) }
  have hAtend : ∀ v, Filter.Tendsto (fun N => (modIter A N).toFun v) Filter.atTop (nhds 0) := by
    intro v
    refine squeeze_zero_norm (fun N => le_trans (norm_le_modNorm _) ((hpow A hA N).2 v)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hA.1 hθ).mul_const (modNorm v)
  have hcomm : ∀ n v, (modIter A n).toFun (A.toFun v) = A.toFun ((modIter A n).toFun v) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; exact congrArg A.toFun (ih v)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro v
    have hAZ : HasSum (fun n => A.toFun ((modIter A n).toFun v)) (A.toFun (Z.toFun v)) :=
      A.toCLM.hasSum (hsumm A hA v).hasSum
    have hdiff : HasSum (fun n => (modIter A n).toFun v - (modIter A (n + 1)).toFun v)
        (Z.toFun v - A.toFun (Z.toFun v)) := (hsumm A hA v).hasSum.sub hAZ
    have htel : ∀ N, (∑ n ∈ Finset.range N,
        ((modIter A n).toFun v - (modIter A (n + 1)).toFun v)) =
        v - (modIter A N).toFun v := by
      intro N; induction N with
      | zero => simp [modIter, ModHom.id]
      | succ N ih => rw [Finset.sum_range_succ, ih]; abel
    have ht1 := hdiff.tendsto_sum_nat
    simp_rw [htel] at ht1
    have ht2 : Filter.Tendsto (fun N => v - (modIter A N).toFun v) Filter.atTop (nhds v) := by
      simpa using tendsto_const_nhds.sub (hAtend v)
    exact tendsto_nhds_unique ht1 ht2
  · intro v
    have hs : ∀ n, (modIter A n).toFun (v - A.toFun v) =
        (modIter A n).toFun v - (modIter A (n + 1)).toFun v := fun n => by
      rw [(modIter A n).map_sub, hcomm n v]; rfl
    have ht1 := (hsumm A hA (v - A.toFun v)).hasSum.tendsto_sum_nat
    have htel : ∀ N, (∑ n ∈ Finset.range N, (modIter A n).toFun (v - A.toFun v)) =
        v - (modIter A N).toFun v := by
      intro N; simp_rw [hs]; induction N with
      | zero => simp [modIter, ModHom.id]
      | succ N ih => rw [Finset.sum_range_succ, ih]; abel
    simp_rw [htel] at ht1
    have ht2 : Filter.Tendsto (fun N => v - (modIter A N).toFun v) Filter.atTop (nhds v) := by
      simpa using tendsto_const_nhds.sub (hAtend v)
    exact tendsto_nhds_unique ht1 ht2
  · intro P hPA u hPu
    have hinv : ∀ n, P.toFun ((modIter A n).toFun u) = (modIter A n).toFun u := by
      intro n; induction n with
      | zero => exact hPu
      | succ n _ => exact hPA ((modIter A n).toFun u)
    have h1 : HasSum (fun n => P.toFun ((modIter A n).toFun u)) (P.toFun (Z.toFun u)) :=
      P.toCLM.hasSum (hsumm A hA u).hasSum
    exact (h1.congr_fun fun n => (hinv n).symm).unique (hsumm A hA u).hasSum

private def modFinSum {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ k : ℕ}
    (a : Fin k → Mod X m₂) (b : Fin k → Mod X m₁) : ModHom X m₁ m₂ where
  toFun w := ∑ j : Fin k, modSmul (modInner (b j) w) (a j)
  adjFun u := ∑ j : Fin k, modSmul (modInner (a j) u) (b j)
  is_adj u w := by
    have hr : ∀ (s : Finset (Fin k)) (f : Fin k → Mod X m₂),
        modInner u (∑ j ∈ s, f j) = ∑ j ∈ s, modInner u (f j) := by
      intro s f; classical
      refine Finset.induction_on s (by simp [modInner_zero_right]) fun j s hjs ih => ?_
      rw [Finset.sum_insert hjs, modInner_add_right, ih, Finset.sum_insert hjs]
    have hl : ∀ (s : Finset (Fin k)) (f : Fin k → Mod X m₁),
        modInner (∑ j ∈ s, f j) w = ∑ j ∈ s, modInner (f j) w := by
      intro s f; classical
      refine Finset.induction_on s (by simp [modInner_zero_left]) fun j s hjs ih => ?_
      rw [Finset.sum_insert hjs, modInner_add_left, ih, Finset.sum_insert hjs]
    rw [hr, hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [modInner_smul_right, modInner_smul_left, modInner_conj_symm, mul_comm]

private def IsModFinRank {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (K : ModHom X m₁ m₂) : Prop :=
  ∃ (k : ℕ) (a : Fin k → Mod X m₂) (b : Fin k → Mod X m₁),
    ∀ w, K.toFun w = (modFinSum a b).toFun w

private def IsModCompact {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (D : ModHom X m₁ m₂) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ModHom X m₁ m₂, IsModFinRank K ∧ ModBound (D.sub K) ε

private lemma IsModFinRank.zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} : IsModFinRank (ModHom.zero X m₁ m₂) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => by simp [ModHom.zero, modFinSum]⟩

private lemma IsModFinRank.add {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} {K₁ K₂ : ModHom X m₁ m₂}
    (h₁ : IsModFinRank K₁) (h₂ : IsModFinRank K₂) : IsModFinRank (K₁.add K₂) := by
  obtain ⟨k₁, a₁, b₁, hk₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, fun w => ?_⟩
  change K₁.toFun w + K₂.toFun w = ∑ j : Fin (k₁ + k₂), _
  rw [hk₁ w, hk₂ w, Fin.sum_univ_add]
  simp [modFinSum, Fin.addCases_left, Fin.addCases_right]

private lemma IsModFinRank.sub {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} {K₁ K₂ : ModHom X m₁ m₂}
    (h₁ : IsModFinRank K₁) (h₂ : IsModFinRank K₂) : IsModFinRank (K₁.sub K₂) := by
  obtain ⟨k₁, a₁, b₁, hk₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂, Fin.addCases a₁ (fun j => -a₂ j), Fin.addCases b₁ b₂, fun w => ?_⟩
  change K₁.toFun w - K₂.toFun w = ∑ j : Fin (k₁ + k₂), _
  rw [hk₁ w, hk₂ w, Fin.sum_univ_add, sub_eq_add_neg]
  congr 1
  · simp [modFinSum, Fin.addCases_left]
  · simp only [modFinSum, Fin.addCases_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Prod.ext (ContinuousMap.ext fun x => (smul_neg _ _).symm)
      (funext fun i => (mul_neg _ _).symm)

private lemma IsModFinRank.comp_left {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ m₃ : ℕ} (S : ModHom X m₂ m₃) {K : ModHom X m₁ m₂} (hK : IsModFinRank K) :
    IsModFinRank (S.comp K) := by
  obtain ⟨k, a, b, hk⟩ := hK
  refine ⟨k, fun j => S.toFun (a j), b, fun w => ?_⟩
  change S.toFun (K.toFun w) = ∑ j : Fin k, modSmul (modInner (b j) w) (S.toFun (a j))
  rw [hk w]
  change (S.toCModLin ⟨∑ j : Fin k, (⟨modSmul (modInner (b j) w) (a j)⟩ : CMod X m₂).1⟩).1 = _
  have hsum : ∀ {r : ℕ} (s : Finset (Fin k)) (g : Fin k → CMod X r),
      (∑ j ∈ s, g j).1 = ∑ j ∈ s, (g j).1 := by
    intro r s g; classical
    refine Finset.induction_on s rfl fun j s hjs ih => ?_
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]; exact congrArg (_ + ·) ih
  rw [← hsum, map_sum, hsum (g := fun j => S.toCModLin ⟨modSmul (modInner (b j) w) (a j)⟩)]
  exact Finset.sum_congr rfl fun j _ => S.map_smul _ _

private lemma IsModFinRank.comp_right {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ m₃ : ℕ} {K : ModHom X m₂ m₃} (hK : IsModFinRank K) (R : ModHom X m₁ m₂) :
    IsModFinRank (K.comp R) := by
  obtain ⟨k, a, b, hk⟩ := hK
  refine ⟨k, a, fun j => R.adjFun (b j), fun w => ?_⟩
  change K.toFun (R.toFun w) = _
  rw [hk (R.toFun w)]
  simp only [modFinSum, R.is_adj]

private lemma IsModFinRank.isCompact {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} {K : ModHom X m₁ m₂} (hK : IsModFinRank K) : IsModCompact K :=
  fun ε hε => ⟨K, hK, hε.le, fun v => by
    change modNorm (K.toFun v - K.toFun v) ≤ ε * modNorm v
    rw [sub_self, modNorm_zero]; exact mul_nonneg hε.le (modNorm_nonneg v)⟩

private lemma IsModCompact.add {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} {D₁ D₂ : ModHom X m₁ m₂}
    (h₁ : IsModCompact D₁) (h₂ : IsModCompact D₂) : IsModCompact (D₁.add D₂) := by
  intro ε hε
  obtain ⟨K₁, hK₁, _, hb₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, _, hb₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨K₁.add K₂, hK₁.add hK₂, hε.le, fun v => ?_⟩
  have heq : (D₁.toFun v + D₂.toFun v) - (K₁.toFun v + K₂.toFun v) =
      (D₁.toFun v - K₁.toFun v) + (D₂.toFun v - K₂.toFun v) := by abel
  change modNorm ((D₁.toFun v + D₂.toFun v) - (K₁.toFun v + K₂.toFun v)) ≤ _
  rw [heq]
  have h1' : modNorm (D₁.toFun v - K₁.toFun v) ≤ ε / 2 * modNorm v := hb₁ v
  have h2' : modNorm (D₂.toFun v - K₂.toFun v) ≤ ε / 2 * modNorm v := hb₂ v
  linarith [modNorm_add_le (D₁.toFun v - K₁.toFun v) (D₂.toFun v - K₂.toFun v)]

private lemma IsModCompact.sub {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ : ℕ} {D₁ D₂ : ModHom X m₁ m₂}
    (h₁ : IsModCompact D₁) (h₂ : IsModCompact D₂) : IsModCompact (D₁.sub D₂) := by
  intro ε hε
  obtain ⟨K₁, hK₁, _, hb₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂, _, hb₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨K₁.sub K₂, hK₁.sub hK₂, hε.le, fun v => ?_⟩
  have heq : (D₁.toFun v - D₂.toFun v) - (K₁.toFun v - K₂.toFun v) =
      (D₁.toFun v - K₁.toFun v) + -(D₂.toFun v - K₂.toFun v) := by abel
  change modNorm ((D₁.toFun v - D₂.toFun v) - (K₁.toFun v - K₂.toFun v)) ≤ _
  rw [heq]
  have h1' : modNorm (D₁.toFun v - K₁.toFun v) ≤ ε / 2 * modNorm v := hb₁ v
  have h2' : modNorm (D₂.toFun v - K₂.toFun v) ≤ ε / 2 * modNorm v := hb₂ v
  linarith [modNorm_add_le (D₁.toFun v - K₁.toFun v) (-(D₂.toFun v - K₂.toFun v)),
    modNorm_neg (D₂.toFun v - K₂.toFun v)]

private lemma IsModCompact.comp_left {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ m₃ : ℕ} (S : ModHom X m₂ m₃) {D : ModHom X m₁ m₂} (hD : IsModCompact D) :
    IsModCompact (S.comp D) := by
  obtain ⟨C, hC0, hC⟩ := S.exists_bound
  intro ε hε
  obtain ⟨K, hK, _, hb⟩ := hD (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨S.comp K, hK.comp_left S, hε.le, fun v => ?_⟩
  change modNorm (S.toFun (D.toFun v) - S.toFun (K.toFun v)) ≤ ε * modNorm v
  rw [← S.map_sub]
  calc modNorm (S.toFun (D.toFun v - K.toFun v))
      ≤ C * modNorm (D.toFun v - K.toFun v) := hC _
    _ ≤ C * ((ε / (C + 1)) * modNorm v) := mul_le_mul_of_nonneg_left (hb v) hC0
    _ ≤ (C + 1) * ((ε / (C + 1)) * modNorm v) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (modNorm_nonneg v))
    _ = ε * modNorm v := by field_simp

private lemma IsModCompact.comp_right {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m₁ m₂ m₃ : ℕ} {D : ModHom X m₂ m₃} (hD : IsModCompact D) (R : ModHom X m₁ m₂) :
    IsModCompact (D.comp R) := by
  obtain ⟨C, hC0, hC⟩ := R.exists_bound
  intro ε hε
  obtain ⟨K, hK, _, hb⟩ := hD (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨K.comp R, hK.comp_right R, hε.le, fun v => ?_⟩
  change modNorm (D.toFun (R.toFun v) - K.toFun (R.toFun v)) ≤ ε * modNorm v
  calc modNorm (D.toFun (R.toFun v) - K.toFun (R.toFun v))
      ≤ (ε / (C + 1)) * modNorm (R.toFun v) := hb _
    _ ≤ (ε / (C + 1)) * (C * modNorm v) :=
        mul_le_mul_of_nonneg_left (hC v) (by positivity)
    _ ≤ (ε / (C + 1)) * ((C + 1) * modNorm v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (modNorm_nonneg v)) (by positivity)
    _ = ε * modNorm v := by field_simp

private def modBasis {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (i : Fin m) : Mod X m :=
  (0, Pi.single i 1)

private lemma modInner_modBasis {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (i : Fin m) (w : Mod X m) : modInner (modBasis i) w = w.2 i := by
  ext x
  change @inner ℂ Hilb _ 0 (w.1 x) +
      ∑ j : Fin m, star ((Pi.single i (1 : C(X, ℂ)) : Fin m → C(X, ℂ)) j x) * w.2 j x = w.2 i x
  rw [inner_zero_left, zero_add, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_modSmul_modBasis {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (c : Fin m → C(X, ℂ)) :
    (∑ i : Fin m, modSmul (c i) (modBasis (X := X) i)) = (0, c) := by
  refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun j => ContinuousMap.ext fun x => ?_)
  · simp [Prod.fst_sum, modSmul, modBasis]
  · simp only [Prod.snd_sum, Finset.sum_apply, ContinuousMap.coe_sum, modSmul, modBasis]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_eq_same]
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Bridge between `ExtAdjOp X m` and `ModHom X m m`. -/
private def extAdjEquiv (X : Type u) [TopologicalSpace X] [CompactSpace X] (m : ℕ) :
    ExtAdjOp X m ≃ ModHom X m m where
  toFun S :=
    { toFun := fun v => extEquiv X m (S.toFun ((extEquiv X m).symm v))
      adjFun := fun u => extEquiv X m (S.adjFun ((extEquiv X m).symm u))
      is_adj := fun u v => by
        have h := S.is_adjoint ((extEquiv X m).symm u) ((extEquiv X m).symm v)
          (modInner (extEquiv X m (S.adjFun ((extEquiv X m).symm u))) v)
        rw [hasExtInner_iff, hasExtInner_iff, (extEquiv X m).apply_symm_apply,
          (extEquiv X m).apply_symm_apply] at h
        exact (h.mpr rfl).symm }
  invFun T :=
    { toFun := fun v => (extEquiv X m).symm (T.toFun (extEquiv X m v))
      adjFun := fun u => (extEquiv X m).symm (T.adjFun (extEquiv X m u))
      is_adjoint := fun u v g => by
        rw [hasExtInner_iff, hasExtInner_iff, (extEquiv X m).apply_symm_apply,
          (extEquiv X m).apply_symm_apply, T.is_adj] }
  left_inv S := by
    cases S; simp only [Equiv.symm_apply_apply]
  right_inv T := by
    cases T; simp only [Equiv.apply_symm_apply]

private lemma extSub_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : ExtHilbertMod X m) :
    IsExtSub u v w ↔ extEquiv X m w = extEquiv X m u - extEquiv X m v := by
  refine ⟨fun ⟨h1, h2⟩ => Prod.ext
    (ContinuousMap.ext fun x => lp.ext (funext fun n => congrArg (· x) (h1 n)))
    (funext fun i => h2 i),
    fun h => ⟨fun n => ContinuousMap.ext fun x => ?_, fun i => ?_⟩⟩
  · have := congrArg (fun p : Mod X m => (p.1 x) n) h; exact this
  · exact congrArg (fun p : Mod X m => p.2 i) h

private lemma extAdd_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u v w : ExtHilbertMod X m) :
    IsExtAdd u v w ↔ extEquiv X m w = extEquiv X m u + extEquiv X m v := by
  refine ⟨fun ⟨h1, h2⟩ => Prod.ext
    (ContinuousMap.ext fun x => lp.ext (funext fun n => congrArg (· x) (h1 n)))
    (funext fun i => h2 i),
    fun h => ⟨fun n => ContinuousMap.ext fun x => congrArg (fun p : Mod X m => (p.1 x) n) h,
      fun i => congrArg (fun p : Mod X m => p.2 i) h⟩⟩

private lemma extSmul_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : ExtHilbertMod X m) (f : C(X, ℂ)) (w : ExtHilbertMod X m) :
    IsExtSmul u f w ↔ extEquiv X m w = modSmul f (extEquiv X m u) := by
  refine ⟨fun ⟨h1, h2⟩ => Prod.ext
    (ContinuousMap.ext fun x => lp.ext (funext fun n => by
      change w.1.1 n x = f x * u.1.1 n x
      rw [congrArg (· x) (h1 n), mul_comm]; rfl))
    (funext fun i => (h2 i).trans (mul_comm _ _)),
    fun h => ⟨fun n => ContinuousMap.ext fun x => by
        have := congrArg (fun p : Mod X m => (p.1 x) n) h
        change w.1.1 n x = f x * u.1.1 n x at this
        exact this.trans (mul_comm _ _),
      fun i => (congrArg (fun p : Mod X m => p.2 i) h).trans (mul_comm _ _)⟩⟩

private lemma hasExtNormSq_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (u : ExtHilbertMod X m) (r : ℝ) :
    HasExtNormSq u r ↔ r = modNorm (extEquiv X m u) ^ 2 := by
  simp only [HasExtNormSq, hasExtInner_iff, modNorm_sq]
  exact ⟨fun ⟨g, hg, hr⟩ => hr.trans (by rw [hg]), fun hr => ⟨_, rfl, hr⟩⟩

private lemma isModCompact_iff_ext {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (D : ModHom X m m) :
    IsModCompact D ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : ExtHilbertMod X m → ExtHilbertMod X m,
        IsExtFiniteRank K ∧
        ∀ (w d₁ d₂ : ExtHilbertMod X m) (rw rd : ℝ),
          extEquiv X m d₁ = D.toFun (extEquiv X m w) →
          IsExtSub d₁ (K w) d₂ →
          HasExtNormSq w rw → HasExtNormSq d₂ rd → rd ≤ ε ^ 2 * rw := by
  have hsum_coord : ∀ (k : ℕ) (a : Fin k → Mod X m) (g : Fin k → C(X, ℂ)),
      (∀ n x, ((∑ j : Fin k, modSmul (g j) (a j)).1 x) n = ∑ j, ((a j).1 x) n * g j x) ∧
      ∀ i, (∑ j : Fin k, modSmul (g j) (a j)).2 i = ∑ j, (a j).2 i * g j := by
    intro k a g
    refine ⟨fun n x => ?_, fun i => ?_⟩
    · rw [Prod.fst_sum, ContinuousMap.coe_sum, Finset.sum_apply, hilb_sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm (g j x) _
    · rw [Prod.snd_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm (g j) _
  refine ⟨fun hD ε hε => ?_, fun hD ε hε => ?_⟩
  · obtain ⟨K, ⟨k, a, b, hKeq⟩, _, hb⟩ := hD ε hε
    refine ⟨fun w => (extEquiv X m).symm (K.toFun (extEquiv X m w)),
      ⟨k, fun j => (extEquiv X m).symm (a j), fun j => (extEquiv X m).symm (b j), fun w => ?_⟩,
      fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => ?_⟩
    · refine ⟨fun j => modInner (b j) (extEquiv X m w),
        fun j => by rw [hasExtInner_iff, (extEquiv X m).apply_symm_apply], ?_, ?_⟩
      · intro n; ext x
        have hl : (((extEquiv X m).symm (K.toFun (extEquiv X m w))).1.1 n) x =
            ((K.toFun (extEquiv X m w)).1 x) n := rfl
        have hr : (∑ j : Fin k, ((extEquiv X m).symm (a j)).1.1 n *
            modInner (b j) (extEquiv X m w)) x =
            ∑ j : Fin k, ((a j).1 x) n * modInner (b j) (extEquiv X m w) x := by
          rw [ContinuousMap.coe_sum, Finset.sum_apply]; rfl
        rw [hl, hr, hKeq]; exact (hsum_coord k a _).1 n x
      · intro i
        have h1 : (K.toFun (extEquiv X m w)).2 i =
            ∑ j, (a j).2 i * modInner (b j) (extEquiv X m w) := by
          rw [hKeq]; exact (hsum_coord k a _).2 i
        exact h1
    · rw [extSub_iff, (extEquiv X m).apply_symm_apply, hd₁] at hd₂
      rw [hasExtNormSq_iff] at hrw hrd
      rw [hrd, hrw, hd₂, ← mul_pow]
      exact pow_le_pow_left₀ (modNorm_nonneg _) (hb (extEquiv X m w)) 2
  · obtain ⟨K, ⟨k, a, b, hKfin⟩, hb⟩ := hD ε hε
    let Km : ModHom X m m := modFinSum (fun j => extEquiv X m (a j)) (fun j => extEquiv X m (b j))
    have hKeq : ∀ w, extEquiv X m (K w) = Km.toFun (extEquiv X m w) := fun w => by
      obtain ⟨g, hg, h1, h2⟩ := hKfin w
      have hgeq : ∀ j, g j = modInner (extEquiv X m (b j)) (extEquiv X m w) :=
        fun j => (hasExtInner_iff _ _ _).mp (hg j)
      refine Prod.ext (ContinuousMap.ext fun x => lp.ext (funext fun n => ?_)) (funext fun i => ?_)
      · have h1x : (K w).1.1 n x = ∑ j : Fin k, (a j).1.1 n x * g j x := by
          simpa [ContinuousMap.coe_sum, Finset.sum_apply] using congrArg (· x) (h1 n)
        simp_rw [hgeq] at h1x
        exact h1x.trans ((hsum_coord k (fun j => extEquiv X m (a j)) _).1 n x).symm
      · have := h2 i
        simp_rw [hgeq] at this
        exact this.trans ((hsum_coord k (fun j => extEquiv X m (a j)) _).2 i).symm
    refine ⟨Km, ⟨k, _, _, fun _ => rfl⟩, hε.le, fun v => ?_⟩
    let w := (extEquiv X m).symm v
    let d₁ := (extEquiv X m).symm (D.toFun v)
    let d₂ := (extEquiv X m).symm (D.toFun v - Km.toFun v)
    have hle := hb w d₁ d₂ (modNorm v ^ 2) (modNorm (D.toFun v - Km.toFun v) ^ 2)
      (by simp [w, d₁])
      (by rw [extSub_iff, hKeq w]; simp [w, d₁, d₂])
      (by rw [hasExtNormSq_iff]; simp [w])
      (by rw [hasExtNormSq_iff]; simp [d₂])
    rw [← mul_pow] at hle
    have hnn : 0 ≤ ε * modNorm v := mul_nonneg hε.le (modNorm_nonneg v)
    change modNorm (D.toFun v - Km.toFun v) ≤ ε * modNorm v
    rw [← Real.sqrt_sq (modNorm_nonneg (D.toFun v - Km.toFun v)), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hle

private def IsModFredholm {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (S : ModHom X m m) : Prop :=
  ∃ R : ModHom X m m,
    IsModCompact ((ModHom.id X m).sub (R.comp S)) ∧
    IsModCompact ((ModHom.id X m).sub (S.comp R))

private lemma isExtFredholm_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (S : ExtAdjOp X m) : IsExtFredholm S ↔ IsModFredholm (extAdjEquiv X m S) := by
  let Sm := extAdjEquiv X m S
  refine ⟨fun ⟨R, h1, h2⟩ => ⟨extAdjEquiv X m R, ?_, ?_⟩,
    fun ⟨Rm, h1, h2⟩ => ⟨(extAdjEquiv X m).symm Rm, ?_, ?_⟩⟩
  · rw [isModCompact_iff_ext]; intro ε hε
    obtain ⟨K, hK, hb⟩ := h1 ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff]; simpa [Sm, extAdjEquiv, ModHom.sub, ModHom.id, ModHom.comp] using hd₁
  · rw [isModCompact_iff_ext]; intro ε hε
    obtain ⟨K, hK, hb⟩ := h2 ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff]; simpa [Sm, extAdjEquiv, ModHom.sub, ModHom.id, ModHom.comp] using hd₁
  · intro ε hε
    obtain ⟨K, hK, hb⟩ := (isModCompact_iff_ext _).mp h1 ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff] at hd₁; simpa [Sm, extAdjEquiv, ModHom.sub, ModHom.id, ModHom.comp] using hd₁
  · intro ε hε
    obtain ⟨K, hK, hb⟩ := (isModCompact_iff_ext _).mp h2 ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff] at hd₁; simpa [Sm, extAdjEquiv, ModHom.sub, ModHom.id, ModHom.comp] using hd₁

private def modPad0 {X : Type u} [TopologicalSpace X] [CompactSpace X] (S : ModHom X 0 0)
    (m : ℕ) : ModHom X m m where
  toFun w := ((S.toFun (w.1, Fin.elim0)).1, 0)
  adjFun u := ((S.adjFun (u.1, Fin.elim0)).1, 0)
  is_adj u w := by
    have h := S.is_adj (u.1, Fin.elim0) (w.1, Fin.elim0)
    ext x
    have hx := congrArg (· x) h
    simpa [modInner] using hx

private lemma isCompactPerturbation_iff {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {m : ℕ} (U : ExtAdjOp X m) (S : AdjOp X) :
    IsCompactPerturbationOf U S ↔
      IsModCompact ((extAdjEquiv X m U).sub (modPad0 (extAdjEquiv X 0 S) m)) := by
  rw [isModCompact_iff_ext]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨K, hK, hb⟩ := h ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff]
    refine hd₁.trans ?_
    have hw : (extEquiv X m).symm (extEquiv X m w) = w := (extEquiv X m).symm_apply_apply w
    have hw0 : ((stdEquiv X).symm (stdEquiv X w.1), Fin.elim0) = (w.1, (Fin.elim0 : Fin 0 → C(X, ℂ))) :=
      Prod.ext ((stdEquiv X).symm_apply_apply w.1) (funext fun i => Fin.elim0 i)
    change extEquiv X m (U.toFun ((extEquiv X m).symm (extEquiv X m w))) -
      ((stdEquiv X (S.toFun ((stdEquiv X).symm (stdEquiv X w.1), Fin.elim0)).1), 0) = _
    rw [hw, hw0]; rfl
  · obtain ⟨K, hK, hb⟩ := h ε hε
    refine ⟨K, hK, fun w d₁ d₂ rw rd hd₁ hd₂ hrw hrd => hb w d₁ d₂ rw rd ?_ hd₂ hrw hrd⟩
    rw [extSub_iff] at hd₁
    refine hd₁.trans ?_
    have hw : (extEquiv X m).symm (extEquiv X m w) = w := (extEquiv X m).symm_apply_apply w
    have hw0 : ((stdEquiv X).symm (stdEquiv X w.1), Fin.elim0) = (w.1, (Fin.elim0 : Fin 0 → C(X, ℂ))) :=
      Prod.ext ((stdEquiv X).symm_apply_apply w.1) (funext fun i => Fin.elim0 i)
    change _ = extEquiv X m (U.toFun ((extEquiv X m).symm (extEquiv X m w))) -
      ((stdEquiv X (S.toFun ((stdEquiv X).symm (stdEquiv X w.1), Fin.elim0)).1), 0)
    rw [hw, hw0]; rfl

private lemma isKernelModule_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) (P : FGProjMod C(X, ℂ)) :
    IsKernelModule U P ↔
      Nonempty (P.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker (extAdjEquiv X m U).toCModLin) := by
  let Um := extAdjEquiv X m U
  have hzero : ∀ w : ExtHilbertMod X m,
      ((∀ n, (U.toFun w).1.1 n = 0) ∧ ∀ i, (U.toFun w).2 i = 0) ↔
      Um.toCModLin ⟨extEquiv X m w⟩ = 0 := fun w => by
    refine ⟨fun ⟨h1, h2⟩ => congrArg CMod.mk ?_, fun h => ?_⟩
    · have h' : extEquiv X m (U.toFun w) = 0 :=
        Prod.ext (ContinuousMap.ext fun x => lp.ext (funext fun n => congrArg (· x) (h1 n)))
          (funext h2)
      change extEquiv X m (U.toFun ((extEquiv X m).symm (extEquiv X m w))) = 0
      rwa [(extEquiv X m).symm_apply_apply]
    · have h' : extEquiv X m (U.toFun ((extEquiv X m).symm (extEquiv X m w))) = 0 :=
        congrArg CMod.val h
      rw [(extEquiv X m).symm_apply_apply] at h'
      exact ⟨fun n => ContinuousMap.ext fun x => congrArg (fun p : Mod X m => (p.1 x) n) h',
        fun i => congrArg (fun p : Mod X m => p.2 i) h'⟩
  refine ⟨fun ⟨ι, hinj, hrange, hadd, hsmul⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · have hmem : ∀ p, (⟨extEquiv X m (ι p)⟩ : CMod X m) ∈ LinearMap.ker Um.toCModLin := fun p => by
      change Um.toCModLin ⟨extEquiv X m (ι p)⟩ = 0
      rw [← hzero (ι p)]
      have : ι p ∈ Set.range ι := ⟨p, rfl⟩
      rwa [hrange] at this
    refine ⟨LinearEquiv.ofBijective
      { toFun := fun p => ⟨⟨extEquiv X m (ι p)⟩, hmem p⟩
        map_add' := fun p q => Subtype.ext (congrArg CMod.mk ((extAdd_iff _ _ _).mp (hadd p q)))
        map_smul' := fun f p => Subtype.ext (congrArg CMod.mk ((extSmul_iff _ _ _).mp (hsmul f p))) }
      ⟨fun p q h => hinj ((extEquiv X m).injective (congrArg (fun z => z.1.1) h)),
       fun ⟨⟨v⟩, hv⟩ => ?_⟩⟩
    have hz : (extEquiv X m).symm v ∈ Set.range ι := by
      rw [hrange]; change _ ∧ _; rw [hzero, (extEquiv X m).apply_symm_apply]; exact hv
    obtain ⟨p, hp⟩ := hz
    exact ⟨p, Subtype.ext (congrArg CMod.mk (by rw [hp, (extEquiv X m).apply_symm_apply]))⟩
  · refine ⟨fun p => (extEquiv X m).symm (e p).1.1,
      fun p q h => e.injective (Subtype.ext (congrArg CMod.mk ((extEquiv X m).symm.injective h))),
      Set.ext fun w => ?_,
      fun p q => (extAdd_iff _ _ _).mpr (by
        simp only [Equiv.apply_symm_apply]
        exact congrArg (fun z => z.1.1) (e.map_add p q)),
      fun f p => (extSmul_iff _ _ _).mpr (by
        simp only [Equiv.apply_symm_apply]
        exact congrArg (fun z => z.1.1) (e.map_smul f p))⟩
    change (∃ p, (extEquiv X m).symm (e p).1.1 = w) ↔
      ((∀ n, (U.toFun w).1.1 n = 0) ∧ ∀ i, (U.toFun w).2 i = 0)
    rw [hzero]
    refine ⟨fun ⟨p, hp⟩ => ?_, fun hw => ?_⟩
    · rw [← hp, (extEquiv X m).apply_symm_apply]; exact (e p).2
    · refine ⟨e.symm ⟨⟨extEquiv X m w⟩, hw⟩, ?_⟩
      rw [e.apply_symm_apply]; exact (extEquiv X m).symm_apply_apply w

private lemma isCokernelModule_iff {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ExtAdjOp X m) (Q : FGProjMod C(X, ℂ)) :
    IsCokernelModule U Q ↔
      ∃ π : CMod X m →ₗ[C(X, ℂ)] Q.Carrier,
        Function.Surjective π ∧ LinearMap.ker π = LinearMap.range (extAdjEquiv X m U).toCModLin := by
  let Um := extAdjEquiv X m U
  refine ⟨fun ⟨π, hsurj, hker, hadd, hsmul⟩ => ?_, fun ⟨π, hsurj, hker⟩ => ?_⟩
  · refine ⟨{ toFun := fun u => π ((extEquiv X m).symm u.1)
              map_add' := fun u v => hadd _ _ _ ((extAdd_iff _ _ _).mpr (by simp; rfl))
              map_smul' := fun f u => hsmul _ _ _ ((extSmul_iff _ _ _).mpr (by simp; rfl)) },
      fun q => let ⟨w, hw⟩ := hsurj q; ⟨⟨extEquiv X m w⟩, by simpa using hw⟩,
      Submodule.ext fun ⟨u⟩ => ?_⟩
    change (extEquiv X m).symm u ∈ {w | π w = 0} ↔ _
    rw [hker]
    refine ⟨fun ⟨w, hw⟩ => ⟨⟨extEquiv X m w⟩, congrArg CMod.mk ?_⟩,
      fun ⟨⟨v⟩, hv⟩ => ⟨(extEquiv X m).symm v, ?_⟩⟩
    · have := congrArg (extEquiv X m) hw
      rw [(extEquiv X m).apply_symm_apply] at this
      simpa [Um, extAdjEquiv] using this
    · have hv' : Um.toFun v = u := congrArg CMod.val hv
      have : extEquiv X m (U.toFun ((extEquiv X m).symm v)) = u := hv'
      rw [← this, (extEquiv X m).symm_apply_apply]
  · refine ⟨fun w => π ⟨extEquiv X m w⟩,
      fun q => let ⟨⟨u⟩, hu⟩ := hsurj q; ⟨(extEquiv X m).symm u, by simpa using hu⟩,
      Set.ext fun w => ?_,
      fun u v w h => by
        have := congrArg (fun z => π ⟨z⟩) ((extAdd_iff _ _ _).mp h)
        exact this.trans (π.map_add ⟨extEquiv X m u⟩ ⟨extEquiv X m v⟩),
      fun u f w h => by
        have := congrArg (fun z => π ⟨z⟩) ((extSmul_iff _ _ _).mp h)
        exact this.trans (π.map_smul f ⟨extEquiv X m u⟩)⟩
    change (⟨extEquiv X m w⟩ : CMod X m) ∈ LinearMap.ker π ↔ _
    rw [hker]
    refine ⟨fun ⟨⟨v⟩, hv⟩ => ⟨(extEquiv X m).symm v, ?_⟩, fun ⟨v, hv⟩ => ⟨⟨extEquiv X m v⟩, ?_⟩⟩
    · apply (extEquiv X m).injective
      exact congrArg CMod.val hv
    · refine congrArg CMod.mk ?_
      change extEquiv X m (U.toFun ((extEquiv X m).symm (extEquiv X m v))) = extEquiv X m w
      rw [(extEquiv X m).symm_apply_apply, hv]

/-- The image of a `C(X)`-compact adjointable idempotent is finitely generated projective. -/
private lemma fgProj_of_compact_idem {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (E : ModHom X m m) (hE : ∀ v, E.toFun (E.toFun v) = E.toFun v) (hcomp : IsModCompact E) :
    ∃ P : FGProjMod C(X, ℂ),
      Nonempty (P.Carrier ≃ₗ[C(X, ℂ)] LinearMap.range E.toCModLin) := by
  obtain ⟨C, hC0, hC⟩ := E.exists_bound
  obtain ⟨K, ⟨k, a, b, hKeq⟩, hKb⟩ := hcomp (1 / (2 * (C + 1))) (by positivity)
  let A : ModHom X m m := E.comp (E.sub K)
  have hAb : ModBound A (1 / 2) := by
    refine ⟨by norm_num, fun v => ?_⟩
    have := (ModBound.comp (⟨hC0, hC⟩ : ModBound E C) hKb).2 v
    refine le_trans this (mul_le_mul_of_nonneg_right ?_ (modNorm_nonneg v))
    calc C * (1 / (2 * (C + 1))) = C / (2 * (C + 1)) := by ring
      _ ≤ (C + 1) / (2 * (C + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  obtain ⟨Z, _, hZL, hZinv⟩ := modHom_neumann A hAb (by norm_num)
  have hEA : ∀ v, E.toFun (A.toFun v) = A.toFun v := fun v => hE _
  have hfix : ∀ u : LinearMap.range E.toCModLin, E.toFun u.1.1 = u.1.1 := by
    rintro ⟨_, ⟨v⟩, rfl⟩; exact hE v
  let g : Fin k → LinearMap.range E.toCModLin := fun j =>
    ⟨⟨Z.toFun (E.toFun (a j))⟩, ⟨⟨Z.toFun (E.toFun (a j))⟩,
      congrArg CMod.mk (hZinv E hEA _ (hE (a j)))⟩⟩
  let e : ULift.{u} (Fin k) ≃ Fin k := Equiv.ulift
  let α : LinearMap.range E.toCModLin →ₗ[C(X, ℂ)] (ULift.{u} (Fin k) → C(X, ℂ)) :=
    { toFun := fun u idx => modInner (b (e idx)) u.1.1
      map_add' := fun u v => funext fun idx => modInner_add_right _ u.1.1 v.1.1
      map_smul' := fun f u => funext fun idx => modInner_smul_right f _ u.1.1 }
  let β : (ULift.{u} (Fin k) → C(X, ℂ)) →ₗ[C(X, ℂ)] LinearMap.range E.toCModLin :=
    { toFun := fun c => ∑ idx : ULift.{u} (Fin k), c idx • g (e idx)
      map_add' := fun c₁ c₂ => by
        change (∑ idx, (c₁ idx + c₂ idx) • _) = _; simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f c => by
        change (∑ idx, (f * c idx) • _) = f • ∑ idx, c idx • _
        simp_rw [mul_smul, Finset.smul_sum] }
  have hsum_val : ∀ (s : Finset (Fin k)) (φ : Fin k → Mod X m),
      Z.toFun (E.toFun (∑ j ∈ s, φ j)) = ∑ j ∈ s, Z.toFun (E.toFun (φ j)) := by
    intro s φ; classical
    refine Finset.induction_on s (by simp [E.map_zero, Z.map_zero]) fun j s hjs ih => ?_
    rw [Finset.sum_insert hjs, E.map_add, Z.map_add, ih, Finset.sum_insert hjs]
  have hsum_sub : ∀ (s : Finset (ULift.{u} (Fin k))) (φ : ULift.{u} (Fin k) → LinearMap.range E.toCModLin),
      (∑ idx ∈ s, φ idx).1.1 = ∑ idx ∈ s, (φ idx).1.1 := by
    intro s φ; classical
    refine Finset.induction_on s rfl fun idx s hxs ih => ?_
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]; exact congrArg (_ + ·) ih
  have hβα : ∀ u : LinearMap.range E.toCModLin, β (α u) = u := fun u => by
    apply Subtype.ext; apply congrArg CMod.mk
    have h1 : ((ModHom.id X m).sub A).toFun u.1.1 = E.toFun (K.toFun u.1.1) := by
      change u.1.1 - E.toFun (E.toFun u.1.1 - K.toFun u.1.1) = E.toFun (K.toFun u.1.1)
      rw [E.map_sub, hfix u, hfix u]; abel
    have h2 : u.1.1 = Z.toFun (E.toFun (K.toFun u.1.1)) := by
      rw [← h1]; exact (hZL u.1.1).symm
    have h3 : Z.toFun (E.toFun (K.toFun u.1.1)) =
        ∑ j : Fin k, modSmul (modInner (b j) u.1.1) (g j).1.1 := by
      rw [hKeq u.1.1]
      change Z.toFun (E.toFun (∑ j : Fin k, modSmul (modInner (b j) u.1.1) (a j))) = _
      rw [hsum_val]
      exact Finset.sum_congr rfl fun j _ => by rw [E.map_smul, Z.map_smul]
    change (∑ idx : ULift.{u} (Fin k), α u idx • g (e idx)).1.1 = u.1.1
    rw [hsum_sub]
    have h4 : (∑ idx : ULift.{u} (Fin k), modSmul (modInner (b (e idx)) u.1.1) (g (e idx)).1.1) =
        ∑ j : Fin k, modSmul (modInner (b j) u.1.1) (g j).1.1 :=
      Equiv.sum_comp e fun j => modSmul (modInner (b j) u.1.1) (g j).1.1
    exact h4.trans (h3.symm.trans h2.symm)
  exact ⟨fgProjOfSplit (LinearMap.range E.toCModLin) k α β hβα, ⟨LinearEquiv.refl _ _⟩⟩

private lemma ker_eq_range_idem {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (U : ModHom X m₁ m₂) (R : ModHom X m₂ m₁)
    (hURU : ∀ v, U.toFun (R.toFun (U.toFun v)) = U.toFun v) :
    LinearMap.ker U.toCModLin = LinearMap.range ((ModHom.id X m₁).sub (R.comp U)).toCModLin := by
  ext ⟨v⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hv => ⟨⟨v⟩, congrArg CMod.mk ?_⟩, fun ⟨⟨w⟩, hw⟩ => congrArg CMod.mk ?_⟩
  · have hv' : U.toFun v = 0 := congrArg CMod.val hv
    change v - R.toFun (U.toFun v) = v
    rw [hv', R.map_zero, sub_zero]
  · have hw' : w - R.toFun (U.toFun w) = v := congrArg CMod.val hw
    rw [← hw', U.map_sub, hURU w, sub_self]

/-- Exel Lemma 3.8: every `C(X)`-Fredholm operator on `ℋ_{C(X)}` admits an Exel regularization. -/
private lemma exel_reg_exists {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (S : ExelFredholmOp X) : Nonempty (ExelRegularization S.1) := by
  let Sm : ModHom X 0 0 := extAdjEquiv X 0 S.1
  obtain ⟨Vm, hVS, hSV⟩ := (isExtFredholm_iff S.1).mp S.2
  obtain ⟨Lm, ⟨m, y, z, hLeq⟩, hLb⟩ := hSV (1 / 2) (by norm_num)
  let A : ModHom X 0 0 := ((ModHom.id X 0).sub (Sm.comp Vm)).sub Lm
  obtain ⟨Z, hZR, hZL, _⟩ := modHom_neumann A hLb (by norm_num)
  -- Note `(1 - A) = Sm.comp Vm + Lm`
  have hW : ∀ u, Sm.toFun (Vm.toFun u) + Lm.toFun u = ((ModHom.id X 0).sub A).toFun u := fun u => by
    change Sm.toFun (Vm.toFun u) + Lm.toFun u = u - ((u - Sm.toFun (Vm.toFun u)) - Lm.toFun u)
    abel
  let Um : ModHom X m m :=
    { toFun := fun w =>
        ((Sm.toFun (w.1, Fin.elim0)).1 + ∑ j : Fin m, (modSmul (w.2 j) (y j)).1, 0)
      adjFun := fun u =>
        ((Sm.adjFun (u.1, Fin.elim0)).1, fun j => modInner (y j) (u.1, Fin.elim0))
      is_adj := fun u w => by
        have hS := Sm.is_adj (u.1, Fin.elim0) (w.1, Fin.elim0)
        have hlin : modInner (u.1, Fin.elim0)
            (Sm.toFun (w.1, Fin.elim0) + ∑ j : Fin m, modSmul (w.2 j) (y j)) =
            modInner (Sm.adjFun (u.1, Fin.elim0)) (w.1, Fin.elim0) +
            ∑ j : Fin m, w.2 j * modInner (u.1, Fin.elim0) (y j) := by
          rw [modInner_add_right, hS]; congr 1
          have hs : ∀ (s : Finset (Fin m)),
              modInner (u.1, Fin.elim0) (∑ j ∈ s, modSmul (w.2 j) (y j)) =
              ∑ j ∈ s, w.2 j * modInner (u.1, Fin.elim0) (y j) := by
            intro s; classical
            refine Finset.induction_on s (by simp [modInner_zero_right]) fun j s hjs ih => ?_
            rw [Finset.sum_insert hjs, modInner_add_right, modInner_smul_right, ih,
              Finset.sum_insert hjs]
          exact hs Finset.univ
        ext x
        have hx := congrArg (· x) hlin
        simp only [modInner, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.coe_sum,
          Finset.sum_apply, ContinuousMap.mul_apply, Prod.fst_add, Prod.fst_sum,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hx ⊢
        change @inner ℂ Hilb _ (u.1 x) _ + ∑ i : Fin m, star (u.2 i x) * 0 = _
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        refine hx.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcj := congrArg (· x) (modInner_conj_symm (y j) (u.1, Fin.elim0))
        simp only [modInner, ContinuousMap.star_apply, ContinuousMap.coe_mk,
          Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hcj
        rw [← hcj, mul_comm] }
  let Rm : ModHom X m m :=
    { toFun := fun u =>
        let q := Z.toFun (u.1, Fin.elim0)
        ((Vm.toFun q).1, fun j => modInner (z j) q)
      adjFun := fun w =>
        ((Z.adjFun (Vm.adjFun (w.1, Fin.elim0) +
          ∑ j : Fin m, modSmul (w.2 j) (z j))).1, 0)
      is_adj := fun w u => by
        set q := Z.toFun (u.1, Fin.elim0)
        have h1 : modInner (Vm.adjFun (w.1, Fin.elim0) + ∑ j : Fin m, modSmul (w.2 j) (z j)) q =
            modInner (w.1, Fin.elim0) (Vm.toFun q) +
            ∑ j : Fin m, star (w.2 j) * modInner (z j) q := by
          rw [modInner_add_left, ← Vm.is_adj]; congr 1
          have hs : ∀ (s : Finset (Fin m)),
              modInner (∑ j ∈ s, modSmul (w.2 j) (z j)) q =
              ∑ j ∈ s, star (w.2 j) * modInner (z j) q := by
            intro s; classical
            refine Finset.induction_on s (by simp [modInner_zero_left]) fun j s hjs ih => ?_
            rw [Finset.sum_insert hjs, modInner_add_left, modInner_smul_left, ih,
              Finset.sum_insert hjs]
          exact hs Finset.univ
        have h2 : modInner (Z.adjFun (Vm.adjFun (w.1, Fin.elim0) +
            ∑ j : Fin m, modSmul (w.2 j) (z j))) (u.1, Fin.elim0) =
            modInner (Vm.adjFun (w.1, Fin.elim0) + ∑ j : Fin m, modSmul (w.2 j) (z j)) q :=
          (Z.is_adj _ _).symm
        ext x
        have hx := congrArg (· x) (h1.symm.trans h2.symm)
        simpa [modInner, q] using hx }
  have hUR : ∀ u : Mod X m, Um.toFun (Rm.toFun u) = (u.1, 0) := fun u => by
    set q := Z.toFun (u.1, Fin.elim0)
    have h0 : (Sm.toFun (Vm.toFun q) + Lm.toFun q).1 = u.1 := by
      have h1 : Sm.toFun (Vm.toFun q) + Lm.toFun q = (u.1, Fin.elim0) :=
        (hW q).trans (hZR (u.1, Fin.elim0))
      exact congrArg Prod.fst h1
    have hvm : ((Vm.toFun q).1, Fin.elim0) = Vm.toFun q :=
      Prod.ext rfl (funext fun i => Fin.elim0 i)
    refine Prod.ext ?_ rfl
    change (Sm.toFun ((Vm.toFun q).1, Fin.elim0)).1 +
      ∑ j : Fin m, (modSmul (modInner (z j) q) (y j)).1 = u.1
    have hL1 : (∑ j : Fin m, modSmul (modInner (z j) q) (y j)).1 = (Lm.toFun q).1 :=
      congrArg Prod.fst (hLeq q).symm
    rw [hvm, ← Prod.fst_sum, hL1]; exact h0
  have hURU : ∀ w, Um.toFun (Rm.toFun (Um.toFun w)) = Um.toFun w := fun w => by
    rw [hUR (Um.toFun w)]
  have hRUR : ∀ u, Rm.toFun (Um.toFun (Rm.toFun u)) = Rm.toFun u := fun u => by
    rw [hUR u]
  have hpert : IsModFinRank (Um.sub (modPad0 Sm m)) := by
    refine ⟨m, fun j => ((y j).1, 0), fun j => modBasis j, fun w => ?_⟩
    refine Prod.ext ?_ ?_
    · change ((Sm.toFun (w.1, Fin.elim0)).1 + ∑ j : Fin m, (modSmul (w.2 j) (y j)).1) -
        (Sm.toFun (w.1, Fin.elim0)).1 =
        (∑ j : Fin m, modSmul (modInner (modBasis j) w) ((y j).1, (0 : Fin m → C(X, ℂ)))).1
      rw [add_sub_cancel_left, Prod.fst_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [modInner_modBasis]; rfl
    · funext i; simp [ModHom.sub, Um, modPad0, modFinSum, Prod.snd_sum, modSmul]
  have h1UR : IsModFinRank ((ModHom.id X m).sub (Um.comp Rm)) := by
    refine ⟨m, fun j => modBasis j, fun j => modBasis j, fun u => ?_⟩
    change u - Um.toFun (Rm.toFun u) = ∑ j : Fin m, modSmul (modInner (modBasis j) u) (modBasis j)
    simp_rw [modInner_modBasis]
    rw [hUR u, sum_modSmul_modBasis]
    exact Prod.ext (sub_self u.1) (sub_zero u.2)
  have h1RU : IsModCompact ((ModHom.id X m).sub (Rm.comp Um)) := by
    -- Lift `D₀ := 1 - Vm Z Sm = (1 - Vm Sm) - Vm Z A Sm` (compact on `Mod X 0`) to `Mod X m`
    let D₀ : ModHom X 0 0 := (ModHom.id X 0).sub ((Vm.comp Z).comp Sm)
    have hD₀_eq : ∀ q : Mod X 0, D₀.toFun q =
        (((ModHom.id X 0).sub (Vm.comp Sm)).sub
          (((Vm.comp Z).comp A).comp Sm)).toFun q := fun q => by
      have hZA : Z.toFun (A.toFun (Sm.toFun q)) = Z.toFun (Sm.toFun q) - Sm.toFun q := by
        have h := hZL (Sm.toFun q)
        change Z.toFun (Sm.toFun q - A.toFun (Sm.toFun q)) = Sm.toFun q at h
        rw [Z.map_sub] at h; exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h).symm
      change q - Vm.toFun (Z.toFun (Sm.toFun q)) =
        (q - Vm.toFun (Sm.toFun q)) - Vm.toFun (Z.toFun (A.toFun (Sm.toFun q)))
      rw [hZA, Vm.map_sub]; abel
    have hA_comp : IsModCompact A := hSV.sub (IsModFinRank.isCompact ⟨m, y, z, hLeq⟩)
    have hD₀ : IsModCompact D₀ := by
      have h1 : IsModCompact (((ModHom.id X 0).sub (Vm.comp Sm)).sub
          (((Vm.comp Z).comp A).comp Sm)) :=
        hVS.sub (((hA_comp.comp_left (Vm.comp Z)).comp_right Sm))
      intro ε hε
      obtain ⟨K, hK, hKb⟩ := h1 ε hε
      exact ⟨K, hK, hKb.1, fun q => by
        change modNorm (D₀.toFun q - K.toFun q) ≤ _; rw [hD₀_eq q]; exact hKb.2 q⟩
    have hpadD₀ : IsModCompact (modPad0 D₀ m) := by
      intro ε hε
      obtain ⟨K, ⟨k, a, b, hKeq⟩, _, hKb⟩ := hD₀ ε hε
      refine ⟨modFinSum (fun j => ((a j).1, 0)) (fun j => ((b j).1, 0)),
        ⟨k, _, _, fun _ => rfl⟩, hε.le, fun w => ?_⟩
      have hfst : ((modPad0 D₀ m).toFun w -
          (modFinSum (fun j => ((a j).1, (0 : Fin m → C(X, ℂ))))
            (fun j => ((b j).1, (0 : Fin m → C(X, ℂ))))).toFun w) =
          ((D₀.toFun (w.1, Fin.elim0) - K.toFun (w.1, Fin.elim0)).1, 0) := by
        refine Prod.ext ?_ (funext fun i => by simp [modPad0, modFinSum, Prod.snd_sum, modSmul])
        have hmi : ∀ j, modInner ((b j).1, (0 : Fin m → C(X, ℂ))) w =
            modInner (b j) (w.1, Fin.elim0) := fun j => by
          ext x; simp [modInner]
        have hkf : (∑ j : Fin k, modSmul
            (modInner ((b j).1, (0 : Fin m → C(X, ℂ))) w)
            ((a j).1, (0 : Fin m → C(X, ℂ)))).1 = (K.toFun (w.1, Fin.elim0)).1 := by
          rw [hKeq (w.1, Fin.elim0), modFinSum, Prod.fst_sum, Prod.fst_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hmi j]; rfl
        exact congrArg ((D₀.toFun (w.1, Fin.elim0)).1 - ·) hkf
      have hnorm1 : ∀ q : Mod X 0, modNorm (q.1, (0 : Fin m → C(X, ℂ))) = modNorm q := fun q => by
        have : modInner (q.1, (0 : Fin m → C(X, ℂ))) (q.1, 0) = modInner q q := by
          ext x; simp [modInner]
        simp [modNorm, this]
      have hnorm2 : modNorm (w.1, Fin.elim0) ≤ modNorm w := by
        refine (modNorm_le_iff _ (modNorm_nonneg w)).mpr fun x => ?_
        simpa using le_trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg ‖w.2 i x‖))
          (modInner_pt_le_sq w x)
      change modNorm ((modPad0 D₀ m).toFun w - _) ≤ ε * modNorm w
      rw [hfst, hnorm1]
      exact le_trans (hKb (w.1, Fin.elim0))
        (mul_le_mul_of_nonneg_left hnorm2 hε.le)
    -- Remaining difference `(1 - Rm Um) - modPad0 D₀ m` is explicitly finite-rank (`3m` terms)
    let rem : ModHom X m m := ((ModHom.id X m).sub (Rm.comp Um)).sub (modPad0 D₀ m)
    have hrem : IsModFinRank rem := by
      let a₁ : Fin m → Mod X m := fun j => (-(Vm.toFun (Z.toFun (y j))).1, 0)
      let b₁ : Fin m → Mod X m := fun j => modBasis j
      let a₂ : Fin m → Mod X m := fun j => modBasis j
      let b₂ : Fin m → Mod X m := fun j => modBasis j
      let a₃ : Fin m → Mod X m := fun j => -modBasis j
      let b₃ : Fin m → Mod X m := fun j => Um.adjFun ((Z.adjFun (z j)).1, 0)
      have hK₁ : IsModFinRank (modFinSum a₁ b₁) := ⟨m, a₁, b₁, fun _ => rfl⟩
      have hK₂ : IsModFinRank (modFinSum a₂ b₂) := ⟨m, a₂, b₂, fun _ => rfl⟩
      have hK₃ : IsModFinRank (modFinSum a₃ b₃) := ⟨m, a₃, b₃, fun _ => rfl⟩
      obtain ⟨k, a, b, hab⟩ := (hK₁.add hK₂).add hK₃
      refine ⟨k, a, b, fun w => ?_⟩
      rw [← hab w]
      have hUw : ((Um.toFun w).1, Fin.elim0) =
          Sm.toFun (w.1, Fin.elim0) + ∑ j : Fin m, modSmul (w.2 j) (y j) := by
        refine Prod.ext ?_ (funext fun i => Fin.elim0 i)
        simp [Um, Prod.fst_sum]
      have hZsum : ∀ (s : Finset (Fin m)),
          Vm.toFun (Z.toFun (∑ j ∈ s, modSmul (w.2 j) (y j))) =
          ∑ j ∈ s, modSmul (w.2 j) (Vm.toFun (Z.toFun (y j))) := by
        intro s; classical
        refine Finset.induction_on s (by simp [Z.map_zero, Vm.map_zero]) fun j s hjs ih => ?_
        rw [Finset.sum_insert hjs, Z.map_add, Vm.map_add, Z.map_smul, Vm.map_smul, ih,
          Finset.sum_insert hjs]
      have hb₃ : ∀ j, modInner (b₃ j) w = modInner (z j) (Z.toFun ((Um.toFun w).1, Fin.elim0)) := by
        intro j
        rw [← Um.is_adj]
        have hzz : modInner ((Z.adjFun (z j)).1, (0 : Fin m → C(X, ℂ))) (Um.toFun w) =
            modInner (Z.adjFun (z j)) ((Um.toFun w).1, Fin.elim0) := by
          ext x; simp [modInner]
        exact hzz.trans (Z.is_adj (z j) _).symm
      refine Prod.ext ?_ ?_
      · change (w.1 - (Vm.toFun (Z.toFun ((Um.toFun w).1, Fin.elim0))).1) -
            (w.1 - (Vm.toFun (Z.toFun (Sm.toFun (w.1, Fin.elim0)))).1) =
          ((modFinSum a₁ b₁).toFun w).1 + ((modFinSum a₂ b₂).toFun w).1 +
          ((modFinSum a₃ b₃).toFun w).1
        rw [hUw, Z.map_add, Vm.map_add, hZsum]
        have h20 : ((modFinSum a₂ b₂).toFun w).1 = 0 := by
          ext x; simp [modFinSum, a₂, modBasis, Prod.fst_sum, modSmul]
        have h30 : ((modFinSum a₃ b₃).toFun w).1 = 0 := by
          ext x; simp [modFinSum, a₃, modBasis, Prod.fst_sum, modSmul]
        rw [h20, h30, add_zero, add_zero]
        have h1eq : ((modFinSum a₁ b₁).toFun w).1 =
            -(∑ j : Fin m, modSmul (w.2 j) (Vm.toFun (Z.toFun (y j)))).1 := by
          simp only [modFinSum, a₁, b₁, modInner_modBasis, Prod.fst_sum, modSmul]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => ContinuousMap.ext fun x => smul_neg _ _
        rw [h1eq, Prod.fst_add]; abel
      · change (w.2 - fun j => modInner (z j) (Z.toFun ((Um.toFun w).1, Fin.elim0))) - 0 =
          ((modFinSum a₁ b₁).toFun w).2 + ((modFinSum a₂ b₂).toFun w).2 +
          ((modFinSum a₃ b₃).toFun w).2
        have h10 : ((modFinSum a₁ b₁).toFun w).2 = 0 := by
          funext i; simp [modFinSum, a₁, Prod.snd_sum, modSmul]
        have h2eq : ((modFinSum a₂ b₂).toFun w).2 = w.2 := by
          simp only [modFinSum, a₂, b₂, modInner_modBasis, sum_modSmul_modBasis]
        have h3eq : ((modFinSum a₃ b₃).toFun w).2 =
            -(fun j => modInner (z j) (Z.toFun ((Um.toFun w).1, Fin.elim0))) := by
          have : (modFinSum a₃ b₃).toFun w =
              -(∑ j : Fin m, modSmul (modInner (b₃ j) w) (modBasis j)) := by
            simp only [modFinSum, a₃, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ =>
              Prod.ext (ContinuousMap.ext fun x => smul_neg _ _)
                (funext fun i => mul_neg _ _)
          rw [this]; simp_rw [hb₃, sum_modSmul_modBasis]; rfl
        rw [h10, zero_add, h2eq, h3eq, sub_zero, sub_eq_add_neg]
    have hsum : IsModCompact ((modPad0 D₀ m).add rem) := hpadD₀.add hrem.isCompact
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := hsum ε hε
    refine ⟨K, hK, hKb.1, fun w => ?_⟩
    have : ((modPad0 D₀ m).add rem).toFun w = ((ModHom.id X m).sub (Rm.comp Um)).toFun w :=
      add_sub_cancel _ _
    change modNorm (((ModHom.id X m).sub (Rm.comp Um)).toFun w - K.toFun w) ≤ _
    rw [← this]; exact hKb.2 w
  let E : ModHom X m m := (ModHom.id X m).sub (Rm.comp Um)
  have hEidem : ∀ w, E.toFun (E.toFun w) = E.toFun w := fun w => by
    change (w - Rm.toFun (Um.toFun w)) - Rm.toFun (Um.toFun (w - Rm.toFun (Um.toFun w))) =
      w - Rm.toFun (Um.toFun w)
    rw [Um.map_sub, hURU w, sub_self, Rm.map_zero, sub_zero]
  obtain ⟨P, ⟨eP⟩⟩ := fgProj_of_compact_idem E hEidem h1RU
  let Uext : ExtAdjOp X m := (extAdjEquiv X m).symm Um
  have hUeq : extAdjEquiv X m Uext = Um := (extAdjEquiv X m).apply_symm_apply Um
  let Q : FGProjMod C(X, ℂ) := freeFGProj C(X, ℂ) m
  have hker : IsKernelModule Uext P := by
    rw [isKernelModule_iff, hUeq]
    exact ⟨eP.trans (LinearEquiv.ofEq _ _ (ker_eq_range_idem Um Rm hURU).symm)⟩
  have hcok : IsCokernelModule Uext Q := by
    rw [isCokernelModule_iff, hUeq]
    let π : CMod X m →ₗ[C(X, ℂ)] (ULift.{u} (Fin m) → C(X, ℂ)) :=
      { toFun := fun u idx => u.1.2 idx.down
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨π, fun c => ⟨⟨(0, fun j => c (ULift.up j))⟩, rfl⟩, Submodule.ext fun ⟨u⟩ => ?_⟩
    simp only [LinearMap.mem_range]
    refine ⟨fun hu => ⟨⟨Rm.toFun u⟩, congrArg CMod.mk ?_⟩, fun ⟨⟨w⟩, hw⟩ => ?_⟩
    · rw [hUR u]; exact Prod.ext rfl (funext fun j => (congrFun hu (ULift.up j)).symm)
    · funext idx
      have := congrArg (fun z : CMod X m => z.1.2 idx.down) hw
      exact this.symm
  refine ⟨{ m := m
            regOp := Uext
            isFredholm := by rw [isExtFredholm_iff, hUeq]; exact ⟨Rm, h1RU, h1UR.isCompact⟩
            isRegular := ⟨(extAdjEquiv X m).symm Rm,
              fun w => by
                apply (extEquiv X m).injective
                simp only [Uext, extAdjEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
                exact hURU _,
              fun w => by
                apply (extEquiv X m).injective
                simp only [Uext, extAdjEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
                exact hRUR _⟩
            isPerturbation := by
              rw [isCompactPerturbation_iff, hUeq]; exact hpert.isCompact
            kerMod := P
            isKernel := hker
            cokerMod := Q
            isCokernel := hcok }⟩

/-- Exel Proposition 3.11 (step 1): two right-invertible operators differing by a compact operator
have the same kernel class in `K₀(C(X))`. -/
private lemma rightInv_ker_eq {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (S₁ S₂ : ModHom X m₁ m₂) (R₁ R₂ : ModHom X m₂ m₁)
    (hR₁ : ∀ y, S₁.toFun (R₁.toFun y) = y)
    (hR₂ : ∀ y, S₂.toFun (R₂.toFun y) = y)
    (hdiff : IsModCompact (S₂.sub S₁))
    {P₁ P₂ : FGProjMod C(X, ℂ)}
    (e₁ : P₁.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker S₁.toCModLin)
    (e₂ : P₂.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker S₂.toCModLin) :
    projClass P₁ = projClass P₂ := by
  have hc : IsModCompact ((S₁.sub S₂).comp R₁) := by
    obtain ⟨K, hK, hKb⟩ := (hdiff.comp_right R₁) 1 one_pos
    intro ε hε
    obtain ⟨L, hL, hLb⟩ := (hdiff.comp_right R₁) ε hε
    obtain ⟨r, a, b, hLeq⟩ := hL
    refine ⟨modFinSum (fun j => -a j) b, ⟨r, _, _, fun _ => rfl⟩, hLb.1, fun v => ?_⟩
    have heq : ((S₁.sub S₂).comp R₁).toFun v - (modFinSum (fun j => -a j) b).toFun v =
        -(((S₂.sub S₁).comp R₁).toFun v - L.toFun v) := by
      have hneg : (modFinSum (fun j => -a j) b).toFun v = -L.toFun v := by
        rw [hLeq v]; simp only [modFinSum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ =>
          Prod.ext (ContinuousMap.ext fun x => smul_neg _ _) (funext fun i => mul_neg _ _)
      change (S₁.toFun (R₁.toFun v) - S₂.toFun (R₁.toFun v)) - _ =
        -((S₂.toFun (R₁.toFun v) - S₁.toFun (R₁.toFun v)) - L.toFun v)
      rw [hneg]; abel
    change modNorm (((S₁.sub S₂).comp R₁).toFun v - _) ≤ _
    rw [heq, modNorm_neg]; exact hLb.2 v
  obtain ⟨L, ⟨r, y, z, hLeq⟩, hLb⟩ := hc (1 / 2) (by norm_num)
  let A : ModHom X m₂ m₂ := ((S₁.sub S₂).comp R₁).sub L
  obtain ⟨Z, hZR, hZL, _⟩ := modHom_neumann A hLb (by norm_num)
  -- `W := 1 - A` satisfies `W η = S₂ (R₁ η) + L η`
  let W : ModHom X m₂ m₂ := (ModHom.id X m₂).sub A
  have hW : ∀ η, W.toFun η = S₂.toFun (R₁.toFun η) + L.toFun η := fun η => by
    change η - ((S₁.toFun (R₁.toFun η) - S₂.toFun (R₁.toFun η)) - L.toFun η) = _
    rw [hR₁ η]; abel
  let Fr := ULift.{u} (Fin r) → C(X, ℂ)
  let sumY : Fr →ₗ[C(X, ℂ)] CMod X m₂ :=
    { toFun := fun a => ∑ idx : ULift.{u} (Fin r), a idx • (⟨y idx.down⟩ : CMod X m₂)
      map_add' := fun a₁ a₂ => by
        change (∑ idx, (a₁ idx + a₂ idx) • _) = _; simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f a => by
        change (∑ idx, (f * a idx) • _) = f • ∑ idx, a idx • _
        simp_rw [mul_smul, Finset.smul_sum] }
  let Ψ : (CMod X m₁ × Fr) →ₗ[C(X, ℂ)] CMod X m₂ :=
    { toFun := fun p => S₂.toCModLin p.1 + sumY p.2
      map_add' := fun p q => by
        change S₂.toCModLin (p.1 + q.1) + sumY (p.2 + q.2) = _
        rw [map_add, map_add]; abel
      map_smul' := fun f p => by
        change S₂.toCModLin (f • p.1) + sumY (f • p.2) =
          f • (S₂.toCModLin p.1 + sumY p.2)
        rw [map_smul, map_smul, smul_add] }
  let τ : CMod X m₂ →ₗ[C(X, ℂ)] (CMod X m₁ × Fr) :=
    { toFun := fun η => (R₁.toCModLin η, fun idx => modInner (z idx.down) η.1)
      map_add' := fun η₁ η₂ => Prod.ext (map_add _ _ _)
        (funext fun idx => modInner_add_right _ _ _)
      map_smul' := fun f η => Prod.ext (map_smul _ _ _)
        (funext fun idx => modInner_smul_right f _ _) }
  have hsumY_tau : ∀ η : CMod X m₂, (sumY (τ η).2).1 = L.toFun η.1 := fun η => by
    have hsv : ∀ (s : Finset (ULift.{u} (Fin r))) (φ : ULift.{u} (Fin r) → CMod X m₂),
        (∑ idx ∈ s, φ idx).1 = ∑ idx ∈ s, (φ idx).1 := by
      intro s φ; classical
      refine Finset.induction_on s rfl fun idx s hxs ih => ?_
      rw [Finset.sum_insert hxs, Finset.sum_insert hxs]; exact congrArg (_ + ·) ih
    change (∑ idx : ULift.{u} (Fin r), (modInner (z idx.down) η.1) • (⟨y idx.down⟩ : CMod X m₂)).1 = _
    rw [hsv, hLeq η.1]
    exact Equiv.sum_comp (Equiv.ulift (α := Fin r)) fun j => modSmul (modInner (z j) η.1) (y j)
  have hΨτ : ∀ η : CMod X m₂, Ψ (τ η) = W.toCModLin η := fun η =>
    congrArg CMod.mk <| by
      change S₂.toFun (R₁.toFun η.1) + (sumY (τ η).2).1 = W.toFun η.1
      rw [hsumY_tau, hW]
  have hS₁τ : ∀ η : CMod X m₂, S₁.toCModLin (τ η).1 = η :=
    fun η => congrArg CMod.mk (hR₁ η.1)
  -- Equivalence 1: `ker S₂ × Fr ≃ₗ ker Ψ`
  let eq₂ : (LinearMap.ker S₂.toCModLin × Fr) ≃ₗ[C(X, ℂ)] LinearMap.ker Ψ :=
    { toFun := fun p => ⟨(p.1.1 - R₂.toCModLin (sumY p.2), p.2), by
        change S₂.toCModLin (p.1.1 - R₂.toCModLin (sumY p.2)) + sumY p.2 = 0
        rw [map_sub, p.1.2, show S₂.toCModLin (R₂.toCModLin (sumY p.2)) = sumY p.2 from
          congrArg CMod.mk (hR₂ _)]
        abel⟩
      invFun := fun q => (⟨q.1.1 + R₂.toCModLin (sumY q.1.2), by
        change S₂.toCModLin (q.1.1 + R₂.toCModLin (sumY q.1.2)) = 0
        rw [map_add, show S₂.toCModLin (R₂.toCModLin (sumY q.1.2)) = sumY q.1.2 from
          congrArg CMod.mk (hR₂ _)]
        exact q.2⟩, q.1.2)
      left_inv := fun p => Prod.ext (Subtype.ext (by simp)) rfl
      right_inv := fun q => Subtype.ext (Prod.ext (by simp) rfl)
      map_add' := fun p₁ p₂ => Subtype.ext (Prod.ext (by simp [map_add]; abel) rfl)
      map_smul' := fun f p => Subtype.ext (Prod.ext (by simp [map_smul, smul_sub]) rfl) }
  -- Equivalence 2: `ker S₁ × Fr ≃ₗ ker Ψ`
  let eq₁ : (LinearMap.ker S₁.toCModLin × Fr) ≃ₗ[C(X, ℂ)] LinearMap.ker Ψ :=
    { toFun := fun p =>
        let q : CMod X m₁ × Fr := (p.1.1, p.2)
        ⟨q - τ (Z.toCModLin (Ψ q)), by
          change Ψ (q - τ (Z.toCModLin (Ψ q))) = 0
          rw [map_sub, hΨτ, show W.toCModLin (Z.toCModLin (Ψ q)) = Ψ q from
            congrArg CMod.mk (hZR _), sub_self]⟩
      invFun := fun q =>
        let r' := q.1 - τ (S₁.toCModLin q.1.1)
        (⟨r'.1, by
          change S₁.toCModLin (q.1.1 - (τ (S₁.toCModLin q.1.1)).1) = 0
          rw [map_sub, hS₁τ, sub_self]⟩, r'.2)
      left_inv := fun p => by
        let q : CMod X m₁ × Fr := (p.1.1, p.2)
        have hS : S₁.toCModLin (q - τ (Z.toCModLin (Ψ q))).1 = -Z.toCModLin (Ψ q) := by
          change S₁.toCModLin (p.1.1 - (τ (Z.toCModLin (Ψ q))).1) = _
          rw [map_sub, p.1.2, hS₁τ, zero_sub]
        have htot : (q - τ (Z.toCModLin (Ψ q))) -
            τ (S₁.toCModLin (q - τ (Z.toCModLin (Ψ q))).1) = q := by
          rw [hS, map_neg]; abel
        have h2 : ((q - τ (Z.toCModLin (Ψ q))) -
            τ (S₁.toCModLin (q - τ (Z.toCModLin (Ψ q))).1)).2 = p.2 :=
          congrArg Prod.snd htot
        exact Prod.ext (Subtype.ext (congrArg Prod.fst htot)) h2
      right_inv := fun q => Subtype.ext <| by
        let r' := q.1 - τ (S₁.toCModLin q.1.1)
        have hΨr : Ψ r' = -W.toCModLin (S₁.toCModLin q.1.1) := by
          change Ψ (q.1 - τ (S₁.toCModLin q.1.1)) = _
          rw [map_sub, q.2, hΨτ, zero_sub]
        have hZr : Z.toCModLin (Ψ r') = -S₁.toCModLin q.1.1 := by
          rw [hΨr, map_neg]; exact congrArg Neg.neg (congrArg CMod.mk (hZL _))
        change r' - τ (Z.toCModLin (Ψ r')) = q.1
        rw [hZr, map_neg]; dsimp only [r']; abel
      map_add' := fun p₁ p₂ => Subtype.ext <| by
        let q₁ : CMod X m₁ × Fr := (p₁.1.1, p₁.2)
        let q₂ : CMod X m₁ × Fr := (p₂.1.1, p₂.2)
        change (q₁ + q₂) - τ (Z.toCModLin (Ψ (q₁ + q₂))) =
          (q₁ - τ (Z.toCModLin (Ψ q₁))) + (q₂ - τ (Z.toCModLin (Ψ q₂)))
        rw [map_add, map_add, map_add]; abel
      map_smul' := fun f p => Subtype.ext <| by
        let q : CMod X m₁ × Fr := (p.1.1, p.2)
        change f • q - τ (Z.toCModLin (Ψ (f • q))) = f • (q - τ (Z.toCModLin (Ψ q)))
        rw [map_smul, map_smul, map_smul, smul_sub] }
  exact projClass_eq_of_stable (S := freeFGProj C(X, ℂ) r)
    (((e₁.prodCongr (LinearEquiv.refl C(X, ℂ) Fr)).trans eq₁).trans
      ((e₂.prodCongr (LinearEquiv.refl C(X, ℂ) Fr)).trans eq₂).symm)

private def modPadRight {X : Type u} [TopologicalSpace X] [CompactSpace X] {m₁ m₂ : ℕ}
    (U : ModHom X m₁ m₂) (s : ℕ) : ModHom X (m₁ + s) m₂ where
  toFun w := U.toFun (w.1, fun i => w.2 (Fin.castAdd s i))
  adjFun u :=
    let q := U.adjFun u
    (q.1, Fin.addCases q.2 (fun _ => 0))
  is_adj u w := by
    rw [U.is_adj]; ext x
    simp [modInner, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Exel Proposition 3.11 (step 2): turn a regular Fredholm operator into a right-invertible
finite-rank extension preserving the `K₀` index. -/
private lemma reg_to_rightInv {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ModHom X m m) (hfred : IsModFredholm U)
    (R : ModHom X m m) (hURU : ∀ v, U.toFun (R.toFun (U.toFun v)) = U.toFun v)
    {P Q : FGProjMod C(X, ℂ)}
    (eP : P.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker U.toCModLin)
    (π : CMod X m →ₗ[C(X, ℂ)] Q.Carrier) (hπ_surj : Function.Surjective π)
    (hπ_ker : LinearMap.ker π = LinearMap.range U.toCModLin) :
    ∃ (s : ℕ) (Ut : ModHom X (m + s) m) (Vt : ModHom X m (m + s)) (Pt : FGProjMod C(X, ℂ))
      (_ : Pt.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker Ut.toCModLin),
      (∀ y, Ut.toFun (Vt.toFun y) = y) ∧
      IsModFinRank (Ut.sub (modPadRight U s)) ∧
      projClass P - projClass Q = projClass Pt - projClass (freeFGProj C(X, ℂ) s) := by
  obtain ⟨V, hVU, hUV⟩ := hfred
  let E : ModHom X m m := (ModHom.id X m).sub (U.comp R)
  have hEidem : ∀ y, E.toFun (E.toFun y) = E.toFun y := fun y => by
    change (y - U.toFun (R.toFun y)) - U.toFun (R.toFun (y - U.toFun (R.toFun y))) = _
    rw [R.map_sub, U.map_sub, hURU (R.toFun y), sub_self, sub_zero]; rfl
  have hEU : ∀ v, E.toFun (U.toFun v) = 0 := fun v => by
    change U.toFun v - U.toFun (R.toFun (U.toFun v)) = 0; rw [hURU v, sub_self]
  have hEcomp : IsModCompact E := by
    have hc : IsModCompact (E.comp ((ModHom.id X m).sub (U.comp V))) := hUV.comp_left E
    have heq : ∀ y, (E.comp ((ModHom.id X m).sub (U.comp V))).toFun y = E.toFun y := fun y => by
      change E.toFun (y - U.toFun (V.toFun y)) = E.toFun y
      rw [E.map_sub, hEU, sub_zero]
    intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
    exact ⟨K, hK, hKb.1, fun y => by
      change modNorm (E.toFun y - K.toFun y) ≤ _; rw [← heq y]; exact hKb.2 y⟩
  obtain ⟨C, hC0, hC⟩ := E.exists_bound
  obtain ⟨L, ⟨s, y, z, hLeq⟩, hLb⟩ := hEcomp (1 / (2 * (C + 1))) (by positivity)
  let A : ModHom X m m := E.comp (E.sub L)
  have hAb : ModBound A (1 / 2) := by
    refine ⟨by norm_num, fun v => ?_⟩
    have := (ModBound.comp (⟨hC0, hC⟩ : ModBound E C) hLb).2 v
    refine le_trans this (mul_le_mul_of_nonneg_right ?_ (modNorm_nonneg v))
    calc C * (1 / (2 * (C + 1))) = C / (2 * (C + 1)) := by ring
      _ ≤ (C + 1) / (2 * (C + 1)) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  obtain ⟨Z, hZR, _, _⟩ := modHom_neumann A hAb (by norm_num)
  let y' : Fin s → Mod X m := fun j => E.toFun (y j)
  have hEy' : ∀ j, E.toFun (y' j) = y' j := fun j => hEidem (y j)
  have hW : ∀ η, U.toFun (R.toFun η) + ∑ j : Fin s, modSmul (modInner (z j) η) (y' j) =
      ((ModHom.id X m).sub A).toFun η := fun η => by
    have hEL : E.toFun (L.toFun η) = ∑ j : Fin s, modSmul (modInner (z j) η) (y' j) := by
      rw [hLeq η]
      have hs : ∀ (t : Finset (Fin s)),
          E.toFun (∑ j ∈ t, modSmul (modInner (z j) η) (y j)) =
          ∑ j ∈ t, modSmul (modInner (z j) η) (y' j) := by
        intro t; classical
        refine Finset.induction_on t (by simp [E.map_zero]) fun j t hjt ih => ?_
        rw [Finset.sum_insert hjt, E.map_add, E.map_smul, ih, Finset.sum_insert hjt]
      exact hs Finset.univ
    rw [← hEL]
    change U.toFun (R.toFun η) + E.toFun (L.toFun η) = η - E.toFun (E.toFun η - L.toFun η)
    rw [E.map_sub, hEidem η]
    change U.toFun (R.toFun η) + E.toFun (L.toFun η) =
      η - ((η - U.toFun (R.toFun η)) - E.toFun (L.toFun η))
    abel
  let extra : ModHom X (m + s) m :=
    modFinSum y' (fun j => modBasis (Fin.natAdd m j))
  let Ut : ModHom X (m + s) m := (modPadRight U s).add extra
  let Vt : ModHom X m (m + s) :=
    { toFun := fun η =>
        let q := Z.toFun η
        ((R.toFun q).1, Fin.addCases (R.toFun q).2 (fun j => modInner (z j) q))
      adjFun := fun w =>
        Z.adjFun (R.adjFun (w.1, fun i => w.2 (Fin.castAdd s i)) +
          ∑ j : Fin s, modSmul (w.2 (Fin.natAdd m j)) (z j))
      is_adj := fun w η => by
        set q := Z.toFun η
        rw [← Z.is_adj, modInner_add_left, ← R.is_adj]
        have hs : ∀ (t : Finset (Fin s)),
            modInner (∑ j ∈ t, modSmul (w.2 (Fin.natAdd m j)) (z j)) q =
            ∑ j ∈ t, star (w.2 (Fin.natAdd m j)) * modInner (z j) q := by
          intro t; classical
          refine Finset.induction_on t (by simp [modInner_zero_left]) fun j t hjt ih => ?_
          rw [Finset.sum_insert hjt, modInner_add_left, modInner_smul_left, ih,
            Finset.sum_insert hjt]
        rw [hs]
        ext x; simp [modInner, q, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]; ring }
  have hUVt : ∀ η, Ut.toFun (Vt.toFun η) = η := fun η => by
    set q := Z.toFun η
    have h1 : (modPadRight U s).toFun (Vt.toFun η) = U.toFun (R.toFun q) := by
      have hca : ((Vt.toFun η).1, fun i => (Vt.toFun η).2 (Fin.castAdd s i)) = R.toFun q :=
        Prod.ext rfl (funext fun i => by simp [Vt, q, Fin.addCases_left])
      exact congrArg U.toFun hca
    have h2 : extra.toFun (Vt.toFun η) = ∑ j : Fin s, modSmul (modInner (z j) q) (y' j) := by
      simp only [extra, modFinSum, modInner_modBasis]
      exact Finset.sum_congr rfl fun j _ => by simp [Vt, q, Fin.addCases_right]
    change (modPadRight U s).toFun (Vt.toFun η) + extra.toFun (Vt.toFun η) = η
    rw [h1, h2, hW q]; exact hZR η
  have hUt_pert : IsModFinRank (Ut.sub (modPadRight U s)) :=
    ⟨s, y', fun j => modBasis (Fin.natAdd m j), fun w => add_sub_cancel_left _ _⟩
  -- `1 - Vt Ut` is compact idempotent (using parametrix `V` of `U`), hence `ker Ut` is f.g. proj:
  let Wt : ModHom X m (m + s) :=
    { toFun := fun η => ((V.toFun η).1, Fin.addCases (V.toFun η).2 (fun _ => 0))
      adjFun := fun w => V.adjFun (w.1, fun i => w.2 (Fin.castAdd s i))
      is_adj := fun w η => by
        rw [← V.is_adj]; ext x
        simp [modInner, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] }
  have h1WtUt : IsModCompact ((ModHom.id X (m + s)).sub (Wt.comp Ut)) := by
    have h1 : IsModCompact ((ModHom.id X (m + s)).sub (Wt.comp (modPadRight U s))) := by
      intro ε hε
      obtain ⟨K, ⟨k, a, b, hKeq⟩, _, hKb⟩ := hVU ε hε
      let liftM : Mod X m → Mod X (m + s) := fun q => (q.1, Fin.addCases q.2 (fun _ => 0))
      let K' := modFinSum (fun j => liftM (a j)) (fun j => liftM (b j))
      let tail := modFinSum (fun j : Fin s => modBasis (X := X) (Fin.natAdd m j))
        (fun j : Fin s => modBasis (Fin.natAdd m j))
      have hfin : IsModFinRank (K'.add tail) :=
        IsModFinRank.add ⟨k, _, _, fun _ => rfl⟩ ⟨s, _, _, fun _ => rfl⟩
      refine ⟨K'.add tail, hfin, hε.le, fun w => ?_⟩
      let w₀ : Mod X m := (w.1, fun i => w.2 (Fin.castAdd s i))
      have hmi : ∀ j, modInner (liftM (b j)) w = modInner (b j) w₀ := fun j => by
        ext x; simp [modInner, liftM, w₀, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
      have hdiff : ((ModHom.id X (m + s)).sub (Wt.comp (modPadRight U s))).toFun w -
          (K'.add tail).toFun w = liftM (w₀ - V.toFun (U.toFun w₀) - K.toFun w₀) := by
        refine Prod.ext ?_ (funext fun idx => ?_)
        · change (w.1 - (V.toFun (U.toFun w₀)).1) - ((K'.toFun w).1 + (tail.toFun w).1) = _
          have ht0 : (tail.toFun w).1 = 0 := by ext x; simp [tail, modFinSum, modBasis, Prod.fst_sum, modSmul]
          have hKf : (K'.toFun w).1 = (K.toFun w₀).1 := by
            rw [hKeq w₀]; simp only [K', modFinSum, Prod.fst_sum, hmi, liftM, modSmul]
          rw [ht0, add_zero, hKf]; rfl
        · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
          · change (w.2 (Fin.castAdd s i) -
                Fin.addCases (V.toFun (U.toFun w₀)).2 (fun _ => 0) (Fin.castAdd s i)) -
              ((K'.toFun w).2 (Fin.castAdd s i) + (tail.toFun w).2 (Fin.castAdd s i)) = _
            simp only [Fin.addCases_left, liftM]
            have ht0 : (tail.toFun w).2 (Fin.castAdd s i) = 0 := by
              simp only [tail, modFinSum, Prod.snd_sum, Finset.sum_apply, modSmul, modBasis]
              exact Finset.sum_eq_zero fun j _ => by
                rw [Pi.single_eq_of_ne ((fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)), mul_zero]
            have hKs : (K'.toFun w).2 (Fin.castAdd s i) = (K.toFun w₀).2 i := by
              rw [hKeq w₀]
              simp only [K', modFinSum, Prod.snd_sum, Finset.sum_apply, hmi, liftM, modSmul,
                Fin.addCases_left]
            rw [ht0, add_zero, hKs]; rfl
          · change (w.2 (Fin.natAdd m j) -
                Fin.addCases (V.toFun (U.toFun w₀)).2 (fun _ => 0) (Fin.natAdd m j)) -
              ((K'.toFun w).2 (Fin.natAdd m j) + (tail.toFun w).2 (Fin.natAdd m j)) = _
            simp only [Fin.addCases_right, sub_zero, liftM]
            have hK0 : (K'.toFun w).2 (Fin.natAdd m j) = 0 := by
              simp [K', modFinSum, Prod.snd_sum, modSmul, liftM, Fin.addCases_right]
            have htj : (tail.toFun w).2 (Fin.natAdd m j) = w.2 (Fin.natAdd m j) := by
              simp only [tail, modFinSum, Prod.snd_sum, Finset.sum_apply, modSmul]
              rw [Finset.sum_eq_single j]
              · rw [modInner_modBasis]
                have h1 : (modBasis (X := X) (Fin.natAdd m j)).2 (Fin.natAdd m j) = 1 :=
                  Pi.single_eq_same (M := fun _ : Fin (m + s) => C(X, ℂ)) (Fin.natAdd m j) 1
                rw [h1, mul_one]
              · intro j' _ hjj'
                have h0 : (modBasis (X := X) (Fin.natAdd m j')).2 (Fin.natAdd m j) = 0 :=
                  Pi.single_eq_of_ne (M := fun _ : Fin (m + s) => C(X, ℂ))
                    (fun h => hjj' ((Fin.natAdd_inj m).mp h.symm)) 1
                rw [h0, mul_zero]
              · intro hj; exact absurd (Finset.mem_univ j) hj
            rw [hK0, zero_add, htj, sub_self]
      have hln : ∀ q : Mod X m, modNorm (liftM q) = modNorm q := fun q => by
        have : modInner (liftM q) (liftM q) = modInner q q := by
          ext x; simp [modInner, liftM, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
        simp [modNorm, this]
      have hw0 : modNorm w₀ ≤ modNorm w := by
        refine (modNorm_le_iff _ (modNorm_nonneg w)).mpr fun x => ?_
        have h := modInner_pt_le_sq w x
        rw [Fin.sum_univ_add] at h
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖w.2 (Fin.natAdd m j) x‖]
      change modNorm (((ModHom.id X (m + s)).sub (Wt.comp (modPadRight U s))).toFun w - _) ≤ _
      rw [hdiff, hln]
      exact le_trans (hKb w₀) (mul_le_mul_of_nonneg_left hw0 hε.le)
    have h2 : IsModFinRank (Wt.comp extra) :=
      IsModFinRank.comp_left Wt ⟨s, y', fun j => modBasis (Fin.natAdd m j), fun _ => rfl⟩
    have h3 := h1.sub h2.isCompact
    intro ε hε; obtain ⟨K, hK, hKb⟩ := h3 ε hε
    refine ⟨K, hK, hKb.1, fun w => ?_⟩
    have heq : ((ModHom.id X (m + s)).sub (Wt.comp Ut)).toFun w =
        (((ModHom.id X (m + s)).sub (Wt.comp (modPadRight U s))).sub (Wt.comp extra)).toFun w := by
      change w - Wt.toFun ((modPadRight U s).toFun w + extra.toFun w) =
        (w - Wt.toFun ((modPadRight U s).toFun w)) - Wt.toFun (extra.toFun w)
      rw [Wt.map_add]; abel
    change modNorm (((ModHom.id X (m + s)).sub (Wt.comp Ut)).toFun w - K.toFun w) ≤ _
    rw [heq]; exact hKb.2 w
  let Et : ModHom X (m + s) (m + s) := (ModHom.id X (m + s)).sub (Vt.comp Ut)
  have hEt_idem : ∀ w, Et.toFun (Et.toFun w) = Et.toFun w := fun w => by
    change (w - Vt.toFun (Ut.toFun w)) - Vt.toFun (Ut.toFun (w - Vt.toFun (Ut.toFun w))) = _
    rw [Ut.map_sub, hUVt, sub_self, Vt.map_zero, sub_zero]; rfl
  have hEt_comp : IsModCompact Et := by
    have hc := h1WtUt.comp_right Et
    have heq : ∀ w, (((ModHom.id X (m + s)).sub (Wt.comp Ut)).comp Et).toFun w = Et.toFun w := by
      intro w
      change Et.toFun w - Wt.toFun (Ut.toFun (w - Vt.toFun (Ut.toFun w))) = Et.toFun w
      rw [Ut.map_sub, hUVt, sub_self, Wt.map_zero, sub_zero]
    intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
    exact ⟨K, hK, hKb.1, fun w => by
      change modNorm (Et.toFun w - K.toFun w) ≤ _; rw [← heq w]; exact hKb.2 w⟩
  obtain ⟨Pt, ⟨ePt'⟩⟩ := fgProj_of_compact_idem Et hEt_idem hEt_comp
  let ePt : Pt.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker Ut.toCModLin :=
    ePt'.trans (LinearEquiv.ofEq _ _
      (ker_eq_range_idem Ut Vt fun w => by rw [hUVt]).symm)
  -- Identify `im E ≃ₗ Q` and surjective `Φ : Free s →ₗ Q` with `ker Ut ≃ₗ ker U × ker Φ`
  let πE : LinearMap.range E.toCModLin →ₗ[C(X, ℂ)] Q.Carrier :=
    π.comp (LinearMap.range E.toCModLin).subtype
  have hπE_bij : Function.Bijective πE := by
    refine ⟨fun u v huv => Subtype.ext ?_, fun q => ?_⟩
    · have hmem : u.1 - v.1 ∈ LinearMap.range U.toCModLin := by
        rw [← hπ_ker, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact huv
      obtain ⟨⟨w⟩, hw⟩ := hmem
      have hfixE : ∀ a : LinearMap.range E.toCModLin, E.toFun a.1.1 = a.1.1 := by
        rintro ⟨_, ⟨b⟩, rfl⟩; exact hEidem b
      apply congrArg CMod.mk; apply sub_eq_zero.mp
      calc u.1.1 - v.1.1 = E.toFun u.1.1 - E.toFun v.1.1 := by rw [hfixE u, hfixE v]
        _ = E.toFun (u.1.1 - v.1.1) := (E.map_sub _ _).symm
        _ = E.toFun (U.toFun w) := by have hw' : U.toFun w = u.1.1 - v.1.1 := congrArg CMod.val hw; rw [hw']
        _ = 0 := hEU w
    · obtain ⟨⟨η⟩, hη⟩ := hπ_surj q
      refine ⟨⟨⟨E.toFun η⟩, ⟨⟨η⟩, rfl⟩⟩, ?_⟩
      have hmem : (⟨U.toFun (R.toFun η)⟩ : CMod X m) ∈ LinearMap.ker π := by
        rw [hπ_ker]; exact ⟨⟨R.toFun η⟩, rfl⟩
      change π (⟨η⟩ - ⟨U.toFun (R.toFun η)⟩) = q
      rw [map_sub, hη, LinearMap.mem_ker.mp hmem, sub_zero]
  let eEQ : LinearMap.range E.toCModLin ≃ₗ[C(X, ℂ)] Q.Carrier := LinearEquiv.ofBijective πE hπE_bij
  let Fs := ULift.{u} (Fin s) → C(X, ℂ)
  let sumYp : Fs →ₗ[C(X, ℂ)] LinearMap.range E.toCModLin :=
    { toFun := fun b => ∑ idx : ULift.{u} (Fin s),
        b idx • (⟨⟨y' idx.down⟩, ⟨⟨y idx.down⟩, rfl⟩⟩ : LinearMap.range E.toCModLin)
      map_add' := fun b₁ b₂ => by
        change (∑ idx, (b₁ idx + b₂ idx) • _) = _; simp_rw [add_smul, Finset.sum_add_distrib]
      map_smul' := fun f b => by
        change (∑ idx, (f * b idx) • _) = f • ∑ idx, b idx • _
        simp_rw [mul_smul, Finset.smul_sum] }
  have hsumYp_val : ∀ b : Fs, (sumYp b).1.1 = ∑ j : Fin s, modSmul (b (ULift.up j)) (y' j) := by
    intro b
    have hs : ∀ (t : Finset (ULift.{u} (Fin s)))
        (φ : ULift.{u} (Fin s) → LinearMap.range E.toCModLin),
        (∑ idx ∈ t, φ idx).1.1 = ∑ idx ∈ t, (φ idx).1.1 := by
      intro t φ; classical
      refine Finset.induction_on t rfl fun idx t hxt ih => ?_
      rw [Finset.sum_insert hxt, Finset.sum_insert hxt]; exact congrArg (_ + ·) ih
    exact (hs Finset.univ fun idx =>
      b idx • (⟨⟨y' idx.down⟩, ⟨⟨y idx.down⟩, rfl⟩⟩ : LinearMap.range E.toCModLin)).trans
      (Equiv.sum_comp (Equiv.ulift (α := Fin s)) fun j => modSmul (b (ULift.up j)) (y' j))
  have hsumYp_surj : Function.Surjective sumYp := by
    intro u
    have hfixu : E.toFun u.1.1 = u.1.1 := by obtain ⟨_, ⟨b⟩, rfl⟩ := u; exact hEidem b
    let q := Z.toFun u.1.1
    refine ⟨fun idx => modInner (z idx.down) q, Subtype.ext (congrArg CMod.mk ?_)⟩
    rw [hsumYp_val]
    have h1 := (hW q).trans (hZR u.1.1)
    have h2 := congrArg E.toFun h1
    rw [E.map_add, hEU, zero_add, hfixu] at h2
    have h3 : E.toFun (∑ j : Fin s, modSmul (modInner (z j) q) (y' j)) =
        ∑ j : Fin s, modSmul (modInner (z j) q) (y' j) := by
      have hs : ∀ (t : Finset (Fin s)),
          E.toFun (∑ j ∈ t, modSmul (modInner (z j) q) (y' j)) =
          ∑ j ∈ t, modSmul (modInner (z j) q) (y' j) := by
        intro t; classical
        refine Finset.induction_on t (by simp [E.map_zero]) fun j t' hjt ih => ?_
        simp only [Finset.sum_insert hjt, E.map_add, E.map_smul, hEy' j, ih]
      exact hs Finset.univ
    exact h3.symm.trans h2
  let Φ : Fs →ₗ[C(X, ℂ)] Q.Carrier := eEQ.toLinearMap.comp sumYp
  have hΦ_surj : Function.Surjective Φ := eEQ.surjective.comp hsumYp_surj
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property Φ LinearMap.id hΦ_surj
  -- `Fs ≃ₗ ker Φ × Q`
  let splitFs : (LinearMap.ker Φ × Q.Carrier) ≃ₗ[C(X, ℂ)] Fs :=
    { toFun := fun p => p.1.1 + σ p.2
      invFun := fun b => (⟨b - σ (Φ b), by
        change Φ (b - σ (Φ b)) = 0
        rw [map_sub, show Φ (σ (Φ b)) = Φ b from LinearMap.congr_fun hσ (Φ b), sub_self]⟩, Φ b)
      left_inv := fun p => by
        have hΦσ : Φ (p.1.1 + σ p.2) = p.2 := by
          rw [map_add, p.1.2, zero_add]; exact LinearMap.congr_fun hσ p.2
        refine Prod.ext (Subtype.ext ?_) hΦσ
        change p.1.1 + σ p.2 - σ (Φ (p.1.1 + σ p.2)) = p.1.1; rw [hΦσ]; abel
      right_inv := fun b => by simp
      map_add' := fun p₁ p₂ => by simp only [Prod.fst_add, Prod.snd_add, AddMemClass.coe_add, map_add]; abel
      map_smul' := fun f p => by simp [map_smul, smul_add] }
  -- `ker Ut ≃ₗ ker U × ker Φ`
  let splitKer : LinearMap.ker Ut.toCModLin ≃ₗ[C(X, ℂ)]
      (LinearMap.ker U.toCModLin × LinearMap.ker Φ) :=
    { toFun := fun w =>
        let w₀ : Mod X m := (w.1.1.1, fun i => w.1.1.2 (Fin.castAdd s i))
        let b : Fs := fun idx => w.1.1.2 (Fin.natAdd m idx.down)
        have hsum0 : U.toFun w₀ + (sumYp b).1.1 = 0 := by
          have hw : Ut.toFun w.1.1 = 0 := congrArg CMod.val w.2
          rw [hsumYp_val]
          simpa [Ut, ModHom.add, modPadRight, extra, modFinSum, modInner_modBasis, w₀, b] using hw
        have hsb0 : sumYp b = 0 := by
          apply Subtype.ext; apply congrArg CMod.mk
          have hfix : E.toFun (sumYp b).1.1 = (sumYp b).1.1 := by
            obtain ⟨_, ⟨c⟩, rfl⟩ := sumYp b; exact hEidem c
          have := congrArg E.toFun hsum0
          rwa [E.map_add, hEU, zero_add, hfix, E.map_zero] at this
        have hUw0 : U.toFun w₀ = 0 := by
          have : (sumYp b).1.1 = 0 := congrArg (fun z => z.1.1) hsb0
          rwa [this, add_zero] at hsum0
        (⟨⟨w₀⟩, congrArg CMod.mk hUw0⟩, ⟨b, by change eEQ (sumYp b) = 0; rw [hsb0, map_zero]⟩)
      invFun := fun p =>
        ⟨⟨(p.1.1.1.1, Fin.addCases p.1.1.1.2 (fun j => p.2.1 (ULift.up j)))⟩,
          congrArg CMod.mk <| by
            have hsb : (sumYp p.2.1).1.1 = 0 := by
              have : sumYp p.2.1 = 0 := eEQ.injective (p.2.2.trans eEQ.map_zero.symm)
              exact congrArg (fun z => z.1.1) this
            have h1 : (modPadRight U s).toFun
                (p.1.1.1.1, Fin.addCases p.1.1.1.2 (fun j => p.2.1 (ULift.up j))) = 0 := by
              have h0 : U.toFun p.1.1.1 = 0 := congrArg CMod.val p.1.2
              simpa [modPadRight, Fin.addCases_left] using h0
            have h2 : extra.toFun
                (p.1.1.1.1, Fin.addCases p.1.1.1.2 (fun j => p.2.1 (ULift.up j))) = 0 := by
              rw [hsumYp_val] at hsb
              simpa [extra, modFinSum, modInner_modBasis, Fin.addCases_right] using hsb
            change (modPadRight U s).toFun _ + extra.toFun _ = 0
            rw [h1, h2, add_zero]⟩
      left_inv := fun w => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx =>
        Fin.addCases (motive := fun k => Fin.addCases _ _ k = w.1.1.2 k) (fun _ => by simp [Fin.addCases_left]) (fun _ => by simp [Fin.addCases_right]) idx)))
      right_inv := fun p => Prod.ext
        (Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun i => by simp [Fin.addCases_left]))))
        (Subtype.ext (funext fun idx => by simp [Fin.addCases_right]))
      map_add' := fun _ _ => rfl
      map_smul' := fun f w => Prod.ext
        (Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun _ => rfl))))
        (Subtype.ext (funext fun _ => rfl)) }
  -- In `K₀`: `Pt ⊕ Q ≃ ker U ⊕ ker Φ ⊕ Q ≃ P ⊕ Fs`!
  have hk0 : projClass (Pt.sum Q) = projClass (P.sum (freeFGProj C(X, ℂ) s)) := by
    refine projClass_eq_of_equiv ?_
    exact (((ePt.trans splitKer).prodCongr (LinearEquiv.refl C(X, ℂ) Q.Carrier)).trans
      (LinearEquiv.prodAssoc C(X, ℂ) (LinearMap.ker U.toCModLin) (LinearMap.ker Φ) Q.Carrier)).trans
      (eP.symm.prodCongr splitFs)
  rw [projClass_sum, projClass_sum] at hk0
  refine ⟨s, Ut, Vt, Pt, ePt, hUVt, hUt_pert, ?_⟩
  rw [sub_eq_sub_iff_add_eq_add, add_comm (projClass P), hk0, add_comm]

private def modBlockDiag {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ModHom X m m) (n : ℕ) : ModHom X (m + n) (m + n) where
  toFun w :=
    let q := U.toFun (w.1, fun i => w.2 (Fin.castAdd n i))
    (q.1, Fin.addCases q.2 (fun _ => 0))
  adjFun u :=
    let q := U.adjFun (u.1, fun i => u.2 (Fin.castAdd n i))
    (q.1, Fin.addCases q.2 (fun _ => 0))
  is_adj u w := by
    have := U.is_adj (u.1, fun i => u.2 (Fin.castAdd n i)) (w.1, fun i => w.2 (Fin.castAdd n i))
    ext x
    simpa [modInner, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] using
      congrArg (· x) this

private def modSwapPerm {X : Type u} [TopologicalSpace X] [CompactSpace X] (a b : ℕ) :
    ModHom X (a + b) (b + a) where
  toFun w := (w.1, fun idx => w.2 (finAddFlip idx))
  adjFun u := (u.1, fun idx => u.2 (finAddFlip idx))
  is_adj u w := by
    ext x; simp only [modInner, ContinuousMap.coe_mk]; congr 1
    have h1 := Equiv.sum_comp (finAddFlip : Fin (a + b) ≃ Fin (b + a))
      (fun k : Fin (b + a) => star (u.2 k x) * w.2 (finAddFlip k) x)
    refine h1.symm.trans (Finset.sum_congr rfl fun idx _ => ?_)
    have hinv : finAddFlip (finAddFlip idx) = idx := finAddFlip.symm_apply_apply idx
    rw [hinv]

private lemma modBlockDiag_props {X : Type u} [TopologicalSpace X] [CompactSpace X] {m : ℕ}
    (U : ModHom X m m) (S : ModHom X 0 0) (n : ℕ)
    (hfred : IsModFredholm U)
    (R : ModHom X m m) (hURU : ∀ v, U.toFun (R.toFun (U.toFun v)) = U.toFun v)
    (hpert : IsModCompact (U.sub (modPad0 S m)))
    {P Q : FGProjMod C(X, ℂ)}
    (eP : P.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker U.toCModLin)
    (π : CMod X m →ₗ[C(X, ℂ)] Q.Carrier) (hπ_surj : Function.Surjective π)
    (hπ_ker : LinearMap.ker π = LinearMap.range U.toCModLin) :
    let U' := modBlockDiag U n
    let R' := modBlockDiag R n
    let P' := P.sum (freeFGProj C(X, ℂ) n)
    let Q' := Q.sum (freeFGProj C(X, ℂ) n)
    IsModFredholm U' ∧
    (∀ w, U'.toFun (R'.toFun (U'.toFun w)) = U'.toFun w) ∧
    IsModCompact (U'.sub (modPad0 S (m + n))) ∧
    Nonempty (P'.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker U'.toCModLin) ∧
    (∃ π' : CMod X (m + n) →ₗ[C(X, ℂ)] Q'.Carrier,
      Function.Surjective π' ∧ LinearMap.ker π' = LinearMap.range U'.toCModLin) ∧
    projClass P' - projClass Q' = projClass P - projClass Q := by
  have hlift_comp : ∀ D : ModHom X m m, IsModCompact D → IsModCompact (modBlockDiag D n) := by
    intro D hD ε hε
    obtain ⟨K, ⟨k, a, b, hKeq⟩, _, hKb⟩ := hD ε hε
    let lf : Mod X m → Mod X (m + n) := fun q => (q.1, Fin.addCases q.2 (fun _ => 0))
    refine ⟨modFinSum (fun j => lf (a j)) (fun j => lf (b j)), ⟨k, _, _, fun _ => rfl⟩,
      hε.le, fun w => ?_⟩
    let w₀ : Mod X m := (w.1, fun i => w.2 (Fin.castAdd n i))
    have hmi : ∀ j, modInner (lf (b j)) w = modInner (b j) w₀ := fun j => by
      ext x; simp [modInner, lf, w₀, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have hdiff : (modBlockDiag D n).toFun w -
        (modFinSum (fun j => lf (a j)) (fun j => lf (b j))).toFun w =
        lf (D.toFun w₀ - K.toFun w₀) := by
      refine Prod.ext ?_ (funext fun idx => Fin.addCases (fun i => ?_) (fun j => ?_) idx)
      · change (D.toFun w₀).1 - _ = (D.toFun w₀).1 - (K.toFun w₀).1
        rw [hKeq w₀]; simp [modFinSum, Prod.fst_sum, hmi, lf, modSmul]
      · change Fin.addCases (D.toFun w₀).2 (fun _ => 0) (Fin.castAdd n i) -
            ((modFinSum (fun j => lf (a j)) (fun j => lf (b j))).toFun w).2 (Fin.castAdd n i) =
          Fin.addCases (D.toFun w₀ - K.toFun w₀).2 (fun _ => 0) (Fin.castAdd n i)
        rw [hKeq w₀]
        simp [modFinSum, Prod.snd_sum, Finset.sum_apply, hmi, lf, modSmul, Fin.addCases_left]
      · simp [modBlockDiag, modFinSum, Prod.snd_sum, lf, modSmul, Fin.addCases_right]
    have hln : ∀ q, modNorm (lf q) = modNorm q := fun q => by
      have : modInner (lf q) (lf q) = modInner q q := by
        ext x; simp [modInner, lf, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
      simp [modNorm, this]
    have hw0 : modNorm w₀ ≤ modNorm w := by
      refine (modNorm_le_iff _ (modNorm_nonneg w)).mpr fun x => ?_
      have h := modInner_pt_le_sq w x
      rw [Fin.sum_univ_add] at h
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖w.2 (Fin.natAdd m j) x‖]
    change modNorm ((modBlockDiag D n).toFun w - _) ≤ _
    rw [hdiff, hln]
    exact le_trans (hKb w₀) (mul_le_mul_of_nonneg_left hw0 hε.le)
  have h1sub : ∀ A B : ModHom X m m, IsModCompact ((ModHom.id X m).sub (A.comp B)) →
      IsModCompact ((ModHom.id X (m + n)).sub ((modBlockDiag A n).comp (modBlockDiag B n))) := by
    intro A B hAB
    let tail : ModHom X (m + n) (m + n) :=
      modFinSum (fun j : Fin n => modBasis (Fin.natAdd m j))
        (fun j : Fin n => modBasis (Fin.natAdd m j))
    have hc := (hlift_comp _ hAB).add (IsModFinRank.isCompact ⟨n, _, _, fun _ => rfl⟩ : IsModCompact tail)
    intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
    refine ⟨K, hK, hKb.1, fun w => ?_⟩
    have heq : ((ModHom.id X (m + n)).sub ((modBlockDiag A n).comp (modBlockDiag B n))).toFun w =
        ((modBlockDiag ((ModHom.id X m).sub (A.comp B)) n).add tail).toFun w := by
      let w₀ : Mod X m := (w.1, fun i => w.2 (Fin.castAdd n i))
      have hBw : ((B.toFun w₀).1, fun i => Fin.addCases (B.toFun w₀).2 (fun _ => (0 : C(X, ℂ)))
          (Fin.castAdd n i)) = B.toFun w₀ := Prod.ext rfl (funext fun i => by simp [Fin.addCases_left])
      refine Prod.ext ?_ (funext fun idx => Fin.addCases (fun i => ?_) (fun j => ?_) idx)
      · have ht0 : (tail.toFun w).1 = 0 := by ext x; simp [tail, modFinSum, modBasis, Prod.fst_sum, modSmul]
        change w.1 - (A.toFun ((B.toFun w₀).1, fun i => Fin.addCases (B.toFun w₀).2
            (fun _ => 0) (Fin.castAdd n i))).1 =
          (w.1 - (A.toFun (B.toFun w₀)).1) + (tail.toFun w).1
        rw [hBw, ht0, add_zero]
      · have ht0 : (tail.toFun w).2 (Fin.castAdd n i) = 0 := by
          simp only [tail, modFinSum, Prod.snd_sum, Finset.sum_apply, modSmul, modBasis]
          exact Finset.sum_eq_zero fun j _ => by
            rw [Pi.single_eq_of_ne ((fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega)), mul_zero]
        change w.2 (Fin.castAdd n i) - Fin.addCases (A.toFun ((B.toFun w₀).1, fun i' =>
            Fin.addCases (B.toFun w₀).2 (fun _ => 0) (Fin.castAdd n i'))).2 (fun _ => 0)
            (Fin.castAdd n i) =
          Fin.addCases (w₀.2 - (A.toFun (B.toFun w₀)).2) (fun _ => 0) (Fin.castAdd n i) +
            (tail.toFun w).2 (Fin.castAdd n i)
        rw [hBw, ht0, add_zero, Fin.addCases_left, Fin.addCases_left]; rfl
      · have htj : (tail.toFun w).2 (Fin.natAdd m j) = w.2 (Fin.natAdd m j) := by
          simp only [tail, modFinSum, Prod.snd_sum, Finset.sum_apply, modSmul]
          rw [Finset.sum_eq_single j]
          · rw [modInner_modBasis]
            have h1 : (modBasis (X := X) (Fin.natAdd m j)).2 (Fin.natAdd m j) = 1 :=
              Pi.single_eq_same (M := fun _ : Fin (m + n) => C(X, ℂ)) (Fin.natAdd m j) 1
            rw [h1, mul_one]
          · intro j' _ hjj'
            have h0 : (modBasis (X := X) (Fin.natAdd m j')).2 (Fin.natAdd m j) = 0 :=
              Pi.single_eq_of_ne (M := fun _ : Fin (m + n) => C(X, ℂ))
                (fun h => hjj' ((Fin.natAdd_inj m).mp h.symm)) 1
            rw [h0, mul_zero]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change w.2 (Fin.natAdd m j) - Fin.addCases _ _ (Fin.natAdd m j) =
          Fin.addCases _ _ (Fin.natAdd m j) + (tail.toFun w).2 (Fin.natAdd m j)
        simp [Fin.addCases_right, htj]
    change modNorm (_ - K.toFun w) ≤ _; rw [heq]; exact hKb.2 w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨V, hVU, hUV⟩ := hfred
    exact ⟨modBlockDiag V n, h1sub V U hVU, h1sub U V hUV⟩
  · intro w
    let w₀ : Mod X m := (w.1, fun i => w.2 (Fin.castAdd n i))
    have h1 : ((U.toFun w₀).1, fun i => Fin.addCases (U.toFun w₀).2 (fun _ => (0 : C(X, ℂ)))
        (Fin.castAdd n i)) = U.toFun w₀ := Prod.ext rfl (funext fun _ => by simp [Fin.addCases_left])
    have h2 : ((R.toFun (U.toFun w₀)).1, fun i => Fin.addCases (R.toFun (U.toFun w₀)).2
        (fun _ => (0 : C(X, ℂ))) (Fin.castAdd n i)) = R.toFun (U.toFun w₀) :=
      Prod.ext rfl (funext fun _ => by simp [Fin.addCases_left])
    dsimp only [modBlockDiag]; rw [h1, h2, hURU w₀]
  · have hc := hlift_comp _ hpert
    intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
    refine ⟨K, hK, hKb.1, fun w => ?_⟩
    have heq : ((modBlockDiag U n).sub (modPad0 S (m + n))).toFun w =
        (modBlockDiag (U.sub (modPad0 S m)) n).toFun w := by
      refine Prod.ext rfl (funext fun idx => Fin.addCases (fun i => ?_) (fun j => ?_) idx)
      · simp [ModHom.sub, modBlockDiag, modPad0, Fin.addCases_left]
      · simp [ModHom.sub, modBlockDiag, modPad0, Fin.addCases_right]
    change modNorm (_ - K.toFun w) ≤ _; rw [heq]; exact hKb.2 w
  · let eK : (LinearMap.ker U.toCModLin × (ULift.{u} (Fin n) → C(X, ℂ))) ≃ₗ[C(X, ℂ)]
        LinearMap.ker (modBlockDiag U n).toCModLin :=
      { toFun := fun p =>
          ⟨⟨(p.1.1.1.1, Fin.addCases p.1.1.1.2 (fun j => p.2 (ULift.up j)))⟩,
            congrArg CMod.mk <| by
              have h0 : U.toFun p.1.1.1 = 0 := congrArg CMod.val p.1.2
              have h1 : (p.1.1.1.1, fun i => Fin.addCases p.1.1.1.2
                  (fun j => p.2 (ULift.up j)) (Fin.castAdd n i)) = p.1.1.1 :=
                Prod.ext rfl (funext fun _ => by simp [Fin.addCases_left])
              refine Prod.ext ?_ (funext fun idx => Fin.addCases (fun i => ?_) (fun j => ?_) idx)
              · dsimp only [modBlockDiag]; rw [h1, h0]; rfl
              · dsimp only [modBlockDiag]; rw [h1, h0]; simp [Fin.addCases_left]
              · dsimp only [modBlockDiag]; simp [Fin.addCases_right]⟩
        invFun := fun w =>
          (⟨⟨(w.1.1.1, fun i => w.1.1.2 (Fin.castAdd n i))⟩, congrArg CMod.mk <| by
            have hw : (modBlockDiag U n).toFun w.1.1 = 0 := congrArg CMod.val w.2
            have hwf : (U.toFun (w.1.1.1, fun i => w.1.1.2 (Fin.castAdd n i))).1 = 0 :=
              congrArg Prod.fst hw
            refine Prod.ext hwf (funext fun i => ?_)
            have hi := congrArg (fun p : Mod X (m + n) => p.2 (Fin.castAdd n i)) hw
            simpa [modBlockDiag, Fin.addCases_left] using hi⟩,
           fun idx => w.1.1.2 (Fin.natAdd m idx.down))
        left_inv := fun p => Prod.ext
          (Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun _ => by simp [Fin.addCases_left]))))
          (funext fun _ => by simp [Fin.addCases_right])
        right_inv := fun w => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx =>
          Fin.addCases (motive := fun k => Fin.addCases _ _ k = w.1.1.2 k) (fun _ => by simp [Fin.addCases_left]) (fun _ => by simp [Fin.addCases_right]) idx)))
        map_add' := fun p₁ p₂ => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx =>
          by
            refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · dsimp only [Prod.snd_add, Pi.add_apply]; simp only [Fin.addCases_left]; rfl
            · dsimp only [Prod.snd_add, Pi.add_apply]; simp only [Fin.addCases_right])))
        map_smul' := fun f p => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx =>
          by
            refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
            · change Fin.addCases (motive := fun _ => C(X, ℂ)) (f • p).1.1.1.2
                (fun k => (f • p).2 (ULift.up k)) (Fin.castAdd n i) =
                f * Fin.addCases (motive := fun _ => C(X, ℂ)) p.1.1.1.2
                  (fun k => p.2 (ULift.up k)) (Fin.castAdd n i)
              rw [Fin.addCases_left, Fin.addCases_left]; rfl
            · change Fin.addCases (motive := fun _ => C(X, ℂ)) (f • p).1.1.1.2
                (fun k => (f • p).2 (ULift.up k)) (Fin.natAdd m j) =
                f * Fin.addCases (motive := fun _ => C(X, ℂ)) p.1.1.1.2
                  (fun k => p.2 (ULift.up k)) (Fin.natAdd m j)
              rw [Fin.addCases_right, Fin.addCases_right]; rfl))) }
    exact ⟨(eP.prodCongr (LinearEquiv.refl _ _)).trans eK⟩
  · let π' : CMod X (m + n) →ₗ[C(X, ℂ)] (Q.Carrier × (ULift.{u} (Fin n) → C(X, ℂ))) :=
      { toFun := fun u =>
          (π ⟨(u.1.1, fun i => u.1.2 (Fin.castAdd n i))⟩, fun idx => u.1.2 (Fin.natAdd m idx.down))
        map_add' := fun u v => Prod.ext
          (π.map_add ⟨(u.1.1, fun i => u.1.2 (Fin.castAdd n i))⟩
            ⟨(v.1.1, fun i => v.1.2 (Fin.castAdd n i))⟩) rfl
        map_smul' := fun f u => Prod.ext
          (π.map_smul f ⟨(u.1.1, fun i => u.1.2 (Fin.castAdd n i))⟩) rfl }
    refine ⟨π', fun q => ?_, Submodule.ext fun ⟨u⟩ => ?_⟩
    · obtain ⟨⟨u₀⟩, hu₀⟩ := hπ_surj q.1
      refine ⟨⟨(u₀.1, Fin.addCases u₀.2 (fun j => q.2 (ULift.up j)))⟩, Prod.ext ?_ ?_⟩
      · have hca : (u₀.1, fun i => Fin.addCases (motive := fun _ => C(X, ℂ)) u₀.2
            (fun j => q.2 (ULift.up j)) (Fin.castAdd n i)) = u₀ :=
          Prod.ext rfl (funext fun i => by dsimp only; exact Fin.addCases_left i)
        change π ⟨(u₀.1, fun i => Fin.addCases (motive := fun _ => C(X, ℂ)) u₀.2
          (fun j => q.2 (ULift.up j)) (Fin.castAdd n i))⟩ = q.1
        rw [hca]; exact hu₀
      · funext idx
        change Fin.addCases u₀.2 (fun j => q.2 (ULift.up j)) (Fin.natAdd m idx.down) = q.2 idx
        simp [Fin.addCases_right]
    · simp only [LinearMap.mem_range]
      refine ⟨fun hu => ?_, fun ⟨⟨w⟩, hw⟩ => ?_⟩
      · have h1 : (⟨(u.1, fun i => u.2 (Fin.castAdd n i))⟩ : CMod X m) ∈ LinearMap.range U.toCModLin := by
          rw [← hπ_ker]; exact congrArg Prod.fst hu
        obtain ⟨⟨v₀⟩, hv₀⟩ := h1
        have hv₀' : U.toFun v₀ = (u.1, fun i => u.2 (Fin.castAdd n i)) := congrArg CMod.val hv₀
        refine ⟨⟨(v₀.1, Fin.addCases v₀.2 (fun _ => 0))⟩, congrArg CMod.mk ?_⟩
        have hca : (v₀.1, fun i => Fin.addCases v₀.2 (fun _ => (0 : C(X, ℂ))) (Fin.castAdd n i)) = v₀ :=
          Prod.ext rfl (funext fun _ => by simp [Fin.addCases_left])
        refine Prod.ext ?_ (funext fun idx => Fin.addCases (fun i => ?_) (fun j => ?_) idx)
        · dsimp only [modBlockDiag]; rw [hca, hv₀']
        · dsimp only [modBlockDiag]; rw [hca, hv₀']; simp [Fin.addCases_left]
        · have hj : u.2 (Fin.natAdd m j) = 0 := congrFun (congrArg Prod.snd hu) (ULift.up j)
          dsimp only [modBlockDiag]; rw [Fin.addCases_right, hj]
      · have hw' : (modBlockDiag U n).toFun w = u := congrArg CMod.val hw
        refine Prod.ext ?_ (funext fun idx => ?_)
        · have hmem : (⟨(u.1, fun i => u.2 (Fin.castAdd n i))⟩ : CMod X m) ∈ LinearMap.ker π := by
            rw [hπ_ker]
            refine ⟨⟨(w.1, fun i => w.2 (Fin.castAdd n i))⟩, congrArg CMod.mk ?_⟩
            have hwf : (U.toFun (w.1, fun i => w.2 (Fin.castAdd n i))).1 = u.1 :=
              congrArg Prod.fst hw'
            refine Prod.ext hwf (funext fun i => ?_)
            simpa [modBlockDiag, Fin.addCases_left] using
              congrArg (fun p : Mod X (m + n) => p.2 (Fin.castAdd n i)) hw'
          exact hmem
        · have hj := congrArg (fun p : Mod X (m + n) => p.2 (Fin.natAdd m idx.down)) hw'
          dsimp only [modBlockDiag] at hj; rw [Fin.addCases_right] at hj
          exact hj.symm
  · rw [projClass_sum, projClass_sum]; abel

/-- Exel Proposition 3.11: the Exel index is independent of the choice of regularization. -/
private lemma modPadRight_compact {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {a b : ℕ} (D : ModHom X a b) (t : ℕ) (hD : IsModCompact D) :
    IsModCompact (modPadRight D t) := by
  intro ε hε
  obtain ⟨K, ⟨k, p, q, hKeq⟩, _, hKb⟩ := hD ε hε
  let lf : Mod X a → Mod X (a + t) := fun v => (v.1, Fin.addCases v.2 (fun _ => 0))
  refine ⟨modFinSum p (fun j => lf (q j)), ⟨k, _, _, fun _ => rfl⟩, hε.le, fun w => ?_⟩
  let w₀ : Mod X a := (w.1, fun i => w.2 (Fin.castAdd t i))
  have hmi : ∀ j, modInner (lf (q j)) w = modInner (q j) w₀ := fun j => by
    ext x; simp [modInner, lf, w₀, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  have hdiff : (modPadRight D t).toFun w - (modFinSum p (fun j => lf (q j))).toFun w =
      D.toFun w₀ - K.toFun w₀ := by
    have hk : (modFinSum p (fun j => lf (q j))).toFun w = K.toFun w₀ := by
      rw [hKeq w₀]; dsimp only [modFinSum]
      exact Finset.sum_congr rfl fun j _ => congrArg (modSmul · (p j)) (hmi j)
    exact congrArg (D.toFun w₀ - ·) hk
  have hw0 : modNorm w₀ ≤ modNorm w := by
    refine (modNorm_le_iff _ (modNorm_nonneg w)).mpr fun x => ?_
    have h := modInner_pt_le_sq w x
    rw [Fin.sum_univ_add] at h
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖w.2 (Fin.natAdd a j) x‖]
  change modNorm ((modPadRight D t).toFun w - _) ≤ _
  rw [hdiff]; exact le_trans (hKb w₀) (mul_le_mul_of_nonneg_left hw0 hε.le)

private def modLiftRight {X : Type u} [TopologicalSpace X] [CompactSpace X] {a b : ℕ}
    (V : ModHom X b a) (t : ℕ) : ModHom X b (a + t) where
  toFun y := ((V.toFun y).1, Fin.addCases (V.toFun y).2 (fun _ => 0))
  adjFun w := V.adjFun (w.1, fun i => w.2 (Fin.castAdd t i))
  is_adj w y := by
    rw [← V.is_adj]; ext x
    simp [modInner, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

private lemma rightInv_pair_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {M s₁ s₂ : ℕ} (U₁ U₂ : ModHom X M M) (hUdiff : IsModCompact (U₂.sub U₁))
    (Ut₁ : ModHom X (M + s₁) M) (Vt₁ : ModHom X M (M + s₁))
    (Ut₂ : ModHom X (M + s₂) M) (Vt₂ : ModHom X M (M + s₂))
    {Pt₁ Pt₂ : FGProjMod C(X, ℂ)}
    (ePt₁ : Pt₁.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker Ut₁.toCModLin)
    (ePt₂ : Pt₂.Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker Ut₂.toCModLin)
    (hR₁ : ∀ y, Ut₁.toFun (Vt₁.toFun y) = y)
    (hR₂ : ∀ y, Ut₂.toFun (Vt₂.toFun y) = y)
    (hfin₁ : IsModFinRank (Ut₁.sub (modPadRight U₁ s₁)))
    (hfin₂ : IsModFinRank (Ut₂.sub (modPadRight U₂ s₂))) :
    projClass Pt₁ - projClass (freeFGProj C(X, ℂ) s₁) =
    projClass Pt₂ - projClass (freeFGProj C(X, ℂ) s₂) := by
  let S₁f : ModHom X (M + s₁ + s₂) M := modPadRight Ut₁ s₂
  let R₁f : ModHom X M (M + s₁ + s₂) := modLiftRight Vt₁ s₂
  have hSR₁f : ∀ y, S₁f.toFun (R₁f.toFun y) = y := fun y => by
    have hca : ((Vt₁.toFun y).1, fun i => Fin.addCases (motive := fun _ => C(X, ℂ))
        (Vt₁.toFun y).2 (fun _ => 0) (Fin.castAdd s₂ i)) = Vt₁.toFun y :=
      Prod.ext rfl (funext fun i => by dsimp only; exact Fin.addCases_left i)
    exact (congrArg Ut₁.toFun hca).trans (hR₁ y)
  let eqIdx : Fin (M + s₁ + s₂) ≃ Fin (M + s₂ + s₁) :=
    (finSumFinEquiv.symm.trans ((finSumFinEquiv.symm.sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))))).trans
      (((Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))).trans
        finSumFinEquiv)
  have heqIdx_M : ∀ i : Fin M,
      eqIdx (Fin.castAdd s₂ (Fin.castAdd s₁ i)) = Fin.castAdd s₁ (Fin.castAdd s₂ i) := by
    intro i; ext; simp [eqIdx]
  let ρ : ModHom X (M + s₁ + s₂) (M + s₂ + s₁) :=
    { toFun := fun w => (w.1, fun k => w.2 (eqIdx.symm k))
      adjFun := fun u => (u.1, fun k => u.2 (eqIdx k))
      is_adj := fun u w => by
        ext x; simp only [modInner, ContinuousMap.coe_mk]; congr 1
        exact (Equiv.sum_comp eqIdx fun k => star (u.2 k x) * w.2 (eqIdx.symm k) x).symm.trans
          (Finset.sum_congr rfl fun k _ => by simp) }
  let S₂f : ModHom X (M + s₁ + s₂) M := (modPadRight Ut₂ s₁).comp ρ
  let R₂f : ModHom X M (M + s₁ + s₂) := ρ.adj.comp (modLiftRight Vt₂ s₁)
  have hSR₂f : ∀ y, S₂f.toFun (R₂f.toFun y) = y := fun y => by
    have hρ : ∀ v, ρ.toFun (ρ.adj.toFun v) = v := fun v =>
      Prod.ext rfl (funext fun k => by simp [ρ, ModHom.adj])
    have hca : ((Vt₂.toFun y).1, fun i => Fin.addCases (motive := fun _ => C(X, ℂ))
        (Vt₂.toFun y).2 (fun _ => 0) (Fin.castAdd s₁ i)) = Vt₂.toFun y :=
      Prod.ext rfl (funext fun i => by dsimp only; exact Fin.addCases_left i)
    change (modPadRight Ut₂ s₁).toFun (ρ.toFun (ρ.adj.toFun ((modLiftRight Vt₂ s₁).toFun y))) = y
    rw [hρ]; exact (congrArg Ut₂.toFun hca).trans (hR₂ y)
  have hSdiff : IsModCompact (S₂f.sub S₁f) := by
    have hc1 := modPadRight_compact _ s₂ hfin₁.isCompact
    have hc2 := (modPadRight_compact _ s₁ hfin₂.isCompact).comp_right ρ
    have hc3 := modPadRight_compact _ s₂ (modPadRight_compact _ s₁ hUdiff)
    have htot := (hc2.add hc3).sub hc1
    intro ε hε; obtain ⟨K, hK, hKb⟩ := htot ε hε
    refine ⟨K, hK, hKb.1, fun w => ?_⟩
    have hρU : ((modPadRight (modPadRight U₂ s₂) s₁).comp ρ).toFun w =
        (modPadRight (modPadRight U₂ s₁) s₂).toFun w := by
      change U₂.toFun (w.1, fun i => w.2 (eqIdx.symm (Fin.castAdd s₁ (Fin.castAdd s₂ i)))) =
        U₂.toFun (w.1, fun i => w.2 (Fin.castAdd s₂ (Fin.castAdd s₁ i)))
      refine congrArg U₂.toFun (Prod.ext rfl (funext fun i => ?_))
      dsimp only; rw [← heqIdx_M i, Equiv.symm_apply_apply]
    have heq : S₂f.toFun w - S₁f.toFun w =
        ((S₂f.toFun w - ((modPadRight (modPadRight U₂ s₂) s₁).comp ρ).toFun w) +
         (modPadRight (modPadRight (U₂.sub U₁) s₁) s₂).toFun w) -
        (S₁f.toFun w - (modPadRight (modPadRight U₁ s₁) s₂).toFun w) := by
      rw [hρU]
      change _ = ((S₂f.toFun w - (modPadRight (modPadRight U₂ s₁) s₂).toFun w) +
        ((modPadRight (modPadRight U₂ s₁) s₂).toFun w -
         (modPadRight (modPadRight U₁ s₁) s₂).toFun w)) - _
      abel
    change modNorm ((S₂f.toFun w - S₁f.toFun w) - K.toFun w) ≤ _
    rw [heq]; exact hKb.2 w
  have padKer : ∀ {a b : ℕ} (D : ModHom X a b) (t : ℕ),
      Nonempty ((LinearMap.ker D.toCModLin × (ULift.{u} (Fin t) → C(X, ℂ))) ≃ₗ[C(X, ℂ)]
        LinearMap.ker (modPadRight D t).toCModLin) := fun {a b} D t =>
    ⟨{ toFun := fun p => ⟨⟨(p.1.1.1.1, Fin.addCases p.1.1.1.2 (fun j => p.2 (ULift.up j)))⟩,
         congrArg CMod.mk <| by
           have h0 : D.toFun p.1.1.1 = 0 := congrArg CMod.val p.1.2
           have hca : (p.1.1.1.1, fun i => Fin.addCases (motive := fun _ => C(X, ℂ)) p.1.1.1.2
               (fun j => p.2 (ULift.up j)) (Fin.castAdd t i)) = p.1.1.1 :=
             Prod.ext rfl (funext fun i => by dsimp only; exact Fin.addCases_left i)
           exact (congrArg D.toFun hca).trans h0⟩
       invFun := fun w =>
         (⟨⟨(w.1.1.1, fun i => w.1.1.2 (Fin.castAdd t i))⟩, w.2⟩,
          fun idx => w.1.1.2 (Fin.natAdd a idx.down))
       left_inv := fun p => Prod.ext
         (Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun i => by dsimp only; exact Fin.addCases_left i))))
         (funext fun idx => by dsimp only; exact Fin.addCases_right idx.down)
       right_inv := fun w => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx =>
         Fin.addCases (motive := fun k => Fin.addCases _ _ k = w.1.1.2 k)
           (fun i => Fin.addCases_left i) (fun j => Fin.addCases_right j) idx)))
       map_add' := fun p₁ p₂ => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx => by
         refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
         · dsimp only [Prod.snd_add, Pi.add_apply]; simp only [Fin.addCases_left]; rfl
         · dsimp only [Prod.snd_add, Pi.add_apply]; simp only [Fin.addCases_right])))
       map_smul' := fun f p => Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun idx => by
         refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
         · change Fin.addCases (motive := fun _ => C(X, ℂ)) (f • p).1.1.1.2
             (fun k => (f • p).2 (ULift.up k)) (Fin.castAdd t i) =
             f * Fin.addCases (motive := fun _ => C(X, ℂ)) p.1.1.1.2
               (fun k => p.2 (ULift.up k)) (Fin.castAdd t i)
           rw [Fin.addCases_left, Fin.addCases_left]; rfl
         · change Fin.addCases (motive := fun _ => C(X, ℂ)) (f • p).1.1.1.2
             (fun k => (f • p).2 (ULift.up k)) (Fin.natAdd a j) =
             f * Fin.addCases (motive := fun _ => C(X, ℂ)) p.1.1.1.2
               (fun k => p.2 (ULift.up k)) (Fin.natAdd a j)
           rw [Fin.addCases_right, Fin.addCases_right]; rfl))) }⟩
  let eK₁f : (Pt₁.sum (freeFGProj C(X, ℂ) s₂)).Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker S₁f.toCModLin :=
    (ePt₁.prodCongr (LinearEquiv.refl _ _)).trans (padKer Ut₁ s₂).some
  let eρ : LinearMap.ker (modPadRight Ut₂ s₁).toCModLin ≃ₗ[C(X, ℂ)] LinearMap.ker S₂f.toCModLin :=
    { toFun := fun v => ⟨ρ.adj.toCModLin v.1, congrArg CMod.mk <| by
        have hρ : ρ.toFun (ρ.adj.toFun v.1.1) = v.1.1 :=
          Prod.ext rfl (funext fun k => by simp [ρ, ModHom.adj])
        change (modPadRight Ut₂ s₁).toFun (ρ.toFun (ρ.adj.toFun v.1.1)) = 0
        rw [hρ]; exact congrArg CMod.val v.2⟩
      invFun := fun w => ⟨ρ.toCModLin w.1, w.2⟩
      left_inv := fun v => Subtype.ext (congrArg CMod.mk
        (Prod.ext rfl (funext fun k => congrArg v.1.1.2 (eqIdx.apply_symm_apply k))))
      right_inv := fun w => Subtype.ext (congrArg CMod.mk
        (Prod.ext rfl (funext fun k => congrArg w.1.1.2 (eqIdx.symm_apply_apply k))))
      map_add' := fun v₁ v₂ => Subtype.ext (ρ.adj.toCModLin.map_add v₁.1 v₂.1)
      map_smul' := fun f v => Subtype.ext (ρ.adj.toCModLin.map_smul f v.1) }
  let eK₂f : (Pt₂.sum (freeFGProj C(X, ℂ) s₁)).Carrier ≃ₗ[C(X, ℂ)] LinearMap.ker S₂f.toCModLin :=
    ((ePt₂.prodCongr (LinearEquiv.refl _ _)).trans (padKer Ut₂ s₁).some).trans eρ
  have hkeq : projClass (Pt₁.sum (freeFGProj C(X, ℂ) s₂)) =
      projClass (Pt₂.sum (freeFGProj C(X, ℂ) s₁)) :=
    rightInv_ker_eq S₁f S₂f R₁f R₂f hSR₁f hSR₂f hSdiff eK₁f eK₂f
  rw [projClass_sum, projClass_sum] at hkeq
  rw [sub_eq_sub_iff_add_eq_add, hkeq, add_comm (projClass Pt₂),
    add_comm (projClass (freeFGProj C(X, ℂ) s₁)), add_comm]

private lemma exel_reg_unique {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (S : AdjOp X) (r₁ r₂ : ExelRegularization S) :
    projClass r₁.kerMod - projClass r₁.cokerMod =
    projClass r₂.kerMod - projClass r₂.cokerMod := by
  let Sm := extAdjEquiv X 0 S
  let U₁ := extAdjEquiv X r₁.m r₁.regOp
  let U₂ := extAdjEquiv X r₂.m r₂.regOp
  obtain ⟨R₁e, hURU₁e, _⟩ := r₁.isRegular
  obtain ⟨R₂e, hURU₂e, _⟩ := r₂.isRegular
  let R₁ := extAdjEquiv X r₁.m R₁e
  let R₂ := extAdjEquiv X r₂.m R₂e
  have hURU₁ : ∀ v, U₁.toFun (R₁.toFun (U₁.toFun v)) = U₁.toFun v := fun v => by
    have := congrArg (extEquiv X r₁.m) (hURU₁e ((extEquiv X r₁.m).symm v))
    simpa [U₁, R₁, extAdjEquiv] using this
  have hURU₂ : ∀ v, U₂.toFun (R₂.toFun (U₂.toFun v)) = U₂.toFun v := fun v => by
    have := congrArg (extEquiv X r₂.m) (hURU₂e ((extEquiv X r₂.m).symm v))
    simpa [U₂, R₂, extAdjEquiv] using this
  obtain ⟨eP₁⟩ := (isKernelModule_iff r₁.regOp r₁.kerMod).mp r₁.isKernel
  obtain ⟨eP₂⟩ := (isKernelModule_iff r₂.regOp r₂.kerMod).mp r₂.isKernel
  obtain ⟨π₁, hπ₁s, hπ₁k⟩ := (isCokernelModule_iff r₁.regOp r₁.cokerMod).mp r₁.isCokernel
  obtain ⟨π₂, hπ₂s, hπ₂k⟩ := (isCokernelModule_iff r₂.regOp r₂.cokerMod).mp r₂.isCokernel
  obtain ⟨hf₁', hreg₁', hp₁', ⟨eP₁'⟩, ⟨π₁', hπ₁s', hπ₁k'⟩, hind₁⟩ :=
    modBlockDiag_props U₁ Sm r₂.m ((isExtFredholm_iff _).mp r₁.isFredholm) R₁ hURU₁
      ((isCompactPerturbation_iff _ _).mp r₁.isPerturbation) eP₁ π₁ hπ₁s hπ₁k
  obtain ⟨hf₂', hreg₂', hp₂', ⟨eP₂'⟩, ⟨π₂', hπ₂s', hπ₂k'⟩, hind₂⟩ :=
    modBlockDiag_props U₂ Sm r₁.m ((isExtFredholm_iff _).mp r₂.isFredholm) R₂ hURU₂
      ((isCompactPerturbation_iff _ _).mp r₂.isPerturbation) eP₂ π₂ hπ₂s hπ₂k
  -- Conjugate `modBlockDiag U₂ r₁.m` by `modSwapPerm` to live on `Mod X (r₁.m + r₂.m)`
  let σ : ModHom X (r₁.m + r₂.m) (r₂.m + r₁.m) := modSwapPerm r₁.m r₂.m
  let τ : ModHom X (r₂.m + r₁.m) (r₁.m + r₂.m) := modSwapPerm r₂.m r₁.m
  have hστ : ∀ v, σ.toFun (τ.toFun v) = v := fun v =>
    Prod.ext rfl (funext fun idx => congrArg v.2 (finAddFlip.symm_apply_apply idx))
  have hτσ : ∀ v, τ.toFun (σ.toFun v) = v := fun v =>
    Prod.ext rfl (funext fun idx => congrArg v.2 (finAddFlip.symm_apply_apply idx))
  let U₁b := modBlockDiag U₁ r₂.m
  let R₁b := modBlockDiag R₁ r₂.m
  let U₂b : ModHom X (r₁.m + r₂.m) (r₁.m + r₂.m) := τ.comp ((modBlockDiag U₂ r₁.m).comp σ)
  let R₂b : ModHom X (r₁.m + r₂.m) (r₁.m + r₂.m) := τ.comp ((modBlockDiag R₂ r₁.m).comp σ)
  have hf₂b : IsModFredholm U₂b := by
    obtain ⟨V₂', hVU₂', hUV₂'⟩ := hf₂'
    let V₂b := τ.comp (V₂'.comp σ)
    have hconj : ∀ A B : ModHom X (r₂.m + r₁.m) (r₂.m + r₁.m),
        IsModCompact ((ModHom.id X _).sub (A.comp B)) →
        IsModCompact ((ModHom.id X _).sub ((τ.comp (A.comp σ)).comp (τ.comp (B.comp σ)))) := by
      intro A B h
      have hc := (h.comp_left τ).comp_right σ
      intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
      refine ⟨K, hK, hKb.1, fun w => ?_⟩
      have heq : ((ModHom.id X _).sub ((τ.comp (A.comp σ)).comp (τ.comp (B.comp σ)))).toFun w =
          ((τ.comp ((ModHom.id X _).sub (A.comp B))).comp σ).toFun w := by
        change w - τ.toFun (A.toFun (σ.toFun (τ.toFun (B.toFun (σ.toFun w))))) =
          τ.toFun (σ.toFun w - A.toFun (B.toFun (σ.toFun w)))
        rw [hστ, τ.map_sub, hτσ]
      change modNorm (_ - K.toFun w) ≤ _; rw [heq]; exact hKb.2 w
    exact ⟨V₂b, hconj _ _ hVU₂', hconj _ _ hUV₂'⟩
  have hreg₂b : ∀ w, U₂b.toFun (R₂b.toFun (U₂b.toFun w)) = U₂b.toFun w := fun w => by
    dsimp only [U₂b, R₂b, ModHom.comp]
    rw [hστ, hστ, hreg₂' (σ.toFun w)]
  have hp₂b : IsModCompact (U₂b.sub (modPad0 Sm (r₁.m + r₂.m))) := by
    have hc := (hp₂'.comp_left τ).comp_right σ
    intro ε hε; obtain ⟨K, hK, hKb⟩ := hc ε hε
    exact ⟨K, hK, hKb.1, fun w => by
      have heq : (U₂b.sub (modPad0 Sm (r₁.m + r₂.m))).toFun w =
          ((τ.comp ((modBlockDiag U₂ r₁.m).sub (modPad0 Sm (r₂.m + r₁.m)))).comp σ).toFun w := by
        change U₂b.toFun w - (modPad0 Sm _).toFun w =
          τ.toFun ((modBlockDiag U₂ r₁.m).toFun (σ.toFun w) - (modPad0 Sm _).toFun (σ.toFun w))
        rw [τ.map_sub]; congr 1
      change modNorm (_ - K.toFun w) ≤ _; rw [heq]; exact hKb.2 w⟩
  let eP₂b : (r₂.kerMod.sum (freeFGProj C(X, ℂ) r₁.m)).Carrier ≃ₗ[C(X, ℂ)]
      LinearMap.ker U₂b.toCModLin :=
    eP₂'.trans
      { toFun := fun v => ⟨τ.toCModLin v.1, congrArg CMod.mk <| by
          change τ.toFun ((modBlockDiag U₂ r₁.m).toFun (σ.toFun (τ.toFun v.1.1))) = 0
          rw [hστ, show (modBlockDiag U₂ r₁.m).toFun v.1.1 = 0 from congrArg CMod.val v.2,
            τ.map_zero]⟩
        invFun := fun w => ⟨σ.toCModLin w.1, congrArg CMod.mk <| by
          have hw : U₂b.toFun w.1.1 = 0 := congrArg CMod.val w.2
          have h0 : σ.toFun (τ.toFun ((modBlockDiag U₂ r₁.m).toFun (σ.toFun w.1.1))) =
              σ.toFun 0 := congrArg σ.toFun hw
          rwa [hστ, σ.map_zero] at h0⟩
        left_inv := fun v => Subtype.ext (congrArg CMod.mk (hστ v.1.1))
        right_inv := fun w => Subtype.ext (congrArg CMod.mk (hτσ w.1.1))
        map_add' := fun v₁ v₂ => Subtype.ext (τ.toCModLin.map_add v₁.1 v₂.1)
        map_smul' := fun f v => Subtype.ext (τ.toCModLin.map_smul f v.1) }
  let π₂b := π₂'.comp σ.toCModLin
  have hπ₂bs : Function.Surjective π₂b :=
    hπ₂s'.comp fun u => ⟨τ.toCModLin u, congrArg CMod.mk (hστ u.1)⟩
  have hπ₂bk : LinearMap.ker π₂b = LinearMap.range U₂b.toCModLin := by
    ext ⟨u⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range, π₂b, LinearMap.comp_apply]
    change σ.toCModLin ⟨u⟩ ∈ LinearMap.ker π₂' ↔ _
    rw [hπ₂k']
    refine ⟨fun ⟨⟨v⟩, hv⟩ => ⟨⟨τ.toFun v⟩, congrArg CMod.mk ?_⟩,
      fun ⟨⟨w⟩, hw⟩ => ⟨⟨σ.toFun w⟩, congrArg CMod.mk ?_⟩⟩
    · change τ.toFun ((modBlockDiag U₂ r₁.m).toFun (σ.toFun (τ.toFun v))) = u
      rw [hστ, show (modBlockDiag U₂ r₁.m).toFun v = σ.toFun u from congrArg CMod.val hv, hτσ]
    · have := congrArg σ.toFun (congrArg CMod.val hw)
      exact (hστ _).symm.trans this
  let M := r₁.m + r₂.m
  obtain ⟨s₁, Ut₁, Vt₁, Pt₁, ePt₁, hR₁, hfin₁, hidx₁⟩ :=
    reg_to_rightInv U₁b hf₁' R₁b hreg₁' eP₁' π₁' hπ₁s' hπ₁k'
  obtain ⟨s₂, Ut₂, Vt₂, Pt₂, ePt₂, hR₂, hfin₂, hidx₂⟩ :=
    reg_to_rightInv U₂b hf₂b R₂b hreg₂b eP₂b π₂b hπ₂bs hπ₂bk
  have hcU : IsModCompact (U₂b.sub U₁b) := by
    have h := hp₂b.sub hp₁'
    intro ε hε; obtain ⟨K, hK, hKb⟩ := h ε hε
    exact ⟨K, hK, hKb.1, fun w => by
      have heq : U₂b.toFun w - U₁b.toFun w =
          (U₂b.toFun w - (modPad0 Sm M).toFun w) - (U₁b.toFun w - (modPad0 Sm M).toFun w) := by
        abel
      change modNorm ((U₂b.toFun w - U₁b.toFun w) - K.toFun w) ≤ _; rw [heq]; exact hKb.2 w⟩
  rw [← hind₁, ← hind₂, hidx₁, hidx₂]
  exact rightInv_pair_eq U₁b U₂b hcU Ut₁ Vt₁ Ut₂ Vt₂ ePt₁ ePt₂ hR₁ hR₂ hfin₁ hfin₂

private lemma existsUnique_indExel (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    ∃! indExel : ExelFredholmOp X → K0 C(X, ℂ),
      ∀ S : ExelFredholmOp X, IsExelIndex S.1 (indExel S) := by
  have hex : ∀ S : ExelFredholmOp X, ∃ z : K0 C(X, ℂ), IsExelIndex S.1 z := fun S => by
    obtain ⟨r⟩ := exel_reg_exists S
    exact ⟨projClass r.kerMod - projClass r.cokerMod, r, rfl⟩
  refine ⟨fun S => (hex S).choose, fun S => (hex S).choose_spec, fun f hf => funext fun S => ?_⟩
  obtain ⟨r₁, hr₁⟩ := hf S
  obtain ⟨r₂, hr₂⟩ := (hex S).choose_spec
  rw [hr₁, hr₂]; exact exel_reg_unique S.1 r₁ r₂

/-! ### Section E. Induced `C(X)`-Fredholm operator `T̂`, square commutativity, and `main` -/

private def clmToMod {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (F : C(X, Hilb →L[ℂ] Hilb)) : ModHom X 0 0 where
  toFun v := (⟨fun x => F x (v.1 x), F.continuous.clm_apply v.1.continuous⟩, Fin.elim0)
  adjFun u := (⟨fun x => (F x).adjoint (u.1 x),
    (ContinuousLinearMap.adjoint.continuous.comp F.continuous).clm_apply u.1.continuous⟩,
    Fin.elim0)
  is_adj u v := by
    ext x
    change @inner ℂ Hilb _ (u.1 x) (F x (v.1 x)) + ∑ i : Fin 0, _ =
      @inner ℂ Hilb _ ((F x).adjoint (u.1 x)) (v.1 x) + ∑ i : Fin 0, _
    simp [ContinuousLinearMap.adjoint_inner_left]

private lemma coordSub_starProjection_eq (n : ℕ) (v : Hilb) :
    (coordSub n).starProjection v =
      ∑ k : Fin n, (@inner ℂ Hilb _ (stdBasisVec k.1) v) • stdBasisVec k.1 := by
  let p : Hilb := ∑ k : Fin n, (@inner ℂ Hilb _ (stdBasisVec k.1) v) • stdBasisVec k.1
  have hp_mem : p ∈ coordSub n :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, rfl⟩)
  have horth : v - p ∈ (coordSub n)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun w _ => @inner ℂ Hilb _ w (v - p) = 0)
      ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hw
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_right]
    have hpj : @inner ℂ Hilb _ (stdBasisVec j.1) p = @inner ℂ Hilb _ (stdBasisVec j.1) v := by
      dsimp only [p]; rw [inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right]
        have h1 : @inner ℂ Hilb _ (stdBasisVec j.1) (stdBasisVec j.1) = 1 := by
          have hs := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ => ℂ) j.1 (1 : ℂ) (stdBasisVec j.1)
          change @inner ℂ Hilb _ (lp.single 2 j.1 (1 : ℂ)) (stdBasisVec j.1) = 1
          rw [hs]; simp [stdBasisVec]
        rw [h1, mul_one]
      · intro k _ hkj
        rw [inner_smul_right]
        have h0 : @inner ℂ Hilb _ (stdBasisVec j.1) (stdBasisVec k.1) = 0 := by
          have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
          have hs := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ℕ => ℂ) j.1 (1 : ℂ) (stdBasisVec k.1)
          simpa [stdBasisVec, lp.single_apply, Pi.single_eq_of_ne hne] using hs
        rw [h0, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hpj, sub_self]
  have h1 : (coordSub n).starProjection (v - p) = 0 :=
    (coordSub n).starProjection_apply_eq_zero_iff.mpr horth
  rw [map_sub, sub_eq_zero, Submodule.starProjection_eq_self_iff.mpr hp_mem] at h1
  exact h1

private lemma clmToMod_coordProj_finRank (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (n : ℕ) :
    IsModFinRank (clmToMod (ContinuousMap.const X (coordSub n).starProjection)) := by
  let e : Fin n → Mod X 0 := fun k => (ContinuousMap.const X (stdBasisVec k.1), Fin.elim0)
  refine ⟨n, e, e, fun w => Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)⟩
  change (coordSub n).starProjection (w.1 x) = (∑ k : Fin n, modSmul (modInner (e k) w) (e k)).1 x
  rw [coordSub_starProjection_eq, Prod.fst_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [modSmul, modInner, e]

private lemma clmToMod_proj_finRank {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (P : C(X, Hilb →L[ℂ] Hilb)) (hP : ∀ x, P x * P x = P x)
    (hfin : ∀ x, Module.Finite ℂ (projSub (P x))) :
    IsModFinRank (clmToMod P) := by
  classical
  have hloc := fun x => proj_local_finiteRank P hP hfin x
  choose r U ξ η hUo hxU hPeq using hloc
  obtain ⟨pts, hpts⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let k := Fintype.card pts
  let pt : Fin k ≃ pts := (Fintype.equivFin pts).symm
  let Ui : Fin k → Set X := fun i => U (pt i).1
  obtain ⟨ρ, K, hK, hρ0, hρsupp, hρsum⟩ := exists_partition_of_unity Ui
    (fun i => hUo (pt i).1)
    (fun x => by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hpts (Set.mem_univ x))
      exact ⟨pt.symm ⟨y, hy⟩, by simpa [Ui] using hxy⟩)
  let sq : Fin k → C(X, ℝ) := fun i =>
    ⟨fun x => Real.sqrt (ρ i x), Real.continuous_sqrt.comp (ρ i).continuous⟩
  have hsq0 : ∀ i x, x ∉ K i → sq i x = 0 := fun i x hx => by
    change Real.sqrt (ρ i x) = 0; rw [hρsupp i x hx, Real.sqrt_zero]
  let J : Type := Σ i : Fin k, Fin (r (pt i).1)
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let mkVec : (∀ i : Fin k, Fin (r (pt i).1) → C(Ui i, Hilb)) → Fin (Fintype.card J) → Mod X 0 :=
    fun fam idx =>
      let i := (eJ idx).1
      let j := (eJ idx).2
      (⟨fun x => if hx : x ∈ Ui i then (sq i x : ℂ) • fam i j ⟨x, hx⟩ else 0,
        continuous_glue_open_closed (hUo (pt i).1) (hK i).1 (hK i).2 _ (fun _ => 0)
          (((Complex.continuous_ofReal.comp ((sq i).continuous.comp continuous_subtype_val)).smul
            (fam i j).continuous).congr fun q => by simp [q.2])
          continuous_const
          (fun x hx => by by_cases h : x ∈ Ui i <;> simp [h, hsq0 i x hx])⟩,
       Fin.elim0)
  let a := mkVec fun i j => ξ (pt i).1 j
  let b := mkVec fun i j => η (pt i).1 j
  refine ⟨Fintype.card J, a, b, fun w => Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)⟩
  change P x (w.1 x) = (∑ idx : Fin (Fintype.card J), modSmul (modInner (b idx) w) (a idx)).1 x
  rw [Prod.fst_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  have hsumJ : (∑ idx : Fin (Fintype.card J), (modSmul (modInner (b idx) w) (a idx)).1 x) =
      ∑ i : Fin k, ∑ j : Fin (r (pt i).1),
        (modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm ⟨i, j⟩)) w x) •
        ((mkVec (fun i j => ξ (pt i).1 j) (eJ.symm ⟨i, j⟩)).1 x) := by
    have h1 := Equiv.sum_comp eJ fun p : J =>
      (modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm p)) w x) •
      ((mkVec (fun i j => ξ (pt i).1 j) (eJ.symm p)).1 x)
    let term : J → Hilb := fun p =>
      (modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm p)) w x) •
      ((mkVec (fun i j => ξ (pt i).1 j) (eJ.symm p)).1 x)
    have h0 : (∑ idx, (modSmul (modInner (b idx) w) (a idx)).1 x) = ∑ idx, term (eJ idx) :=
      Finset.sum_congr rfl fun idx _ => by
        dsimp only [term, a, b, modSmul, ContinuousMap.coe_mk]
        rw [Equiv.symm_apply_apply]
    exact h0.trans (h1.trans (Fintype.sum_sigma (f := term)))
  rw [hsumJ]
  have hterm : ∀ i : Fin k,
      (∑ j : Fin (r (pt i).1),
        (modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm ⟨i, j⟩)) w x) •
        ((mkVec (fun i j => ξ (pt i).1 j) (eJ.symm ⟨i, j⟩)).1 x)) =
      (ρ i x : ℂ) • P x (w.1 x) := fun i => by
    by_cases hx : x ∈ Ui i
    · have hinner : ∀ j : Fin (r (pt i).1),
          (modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm ⟨i, j⟩)) w x) •
          ((mkVec (fun i j => ξ (pt i).1 j) (eJ.symm ⟨i, j⟩)).1 x) =
          (ρ i x : ℂ) • ((@inner ℂ Hilb _ (η (pt i).1 j ⟨x, hx⟩) (w.1 x)) •
            ξ (pt i).1 j ⟨x, hx⟩) := fun j => by
        have hmk : ∀ (fam : (i : Fin k) → Fin (r (pt i).1) → C(Ui i, Hilb)),
            (mkVec fam (eJ.symm ⟨i, j⟩)).1 x = (sq i x : ℂ) • fam i j ⟨x, hx⟩ := fun fam => by
          dsimp only [mkVec, ContinuousMap.coe_mk]
          have : (if hx' : x ∈ Ui (eJ (eJ.symm ⟨i, j⟩)).1 then
              (sq (eJ (eJ.symm ⟨i, j⟩)).1 x : ℂ) •
                fam (eJ (eJ.symm ⟨i, j⟩)).1 (eJ (eJ.symm ⟨i, j⟩)).2 ⟨x, hx'⟩
              else 0) = (sq i x : ℂ) • fam i j ⟨x, hx⟩ := by
            rw [eJ.apply_symm_apply]; exact dif_pos hx
          exact this
        have hmi : modInner (mkVec (fun i j => η (pt i).1 j) (eJ.symm ⟨i, j⟩)) w x =
            (sq i x : ℂ) * @inner ℂ Hilb _ (η (pt i).1 j ⟨x, hx⟩) (w.1 x) := by
          simp only [modInner, ContinuousMap.coe_mk, Finset.univ_eq_empty, Finset.sum_empty,
            add_zero, hmk, inner_smul_left, Complex.conj_ofReal]
        have hsq : (sq i x : ℂ) * (sq i x : ℂ) = (ρ i x : ℂ) := by
          rw [← Complex.ofReal_mul]; exact congrArg _ (Real.mul_self_sqrt (hρ0 i x))
        rw [hmi, hmk (fun i j => ξ (pt i).1 j), smul_smul, mul_right_comm, hsq, ← smul_smul]
      simp_rw [hinner, ← Finset.smul_sum, ← hPeq (pt i).1 ⟨x, hx⟩ (w.1 x)]
    · have hxK : x ∉ K i := fun h => hx ((hK i).2 h)
      rw [hρsupp i x hxK, Complex.ofReal_zero, zero_smul]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [mkVec, hx]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hρsum x, Complex.ofReal_one, one_smul]

private lemma induced_existsUnique_and_comm {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (T : C(X, FredholmOp)) :
    (∃! S : ExelFredholmOp X, IsInducedOp T S.1) ∧
    ∀ (S : ExelFredholmOp X), IsInducedOp T S.1 →
      ∃ r : ExelRegularization S.1,
        projClass r.kerMod - projClass r.cokerMod =
        swanHom X (ajIndex_exists T).choose := by
  obtain ⟨n, htrans⟩ := exists_uniform_coordSub T
  obtain ⟨R, P, hSR, _, hRSR, hSRS, hPdef, hP, _, hPmem, hPfin⟩ :=
    moore_penrose_family T (coordSub n) htrans
  let PW : Hilb →L[ℂ] Hilb := (coordSub n).starProjection
  let QW : Hilb →L[ℂ] Hilb := 1 - PW
  obtain ⟨hPW_idem, _, hQW_idem, _, _, _, hQzero, hPfix, _⟩ := starProj_props (coordSub n)
  let TF : C(X, Hilb →L[ℂ] Hilb) := ⟨fun x => (T x).1, continuous_subtype_val.comp T.continuous⟩
  let SF : C(X, Hilb →L[ℂ] Hilb) :=
    ⟨fun x => QW * (T x).1, continuous_const.mul TF.continuous⟩
  let PWF : C(X, Hilb →L[ℂ] Hilb) := ContinuousMap.const X PW
  let Tm : ModHom X 0 0 := clmToMod TF
  let Sm : ModHom X 0 0 := clmToMod SF
  let Rm : ModHom X 0 0 := clmToMod R
  let PWm : ModHom X 0 0 := clmToMod PWF
  let Pm : ModHom X 0 0 := clmToMod P
  have hPW_fin : IsModFinRank PWm := clmToMod_coordProj_finRank X n
  have hP_fin : IsModFinRank Pm := clmToMod_proj_finRank P hP hPfin
  have h1RS : IsModFinRank ((ModHom.id X 0).sub (Rm.comp Sm)) := by
    obtain ⟨k, a, b, hPeq⟩ := hP_fin
    refine ⟨k, a, b, fun w => ?_⟩
    rw [← hPeq w]
    refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)
    change w.1 x - R x ((QW * (T x).1) (w.1 x)) = P x (w.1 x)
    rw [hPdef x]; rfl
  have h1SR : IsModFinRank ((ModHom.id X 0).sub (Sm.comp Rm)) := by
    obtain ⟨k, a, b, hPWeq⟩ := hPW_fin
    refine ⟨k, a, b, fun w => ?_⟩
    rw [← hPWeq w]
    refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)
    change w.1 x - (QW * (T x).1) (R x (w.1 x)) = PW (w.1 x)
    have := DFunLike.congr_fun (hSR x) (w.1 x)
    change (QW * (T x).1) (R x (w.1 x)) = w.1 x - PW (w.1 x) at this
    rw [this]; abel
  have hSfred : IsModFredholm Sm := ⟨Rm, h1RS.isCompact, h1SR.isCompact⟩
  have hTS_fin : IsModFinRank (Sm.sub Tm) := by
    obtain ⟨k, a, b, heq⟩ := hPW_fin.comp_right Tm
    refine ⟨k, fun j => -a j, b, fun w => ?_⟩
    have h1 : (Sm.sub Tm).toFun w = -(PWm.comp Tm).toFun w :=
      Prod.ext (ContinuousMap.ext fun x => by
        change (T x).1 (w.1 x) - PW ((T x).1 (w.1 x)) - (T x).1 (w.1 x) =
          -PW ((T x).1 (w.1 x)); abel) (funext fun i => Fin.elim0 i)
    rw [h1, heq w]; simp only [modFinSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      Prod.ext (ContinuousMap.ext fun x => (smul_neg _ _).symm) (funext fun i => Fin.elim0 i)
  have hTfred : IsModFredholm Tm := by
    have h1RT : IsModFinRank ((ModHom.id X 0).sub (Rm.comp Tm)) := by
      obtain ⟨k, a, b, heq⟩ := h1RS.sub ((hPW_fin.comp_right Tm).comp_left Rm)
      refine ⟨k, a, b, fun w => ?_⟩
      rw [← heq w]; refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)
      change w.1 x - R x ((T x).1 (w.1 x)) =
        (w.1 x - R x ((T x).1 (w.1 x) - PW ((T x).1 (w.1 x)))) - R x (PW ((T x).1 (w.1 x)))
      rw [map_sub]; abel
    have h1TR : IsModFinRank ((ModHom.id X 0).sub (Tm.comp Rm)) := by
      obtain ⟨k, a, b, heq⟩ := h1SR.sub ((hPW_fin.comp_right Tm).comp_right Rm)
      refine ⟨k, a, b, fun w => ?_⟩
      rw [← heq w]; refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)
      change w.1 x - (T x).1 (R x (w.1 x)) =
        (w.1 x - ((T x).1 (R x (w.1 x)) - PW ((T x).1 (R x (w.1 x))))) -
          PW ((T x).1 (R x (w.1 x)))
      abel
    exact ⟨Rm, h1RT.isCompact, h1TR.isCompact⟩
  let Text : AdjOp X := (extAdjEquiv X 0).symm Tm
  have hText_eq : extAdjEquiv X 0 Text = Tm := (extAdjEquiv X 0).apply_symm_apply Tm
  let Tfh : ExelFredholmOp X := ⟨Text, by rw [isExtFredholm_iff, hText_eq]; exact hTfred⟩
  have hTind : IsInducedOp T Text := fun ξ x =>
    ⟨stdSeq_memℓp ξ x, fun _ => rfl⟩
  have huniq : ∀ S : ExelFredholmOp X, IsInducedOp T S.1 → S = Tfh := by
    intro S hS
    apply Subtype.ext
    have hto : S.1.toFun = Text.toFun := by
      funext w
      refine Prod.ext (Subtype.ext (funext fun k => ContinuousMap.ext fun x => ?_))
        (funext fun i => Fin.elim0 i)
      obtain ⟨hξ, hk⟩ := hS w.1 x
      have hw : w = (w.1, Fin.elim0) := Prod.ext rfl (funext fun i => Fin.elim0 i)
      have hlp : (⟨fun j => w.1.1 j x, hξ⟩ : Hilb) = ⟨fun j => w.1.1 j x, stdSeq_memℓp w.1 x⟩ :=
        lp.ext rfl
      rw [hw, hk k, hlp]; rfl
    have hadj : S.1.adjFun = Text.adjFun := by
      funext u
      apply (extEquiv X 0).injective
      refine sub_eq_zero.mp (modInner_self_eq_zero ?_)
      have hsame : ∀ v : Mod X 0,
          modInner (extEquiv X 0 (S.1.adjFun u) - extEquiv X 0 (Text.adjFun u)) v = 0 := fun v => by
        rw [modInner_sub_left]
        have h1 := (S.1.is_adjoint u ((extEquiv X 0).symm v)
          (modInner (extEquiv X 0 (S.1.adjFun u)) v)).mpr
          (by rw [hasExtInner_iff, (extEquiv X 0).apply_symm_apply])
        have h2 := (Text.is_adjoint u ((extEquiv X 0).symm v)
          (modInner (extEquiv X 0 (Text.adjFun u)) v)).mpr
          (by rw [hasExtInner_iff, (extEquiv X 0).apply_symm_apply])
        rw [hto] at h1
        rw [tendsto_nhds_unique h1 h2, sub_self]
      exact hsame _
    cases S with
    | mk S1 hSf =>
      cases S1; dsimp only at hto hadj; subst hto; subst hadj; rfl
  refine ⟨⟨Tfh, hTind, huniq⟩, fun S hS => ?_⟩
  have hSeq := huniq S hS; subst hSeq
  -- Construct `m = 0` Exel regularization `Sext` of `Text` with `ker = Γ(E_P)` and `coker = Γ(X × W_n)`
  let Sext : AdjOp X := (extAdjEquiv X 0).symm Sm
  have hSext_eq : extAdjEquiv X 0 Sext = Sm := (extAdjEquiv X 0).apply_symm_apply Sm
  let EP : ComplexVecBundle X := projBundle P hP hPfin
  let EW : ComplexVecBundle X := constProjBundle X (coordSub n)
  have hker : IsKernelModule Sext (sectionFGProj EP) := by
    rw [isKernelModule_iff, hSext_eq]
    refine ⟨LinearEquiv.ofBijective (M₂ := LinearMap.ker Sm.toCModLin)
      { toFun := fun s : SectionSpace EP =>
          have hd : Continuous (fun x : X => (s.1 x).down.1) :=
            continuous_snd.comp
              (@Continuous.comp X (Σ x, EP.Fiber x) _ _ (projBundleTop P) _ _ _
                (@continuous_induced_dom _ _
                  (fun p : Σ x, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1)) _) s.2)
          ⟨⟨(⟨fun x => (s.1 x).down.1, hd⟩, Fin.elim0)⟩, congrArg CMod.mk <|
            Prod.ext (ContinuousMap.ext fun x =>
              (hQzero _).mpr ((hPmem x _).mp (s.1 x).down.2)) (funext fun i => Fin.elim0 i)⟩
        map_add' := fun _ _ => Subtype.ext (congrArg CMod.mk (Prod.ext
          (ContinuousMap.ext fun _ => rfl) (funext fun i => Fin.elim0 i)))
        map_smul' := fun _ _ => Subtype.ext (congrArg CMod.mk (Prod.ext
          (ContinuousMap.ext fun _ => rfl) (funext fun i => Fin.elim0 i))) }
      ⟨fun s₁ s₂ h => Subtype.ext (funext fun x => ULift.ext _ _ (Subtype.ext <|
          congrArg (fun z : {u : CMod X 0 // _} => z.1.1.1 x) h)),
       fun ⟨⟨v⟩, hv⟩ => by
         have hmem : ∀ x, v.1 x ∈ projSub (P x) := fun x =>
           (hPmem x _).mpr ((hQzero _).mp
             (congrArg (fun p : Mod X 0 => p.1 x) (congrArg CMod.val hv)))
         refine ⟨⟨fun x => ULift.up ⟨v.1 x, hmem x⟩,
           (continuous_induced_rng (f := fun p : Σ x, ULift.{u} (projSub (P x)) => (p.1, p.2.down.1))).mpr (continuous_id.prodMk v.1.continuous)⟩,
           Subtype.ext (congrArg CMod.mk (Prod.ext rfl (funext fun i => Fin.elim0 i)))⟩⟩⟩
  have hcok : IsCokernelModule Sext (sectionFGProj EW) := by
    rw [isCokernelModule_iff, hSext_eq]
    have hWmem : ∀ v : Hilb, v ∈ projSub PW ↔ v ∈ coordSub n :=
      fun v => (mem_projSub_iff hPW_idem v).trans (hPfix v)
    let π : CMod X 0 →ₗ[C(X, ℂ)] SectionSpace EW :=
      { toFun := fun u =>
          ⟨fun x => ULift.up ⟨PW (u.1.1 x), ⟨u.1.1 x, rfl⟩⟩,
           (continuous_induced_rng (f := fun p : Σ x, ULift.{u} (projSub PW) => (p.1, p.2.down.1))).mpr
             (continuous_id.prodMk (PW.continuous.comp u.1.1.continuous))⟩
        map_add' := fun u v => Subtype.ext (funext fun x =>
          ULift.ext _ _ (Subtype.ext (map_add PW (u.1.1 x) (v.1.1 x))))
        map_smul' := fun f u => Subtype.ext (funext fun x =>
          ULift.ext _ _ (Subtype.ext (map_smul PW (f x) (u.1.1 x)))) }
    refine ⟨π, fun s => ?_, Submodule.ext fun ⟨u⟩ => ?_⟩
    · have hd : Continuous (fun x : X => (s.1 x).down.1) :=
        continuous_snd.comp
          (@Continuous.comp X (Σ x, EW.Fiber x) _ _
            (projBundleTop (ContinuousMap.const X PW)) _ _ _
            (@continuous_induced_dom _ _
              (fun p : Σ x, ULift.{u} (projSub PW) => (p.1, p.2.down.1)) _) s.2)
      refine ⟨⟨(⟨fun x => (s.1 x).down.1, hd⟩, Fin.elim0)⟩,
        Subtype.ext (funext fun x => ULift.ext _ _ (Subtype.ext <|
          (mem_projSub_iff hPW_idem _).mp (s.1 x).down.2))⟩
    · simp only [LinearMap.mem_range]
      refine ⟨fun hu => ⟨⟨Rm.toFun u⟩, congrArg CMod.mk ?_⟩, fun ⟨⟨w⟩, hw⟩ => ?_⟩
      · refine Prod.ext (ContinuousMap.ext fun x => ?_) (funext fun i => Fin.elim0 i)
        have hpx : PW (u.1 x) = 0 :=
          congrArg (fun s : SectionSpace EW => (s.1 x).down.1) hu
        have hsr := DFunLike.congr_fun (hSR x) (u.1 x)
        change (QW * (T x).1) (R x (u.1 x)) = u.1 x - PW (u.1 x) at hsr
        rwa [hpx, sub_zero] at hsr
      · apply Subtype.ext; funext x; apply ULift.ext; apply Subtype.ext
        have hwx : QW ((T x).1 (w.1 x)) = u.1 x :=
          congrArg (fun p : Mod X 0 => p.1 x) (congrArg CMod.val hw)
        change PW (u.1 x) = 0
        rw [← hwx]
        change PW ((T x).1 (w.1 x) - PW ((T x).1 (w.1 x))) = 0
        rw [map_sub, show PW (PW ((T x).1 (w.1 x))) = PW ((T x).1 (w.1 x)) from
          DFunLike.congr_fun hPW_idem _, sub_self]
  let reg : ExelRegularization Tfh.1 :=
    { m := 0
      regOp := Sext
      isFredholm := by rw [isExtFredholm_iff, hSext_eq]; exact hSfred
      isRegular := ⟨(extAdjEquiv X 0).symm Rm,
        fun w => by
          apply (extEquiv X 0).injective
          simp only [Sext, extAdjEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
          exact Prod.ext (ContinuousMap.ext fun x => DFunLike.congr_fun (hSRS x) _)
            (funext fun i => Fin.elim0 i),
        fun w => by
          apply (extEquiv X 0).injective
          simp only [Sext, extAdjEquiv, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
          exact Prod.ext (ContinuousMap.ext fun x => DFunLike.congr_fun (hRSR x) _)
            (funext fun i => Fin.elim0 i)⟩
      isPerturbation := by
        rw [isCompactPerturbation_iff, hSext_eq, hText_eq]
        have hpad : ∀ w, (modPad0 Tm 0).toFun w = Tm.toFun w :=
          fun w => Prod.ext rfl (funext fun i => Fin.elim0 i)
        intro ε hε; obtain ⟨K, hK, hKb⟩ := hTS_fin.isCompact ε hε
        exact ⟨K, hK, hKb.1, fun w => by
          change modNorm ((Sm.toFun w - (modPad0 Tm 0).toFun w) - K.toFun w) ≤ _
          rw [hpad w]; exact hKb.2 w⟩
      kerMod := sectionFGProj EP
      isKernel := hker
      cokerMod := sectionFGProj EW
      isCokernel := hcok }
  refine ⟨reg, ?_⟩
  have haj : (ajIndex_exists T).choose = bundleClass EP - bundleClass EW := by
    let d := ajDatumOfTransverse T (coordSub n) htrans
    exact (ajIndex_unique (ajIndex_exists T).choose_spec ⟨d, rfl⟩).trans
      (ajDatum_eq_canonical d P hP hPfin hPmem)
  change projClass (sectionFGProj EP) - projClass (sectionFGProj EW) =
    swanHom X (ajIndex_exists T).choose
  rw [haj, map_sub, swanHom_bundleClass, swanHom_bundleClass]

end OMA.P_mo_435239

theorem OMA.solution : type_of% @OMA.S_mo_435239.main := by
  intro X _ _ _
  refine ⟨fun T => (OMA.P_mo_435239.induced_existsUnique_and_comm T).1,
    OMA.P_mo_435239.existsUnique_indAJ X,
    OMA.P_mo_435239.existsUnique_indExel X,
    OMA.P_mo_435239.existsUnique_swanHom X,
    ?_⟩
  intro indAJ indExel swan hindAJ hindExel hswan
  have hswan_eq : swan = OMA.P_mo_435239.swanHom X :=
    (OMA.P_mo_435239.existsUnique_swanHom X).unique hswan
      (fun E => ⟨OMA.P_mo_435239.sectionFGProj E, OMA.P_mo_435239.sectionFGProj_isSection E,
        OMA.P_mo_435239.swanHom_bundleClass E⟩)
  have hsq : ∀ (T : C(X, OMA.S_mo_435239.FredholmOp))
      (S : OMA.S_mo_435239.ExelFredholmOp X),
      OMA.S_mo_435239.IsInducedOp T S.1 →
      indExel S = swan (indAJ (OMA.S_mo_435239.homotopyClass T)) := by
    intro T S hS
    obtain ⟨r₀, hr₀⟩ := (OMA.P_mo_435239.induced_existsUnique_and_comm T).2 S hS
    obtain ⟨r₁, hr₁⟩ := hindExel S
    have hex : indExel S =
        OMA.S_mo_435239.projClass r₀.kerMod - OMA.S_mo_435239.projClass r₀.cokerMod :=
      hr₁.trans (OMA.P_mo_435239.exel_reg_unique S.1 r₁ r₀)
    have haj : indAJ (OMA.S_mo_435239.homotopyClass T) =
        (OMA.P_mo_435239.ajIndex_exists T).choose :=
      OMA.P_mo_435239.ajIndex_unique (hindAJ T) (OMA.P_mo_435239.ajIndex_exists T).choose_spec
    rw [hex, hr₀, hswan_eq, haj]
  let pickS : C(X, OMA.S_mo_435239.FredholmOp) → OMA.S_mo_435239.ExelFredholmOp X :=
    fun T => (OMA.P_mo_435239.induced_existsUnique_and_comm T).1.choose
  have hpick : ∀ T, OMA.S_mo_435239.IsInducedOp T (pickS T).1 :=
    fun T => (OMA.P_mo_435239.induced_existsUnique_and_comm T).1.choose_spec.1
  let hatMap : OMA.S_mo_435239.FredholmHomotopyClasses X →
      OMA.S_mo_435239.ExelClasses indExel :=
    Quotient.lift (fun T => OMA.S_mo_435239.exelClass indExel (pickS T)) fun T₁ T₂ h12 => by
      apply Quotient.sound
      change indExel (pickS T₁) = indExel (pickS T₂)
      have hc : OMA.S_mo_435239.homotopyClass T₁ = OMA.S_mo_435239.homotopyClass T₂ :=
        Quotient.sound h12
      rw [hsq T₁ (pickS T₁) (hpick T₁), hsq T₂ (pickS T₂) (hpick T₂), hc]
  refine ⟨hatMap, fun T S hS => ?_, fun c => Quotient.inductionOn c fun T => ?_⟩
  · apply Quotient.sound
    change indExel (pickS T) = indExel S
    rw [hsq T (pickS T) (hpick T), hsq T S hS]
  · exact hsq T (pickS T) (hpick T)
