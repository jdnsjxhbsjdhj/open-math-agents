import OMAStatements.S_mo_448252
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA

noncomputable local instance instGradedRingMvPoly {ι R : Type*} [CommSemiring R] :
    GradedRing (MvPolynomial.homogeneousSubmodule ι R) :=
  MvPolynomial.gradedAlgebra

private def hlocValHom {ι A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ι → σ) [DecidableEq ι] [AddCommMonoid ι] [GradedRing 𝒜] (x : A) :
    HomogeneousLocalization.Away 𝒜 x →+* Localization.Away x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

private lemma away_lift_val_mk {ι A σ R : Type*} [CommRing A] [CommRing R]
    [SetLike σ A] [AddSubgroupClass σ A] [AddCommMonoid ι] [DecidableEq ι]
    (𝒜 : ι → σ) [GradedRing 𝒜] (x : A) (g : A →+* R) (hu : IsUnit (g x))
    (d : ι) (a : 𝒜 d) (q : 𝒜 d) (hqm : (q : A) ∈ Submonoid.powers x) :
    IsLocalization.Away.lift x (g := g) hu
        (HomogeneousLocalization.val (HomogeneousLocalization.mk ⟨d, a, q, hqm⟩)) * g q =
      g a := by
  let L : Localization.Away x →+* R := IsLocalization.Away.lift x (g := g) hu
  have hq : L (algebraMap A (Localization.Away x) (q : A)) = g q :=
    IsLocalization.Away.lift_eq x hu (q : A)
  have ha : L (algebraMap A (Localization.Away x) (a : A)) = g a :=
    IsLocalization.Away.lift_eq x hu (a : A)
  have hmk : HomogeneousLocalization.val (HomogeneousLocalization.mk ⟨d, a, q, hqm⟩) *
      algebraMap A (Localization.Away x) (q : A) =
      algebraMap A (Localization.Away x) (a : A) := by
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec (M := Submonoid.powers x) (Localization.Away x) (a : A) ⟨(q : A),
      hqm⟩
  change L _ * g q = g a
  rw [← hq, ← map_mul L, hmk, ha]

open AlgebraicGeometry in
private noncomputable def specIsoOfRingEquiv.{u} {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of S) where
  hom := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of R)
    ext x; exact e.symm_apply_apply x
  inv_hom_id := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of S)
    ext x; exact e.apply_symm_apply x

open AlgebraicGeometry in
private lemma specIsoOfRingEquiv_hom.{u} {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (specIsoOfRingEquiv e).hom = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := rfl

open AlgebraicGeometry in
private lemma specIsoOfRingEquiv_inv.{u} {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (specIsoOfRingEquiv e).inv = Spec.map (CommRingCat.ofHom e.toRingHom) := rfl

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_mo_448252

/-! ### Section 1: General topology, Krull dimension, normality, and birational section lemmas -/

private noncomputable def schemeIsoToHomeo {X Y : Scheme.{u}} (e : X ≅ Y) : X ≃ₜ Y :=
  TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)

private lemma univ_isIrreducible_of_set {A : Type*} [TopologicalSpace A] {S : Set A}
    (hS : IsIrreducible S) : IsIrreducible (Set.univ : Set S) := by
  refine ⟨⟨⟨hS.nonempty.choose, hS.nonempty.choose_spec⟩, trivial⟩, ?_⟩
  intro U V hU hV ⟨⟨x₁, hx₁⟩, _, h1⟩ ⟨⟨x₂, hx₂⟩, _, h2⟩
  rw [isOpen_induced_iff] at hU hV
  obtain ⟨G₁, hG₁, rfl⟩ := hU
  obtain ⟨G₂, hG₂, rfl⟩ := hV
  obtain ⟨z, hzS, hz1, hz2⟩ := hS.2 G₁ G₂ hG₁ hG₂ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
  exact ⟨⟨z, hzS⟩, trivial, hz1, hz2⟩

private lemma preirred_closed_union {A : Type*} [TopologicalSpace A] {S F₁ F₂ : Set A}
    (hS : IsPreirreducible S) (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hsub : S ⊆ F₁ ∪ F₂) :
    S ⊆ F₁ ∨ S ⊆ F₂ := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x₁, hx₁, hn₁⟩, ⟨x₂, hx₂, hn₂⟩⟩ := h
  obtain ⟨z, hz, hz₁, hz₂⟩ :=
    hS F₁ᶜ F₂ᶜ hF₁.isOpen_compl hF₂.isOpen_compl ⟨x₁, hx₁, hn₁⟩ ⟨x₂, hx₂, hn₂⟩
  exact (hsub hz).elim hz₁ hz₂

private lemma preirred_of_closed_union {A : Type*} [TopologicalSpace A] {S : Set A}
    (h : ∀ F₁ F₂ : Set A, IsClosed F₁ → IsClosed F₂ → S ⊆ F₁ ∪ F₂ → S ⊆ F₁ ∨ S ⊆ F₂) :
    IsPreirreducible S := by
  intro U₁ U₂ hU₁ hU₂ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
  by_contra hemp
  have hsub : S ⊆ U₁ᶜ ∪ U₂ᶜ := fun z hz => by
    by_cases hz1 : z ∈ U₁
    · exact Or.inr (fun hz2 => hemp ⟨z, hz, hz1, hz2⟩)
    · exact Or.inl hz1
  rcases h U₁ᶜ U₂ᶜ hU₁.isClosed_compl hU₂.isClosed_compl hsub with hle1 | hle2
  · exact hle1 hx₁ h1
  · exact hle2 hx₂ h2

private noncomputable def irredClosedsOrderIso {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) : IrreducibleCloseds A ≃o IrreducibleCloseds B where
  toFun C := ⟨e '' C.carrier, C.isIrreducible'.image e e.continuous.continuousOn,
    e.isClosed_image.mpr C.isClosed'⟩
  invFun D := ⟨e.symm '' D.carrier, D.isIrreducible'.image e.symm e.symm.continuous.continuousOn,
    e.symm.isClosed_image.mpr D.isClosed'⟩
  left_inv C := IrreducibleCloseds.ext (by
    change e.symm '' (e '' C.carrier) = C.carrier; ext x; simp)
  right_inv D := IrreducibleCloseds.ext (by
    change e '' (e.symm '' D.carrier) = D.carrier; ext y; simp)
  map_rel_iff' := by
    intro C₁ C₂
    change e '' C₁.carrier ⊆ e '' C₂.carrier ↔ C₁.carrier ⊆ C₂.carrier
    exact Set.image_subset_image_iff e.injective

private lemma topologicalKrullDim_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) : topologicalKrullDim A = topologicalKrullDim B :=
  Order.krullDim_eq_of_orderIso (irredClosedsOrderIso e)

private lemma topologicalKrullDim_singleton {A : Type*} [TopologicalSpace A] (a : A) :
    topologicalKrullDim ({a} : Set A) = 0 := by
  change Order.krullDim (IrreducibleCloseds ({a} : Set A)) = 0
  let _ : Unique (IrreducibleCloseds ({a} : Set A)) :=
    { default := ⟨Set.univ, univ_isIrreducible_of_set isIrreducible_singleton, isClosed_univ⟩
      uniq := fun C => IrreducibleCloseds.ext (by
        obtain ⟨⟨x, hx⟩, hmem⟩ := C.isIrreducible'.nonempty
        ext ⟨y, hy⟩
        rw [Set.mem_singleton_iff] at hx hy
        subst hx; subst hy
        exact ⟨fun _ => trivial, fun _ => hmem⟩) }
  exact Order.krullDim_eq_zero_of_unique

private lemma length_le_topKrullDim {A : Type*} [TopologicalSpace A]
    (q : LTSeries (IrreducibleCloseds A)) :
    ((q.length : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim A := by
  change ((q.length : ℕ∞) : WithBot ℕ∞) ≤
    iSup (fun p : LTSeries (IrreducibleCloseds A) => ((p.length : ℕ∞) : WithBot ℕ∞))
  exact le_iSup (fun p : LTSeries (IrreducibleCloseds A) => ((p.length : ℕ∞) : WithBot ℕ∞)) q

private lemma topKrullDim_le_of_forall {A : Type*} [TopologicalSpace A] {b : WithBot ℕ∞}
    (h : ∀ p : LTSeries (IrreducibleCloseds A), ((p.length : ℕ) : WithBot ℕ∞) ≤ b) :
    topologicalKrullDim A ≤ b := by
  change iSup (fun p : LTSeries (IrreducibleCloseds A) => ((p.length : ℕ∞) : WithBot ℕ∞)) ≤ b
  exact iSup_le h

private lemma topologicalKrullDim_le_of_open_cover {A : Type*} [TopologicalSpace A]
    {ι : Type*} (U : ι → Set A) (hUo : ∀ i, IsOpen (U i)) (hcov : ∀ x : A, ∃ i, x ∈ U i)
    (d : ℕ) (hdim : ∀ i, topologicalKrullDim (U i) ≤ (d : WithBot ℕ∞)) :
    topologicalKrullDim A ≤ (d : WithBot ℕ∞) := by
  refine topKrullDim_le_of_forall (fun p => ?_)
  obtain ⟨x₀, hx₀⟩ := (p 0).isIrreducible'.nonempty
  obtain ⟨i, hi⟩ := hcov x₀
  have hmem : ∀ a : Fin (p.length + 1), x₀ ∈ (p a).carrier :=
    fun a => p.monotone (Fin.zero_le a) hx₀
  let qFun : Fin (p.length + 1) → IrreducibleCloseds (U i) := fun a =>
    { carrier := ((↑) : U i → A) ⁻¹' (p a).carrier
      isIrreducible' := by
        refine ⟨⟨⟨x₀, hi⟩, hmem a⟩, ?_⟩
        refine preirred_of_closed_union (fun F₁ F₂ hF₁ hF₂ hsub => ?_)
        rw [isClosed_induced_iff] at hF₁ hF₂
        obtain ⟨G₁, hG₁, rfl⟩ := hF₁
        obtain ⟨G₂, hG₂, rfl⟩ := hF₂
        have hpa : (p a).carrier ⊆ (G₁ ∪ (U i)ᶜ) ∪ G₂ := by
          intro y hy
          by_cases hyU : y ∈ U i
          · rcases hsub (show (⟨y, hyU⟩ : U i) ∈ _ from hy) with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
          · exact Or.inl (Or.inr hyU)
        rcases preirred_closed_union (p a).isIrreducible'.2
            (hG₁.union (hUo i).isClosed_compl) hG₂ hpa with h1 | h2
        · left; intro ⟨y, hyU⟩ hy
          exact (h1 hy).resolve_right (fun hn => hn hyU)
        · right; intro ⟨y, _⟩ hy; exact h2 hy
      isClosed' := (p a).isClosed'.preimage continuous_subtype_val }
  have hqStrict : StrictMono qFun := by
    intro a b hab
    have hle : qFun a ≤ qFun b := fun ⟨_, _⟩ hy => p.monotone hab.le hy
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have hpb : (p b).carrier ⊆ (p a).carrier ∪ (U i)ᶜ := by
      intro y hy
      by_cases hyU : y ∈ U i
      · have hmem' : (⟨y, hyU⟩ : U i) ∈ (qFun b).carrier := hy
        have hmem'' : (⟨y, hyU⟩ : U i) ∈ (qFun a).carrier := by
          have := congr_arg IrreducibleCloseds.carrier heq
          rwa [this]
        exact Or.inl hmem''
      · exact Or.inr hyU
    rcases preirred_closed_union (p b).isIrreducible'.2
        (p a).isClosed' (hUo i).isClosed_compl hpb with h1 | h2
    · exact (not_le_of_gt (p.strictMono hab)) h1
    · exact h2 (hmem b) hi
  let q : LTSeries (IrreducibleCloseds (U i)) :=
    { length := p.length, toFun := qFun, step := fun a => hqStrict Fin.castSucc_lt_succ }
  exact le_trans (length_le_topKrullDim q) (hdim i)

private lemma topologicalKrullDim_eq_of_open_cover {A : Type*} [TopologicalSpace A]
    {ι : Type*} [Nonempty ι] (U : ι → Set A) (hUo : ∀ i, IsOpen (U i))
    (hcov : ∀ x : A, ∃ i, x ∈ U i) (d : ℕ)
    (hdim : ∀ i, topologicalKrullDim (U i) = (d : WithBot ℕ∞)) :
    topologicalKrullDim A = (d : WithBot ℕ∞) := by
  refine le_antisymm
    (topologicalKrullDim_le_of_open_cover U hUo hcov d (fun i => (hdim i).le)) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← hdim i₀]
  exact topologicalKrullDim_subspace_le A (U i₀)

private lemma eq_of_irred_closed_subset_of_dim_eq {A : Type*} [TopologicalSpace A]
    {D E : Set A} (hDc : IsClosed D) (hDi : IsIrreducible D)
    (hEi : IsIrreducible E) (hsub : D ⊆ E) (d : ℕ)
    (hDdim : topologicalKrullDim D = (d : WithBot ℕ∞))
    (hEdim : topologicalKrullDim E = (d : WithBot ℕ∞)) : D = E := by
  by_contra hne
  obtain ⟨z, hzE, hzD⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hsub hne)
  obtain ⟨p, hp⟩ : ∃ p : LTSeries (IrreducibleCloseds D), p.length = d := by
    by_contra hall
    cases d with
    | zero =>
      let p0 : LTSeries (IrreducibleCloseds D) :=
        { length := 0
          toFun := fun _ => ⟨Set.univ, univ_isIrreducible_of_set hDi, isClosed_univ⟩
          step := fun a => Fin.elim0 a }
      exact hall ⟨p0, rfl⟩
    | succ m =>
      have hm : topologicalKrullDim D ≤ (m : WithBot ℕ∞) := by
        refine topKrullDim_le_of_forall (fun q => ?_)
        have hql : ((q.length : ℕ) : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) :=
          le_trans (length_le_topKrullDim q) hDdim.le
        have hln : q.length ≤ m + 1 := by exact_mod_cast hql
        have hlne : q.length ≠ m + 1 := fun h => hall ⟨q, h⟩
        have hlm : q.length ≤ m := by omega
        exact_mod_cast hlm
      rw [hDdim] at hm
      have : m + 1 ≤ m := by exact_mod_cast hm
      omega
  let emb : D → E := fun x => ⟨x.1, hsub x.2⟩
  have hemb_cont : Continuous emb := continuous_subtype_val.subtype_mk _
  have hemb_inj : Function.Injective emb := fun a b hab =>
    Subtype.ext (congr_arg (fun t : E => t.1) hab)
  have hemb_closed : ∀ F : Set D, IsClosed F → IsClosed (emb '' F) := by
    intro F hF
    rw [isClosed_induced_iff] at hF ⊢
    obtain ⟨G, hG, rfl⟩ := hF
    refine ⟨G ∩ D, hG.inter hDc, ?_⟩
    ext ⟨y, hyE⟩
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, emb, Subtype.mk.injEq]
    exact ⟨fun ⟨hyG, hyD⟩ => ⟨⟨y, hyD⟩, hyG, rfl⟩,
      fun ⟨⟨_, hxD⟩, hxG, hxy⟩ => ⟨hxy ▸ hxG, hxy ▸ hxD⟩⟩
  let topE : IrreducibleCloseds E := ⟨Set.univ, univ_isIrreducible_of_set hEi, isClosed_univ⟩
  let mapIC : IrreducibleCloseds D → IrreducibleCloseds E := fun C =>
    ⟨emb '' C.carrier, C.isIrreducible'.image emb hemb_cont.continuousOn,
      hemb_closed C.carrier C.isClosed'⟩
  let qFun : Fin (p.length + 2) → IrreducibleCloseds E := fun i =>
    if hi : i.1 < p.length + 1 then mapIC (p ⟨i.1, hi⟩) else topE
  let q : LTSeries (IrreducibleCloseds E) :=
    { length := p.length + 1
      toFun := qFun
      step := fun i => by
        by_cases hi : i.1 + 1 < p.length + 1
        · have hi0 : i.1 < p.length + 1 := by omega
          simp only [qFun, Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
          have hstep : p ⟨i.1, hi0⟩ < p ⟨i.1 + 1, hi⟩ :=
            p.strictMono (show (⟨i.1, hi0⟩ : Fin (p.length + 1)) < ⟨i.1 + 1, hi⟩ from
              Nat.lt_succ_self i.1)
          refine lt_of_le_of_ne (Set.image_mono hstep.le) (fun heq => hstep.ne ?_)
          have hcar : emb '' (p ⟨i.1, hi0⟩).carrier = emb '' (p ⟨i.1 + 1, hi⟩).carrier := heq
          exact IrreducibleCloseds.ext ((Set.image_eq_image hemb_inj).mp hcar)
        · have hi0 : i.1 < p.length + 1 := i.2
          simp only [qFun, Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
          refine lt_of_le_of_ne (Set.subset_univ _) (fun heq => ?_)
          have hcar : (mapIC (p ⟨i.1, hi0⟩)).carrier = Set.univ := heq
          have hmem : (⟨z, hzE⟩ : E) ∈ (mapIC (p ⟨i.1, hi0⟩)).carrier := by
            rw [hcar]; trivial
          rcases hmem with ⟨⟨w, hwD⟩, -, hw⟩
          have hwz : w = z := congr_arg (fun t : E => t.1) hw
          exact hzD (hwz ▸ hwD) }
  have hqle : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
    le_trans (length_le_topKrullDim q) hEdim.le
  have hbad : p.length + 1 ≤ d := by exact_mod_cast hqle
  omega

private lemma eq_singleton_of_irred_closed_dim_le_zero {A : Type*} [TopologicalSpace A]
    [QuasiSober A] [T0Space A] {Z : Set A} (hZc : IsClosed Z) (hZi : IsIrreducible Z)
    (hdim : topologicalKrullDim Z ≤ 0) : ∃ y : A, Z = {y} := by
  obtain ⟨η, hηspec⟩ := QuasiSober.sober hZi hZc
  have hgen : closure ({η} : Set A) = Z := hηspec.def
  have hηZ : η ∈ Z := by rw [← hgen]; exact subset_closure (Set.mem_singleton η)
  refine ⟨η, ?_⟩
  ext y
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hyZ => ?_, fun hy => hy ▸ hηZ⟩
  by_contra hne
  let C₀ : IrreducibleCloseds Z :=
    { carrier := ((↑) : Z → A) ⁻¹' closure {y}
      isIrreducible' := by
        refine ⟨⟨⟨y, hyZ⟩, subset_closure (Set.mem_singleton y)⟩, ?_⟩
        refine preirred_of_closed_union (fun F₁ F₂ hF₁ hF₂ hsub => ?_)
        rw [isClosed_induced_iff] at hF₁ hF₂
        obtain ⟨G₁, hG₁, rfl⟩ := hF₁
        obtain ⟨G₂, hG₂, rfl⟩ := hF₂
        rcases hsub (show (⟨y, hyZ⟩ : Z) ∈ _ from subset_closure (Set.mem_singleton y)) with
          h1 | h2
        · left; intro ⟨w, _⟩ hw
          exact (@closure_minimal A _ {y} G₁ (Set.singleton_subset_iff.mpr h1) hG₁) hw
        · right; intro ⟨w, _⟩ hw
          exact (@closure_minimal A _ {y} G₂ (Set.singleton_subset_iff.mpr h2) hG₂) hw
      isClosed' := isClosed_closure.preimage continuous_subtype_val }
  let C₁ : IrreducibleCloseds Z := ⟨Set.univ, univ_isIrreducible_of_set hZi, isClosed_univ⟩
  have hlt : C₀ < C₁ := by
    refine lt_of_le_of_ne (Set.subset_univ _) (fun heq => ?_)
    have hη_in : η ∈ closure ({y} : Set A) := by
      change (⟨η, hηZ⟩ : Z) ∈ C₀.carrier
      rw [congr_arg IrreducibleCloseds.carrier heq]; trivial
    have hy_in : y ∈ closure ({η} : Set A) := by rwa [hgen]
    exact hne ((specializes_iff_mem_closure.mpr hη_in).antisymm
      (specializes_iff_mem_closure.mpr hy_in)).eq
  let q : LTSeries (IrreducibleCloseds Z) :=
    { length := 1, toFun := ![C₀, C₁], step := fun i => by fin_cases i; exact hlt }
  have h10 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
    le_trans (length_le_topKrullDim q) hdim
  have : (1 : ℕ) ≤ 0 := by exact_mod_cast h10
  omega

private lemma topologicalKrullDim_mvPoly (k : Type u) [Field k] (d : ℕ) :
    topologicalKrullDim (Spec (CommRingCat.of (MvPolynomial (Fin d) k))) =
      (d : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin d) k)) = (d : WithBot ℕ∞)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_fin]

private lemma topologicalKrullDim_poly (K : Type u) [Field K] :
    topologicalKrullDim (PrimeSpectrum (Polynomial K)) = (1 : WithBot ℕ∞) := by
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-! ### Localization of an integrally closed domain is integrally closed -/

private lemma isIntegrallyClosed_localization {R : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (S : Submonoid R) (hS : S ≤ nonZeroDivisors R) :
    IsIntegrallyClosed (Localization S) := by
  let L := Localization S
  have hdomL : IsDomain L := IsLocalization.isDomain_localization hS
  let K := FractionRing L
  have hdomK : IsDomain K := inferInstance
  rw [isIntegrallyClosed_iff K]
  rintro x ⟨p, hpm, hpx⟩
  let n := p.natDegree
  have hden : ∀ i : Fin n, ∃ (a : R) (s : S),
      p.coeff i.1 = IsLocalization.mk' L a s := fun i => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.mk'_surjective S (p.coeff i.1)
    exact ⟨a, s, h.symm⟩
  choose a s hs using hden
  let t : S := ∏ i : Fin n, s i
  have hdiv : ∀ i : Fin n, ∃ u : S, t = s i * u := fun i =>
    ⟨∏ j ∈ Finset.univ.erase i, s j,
      (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)).symm⟩
  choose u hu using hdiv
  let c : Fin n → R := fun i => a i * (u i : R) * (t : R) ^ (n - 1 - i.1)
  have hcoeff : ∀ i : Fin n,
      algebraMap R L (c i) = p.coeff i.1 * algebraMap R L ((t : R) ^ (n - i.1)) := by
    intro i
    have hi : i.1 < n := i.2
    have hexp : n - i.1 = 1 + (n - 1 - i.1) := by omega
    have ht : (t : R) = (s i : R) * (u i : R) := congr_arg Subtype.val (hu i)
    calc algebraMap R L (c i)
        = algebraMap R L (a i) * algebraMap R L (u i : R) *
            algebraMap R L ((t : R) ^ (n - 1 - i.1)) := by simp [c, map_mul]
      _ = (IsLocalization.mk' L (a i) (s i) * algebraMap R L (s i : R)) *
            algebraMap R L (u i : R) * algebraMap R L ((t : R) ^ (n - 1 - i.1)) := by
          rw [IsLocalization.mk'_spec L (a i) (s i)]
      _ = p.coeff i.1 * (algebraMap R L ((s i : R) * (u i : R)) *
            algebraMap R L ((t : R) ^ (n - 1 - i.1))) := by rw [← hs i, map_mul]; ring
      _ = p.coeff i.1 * algebraMap R L ((t : R) ^ (n - i.1)) := by
          rw [← ht, ← map_mul, hexp, pow_add, pow_one]
  let q : Polynomial R :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ i.1
  have hqm : q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    exact Polynomial.degree_sum_fin_lt c
  let tK : K := algebraMap L K (algebraMap R L (t : R))
  let y : K := tK * x
  have hqy : Polynomial.eval₂ ((algebraMap L K).comp (algebraMap R L)) y q = 0 := by
    simp only [q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, RingHom.comp_apply, hcoeff, map_mul, map_pow]
    have hterm : ∀ i : Fin n,
        algebraMap L K (p.coeff i.1) * tK ^ (n - i.1) * y ^ i.1 =
          tK ^ n * (algebraMap L K (p.coeff i.1) * x ^ i.1) := by
      intro i
      have hexp : n - i.1 + i.1 = n := Nat.sub_add_cancel i.2.le
      simp only [y, mul_pow]
      calc algebraMap L K (p.coeff i.1) * tK ^ (n - i.1) * (tK ^ i.1 * x ^ i.1)
          = (tK ^ (n - i.1) * tK ^ i.1) * (algebraMap L K (p.coeff i.1) * x ^ i.1) := by ring
        _ = tK ^ n * (algebraMap L K (p.coeff i.1) * x ^ i.1) := by rw [← pow_add, hexp]
    change y ^ n + ∑ i : Fin n, algebraMap L K (p.coeff i.1) * tK ^ (n - i.1) * y ^ i.1 = 0
    simp_rw [hterm, ← Finset.mul_sum]
    have hyn : y ^ n = tK ^ n * (algebraMap L K (p.coeff n) * x ^ n) := by
      have hlc : p.coeff n = 1 := hpm.leadingCoeff
      simp [y, mul_pow, hlc]
    rw [hyn, ← mul_add]
    have hpsum : algebraMap L K (p.coeff n) * x ^ n +
        ∑ i : Fin n, algebraMap L K (p.coeff i.1) * x ^ i.1 =
        Polynomial.eval₂ (algebraMap L K) x p := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm,
        Fin.sum_univ_eq_sum_range (fun j => algebraMap L K (p.coeff j) * x ^ j) n]
    rw [hpsum, hpx, mul_zero]
  let algRK : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  have hinjR : Function.Injective (algebraMap R L) := IsLocalization.injective L hS
  have hKfrac : @IsFractionRing R _ K _ algRK :=
    { map_units := fun ⟨r, hr⟩ => by
        have hrl : algebraMap R L r ≠ 0 := fun h =>
          nonZeroDivisors.ne_zero hr (hinjR (h.trans (map_zero _).symm))
        exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hrl)).isUnit
      surj := fun z => by
        obtain ⟨⟨l, m⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors L) z
        obtain ⟨⟨r₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S l
        obtain ⟨⟨r₂, s₂⟩, hm2⟩ := IsLocalization.mk'_surjective S (m : L)
        have hr2 : r₂ ≠ 0 := fun h0 =>
          nonZeroDivisors.ne_zero m.2 (by
            dsimp only at hm2; rw [← hm2, h0, IsLocalization.mk'_zero])
        refine ⟨⟨r₁ * (s₂ : R), ⟨r₂ * (s₁ : R),
          mul_mem (mem_nonZeroDivisors_of_ne_zero hr2) (hS s₁.2)⟩⟩, ?_⟩
        change IsLocalization.mk' K (IsLocalization.mk' L r₁ s₁) m *
            algebraMap L K (algebraMap R L (r₂ * (s₁ : R))) =
          algebraMap L K (algebraMap R L (r₁ * (s₂ : R)))
        have hm_eq : algebraMap R L r₂ = (m : L) * algebraMap R L (s₂ : R) := by
          rw [← hm2, mul_comm, IsLocalization.mk'_spec' L r₂ s₂]
        simp only [map_mul, hm_eq]
        calc IsLocalization.mk' K (IsLocalization.mk' L r₁ s₁) m *
                ((algebraMap L K (m : L) * algebraMap L K (algebraMap R L (s₂ : R))) *
                algebraMap L K (algebraMap R L (s₁ : R)))
            = (IsLocalization.mk' K (IsLocalization.mk' L r₁ s₁) m * algebraMap L K (m : L)) *
                algebraMap L K (algebraMap R L (s₁ : R)) *
                algebraMap L K (algebraMap R L (s₂ : R)) := by ring
          _ = algebraMap L K (IsLocalization.mk' L r₁ s₁ * algebraMap R L (s₁ : R)) *
                algebraMap L K (algebraMap R L (s₂ : R)) := by
              rw [IsLocalization.mk'_spec K _ m, map_mul]
          _ = algebraMap L K (algebraMap R L r₁) *
                algebraMap L K (algebraMap R L (s₂ : R)) := by
              rw [IsLocalization.mk'_spec L r₁ s₁]
      exists_of_eq := fun heq =>
        ⟨1, by simpa using hinjR (IsFractionRing.injective L K heq)⟩ }
  have hr_ex : ∃ r : R, ((algebraMap L K).comp (algebraMap R L)) r = y :=
    (@isIntegrallyClosed_iff R _ K _ algRK hKfrac).mp ‹IsIntegrallyClosed R› ⟨q, hqm, hqy⟩
  obtain ⟨r, hr⟩ := hr_ex
  refine ⟨IsLocalization.mk' L r t, ?_⟩
  have ht_ne : tK ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero (hS t.2) (IsLocalization.injective L hS
      ((IsFractionRing.injective L K (h0.trans (map_zero _).symm)).trans (map_zero _).symm))
  apply mul_left_cancel₀ ht_ne
  change tK * algebraMap L K (IsLocalization.mk' L r t) = y
  simp only [tK, ← map_mul, mul_comm (algebraMap R L (t : R)), IsLocalization.mk'_spec L r t]
  exact hr

private lemma isIntegrallyClosed_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain A] [IsIntegrallyClosed A] (e : A ≃+* B) : IsIntegrallyClosed B := by
  have : IsDomain B := e.symm.toMulEquiv.isDomain A
  rw [isIntegrallyClosed_iff (FractionRing B)]
  rintro x ⟨p, hpm, hpx⟩
  let alg : Algebra A (FractionRing B) :=
    ((algebraMap B (FractionRing B)).comp e.toRingHom).toAlgebra
  have hfrac : @IsFractionRing A _ (FractionRing B) _ alg :=
    { map_units := fun ⟨a, ha⟩ => by
        have hne : e a ≠ 0 := fun h =>
          nonZeroDivisors.ne_zero ha (e.injective (h.trans (map_zero e).symm))
        exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero hne)).isUnit
      surj := fun z => by
        obtain ⟨⟨b, ⟨s, hs⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors B) z
        have hsne : e.symm s ≠ 0 := fun h =>
          nonZeroDivisors.ne_zero hs (e.symm.injective (h.trans (map_zero e.symm).symm))
        refine ⟨⟨e.symm b, ⟨e.symm s, mem_nonZeroDivisors_of_ne_zero hsne⟩⟩, ?_⟩
        change z * algebraMap B (FractionRing B) (e (e.symm s)) =
          algebraMap B (FractionRing B) (e (e.symm b))
        simpa using hz
      exists_of_eq := fun heq =>
        ⟨1, by simpa using e.injective (IsFractionRing.injective B (FractionRing B) heq)⟩ }
  let q : Polynomial A := p.map e.symm.toRingHom
  have hqm : q.Monic := hpm.map e.symm.toRingHom
  have hqx : Polynomial.eval₂ ((algebraMap B (FractionRing B)).comp e.toRingHom) x q = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : ((algebraMap B (FractionRing B)).comp e.toRingHom).comp e.symm.toRingHom =
        algebraMap B (FractionRing B) := by ext b; simp
    rwa [hcomp]
  obtain ⟨a, ha⟩ :=
    (@isIntegrallyClosed_iff A _ (FractionRing B) _ alg hfrac).mp ‹IsIntegrallyClosed A›
      ⟨q, hqm, hqx⟩
  exact ⟨e a, ha⟩

/-! ### Smooth, integral, normal, dimension-d criterion from a polynomial affine open cover -/

private lemma scheme_props_of_poly_cover (k : Type u) [Field k] (X : Scheme.{u})
    (pX : X ⟶ Spec (CommRingCat.of k)) (d : ℕ) {ι : Type*} [Nonempty ι]
    (U : ι → X.Opens) (hcov : ∀ x : X, ∃ i, x ∈ U i)
    (hinter : ∀ i j : ι, ((U i ⊓ U j : X.Opens) : Set X).Nonempty)
    (e : ∀ i : ι, (U i : Scheme.{u}) ≅ Spec (CommRingCat.of (MvPolynomial (Fin d) k)))
    (he : ∀ i : ι, (e i).inv ≫ (U i).ι ≫ pX =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin d) k)))) :
    AlgebraicGeometry.IsIntegral X ∧ IsNormalScheme X ∧ Smooth pX ∧
      topologicalKrullDim X = (d : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin d) k
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hUi_irred : ∀ i : ι, IsIrreducible ((U i : X.Opens) : Set X) := fun i => by
    have hirrSpec : IrreducibleSpace (Spec (CommRingCat.of R)) := by
      change IrreducibleSpace (PrimeSpectrum R); infer_instance
    have hirrU : IrreducibleSpace (U i : Scheme.{u}) :=
      (Homeomorph.irreducibleSpace_iff (schemeIsoToHomeo (e i))).mpr hirrSpec
    have hirr : IsIrreducible (Set.univ : Set (U i : Scheme.{u})) :=
      @IrreducibleSpace.isIrreducible_univ _ _ hirrU
    let fι : ↥(U i : Scheme.{u}) → ↥X := ⇑(U i).ι
    have himg := hirr.image fι (U i).ι.continuous.continuousOn
    rw [Set.image_univ] at himg
    simpa [fι, Scheme.Opens.range_ι] using himg
  have hirrX : IrreducibleSpace X := by
    refine { toPreirreducibleSpace := ⟨?_⟩, toNonempty := ⟨(hUi_irred i₀).nonempty.choose⟩ }
    intro V₁ V₂ hV₁ hV₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    obtain ⟨i₁, hi₁⟩ := hcov x₁
    obtain ⟨i₂, hi₂⟩ := hcov x₂
    obtain ⟨w₁, hw₁⟩ := hinter i₁ i₀
    obtain ⟨y₁, _, hy₁0, hy₁V⟩ :=
      (hUi_irred i₁).2 (U i₀) V₁ (U i₀).isOpen hV₁ ⟨w₁, hw₁.1, hw₁.2⟩ ⟨x₁, hi₁, hx₁.2⟩
    obtain ⟨w₂, hw₂⟩ := hinter i₂ i₀
    obtain ⟨y₂, _, hy₂0, hy₂V⟩ :=
      (hUi_irred i₂).2 (U i₀) V₂ (U i₀).isOpen hV₂ ⟨w₂, hw₂.1, hw₂.2⟩ ⟨x₂, hi₂, hx₂.2⟩
    obtain ⟨z, _, hz1, hz2⟩ :=
      (hUi_irred i₀).2 V₁ V₂ hV₁ hV₂ ⟨y₁, hy₁0, hy₁V⟩ ⟨y₂, hy₂0, hy₂V⟩
    exact ⟨z, trivial, hz1, hz2⟩
  have hstalkIso : ∀ (i : ι) (x : (U i : Scheme.{u})),
      Nonempty (X.presheaf.stalk ((U i).ι x) ≃+*
        @Localization.AtPrime R _ ((e i).hom x : PrimeSpectrum R).asIdeal ((e i).hom x).isPrime) :=
          by
    intro i x
    have hiso1 : IsIso ((U i).ι.stalkMap x) := inferInstance
    have hiso2 : IsIso ((e i).hom.stalkMap x) := inferInstance
    let e1 : X.presheaf.stalk ((U i).ι x) ≅ (U i : Scheme.{u}).presheaf.stalk x :=
      asIso ((U i).ι.stalkMap x)
    let e2 : (Spec (CommRingCat.of R)).presheaf.stalk ((e i).hom x) ≅
        (U i : Scheme.{u}).presheaf.stalk x :=
      asIso ((e i).hom.stalkMap x)
    let q : PrimeSpectrum R := (e i).hom x
    have hqp : q.asIdeal.IsPrime := q.isPrime
    let algS : Algebra R ((Spec (CommRingCat.of R)).presheaf.stalk q) :=
      (StructureSheaf.toStalk R q).hom.toAlgebra
    have hlocS : @IsLocalization.AtPrime R _ ((Spec (CommRingCat.of R)).presheaf.stalk q) _
        algS q.asIdeal hqp := StructureSheaf.IsLocalization.to_stalk R q
    let e3 : ((Spec (CommRingCat.of R)).presheaf.stalk q) ≃+* Localization.AtPrime q.asIdeal :=
      (@IsLocalization.algEquiv R _ q.asIdeal.primeCompl
        ((Spec (CommRingCat.of R)).presheaf.stalk q) _ algS hlocS
        (Localization.AtPrime q.asIdeal) _ _ _).toRingEquiv
    exact ⟨(e1 ≪≫ e2.symm).commRingCatIsoToRingEquiv.trans e3⟩
  have hnorm : IsNormalScheme X := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨φ⟩ := hstalkIso i ⟨x, hi⟩
    let q : PrimeSpectrum R := (e i).hom ⟨x, hi⟩
    have _ : q.asIdeal.IsPrime := q.isPrime
    have hle : q.asIdeal.primeCompl ≤ nonZeroDivisors R := q.asIdeal.primeCompl_le_nonZeroDivisors
    have hdom : IsDomain (Localization.AtPrime q.asIdeal) :=
      IsLocalization.isDomain_localization hle
    have hic : IsIntegrallyClosed (Localization.AtPrime q.asIdeal) :=
      isIntegrallyClosed_localization q.asIdeal.primeCompl hle
    exact ⟨φ.toMulEquiv.isDomain _, isIntegrallyClosed_of_ringEquiv φ.symm⟩
  have hred : IsReduced X := @isReduced_of_isReduced_stalk X (fun x => by
    have := (hnorm x).1; infer_instance)
  have hint : AlgebraicGeometry.IsIntegral X :=
    @isIntegral_of_irreducibleSpace_of_isReduced X hred hirrX
  have hsmooth : Smooth pX := by
    have hloc : IsZariskiLocalAtSource @Smooth :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
    have hsmR : Algebra.Smooth k R :=
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
    have hsmSpec : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
      exact RingHom.smooth_algebraMap.mpr hsmR
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) U
      (Opens.ext (by
        ext x; simp only [Opens.coe_iSup, Opens.coe_top, Set.mem_iUnion, Set.mem_univ, iff_true]
        exact hcov x))]
    intro i
    have hcomp : (U i).ι ≫ pX =
        (e i).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
      rw [← he i, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [hcomp]
    exact IsZariskiLocalAtSource.comp hsmSpec (e i).hom
  have hdim : topologicalKrullDim X = (d : WithBot ℕ∞) := by
    refine topologicalKrullDim_eq_of_open_cover (fun i => ((U i : X.Opens) : Set X))
      (fun i => (U i).isOpen) hcov d (fun i => ?_)
    exact (topologicalKrullDim_of_homeomorph (schemeIsoToHomeo (e i))).trans
      (topologicalKrullDim_mvPoly k d)
  exact ⟨hint, hnorm, hsmooth, hdim⟩

/-! ### Closed immersion of `Proj.map` for a surjective graded ring homomorphism -/

private lemma isClosedImmersion_res_projMap {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hle : HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜))
    (f : A) (hf : f ∈ 𝒜 1)
    (hsurj : Function.Surjective (HomogeneousLocalization.Away.map φ f)) :
    IsClosedImmersion ((Proj.map φ hle) ∣_ Proj.basicOpen 𝒜 f) := by
  have hspec_ci : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map φ f))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hpre : (Proj.map φ hle) ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen ℬ (φ f) :=
    Proj.map_preimage_basicOpen φ hle f
  let iEq : ((Proj.map φ hle) ⁻¹ᵁ Proj.basicOpen 𝒜 f : Scheme.{u}) ≅
      (Proj.basicOpen ℬ (φ f) : Scheme.{u}) :=
    eqToIso (congr_arg Scheme.Opens.toScheme hpre)
  have hι : iEq.hom ≫ (Proj.basicOpen ℬ (φ f)).ι =
      ((Proj.map φ hle) ⁻¹ᵁ Proj.basicOpen 𝒜 f).ι := by
    cases hpre; exact Category.id_comp _
  have hcomm : Proj.awayι ℬ (φ f) (φ.map_mem hf) Nat.one_pos ≫ Proj.map φ hle =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ f)) ≫
        Proj.awayι 𝒜 f hf Nat.one_pos :=
    Proj.awayι_comp_map φ hle Nat.one_pos f hf
  have hrA : Set.range (Proj.basicOpen 𝒜 f).ι =
      Set.range (Proj.awayι 𝒜 f hf Nat.one_pos) := by
    rw [Scheme.Opens.range_ι]
    exact (congr_arg SetLike.coe (Proj.opensRange_awayι 𝒜 f hf Nat.one_pos)).symm
  have hrB : Set.range (Proj.basicOpen ℬ (φ f)).ι =
      Set.range (Proj.awayι ℬ (φ f) (φ.map_mem hf) Nat.one_pos) := by
    rw [Scheme.Opens.range_ι]
    exact (congr_arg SetLike.coe (Proj.opensRange_awayι ℬ (φ f) (φ.map_mem hf) Nat.one_pos)).symm
  let eA := IsOpenImmersion.isoOfRangeEq (Proj.basicOpen 𝒜 f).ι
    (Proj.awayι 𝒜 f hf Nat.one_pos) hrA
  let eB := IsOpenImmersion.isoOfRangeEq (Proj.basicOpen ℬ (φ f)).ι
    (Proj.awayι ℬ (φ f) (φ.map_mem hf) Nat.one_pos) hrB
  let sm := Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ f))
  have hfac : (Proj.map φ hle) ∣_ Proj.basicOpen 𝒜 f =
      iEq.hom ≫ eB.hom ≫ sm ≫ eA.inv := by
    rw [← cancel_mono (Proj.basicOpen 𝒜 f).ι,
      AlgebraicGeometry.morphismRestrict_ι]
    have heA : eA.inv ≫ (Proj.basicOpen 𝒜 f).ι = Proj.awayι 𝒜 f hf Nat.one_pos :=
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrA
    have heB : eB.hom ≫ Proj.awayι ℬ (φ f) (φ.map_mem hf) Nat.one_pos =
        (Proj.basicOpen ℬ (φ f)).ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrB
    simp only [Category.assoc]
    rw [heA, ← hcomm, ← Category.assoc eB.hom, heB, ← Category.assoc iEq.hom, hι]
  rw [hfac]
  infer_instance

private lemma isClosedImmersion_projMap_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective φ)
    {ι : Type*} (g : ι → A) (hg1 : ∀ i, g i ∈ 𝒜 1)
    (hcov : ∀ x : Proj 𝒜, ∃ i, x ∈ Proj.basicOpen 𝒜 (g i)) :
    ∃ hle : HomogeneousIdeal.irrelevant ℬ ≤
        HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜),
      IsClosedImmersion (Proj.map φ hle) := by
  classical
  have hsurj_deg : ∀ (d : ℕ) (b : B), b ∈ ℬ d → ∃ a : A, a ∈ 𝒜 d ∧ φ a = b := by
    intro d b hb
    obtain ⟨a, rfl⟩ := hsurj b
    let da := DirectSum.decompose 𝒜 a
    refine ⟨(da d : A), SetLike.coe_mem _, ?_⟩
    have hdecomp : a = ∑ j ∈ da.support, (da j : A) :=
      (DirectSum.sum_support_decompose 𝒜 a).symm
    have hφdecomp : φ a = ∑ j ∈ da.support, φ (da j : A) := by
      conv_lhs => rw [hdecomp]
      exact map_sum φ.toRingHom (fun j => (da j : A)) da.support
    have hmem : ∀ j, φ (da j : A) ∈ ℬ j := fun j => φ.map_mem (SetLike.coe_mem _)
    have hprojB : (DirectSum.decompose ℬ (φ a) d : B) = φ a :=
      DirectSum.decompose_of_mem_same ℬ hb
    have hsum_dec : (DirectSum.decompose ℬ (∑ j ∈ da.support, φ (da j : A)) d : B) =
        ∑ j ∈ da.support, (DirectSum.decompose ℬ (φ (da j : A)) d : B) := by
      change ((DirectSum.decomposeAddEquiv ℬ) (∑ j ∈ da.support, φ (da j : A)) d : B) = _
      rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [← hprojB, hφdecomp, hsum_dec]
    by_cases hd : d ∈ da.support
    · rw [Finset.sum_eq_single d]
      · exact (DirectSum.decompose_of_mem_same ℬ (hmem d)).symm
      · intro j _ hjd
        rw [DirectSum.decompose_of_mem_ne ℬ (hmem j) hjd]
      · intro hn; exact False.elim (hn hd)
    · rw [Finset.sum_eq_zero]
      · have h0 : da d = 0 := DFinsupp.notMem_support_iff.mp hd
        simp [h0]
      · intro j hj
        have hjd : j ≠ d := fun h => hd (h ▸ hj)
        rw [DirectSum.decompose_of_mem_ne ℬ (hmem j) hjd]
  have hle : HomogeneousIdeal.irrelevant ℬ ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜) := by
    intro b hb
    have hb0 : (DirectSum.decompose ℬ b 0 : B) = 0 := hb
    let db := DirectSum.decompose ℬ b
    have hsum : b = ∑ j ∈ db.support, (db j : B) := (DirectSum.sum_support_decompose ℬ b).symm
    rw [hsum]
    refine Submodule.sum_mem (HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜)).toIdeal ?_
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; rw [hb0]; exact Submodule.zero_mem _
    · obtain ⟨a, ha, hφa⟩ := hsurj_deg j (db j : B) (SetLike.coe_mem _)
      rw [← hφa]
      refine Ideal.mem_map_of_mem φ.toRingHom ?_
      change (DirectSum.decompose 𝒜 a 0 : A) = 0
      rw [DirectSum.decompose_of_mem_ne 𝒜 ha hj0]
  refine ⟨hle, ?_⟩
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i => Proj.basicOpen 𝒜 (g i)) (Opens.ext (by
      ext x; simp only [Opens.coe_iSup, Opens.coe_top, Set.mem_iUnion, Set.mem_univ, iff_true]
      exact hcov x))]
  intro i
  have haway_surj : Function.Surjective
      (HomogeneousLocalization.Away.map φ (g i)) := by
    intro z
    induction z using Quotient.inductionOn' with
    | h num =>
      obtain ⟨d, ⟨b, hb⟩, ⟨_, hbden⟩, ⟨k, hpow⟩⟩ := num
      dsimp only at hpow
      by_cases hk : k = 0
      · subst hk
        rw [pow_zero] at hpow
        by_cases h10 : (1 : B) = 0
        · refine ⟨0, ?_⟩
          apply HomogeneousLocalization.val_injective
          have : Subsingleton B := subsingleton_of_zero_eq_one h10.symm
          have h0m : (0 : B) ∈ Submonoid.powers (φ (g i)) := ⟨0, Subsingleton.elim _ _⟩
          have : Subsingleton (Localization.Away (φ (g i))) := IsLocalization.subsingleton h0m
          exact Subsingleton.elim _ _
        · have hd0 : d = 0 := by
            by_contra hne
            have h10' : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
            have h1d : (1 : B) ∈ ℬ d := hpow.symm ▸ hbden
            have hne0 := DirectSum.decompose_of_mem_ne ℬ h1d hne
            have hsame := DirectSum.decompose_of_mem_same ℬ h10'
            exact h10 (by rw [← hsame, hne0])
          subst hd0
          obtain ⟨a, ha, rfl⟩ := hsurj_deg 0 b hb
          refine ⟨HomogeneousLocalization.mk ⟨0, ⟨a, ha⟩,
            ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩,
            ?_⟩
          apply HomogeneousLocalization.val_injective
          change Localization.mk (φ a) ⟨φ 1, _⟩ = Localization.mk (φ a) ⟨_, _⟩
          simp [map_one, ← hpow]
      · obtain ⟨a, ha, rfl⟩ := hsurj_deg d b hb
        have hgk : (g i) ^ k ∈ 𝒜 (k * 1) := SetLike.pow_mem_graded k (hg1 i)
        rw [mul_one] at hgk
        by_cases hdk : d = k
        · subst hdk
          refine ⟨HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨(g i) ^ d, hgk⟩,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩, ?_⟩
          apply HomogeneousLocalization.val_injective
          change Localization.mk (φ a) ⟨φ (g i ^ d), _⟩ = Localization.mk (φ a) ⟨_, _⟩
          simp [map_pow, ← hpow]
        · have hφgk0 : φ (g i) ^ k = 0 := by
            have h1 : φ (g i) ^ k ∈ ℬ k := by rw [← map_pow]; exact φ.map_mem hgk
            have h2 : φ (g i) ^ k ∈ ℬ d := hpow ▸ hbden
            have hsame := DirectSum.decompose_of_mem_same ℬ h1
            have hne' := DirectSum.decompose_of_mem_ne ℬ h2 hdk
            rw [← hsame, hne']
          refine ⟨0, ?_⟩
          apply HomogeneousLocalization.val_injective
          have h0m : (0 : B) ∈ Submonoid.powers (φ (g i)) := ⟨k, hφgk0⟩
          have : Subsingleton (Localization.Away (φ (g i))) := IsLocalization.subsingleton h0m
          exact Subsingleton.elim _ _
  exact isClosedImmersion_res_projMap 𝒜 ℬ φ hle (g i) (hg1 i) haway_surj

/-! ### Birational morphism having a section between integral projective schemes is an iso -/

private lemma birational_isIso_of_section (k : Type u) [Field k] {Y Y' : Scheme.{u}}
    (pY : Y ⟶ Spec (CommRingCat.of k)) (pY' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y']
    (hproj : IsProjectiveOverField k pY')
    (h : Y' ⟶ Y) (s : Y ⟶ Y') (hhp : h ≫ pY = pY') (hsh : s ≫ h = 𝟙 Y)
    (hbir : IsBirational h) : h ≫ s = 𝟙 Y' := by
  have hsep : IsSeparated pY' := by
    obtain ⟨n, ι, hι, rfl⟩ := hproj
    have := hι
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let _ : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    have hsepP : IsSeparated (projectiveSpaceToSpec k n) :=
      MorphismProperty.comp_mem @IsSeparated
        (@Proj.toSpecZero _ _ _ _ _ 𝒜 MvPolynomial.gradedAlgebra)
        (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) inferInstance inferInstance
    exact MorphismProperty.comp_mem @IsSeparated ι _ inferInstance hsepP
  obtain ⟨V, U, hVne, hUne, e, he⟩ := hbir
  let η' : Y' := genericPoint Y'
  let η : Y := genericPoint Y
  have hη'V : η' ∈ V := ((genericPoint_spec Y').mem_open_set_iff V.isOpen).mpr
    (by simpa using hVne)
  have hηU : η ∈ U := ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr
    (by simpa using hUne)
  have hhη' : h η' = η := by
    let ptV : (V : Scheme.{u}) := ⟨η', hη'V⟩
    have hVgen : IsGenericPoint ptV Set.univ := by
      rw [isGenericPoint_def]
      ext z
      simp only [Set.mem_univ, iff_true, mem_closure_iff]
      intro W hW hzW
      have hW' : IsOpen (V.ι '' W) := V.ι.isOpenEmbedding.isOpenMap W hW
      have hη'G : η' ∈ V.ι '' W := ((genericPoint_spec Y').mem_open_set_iff hW').mpr
        ⟨V.ι z, trivial, Set.mem_image_of_mem V.ι hzW⟩
      obtain ⟨q, hqW, hqeq⟩ := hη'G
      have hqpt : q = ptV := V.ι.isOpenEmbedding.injective hqeq
      exact ⟨ptV, hqpt ▸ hqW, Set.mem_singleton _⟩
    let eh := schemeIsoToHomeo e
    have hUgen : IsGenericPoint (e.hom ptV) Set.univ := by
      rw [isGenericPoint_def]
      have himg : eh '' closure ({ptV} : Set (V : Scheme.{u})) =
          closure ({eh ptV} : Set (U : Scheme.{u})) := by
        rw [eh.image_closure, Set.image_singleton]
      change closure ({eh ptV} : Set (U : Scheme.{u})) = Set.univ
      rw [← himg, hVgen.def]
      rw [Set.image_univ]; exact Set.range_eq_univ.mpr eh.surjective
    have hYgen : IsGenericPoint (U.ι (e.hom ptV)) Set.univ := by
      rw [isGenericPoint_def, ← Set.univ_subset_iff]
      intro y _
      rw [mem_closure_iff]
      intro G hG hyG
      obtain ⟨w, -, hwU, hwG⟩ :=
        (IrreducibleSpace.isIrreducible_univ Y).2 U G U.isOpen hG
          (by simpa using hUne) ⟨y, trivial, hyG⟩
      let ptW : (U : Scheme.{u}) := ⟨w, hwU⟩
      have hmem : ptW ∈ closure ({e.hom ptV} : Set (U : Scheme.{u})) := by
        rw [hUgen.def]; trivial
      rw [mem_closure_iff] at hmem
      obtain ⟨_, h1, h2⟩ := hmem (U.ι ⁻¹' G) (U.ι.continuous.isOpen_preimage _ hG) hwG
      rw [Set.mem_singleton_iff] at h2; subst h2
      exact ⟨_, h1, Set.mem_singleton _⟩
    have heq : (V.ι ≫ h) ptV = (e.hom ≫ U.ι) ptV := by rw [he]
    have h1 : h η' = (V.ι ≫ h) ptV := (Scheme.Hom.comp_apply V.ι h ptV).symm
    have h2 : (e.hom ≫ U.ι) ptV = U.ι (e.hom ptV) := Scheme.Hom.comp_apply e.hom U.ι ptV
    exact h1.trans (heq.trans (h2.trans (hYgen.eq (genericPoint_spec Y))))
  have hsη : s η = η' := by
    have hhs : h (s η) = η := by
      have := congr_fun (congr_arg (fun ψ : Y ⟶ Y => (ψ : Y → Y)) hsh) η
      simpa [Scheme.Hom.comp_apply] using this
    obtain ⟨_, ⟨W : Y.Opens, hWaff, rfl⟩, hηW, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
    have hsW : s η ∈ (h ⁻¹ᵁ W : Y'.Opens) := by change h (s η) ∈ W; rw [hhs]; exact hηW
    obtain ⟨_, ⟨W' : Y'.Opens, hW'aff, rfl⟩, hsW', hW'sub⟩ :=
      Y'.isBasis_affineOpens.exists_subset_of_mem_open hsW (h ⁻¹ᵁ W).isOpen
    have hη'W' : η' ∈ W' := ((genericPoint_spec Y').mem_open_set_iff W'.isOpen).mpr
      ⟨s η, trivial, hsW'⟩
    have hstalkIso : IsIso (h.stalkMap η') := by
      let ptV : (V : Scheme.{u}) := ⟨η', hη'V⟩
      have h1 : IsIso ((V.ι ≫ h).stalkMap ptV) := by
        have hce : (e.hom ≫ U.ι).stalkMap ptV =
            U.ι.stalkMap (e.hom ptV) ≫ e.hom.stalkMap ptV :=
          Scheme.Hom.stalkMap_comp e.hom U.ι ptV
        have hiU : IsIso (U.ι.stalkMap (e.hom ptV)) := inferInstance
        have hiE : IsIso (e.hom.stalkMap ptV) := inferInstance
        rw [← he, hce]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hiU hiE
      have hiV : IsIso (V.ι.stalkMap ptV) := inferInstance
      have hcomp_iso : IsIso (h.stalkMap (V.ι ptV) ≫ V.ι.stalkMap ptV) := by
        rw [← Scheme.Hom.stalkMap_comp V.ι h ptV]; exact h1
      exact IsIso.of_isIso_comp_right (h.stalkMap (V.ι ptV)) (V.ι.stalkMap ptV)
    let A := Γ(Y, W)
    let B := Γ(Y', W')
    have hneW : Nonempty W := ⟨⟨η, hηW⟩⟩
    have hneW' : Nonempty W' := ⟨⟨η', hη'W'⟩⟩
    have hdomA : IsDomain A := inferInstance
    have hdomB : IsDomain B := inferInstance
    have hhW : h η' ∈ W := hhη'.symm ▸ hηW
    let φ : A ⟶ B := h.app W ≫ Y'.presheaf.map (homOfLE hW'sub).op
    have hgerm_eq : ∀ a : A,
        h.stalkMap η' (Y.presheaf.germ W (h η') hhW a) =
          Y'.presheaf.germ W' η' hη'W' (φ a) := fun a => by
      have h1 : h.stalkMap η' (Y.presheaf.germ W (h η') hhW a) =
          Y'.presheaf.germ (h ⁻¹ᵁ W) η' hhW (h.app W a) :=
        ConcreteCategory.congr_hom (h.germ_stalkMap W η' hhW) a
      exact h1.trans (Y'.presheaf.germ_res_apply (homOfLE hW'sub) η' hη'W' (h.app W a)).symm
    by_contra hne
    have hnotcl : η' ∉ closure ({s η} : Set Y') := fun hmem =>
      hne ((specializes_iff_mem_closure.mpr hmem).antisymm
        (specializes_iff_mem_closure.mpr (by rw [(genericPoint_spec Y').def]; trivial))).eq
    have exists_basic : ∀ {Z : Scheme.{u}} {O G : Z.Opens} (hO : IsAffineOpen O) {z : Z},
        z ∈ O → z ∈ G → ∃ f : Γ(Z, O), z ∈ Z.basicOpen f ∧ Z.basicOpen f ≤ G := by
      intro Z O G hO z hzO hzG
      let pZ : (O : Scheme.{u}) := ⟨z, hzO⟩
      have hpre : hO.isoSpec.hom pZ ∈
          ((hO.isoSpec.inv ≫ O.ι) ⁻¹ᵁ G : (Spec Γ(Z, O)).Opens) := by
        change (hO.isoSpec.inv ≫ O.ι) (hO.isoSpec.hom pZ) ∈ G
        have : (hO.isoSpec.inv ≫ O.ι) (hO.isoSpec.hom pZ) = O.ι pZ := by
          rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
        rwa [this]
      obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hzf, hfsub⟩ :=
        PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpre
          ((hO.isoSpec.inv ≫ O.ι) ⁻¹ᵁ G).isOpen
      have hbo : Z.basicOpen f = (hO.isoSpec.inv ≫ O.ι) ''ᵁ PrimeSpectrum.basicOpen f := by
        simpa using (hO.fromSpec_image_basicOpen f).symm
      refine ⟨f, ?_, ?_⟩
      · rw [hbo]; refine ⟨hO.isoSpec.hom pZ, hzf, ?_⟩
        change (hO.isoSpec.hom ≫ hO.isoSpec.inv ≫ O.ι) pZ = z
        rw [Iso.hom_inv_id_assoc]; rfl
      · rw [hbo]; rintro _ ⟨q, hq, rfl⟩; exact hfsub hq
    obtain ⟨b, hη'b, hsb⟩ := exists_basic hW'aff (G := ⟨(closure ({s η} : Set Y'))ᶜ,
      isClosed_closure.isOpen_compl⟩) hη'W' hnotcl
    have hsb_not : s η ∉ Y'.basicOpen b := fun hm =>
      hsb hm (subset_closure (Set.mem_singleton _))
    have hb_ne : b ≠ 0 := fun h0 => by
      rw [h0, Scheme.basicOpen_zero] at hη'b; exact hη'b
    let u : Y.presheaf.stalk (h η') := (inv (h.stalkMap η')) (Y'.presheaf.germ W' η' hη'W' b)
    have hu : h.stalkMap η' u = Y'.presheaf.germ W' η' hη'W' b := by
      change (inv (h.stalkMap η') ≫ h.stalkMap η') _ = _
      rw [IsIso.inv_hom_id]; rfl
    obtain ⟨W₀, hηW₀, r₀, hr₀⟩ := Y.presheaf.exists_germ_eq u
    obtain ⟨a, hηa, haSubW₀⟩ := exists_basic hWaff hηW (hhη' ▸ hηW₀)
    have hha : h η' ∈ Y.basicOpen a := hhη'.symm ▸ hηa
    have hloc := hWaff.isLocalization_basicOpen a
    obtain ⟨⟨r₁, _, m, rfl⟩, hmk⟩ :=
      @IsLocalization.mk'_surjective A _ (Submonoid.powers a) Γ(Y, Y.basicOpen a) _ _ hloc
        (Y.presheaf.map (homOfLE haSubW₀).op r₀)
    have hmul_eq : Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op (a ^ m) *
        Y.presheaf.map (homOfLE haSubW₀).op r₀ =
        Y.presheaf.map (homOfLE (Y.basicOpen_le a)).op r₁ := by
      rw [← hmk]
      exact @IsLocalization.mk'_spec' A _ (Submonoid.powers a) Γ(Y, Y.basicOpen a) _ _ hloc
        r₁ ⟨a ^ m, m, rfl⟩
    have hu_eq : Y.presheaf.germ W (h η') hhW (a ^ m) * u =
        Y.presheaf.germ W (h η') hhW r₁ := by
      rw [← hr₀, ← Y.presheaf.germ_res_apply (homOfLE haSubW₀) (h η') hha r₀,
        ← Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le a)) (h η') hha (a ^ m),
        ← Y.presheaf.germ_res_apply (homOfLE (Y.basicOpen_le a)) (h η') hha r₁,
        ← map_mul, hmul_eq]
    have hB_germ : Y'.presheaf.germ W' η' hη'W' (φ (a ^ m) * b) =
        Y'.presheaf.germ W' η' hη'W' (φ r₁) := by
      rw [map_mul, ← hgerm_eq (a ^ m), ← hgerm_eq r₁, ← hu, ← map_mul, hu_eq]
    obtain ⟨W₁, hη'W₁, hle1, hle2, hres_eq⟩ := Y'.presheaf.germ_eq η' hη'W' hη'W' _ _ hB_germ
    obtain ⟨d, hη'd, hdSub⟩ := exists_basic hW'aff hη'W' hη'W₁
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, Scheme.basicOpen_zero] at hη'd; exact hη'd
    have hres_d : Y'.presheaf.map (homOfLE (Y'.basicOpen_le d)).op (φ (a ^ m) * b) =
        Y'.presheaf.map (homOfLE (Y'.basicOpen_le d)).op (φ r₁) := by
      have hc1 : homOfLE (Y'.basicOpen_le d) = homOfLE hdSub ≫ hle1 := Subsingleton.elim _ _
      have hc2 : homOfLE (Y'.basicOpen_le d) = homOfLE hdSub ≫ hle2 := Subsingleton.elim _ _
      conv_lhs => rw [hc1, op_comp, Y'.presheaf.map_comp, ConcreteCategory.comp_apply, hres_eq]
      conv_rhs => rw [hc2, op_comp, Y'.presheaf.map_comp, ConcreteCategory.comp_apply]
    have hlocd := hW'aff.isLocalization_basicOpen d
    obtain ⟨⟨_, k, rfl⟩, hdk⟩ :=
      (@IsLocalization.eq_iff_exists B _ (Submonoid.powers d) Γ(Y', Y'.basicOpen d) _ _
        hlocd).mp hres_d
    have hB_eq : φ (a ^ m) * b = φ r₁ := mul_left_cancel₀ (pow_ne_zero k hd_ne) hdk
    have hmap_basic : ∀ c : A, s η ∈ Y'.basicOpen (φ c) ↔ η ∈ Y.basicOpen c := by
      intro c
      have hpre : (h ⁻¹ᵁ Y.basicOpen c) ⊓ W' = Y'.basicOpen (φ c) := by
        rw [Scheme.preimage_basicOpen, inf_comm, ← Y'.basicOpen_res _ (homOfLE hW'sub).op]
        rfl
      have hiff : s η ∈ (h ⁻¹ᵁ Y.basicOpen c) ⊓ W' ↔ s η ∈ Y'.basicOpen (φ c) := by rw [hpre]
      rw [← hiff]
      change h (s η) ∈ Y.basicOpen c ∧ s η ∈ W' ↔ η ∈ Y.basicOpen c
      rw [hhs]
      exact ⟨fun hc => hc.1, fun hc => ⟨hc, hsW'⟩⟩
    have hr1_not : s η ∉ Y'.basicOpen (φ r₁) := by
      rw [← hB_eq, Scheme.basicOpen_mul]
      exact fun hm => hsb_not hm.2
    have hr1_zero : r₁ = 0 := by
      by_contra hr1_ne
      have hne_bo : (Y.basicOpen r₁ : Set Y).Nonempty := by
        by_contra hempty
        have hbot : Y.basicOpen r₁ = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp hempty)
        have hsub : Subsingleton Γ(Y, Y.basicOpen r₁) := by rw [hbot]; infer_instance
        have h0 : (1 : Γ(Y, Y.basicOpen r₁)) = 0 := Subsingleton.elim _ _
        have hloc1 := hWaff.isLocalization_basicOpen r₁
        have hmap0 : Y.presheaf.map (homOfLE (Y.basicOpen_le r₁)).op 1 =
            Y.presheaf.map (homOfLE (Y.basicOpen_le r₁)).op 0 := by
          rw [map_one, map_zero, h0]
        obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
          (@IsLocalization.eq_iff_exists A _ (Submonoid.powers r₁) Γ(Y, Y.basicOpen r₁) _ _
            hloc1).mp hmap0
        simp only [mul_one, mul_zero] at hk
        exact pow_ne_zero k hr1_ne hk
      have hη_r1 : η ∈ Y.basicOpen r₁ :=
        ((genericPoint_spec Y).mem_open_set_iff (Y.basicOpen r₁).isOpen).mpr
          (by simpa using hne_bo)
      exact hr1_not ((hmap_basic r₁).mpr hη_r1)
    rw [hr1_zero, map_zero] at hB_eq
    have hφa_ne : φ (a ^ m) ≠ 0 := fun h0 => by
      have hηam : η ∈ Y.basicOpen (a ^ m) := by
        cases m with
        | zero => simpa [pow_zero, Scheme.basicOpen_one] using hηW
        | succ l => rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos l)]
      have hm' := (hmap_basic (a ^ m)).mpr hηam
      rw [h0, Scheme.basicOpen_zero] at hm'
      exact hm'
    exact hb_ne ((mul_eq_zero.mp hB_eq).resolve_left hφa_ne)
  let Weq : Y'.Opens := V ⊓ (h ≫ s) ⁻¹ᵁ V
  have hη'Weq : η' ∈ Weq := ⟨hη'V, show s (h η') ∈ V by rw [hhη', hsη]; exact hη'V⟩
  have hWeq_eq : Weq.ι ≫ (h ≫ s) = Weq.ι := by
    let α₁ : (Weq : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
      IsOpenImmersion.lift V.ι (Weq.ι ≫ (h ≫ s)) (by
        rintro _ ⟨z, rfl⟩; exact ⟨⟨(h ≫ s) z.1, z.2.2⟩, rfl⟩)
    let α₂ : (Weq : Scheme.{u}) ⟶ (V : Scheme.{u}) := Y'.homOfLE inf_le_left
    have hα₁ : α₁ ≫ V.ι = Weq.ι ≫ (h ≫ s) := IsOpenImmersion.lift_fac _ _ _
    have hα₂ : α₂ ≫ V.ι = Weq.ι := Y'.homOfLE_ι inf_le_left
    have hmono : Mono (V.ι ≫ h) := by rw [← he]; exact mono_comp _ _
    have hαeq : α₁ = α₂ := by
      rw [← cancel_mono (V.ι ≫ h)]
      calc α₁ ≫ V.ι ≫ h = (α₁ ≫ V.ι) ≫ h := (Category.assoc _ _ _).symm
        _ = Weq.ι ≫ h ≫ s ≫ h := by simp [hα₁, Category.assoc]
        _ = Weq.ι ≫ h := by rw [hsh, Category.comp_id]
        _ = α₂ ≫ V.ι ≫ h := by rw [← hα₂, Category.assoc]
    rw [← hα₁, hαeq, hα₂]
  have hsp : (h ≫ s) ≫ pY' = 𝟙 Y' ≫ pY' := by
    have hsp' : s ≫ pY' = pY := by rw [← hhp, ← Category.assoc, hsh, Category.id_comp]
    rw [Category.assoc, hsp', hhp, Category.id_comp]
  let L : Y' ⟶ pullback pY' pY' := pullback.lift (h ≫ s) (𝟙 Y') hsp
  let diag : Y' ⟶ pullback pY' pY' := pullback.diagonal pY'
  let eqι : pullback L diag ⟶ Y' := pullback.fst L diag
  have hci_diag : IsClosedImmersion diag := inferInstance
  have hci : IsClosedImmersion eqι := inferInstance
  let wLift : (Weq : Scheme.{u}) ⟶ pullback L diag :=
    pullback.lift Weq.ι Weq.ι (by
      apply pullback.hom_ext
      · simp only [L, diag, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, hWeq_eq,
          Category.comp_id]
      · simp only [L, diag, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id])
  have hwSub : (Weq : Set Y') ⊆ Set.range eqι := fun z hz =>
    ⟨wLift ⟨z, hz⟩, by
      let pz : (Weq : Scheme.{u}) := ⟨z, hz⟩
      have h1 : eqι (wLift pz) = (wLift ≫ eqι) pz := (Scheme.Hom.comp_apply wLift eqι pz).symm
      rw [h1, pullback.lift_fst]; rfl⟩
  have hclosed : IsClosed (Set.range eqι) := eqι.isClosedEmbedding.isClosed_range
  have hsurj : Surjective eqι := ⟨fun y => by
    by_contra hny
    obtain ⟨w, -, hw1, hw2⟩ := (IrreducibleSpace.isIrreducible_univ Y').2
      Weq (Set.range eqι)ᶜ Weq.isOpen hclosed.isOpen_compl
      ⟨η', trivial, hη'Weq⟩ ⟨y, trivial, hny⟩
    exact hw2 (hwSub hw1)⟩
  have hiso : IsIso eqι := isIso_of_isClosedImmersion_of_surjective eqι
  rw [← cancel_epi eqι]
  have hcomm : eqι ≫ L = pullback.snd L diag ≫ diag := pullback.condition
  have h1 := congr_arg (· ≫ pullback.fst pY' pY') hcomm
  have h2 := congr_arg (· ≫ pullback.snd pY' pY') hcomm
  simp only [Category.assoc, L, diag, pullback.lift_fst, pullback.lift_snd,
    pullback.diagonal_fst, pullback.diagonal_snd] at h1 h2
  exact h1.trans h2.symm

/-! ### Section 2: Projective space `ℙ^n_k` polynomial charts, normality, and Krull dimension -/

section ProjSpaceCharts

variable (k : Type u) [Field k]

private abbrev 𝒜P (n : ℕ) : ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

private noncomputable def UY (n : ℕ) (i : Fin (n + 1)) : (ProjectiveSpace k n).Opens :=
  @Proj.basicOpen _ _ _ _ _ (𝒜P k n) MvPolynomial.gradedAlgebra (MvPolynomial.X i)

private lemma X_mem_𝒜P1 (n : ℕ) (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ∈ 𝒜P k n 1 :=
  MvPolynomial.isHomogeneous_X k i

private noncomputable def dehomAlg (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (Fin.insertNth i (1 : MvPolynomial (Fin n) k) MvPolynomial.X)

private noncomputable def projAwayFrom (n : ℕ) (i : Fin (n + 1)) :
    HomogeneousLocalization.Away (𝒜P k n)
      (MvPolynomial.X i) →+* MvPolynomial (Fin n) k :=
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  (IsLocalization.Away.lift (MvPolynomial.X i) (g := (dehomAlg k n i).toRingHom)
    (by simp [dehomAlg])).comp (hlocValHom (𝒜P k n) _)

private noncomputable def projAwayTo (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Fin n) k →+*
      HomogeneousLocalization.Away (𝒜P k n) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (𝒜P k n) _).comp
      (algebraMap k (𝒜P k n 0)))
    (fun j => HomogeneousLocalization.mk
      ⟨1, ⟨MvPolynomial.X (i.succAbove j), X_mem_𝒜P1 k n (i.succAbove j)⟩,
        ⟨MvPolynomial.X i, X_mem_𝒜P1 k n i⟩, Submonoid.mem_powers _⟩)

private noncomputable def projAwayEquiv (n : ℕ) (i : Fin (n + 1)) :
    HomogeneousLocalization.Away (𝒜P k n)
      (MvPolynomial.X i) ≃+* MvPolynomial (Fin n) k := by
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  let toF := projAwayTo k n i
  let frF := projAwayFrom k n i
  have hfr_mk : ∀ (d : ℕ) (p : MvPolynomial (Fin (n + 1)) k) (hp : p ∈ 𝒜P k n d)
      (q : MvPolynomial (Fin (n + 1)) k) (hq : q ∈ 𝒜P k n d)
      (hqm : q ∈ Submonoid.powers (MvPolynomial.X i)),
      frF (HomogeneousLocalization.mk ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm⟩) = dehomAlg k n i p := by
    intro d p hp q hq hqm
    have ⟨m, hm⟩ : ∃ m : ℕ, MvPolynomial.X i ^ m = q := hqm
    have h1 := away_lift_val_mk (𝒜P k n) (MvPolynomial.X i) (dehomAlg k n i).toRingHom
      (by simp [dehomAlg]) d ⟨p, hp⟩ ⟨q, hq⟩ hqm
    have hq1 : (dehomAlg k n i).toRingHom q = 1 := by rw [← hm]; simp [dehomAlg, map_pow]
    rw [hq1, mul_one] at h1
    exact h1
  have hfc : ∀ r : k, toF (MvPolynomial.C r) =
      HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩,
        ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ := fun r => by
    apply HomogeneousLocalization.val_injective
    have hev : toF (MvPolynomial.C r) = HomogeneousLocalization.fromZeroRingHom (𝒜P k n) _
        (algebraMap k (𝒜P k n 0) r) := MvPolynomial.eval₂Hom_C _ _ r
    rw [hev]
    exact congr_arg (fun num => (Localization.mk num ⟨1, Submonoid.one_mem _⟩ : Localization.Away
      _))
      (by change algebraMap k (MvPolynomial _ k) _ = _; rw [MvPolynomial.algebraMap_eq])
  have hleft : frF.comp toF = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; change frF (toF (MvPolynomial.C r)) = _; rw [hfc r]
      exact (hfr_mk 0 _ _ _ _ _).trans (by simp [dehomAlg])
    · intro j; change frF (toF (MvPolynomial.X j)) = _
      have hxj : toF (MvPolynomial.X j) = HomogeneousLocalization.mk
          ⟨1, ⟨MvPolynomial.X (i.succAbove j), X_mem_𝒜P1 k n (i.succAbove j)⟩,
            ⟨MvPolynomial.X i, X_mem_𝒜P1 k n i⟩, Submonoid.mem_powers _⟩ :=
        MvPolynomial.eval₂Hom_X' _ _ j
      rw [hxj, hfr_mk]; simp [dehomAlg]
  have hright : ∀ z, toF (frF z) = z := by
    intro z
    induction z using Quotient.inductionOn' with
    | h num =>
      obtain ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm0⟩ := num
      have ⟨m, hqm⟩ : ∃ m : ℕ, MvPolynomial.X i ^ m = q := hqm0
      dsimp only at hqm
      have hxi_pow : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) k) ^ m ∈ 𝒜P k n m := by
        simpa using SetLike.pow_mem_graded m (X_mem_𝒜P1 k n i)
      have hdm : d = m := by
        by_contra hne
        have h1 : q ∈ 𝒜P k n m := hqm ▸ hxi_pow
        have hne0 := DirectSum.decompose_of_mem_ne (𝒜P k n) hq (show d ≠ m from hne)
        have hsame := DirectSum.decompose_of_mem_same (𝒜P k n) h1
        have hq0 : q = 0 := by rw [← hsame, hne0]
        exact pow_ne_zero m (MvPolynomial.X_ne_zero i) (hqm.trans hq0)
      subst hdm
      change toF (frF (HomogeneousLocalization.mk ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm0⟩)) =
        HomogeneousLocalization.mk ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm0⟩
      rw [hfr_mk d p hp q hq hqm0]
      have hmono : ∀ (s : Fin (n + 1) →₀ ℕ) (r : k), (∑ a, s a) = d →
          (toF (dehomAlg k n i (MvPolynomial.monomial s r))).val =
            Localization.mk (MvPolynomial.monomial s r) ⟨q, hqm0⟩ := by
        intro s r hsd
        have hmon_eq : MvPolynomial.monomial s r =
            MvPolynomial.C r * ∏ a : Fin (n + 1), MvPolynomial.X a ^ s a := by
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hsplit : (∏ a : Fin (n + 1),
            (MvPolynomial.X a : MvPolynomial (Fin (n + 1)) k) ^ s a) =
            MvPolynomial.X i ^ s i *
              ∏ j : Fin n, MvPolynomial.X (i.succAbove j) ^ s (i.succAbove j) :=
          Fin.prod_univ_succAbove _ i
        have hsum_split : s i + ∑ j : Fin n, s (i.succAbove j) = d :=
          (Fin.sum_univ_succAbove s i).symm.trans hsd
        have hdehom : dehomAlg k n i (MvPolynomial.monomial s r) =
            MvPolynomial.C r * ∏ j : Fin n, MvPolynomial.X j ^ s (i.succAbove j) := by
          rw [hmon_eq, map_mul, hsplit, map_mul, map_pow, map_prod]; simp [dehomAlg]
        have hprod_val : ∀ (S : Finset (Fin n)),
            (toF (∏ j ∈ S, MvPolynomial.X j ^ s (i.succAbove j))).val =
              Localization.mk (∏ j ∈ S, MvPolynomial.X (i.succAbove j) ^ s (i.succAbove j))
                ⟨MvPolynomial.X i ^ (∑ j ∈ S, s (i.succAbove j)),
                  Submonoid.pow_mem _ (Submonoid.mem_powers _) _⟩ := by
          classical
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert j S hj ih =>
            simp only [Finset.prod_insert hj, Finset.sum_insert hj, map_mul, map_pow,
              HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]
            have hxj : (toF (MvPolynomial.X j)).val =
                Localization.mk (MvPolynomial.X (i.succAbove j))
                  ⟨MvPolynomial.X i, Submonoid.mem_powers _⟩ := by
              change (projAwayTo k n i (MvPolynomial.X j)).val = _
              rw [projAwayTo, MvPolynomial.eval₂Hom_X']; rfl
            rw [hxj, Localization.mk_pow, Localization.mk_mul]
            simp [pow_add]
        rw [hdehom, map_mul, HomogeneousLocalization.val_mul, hfc r, hprod_val Finset.univ]
        change Localization.mk (MvPolynomial.C r) ⟨1, _⟩ * _ = _
        simp only [Localization.mk_mul, ← hqm]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
        rw [hmon_eq, hsplit, ← hsum_split, pow_add]
        ring
      have hp_sum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) := p.as_sum
      have hdeg_s : ∀ s ∈ p.support, (∑ a, s a) = d := fun s hs => by
        have h1 := hp (MvPolynomial.mem_support_iff.mp hs)
        rw [← h1, Finsupp.weight_apply, Finsupp.sum]
        refine (Finset.sum_subset (Finset.subset_univ _)
          (fun a _ ha => Finsupp.notMem_support_iff.mp ha)).symm.trans ?_
        simp [smul_eq_mul]
      conv_lhs => rw [hp_sum, map_sum, map_sum]
      apply HomogeneousLocalization.val_injective
      have hvs : (∑ s ∈ p.support,
            toF (dehomAlg k n i (MvPolynomial.monomial s (p.coeff s)))).val =
          ∑ s ∈ p.support,
            (toF (dehomAlg k n i (MvPolynomial.monomial s (p.coeff s)))).val :=
        map_sum (hlocValHom (𝒜P k n) (MvPolynomial.X i)) _ _
      let mkF : MvPolynomial (Fin (n + 1)) k →+ Localization.Away (MvPolynomial.X i) :=
        { toFun := fun f => Localization.mk f ⟨q, hqm0⟩
          map_zero' := Localization.mk_zero _
          map_add' := fun f₁ f₂ => (Localization.add_mk_self f₁ ⟨q, hqm0⟩ f₂).symm }
      have hrhs_eq : (HomogeneousLocalization.mk ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm0⟩).val = mkF p := by
        rw [HomogeneousLocalization.val_mk]; rfl
      have hsum_mk : mkF p = ∑ s ∈ p.support, Localization.mk
          (MvPolynomial.monomial s (p.coeff s)) ⟨q, hqm0⟩ := by
        conv_lhs => rw [hp_sum]
        exact map_sum mkF _ _
      rw [hvs, hrhs_eq, hsum_mk]
      exact Finset.sum_congr rfl (fun s hs => hmono s (p.coeff s) (hdeg_s s hs))
  exact
    { toFun := frF
      invFun := toF
      left_inv := hright
      right_inv := fun y => RingHom.congr_fun hleft y
      map_mul' := map_mul frF
      map_add' := map_add frF }

private noncomputable def UYIso (n : ℕ) (i : Fin (n + 1)) :
    (UY k n i : Scheme.{u}) ≅ Spec (CommRingCat.of (MvPolynomial (Fin n) k)) :=
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  Proj.basicOpenIsoSpec (𝒜P k n) (MvPolynomial.X i) (X_mem_𝒜P1 k n i) Nat.one_pos ≪≫
    specIsoOfRingEquiv (projAwayEquiv k n i)

private lemma UYIso_toSpec (n : ℕ) (i : Fin (n + 1)) :
    (UYIso k n i).inv ≫ (UY k n i).ι ≫ projectiveSpaceToSpec k n =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) := by
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  have h1 : (Proj.basicOpenIsoSpec (𝒜P k n) (MvPolynomial.X i) (X_mem_𝒜P1 k n i)
        Nat.one_pos).inv ≫ (UY k n i).ι ≫ Proj.toSpecZero (𝒜P k n) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (𝒜P k n) _)) := by
    exact (Proj.basicOpenIsoSpec_inv_ι_assoc (𝒜P k n) (MvPolynomial.X i) (X_mem_𝒜P1 k n i)
      Nat.one_pos (Proj.toSpecZero (𝒜P k n))).trans <| Proj.awayι_toSpecZero (𝒜P k n)
        (MvPolynomial.X i) (X_mem_𝒜P1 k n i) Nat.one_pos
  have hinv : (UYIso k n i).inv = (specIsoOfRingEquiv (projAwayEquiv k n i)).inv ≫
      (Proj.basicOpenIsoSpec (𝒜P k n) (MvPolynomial.X i) (X_mem_𝒜P1 k n i) Nat.one_pos).inv := rfl
  calc (UYIso k n i).inv ≫ (UY k n i).ι ≫ projectiveSpaceToSpec k n
      = (specIsoOfRingEquiv (projAwayEquiv k n i)).inv ≫
          ((Proj.basicOpenIsoSpec (𝒜P k n) (MvPolynomial.X i) (X_mem_𝒜P1 k n i)
            Nat.one_pos).inv ≫ (UY k n i).ι ≫ Proj.toSpecZero (𝒜P k n)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (𝒜P k n 0))) := by
        simp only [hinv, projectiveSpaceToSpec, Category.assoc]; rfl
    _ = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) := by
        rw [h1, specIsoOfRingEquiv_inv, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        apply congr_arg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext (fun r => ?_)
        apply (projAwayEquiv k n i).symm.injective
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk _).val =
          (projAwayTo k n i (MvPolynomial.C r)).val
        rw [projAwayTo, MvPolynomial.eval₂Hom_C]
        rfl

private lemma UY_cover (n : ℕ) (x : ProjectiveSpace k n) :
    ∃ i : Fin (n + 1), x ∈ UY k n i := by
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  by_contra hall
  have hmem : ∀ i : Fin (n + 1), MvPolynomial.X i ∈ x.asHomogeneousIdeal.toIdeal := fun i => by
    by_contra hni; exact hall ⟨i, hni⟩
  apply x.not_irrelevant_le
  intro p hp
  have hp0 : p.coeff 0 = 0 := by
    have hdec_mv : ∀ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) k),
        (DirectSum.decompose (𝒜P k n) f e : MvPolynomial (Fin (n + 1)) k) =
          MvPolynomial.homogeneousComponent e f := fun e f => by
      classical
      have hf := (DirectSum.sum_support_decompose (𝒜P k n) f).symm
      have h1 := congr_arg (MvPolynomial.homogeneousComponent e) hf
      rw [map_sum] at h1
      rw [h1, Finset.sum_eq_single e]
      · have he : MvPolynomial.IsHomogeneous
            (DirectSum.decompose (𝒜P k n) f e : MvPolynomial (Fin (n + 1)) k) e :=
          (DirectSum.decompose (𝒜P k n) f e).2
        ext s; simp only [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hs
        · rfl
        · by_contra hne
          apply hs; have h1 := he hne
          rw [← h1, Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          exact (Finset.sum_subset (Finset.subset_univ s.support)
            (fun _ _ h => Finsupp.notMem_support_iff.mp h)).symm
      · intro b _ hbe
        have hb : MvPolynomial.IsHomogeneous
            (DirectSum.decompose (𝒜P k n) f b : MvPolynomial (Fin (n + 1)) k) b :=
          (DirectSum.decompose (𝒜P k n) f b).2
        ext s; simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with hs
        · by_contra hne
          apply hbe; have h1 := hb hne
          rw [← h1, ← hs, Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          exact Finset.sum_subset (Finset.subset_univ s.support)
            (fun _ _ h => Finsupp.notMem_support_iff.mp h)
        · rfl
      · intro hne; simp [DFinsupp.notMem_support_iff.mp hne]
    have h0 : (DirectSum.decompose (𝒜P k n) p 0 : MvPolynomial (Fin (n + 1)) k) = 0 := hp
    rw [hdec_mv 0 p] at h0
    simpa [MvPolynomial.coeff_homogeneousComponent] using congr_arg (MvPolynomial.coeff 0) h0
  rw [p.as_sum]
  refine Submodule.sum_mem _ (fun s hs => ?_)
  have hsne : s ≠ 0 := fun h0 => MvPolynomial.mem_support_iff.mp hs (h0 ▸ hp0)
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), 0 < s i := by
    by_contra h
    apply hsne; ext j
    by_contra hj
    exact h ⟨j, Nat.pos_of_ne_zero hj⟩
  rw [MvPolynomial.monomial_eq]
  have hdvd : MvPolynomial.X i ∣ s.prod (fun a e =>
      (MvPolynomial.X a : MvPolynomial (Fin (n + 1)) k) ^ e) :=
    dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hi))
      (Finset.dvd_prod_of_mem _ (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hi)))
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, ← mul_assoc, mul_comm (MvPolynomial.C _), mul_assoc]
  exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hmem i)

private lemma UY_inter (n : ℕ) (i j : Fin (n + 1)) :
    ((UY k n i ⊓ UY k n j : (ProjectiveSpace k n).Opens) :
      Set (ProjectiveSpace k n)).Nonempty := by
  let _ : GradedRing (𝒜P k n) := MvPolynomial.gradedAlgebra
  let ev1 : MvPolynomial (Fin (n + 1)) k →+* Polynomial k :=
    (MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial k))).toRingHom
  let I : Ideal (MvPolynomial (Fin (n + 1)) k) := RingHom.ker ev1
  have hIp : I.IsPrime := RingHom.ker_isPrime ev1
  have hev_mon : ∀ (s : Fin (n + 1) →₀ ℕ) (r : k),
      ev1 (MvPolynomial.monomial s r) = Polynomial.monomial (∑ a, s a) r := fun s r => by
    rw [MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _), map_prod]
    simp [ev1, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hIhom : I.IsHomogeneous (𝒜P k n) := by
    intro d p hp
    change ev1 (DirectSum.decompose (𝒜P k n) p d : MvPolynomial (Fin (n + 1)) k) = 0
    have hdec_mv : ∀ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) k),
        (DirectSum.decompose (𝒜P k n) f e : MvPolynomial (Fin (n + 1)) k) =
          MvPolynomial.homogeneousComponent e f := fun e f => by
      classical
      have hf := (DirectSum.sum_support_decompose (𝒜P k n) f).symm
      have h1 := congr_arg (MvPolynomial.homogeneousComponent e) hf
      rw [map_sum] at h1
      rw [h1, Finset.sum_eq_single e]
      · have he : MvPolynomial.IsHomogeneous
            (DirectSum.decompose (𝒜P k n) f e : MvPolynomial (Fin (n + 1)) k) e :=
          (DirectSum.decompose (𝒜P k n) f e).2
        ext s; simp only [MvPolynomial.coeff_homogeneousComponent]
        split_ifs with hs
        · rfl
        · by_contra hne
          apply hs; have h1 := he hne
          rw [← h1, Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          exact (Finset.sum_subset (Finset.subset_univ s.support)
            (fun _ _ h => Finsupp.notMem_support_iff.mp h)).symm
      · intro b _ hbe
        have hb : MvPolynomial.IsHomogeneous
            (DirectSum.decompose (𝒜P k n) f b : MvPolynomial (Fin (n + 1)) k) b :=
          (DirectSum.decompose (𝒜P k n) f b).2
        ext s; simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
        split_ifs with hs
        · by_contra hne
          apply hbe; have h1 := hb hne
          rw [← h1, ← hs, Finsupp.degree_eq_sum, Finsupp.weight_apply, Finsupp.sum]
          simp only [Pi.one_apply, smul_eq_mul, mul_one]
          exact Finset.sum_subset (Finset.subset_univ s.support)
            (fun _ _ h => Finsupp.notMem_support_iff.mp h)
        · rfl
      · intro hne; simp [DFinsupp.notMem_support_iff.mp hne]
    have hdec_eq := hdec_mv d p
    rw [hdec_eq]
    have hcd : (ev1 p).coeff d = 0 := by rw [show ev1 p = 0 from hp]; simp
    have hcd2 : (ev1 p).coeff d = ∑ s ∈ p.support, if (∑ a, s a) = d then p.coeff s else 0 := by
      conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
      simp [hev_mon, Polynomial.coeff_monomial]
    have hhc : MvPolynomial.homogeneousComponent d p =
        ∑ s ∈ p.support, if (∑ a, s a) = d then MvPolynomial.monomial s (p.coeff s) else 0 := by
      ext s
      simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
      rw [Finsupp.degree_eq_sum]
      by_cases hs : s ∈ p.support
      · rw [Finset.sum_eq_single s]
        · by_cases hd : (∑ a, s a) = d <;> simp [hd]
        · intro t _ hts
          by_cases hd : (∑ a, t a) = d <;> simp [hd, MvPolynomial.coeff_monomial, hts]
        · intro hns; exact False.elim (hns hs)
      · have hz : (∑ t ∈ p.support, MvPolynomial.coeff s
            (if (∑ a, t a) = d then MvPolynomial.monomial t (p.coeff t) else 0)) = 0 :=
          Finset.sum_eq_zero (fun t ht => by
            have hts : t ≠ s := fun h => hs (h ▸ ht)
            by_cases hd : (∑ a, t a) = d <;> simp [hd, MvPolynomial.coeff_monomial, hts])
        have hcs : p.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
        rw [hz, hcs]; split_ifs <;> rfl
    rw [hhc, map_sum]
    have hsm : (∑ s ∈ p.support,
        ev1 (if (∑ a, s a) = d then MvPolynomial.monomial s (p.coeff s) else 0)) =
        Polynomial.monomial d (∑ s ∈ p.support, if (∑ a, s a) = d then p.coeff s else 0) := by
      rw [map_sum (Polynomial.monomial d)]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs with h <;> simp [hev_mon, h]
    rw [hsm, ← hcd2, hcd, map_zero]
  have hXnot : ∀ a : Fin (n + 1), MvPolynomial.X a ∉ I := fun a ha =>
    (fun h : (Polynomial.X : Polynomial k) = 0 => (@one_ne_zero k _ _) (by
      simpa using congr_arg (fun q => q.coeff 1) h))
    (by simpa [I, ev1] using (show ev1 (MvPolynomial.X a) = 0 from ha))
  let pt : ProjectiveSpace k n :=
    { asHomogeneousIdeal := ⟨I, hIhom⟩
      isPrime := hIp
      not_irrelevant_le := fun hle => hXnot 0 (hle
        (DirectSum.decompose_of_mem_ne (𝒜P k n) (X_mem_𝒜P1 k n 0) one_ne_zero)) }
  exact ⟨pt, hXnot i, hXnot j⟩

private lemma projSpace_props (n : ℕ) :
    IsNormalProjectiveVariety k (projectiveSpaceToSpec k n) ∧
      Smooth (projectiveSpaceToSpec k n) ∧
      topologicalKrullDim (ProjectiveSpace k n) = (n : WithBot ℕ∞) := by
  obtain ⟨hint, hnorm, hsm, hdim⟩ :=
    scheme_props_of_poly_cover k (ProjectiveSpace k n) (projectiveSpaceToSpec k n) n
      (UY k n) (UY_cover k n) (UY_inter k n) (UYIso k n) (UYIso_toSpec k n)
  exact ⟨⟨hint, hnorm, ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩⟩, hsm, hdim⟩

end ProjSpaceCharts

/-! ### Section 3: The smooth projective toric 3-fold `X = Bl_p(ℙ²_k ×_k ℙ¹_k)` -/

private def toricMonoid : AddSubmonoid (Fin 4 → ℤ) where
  carrier := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3 ∧
    v 1 + v 2 ≤ 2 * v 0 ∧ v 3 ≤ 2 * v 0 ∧ v 0 ≤ v 1 + v 2 + v 3}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩
    simp only [Set.mem_ofPred_eq, Pi.add_apply]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private def degM : toricMonoid →+ ℕ where
  toFun m := (m.1 0).toNat
  map_zero' := rfl
  map_add' m₁ m₂ := Int.toNat_add m₁.2.1 m₂.2.1

private lemma degM_coe (m : toricMonoid) : (degM m : ℤ) = m.1 0 :=
  Int.toNat_of_nonneg m.2.1

private def mkM (d a b c : ℤ) (h : 0 ≤ d ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a + b ≤ 2 * d ∧ c ≤ 2 * d ∧ d ≤ a + b + c) : toricMonoid :=
  ⟨![d, a, b, c], h⟩

private def vert : Fin 8 → toricMonoid
  | 0 => mkM 1 1 0 0 (by omega)
  | 1 => mkM 1 0 1 0 (by omega)
  | 2 => mkM 1 0 0 1 (by omega)
  | 3 => mkM 1 2 0 0 (by omega)
  | 4 => mkM 1 0 2 0 (by omega)
  | 5 => mkM 1 0 0 2 (by omega)
  | 6 => mkM 1 2 0 2 (by omega)
  | 7 => mkM 1 0 2 2 (by omega)

private def edge : Fin 8 → Fin 3 → (Fin 3 → ℤ)
  | 0 => ![![1, 0, 0], ![-1, 1, 0], ![-1, 0, 1]]
  | 1 => ![![1, -1, 0], ![0, 1, 0], ![0, -1, 1]]
  | 2 => ![![1, 0, -1], ![0, 1, -1], ![0, 0, 1]]
  | 3 => ![![-1, 0, 0], ![-1, 1, 0], ![0, 0, 1]]
  | 4 => ![![0, -1, 0], ![1, -1, 0], ![0, 0, 1]]
  | 5 => ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  | 6 => ![![-1, 0, 0], ![-1, 1, 0], ![0, 0, -1]]
  | 7 => ![![0, -1, 0], ![1, -1, 0], ![0, 0, -1]]

private def invEdge (r : Fin 8) (w : Fin 3 → ℤ) : Fin 3 → ℤ :=
  match r with
  | 0 => ![w 0 + w 1 + w 2, w 1, w 2]
  | 1 => ![w 0, w 0 + w 1 + w 2, w 2]
  | 2 => ![w 0, w 1, w 0 + w 1 + w 2]
  | 3 => ![-w 0 - w 1, w 1, w 2]
  | 4 => ![-w 0 - w 1, w 0, w 2]
  | 5 => ![w 0, w 1, -w 2]
  | 6 => ![-w 0 - w 1, w 1, -w 2]
  | 7 => ![-w 0 - w 1, w 0, -w 2]

private def mTail (m : toricMonoid) : Fin 3 → ℤ := ![m.1 1, m.1 2, m.1 3]

private lemma vert_deg (r : Fin 8) : degM (vert r) = 1 := by fin_cases r <;> rfl

private def vertStep (r : Fin 8) (j : Fin 3) : toricMonoid :=
  ⟨![1, (vert r).1 1 + edge r j 0, (vert r).1 2 + edge r j 1, (vert r).1 3 + edge r j 2], by
    fin_cases r <;> fin_cases j <;> simp [vert, mkM, edge, toricMonoid]⟩

private lemma vertStep_deg (r : Fin 8) (j : Fin 3) : degM (vertStep r j) = 1 := by
  fin_cases r <;> fin_cases j <;> rfl

private lemma vertStep_tail (r : Fin 8) (j : Fin 3) :
    mTail (vertStep r j) - mTail (vert r) = edge r j := by
  ext a; fin_cases r <;> fin_cases j <;> fin_cases a <;> simp [vertStep, mTail, vert, mkM, edge]

private lemma invEdge_left (r : Fin 8) (n : Fin 3 → ℤ) :
    invEdge r (n 0 • edge r 0 + n 1 • edge r 1 + n 2 • edge r 2) = n := by
  ext j; fin_cases r <;> fin_cases j <;> simp [invEdge, edge] <;> omega

private lemma invEdge_right (r : Fin 8) (w : Fin 3 → ℤ) :
    invEdge r w 0 • edge r 0 + invEdge r w 1 • edge r 1 + invEdge r w 2 • edge r 2 = w := by
  ext a; fin_cases r <;> fin_cases a <;> simp [invEdge, edge] <;> omega

private lemma invEdge_nonneg (r : Fin 8) (m : toricMonoid) (j : Fin 3) :
    0 ≤ invEdge r (mTail m - (degM m : ℤ) • mTail (vert r)) j := by
  have helper : ∀ (d0 a0 b0 c0 : ℤ), 0 ≤ d0 → 0 ≤ a0 → 0 ≤ b0 → 0 ≤ c0 →
      a0 + b0 ≤ 2 * d0 → c0 ≤ 2 * d0 → d0 ≤ a0 + b0 + c0 →
      ∀ (v1 v2 v3 : ℤ), v1 = (vert r).1 1 → v2 = (vert r).1 2 → v3 = (vert r).1 3 →
      0 ≤ invEdge r (![a0 - d0 * v1, b0 - d0 * v2, c0 - d0 * v3]) j := by
    intro d0 a0 b0 c0 _ _ _ _ _ _ _ v1 v2 v3 hv1 hv2 hv3
    fin_cases r
    all_goals
      simp [vert, mkM] at hv1 hv2 hv3
      rw [hv1, hv2, hv3]
      fin_cases j <;> simp [invEdge] <;> omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := m.2
  have heq : mTail m - (degM m : ℤ) • mTail (vert r) =
      ![m.1 1 - m.1 0 * (vert r).1 1, m.1 2 - m.1 0 * (vert r).1 2,
        m.1 3 - m.1 0 * (vert r).1 3] := by
    ext a; fin_cases a <;>
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, degM_coe m] <;> rfl
  rw [heq]
  exact helper (m.1 0) (m.1 1) (m.1 2) (m.1 3) h0 h1 h2 h3 h4 h5 h6 _ _ _ rfl rfl rfl

private def deg1Pt : Fin 17 → toricMonoid
  | ⟨0, _⟩ => mkM 1 0 0 1 (by omega)
  | ⟨1, _⟩ => mkM 1 0 0 2 (by omega)
  | ⟨2, _⟩ => mkM 1 0 1 0 (by omega)
  | ⟨3, _⟩ => mkM 1 0 1 1 (by omega)
  | ⟨4, _⟩ => mkM 1 0 1 2 (by omega)
  | ⟨5, _⟩ => mkM 1 0 2 0 (by omega)
  | ⟨6, _⟩ => mkM 1 0 2 1 (by omega)
  | ⟨7, _⟩ => mkM 1 0 2 2 (by omega)
  | ⟨8, _⟩ => mkM 1 1 0 0 (by omega)
  | ⟨9, _⟩ => mkM 1 1 0 1 (by omega)
  | ⟨10, _⟩ => mkM 1 1 0 2 (by omega)
  | ⟨11, _⟩ => mkM 1 1 1 0 (by omega)
  | ⟨12, _⟩ => mkM 1 1 1 1 (by omega)
  | ⟨13, _⟩ => mkM 1 1 1 2 (by omega)
  | ⟨14, _⟩ => mkM 1 2 0 0 (by omega)
  | ⟨15, _⟩ => mkM 1 2 0 1 (by omega)
  | ⟨16, _⟩ => mkM 1 2 0 2 (by omega)
  | ⟨_ + 17, h⟩ => absurd h (by omega)

private lemma deg1Pt_deg (i : Fin 17) : degM (deg1Pt i) = 1 := by fin_cases i <;> rfl

private lemma mem_range_deg1Pt (m : toricMonoid) (hm : degM m = 1) :
    ∃ i : Fin 17, deg1Pt i = m := by
  obtain ⟨_, _, _, _, _, _, _⟩ := m.2
  have hd : m.1 0 = 1 := by have := degM_coe m; omega
  have mk_eq : ∀ (i : Fin 17), (deg1Pt i).1 1 = m.1 1 → (deg1Pt i).1 2 = m.1 2 →
      (deg1Pt i).1 3 = m.1 3 → deg1Pt i = m := fun i e1 e2 e3 => by
    apply Subtype.ext; ext j; fin_cases j
    · have h1 := degM_coe (deg1Pt i); rw [deg1Pt_deg, Nat.cast_one] at h1
      exact h1.symm.trans hd.symm
    · exact e1
    · exact e2
    · exact e3
  have ha : m.1 1 = 0 ∨ m.1 1 = 1 ∨ m.1 1 = 2 := by omega
  have hb : m.1 2 = 0 ∨ m.1 2 = 1 ∨ m.1 2 = 2 := by omega
  have hcc : m.1 3 = 0 ∨ m.1 3 = 1 ∨ m.1 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hcc with hcc | hcc | hcc
  all_goals try omega
  · exact ⟨0, mk_eq 0 ha.symm hb.symm hcc.symm⟩
  · exact ⟨1, mk_eq 1 ha.symm hb.symm hcc.symm⟩
  · exact ⟨2, mk_eq 2 ha.symm hb.symm hcc.symm⟩
  · exact ⟨3, mk_eq 3 ha.symm hb.symm hcc.symm⟩
  · exact ⟨4, mk_eq 4 ha.symm hb.symm hcc.symm⟩
  · exact ⟨5, mk_eq 5 ha.symm hb.symm hcc.symm⟩
  · exact ⟨6, mk_eq 6 ha.symm hb.symm hcc.symm⟩
  · exact ⟨7, mk_eq 7 ha.symm hb.symm hcc.symm⟩
  · exact ⟨8, mk_eq 8 ha.symm hb.symm hcc.symm⟩
  · exact ⟨9, mk_eq 9 ha.symm hb.symm hcc.symm⟩
  · exact ⟨10, mk_eq 10 ha.symm hb.symm hcc.symm⟩
  · exact ⟨11, mk_eq 11 ha.symm hb.symm hcc.symm⟩
  · exact ⟨12, mk_eq 12 ha.symm hb.symm hcc.symm⟩
  · exact ⟨13, mk_eq 13 ha.symm hb.symm hcc.symm⟩
  · exact ⟨14, mk_eq 14 ha.symm hb.symm hcc.symm⟩
  · exact ⟨15, mk_eq 15 ha.symm hb.symm hcc.symm⟩
  · exact ⟨16, mk_eq 16 ha.symm hb.symm hcc.symm⟩

private lemma deg1Pt_double_eq_verts (i : Fin 17) :
    ∃ r₁ r₂ : Fin 8, deg1Pt i + deg1Pt i = vert r₁ + vert r₂ := by
  have chk : ∀ (r₁ r₂ : Fin 8),
      (deg1Pt i).1 1 + (deg1Pt i).1 1 = (vert r₁).1 1 + (vert r₂).1 1 ∧
      (deg1Pt i).1 2 + (deg1Pt i).1 2 = (vert r₁).1 2 + (vert r₂).1 2 ∧
      (deg1Pt i).1 3 + (deg1Pt i).1 3 = (vert r₁).1 3 + (vert r₂).1 3 →
      deg1Pt i + deg1Pt i = vert r₁ + vert r₂ := by
    rintro r₁ r₂ ⟨e1, e2, e3⟩
    apply Subtype.ext; ext j; fin_cases j
    · change (deg1Pt i).1 0 + (deg1Pt i).1 0 = (vert r₁).1 0 + (vert r₂).1 0
      rw [← degM_coe, ← degM_coe, ← degM_coe, deg1Pt_deg, vert_deg, vert_deg]
    · exact e1
    · exact e2
    · exact e3
  fin_cases i
  · exact ⟨2, 2, chk 2 2 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨5, 5, chk 5 5 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨1, 1, chk 1 1 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨4, 5, chk 4 5 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨5, 7, chk 5 7 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨4, 4, chk 4 4 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨4, 7, chk 4 7 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨7, 7, chk 7 7 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨0, 0, chk 0 0 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨3, 5, chk 3 5 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨5, 6, chk 5 6 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨3, 4, chk 3 4 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨4, 6, chk 4 6 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨6, 7, chk 6 7 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨3, 3, chk 3 3 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨3, 6, chk 3 6 (by simp [deg1Pt, vert, mkM])⟩
  · exact ⟨6, 6, chk 6 6 (by simp [deg1Pt, vert, mkM])⟩

private lemma toricMonoid_split (m : toricMonoid) (d : ℕ) (hd : 1 ≤ d) (hm : degM m = d + 1) :
    ∃ (i : Fin 17) (m' : toricMonoid), degM m' = d ∧ deg1Pt i + m' = m := by
  obtain ⟨_, _, _, _, _, _, _⟩ := m.2
  have hm0 : m.1 0 = (d : ℤ) + 1 := by have := degM_coe m; omega
  let ex : ℤ := max 0 (m.1 1 + m.1 2 - 2 * (d : ℤ))
  let a0 : ℤ := min (m.1 1) ex
  let b0 : ℤ := ex - a0
  let c0 : ℤ := max 0 (m.1 3 - 2 * (d : ℤ))
  have ⟨a1, b1, c1, h1mem, h2mem⟩ : ∃ a1 b1 c1 : ℤ,
      (0 ≤ (1 : ℤ) ∧ 0 ≤ a1 ∧ 0 ≤ b1 ∧ 0 ≤ c1 ∧ a1 + b1 ≤ 2 * 1 ∧ c1 ≤ 2 * 1 ∧
        1 ≤ a1 + b1 + c1) ∧
      (0 ≤ (d : ℤ) ∧ 0 ≤ m.1 1 - a1 ∧ 0 ≤ m.1 2 - b1 ∧ 0 ≤ m.1 3 - c1 ∧
        (m.1 1 - a1) + (m.1 2 - b1) ≤ 2 * (d : ℤ) ∧ m.1 3 - c1 ≤ 2 * (d : ℤ) ∧
        (d : ℤ) ≤ (m.1 1 - a1) + (m.1 2 - b1) + (m.1 3 - c1)) := by
    by_cases hz : a0 + b0 + c0 = 0
    · by_cases hapos : 0 < m.1 1
      · exact ⟨1, 0, 0, by omega, by omega⟩
      · by_cases hbpos : 0 < m.1 2
        · exact ⟨0, 1, 0, by omega, by omega⟩
        · exact ⟨0, 0, 1, by omega, by omega⟩
    · exact ⟨a0, b0, c0, by omega, by omega⟩
  let u : toricMonoid := mkM 1 a1 b1 c1 h1mem
  let m' : toricMonoid := mkM d (m.1 1 - a1) (m.1 2 - b1) (m.1 3 - c1) h2mem
  obtain ⟨i, hi⟩ := mem_range_deg1Pt u rfl
  refine ⟨i, m', Int.toNat_natCast d, ?_⟩
  rw [hi]; apply Subtype.ext; ext j; fin_cases j <;> (simp [u, m', mkM]; try omega)

private lemma toricMonoid_zero_of_deg_zero (m : toricMonoid) (hm : degM m = 0) : m = 0 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := m.2
  have hd : m.1 0 = 0 := by have := degM_coe m; omega
  apply Subtype.ext; ext j; fin_cases j <;> simp <;> omega

section ToricScheme

variable (k : Type u) [Field k]

private abbrev SX : Type u := AddMonoidAlgebra k toricMonoid

private noncomputable abbrev 𝒜X : ℕ → Submodule k (SX k) :=
  AddMonoidAlgebra.gradeBy k (degM : toricMonoid → ℕ)

private noncomputable instance instGraded𝒜X : GradedAlgebra (𝒜X k) :=
  AddMonoidAlgebra.gradeBy.gradedAlgebra (R := k) (degM : toricMonoid →+ ℕ)

private noncomputable def monoX (m : toricMonoid) : SX k :=
  AddMonoidAlgebra.single m 1

private lemma monoX_mem (m : toricMonoid) : monoX k m ∈ 𝒜X k (degM m) :=
  AddMonoidAlgebra.single_mem_gradeBy _ m 1

private lemma monoX_mul (m₁ m₂ : toricMonoid) :
    monoX k m₁ * monoX k m₂ = monoX k (m₁ + m₂) := by
  simp [monoX, AddMonoidAlgebra.single_mul_single]

private lemma monoX_pow (m : toricMonoid) (d : ℕ) :
    monoX k m ^ d = monoX k (d • m) := by
  induction d with
  | zero => simp [monoX]; rfl
  | succ d ih => rw [pow_succ, ih, monoX_mul, succ_nsmul]

private instance instIsDomainSX : IsDomain (SX k) :=
  Function.Injective.isDomain (AddMonoidAlgebra.mapDomainRingHom k toricMonoid.subtype)
    (fun _ _ h => AddMonoidAlgebra.coeff_injective
      (Finsupp.mapDomain_injective Subtype.val_injective (congr_arg AddMonoidAlgebra.coeff h)))

private lemma monoX_ne_zero (m : toricMonoid) : monoX k m ≠ 0 := by simp [monoX]

private noncomputable def schX : Scheme.{u} := Proj (𝒜X k)

private noncomputable def pX : schX k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (𝒜X k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜X k 0)))

private noncomputable def UX (r : Fin 8) : (schX k).Opens :=
  Proj.basicOpen (𝒜X k) (monoX k (vert r))

private abbrev Torus3 : Type u := AddMonoidAlgebra k (Fin 3 → ℤ)

private def mTailHom : toricMonoid →+ (Fin 3 → ℤ) where
  toFun := mTail
  map_zero' := by ext j; fin_cases j <;> rfl
  map_add' _ _ := by ext j; fin_cases j <;> rfl

private noncomputable def shiftTorus : SX k →+* Torus3 k :=
  AddMonoidAlgebra.mapDomainRingHom k mTailHom

private lemma shiftTorus_monoX_isUnit (m : toricMonoid) :
    IsUnit (shiftTorus k (monoX k m)) :=
  ⟨{ val := AddMonoidAlgebra.single (mTail m) 1
     inv := AddMonoidAlgebra.single (-mTail m) 1
     val_inv := by simp [AddMonoidAlgebra.single_mul_single]; rfl
     inv_val := by simp [AddMonoidAlgebra.single_mul_single]; rfl },
   by simp [shiftTorus, mTailHom, monoX, AddMonoidAlgebra.mapDomainRingHom]⟩

private noncomputable def torusAway (m : toricMonoid) :
    HomogeneousLocalization.Away (𝒜X k) (monoX k m) →+* Torus3 k :=
  (IsLocalization.Away.lift (monoX k m) (g := shiftTorus k)
    (shiftTorus_monoX_isUnit k m)).comp
    (hlocValHom (𝒜X k) _)

private lemma torusSingle_pow (w : Fin 3 → ℤ) (e : ℕ) :
    (AddMonoidAlgebra.single w (1 : k)) ^ e = AddMonoidAlgebra.single ((e : ℤ) • w) 1 := by
  induction e with
  | zero => simp; rfl
  | succ l ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_succ, add_smul,
      one_smul]

private lemma torusAway_mk (m : toricMonoid) (d : ℕ) (a : SX k) (ha : a ∈ 𝒜X k d)
    (q : SX k) (hq : q ∈ 𝒜X k d) (hqm : q ∈ Submonoid.powers (monoX k m))
    (kpow : ℕ) (hk : monoX k m ^ kpow = q) :
    torusAway k m (HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨q, hq⟩, hqm⟩) =
      shiftTorus k a * AddMonoidAlgebra.single (-(kpow : ℤ) • mTail m) 1 := by
  have h1 := away_lift_val_mk (𝒜X k) (monoX k m) (shiftTorus k)
    (shiftTorus_monoX_isUnit k m) d ⟨a, ha⟩ ⟨q, hq⟩ hqm
  have hst : shiftTorus k q = AddMonoidAlgebra.single ((kpow : ℤ) • mTail m) 1 := by
    rw [← hk, map_pow]
    have h0 : shiftTorus k (monoX k m) = AddMonoidAlgebra.single (mTail m) 1 := by
      simp [shiftTorus, mTailHom, monoX, AddMonoidAlgebra.mapDomainRingHom]
    rw [h0, torusSingle_pow]
  rw [hst] at h1
  have h2 := congr_arg (· * AddMonoidAlgebra.single (-(kpow : ℤ) • mTail m) (1 : k)) h1
  rw [mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, ← add_smul, add_neg_cancel,
    zero_smul, show AddMonoidAlgebra.single (0 : Fin 3 → ℤ) (1 : k) = 1 from rfl, mul_one] at h2
  exact h2

private lemma sx_eq_sum_smul (a : SX k) :
    a = ∑ m ∈ a.coeff.support, a.coeff m • monoX k m := by
  apply AddMonoidAlgebra.coeff_injective; ext m'
  have hc : ∀ (S : Finset toricMonoid),
      (∑ m ∈ S, a.coeff m • monoX k m).coeff m' =
        ∑ m ∈ S, (if m = m' then a.coeff m else 0) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert b S hni ih =>
      rw [Finset.sum_insert hni, Finset.sum_insert hni]
      change (a.coeff b • monoX k b).coeff m' + (∑ m ∈ S, a.coeff m • monoX k m).coeff m' = _
      rw [ih]
      change a.coeff b * Finsupp.single b (1 : k) m' + _ = _
      by_cases hb : b = m' <;> simp [hb]
  rw [hc]
  by_cases hm' : m' ∈ a.coeff.support
  · rw [Finset.sum_eq_single m' (fun b _ hb => if_neg hb) (fun h => False.elim (h hm')),
      if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = m' => hm' (h ▸ hb))),
      Finsupp.notMem_support_iff.mp hm']

private lemma mem_𝒜X_iff (d : ℕ) (a : SX k) :
    a ∈ 𝒜X k d ↔ ∀ m ∈ a.coeff.support, degM m = d := by
  constructor
  · intro ha m hm
    have hsum := sx_eq_sum_smul k a
    have hdec : (DirectSum.decompose (𝒜X k) a d : SX k) = a :=
      DirectSum.decompose_of_mem_same (𝒜X k) ha
    have hdec2 : (DirectSum.decompose (𝒜X k) a d : SX k) =
        ∑ m' ∈ a.coeff.support, if degM m' = d then a.coeff m' • monoX k m' else 0 := by
      conv_lhs => rw [hsum]
      change ((DirectSum.decomposeAddEquiv (𝒜X k)) _ d : SX k) = _
      rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      have hm' : a.coeff m' • monoX k m' ∈ 𝒜X k (degM m') :=
        Submodule.smul_mem _ _ (monoX_mem k m')
      by_cases hdd : degM m' = d
      · rw [if_pos hdd]; exact DirectSum.decompose_of_mem_same (𝒜X k) (by rwa [← hdd])
      · rw [if_neg hdd]; exact DirectSum.decompose_of_mem_ne (𝒜X k) hm' hdd
    by_contra hne
    have hval := congr_arg (fun z : SX k => z.coeff m) (hdec.symm.trans hdec2)
    have hcs : ∀ (S : Finset toricMonoid),
        (∑ m' ∈ S, if degM m' = d then a.coeff m' • monoX k m' else (0 : SX k)).coeff m =
          ∑ m' ∈ S, if m' = m ∧ degM m' = d then a.coeff m' else 0 := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert b S hni ih =>
        rw [Finset.sum_insert hni, Finset.sum_insert hni]
        change (if degM b = d then a.coeff b • monoX k b else 0).coeff m +
          (∑ m' ∈ S, if degM m' = d then a.coeff m' • monoX k m' else (0 : SX k)).coeff m = _
        rw [ih]
        by_cases hbd : degM b = d
        · rw [if_pos hbd]; change a.coeff b * Finsupp.single b (1 : k) m + _ = _
          by_cases hbm : b = m
          · subst hbm; simp [hbd]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hbm), mul_zero,
              if_neg (fun h : b = m ∧ degM b = d => hbm h.1)]
        · rw [if_neg hbd, if_neg (fun h : b = m ∧ degM b = d => hbd (h.1 ▸ h.2))]
          rfl
    rw [hcs, Finset.sum_eq_zero (fun m' _ => if_neg (fun h : m' = m ∧ degM m' = d =>
      hne (h.1 ▸ h.2)))] at hval
    exact Finsupp.mem_support_iff.mp hm hval
  · intro h
    rw [sx_eq_sum_smul k a]
    exact Submodule.sum_mem _ (fun m hm => Submodule.smul_mem _ _ (h m hm ▸ monoX_mem k m))

private lemma torusAway_injective (m : toricMonoid) :
    Function.Injective (torusAway k m) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Quotient.inductionOn' with
  | h num =>
    obtain ⟨d, ⟨a, ha⟩, ⟨q, hq⟩, hqm⟩ := num
    have ⟨kpow, hk⟩ : ∃ kpow : ℕ, monoX k m ^ kpow = q := hqm
    rw [torusAway_mk k m d a ha q hq hqm kpow hk] at hz
    have hst0 : shiftTorus k a = 0 := by
      have h1 := congr_arg (· * AddMonoidAlgebra.single ((kpow : ℤ) • mTail m) (1 : k)) hz
      rw [zero_mul, mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
        ← add_smul, neg_add_cancel, zero_smul, show AddMonoidAlgebra.single (0 : Fin 3 →
          ℤ) (1 : k) = 1 from rfl,
        mul_one] at h1
      exact h1
    have ha0 : a = 0 := by
      have hdeg := (mem_𝒜X_iff k d a).mp ha
      have htail_inj : ∀ m₁ ∈ a.coeff.support, ∀ m₂ ∈ a.coeff.support, mTail m₁ = mTail m₂ → m₁ =
        m₂ := by
        intro m₁ hm₁ m₂ hm₂ ht
        apply Subtype.ext; ext j; fin_cases j
        · have h1 := degM_coe m₁; have h2 := degM_coe m₂
          rw [hdeg m₁ hm₁] at h1; rw [hdeg m₂ hm₂] at h2; exact h1.symm.trans h2
        · exact congr_fun ht 0
        · exact congr_fun ht 1
        · exact congr_fun ht 2
      apply AddMonoidAlgebra.coeff_injective; ext m₀
      by_cases hm₀ : m₀ ∈ a.coeff.support
      · have hval : (shiftTorus k a).coeff (mTail m₀) = 0 := by rw [hst0]; rfl
        have hcalc : (shiftTorus k a).coeff (mTail m₀) = a.coeff m₀ := by
          change (Finsupp.mapDomain mTail a.coeff) (mTail m₀) = a.coeff m₀
          simp only [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single m₀]
          · simp
          · intro m₁ hm₁ hne
            have hnt : mTail m₁ ≠ mTail m₀ := fun ht => hne (htail_inj m₁ hm₁ m₀ hm₀ ht)
            simp [hnt]
          · intro hn; exact False.elim (hn hm₀)
        exact hcalc.symm.trans hval
      · simpa using Finsupp.notMem_support_iff.mp hm₀
    subst ha0
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero]; exact Localization.mk_zero _

private noncomputable def vertAwayTo (r : Fin 8) :
    MvPolynomial (Fin 3) k →+* HomogeneousLocalization.Away (𝒜X k) (monoX k (vert r)) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom (𝒜X k) _).comp (algebraMap k (𝒜X k 0)))
    (fun j => HomogeneousLocalization.mk
      ⟨1, ⟨monoX k (vertStep r j), vertStep_deg r j ▸ monoX_mem k (vertStep r j)⟩,
        ⟨monoX k (vert r), vert_deg r ▸ monoX_mem k (vert r)⟩, Submonoid.mem_powers _⟩)

private lemma torusAway_comp_vertAwayTo_X (r : Fin 8) (j : Fin 3) :
    torusAway k (vert r) (vertAwayTo k r (MvPolynomial.X j)) =
      AddMonoidAlgebra.single (edge r j) 1 := by
  have hx : vertAwayTo k r (MvPolynomial.X j) = HomogeneousLocalization.mk
      ⟨1, ⟨monoX k (vertStep r j), vertStep_deg r j ▸ monoX_mem k (vertStep r j)⟩,
        ⟨monoX k (vert r), vert_deg r ▸ monoX_mem k (vert r)⟩, Submonoid.mem_powers _⟩ :=
    MvPolynomial.eval₂Hom_X' _ _ j
  rw [hx, torusAway_mk k (vert r) 1 _ _ _ _ _ 1 (pow_one _)]
  have hst : shiftTorus k (monoX k (vertStep r j)) =
      AddMonoidAlgebra.single (mTail (vertStep r j)) 1 := by
    simp [shiftTorus, mTailHom, monoX, AddMonoidAlgebra.mapDomainRingHom]
  rw [hst, AddMonoidAlgebra.single_mul_single, one_mul, Nat.cast_one, neg_smul, one_smul,
    ← sub_eq_add_neg, vertStep_tail]

private lemma torusAway_comp_vertAwayTo_C (r : Fin 8) (c : k) :
    torusAway k (vert r) (vertAwayTo k r (MvPolynomial.C c)) =
      AddMonoidAlgebra.single 0 c := by
  have hc : vertAwayTo k r (MvPolynomial.C c) = HomogeneousLocalization.mk
      ⟨0, ⟨AddMonoidAlgebra.single 0 c, by
        rw [mem_𝒜X_iff]; intro m hm
        by_cases h0 : m = 0
        · exact h0 ▸ rfl
        · exfalso; apply (Finsupp.mem_support_iff.mp hm)
          change Finsupp.single 0 c m = 0; simp [h0]⟩,
        ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ := by
    apply HomogeneousLocalization.val_injective
    have hev : vertAwayTo k r (MvPolynomial.C c) =
        HomogeneousLocalization.fromZeroRingHom (𝒜X k) _ (algebraMap k (𝒜X k 0) c) :=
      MvPolynomial.eval₂Hom_C _ _ c
    rw [hev]
    exact congr_arg (fun num => Localization.mk num ⟨1, Submonoid.one_mem _⟩)
      (by simp [Algebra.algebraMap_eq_smul_one,
        show (1 : SX k) = AddMonoidAlgebra.single 0 1 from rfl, AddMonoidAlgebra.smul_single])
  rw [hc, torusAway_mk k (vert r) 0 _ _ _ _ _ 0 (pow_zero _)]
  simp [shiftTorus, mTailHom, AddMonoidAlgebra.mapDomainRingHom,
    AddMonoidAlgebra.single_mul_single]
  congr 1; ext j; fin_cases j <;> rfl

private lemma torusAway_comp_vertAwayTo_monomial (r : Fin 8) (s : Fin 3 →₀ ℕ) (c : k) :
    torusAway k (vert r) (vertAwayTo k r (MvPolynomial.monomial s c)) =
      AddMonoidAlgebra.single
        ((s 0 : ℤ) • edge r 0 + (s 1 : ℤ) • edge r 1 + (s 2 : ℤ) • edge r 2) c := by
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, torusAway_comp_vertAwayTo_C,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [map_mul, map_pow, torusAway_comp_vertAwayTo_X, torusSingle_pow,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, add_assoc]

private noncomputable def vertAwayEquiv (r : Fin 8) :
    HomogeneousLocalization.Away (𝒜X k) (monoX k (vert r)) ≃+* MvPolynomial (Fin 3) k := by
  have hinj : Function.Injective (vertAwayTo k r) := by
    intro p₁ p₂ hp
    rw [← sub_eq_zero]
    let p := p₁ - p₂
    have h0 : torusAway k (vert r) (vertAwayTo k r p) = 0 := by
      simp [p, map_sub, hp]
    ext s
    have hsum : torusAway k (vert r) (vertAwayTo k r p) =
        ∑ s' ∈ p.support, AddMonoidAlgebra.single
          ((s' 0 : ℤ) • edge r 0 + (s' 1 : ℤ) • edge r 1 + (s' 2 : ℤ) • edge r 2)
          (p.coeff s') := by
      conv_lhs => rw [p.as_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl (fun s' _ => torusAway_comp_vertAwayTo_monomial k r s' _)
    let ws : Fin 3 → ℤ := (s 0 : ℤ) • edge r 0 + (s 1 : ℤ) • edge r 1 + (s 2 : ℤ) • edge r 2
    have hval : (torusAway k (vert r) (vertAwayTo k r p)).coeff ws = 0 := by rw [h0]; rfl
    have hcsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (F : (Fin 3 →₀ ℕ) → Torus3 k),
        (∑ t ∈ S, F t).coeff ws = ∑ t ∈ S, (F t).coeff ws := fun S F => by
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, ← ih]; rfl
    rw [hsum, hcsum] at hval
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single s] at hval
      · change Finsupp.single ws (p.coeff s) ws = 0 at hval
        rwa [Finsupp.single_eq_same] at hval
      · intro s' _ hne
        have hnw : ((s' 0 : ℤ) • edge r 0 + (s' 1 : ℤ) • edge r 1 + (s' 2 : ℤ) • edge r 2) ≠
            ws := fun heq => hne (by
          have hinv := congr_arg (invEdge r) heq
          let n1 : Fin 3 → ℤ := ![↑(s' 0), ↑(s' 1), ↑(s' 2)]
          let n2 : Fin 3 → ℤ := ![↑(s 0), ↑(s 1), ↑(s 2)]
          have hinv' : invEdge r (n1 0 • edge r 0 + n1 1 • edge r 1 + n1 2 • edge r 2) =
              invEdge r (n2 0 • edge r 0 + n2 1 • edge r 1 + n2 2 • edge r 2) := hinv
          rw [invEdge_left, invEdge_left] at hinv'
          ext j; fin_cases j
          · exact Int.ofNat.inj (congr_fun hinv' 0)
          · exact Int.ofNat.inj (congr_fun hinv' 1)
          · exact Int.ofNat.inj (congr_fun hinv' 2))
        exact Finsupp.single_eq_of_ne (Ne.symm hnw)
      · intro hn; exact False.elim (hn hs)
    · exact MvPolynomial.notMem_support_iff.mp hs
  have hsurj : Function.Surjective (vertAwayTo k r) := by
    intro z
    induction z using Quotient.inductionOn' with
    | h num =>
      obtain ⟨d, ⟨a, ha⟩, ⟨q, hq⟩, hqm⟩ := num
      have ⟨kpow, hk⟩ : ∃ kpow : ℕ, monoX k (vert r) ^ kpow = q := hqm
      dsimp only at hk
      have hdk : d = kpow := by
        have hq1 : q ∈ 𝒜X k kpow := by
          rw [← hk, monoX_pow]
          have h1 : degM (kpow • vert r) = kpow := by
            rw [map_nsmul, vert_deg, smul_eq_mul, mul_one]
          have hm0 := monoX_mem k (kpow • vert r); rwa [h1] at hm0
        by_contra hne
        have h1 : (DirectSum.decompose (𝒜X k) q kpow : SX k) = 0 :=
          DirectSum.decompose_of_mem_ne (𝒜X k) hq hne
        have h2 : (DirectSum.decompose (𝒜X k) q kpow : SX k) = q :=
          DirectSum.decompose_of_mem_same (𝒜X k) hq1
        exact pow_ne_zero kpow (monoX_ne_zero k (vert r)) (hk.trans (by rw [← h2, h1]))
      subst hdk
      let expOf : toricMonoid → (Fin 3 →₀ ℕ) := fun m =>
        Finsupp.equivFunOnFinite.symm
          (fun j => (invEdge r (mTail m - (degM m : ℤ) • mTail (vert r)) j).toNat)
      refine ⟨∑ m ∈ a.coeff.support, MvPolynomial.monomial (expOf m) (a.coeff m),
        torusAway_injective k (vert r) ?_⟩
      rw [torusAway_mk k (vert r) d a ha q hq hqm d hk]
      simp only [map_sum, torusAway_comp_vertAwayTo_monomial]
      have hdeg := (mem_𝒜X_iff k d a).mp ha
      have hshift_a : shiftTorus k a * AddMonoidAlgebra.single (-(d : ℤ) • mTail (vert r)) 1 =
          ∑ m ∈ a.coeff.support,
            AddMonoidAlgebra.single (mTail m - (d : ℤ) • mTail (vert r)) (a.coeff m) := by
        have ha_eq : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
          apply AddMonoidAlgebra.coeff_injective
          conv_lhs => rw [← Finsupp.sum_single a.coeff]
          simp [Finsupp.sum]
        conv_lhs => rw [ha_eq]
        simp only [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        simp [shiftTorus, mTailHom, AddMonoidAlgebra.mapDomainRingHom,
          AddMonoidAlgebra.single_mul_single, sub_eq_add_neg]
      rw [hshift_a]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      congr 1
      have hnn : ∀ j : Fin 3, ((expOf m j : ℕ) : ℤ) =
          invEdge r (mTail m - (degM m : ℤ) • mTail (vert r)) j :=
        fun j => Int.toNat_of_nonneg (invEdge_nonneg r m j)
      rw [hnn 0, hnn 1, hnn 2, invEdge_right, hdeg m hm]
  exact (RingEquiv.ofBijective (vertAwayTo k r) ⟨hinj, hsurj⟩).symm

private noncomputable def UXIso (r : Fin 8) :
    (UX k r : Scheme.{u}) ≅ Spec (CommRingCat.of (MvPolynomial (Fin 3) k)) :=
  Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
      (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos ≪≫
    specIsoOfRingEquiv (vertAwayEquiv k r)

private lemma UXIso_toSpec (r : Fin 8) :
    (UXIso k r).inv ≫ (UX k r).ι ≫ pX k =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 3) k))) := by
  have h1 : (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
        (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos).inv ≫
        (UX k r).ι ≫ Proj.toSpecZero (𝒜X k) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (𝒜X k) _)) := by
    exact (Proj.basicOpenIsoSpec_inv_ι_assoc (𝒜X k) (monoX k (vert r))
      (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos (Proj.toSpecZero (𝒜X k))).trans <|
      Proj.awayι_toSpecZero (𝒜X k) (monoX k (vert r))
      (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos
  have hinv : (UXIso k r).inv = (specIsoOfRingEquiv (vertAwayEquiv k r)).inv ≫
      (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
        (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos).inv := rfl
  calc (UXIso k r).inv ≫ (UX k r).ι ≫ pX k
      = (specIsoOfRingEquiv (vertAwayEquiv k r)).inv ≫
          ((Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
            (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos).inv ≫
            (UX k r).ι ≫ Proj.toSpecZero (𝒜X k)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (𝒜X k 0))) := by
        simp only [hinv, pX, Category.assoc]; rfl
    _ = Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 3) k))) := by
        rw [h1, specIsoOfRingEquiv_inv, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        apply congr_arg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext (fun c => ?_)
        apply (vertAwayEquiv k r).symm.injective
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply]
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk _).val =
          (vertAwayTo k r (MvPolynomial.C c)).val
        rw [vertAwayTo, MvPolynomial.eval₂Hom_C]
        rfl

private lemma monoX_mem_span_deg1 (m : toricMonoid) (hm : 0 < degM m) :
    ∃ (i : Fin 17) (m' : toricMonoid), monoX k m = monoX k (deg1Pt i) * monoX k m' := by
  cases hd : degM m with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      obtain ⟨i, rfl⟩ := mem_range_deg1Pt m hd
      exact ⟨i, 0, by rw [monoX_mul, add_zero]⟩
    | succ d' =>
      obtain ⟨i, m', _, hadd⟩ := toricMonoid_split m (d' + 1) (Nat.succ_pos d') hd
      exact ⟨i, m', by rw [monoX_mul, hadd]⟩

private lemma decompose_𝒜X_apply (a : SX k) (d : ℕ) :
    (DirectSum.decompose (𝒜X k) a d : SX k) =
      ∑ m ∈ a.coeff.support, if degM m = d then AddMonoidAlgebra.single m (a.coeff m) else 0 := by
  have ha_eq : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
    have hs := sx_eq_sum_smul k a
    conv_lhs => rw [hs]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp [monoX, AddMonoidAlgebra.smul_single]
  conv_lhs => rw [ha_eq]
  change ((DirectSum.decomposeAddEquiv (𝒜X k)) _ d : SX k) = _
  rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hm : AddMonoidAlgebra.single m (a.coeff m) ∈ 𝒜X k (degM m) := by
    rw [mem_𝒜X_iff]; intro m' hm'
    by_cases he : m' = m
    · exact he ▸ rfl
    · exfalso; apply (Finsupp.mem_support_iff.mp hm'); change Finsupp.single m _ m' = 0; simp [he]
  by_cases hdd : degM m = d
  · simp [hdd, DirectSum.decompose_of_mem_same (𝒜X k) (hdd ▸ hm)]
  · simp [hdd, DirectSum.decompose_of_mem_ne (𝒜X k) hm hdd]

private lemma UX_cover (x : schX k) : ∃ r : Fin 8, x ∈ UX k r := by
  by_contra hall
  have hvmem : ∀ r : Fin 8, monoX k (vert r) ∈ x.asHomogeneousIdeal.toIdeal := fun r => by
    by_contra hnr; exact hall ⟨r, hnr⟩
  have hd1mem : ∀ i : Fin 17, monoX k (deg1Pt i) ∈ x.asHomogeneousIdeal.toIdeal := fun i => by
    obtain ⟨r₁, r₂, heq⟩ := deg1Pt_double_eq_verts i
    refine x.isPrime.mem_of_pow_mem 2 ?_
    rw [sq, monoX_mul, heq, ← monoX_mul]
    exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hvmem r₁)
  apply x.not_irrelevant_le
  intro a ha
  have ha0 : a.coeff 0 = 0 := by
    have h0 : (DirectSum.decompose (𝒜X k) a 0 : SX k) = 0 := ha
    rw [decompose_𝒜X_apply] at h0
    have happ := congr_arg (fun z : SX k => z.coeff 0) h0
    have hcs : ∀ (S : Finset toricMonoid),
        (∑ m ∈ S, if degM m = 0 then AddMonoidAlgebra.single m (a.coeff m) else (0 : SX k)).coeff 0
          =
          ∑ m ∈ S, if m = 0 then a.coeff m else 0 := fun S => by
      classical
      induction S using Finset.induction_on with
      | empty => rfl
      | insert b S hni ih =>
        rw [Finset.sum_insert hni, Finset.sum_insert hni]
        change (if degM b = 0 then AddMonoidAlgebra.single b (a.coeff b) else 0).coeff 0 +
          (∑ m ∈ S, if degM m = 0 then AddMonoidAlgebra.single m (a.coeff m) else (0 : SX k)).coeff
            0 = _
        rw [ih]
        by_cases hb0 : b = 0
        · subst hb0; simp [show degM 0 = 0 from rfl]
        · have hbd : degM b ≠ 0 := fun h => hb0 (toricMonoid_zero_of_deg_zero b h)
          simp [hb0, hbd]
    change _ = (0 : SX k).coeff 0 at happ
    rw [hcs] at happ
    by_cases h0s : (0 : toricMonoid) ∈ a.coeff.support
    · rw [Finset.sum_eq_single 0 (fun b _ hb => if_neg hb) (fun h => False.elim (h h0s)),
        if_pos rfl] at happ
      exact happ
    · exact Finsupp.notMem_support_iff.mp h0s
  have hsum : a = ∑ m ∈ a.coeff.support, a.coeff m • monoX k m := sx_eq_sum_smul k a
  rw [hsum]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  have hmne : m ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hm (h0 ▸ ha0)
  have hpos : 0 < degM m :=
    Nat.pos_of_ne_zero (fun h0 => hmne (toricMonoid_zero_of_deg_zero m h0))
  obtain ⟨i, m', hfac⟩ := monoX_mem_span_deg1 k m hpos
  rw [hfac, Algebra.smul_def, ← mul_assoc, mul_comm (algebraMap k _ _), mul_assoc]
  exact x.asHomogeneousIdeal.toIdeal.mul_mem_right _ (hd1mem i)

private lemma UX_inter (r₁ r₂ : Fin 8) :
    ((UX k r₁ ⊓ UX k r₂ : (schX k).Opens) : Set (schX k)).Nonempty := by
  let ev : SX k →+* Polynomial k :=
    AddMonoidAlgebra.liftNCRingHom (algebraMap k (Polynomial k))
      { toFun := fun m => Polynomial.X ^ degM (Multiplicative.toAdd m)
        map_one' := pow_zero _
        map_mul' := fun x y => by
          change Polynomial.X ^ degM (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
          rw [map_add, pow_add] }
      (fun _ _ => Commute.all _ _)
  let I : Ideal (SX k) := RingHom.ker ev
  have hIp : I.IsPrime := RingHom.ker_isPrime ev
  have hev_single : ∀ (m : toricMonoid) (c : k),
      ev (AddMonoidAlgebra.single m c) = Polynomial.monomial (degM m) c := fun m c => by
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    change Polynomial.C c * Polynomial.X ^ degM m = _
    exact Polynomial.C_mul_X_pow_eq_monomial
  have hIhom : I.IsHomogeneous (𝒜X k) := by
    intro d a ha
    have hcoeff : (ev a).coeff d = 0 := by rw [show ev a = 0 from ha]; simp
    have hcd : (ev a).coeff d = ∑ m ∈ a.coeff.support, if degM m = d then a.coeff m else 0 := by
      have ha_eq : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
        apply AddMonoidAlgebra.coeff_injective
        conv_lhs => rw [← Finsupp.sum_single a.coeff]
        simp [Finsupp.sum]
      conv_lhs => rw [ha_eq]
      simp [map_sum, hev_single, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    change ev (DirectSum.decompose (𝒜X k) a d : SX k) = 0
    rw [decompose_𝒜X_apply, map_sum]
    have hsm : (∑ m ∈ a.coeff.support,
        ev (if degM m = d then AddMonoidAlgebra.single m (a.coeff m) else 0)) =
        Polynomial.monomial d (∑ m ∈ a.coeff.support, if degM m = d then a.coeff m else 0) := by
      rw [map_sum (Polynomial.monomial d)]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hdd : degM m = d <;> simp [hdd, hev_single]
    rw [hsm, ← hcd, hcoeff, map_zero]
  have hnot : ∀ r : Fin 8, monoX k (vert r) ∉ I := fun r hr => by
    have h1 : (Polynomial.X : Polynomial k) = 0 := by
      simpa [I, monoX, hev_single, vert_deg r] using (show ev (monoX k (vert r)) = 0 from hr)
    exact (@one_ne_zero k _ _) (by simpa using congr_arg (fun q => q.coeff 1) h1)
  let pt : schX k :=
    { asHomogeneousIdeal := ⟨I, hIhom⟩
      isPrime := hIp
      not_irrelevant_le := fun hle => hnot 0 (hle
        (DirectSum.decompose_of_mem_ne (𝒜X k)
          (vert_deg 0 ▸ monoX_mem k (vert 0)) one_ne_zero)) }
  exact ⟨pt, hnot r₁, hnot r₂⟩

private lemma schX_isProjective : IsProjectiveOverField k (pX k) := by
  let _ : GradedRing (𝒜P k 16) := MvPolynomial.gradedAlgebra
  let φAlg : MvPolynomial (Fin 17) k →ₐ[k] SX k :=
    MvPolynomial.aeval (fun i => monoX k (deg1Pt i))
  have hφ_mem : ∀ (d : ℕ) (p : MvPolynomial (Fin 17) k),
      p ∈ 𝒜P k 16 d → φAlg p ∈ 𝒜X k d := by
    intro d p hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ (fun s hs => ?_)
    have hsd : (∑ i ∈ s.support, s i) = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hs)
      rw [← h1, Finsupp.weight_apply, Finsupp.sum]; simp [smul_eq_mul]
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hpr : (∏ i ∈ s.support, φAlg (MvPolynomial.X i ^ s i)) ∈
        𝒜X k (∑ i ∈ s.support, s i) := by
      refine SetLike.prod_mem_graded (𝒜X k) (fun i => s i) _ (fun i _ => ?_)
      rw [map_pow]
      have hx : φAlg (MvPolynomial.X i) ∈ 𝒜X k 1 := by
        simp only [φAlg, MvPolynomial.aeval_X]
        exact deg1Pt_deg i ▸ monoX_mem k (deg1Pt i)
      simpa using SetLike.pow_mem_graded (s i) hx
    rw [hsd] at hpr
    have hca : φAlg (MvPolynomial.C (p.coeff s)) = algebraMap k (SX k) (p.coeff s) := by
      simp [φAlg]
    rw [hca, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hpr
  let φ : 𝒜P k 16 →+*ᵍ 𝒜X k :=
    GradedRingHom.mk φAlg.toRingHom (fun hp => hφ_mem _ _ hp)
  have hφ_surj : Function.Surjective φ := by
    have hmono : ∀ (d : ℕ) (m : toricMonoid), degM m = d → ∃ p, φAlg p = monoX k m := by
      intro d
      induction d with
      | zero =>
        intro m hm
        rw [toricMonoid_zero_of_deg_zero m hm]
        exact ⟨1, map_one φAlg⟩
      | succ d ih =>
        intro m hm
        obtain ⟨i, m', hfac⟩ := monoX_mem_span_deg1 k m (hm ▸ Nat.succ_pos d)
        have hm'd : degM m' = d := by
          have h1 : monoX k m = monoX k (deg1Pt i + m') := hfac.trans (monoX_mul k _ _)
          have heq : m = deg1Pt i + m' := by
            by_contra hne
            have h2 := congr_arg (fun z : SX k => z.coeff m) h1
            change Finsupp.single m (1 : k) m = Finsupp.single _ (1 : k) m at h2
            simp [hne] at h2
          have h3 := congr_arg degM heq
          rw [map_add, deg1Pt_deg, hm] at h3; omega
        obtain ⟨q, hq⟩ := ih m' hm'd
        exact ⟨MvPolynomial.X i * q, by rw [map_mul, hq, hfac]; simp [φAlg]⟩
    intro a
    refine ⟨∑ m ∈ a.coeff.support, MvPolynomial.C (a.coeff m) * (hmono (degM m) m rfl).choose, ?_⟩
    change φAlg _ = a
    simp only [map_sum, map_mul, (hmono _ _ rfl).choose_spec]
    have ha_eq : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
      apply AddMonoidAlgebra.coeff_injective
      conv_lhs => rw [← Finsupp.sum_single a.coeff]
      simp [Finsupp.sum]
    conv_rhs => rw [ha_eq]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have hc : φAlg (MvPolynomial.C (a.coeff m)) = algebraMap k (SX k) (a.coeff m) := by simp [φAlg]
    rw [hc, ← Algebra.smul_def]
    simp [monoX, AddMonoidAlgebra.smul_single]
  obtain ⟨hle, hci⟩ := isClosedImmersion_projMap_of_surjective (𝒜P k 16) (𝒜X k) φ hφ_surj
    MvPolynomial.X (X_mem_𝒜P1 k 16) (UY_cover k 16)
  refine ⟨16, Proj.map φ hle, hci, ?_⟩
  have hcov_ext : ∀ (α β : schX k ⟶ Spec (CommRingCat.of k)),
      (∀ r : Fin 8, (UX k r).ι ≫ α = (UX k r).ι ≫ β) → α = β := fun α β h => by
    let cov : (schX k).OpenCover :=
      { I₀ := Fin 8, X := fun r => UX k r, f := fun r => (UX k r).ι,
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨fun x => ⟨(UX_cover k x).choose, ⟨x, (UX_cover k x).choose_spec⟩, rfl⟩,
           fun _ => inferInstance⟩ }
    exact cov.hom_ext α β h
  refine hcov_ext _ _ (fun r => ?_)
  obtain ⟨i, hi⟩ := mem_range_deg1Pt (vert r) (vert_deg r)
  have hφi : φ (MvPolynomial.X i) = monoX k (vert r) := by
    change φAlg (MvPolynomial.X i) = _; simp [φAlg, hi]
  let bX := Proj.basicOpenIsoSpec (𝒜X k) (φ (MvPolynomial.X i))
    (φ.map_mem (X_mem_𝒜P1 k 16 i)) Nat.one_pos
  have heqU : UX k r = Proj.basicOpen (𝒜X k) (φ (MvPolynomial.X i)) := by rw [hφi]; rfl
  rw [heqU]; apply (cancel_epi bX.inv).mp
  have hlhs : bX.inv ≫ (Proj.basicOpen (𝒜X k) (φ (MvPolynomial.X i))).ι ≫
        Proj.map φ hle ≫ projectiveSpaceToSpec k 16 =
      Proj.awayι (𝒜X k) (φ (MvPolynomial.X i)) (φ.map_mem (X_mem_𝒜P1 k 16 i)) Nat.one_pos ≫
        Proj.map φ hle ≫ Proj.toSpecZero (𝒜P k 16) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (𝒜P k 16 0))) := by
    simp only [bX, projectiveSpaceToSpec, Proj.awayι, Category.assoc]; rfl
  have hrhs : bX.inv ≫ (Proj.basicOpen (𝒜X k) (φ (MvPolynomial.X i))).ι ≫ pX k =
      Proj.awayι (𝒜X k) (φ (MvPolynomial.X i)) (φ.map_mem (X_mem_𝒜P1 k 16 i)) Nat.one_pos ≫
        Proj.toSpecZero (𝒜X k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (𝒜X k 0))) := by
    simp only [bX, pX, Proj.awayι, Category.assoc]; rfl
  change bX.inv ≫ (Proj.basicOpen (𝒜X k) (φ (MvPolynomial.X i))).ι ≫
      Proj.map φ hle ≫ projectiveSpaceToSpec k 16 =
    bX.inv ≫ (Proj.basicOpen (𝒜X k) (φ (MvPolynomial.X i))).ι ≫ pX k
  rw [hlhs, hrhs, ← Category.assoc _ (Proj.map φ hle), Proj.awayι_comp_map,
    Category.assoc (Spec.map _), ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
    ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congr_arg Spec.map; apply CommRingCat.hom_ext; refine RingHom.ext (fun c => ?_)
  apply HomogeneousLocalization.val_injective
  have h1mem : φ 1 ∈ Submonoid.powers (φ (MvPolynomial.X i)) := ⟨0, by simp⟩
  have hmk : (HomogeneousLocalization.Away.map φ (MvPolynomial.X i)
      (HomogeneousLocalization.fromZeroRingHom (𝒜P k 16) (Submonoid.powers (MvPolynomial.X i))
        (algebraMap k (𝒜P k 16 0) c))).val =
      Localization.mk (φ (algebraMap k (𝒜P k 16 0) c : MvPolynomial (Fin 17) k))
        ⟨φ 1, h1mem⟩ := rfl
  have hrk : (HomogeneousLocalization.fromZeroRingHom (𝒜X k)
      (Submonoid.powers (φ (MvPolynomial.X i))) (algebraMap k (𝒜X k 0) c)).val =
      Localization.mk (algebraMap k (𝒜X k 0) c : SX k) ⟨1, Submonoid.one_mem _⟩ := rfl
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, hmk, hrk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change (1 : SX k) * (1 * φAlg (algebraMap k (MvPolynomial (Fin 17) k) c)) =
    1 * (φ.toRingHom 1 * algebraMap k (SX k) c)
  · rw [map_one, one_mul, one_mul, one_mul, one_mul]
    exact φAlg.commutes c
  · exact X_mem_𝒜P1 k 16 i

private lemma schX_props :
    IsNormalProjectiveVariety k (pX k) ∧ Smooth (pX k) ∧
      topologicalKrullDim (schX k) = (3 : WithBot ℕ∞) := by
  obtain ⟨hint, hnorm, hsm, hdim⟩ :=
    scheme_props_of_poly_cover k (schX k) (pX k) 3
      (UX k) (UX_cover k) (UX_inter k) (UXIso k) (UXIso_toSpec k)
  exact ⟨⟨hint, hnorm, schX_isProjective k⟩, hsm, hdim⟩

/-! ### Section 4: The morphism `f : X ⟶ ℙ²_k` and global section `σ : ℙ²_k ⟶ X` -/

private noncomputable abbrev schY : Scheme.{u} := ProjectiveSpace k 2

private noncomputable abbrev pY : schY k ⟶ Spec (CommRingCat.of k) := projectiveSpaceToSpec k 2

private def fIdx : Fin 8 → Fin 3 := ![0, 0, 0, 1, 2, 0, 1, 2]

private noncomputable def fPoly (r : Fin 8) :
    MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k :=
  MvPolynomial.aeval <|
    match r with
    | 0 => ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
    | 1 => ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
    | 2 => ![MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 2]
    | _ => ![MvPolynomial.X 0, MvPolynomial.X 1]

private noncomputable def fChart (r : Fin 8) : (UX k r : Scheme.{u}) ⟶ schY k :=
  (UXIso k r).hom ≫ Spec.map (CommRingCat.ofHom (fPoly k r).toRingHom) ≫
    (UYIso k 2 (fIdx r)).inv ≫ (UY k 2 (fIdx r)).ι

private def yCoord : Fin 3 → (Fin 3 → ℤ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]

private noncomputable def yToTorus : MvPolynomial (Fin 3) k →+* Torus3 k :=
  (MvPolynomial.aeval (fun a => (AddMonoidAlgebra.single (yCoord a) 1 : Torus3 k))).toRingHom

private lemma yToTorus_X_isUnit (a : Fin 3) : IsUnit (yToTorus k (MvPolynomial.X a)) :=
  ⟨{ val := AddMonoidAlgebra.single (yCoord a) 1
     inv := AddMonoidAlgebra.single (-yCoord a) 1
     val_inv := by simp [AddMonoidAlgebra.single_mul_single]; rfl
     inv_val := by simp [AddMonoidAlgebra.single_mul_single]; rfl },
   by simp [yToTorus]⟩

private noncomputable def yAwayTorus (i : Fin 3) :
    HomogeneousLocalization.Away (𝒜P k 2)
      (MvPolynomial.X i) →+* Torus3 k :=
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  (IsLocalization.Away.lift (MvPolynomial.X i) (g := (yToTorus k))
    (yToTorus_X_isUnit k i)).comp (hlocValHom (𝒜P k 2) _)

private noncomputable def yAwayTorusMul (g : MvPolynomial (Fin 3) k)
    (hu : IsUnit (yToTorus k g)) :
    HomogeneousLocalization.Away (𝒜P k 2) g →+*
      Torus3 k :=
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  (IsLocalization.Away.lift g (g := (yToTorus k)) hu).comp
    (hlocValHom (𝒜P k 2) _)

private lemma proj_awayMap_comm {A : Type u} [CommRing A] {σ : Type u}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {d e : ℕ} (hd : 0 < d) (_he : 0 < e) (g x : A) (hg : g ∈ 𝒜 d) (hx : x ∈ 𝒜 e)
    {T : Type u} [CommRing T] (ρ : A →+* T)
    (hug : IsUnit (ρ g)) (hugx : IsUnit (ρ (g * x))) :
    let ψ := HomogeneousLocalization.awayMap 𝒜 (f := g) hx (x := g * x) rfl
    ((IsLocalization.Away.lift (g * x) (g := ρ) hugx).comp
      (hlocValHom 𝒜 _)).comp ψ =
      (IsLocalization.Away.lift g (g := ρ) hug).comp
        (hlocValHom 𝒜 _) ∧
    Spec.map (CommRingCat.ofHom ψ) ≫
      (Proj.basicOpenIsoSpec 𝒜 g hg hd).inv ≫ (Proj.basicOpen 𝒜 g).ι =
      (Proj.basicOpenIsoSpec 𝒜 (g * x) (SetLike.mul_mem_graded hg hx)
        (Nat.add_pos_left hd e)).inv ≫ (Proj.basicOpen 𝒜 (g * x)).ι := by
  intro ψ
  refine ⟨?_, ?_⟩
  · ext z
    induction z using Quotient.inductionOn' with
    | h num =>
      obtain ⟨n, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩ := num
      have ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = b := hbm
      dsimp only at hm
      have hgm : g ^ m ∈ 𝒜 n := hm.symm ▸ hb
      let z0 : HomogeneousLocalization.Away 𝒜 g :=
        HomogeneousLocalization.mk ⟨n, ⟨a, ha⟩, ⟨g ^ m, hgm⟩,
          Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩
      have hmk_eq : (Quotient.mk'' ⟨n, ⟨a, ha⟩, ⟨b, hb⟩, hbm⟩ : HomogeneousLocalization.Away 𝒜 g) =
          z0 := by
        apply HomogeneousLocalization.val_injective
        change HomogeneousLocalization.val (HomogeneousLocalization.mk _) = z0.val
        simp only [z0, HomogeneousLocalization.val_mk, hm]
      rw [hmk_eq]
      simp only [z0, RingHom.comp_apply, hlocValHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk]
      have hval := HomogeneousLocalization.val_awayMap_mk 𝒜 (f := g) hx (x := g * x) rfl
        n ⟨a, ha⟩ m hgm
      have hlhs : IsLocalization.Away.lift (g * x) (g := ρ) hugx
          (ψ (HomogeneousLocalization.mk ⟨n, ⟨a, ha⟩, ⟨g ^ m, hgm⟩,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩)).val * ρ ((g * x) ^ m) =
          ρ (a * x ^ m) := by
        let L : Localization.Away (g * x) →+* T :=
          IsLocalization.Away.lift (g * x) (g := ρ) hugx
        have h1 : L (algebraMap A (Localization.Away (g * x)) ((g * x) ^ m)) = ρ ((g * x) ^ m) :=
          IsLocalization.Away.lift_eq (g * x) hugx _
        have h2 : L (algebraMap A (Localization.Away (g * x)) (a * x ^ m)) = ρ (a * x ^ m) :=
          IsLocalization.Away.lift_eq (g * x) hugx _
        have h3 : (Localization.mk (a * x ^ m) ⟨(g * x) ^ m,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩ : Localization.Away (g * x)) *
            algebraMap A (Localization.Away (g * x)) ((g * x) ^ m) =
            algebraMap A (Localization.Away (g * x)) (a * x ^ m) := by
          rw [Localization.mk_eq_mk']
          exact IsLocalization.mk'_spec (M := Submonoid.powers (g * x)) (Localization.Away (g *
            x)) (a * x ^ m) ⟨(g * x) ^ m, Submonoid.pow_mem _ (Submonoid.mem_powers _) m⟩
        change L _ * _ = _
        rw [hval, ← h1, ← map_mul L, h3, h2]
      have hrhs := away_lift_val_mk 𝒜 g ρ hug n ⟨a, ha⟩ ⟨g ^ m, hgm⟩
        (Submonoid.pow_mem _ (Submonoid.mem_powers _) m)
      refine (hugx.pow m).mul_right_cancel ?_
      have hrhs' : IsLocalization.Away.lift g (g := ρ) hug z0.val * ρ (g ^ m) = ρ a := hrhs
      calc IsLocalization.Away.lift (g * x) (g := ρ) hugx (ψ z0).val * ρ (g * x) ^ m
          = IsLocalization.Away.lift (g * x) (g := ρ) hugx (ψ z0).val * ρ ((g * x) ^ m) := by
            rw [map_pow]
        _ = ρ (a * x ^ m) := hlhs
        _ = ρ a * ρ (x ^ m) := map_mul ρ _ _
        _ = (IsLocalization.Away.lift g (g := ρ) hug z0.val * ρ (g ^ m)) * ρ (x ^ m) := by
            rw [hrhs']
        _ = IsLocalization.Away.lift g (g := ρ) hug z0.val * ρ (g * x) ^ m := by
            rw [mul_assoc, ← map_mul, ← mul_pow, map_pow]
  · exact (Proj.SpecMap_awayMap_awayι 𝒜 hg hd hx rfl).trans rfl

private lemma torusAway_fPoly (r : Fin 8) :
    (torusAway k (vert r)).comp ((vertAwayEquiv k r).symm.toRingHom.comp
      ((fPoly k r).toRingHom.comp (projAwayEquiv k 2 (fIdx r)).toRingHom)) =
      yAwayTorus k (fIdx r) := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  have hcomp_poly : ((torusAway k (vert r)).comp (vertAwayTo k r)).comp (fPoly k r).toRingHom =
      (yAwayTorus k (fIdx r)).comp (projAwayEquiv k 2 (fIdx r)).symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; dsimp only
        [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hfc : fPoly k r (MvPolynomial.C c) = MvPolynomial.C c := by simp [fPoly]
      rw [hfc, torusAway_comp_vertAwayTo_C]
      have hpc : (projAwayEquiv k 2 (fIdx r)).symm (MvPolynomial.C c) =
          HomogeneousLocalization.mk
            ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
              ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ := by
        apply HomogeneousLocalization.val_injective
        change (projAwayTo k 2 (fIdx r) (MvPolynomial.C c)).val = _
        rw [projAwayTo, MvPolynomial.eval₂Hom_C]
        rfl
      rw [show (projAwayEquiv k 2 (fIdx r)).symm (MvPolynomial.C c) =
          HomogeneousLocalization.mk ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
            ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ from hpc]
      have h1 := away_lift_val_mk (𝒜P k 2) (MvPolynomial.X (fIdx r)) (yToTorus k)
        (yToTorus_X_isUnit k (fIdx r)) 0 ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
        ⟨1, SetLike.GradedOne.one_mem⟩ (Submonoid.one_mem _)
      rw [map_one, mul_one] at h1
      exact (h1.trans (by simp [yToTorus])).symm
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; dsimp only
        [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hpx : (projAwayEquiv k 2 (fIdx r)).symm (MvPolynomial.X j) =
          HomogeneousLocalization.mk
            ⟨1, ⟨MvPolynomial.X ((fIdx r).succAbove j), X_mem_𝒜P1 k 2 _⟩,
              ⟨MvPolynomial.X (fIdx r), X_mem_𝒜P1 k 2 _⟩, Submonoid.mem_powers _⟩ :=
        MvPolynomial.eval₂Hom_X' _ _ j
      have hrhs : yAwayTorus k (fIdx r) ((projAwayEquiv k 2 (fIdx r)).symm (MvPolynomial.X j)) =
          AddMonoidAlgebra.single (yCoord ((fIdx r).succAbove j) - yCoord (fIdx r)) 1 := by
        rw [hpx]
        have h1 := away_lift_val_mk (𝒜P k 2) (MvPolynomial.X (fIdx r)) (yToTorus k)
          (yToTorus_X_isUnit k (fIdx r)) 1
          ⟨MvPolynomial.X ((fIdx r).succAbove j), X_mem_𝒜P1 k 2 _⟩
          ⟨MvPolynomial.X (fIdx r), X_mem_𝒜P1 k 2 _⟩ (Submonoid.mem_powers _)
        have h2 := congr_arg (· * AddMonoidAlgebra.single (-yCoord (fIdx r)) (1 : k)) h1
        have hx1 : (yToTorus k) (MvPolynomial.X (fIdx r)) =
            AddMonoidAlgebra.single (yCoord (fIdx r)) 1 := by simp [yToTorus]
        have hx2 : (yToTorus k) (MvPolynomial.X ((fIdx r).succAbove j)) =
            AddMonoidAlgebra.single (yCoord ((fIdx r).succAbove j)) 1 := by simp [yToTorus]
        rw [hx1, hx2] at h2
        simp only [mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
          show AddMonoidAlgebra.single (0 : Fin 3 → ℤ) (1 : k) = 1 from rfl, mul_one,
          ← sub_eq_add_neg] at h2
        exact h2
      change _ = yAwayTorus k (fIdx r) ((projAwayEquiv k 2 (fIdx r)).symm (MvPolynomial.X j))
      rw [hrhs]
      fin_cases r <;> fin_cases j
      all_goals
        simp [fPoly, fIdx, Fin.succAbove, map_mul, torusAway_comp_vertAwayTo_X,
          AddMonoidAlgebra.single_mul_single, edge, yCoord]
        try (congr 1; ext a; fin_cases a <;> rfl)
  refine RingHom.ext (fun z => ?_)
  have hz : torusAway k (vert r)
      ((vertAwayEquiv k r).symm (fPoly k r (projAwayEquiv k 2 (fIdx r) z))) =
      yAwayTorus k (fIdx r) ((projAwayEquiv k 2 (fIdx r)).symm (projAwayEquiv k 2 (fIdx r) z)) :=
    RingHom.congr_fun hcomp_poly (projAwayEquiv k 2 (fIdx r) z)
  have hsym : (projAwayEquiv k 2 (fIdx r)).symm (projAwayEquiv k 2 (fIdx r) z) = z :=
    (projAwayEquiv k 2 (fIdx r)).symm_apply_apply z
  exact hz.trans (congr_arg (yAwayTorus k (fIdx r)) hsym)

private lemma chart_monoX_mem_iff (r : Fin 8) (x : schX k) (hxr : x ∈ UX k r) (m : toricMonoid) :
    monoX k m ∈ x.asHomogeneousIdeal.toIdeal ↔
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm
          (fun j => (invEdge r (mTail m - (degM m : ℤ) • mTail (vert r)) j).toNat))
        (1 : k) ∈ ((UXIso k r).hom ⟨x, hxr⟩ : PrimeSpectrum (MvPolynomial (Fin 3) k)).asIdeal := by
  let d := degM m
  let w := mTail m - (d : ℤ) • mTail (vert r)
  let expM : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (invEdge r w j).toNat)
  have hpow_mem : monoX k (vert r) ^ d ∈ 𝒜X k d := by
    rw [monoX_pow]
    have h1 : degM (d • vert r) = d := by rw [map_nsmul, vert_deg, smul_eq_mul, mul_one]
    have hm0 := monoX_mem k (d • vert r); rwa [h1] at hm0
  have hmap : vertAwayTo k r (MvPolynomial.monomial expM 1) = HomogeneousLocalization.mk
      ⟨d, ⟨monoX k m, monoX_mem k m⟩, ⟨monoX k (vert r) ^ d, hpow_mem⟩,
        Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ := by
    apply torusAway_injective k (vert r)
    rw [torusAway_comp_vertAwayTo_monomial, torusAway_mk k (vert r) d _ _ _ _ _ d rfl]
    have hst : shiftTorus k (monoX k m) = AddMonoidAlgebra.single (mTail m) 1 := by
      simp [shiftTorus, mTailHom, monoX, AddMonoidAlgebra.mapDomainRingHom]
    rw [hst, AddMonoidAlgebra.single_mul_single, one_mul, neg_smul, ← sub_eq_add_neg]
    congr 1
    have hnn : ∀ j : Fin 3, ((expM j : ℕ) : ℤ) = invEdge r w j :=
      fun j => Int.toNat_of_nonneg (invEdge_nonneg r m j)
    rw [hnn 0, hnn 1, hnn 2, invEdge_right]
  let pAway := (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
    (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos).hom ⟨x, hxr⟩
  have hiff : vertAwayTo k r (MvPolynomial.monomial expM 1) ∈ pAway.asIdeal ↔
      MvPolynomial.monomial expM (1 : k) ∈ ((UXIso k r).hom ⟨x, hxr⟩).asIdeal := Iff.rfl
  rw [← hiff, hmap, ← not_iff_not]
  let z0 : HomogeneousLocalization.Away (𝒜X k) (monoX k (vert r)) :=
    HomogeneousLocalization.mk ⟨d, ⟨monoX k m, monoX_mem k m⟩,
      ⟨monoX k (vert r) ^ d, hpow_mem⟩, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩
  change x ∈ Proj.basicOpen (𝒜X k) (monoX k m) ↔ pAway ∈ PrimeSpectrum.basicOpen z0
  let eSpec := Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r))
    (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos
  have hx_eq : x = Proj.awayι (𝒜X k) (monoX k (vert r))
      (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos pAway := by
    have h1 : (eSpec.hom ≫ eSpec.inv) ⟨x, hxr⟩ = ⟨x, hxr⟩ := by rw [eSpec.hom_inv_id]; rfl
    exact (congr_arg (UX k r).ι h1).symm
  have hmem : x ∈ Proj.basicOpen (𝒜X k) (monoX k m) ↔
      pAway ∈ (Proj.awayι (𝒜X k) (monoX k (vert r))
        (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos) ⁻¹ᵁ
        Proj.basicOpen (𝒜X k) (monoX k m) := by
    constructor
    · intro h
      show Proj.awayι (𝒜X k) (monoX k (vert r)) (vert_deg r ▸ monoX_mem k (vert r))
        Nat.one_pos pAway ∈ Proj.basicOpen (𝒜X k) (monoX k m)
      rwa [← hx_eq]
    · intro h
      have h' : Proj.awayι (𝒜X k) (monoX k (vert r)) (vert_deg r ▸ monoX_mem k (vert r))
        Nat.one_pos pAway ∈ Proj.basicOpen (𝒜X k) (monoX k m) := h
      rwa [← hx_eq] at h'
  by_cases hdm : degM m = 0
  · have hm0 : m = 0 := by
      rcases m.2 with ⟨_, _, _, _, _, _, _⟩; have _ := degM_coe m
      have e0 : m.1 0 = 0 := by omega
      have e1 : m.1 1 = 0 := by omega
      have e2 : m.1 2 = 0 := by omega
      have e3 : m.1 3 = 0 := by omega
      apply Subtype.ext; ext j; fin_cases j
      · exact e0
      · exact e1
      · exact e2
      · exact e3
    have hz1 : z0 = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [z0, hm0, d, show monoX k 0 = (1 : SX k) from rfl]
      rfl
    have hx1 : x ∈ Proj.basicOpen (𝒜X k) (monoX k m) := by
      rw [hm0]; exact x.isPrime.one_notMem
    have hp1 : pAway ∈ PrimeSpectrum.basicOpen z0 := by
      rw [hz1]; exact pAway.isPrime.one_notMem
    exact ⟨fun _ => hp1, fun _ => hx1⟩
  · rw [hmem, Proj.awayι_preimage_basicOpen (𝒜X k)
      (vert_deg r ▸ monoX_mem k (vert r)) Nat.one_pos (monoX_mem k m)
      (Nat.pos_of_ne_zero hdm)]
    have hbo : PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (vert_deg r ▸ monoX_mem k (vert r)) (monoX_mem k m)) = PrimeSpectrum.basicOpen z0 := by
      congr 1; apply HomogeneousLocalization.val_injective
      simp only [z0, HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk, pow_one]
      rfl
    exact Set.ext_iff.mp (congr_arg SetLike.coe hbo) pAway

private lemma proj_chart_X_mem_iff (i : Fin 3) (y : schY k) (hyi : y ∈ UY k 2 i) (b : Fin 2) :
    MvPolynomial.X (i.succAbove b) ∈ y.asHomogeneousIdeal.toIdeal ↔
      MvPolynomial.X b ∈ ((UYIso k 2 i).hom ⟨y, hyi⟩ :
        PrimeSpectrum (MvPolynomial (Fin 2) k)).asIdeal := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  have hmk : (projAwayEquiv k 2 i).symm (MvPolynomial.X b) = HomogeneousLocalization.mk
      ⟨1, ⟨MvPolynomial.X (i.succAbove b), X_mem_𝒜P1 k 2 _⟩,
        ⟨MvPolynomial.X i, X_mem_𝒜P1 k 2 i⟩, Submonoid.mem_powers _⟩ :=
    MvPolynomial.eval₂Hom_X' _ _ b
  let pAway := (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i)
    Nat.one_pos).hom ⟨y, hyi⟩
  have hiff : (projAwayEquiv k 2 i).symm (MvPolynomial.X b) ∈ pAway.asIdeal ↔
      MvPolynomial.X b ∈ ((UYIso k 2 i).hom ⟨y, hyi⟩).asIdeal := Iff.rfl
  rw [← hiff, hmk, ← not_iff_not]
  let z0 : HomogeneousLocalization.Away (𝒜P k 2) (MvPolynomial.X i) :=
    HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X (i.succAbove b), X_mem_𝒜P1 k 2 _⟩,
      ⟨MvPolynomial.X i, X_mem_𝒜P1 k 2 i⟩, Submonoid.mem_powers _⟩
  change y ∈ Proj.basicOpen (𝒜P k 2) (MvPolynomial.X (i.succAbove b)) ↔
    pAway ∈ PrimeSpectrum.basicOpen z0
  let eSpec := Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos
  have hy_eq : y = Proj.awayι (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos pAway := by
    have h1 : (eSpec.hom ≫ eSpec.inv) ⟨y, hyi⟩ = ⟨y, hyi⟩ := by rw [eSpec.hom_inv_id]; rfl
    exact (congr_arg (UY k 2 i).ι h1).symm
  have hmem : y ∈ Proj.basicOpen (𝒜P k 2) (MvPolynomial.X (i.succAbove b)) ↔
      pAway ∈ (Proj.awayι (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos) ⁻¹ᵁ
        Proj.basicOpen (𝒜P k 2) (MvPolynomial.X (i.succAbove b)) := by
    constructor
    · intro h
      show Proj.awayι (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos pAway ∈
        Proj.basicOpen (𝒜P k 2) (MvPolynomial.X (i.succAbove b))
      rwa [← hy_eq]
    · intro h
      have h' : Proj.awayι (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos pAway ∈
        Proj.basicOpen (𝒜P k 2) (MvPolynomial.X (i.succAbove b)) := h
      rwa [← hy_eq] at h'
  rw [hmem, Proj.awayι_preimage_basicOpen (𝒜P k 2)
    (X_mem_𝒜P1 k 2 i) Nat.one_pos (X_mem_𝒜P1 k 2 (i.succAbove b)) Nat.one_pos]
  have hbo : PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
      (X_mem_𝒜P1 k 2 i) (X_mem_𝒜P1 k 2 (i.succAbove b))) = PrimeSpectrum.basicOpen z0 := by
    congr 1; apply HomogeneousLocalization.val_injective
    simp only [z0, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk, pow_one]
  exact Set.ext_iff.mp (congr_arg SetLike.coe hbo) pAway

private lemma proj_chart_inv_mem_UY (i : Fin 3) (q : PrimeSpectrum (MvPolynomial (Fin 2) k))
    (b : Fin 2) :
    (UY k 2 i).ι ((UYIso k 2 i).inv q) ∈ UY k 2 (i.succAbove b) ↔
      MvPolynomial.X b ∉ q.asIdeal := by
  let y := (UY k 2 i).ι ((UYIso k 2 i).inv q)
  have hyi : y ∈ UY k 2 i := ((UYIso k 2 i).inv q).2
  have hq : (UYIso k 2 i).hom ⟨y, hyi⟩ = q := by
    change ((UYIso k 2 i).inv ≫ (UYIso k 2 i).hom) q = q
    rw [Iso.inv_hom_id]; rfl
  change MvPolynomial.X (i.succAbove b) ∉ y.asHomogeneousIdeal.toIdeal ↔ _
  rw [proj_chart_X_mem_iff k i y hyi b, hq]

private lemma monomial_mem_prime_iff {R : Type u} [CommRing R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) [I.IsPrime] (s : Fin n →₀ ℕ) :
    MvPolynomial.monomial s (1 : R) ∈ I ↔ ∃ j : Fin n, 0 < s j ∧ MvPolynomial.X j ∈ I := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  constructor
  · intro hm
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    cases hsj : s j with
    | zero => rw [hsj, pow_zero] at hj; exact False.elim (‹I.IsPrime›.one_notMem hj)
    | succ l => rw [hsj] at hj; exact ⟨j, by omega, ‹I.IsPrime›.mem_of_pow_mem (l + 1) hj⟩
  · rintro ⟨j, hpos, hxj⟩
    have h1 : (MvPolynomial.X j : MvPolynomial (Fin n) R) ∣ MvPolynomial.X j ^ s j :=
      dvd_pow_self (MvPolynomial.X j) (Nat.ne_of_gt hpos)
    have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ s j ∣
        ∏ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) R) ^ s a :=
      Finset.dvd_prod_of_mem (fun a : Fin n => (MvPolynomial.X a : MvPolynomial (Fin n) R) ^ s a)
        (Finset.mem_univ j)
    obtain ⟨u, hu⟩ := dvd_trans h1 h2
    rw [hu]; exact I.mul_mem_right u hxj

private lemma monomial_mem_spec_iff {R : Type u} [CommRing R] {n : ℕ}
    (P : PrimeSpectrum (MvPolynomial (Fin n) R)) (s : Fin n →₀ ℕ) :
    MvPolynomial.monomial s (1 : R) ∈ P.asIdeal ↔
      ∃ j : Fin n, 0 < s j ∧ MvPolynomial.X j ∈ P.asIdeal :=
  @monomial_mem_prime_iff R _ n P.asIdeal P.isPrime s

private lemma chart_monoX_var_iff (r : Fin 8) (x : schX k) (hxr : x ∈ UX k r) (m : toricMonoid) :
    monoX k m ∈ x.asHomogeneousIdeal.toIdeal ↔
      ∃ j : Fin 3, 0 < (invEdge r (mTail m - (degM m : ℤ) • mTail (vert r)) j).toNat ∧
        MvPolynomial.X j ∈
          ((UXIso k r).hom ⟨x, hxr⟩ : PrimeSpectrum (MvPolynomial (Fin 3) k)).asIdeal :=
  (chart_monoX_mem_iff k r x hxr m).trans (monomial_mem_spec_iff ((UXIso k r).hom ⟨x, hxr⟩) _)

private lemma fChart_in_UY (r s : Fin 8) (x : schX k) (hxr : x ∈ UX k r) (hxs : x ∈ UX k s) :
    fChart k r ⟨x, hxr⟩ ∈ UY k 2 (fIdx s) := by
  let P : PrimeSpectrum (MvPolynomial (Fin 3) k) := (UXIso k r).hom ⟨x, hxr⟩
  let Q : PrimeSpectrum (MvPolynomial (Fin 2) k) := PrimeSpectrum.comap (fPoly k r).toRingHom P
  have hvar_not : ∀ j : Fin 3,
      0 < invEdge r (mTail (vert s) - mTail (vert r)) j → MvPolynomial.X j ∉ P.asIdeal := by
    intro j hj hxj
    apply hxs
    change monoX k (vert s) ∈ x.asHomogeneousIdeal.toIdeal at *
    rw [chart_monoX_mem_iff k r x hxr (vert s), (@monomial_mem_prime_iff _ _ _ _ ((UXIso k r).hom
      ⟨x, hxr⟩).isPrime _)]
    refine ⟨j, ?_, hxj⟩
    change 0 < (invEdge r (mTail (vert s) - (degM (vert s) : ℤ) • mTail (vert r)) j).toNat
    rw [vert_deg s, Nat.cast_one, one_smul]; omega
  change (UY k 2 (fIdx r)).ι ((UYIso k 2 (fIdx r)).inv Q) ∈ UY k 2 (fIdx s)
  by_cases hsame : fIdx s = fIdx r
  · rw [hsame]; exact ((UYIso k 2 (fIdx r)).inv Q).2
  · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hsame
    rw [← hb, proj_chart_inv_mem_UY]
    have hmul : ∀ {p q : MvPolynomial (Fin 3) k},
        p ∉ P.asIdeal → q ∉ P.asIdeal → p * q ∉ P.asIdeal :=
      fun hp hq hm => (P.isPrime.mem_or_mem hm).elim hp hq
    have hcase : ∀ (r' s' : Fin 8) (b' : Fin 2),
        (fIdx r').succAbove b' = fIdx s' →
        (∀ j : Fin 3, 0 < invEdge r' (mTail (vert s') - mTail (vert r')) j →
          MvPolynomial.X j ∉ P.asIdeal) →
        fPoly k r' (MvPolynomial.X b') ∉ P.asIdeal := by
      intro r' s' b' hb' hvn
      have hpos : ∀ (r0 s0 : Fin 8) (b0 : Fin 2), (fIdx r0).succAbove b0 = fIdx s0 →
          let v := invEdge r0 (mTail (vert s0) - mTail (vert r0))
          match r0, b0 with
          | 0, 0 => 0 < v 0
          | 0, 1 => 0 < v 0 ∨ 0 < v 1
          | 1, 0 => 0 < v 0 ∨ 0 < v 1
          | 1, 1 => 0 < v 1
          | 2, 0 => 0 < v 0 ∨ 0 < v 2
          | 2, 1 => 0 < v 1 ∨ 0 < v 2
          | 3, 0 => 0 < v 0
          | 3, 1 => 0 < v 1
          | 4, 0 => 0 < v 0
          | 4, 1 => 0 < v 1
          | 5, 0 => 0 < v 0
          | 5, 1 => 0 < v 1
          | 6, 0 => 0 < v 0
          | 6, 1 => 0 < v 1
          | 7, 0 => 0 < v 0
          | 7, 1 => 0 < v 1 := by
        intro r0 s0 b0 h0
        fin_cases r0 <;> fin_cases b0 <;> fin_cases s0 <;>
          simp [fIdx, Fin.succAbove, invEdge, mTail, vert, mkM] at h0 ⊢
      fin_cases r' <;> fin_cases b'
      · change fPoly k 0 (MvPolynomial.X 0) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hvn 0 (hpos 0 s' 0 hb')
      · change fPoly k 0 (MvPolynomial.X 1) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hmul (hvn 0 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
          (hvn 1 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
      · change fPoly k 1 (MvPolynomial.X 0) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hmul (hvn 0 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
          (hvn 1 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
      · change fPoly k 1 (MvPolynomial.X 1) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hvn 1 (hpos 1 s' 1 hb')
      · change fPoly k 2 (MvPolynomial.X 0) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hmul (hvn 0 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
          (hvn 2 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
      · change fPoly k 2 (MvPolynomial.X 1) ∉ _; rw [fPoly, MvPolynomial.aeval_X]
        exact hmul (hvn 1 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
          (hvn 2 (by fin_cases s' <;> simp [fIdx, Fin.succAbove] at hb' <;>
          simp [invEdge, mTail, vert, mkM]))
      · have hfx : fPoly k 3 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        change fPoly k 3 (MvPolynomial.X 0) ∉ P.asIdeal
        rw [hfx]; exact hvn 0 (hpos 3 s' 0 hb')
      · have hfx : fPoly k 3 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        change fPoly k 3 (MvPolynomial.X 1) ∉ P.asIdeal
        rw [hfx]; exact hvn 1 (hpos 3 s' 1 hb')
      · have hfx : fPoly k 4 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        change fPoly k 4 (MvPolynomial.X 0) ∉ P.asIdeal
        rw [hfx]; exact hvn 0 (hpos 4 s' 0 hb')
      · have hfx : fPoly k 4 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        change fPoly k 4 (MvPolynomial.X 1) ∉ P.asIdeal
        rw [hfx]; exact hvn 1 (hpos 4 s' 1 hb')
      · have hfx : fPoly k 5 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        change fPoly k 5 (MvPolynomial.X 0) ∉ P.asIdeal
        rw [hfx]; exact hvn 0 (hpos 5 s' 0 hb')
      · have hfx : fPoly k 5 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        change fPoly k 5 (MvPolynomial.X 1) ∉ P.asIdeal
        rw [hfx]; exact hvn 1 (hpos 5 s' 1 hb')
      · have hfx : fPoly k 6 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        change fPoly k 6 (MvPolynomial.X 0) ∉ P.asIdeal
        rw [hfx]; exact hvn 0 (hpos 6 s' 0 hb')
      · have hfx : fPoly k 6 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        change fPoly k 6 (MvPolynomial.X 1) ∉ P.asIdeal
        rw [hfx]; exact hvn 1 (hpos 6 s' 1 hb')
      · have hfx : fPoly k 7 (MvPolynomial.X 0) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 0
        change fPoly k 7 (MvPolynomial.X 0) ∉ P.asIdeal
        rw [hfx]; exact hvn 0 (hpos 7 s' 0 hb')
      · have hfx : fPoly k 7 (MvPolynomial.X 1) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 1
        change fPoly k 7 (MvPolynomial.X 1) ∉ P.asIdeal
        rw [hfx]; exact hvn 1 (hpos 7 s' 1 hb')
    exact hcase r s b hb hvar_not

private lemma fChart_glue (r s : Fin 8) :
    ((schX k).homOfLE (inf_le_left : UX k r ⊓ UX k s ≤ UX k r)) ≫ fChart k r =
      ((schX k).homOfLE (inf_le_right : UX k r ⊓ UX k s ≤ UX k s)) ≫ fChart k s := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  let g₁ := monoX k (vert r)
  let g₂ := monoX k (vert s)
  have hg₁ : g₁ ∈ 𝒜X k 1 := vert_deg r ▸ monoX_mem k (vert r)
  have hg₂ : g₂ ∈ 𝒜X k 1 := vert_deg s ▸ monoX_mem k (vert s)
  have hg12 : g₁ * g₂ ∈ 𝒜X k 2 := SetLike.mul_mem_graded hg₁ hg₂
  have hinfX : UX k r ⊓ UX k s = Proj.basicOpen (𝒜X k) (g₁ * g₂) :=
    (Proj.basicOpen_mul (𝒜X k) g₁ g₂).symm
  let iX : (Proj.basicOpen (𝒜X k) (g₁ * g₂) : Scheme.{u}) ≅ ((UX k r ⊓ UX k s : (schX k).Opens) :
    Scheme.{u}) :=
    eqToIso (congr_arg Scheme.Opens.toScheme hinfX.symm)
  let eX12 := Proj.basicOpenIsoSpec (𝒜X k) (g₁ * g₂) hg12 (by omega)
  rw [← cancel_epi iX.hom, ← cancel_epi eX12.inv]
  let i := fIdx r
  let j := fIdx s
  have hinfY : UY k 2 i ⊓ UY k 2 j =
      Proj.basicOpen (𝒜P k 2) (MvPolynomial.X i * MvPolynomial.X j) :=
    (Proj.basicOpen_mul (𝒜P k 2) _ _).symm
  let WY : (schY k).Opens := Proj.basicOpen (𝒜P k 2) (MvPolynomial.X i * MvPolynomial.X j)
  let eWY := Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i * MvPolynomial.X j)
    (SetLike.mul_mem_graded (X_mem_𝒜P1 k 2 i) (X_mem_𝒜P1 k 2 j)) (by omega)
  let lhs := eX12.inv ≫ iX.hom ≫ (schX k).homOfLE inf_le_left ≫ fChart k r
  let rhs := eX12.inv ≫ iX.hom ≫ (schX k).homOfLE inf_le_right ≫ fChart k s
  change lhs = rhs
  have hrange : ∀ t, lhs t ∈ WY ∧ rhs t ∈ WY := fun t => by
    let z := iX.hom (eX12.inv t)
    have hl : lhs t = fChart k r ⟨z.1, z.2.1⟩ := by
      have h1 : (iX.hom ≫ (schX k).homOfLE inf_le_left) (eX12.inv t) = ⟨z.1, z.2.1⟩ := by
        apply Subtype.ext
        change (iX.hom ≫ (schX k).homOfLE inf_le_left ≫ (UX k r).ι) (eX12.inv t) = z.1
        rw [Scheme.homOfLE_ι]; rfl
      change fChart k r ((iX.hom ≫ (schX k).homOfLE inf_le_left) (eX12.inv t)) = _
      rw [h1]
    have hr : rhs t = fChart k s ⟨z.1, z.2.2⟩ := by
      have h1 : (iX.hom ≫ (schX k).homOfLE inf_le_right) (eX12.inv t) = ⟨z.1, z.2.2⟩ := by
        apply Subtype.ext
        change (iX.hom ≫ (schX k).homOfLE inf_le_right ≫ (UX k s).ι) (eX12.inv t) = z.1
        rw [Scheme.homOfLE_ι]; rfl
      change fChart k s ((iX.hom ≫ (schX k).homOfLE inf_le_right) (eX12.inv t)) = _
      rw [h1]
    dsimp only [WY]; rw [← hinfY, hl, hr]
    exact ⟨⟨((UYIso k 2 i).inv _).2, fChart_in_UY k r s z.1 z.2.1 z.2.2⟩,
      ⟨fChart_in_UY k s r z.1 z.2.2 z.2.1, ((UYIso k 2 j).inv _).2⟩⟩
  let WY' : (schY k).Opens := WY
  let eWY' : (WY' : Scheme.{u}) ≅ _ := eWY
  let α₁' := IsOpenImmersion.lift WY'.ι lhs
    (by rintro _ ⟨t, rfl⟩; exact ⟨⟨lhs t, (hrange t).1⟩, rfl⟩)
  let α₂' := IsOpenImmersion.lift WY'.ι rhs
    (by rintro _ ⟨t, rfl⟩; exact ⟨⟨rhs t, (hrange t).2⟩, rfl⟩)
  have hα₁' : α₁' ≫ WY'.ι = lhs := IsOpenImmersion.lift_fac _ _ _
  have hα₂' : α₂' ≫ WY'.ι = rhs := IsOpenImmersion.lift_fac _ _ _
  let α₁ := α₁' ≫ eWY'.hom
  let α₂ := α₂' ≫ eWY'.hom
  have hα₁ : α₁ ≫ (eWY'.inv ≫ WY'.ι) = lhs := by
    dsimp only [α₁]; rw [Category.assoc, eWY'.hom_inv_id_assoc, hα₁']
  have hα₂ : α₂ ≫ (eWY'.inv ≫ WY'.ι) = rhs := by
    dsimp only [α₂]; rw [Category.assoc, eWY'.hom_inv_id_assoc, hα₂']
  rw [← hα₁, ← hα₂]; congr 1
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective α₁; rw [← hφ₁] at hα₁ ⊢
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective α₂; rw [← hφ₂] at hα₂ ⊢
  congr 1
  have hu12 : IsUnit (shiftTorus k (g₁ * g₂)) := by
    rw [map_mul]; exact (shiftTorus_monoX_isUnit k _).mul (shiftTorus_monoX_isUnit k _)
  let τ : HomogeneousLocalization.Away (𝒜X k) (g₁ * g₂) →+* Torus3 k :=
    (IsLocalization.Away.lift (g₁ * g₂) (g := shiftTorus k) hu12).comp
      (hlocValHom (𝒜X k) _)
  have hτ_inj : Function.Injective τ := by
    have heq : g₁ * g₂ = monoX k (vert r + vert s) := monoX_mul k _ _
    generalize g₁ * g₂ = g at heq hu12 τ ⊢
    subst heq; exact torusAway_injective k (vert r + vert s)
  let spτ := Spec.map (CommRingCat.ofHom τ)
  have hside : ∀ (r' s' : Fin 8) (g' : SX k) (hg' : g' ∈ 𝒜X k 2) (hge : g' =
        monoX k (vert r') * monoX k (vert s'))
      (hu' : IsUnit (shiftTorus k g'))
      (e' : (Proj.basicOpen (𝒜X k) g' : Scheme.{u}) ≅
        Spec (CommRingCat.of (HomogeneousLocalization.Away (𝒜X k) g')))
      (he' : e' = Proj.basicOpenIsoSpec (𝒜X k) g' hg' (by omega))
      (sub : Proj.basicOpen (𝒜X k) g' ≤ UX k r'),
      Spec.map (CommRingCat.ofHom
          ((IsLocalization.Away.lift g' (g := shiftTorus k) hu').comp
            (hlocValHom (𝒜X k) _))) ≫
        e'.inv ≫ (Proj (𝒜X k)).homOfLE sub ≫ fChart k r' =
      Spec.map (CommRingCat.ofHom (yAwayTorus k (fIdx r'))) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X (fIdx r'))
          (X_mem_𝒜P1 k 2 (fIdx r')) Nat.one_pos).inv ≫ (UY k 2 (fIdx r')).ι := by
    intro r' s' g' hg' hge hu' e' he' sub
    subst hge; subst he'
    have hvr' : monoX k (vert r') ∈ 𝒜X k 1 := vert_deg r' ▸ monoX_mem k (vert r')
    have hvs' : monoX k (vert s') ∈ 𝒜X k 1 := vert_deg s' ▸ monoX_mem k (vert s')
    have ⟨hcomp, haway⟩ := proj_awayMap_comm (𝒜X k) Nat.one_pos Nat.one_pos
      (monoX k (vert r')) (monoX k (vert s')) hvr' hvs' (shiftTorus k)
      (shiftTorus_monoX_isUnit k (vert r')) hu'
    let ψ := HomogeneousLocalization.awayMap (𝒜X k)
      (f := monoX k (vert r')) hvs'
      (x := monoX k (vert r') * monoX k (vert s')) rfl
    have hfac : (Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫
          (Proj (𝒜X k)).homOfLE sub =
        Spec.map (CommRingCat.ofHom ψ) ≫
          (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r')) hvr' Nat.one_pos).inv := by
      apply (cancel_mono (UX k r').ι).mp
      have hl1 : ((Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫
            (Proj (𝒜X k)).homOfLE sub) ≫ (UX k r').ι =
          (Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫
            (Proj.basicOpen (𝒜X k) (monoX k (vert r') * monoX k (vert s'))).ι :=
        (Category.assoc _ _ _).trans
          ((Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫=
            (Proj (𝒜X k)).homOfLE_ι sub)
      exact hl1.trans (haway.symm.trans (Category.assoc _ _ _).symm)
    have hassoc : (Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫
          (Proj (𝒜X k)).homOfLE sub ≫ fChart k r' =
        ((Proj.basicOpenIsoSpec (𝒜X k) _ hg' (by omega)).inv ≫
          (Proj (𝒜X k)).homOfLE sub) ≫ fChart k r' := (Category.assoc _ _ _).symm
    rw [hassoc, hfac]
    let bXr := Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r')) hvr' Nat.one_pos
    let bYr := Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X (fIdx r'))
      (X_mem_𝒜P1 k 2 (fIdx r')) Nat.one_pos
    have hfc_eq : bXr.inv ≫ fChart k r' =
        Spec.map (CommRingCat.ofHom (vertAwayEquiv k r').symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (fPoly k r').toRingHom) ≫
          Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 (fIdx r')).toRingHom) ≫
          bYr.inv ≫ (UY k 2 (fIdx r')).ι := by
      change bXr.inv ≫ (bXr.hom ≫
          Spec.map (CommRingCat.ofHom (vertAwayEquiv k r').symm.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (fPoly k r').toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 (fIdx r')).toRingHom) ≫ bYr.inv) ≫
          (UY k 2 (fIdx r')).ι = _
      simp only [Category.assoc, bXr.inv_hom_id_assoc]; rfl
    have hst : (Spec.map (CommRingCat.ofHom ψ) ≫ bXr.inv) ≫ fChart k r' =
        Spec.map (CommRingCat.ofHom ψ) ≫
          Spec.map (CommRingCat.ofHom (vertAwayEquiv k r').symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (fPoly k r').toRingHom) ≫
          Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 (fIdx r')).toRingHom) ≫
          bYr.inv ≫ (UY k 2 (fIdx r')).ι :=
      (Category.assoc _ _ _).trans (Spec.map (CommRingCat.ofHom ψ) ≫= hfc_eq)
    refine (Spec.map _ ≫= hst).trans ?_
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    congr 2; apply CommRingCat.hom_ext
    change ((IsLocalization.Away.lift _ (g := shiftTorus k) hu').comp
      (hlocValHom (𝒜X k) _)).comp
      (ψ.comp ((vertAwayEquiv k r').symm.toRingHom.comp
        ((fPoly k r').toRingHom.comp (projAwayEquiv k 2 (fIdx r')).toRingHom))) = _
    refine RingHom.ext (fun z => ?_)
    exact (RingHom.congr_fun hcomp _).trans (RingHom.congr_fun (torusAway_fPoly k r') z)
  have hYside : ∀ (i' j' : Fin 3) (gY : MvPolynomial (Fin 3) k) (hgY : gY ∈ 𝒜P k 2 2)
      (hge : gY = MvPolynomial.X i' * MvPolynomial.X j') (huY : IsUnit (yToTorus k gY)),
      Spec.map (CommRingCat.ofHom (yAwayTorus k i')) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i') (X_mem_𝒜P1 k 2 i') Nat.one_pos).inv ≫
        (UY k 2 i').ι =
      Spec.map (CommRingCat.ofHom (yAwayTorusMul k gY huY)) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) gY hgY (by omega)).inv ≫
        (Proj.basicOpen (𝒜P k 2) gY).ι := by
    intro i' j' gY hgY hge huY
    subst hge
    have ⟨hcomp, haway⟩ := proj_awayMap_comm (𝒜P k 2) Nat.one_pos Nat.one_pos
      (MvPolynomial.X i') (MvPolynomial.X j') (X_mem_𝒜P1 k 2 i') (X_mem_𝒜P1 k 2 j')
      (yToTorus k) (yToTorus_X_isUnit k i') huY
    rw [← haway, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congr_arg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) hcomp.symm
  have hsp_eq : spτ ≫ Spec.map φ₁ = spτ ≫ Spec.map φ₂ := by
    suffices h : ((spτ ≫ Spec.map φ₁) ≫ eWY'.inv) ≫ WY'.ι =
        ((spτ ≫ Spec.map φ₂) ≫ eWY'.inv) ≫ WY'.ι from
      (cancel_mono eWY'.inv).mp ((cancel_mono WY'.ι).mp h)
    have he1 : ((spτ ≫ Spec.map φ₁) ≫ eWY'.inv) ≫ WY'.ι = spτ ≫ lhs := by
      simp only [Category.assoc]; exact spτ ≫= hα₁
    have he2 : ((spτ ≫ Spec.map φ₂) ≫ eWY'.inv) ≫ WY'.ι = spτ ≫ rhs := by
      simp only [Category.assoc]; exact spτ ≫= hα₂
    rw [he1, he2]
    have hsub1 : Proj.basicOpen (𝒜X k) (g₁ * g₂) ≤ UX k r := hinfX ▸ inf_le_left
    have hsub2 : Proj.basicOpen (𝒜X k) (g₁ * g₂) ≤ UX k s := hinfX ▸ inf_le_right
    have hi1 : iX.hom ≫ (schX k).homOfLE inf_le_left = (Proj (𝒜X k)).homOfLE hsub1 := by
      apply (cancel_mono (UX k r).ι).mp
      refine ((Category.assoc _ _ _).trans (iX.hom ≫= (schX k).homOfLE_ι _)).trans ?_
      refine Eq.trans ?_ ((Proj (𝒜X k)).homOfLE_ι hsub1).symm
      have hcoe : ∀ (U V : (schX k).Opens) (h : U = V),
          (eqToIso (show (U : Scheme.{u}) = (V : Scheme.{u}) from h ▸ rfl)).hom ≫ V.ι = U.ι := by
        rintro U _ rfl; exact Category.id_comp _
      exact hcoe _ _ hinfX.symm
    have hi2 : iX.hom ≫ (schX k).homOfLE inf_le_right = (Proj (𝒜X k)).homOfLE hsub2 := by
      apply (cancel_mono (UX k s).ι).mp
      refine ((Category.assoc _ _ _).trans (iX.hom ≫= (schX k).homOfLE_ι _)).trans ?_
      refine Eq.trans ?_ ((Proj (𝒜X k)).homOfLE_ι hsub2).symm
      have hcoe : ∀ (U V : (schX k).Opens) (h : U = V),
          (eqToIso (show (U : Scheme.{u}) = (V : Scheme.{u}) from h ▸ rfl)).hom ≫ V.ι = U.ι := by
        rintro U _ rfl; exact Category.id_comp _
      exact hcoe _ _ hinfX.symm
    have hl_eq : spτ ≫ lhs = Spec.map (CommRingCat.ofHom (yAwayTorus k i)) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i) (X_mem_𝒜P1 k 2 i) Nat.one_pos).inv ≫
        (UY k 2 i).ι := by
      simp only [lhs]; rw [← Category.assoc iX.hom, hi1]
      exact hside r s (g₁ * g₂) hg12 rfl hu12 eX12 rfl hsub1
    have hr_eq : spτ ≫ rhs = Spec.map (CommRingCat.ofHom (yAwayTorus k j)) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X j) (X_mem_𝒜P1 k 2 j) Nat.one_pos).inv ≫
        (UY k 2 j).ι := by
      simp only [rhs]; rw [← Category.assoc iX.hom, hi2]
      exact hside s r (g₁ * g₂) hg12 (mul_comm g₁ g₂) hu12 eX12 rfl hsub2
    have huY : IsUnit (yToTorus k (MvPolynomial.X i * MvPolynomial.X j)) := by
      rw [map_mul]; exact (yToTorus_X_isUnit k i).mul (yToTorus_X_isUnit k j)
    have hgY : (MvPolynomial.X i : MvPolynomial (Fin 3) k) * MvPolynomial.X j ∈ 𝒜P k 2 2 :=
      SetLike.mul_mem_graded (X_mem_𝒜P1 k 2 i) (X_mem_𝒜P1 k 2 j)
    rw [hl_eq, hr_eq, hYside i j _ hgY rfl huY, hYside j i _ hgY (mul_comm _ _) huY]
  rw [← Spec.map_comp, ← Spec.map_comp] at hsp_eq
  have hring := Spec.map_injective hsp_eq
  apply CommRingCat.hom_ext; refine RingHom.ext (fun w => ?_)
  exact hτ_inj (ConcreteCategory.congr_hom hring w)

private noncomputable def fCov : (schX k).OpenCover where
  I₀ := Fin 8
  X r := UX k r
  f r := (UX k r).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => ⟨(UX_cover k x).choose, ⟨x, (UX_cover k x).choose_spec⟩, rfl⟩,
      fun _ => inferInstance⟩

private noncomputable def fMor : schX k ⟶ schY k :=
  (fCov k).glueMorphisms (fChart k) (by
    intro r s
    let p1 : pullback (UX k r).ι (UX k s).ι ⟶ ((UX k r ⊓ UX k s : (schX k).Opens) : Scheme.{u}) :=
      IsOpenImmersion.lift ((UX k r ⊓ UX k s : (schX k).Opens)).ι
        (pullback.fst (UX k r).ι (UX k s).ι ≫ (UX k r).ι) (by
          rintro _ ⟨z, rfl⟩
          have hr := (pullback.fst (UX k r).ι (UX k s).ι z).2
          have hcond : (pullback.fst (UX k r).ι (UX k s).ι ≫ (UX k r).ι) z =
              (pullback.snd (UX k r).ι (UX k s).ι ≫ (UX k s).ι) z := by rw [pullback.condition]
          have hs : (pullback.fst (UX k r).ι (UX k s).ι z).1 ∈ UX k s := by
            change (pullback.fst (UX k r).ι (UX k s).ι ≫ (UX k r).ι) z ∈ UX k s
            rw [hcond]; exact (pullback.snd (UX k r).ι (UX k s).ι z).2
          exact ⟨⟨_, hr, hs⟩, rfl⟩)
    have hp1l : p1 ≫ (schX k).homOfLE inf_le_left = pullback.fst _ _ := by
      rw [← cancel_mono (UX k r).ι, Category.assoc, Scheme.homOfLE_ι]; exact
        IsOpenImmersion.lift_fac _ _ _
    have hp1r : p1 ≫ (schX k).homOfLE inf_le_right = pullback.snd _ _ := by
      rw [← cancel_mono (UX k s).ι, Category.assoc, Scheme.homOfLE_ι]; exact
        (IsOpenImmersion.lift_fac _ _ _).trans pullback.condition
    change pullback.fst (UX k r).ι (UX k s).ι ≫ fChart k r =
      pullback.snd (UX k r).ι (UX k s).ι ≫ fChart k s
    rw [← hp1l, ← hp1r, Category.assoc, Category.assoc, fChart_glue k r s])

private lemma UX_ι_fMor (r : Fin 8) : (UX k r).ι ≫ fMor k = fChart k r :=
  (fCov k).ι_glueMorphisms (fChart k) _ r

private lemma fMor_apply_chart (r : Fin 8) (x : schX k) (hxr : x ∈ UX k r) :
    fMor k x = fChart k r ⟨x, hxr⟩ := by
  rw [← UX_ι_fMor]; exact (Scheme.Hom.comp_apply (UX k r).ι (fMor k) ⟨x, hxr⟩).symm

private lemma fMor_over_k : fMor k ≫ pY k = pX k := by
  have hstep : ∀ r : Fin 8, ((UX k r).ι ≫ fMor k) ≫ pY k = (UX k r).ι ≫ pX k := fun r => by
    rw [UX_ι_fMor k r]
    apply (cancel_epi (UXIso k r).inv).mp
    simp only [fChart, Category.assoc, Iso.inv_hom_id_assoc]
    rw [UYIso_toSpec, ← Spec.map_comp, UXIso_toSpec]
    apply congr_arg Spec.map; apply CommRingCat.hom_ext
    exact RingHom.ext (fun c => (fPoly k r).commutes c)
  exact (fCov k).hom_ext _ _ (fun r => by rw [← Category.assoc]; exact hstep r)

/-! ### Global section `σ : ℙ²_k ⟶ X` of `fMor` along the top slice `c = 2d` -/

private def σIdx : Fin 3 → Fin 8 := ![5, 6, 7]

private noncomputable def σPoly : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

private noncomputable def σChart (i : Fin 3) : (UY k 2 i : Scheme.{u}) ⟶ schX k :=
  (UYIso k 2 i).hom ≫ Spec.map (CommRingCat.ofHom (σPoly k).toRingHom) ≫
    (UXIso k (σIdx i)).inv ≫ (UX k (σIdx i)).ι

private lemma σPoly_comp_fPoly (i : Fin 3) :
    (σPoly k).comp (fPoly k (σIdx i)) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro j; fin_cases i <;> fin_cases j <;> simp [σPoly, fPoly, σIdx]

private noncomputable def topSlice : SX k →+* Torus3 k :=
  { toFun := fun a => a.coeff.sum (fun m c =>
      if m.1 3 = 2 * m.1 0 then AddMonoidAlgebra.single (![m.1 1, m.1 2, 0]) c else 0)
    map_zero' := Finsupp.sum_zero_index
    map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by split_ifs <;> simp [AddMonoidAlgebra.single_add])
    map_one' := by
      change (Finsupp.single (0 : toricMonoid) (1 : k)).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]; simp; congr 1; ext b; fin_cases b <;> rfl
    map_mul' := fun a b => by
      classical
      have hmc : (a * b).coeff = a.coeff.sum (fun m₁ c₁ =>
          b.coeff.sum (fun m₂ c₂ => Finsupp.single (m₁ + m₂) (c₁ * c₂))) := by
        rw [AddMonoidAlgebra.mul_def]
        change AddMonoidAlgebra.coeffAddEquiv _ = _
        rw [map_finsuppSum]
        exact Finsupp.sum_congr (fun _ _ => map_finsuppSum AddMonoidAlgebra.coeffAddEquiv _ _)
      change (a * b).coeff.sum _ = _
      rw [hmc, Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [AddMonoidAlgebra.single_add]),
        Finsupp.sum_mul]
      refine Finsupp.sum_congr (fun m₁ _ => ?_)
      rw [Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [AddMonoidAlgebra.single_add]), Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun m₂ _ => ?_)
      rw [Finsupp.sum_single_index (by simp)]
      have h1 : m₁.1 3 ≤ 2 * m₁.1 0 := m₁.2.2.2.2.2.2.1
      have h2 : m₂.1 3 ≤ 2 * m₂.1 0 := m₂.2.2.2.2.2.2.1
      have hiff : (m₁ + m₂).1 3 = 2 * (m₁ + m₂).1 0 ↔
          m₁.1 3 = 2 * m₁.1 0 ∧ m₂.1 3 = 2 * m₂.1 0 := by
        change m₁.1 3 + m₂.1 3 = 2 * (m₁.1 0 + m₂.1 0) ↔ _; omega
      by_cases hc1 : m₁.1 3 = 2 * m₁.1 0 <;> by_cases hc2 : m₂.1 3 = 2 * m₂.1 0
      · simp only [hc1, hc2, hiff.mpr ⟨hc1, hc2⟩, ↓reduceIte, AddMonoidAlgebra.single_mul_single]
        congr 1; ext j; fin_cases j <;> simp
      · rw [if_neg (fun h => hc2 (hiff.mp h).2), if_neg hc2, mul_zero]
      · rw [if_neg (fun h => hc1 (hiff.mp h).1), if_neg hc1, zero_mul]
      · rw [if_neg (fun h => hc1 (hiff.mp h).1), if_neg hc1, zero_mul] }

private lemma topSlice_vert_isUnit (i : Fin 3) :
    IsUnit (topSlice k (monoX k (vert (σIdx i)))) := by
  have heq : topSlice k (monoX k (vert (σIdx i))) =
      AddMonoidAlgebra.single (![(vert (σIdx i)).1 1, (vert (σIdx i)).1 2, 0]) 1 := by
    have hc : (vert (σIdx i)).1 3 = 2 * (vert (σIdx i)).1 0 := by
      fin_cases i <;> simp [σIdx, vert, mkM]
    change (Finsupp.single (vert (σIdx i)) (1 : k)).sum (fun m c => if m.1 3 = 2 *
      m.1 0 then AddMonoidAlgebra.single (![m.1 1, m.1 2, 0] : Fin 3 → ℤ) c else (0 : Torus3 k)) =
        _
    rw [Finsupp.sum_single_index (by simp)]; simp [hc]
  rw [heq]
  exact ⟨{ val := AddMonoidAlgebra.single _ 1
           inv := AddMonoidAlgebra.single (-![(vert (σIdx i)).1 1, (vert (σIdx i)).1 2, 0]) 1
           val_inv := by rw [AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]; rfl
           inv_val := by rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel]; rfl },
             rfl⟩

private noncomputable def topAway (i : Fin 3) :
    HomogeneousLocalization.Away (𝒜X k) (monoX k (vert (σIdx i))) →+* Torus3 k :=
  (IsLocalization.Away.lift _ (g := topSlice k) (topSlice_vert_isUnit k i)).comp
    (hlocValHom (𝒜X k) _)

private noncomputable def topAwayMul (g : SX k) (hu : IsUnit (topSlice k g)) :
    HomogeneousLocalization.Away (𝒜X k) g →+* Torus3 k :=
  (IsLocalization.Away.lift g (g := topSlice k) hu).comp
    (hlocValHom (𝒜X k) _)

private lemma yAwayTorusMul_injective (g : MvPolynomial (Fin 3) k)
    (hu : IsUnit (yToTorus k g)) : Function.Injective (yAwayTorusMul k g hu) := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Quotient.inductionOn' with
  | h num =>
    obtain ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm⟩ := num
    have hval : (yToTorus k) p = 0 := by
      have h1 := away_lift_val_mk (𝒜P k 2) g (yToTorus k) hu d ⟨p, hp⟩ ⟨q, hq⟩ hqm
      have hz' : IsLocalization.Away.lift g (g := (yToTorus k)) hu
          (HomogeneousLocalization.mk ⟨d, ⟨p, hp⟩, ⟨q, hq⟩, hqm⟩).val = 0 := hz
      rw [hz', zero_mul] at h1
      exact h1.symm
    have hp0 : p = 0 := by
      have hsum : (yToTorus k) p = ∑ s ∈ p.support,
          AddMonoidAlgebra.single
            ((s 1 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) + (s 2 : ℤ) • ![0, 1, 0]) (p.coeff s) := by
        conv_lhs => rw [p.as_sum, map_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [MvPolynomial.monomial_eq, map_mul,
          Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
        have hc0 : (yToTorus k) (MvPolynomial.C (p.coeff s)) =
            AddMonoidAlgebra.single 0 (p.coeff s) := by simp [yToTorus]
        simp [yToTorus, yCoord]
      rw [hsum] at hval
      ext s
      by_cases hs : s ∈ p.support
      · let ws : Fin 3 → ℤ := (s 1 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) + (s 2 : ℤ) • ![0, 1, 0]
        have happ := congr_arg (fun z : Torus3 k => z.coeff ws) hval
        have hcs : ∀ (S : Finset (Fin 3 →₀ ℕ)),
            (∑ t ∈ S, AddMonoidAlgebra.single
              ((t 1 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) + (t 2 : ℤ) • ![0, 1, 0])
              (p.coeff t)).coeff ws =
            ∑ t ∈ S, (Finsupp.single
              ((t 1 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) + (t 2 : ℤ) • ![0, 1, 0])
              (p.coeff t)) ws := fun S => by
          classical
          induction S using Finset.induction_on with
          | empty => rfl
          | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, ← ih]; rfl
        change _ = (0 : k) at happ
        rw [hcs, Finset.sum_eq_single s] at happ
        · rwa [Finsupp.single_eq_same] at happ
        · intro s' hs' hne
          have hdeg_of : ∀ t ∈ p.support, t 0 + t 1 + t 2 = d := fun t ht => by
            have h1 := hp (MvPolynomial.mem_support_iff.mp ht)
            have hw : (Finsupp.weight 1 t : ℕ) = t 0 + t 1 + t 2 := by
              rw [Finsupp.weight_apply, Finsupp.sum]
              simp only [Pi.one_apply, smul_eq_mul, mul_one]
              refine (Finset.sum_subset (Finset.subset_univ _)
                (fun a _ ha => Finsupp.notMem_support_iff.mp ha)).trans ?_
              rw [Fin.sum_univ_three, add_assoc]
            omega
          have hnw : ((s' 1 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) + (s' 2 : ℤ) • ![0, 1, 0]) ≠
              ((s 1 : ℤ) • ![1, 0, 0] + (s 2 : ℤ) • ![0, 1, 0]) := fun heq => hne (by
            have h1 : s' 1 = s 1 := Int.ofNat.inj (by simpa using congr_fun heq 0)
            have h2 : s' 2 = s 2 := Int.ofNat.inj (by simpa using congr_fun heq 1)
            have hd1 := hdeg_of s' hs'; have hd2 := hdeg_of s hs
            have he1 : (s' 1 : ℤ) = s 1 := by simpa using congr_fun heq 0
            have he2 : (s' 2 : ℤ) = s 2 := by simpa using congr_fun heq 1
            have h0 : s' 0 = s 0 := by omega
            ext a; fin_cases a
            · exact h0
            · exact h1
            · exact h2)
          exact Finsupp.single_eq_of_ne (Ne.symm hnw)
        · intro hn; exact False.elim (hn hs)
      · exact Finsupp.notMem_support_iff.mp hs
    subst hp0
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero]; exact Localization.mk_zero _

private lemma yAwayTorus_σPoly (i : Fin 3) :
    (yAwayTorus k i).comp ((projAwayEquiv k 2 i).symm.toRingHom.comp
      ((σPoly k).toRingHom.comp (vertAwayEquiv k (σIdx i)).toRingHom)) =
      topAway k i := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  have hpoly : ((yAwayTorus k i).comp (projAwayEquiv k 2 i).symm.toRingHom).comp
      (σPoly k).toRingHom = (topAway k i).comp (vertAwayTo k (σIdx i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; dsimp only
        [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : σPoly k (MvPolynomial.C c) = MvPolynomial.C c := by simp [σPoly]
      rw [h1]
      have hpc : (projAwayEquiv k 2 i).symm (MvPolynomial.C c) =
          HomogeneousLocalization.mk
            ⟨0, ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩,
              ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ := by
        apply HomogeneousLocalization.val_injective
        have hev : (projAwayEquiv k 2 i).symm (MvPolynomial.C c) =
            HomogeneousLocalization.fromZeroRingHom (𝒜P k 2) _ (algebraMap k (𝒜P k 2 0) c) :=
          MvPolynomial.eval₂Hom_C _ _ c
        rw [hev]
        exact congr_arg (fun num => (Localization.mk num ⟨1, Submonoid.one_mem _⟩ :
          Localization.Away _))
          (by change algebraMap k (MvPolynomial _ k) _ = _; rw [MvPolynomial.algebraMap_eq])
      have hvc : vertAwayTo k (σIdx i) (MvPolynomial.C c) =
          HomogeneousLocalization.mk
            ⟨0, ⟨AddMonoidAlgebra.single 0 c, by
              rw [mem_𝒜X_iff]; intro m hm
              by_cases h0 : m = 0
              · exact h0 ▸ rfl
              · exfalso; apply (Finsupp.mem_support_iff.mp hm)
                change Finsupp.single 0 c m = 0; simp [h0]⟩,
              ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩ := by
        apply HomogeneousLocalization.val_injective
        have hev : vertAwayTo k (σIdx i) (MvPolynomial.C c) =
            HomogeneousLocalization.fromZeroRingHom (𝒜X k) _ (algebraMap k (𝒜X k 0) c) :=
          MvPolynomial.eval₂Hom_C _ _ c
        rw [hev]
        exact congr_arg (fun num => Localization.mk num ⟨1, Submonoid.one_mem _⟩)
          (by simp [Algebra.algebraMap_eq_smul_one,
            show (1 : SX k) = AddMonoidAlgebra.single 0 1 from rfl, AddMonoidAlgebra.smul_single])
      rw [hpc, hvc]
      have hl := away_lift_val_mk (𝒜P k 2) (MvPolynomial.X i) (yToTorus k)
        (yToTorus_X_isUnit k i) 0 ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
        ⟨1, SetLike.GradedOne.one_mem⟩ (Submonoid.one_mem _)
      rw [map_one, mul_one] at hl
      have hr := away_lift_val_mk (𝒜X k) (monoX k (vert (σIdx i))) (topSlice k)
        (topSlice_vert_isUnit k i) 0
        ⟨AddMonoidAlgebra.single 0 c, AddMonoidAlgebra.single_mem_gradeBy _ 0 c⟩
        ⟨1, SetLike.GradedOne.one_mem⟩ (Submonoid.one_mem _)
      rw [map_one, mul_one] at hr
      refine hl.trans (Eq.trans ?_ hr.symm)
      have h1 : (yToTorus k) (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
        simp [yToTorus]
      have h2 : topSlice k (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c := by
        let fn : toricMonoid → k → Torus3 k := fun m a =>
          if m.1 3 = 2 * m.1 0 then AddMonoidAlgebra.single ![m.1 1, m.1 2, 0] a else 0
        have hts : topSlice k (AddMonoidAlgebra.single 0 c) =
            (Finsupp.single (0 : toricMonoid) c).sum fn := rfl
        have hz : (0 : toricMonoid).1 3 = 2 * (0 : toricMonoid).1 0 := rfl
        have hfn0 : fn 0 0 = 0 := by
          dsimp only [fn]; rw [if_pos hz]; exact AddMonoidAlgebra.single_zero _
        rw [hts, Finsupp.sum_single_index hfn0]; dsimp only [fn]; rw [if_pos hz]
        congr 1; ext b; fin_cases b <;> rfl
      exact h1.trans h2.symm
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]; dsimp only
        [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have hvs : vertAwayTo k (σIdx i) (MvPolynomial.X a) = HomogeneousLocalization.mk
          ⟨1, ⟨monoX k (vertStep (σIdx i) a),
              vertStep_deg (σIdx i) a ▸ monoX_mem k (vertStep (σIdx i) a)⟩,
            ⟨monoX k (vert (σIdx i)),
              vert_deg (σIdx i) ▸ monoX_mem k (vert (σIdx i))⟩, Submonoid.mem_powers _⟩ :=
        MvPolynomial.eval₂Hom_X' _ _ a
      rw [hvs]
      have hrhs : topAway k i (HomogeneousLocalization.mk
          ⟨1, ⟨monoX k (vertStep (σIdx i) a),
              vertStep_deg (σIdx i) a ▸ monoX_mem k (vertStep (σIdx i) a)⟩,
            ⟨monoX k (vert (σIdx i)),
              vert_deg (σIdx i) ▸ monoX_mem k (vert (σIdx i))⟩, Submonoid.mem_powers _⟩) =
          if (vertStep (σIdx i) a).1 3 = 2 * (vertStep (σIdx i) a).1 0 then
            AddMonoidAlgebra.single
              (![(vertStep (σIdx i) a).1 1 - (vert (σIdx i)).1 1,
                 (vertStep (σIdx i) a).1 2 - (vert (σIdx i)).1 2, 0]) 1
          else 0 := by
        have h1 := away_lift_val_mk (𝒜X k) (monoX k (vert (σIdx i))) (topSlice k)
          (topSlice_vert_isUnit k i) 1
          ⟨monoX k (vertStep (σIdx i) a), vertStep_deg (σIdx i) a ▸ monoX_mem k _⟩
          ⟨monoX k (vert (σIdx i)), vert_deg (σIdx i) ▸ monoX_mem k _⟩ (Submonoid.mem_powers _)
        apply (topSlice_vert_isUnit k i).mul_right_cancel
        refine h1.trans (Eq.symm ?_)
        have hts_m : topSlice k (monoX k (vertStep (σIdx i) a)) =
            if (vertStep (σIdx i) a).1 3 = 2 * (vertStep (σIdx i) a).1 0 then
              AddMonoidAlgebra.single
                (![(vertStep (σIdx i) a).1 1, (vertStep (σIdx i) a).1 2, 0]) 1
            else 0 := by
          change (Finsupp.single (vertStep (σIdx i) a) (1 : k)).sum (fun m c => if m.1 3 = 2 *
            m.1 0 then AddMonoidAlgebra.single (![m.1 1, m.1 2, 0] : Fin 3 →
              ℤ) c else (0 : Torus3 k)) = _
          rw [Finsupp.sum_single_index (by simp)]
        have hts_v : topSlice k (monoX k (vert (σIdx i))) =
            AddMonoidAlgebra.single (![(vert (σIdx i)).1 1, (vert (σIdx i)).1 2, 0]) 1 := by
          have hc : (vert (σIdx i)).1 3 = 2 * (vert (σIdx i)).1 0 := by
            fin_cases i <;> simp [σIdx, vert, mkM]
          change (Finsupp.single (vert (σIdx i)) (1 : k)).sum (fun m c => if m.1 3 = 2 *
            m.1 0 then AddMonoidAlgebra.single (![m.1 1, m.1 2, 0] : Fin 3 →
              ℤ) c else (0 : Torus3 k)) = _
          rw [Finsupp.sum_single_index (by simp)]; simp [hc]
        rw [hts_m, hts_v]
        split_ifs
        · rw [AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext b; fin_cases b <;> simp
        · rw [zero_mul]
      have hyx : ∀ b : Fin 2,
          yAwayTorus k i ((projAwayEquiv k 2 i).symm (MvPolynomial.X b)) =
            AddMonoidAlgebra.single (yCoord (i.succAbove b) - yCoord i) 1 := fun b => by
        have hpx : (projAwayEquiv k 2 i).symm (MvPolynomial.X b) = HomogeneousLocalization.mk
            ⟨1, ⟨MvPolynomial.X (i.succAbove b), X_mem_𝒜P1 k 2 _⟩,
              ⟨MvPolynomial.X i, X_mem_𝒜P1 k 2 i⟩, Submonoid.mem_powers _⟩ :=
          MvPolynomial.eval₂Hom_X' _ _ b
        rw [hpx]
        have h1 := away_lift_val_mk (𝒜P k 2) (MvPolynomial.X i) (yToTorus k)
          (yToTorus_X_isUnit k i) 1 ⟨MvPolynomial.X (i.succAbove b), X_mem_𝒜P1 k 2 _⟩
          ⟨MvPolynomial.X i, X_mem_𝒜P1 k 2 i⟩ (Submonoid.mem_powers _)
        apply (yToTorus_X_isUnit k i).mul_right_cancel
        refine h1.trans (Eq.symm ?_)
        have hx1 : (yToTorus k) (MvPolynomial.X i) = AddMonoidAlgebra.single (yCoord i) 1 := by
          simp [yToTorus]
        have hx2 : (yToTorus k) (MvPolynomial.X (i.succAbove b)) =
            AddMonoidAlgebra.single (yCoord (i.succAbove b)) 1 := by simp [yToTorus]
        rw [hx1, hx2, AddMonoidAlgebra.single_mul_single, one_mul, sub_add_cancel]
      rw [hrhs]
      have hσ0 : σPoly k (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [σPoly]
      have hσ1 : σPoly k (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [σPoly]
      have hσ2 : σPoly k (MvPolynomial.X 2) = 0 := by simp [σPoly]
      fin_cases a
      · change yAwayTorus k i ((projAwayEquiv k 2 i).symm (σPoly k (MvPolynomial.X 0))) = _
        rw [hσ0, hyx 0]
        fin_cases i <;>
          (dsimp only [σIdx, Fin.succAbove, vertStep, vert, mkM, edge, yCoord];
           simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val];
           congr 1; ext b; fin_cases b <;> simp)
      · change yAwayTorus k i ((projAwayEquiv k 2 i).symm (σPoly k (MvPolynomial.X 1))) = _
        rw [hσ1, hyx 1]
        fin_cases i <;>
          (dsimp only [σIdx, Fin.succAbove, vertStep, vert, mkM, edge, yCoord];
           simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val];
           congr 1; ext b; fin_cases b <;> simp)
      · change yAwayTorus k i ((projAwayEquiv k 2 i).symm (σPoly k (MvPolynomial.X 2))) = _
        rw [hσ2, map_zero, map_zero]
        fin_cases i <;> simp [σIdx, vertStep, vert, mkM, edge]
  refine RingHom.ext (fun z => ?_)
  have hz : yAwayTorus k i
      ((projAwayEquiv k 2 i).symm (σPoly k (vertAwayEquiv k (σIdx i) z))) =
      topAway k i ((vertAwayEquiv k (σIdx i)).symm (vertAwayEquiv k (σIdx i) z)) :=
    RingHom.congr_fun hpoly (vertAwayEquiv k (σIdx i) z)
  have hsym : (vertAwayEquiv k (σIdx i)).symm (vertAwayEquiv k (σIdx i) z) = z :=
    (vertAwayEquiv k (σIdx i)).symm_apply_apply z
  exact hz.trans (congr_arg (topAway k i) hsym)

private lemma σChart_in_UX (i j : Fin 3) (y : schY k) (hyi : y ∈ UY k 2 i) (hyj : y ∈ UY k 2 j) :
    σChart k i ⟨y, hyi⟩ ∈ UX k (σIdx j) := by
  by_cases hij : j = i
  · subst hij; exact ((UXIso k (σIdx j)).inv _).2
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hij
    let q : PrimeSpectrum (MvPolynomial (Fin 2) k) := (UYIso k 2 i).hom ⟨y, hyi⟩
    have hxb : MvPolynomial.X b ∉ q.asIdeal := fun hm =>
      hyj ((proj_chart_X_mem_iff k i y hyi b).mpr hm)
    let x := σChart k i ⟨y, hyi⟩
    have hxi : x ∈ UX k (σIdx i) := ((UXIso k (σIdx i)).inv _).2
    have hP : (UXIso k (σIdx i)).hom ⟨x, hxi⟩ =
        PrimeSpectrum.comap (σPoly k).toRingHom q := by
      change ((UXIso k (σIdx i)).inv ≫ (UXIso k (σIdx i)).hom) _ = _
      rw [Iso.inv_hom_id]; rfl
    intro hmem
    change monoX k (vert (σIdx (i.succAbove b))) ∈ x.asHomogeneousIdeal.toIdeal at hmem
    rw [chart_monoX_mem_iff k (σIdx i) x hxi (vert (σIdx (i.succAbove b))),
      hP, (@monomial_mem_prime_iff _ _ _ _
        (PrimeSpectrum.comap (σPoly k).toRingHom q).isPrime _)] at hmem
    obtain ⟨a, ha, hxa⟩ := hmem
    change σPoly k (MvPolynomial.X a) ∈ q.asIdeal at hxa
    rw [vert_deg, Nat.cast_one, one_smul] at ha
    fin_cases i <;> fin_cases b <;> fin_cases a <;>
      simp [σIdx, invEdge, mTail, vert, mkM, Fin.succAbove] at ha
    all_goals simp [σPoly] at hxa; exact hxb hxa

private lemma σChart_glue (i j : Fin 3) :
    ((schY k).homOfLE (inf_le_left : UY k 2 i ⊓ UY k 2 j ≤ UY k 2 i)) ≫ σChart k i =
      ((schY k).homOfLE (inf_le_right : UY k 2 i ⊓ UY k 2 j ≤ UY k 2 j)) ≫ σChart k j := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  let g₁ : MvPolynomial (Fin 3) k := MvPolynomial.X i
  let g₂ : MvPolynomial (Fin 3) k := MvPolynomial.X j
  have hg₁ := X_mem_𝒜P1 k 2 i
  have hg₂ := X_mem_𝒜P1 k 2 j
  have hg12 : g₁ * g₂ ∈ 𝒜P k 2 2 := SetLike.mul_mem_graded hg₁ hg₂
  have hinfY : UY k 2 i ⊓ UY k 2 j = Proj.basicOpen (𝒜P k 2) (g₁ * g₂) :=
    (Proj.basicOpen_mul (𝒜P k 2) g₁ g₂).symm
  let iY : (Proj.basicOpen (𝒜P k 2) (g₁ * g₂) : Scheme.{u}) ≅
      ((UY k 2 i ⊓ UY k 2 j : (schY k).Opens) : Scheme.{u}) :=
    eqToIso (congr_arg Scheme.Opens.toScheme hinfY.symm)
  let eY12 := Proj.basicOpenIsoSpec (𝒜P k 2) (g₁ * g₂) hg12 (by omega)
  rw [← cancel_epi iY.hom, ← cancel_epi eY12.inv]
  let r := σIdx i
  let s := σIdx j
  have hvr : monoX k (vert r) ∈ 𝒜X k 1 := vert_deg r ▸ monoX_mem k (vert r)
  have hvs : monoX k (vert s) ∈ 𝒜X k 1 := vert_deg s ▸ monoX_mem k (vert s)
  have hvrs : monoX k (vert r) * monoX k (vert s) ∈ 𝒜X k 2 := SetLike.mul_mem_graded hvr hvs
  have hinfX : UX k r ⊓ UX k s =
      Proj.basicOpen (𝒜X k) (monoX k (vert r) * monoX k (vert s)) :=
    (Proj.basicOpen_mul (𝒜X k) _ _).symm
  let WX : (schX k).Opens := Proj.basicOpen (𝒜X k) (monoX k (vert r) * monoX k (vert s))
  let eWX := Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert r) * monoX k (vert s)) hvrs (by omega)
  let lhs := eY12.inv ≫ iY.hom ≫ (schY k).homOfLE inf_le_left ≫ σChart k i
  let rhs := eY12.inv ≫ iY.hom ≫ (schY k).homOfLE inf_le_right ≫ σChart k j
  change lhs = rhs
  have hrange : ∀ t, lhs t ∈ WX ∧ rhs t ∈ WX := fun t => by
    let z := iY.hom (eY12.inv t)
    have hl : lhs t = σChart k i ⟨z.1, z.2.1⟩ := by
      have h1 : (iY.hom ≫ (schY k).homOfLE inf_le_left) (eY12.inv t) = ⟨z.1, z.2.1⟩ := by
        apply Subtype.ext
        change (iY.hom ≫ (schY k).homOfLE inf_le_left ≫ (UY k 2 i).ι) (eY12.inv t) = z.1
        rw [Scheme.homOfLE_ι]; rfl
      change σChart k i ((iY.hom ≫ (schY k).homOfLE inf_le_left) (eY12.inv t)) = _; rw [h1]
    have hr : rhs t = σChart k j ⟨z.1, z.2.2⟩ := by
      have h1 : (iY.hom ≫ (schY k).homOfLE inf_le_right) (eY12.inv t) = ⟨z.1, z.2.2⟩ := by
        apply Subtype.ext
        change (iY.hom ≫ (schY k).homOfLE inf_le_right ≫ (UY k 2 j).ι) (eY12.inv t) = z.1
        rw [Scheme.homOfLE_ι]; rfl
      change σChart k j ((iY.hom ≫ (schY k).homOfLE inf_le_right) (eY12.inv t)) = _; rw [h1]
    dsimp only [WX]; rw [← hinfX, hl, hr]
    exact ⟨⟨((UXIso k r).inv _).2, σChart_in_UX k i j z.1 z.2.1 z.2.2⟩,
      ⟨σChart_in_UX k j i z.1 z.2.2 z.2.1, ((UXIso k s).inv _).2⟩⟩
  let WX' : (schX k).Opens := WX
  let eWX' : (WX' : Scheme.{u}) ≅ _ := eWX
  let α₁' := IsOpenImmersion.lift WX'.ι lhs
    (by rintro _ ⟨t, rfl⟩; exact ⟨⟨lhs t, (hrange t).1⟩, rfl⟩)
  let α₂' := IsOpenImmersion.lift WX'.ι rhs
    (by rintro _ ⟨t, rfl⟩; exact ⟨⟨rhs t, (hrange t).2⟩, rfl⟩)
  have hα₁' : α₁' ≫ WX'.ι = lhs := IsOpenImmersion.lift_fac _ _ _
  have hα₂' : α₂' ≫ WX'.ι = rhs := IsOpenImmersion.lift_fac _ _ _
  let α₁ := α₁' ≫ eWX'.hom
  let α₂ := α₂' ≫ eWX'.hom
  have hα₁ : α₁ ≫ (eWX'.inv ≫ WX'.ι) = lhs := by
    dsimp only [α₁]; rw [Category.assoc, eWX'.hom_inv_id_assoc, hα₁']
  have hα₂ : α₂ ≫ (eWX'.inv ≫ WX'.ι) = rhs := by
    dsimp only [α₂]; rw [Category.assoc, eWX'.hom_inv_id_assoc, hα₂']
  rw [← hα₁, ← hα₂]; congr 1
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective α₁; rw [← hφ₁] at hα₁ ⊢
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective α₂; rw [← hφ₂] at hα₂ ⊢
  congr 1
  have huY : IsUnit (yToTorus k (g₁ * g₂)) := by
    rw [map_mul]; exact (yToTorus_X_isUnit k i).mul (yToTorus_X_isUnit k j)
  let spτ := Spec.map (CommRingCat.ofHom (yAwayTorusMul k (g₁ * g₂) huY))
  have hside : ∀ (i' j' : Fin 3) (g' : MvPolynomial (Fin 3) k) (hg' : g' ∈ 𝒜P k 2 2)
      (hge : g' = MvPolynomial.X i' * MvPolynomial.X j') (hu' : IsUnit (yToTorus k g'))
      (sub : Proj.basicOpen (𝒜P k 2) g' ≤ UY k 2 i'),
      Spec.map (CommRingCat.ofHom (yAwayTorusMul k g' hu')) ≫
        (Proj.basicOpenIsoSpec (𝒜P k 2) g' hg' (by omega)).inv ≫
        (Proj (𝒜P k 2)).homOfLE sub ≫ σChart k i' =
      Spec.map (CommRingCat.ofHom (topAway k i')) ≫
        (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert (σIdx i')))
          (vert_deg _ ▸ monoX_mem k (vert (σIdx i'))) Nat.one_pos).inv ≫
        (UX k (σIdx i')).ι := by
    intro i' j' g' hg' hge hu' sub
    subst hge
    have ⟨hcomp, haway⟩ := proj_awayMap_comm (𝒜P k 2) Nat.one_pos Nat.one_pos
      (MvPolynomial.X i') (MvPolynomial.X j') (X_mem_𝒜P1 k 2 i') (X_mem_𝒜P1 k 2 j')
      (yToTorus k) (yToTorus_X_isUnit k i') hu'
    let ψ := HomogeneousLocalization.awayMap (𝒜P k 2)
      (f := MvPolynomial.X i') (X_mem_𝒜P1 k 2 j')
      (x := MvPolynomial.X i' * MvPolynomial.X j') rfl
    have hfac : (Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫
          (Proj (𝒜P k 2)).homOfLE sub =
        Spec.map (CommRingCat.ofHom ψ) ≫
          (Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i')
            (X_mem_𝒜P1 k 2 i') Nat.one_pos).inv := by
      apply (cancel_mono (UY k 2 i').ι).mp
      have hl1 : ((Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫
            (Proj (𝒜P k 2)).homOfLE sub) ≫ (UY k 2 i').ι =
          (Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫
            (Proj.basicOpen (𝒜P k 2) (MvPolynomial.X i' * MvPolynomial.X j')).ι :=
        (Category.assoc _ _ _).trans
          ((Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫=
            (Proj (𝒜P k 2)).homOfLE_ι sub)
      exact hl1.trans (haway.symm.trans (Category.assoc _ _ _).symm)
    have hassoc : (Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫
          (Proj (𝒜P k 2)).homOfLE sub ≫ σChart k i' =
        ((Proj.basicOpenIsoSpec (𝒜P k 2) _ hg' (by omega)).inv ≫
          (Proj (𝒜P k 2)).homOfLE sub) ≫ σChart k i' := (Category.assoc _ _ _).symm
    rw [hassoc, hfac]
    let bYi := Proj.basicOpenIsoSpec (𝒜P k 2) (MvPolynomial.X i') (X_mem_𝒜P1 k 2 i') Nat.one_pos
    let bXi := Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert (σIdx i')))
      (vert_deg _ ▸ monoX_mem k (vert (σIdx i'))) Nat.one_pos
    have hsc_eq : bYi.inv ≫ σChart k i' =
        Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 i').symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (σPoly k).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (vertAwayEquiv k (σIdx i')).toRingHom) ≫
          bXi.inv ≫ (UX k (σIdx i')).ι := by
      change bYi.inv ≫ (bYi.hom ≫
          Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 i').symm.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (σPoly k).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom (vertAwayEquiv k (σIdx i')).toRingHom) ≫ bXi.inv) ≫
          (UX k (σIdx i')).ι = _
      simp only [Category.assoc, bYi.inv_hom_id_assoc]; rfl
    have hst : (Spec.map (CommRingCat.ofHom ψ) ≫ bYi.inv) ≫ σChart k i' =
        Spec.map (CommRingCat.ofHom ψ) ≫
          Spec.map (CommRingCat.ofHom (projAwayEquiv k 2 i').symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (σPoly k).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (vertAwayEquiv k (σIdx i')).toRingHom) ≫
          bXi.inv ≫ (UX k (σIdx i')).ι :=
      (Category.assoc _ _ _).trans (Spec.map (CommRingCat.ofHom ψ) ≫= hsc_eq)
    refine (Spec.map _ ≫= hst).trans ?_
    rw [← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _), ← Spec.map_comp]
    congr 2; apply CommRingCat.hom_ext
    change (yAwayTorusMul k _ hu').comp (ψ.comp ((projAwayEquiv k 2 i').symm.toRingHom.comp
      ((σPoly k).toRingHom.comp (vertAwayEquiv k (σIdx i')).toRingHom))) = _
    refine RingHom.ext (fun z => ?_)
    exact (RingHom.congr_fun hcomp _).trans (RingHom.congr_fun (yAwayTorus_σPoly k i') z)
  have hXside : ∀ (i' j' : Fin 3) (gX : SX k) (hgX : gX ∈ 𝒜X k 2)
      (hge : gX = monoX k (vert (σIdx i')) * monoX k (vert (σIdx j')))
      (huX : IsUnit (topSlice k gX)),
      Spec.map (CommRingCat.ofHom (topAway k i')) ≫
        (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert (σIdx i')))
          (vert_deg _ ▸ monoX_mem k (vert (σIdx i'))) Nat.one_pos).inv ≫
        (UX k (σIdx i')).ι =
      Spec.map (CommRingCat.ofHom (topAwayMul k gX huX)) ≫
        (Proj.basicOpenIsoSpec (𝒜X k) gX hgX (by omega)).inv ≫
        (Proj.basicOpen (𝒜X k) gX).ι := by
    intro i' j' gX hgX hge huX
    subst hge
    have ⟨hcomp, haway⟩ := proj_awayMap_comm (𝒜X k) Nat.one_pos Nat.one_pos
      (monoX k (vert (σIdx i'))) (monoX k (vert (σIdx j')))
      (vert_deg _ ▸ monoX_mem k _) (vert_deg _ ▸ monoX_mem k _)
      (topSlice k) (topSlice_vert_isUnit k i') huX
    rw [← haway, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congr_arg (fun f => Spec.map (CommRingCat.ofHom f) ≫ _) hcomp.symm
  have hsp_eq : spτ ≫ Spec.map φ₁ = spτ ≫ Spec.map φ₂ := by
    suffices h : ((spτ ≫ Spec.map φ₁) ≫ eWX'.inv) ≫ WX'.ι =
        ((spτ ≫ Spec.map φ₂) ≫ eWX'.inv) ≫ WX'.ι from
      (cancel_mono eWX'.inv).mp ((cancel_mono WX'.ι).mp h)
    have he1 : ((spτ ≫ Spec.map φ₁) ≫ eWX'.inv) ≫ WX'.ι = spτ ≫ lhs := by
      simp only [Category.assoc]; exact spτ ≫= hα₁
    have he2 : ((spτ ≫ Spec.map φ₂) ≫ eWX'.inv) ≫ WX'.ι = spτ ≫ rhs := by
      simp only [Category.assoc]; exact spτ ≫= hα₂
    rw [he1, he2]
    have hsub1 : Proj.basicOpen (𝒜P k 2) (g₁ * g₂) ≤ UY k 2 i := hinfY ▸ inf_le_left
    have hsub2 : Proj.basicOpen (𝒜P k 2) (g₁ * g₂) ≤ UY k 2 j := hinfY ▸ inf_le_right
    have hi1 : iY.hom ≫ (schY k).homOfLE inf_le_left = (Proj (𝒜P k 2)).homOfLE hsub1 := by
      apply (cancel_mono (UY k 2 i).ι).mp
      refine ((Category.assoc _ _ _).trans (iY.hom ≫= (schY k).homOfLE_ι _)).trans ?_
      refine Eq.trans ?_ ((Proj (𝒜P k 2)).homOfLE_ι hsub1).symm
      have hcoe : ∀ (U V : (schY k).Opens) (h : U = V),
          (eqToIso (show (U : Scheme.{u}) = (V : Scheme.{u}) from h ▸ rfl)).hom ≫ V.ι = U.ι := by
        rintro U _ rfl; exact Category.id_comp _
      exact hcoe _ _ hinfY.symm
    have hi2 : iY.hom ≫ (schY k).homOfLE inf_le_right = (Proj (𝒜P k 2)).homOfLE hsub2 := by
      apply (cancel_mono (UY k 2 j).ι).mp
      refine ((Category.assoc _ _ _).trans (iY.hom ≫= (schY k).homOfLE_ι _)).trans ?_
      refine Eq.trans ?_ ((Proj (𝒜P k 2)).homOfLE_ι hsub2).symm
      have hcoe : ∀ (U V : (schY k).Opens) (h : U = V),
          (eqToIso (show (U : Scheme.{u}) = (V : Scheme.{u}) from h ▸ rfl)).hom ≫ V.ι = U.ι := by
        rintro U _ rfl; exact Category.id_comp _
      exact hcoe _ _ hinfY.symm
    have hl_eq : spτ ≫ lhs = Spec.map (CommRingCat.ofHom (topAway k i)) ≫
        (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert (σIdx i)))
          (vert_deg _ ▸ monoX_mem k (vert (σIdx i))) Nat.one_pos).inv ≫
        (UX k (σIdx i)).ι := by
      simp only [lhs]; rw [← Category.assoc iY.hom, hi1]
      exact hside i j (g₁ * g₂) hg12 rfl huY hsub1
    have hr_eq : spτ ≫ rhs = Spec.map (CommRingCat.ofHom (topAway k j)) ≫
        (Proj.basicOpenIsoSpec (𝒜X k) (monoX k (vert (σIdx j)))
          (vert_deg _ ▸ monoX_mem k (vert (σIdx j))) Nat.one_pos).inv ≫
        (UX k (σIdx j)).ι := by
      simp only [rhs]; rw [← Category.assoc iY.hom, hi2]
      exact hside j i (g₁ * g₂) hg12 (mul_comm g₁ g₂) huY hsub2
    have huX : IsUnit (topSlice k (monoX k (vert r) * monoX k (vert s))) := by
      rw [map_mul]; exact (topSlice_vert_isUnit k i).mul (topSlice_vert_isUnit k j)
    rw [hl_eq, hr_eq, hXside i j _ hvrs rfl huX, hXside j i _ hvrs (mul_comm _ _) huX]
  rw [← Spec.map_comp, ← Spec.map_comp] at hsp_eq
  have hring := Spec.map_injective hsp_eq
  apply CommRingCat.hom_ext; refine RingHom.ext (fun w => ?_)
  exact yAwayTorusMul_injective k (g₁ * g₂) huY (ConcreteCategory.congr_hom hring w)

private noncomputable def σCov : (schY k).OpenCover where
  I₀ := Fin 3
  X i := UY k 2 i
  f i := (UY k 2 i).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun y => ⟨(UY_cover k 2 y).choose, ⟨y, (UY_cover k 2 y).choose_spec⟩, rfl⟩,
      fun _ => inferInstance⟩

private noncomputable def σMor : schY k ⟶ schX k :=
  (σCov k).glueMorphisms (σChart k) (by
    intro i j
    let p1 : pullback (UY k 2 i).ι (UY k 2 j).ι ⟶ ((UY k 2 i ⊓ UY k 2 j : (schY k).Opens) :
      Scheme.{u}) :=
      IsOpenImmersion.lift ((UY k 2 i ⊓ UY k 2 j : (schY k).Opens)).ι
        (pullback.fst (UY k 2 i).ι (UY k 2 j).ι ≫ (UY k 2 i).ι) (by
          rintro _ ⟨z, rfl⟩
          have hi := (pullback.fst (UY k 2 i).ι (UY k 2 j).ι z).2
          have hcond : (pullback.fst (UY k 2 i).ι (UY k 2 j).ι ≫ (UY k 2 i).ι) z =
              (pullback.snd (UY k 2 i).ι (UY k 2 j).ι ≫ (UY k 2 j).ι) z := by
            rw [pullback.condition]
          have hj : (pullback.fst (UY k 2 i).ι (UY k 2 j).ι z).1 ∈ UY k 2 j := by
            change (pullback.fst (UY k 2 i).ι (UY k 2 j).ι ≫ (UY k 2 i).ι) z ∈ UY k 2 j
            rw [hcond]; exact (pullback.snd (UY k 2 i).ι (UY k 2 j).ι z).2
          exact ⟨⟨_, hi, hj⟩, rfl⟩)
    have hp1l : p1 ≫ (schY k).homOfLE inf_le_left = pullback.fst _ _ := by
      rw [← cancel_mono (UY k 2 i).ι, Category.assoc, Scheme.homOfLE_ι]; exact
        IsOpenImmersion.lift_fac _ _ _
    have hp1r : p1 ≫ (schY k).homOfLE inf_le_right = pullback.snd _ _ := by
      rw [← cancel_mono (UY k 2 j).ι, Category.assoc, Scheme.homOfLE_ι]; exact
        (IsOpenImmersion.lift_fac _ _ _).trans pullback.condition
    change pullback.fst (UY k 2 i).ι (UY k 2 j).ι ≫ σChart k i =
      pullback.snd (UY k 2 i).ι (UY k 2 j).ι ≫ σChart k j
    rw [← hp1l, ← hp1r, Category.assoc, Category.assoc, σChart_glue k i j])

private lemma σMor_comp_fMor : σMor k ≫ fMor k = 𝟙 (schY k) := by
  have hstep : ∀ i : Fin 3, ((UY k 2 i).ι ≫ σMor k) ≫ fMor k = (UY k 2 i).ι := fun i => by
    have hσi : (UY k 2 i).ι ≫ σMor k = σChart k i :=
      Scheme.Cover.ι_glueMorphisms (σCov k) _ _ i
    rw [hσi]
    simp only [σChart, Category.assoc, UX_ι_fMor, fChart, Iso.inv_hom_id_assoc]
    have hfi : fIdx (σIdx i) = i := by fin_cases i <;> rfl
    rw [hfi, ← Category.assoc (Spec.map _), ← Spec.map_comp]
    have hid : CommRingCat.ofHom (fPoly k (σIdx i)).toRingHom ≫
        CommRingCat.ofHom (σPoly k).toRingHom = 𝟙 _ := by
      apply CommRingCat.hom_ext
      exact RingHom.ext (fun p => AlgHom.congr_fun (σPoly_comp_fPoly k i) p)
    rw [hid, Spec.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  exact (σCov k).hom_ext _ _ (fun i => by
    rw [Category.comp_id, ← Category.assoc]; exact hstep i)

private lemma fMor_surjective : Function.Surjective (fMor k) := fun y =>
  ⟨σMor k y, by rw [← Scheme.Hom.comp_apply, σMor_comp_fMor]; rfl⟩

/-! ### Section 5: Exceptional divisor `E`, curve `L`, connected fibers, and uniqueness -/

private noncomputable def πE_ring : SX k →+* MvPolynomial (Fin 3) k :=
  { toFun := fun a => a.coeff.sum (fun m c =>
      if m.1 1 + m.1 2 + m.1 3 = m.1 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (m.1 1).toNat *
          MvPolynomial.X 1 ^ (m.1 2).toNat * MvPolynomial.X 2 ^ (m.1 3).toNat
      else 0)
    map_zero' := Finsupp.sum_zero_index
    map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by split_ifs <;> simp [map_add]; ring)
    map_one' := by
      change (Finsupp.single (0 : toricMonoid) (1 : k)).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]; simp
    map_mul' := fun a b => by
      classical
      have hmc : (a * b).coeff = a.coeff.sum (fun m₁ c₁ =>
          b.coeff.sum (fun m₂ c₂ => Finsupp.single (m₁ + m₂) (c₁ * c₂))) := by
        rw [AddMonoidAlgebra.mul_def]
        change AddMonoidAlgebra.coeffAddEquiv _ = _
        rw [map_finsuppSum]
        exact Finsupp.sum_congr (fun _ _ => map_finsuppSum AddMonoidAlgebra.coeffAddEquiv _ _)
      change (a * b).coeff.sum _ = _
      rw [hmc, Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [map_add]; ring),
        Finsupp.sum_mul]
      refine Finsupp.sum_congr (fun m₁ _ => ?_)
      rw [Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [map_add]; ring), Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun m₂ _ => ?_)
      rw [Finsupp.sum_single_index (by simp)]
      have h1 := m₁.2; have h2 := m₂.2
      have hiff : (m₁ + m₂).1 1 + (m₁ + m₂).1 2 + (m₁ + m₂).1 3 = (m₁ + m₂).1 0 ↔
          m₁.1 1 + m₁.1 2 + m₁.1 3 = m₁.1 0 ∧ m₂.1 1 + m₂.1 2 + m₂.1 3 = m₂.1 0 := by
        rcases h1 with ⟨_, _, _, _, _, _, _⟩; rcases h2 with ⟨_, _, _, _, _, _, _⟩
        change (m₁.1 1 + m₂.1 1) + (m₁.1 2 + m₂.1 2) + (m₁.1 3 + m₂.1 3) = m₁.1 0 + m₂.1 0 ↔ _
        omega
      by_cases e1 : m₁.1 1 + m₁.1 2 + m₁.1 3 = m₁.1 0 <;>
        by_cases e2 : m₂.1 1 + m₂.1 2 + m₂.1 3 = m₂.1 0
      · simp only [e1, e2, hiff.mpr ⟨e1, e2⟩, ↓reduceIte, map_mul]
        have t1 : ((m₁ + m₂).1 1).toNat = (m₁.1 1).toNat + (m₂.1 1).toNat :=
          Int.toNat_add h1.2.1 h2.2.1
        have t2 : ((m₁ + m₂).1 2).toNat = (m₁.1 2).toNat + (m₂.1 2).toNat :=
          Int.toNat_add h1.2.2.1 h2.2.2.1
        have t3 : ((m₁ + m₂).1 3).toNat = (m₁.1 3).toNat + (m₂.1 3).toNat :=
          Int.toNat_add h1.2.2.2.1 h2.2.2.2.1
        rw [t1, t2, t3, pow_add, pow_add, pow_add]; ring
      · rw [if_neg (fun h => e2 (hiff.mp h).2), if_neg e2, mul_zero]
      · rw [if_neg (fun h => e1 (hiff.mp h).1), if_neg e1, zero_mul]
      · rw [if_neg (fun h => e1 (hiff.mp h).1), if_neg e1, zero_mul] }

private lemma πE_ring_apply (a : SX k) :
    πE_ring k a = a.coeff.sum (fun m c =>
      if m.1 1 + m.1 2 + m.1 3 = m.1 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (m.1 1).toNat *
          MvPolynomial.X 1 ^ (m.1 2).toNat * MvPolynomial.X 2 ^ (m.1 3).toNat
      else 0) := rfl

private lemma πE_ring_single (m : toricMonoid) (c : k) :
    πE_ring k (AddMonoidAlgebra.single m c) =
      if m.1 1 + m.1 2 + m.1 3 = m.1 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (m.1 1).toNat *
          MvPolynomial.X 1 ^ (m.1 2).toNat * MvPolynomial.X 2 ^ (m.1 3).toNat
      else 0 := by
  rw [πE_ring_apply]
  exact @Finsupp.sum_single_index _ _ _ _ _ m c _ (by split_ifs <;> simp)

private noncomputable def πE : 𝒜X k →+*ᵍ 𝒜P k 2 where
  toRingHom := πE_ring k
  map_mem := by
    intro d a ha
    have hdeg := (mem_𝒜X_iff k d a).mp ha
    rw [πE_ring_apply, Finsupp.sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    split_ifs with he
    · have hdm : m.1 0 = d := by have := degM_coe m; rw [hdeg m hm] at this; omega
      rcases m.2 with ⟨_, _, _, _, _, _, _⟩
      have hsum : 0 + 1 * (m.1 1).toNat + 1 * (m.1 2).toNat + 1 * (m.1 3).toNat = d := by omega
      exact hsum ▸ (((MvPolynomial.isHomogeneous_C _ (a.coeff m)).mul
        ((MvPolynomial.isHomogeneous_X k 0).pow _)).mul
        ((MvPolynomial.isHomogeneous_X k 1).pow _)).mul
        ((MvPolynomial.isHomogeneous_X k 2).pow _)
    · exact Submodule.zero_mem _

private lemma πE_surjective : Function.Surjective (πE k) := by
  intro p
  let toM : (Fin 3 →₀ ℕ) → toricMonoid := fun s =>
    mkM (s 0 + s 1 + s 2 : ℕ) (s 0) (s 1) (s 2) (by omega)
  refine ⟨∑ s ∈ p.support, AddMonoidAlgebra.single (toM s) (p.coeff s), ?_⟩
  change πE_ring k _ = p
  rw [map_sum]; conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [πE_ring_single]
  have he : (toM s).1 1 + (toM s).1 2 + (toM s).1 3 = (toM s).1 0 := by simp [toM, mkM]
  rw [if_pos he]
  simp only [toM, mkM, Matrix.cons_val_one, Matrix.cons_val, Int.toNat_natCast]
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]; ring

private noncomputable def ιE : ProjectiveSpace k 2 ⟶ schX k :=
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  Proj.map (πE k) (isClosedImmersion_projMap_of_surjective (𝒜X k) (𝒜P k 2) (πE k)
    (πE_surjective k) (fun r => monoX k (vert r))
    (fun r => vert_deg r ▸ monoX_mem k (vert r)) (UX_cover k)).choose

private lemma ιE_isClosedImmersion : IsClosedImmersion (ιE k) :=
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  (isClosedImmersion_projMap_of_surjective (𝒜X k) (𝒜P k 2) (πE k)
    (πE_surjective k) (fun r => monoX k (vert r))
    (fun r => vert_deg r ▸ monoX_mem k (vert r)) (UX_cover k)).choose_spec

private noncomputable def excE : Set (schX k) := Set.range (ιE k)

private lemma isHomogeneous_map_surj {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hsurj : Function.Surjective φ)
    (I : HomogeneousIdeal 𝒜) : (Ideal.map φ.toRingHom I.toIdeal).IsHomogeneous ℬ := by
  classical
  intro d b hb
  rw [Ideal.mem_map_iff_of_surjective φ.toRingHom hsurj] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have hdec : (DirectSum.decompose ℬ (φ a) d : B) = φ (DirectSum.decompose 𝒜 a d : A) := by
    let da := DirectSum.decompose 𝒜 a
    have hsum : φ a = ∑ j ∈ da.support, φ (da j : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
      exact map_sum φ.toRingHom (fun j => (da j : A)) da.support
    have h1 : (DirectSum.decompose ℬ (∑ j ∈ da.support, φ (da j : A)) d : B) =
        ∑ j ∈ da.support, (DirectSum.decompose ℬ (φ (da j : A)) d : B) := by
      change ((DirectSum.decomposeAddEquiv ℬ) _ d : B) = _
      rw [map_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
    rw [hsum, h1]
    by_cases hd : d ∈ da.support
    · rw [Finset.sum_eq_single d]
      · exact DirectSum.decompose_of_mem_same ℬ (φ.map_mem (SetLike.coe_mem _))
      · intro j _ hjd; exact DirectSum.decompose_of_mem_ne ℬ (φ.map_mem (SetLike.coe_mem _)) hjd
      · intro hn; exact False.elim (hn hd)
    · rw [Finset.sum_eq_zero]
      · have h0 : da d = 0 := DFinsupp.notMem_support_iff.mp hd
        change 0 = φ (da d : A); simp [h0]
      · intro j hj; exact DirectSum.decompose_of_mem_ne ℬ (φ.map_mem (SetLike.coe_mem _))
          (fun h => hd (h ▸ hj))
  change (DirectSum.decompose ℬ (φ a) d : B) ∈ _
  rw [hdec]
  exact Ideal.mem_map_of_mem φ.toRingHom (I.isHomogeneous d ha)

private lemma excE_mem_iff (x : schX k) :
    x ∈ excE k ↔ ∀ m : toricMonoid, m.1 0 < m.1 1 + m.1 2 + m.1 3 →
      monoX k m ∈ x.asHomogeneousIdeal.toIdeal := by
  let _ : GradedRing (𝒜P k 2) := MvPolynomial.gradedAlgebra
  constructor
  · rintro ⟨z, rfl⟩ m hm
    change πE_ring k (monoX k m) ∈ z.asHomogeneousIdeal.toIdeal
    have h0 : πE_ring k (monoX k m) = 0 := by
      change πE_ring k (AddMonoidAlgebra.single m 1) = 0
      rw [πE_ring_single, if_neg (ne_of_gt hm)]
    rw [h0]; exact z.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hker
    have hle : RingHom.ker (πE_ring k) ≤ x.asHomogeneousIdeal.toIdeal := by
      intro a ha
      have hsum : a = ∑ m ∈ a.coeff.support, a.coeff m • monoX k m := sx_eq_sum_smul k a
      rw [hsum]
      refine Submodule.sum_mem _ (fun m hm => ?_)
      have hge : m.1 0 ≤ m.1 1 + m.1 2 + m.1 3 := m.2.2.2.2.2.2.2
      by_cases heq : m.1 1 + m.1 2 + m.1 3 = m.1 0
      · exfalso
        let s : Fin 3 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm ![(m.1 1).toNat, (m.1 2).toNat, (m.1 3).toNat]
        have hcoeff0 : (πE_ring k a).coeff s = 0 := by rw [show πE_ring k a = 0 from ha]; simp
        have hmon_of : ∀ (m' : toricMonoid) (c : k),
            MvPolynomial.C c * MvPolynomial.X 0 ^ (m'.1 1).toNat *
              MvPolynomial.X 1 ^ (m'.1 2).toNat *
              (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ (m'.1 3).toNat =
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                ![(m'.1 1).toNat, (m'.1 2).toNat, (m'.1 3).toNat]) c := fun m' c => by
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_three]; simp; ring
        have hcalc : (πE_ring k a).coeff s = a.coeff m := by
          rw [πE_ring_apply, Finsupp.sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · simp [heq, hmon_of, s]
          · intro m' _ hne
            split_ifs with he'
            · rw [hmon_of, MvPolynomial.coeff_monomial, if_neg]
              intro hse; apply hne
              have e1 : (m'.1 1).toNat = (m.1 1).toNat := by
                simpa [s] using DFunLike.congr_fun hse 0
              have e2 : (m'.1 2).toNat = (m.1 2).toNat := by
                simpa [s] using DFunLike.congr_fun hse 1
              have e3 : (m'.1 3).toNat = (m.1 3).toNat := by
                simpa [s] using DFunLike.congr_fun hse 2
              rcases m.2 with ⟨_, _, _, _, _, _, _⟩; rcases m'.2 with ⟨_, _, _, _, _, _, _⟩
              have p0 : m'.1 0 = m.1 0 := by omega
              have p1 : m'.1 1 = m.1 1 := by omega
              have p2 : m'.1 2 = m.1 2 := by omega
              have p3 : m'.1 3 = m.1 3 := by omega
              apply Subtype.ext; ext j; fin_cases j
              · exact p0
              · exact p1
              · exact p2
              · exact p3
            · simp
          · intro hn; exact False.elim (hn hm)
        exact Finsupp.mem_support_iff.mp hm (hcalc.symm.trans hcoeff0)
      · rw [Algebra.smul_def]
        exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hker m (by omega))
    let J : Ideal (MvPolynomial (Fin 3) k) := Ideal.map (πE_ring k) x.asHomogeneousIdeal.toIdeal
    have hcomap : J.comap (πE_ring k) = x.asHomogeneousIdeal.toIdeal := by
      refine le_antisymm ?_ Ideal.le_comap_map
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective (πE_ring k) (πE_surjective k)] at ha
      obtain ⟨b, hb, hba⟩ := ha
      have hsub : a - b ∈ RingHom.ker (πE_ring k) := by
        rw [RingHom.mem_ker, map_sub, hba, sub_self]
      have h1 := x.asHomogeneousIdeal.toIdeal.add_mem hb (hle hsub)
      rwa [add_sub_cancel] at h1
    have hJp : J.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top (by rw [← hcomap, htop]; rfl), fun {p₁ p₂} hp => ?_⟩
      obtain ⟨a₁, rfl⟩ := πE_surjective k p₁
      obtain ⟨a₂, rfl⟩ := πE_surjective k p₂
      have h1 : a₁ * a₂ ∈ J.comap (πE_ring k) := by
        change πE_ring k (a₁ * a₂) ∈ J; rwa [map_mul]
      rw [hcomap] at h1
      exact (x.isPrime.mem_or_mem h1).imp
        (Ideal.mem_map_of_mem (πE_ring k)) (Ideal.mem_map_of_mem (πE_ring k))
    have hJhom : J.IsHomogeneous (𝒜P k 2) :=
      isHomogeneous_map_surj (𝒜X k) (𝒜P k 2) (πE k) (πE_surjective k) x.asHomogeneousIdeal
    have hJnot : ¬ HomogeneousIdeal.irrelevant (𝒜P k 2) ≤ ⟨J, hJhom⟩ := fun hirr => by
      obtain ⟨r, hr⟩ := UX_cover k x
      apply hr
      by_cases hvr : (vert r).1 0 < (vert r).1 1 + (vert r).1 2 + (vert r).1 3
      · exact hker (vert r) hvr
      · have heqr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp [vert, mkM] at hvr ⊢
        change monoX k (vert r) ∈ x.asHomogeneousIdeal.toIdeal
        rw [← hcomap]; change πE_ring k (monoX k (vert r)) ∈ J
        rcases heqr with rfl | rfl | rfl
        · have h1 : πE_ring k (monoX k (vert 0)) = MvPolynomial.X 0 := by
            change πE_ring k (AddMonoidAlgebra.single (vert 0) 1) = _
            rw [πE_ring_single]; simp [vert, mkM]
          rw [h1]; exact hirr (DirectSum.decompose_of_mem_ne (𝒜P k 2) (X_mem_𝒜P1 k 2 0)
            one_ne_zero)
        · have h1 : πE_ring k (monoX k (vert 1)) = MvPolynomial.X 1 := by
            change πE_ring k (AddMonoidAlgebra.single (vert 1) 1) = _
            rw [πE_ring_single]; simp [vert, mkM]
          rw [h1]; exact hirr (DirectSum.decompose_of_mem_ne (𝒜P k 2) (X_mem_𝒜P1 k 2 1)
            one_ne_zero)
        · have h1 : πE_ring k (monoX k (vert 2)) = MvPolynomial.X 2 := by
            change πE_ring k (AddMonoidAlgebra.single (vert 2) 1) = _
            rw [πE_ring_single]; simp [vert, mkM]
          rw [h1]; exact hirr (DirectSum.decompose_of_mem_ne (𝒜P k 2) (X_mem_𝒜P1 k 2 2)
            one_ne_zero)
    exact ⟨⟨⟨J, hJhom⟩, hJp, hJnot⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

private noncomputable def πL_ring : SX k →+* MvPolynomial (Fin 2) k :=
  { toFun := fun a => a.coeff.sum (fun m c =>
      if m.1 1 = 0 ∧ m.1 2 = 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (2 * m.1 0 - m.1 3).toNat *
          MvPolynomial.X 1 ^ (m.1 3 - m.1 0).toNat
      else 0)
    map_zero' := Finsupp.sum_zero_index
    map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => by split_ifs <;> simp [map_add]; ring)
    map_one' := by
      change (Finsupp.single (0 : toricMonoid) (1 : k)).sum _ = _
      rw [Finsupp.sum_single_index (by simp)]; simp
    map_mul' := fun a b => by
      classical
      have hmc : (a * b).coeff = a.coeff.sum (fun m₁ c₁ =>
          b.coeff.sum (fun m₂ c₂ => Finsupp.single (m₁ + m₂) (c₁ * c₂))) := by
        rw [AddMonoidAlgebra.mul_def]
        change AddMonoidAlgebra.coeffAddEquiv _ = _
        rw [map_finsuppSum]
        exact Finsupp.sum_congr (fun _ _ => map_finsuppSum AddMonoidAlgebra.coeffAddEquiv _ _)
      change (a * b).coeff.sum _ = _
      rw [hmc, Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [map_add]; ring),
        Finsupp.sum_mul]
      refine Finsupp.sum_congr (fun m₁ _ => ?_)
      rw [Finsupp.sum_sum_index (fun _ => by simp)
        (fun _ _ _ => by split_ifs <;> simp [map_add]; ring), Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun m₂ _ => ?_)
      rw [Finsupp.sum_single_index (by simp)]
      rcases m₁.2 with ⟨_, _, _, _, _, _, _⟩; rcases m₂.2 with ⟨_, _, _, _, _, _, _⟩
      have hiff : ((m₁ + m₂).1 1 = 0 ∧ (m₁ + m₂).1 2 = 0) ↔
          (m₁.1 1 = 0 ∧ m₁.1 2 = 0) ∧ (m₂.1 1 = 0 ∧ m₂.1 2 = 0) := by
        change (m₁.1 1 + m₂.1 1 = 0 ∧ m₁.1 2 + m₂.1 2 = 0) ↔ _; omega
      by_cases e1 : m₁.1 1 = 0 ∧ m₁.1 2 = 0 <;> by_cases e2 : m₂.1 1 = 0 ∧ m₂.1 2 = 0
      · have e12 := hiff.mpr ⟨e1, e2⟩
        simp only [e1, e2, e12, and_self, ↓reduceIte, map_mul]
        have t1 : (2 * (m₁ + m₂).1 0 - (m₁ + m₂).1 3).toNat =
            (2 * m₁.1 0 - m₁.1 3).toNat + (2 * m₂.1 0 - m₂.1 3).toNat := by
          change (2 * (m₁.1 0 + m₂.1 0) - (m₁.1 3 + m₂.1 3)).toNat = _
          rw [show 2 * (m₁.1 0 + m₂.1 0) - (m₁.1 3 + m₂.1 3) =
            (2 * m₁.1 0 - m₁.1 3) + (2 * m₂.1 0 - m₂.1 3) by omega]
          exact Int.toNat_add (by omega) (by omega)
        have t2 : ((m₁ + m₂).1 3 - (m₁ + m₂).1 0).toNat =
            (m₁.1 3 - m₁.1 0).toNat + (m₂.1 3 - m₂.1 0).toNat := by
          change ((m₁.1 3 + m₂.1 3) - (m₁.1 0 + m₂.1 0)).toNat = _
          rw [show (m₁.1 3 + m₂.1 3) - (m₁.1 0 + m₂.1 0) =
            (m₁.1 3 - m₁.1 0) + (m₂.1 3 - m₂.1 0) by omega]
          exact Int.toNat_add (by omega) (by omega)
        rw [t1, t2, pow_add, pow_add]; ring
      · rw [if_neg (fun h => e2 (hiff.mp h).2), if_neg e2, mul_zero]
      · rw [if_neg (fun h => e1 (hiff.mp h).1), if_neg e1, zero_mul]
      · rw [if_neg (fun h => e1 (hiff.mp h).1), if_neg e1, zero_mul] }

private lemma πL_ring_apply (a : SX k) :
    πL_ring k a = a.coeff.sum (fun m c =>
      if m.1 1 = 0 ∧ m.1 2 = 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (2 * m.1 0 - m.1 3).toNat *
          MvPolynomial.X 1 ^ (m.1 3 - m.1 0).toNat
      else 0) := rfl

private lemma πL_ring_single (m : toricMonoid) (c : k) :
    πL_ring k (AddMonoidAlgebra.single m c) =
      if m.1 1 = 0 ∧ m.1 2 = 0 then
        MvPolynomial.C c * MvPolynomial.X 0 ^ (2 * m.1 0 - m.1 3).toNat *
          MvPolynomial.X 1 ^ (m.1 3 - m.1 0).toNat
      else 0 := by
  rw [πL_ring_apply]
  exact @Finsupp.sum_single_index _ _ _ _ _ m c _ (by split_ifs <;> simp)

private noncomputable def πL : 𝒜X k →+*ᵍ 𝒜P k 1 where
  toRingHom := πL_ring k
  map_mem := by
    intro d a ha
    have hdeg := (mem_𝒜X_iff k d a).mp ha
    rw [πL_ring_apply, Finsupp.sum]
    refine Submodule.sum_mem _ (fun m hm => ?_)
    split_ifs with he
    · have hdm : m.1 0 = d := by have := degM_coe m; rw [hdeg m hm] at this; omega
      rcases m.2 with ⟨_, _, _, _, _, _, _⟩
      have hsum : 0 + 1 * (2 * m.1 0 - m.1 3).toNat + 1 * (m.1 3 - m.1 0).toNat = d := by omega
      exact hsum ▸ ((MvPolynomial.isHomogeneous_C _ (a.coeff m)).mul
        ((MvPolynomial.isHomogeneous_X k 0).pow _)).mul
        ((MvPolynomial.isHomogeneous_X k 1).pow _)
    · exact Submodule.zero_mem _

private lemma πL_surjective : Function.Surjective (πL k) := by
  intro p
  let toM : (Fin 2 →₀ ℕ) → toricMonoid := fun s =>
    mkM (s 0 + s 1 : ℕ) 0 0 (s 0 + 2 * s 1 : ℕ) (by omega)
  refine ⟨∑ s ∈ p.support, AddMonoidAlgebra.single (toM s) (p.coeff s), ?_⟩
  change πL_ring k _ = p
  rw [map_sum]; conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [πL_ring_single]
  have e1 : (2 * (toM s).1 0 - (toM s).1 3).toNat = s 0 := by simp [toM, mkM]; omega
  have e2 : ((toM s).1 3 - (toM s).1 0).toNat = s 1 := by simp [toM, mkM]; omega
  have he : (toM s).1 1 = 0 ∧ (toM s).1 2 = 0 := ⟨rfl, rfl⟩
  simp only [he, and_self, ↓reduceIte, e1, e2]
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two]; ring

private noncomputable def ιL : ProjectiveSpace k 1 ⟶ schX k :=
  let _ : GradedRing (𝒜P k 1) := MvPolynomial.gradedAlgebra
  Proj.map (πL k) (isClosedImmersion_projMap_of_surjective (𝒜X k) (𝒜P k 1) (πL k)
    (πL_surjective k) (fun r => monoX k (vert r))
    (fun r => vert_deg r ▸ monoX_mem k (vert r)) (UX_cover k)).choose

private lemma ιL_isClosedImmersion : IsClosedImmersion (ιL k) :=
  let _ : GradedRing (𝒜P k 1) := MvPolynomial.gradedAlgebra
  (isClosedImmersion_projMap_of_surjective (𝒜X k) (𝒜P k 1) (πL k)
    (πL_surjective k) (fun r => monoX k (vert r))
    (fun r => vert_deg r ▸ monoX_mem k (vert r)) (UX_cover k)).choose_spec

private noncomputable def curveL : Set (schX k) := Set.range (ιL k)

private lemma curveL_mem_iff (x : schX k) :
    x ∈ curveL k ↔ ∀ m : toricMonoid, (0 < m.1 1 ∨ 0 < m.1 2) →
      monoX k m ∈ x.asHomogeneousIdeal.toIdeal := by
  let _ : GradedRing (𝒜P k 1) := MvPolynomial.gradedAlgebra
  constructor
  · rintro ⟨z, rfl⟩ m hm
    change πL_ring k (monoX k m) ∈ z.asHomogeneousIdeal.toIdeal
    have h0 : πL_ring k (monoX k m) = 0 := by
      change πL_ring k (AddMonoidAlgebra.single m 1) = 0
      rw [πL_ring_single, if_neg (by omega)]
    rw [h0]; exact z.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hker
    have hle : RingHom.ker (πL_ring k) ≤ x.asHomogeneousIdeal.toIdeal := by
      intro a ha
      have hsum : a = ∑ m ∈ a.coeff.support, a.coeff m • monoX k m := sx_eq_sum_smul k a
      rw [hsum]
      refine Submodule.sum_mem _ (fun m hm => ?_)
      rcases m.2 with ⟨_, _, _, _, _, _, _⟩
      by_cases heq : m.1 1 = 0 ∧ m.1 2 = 0
      · exfalso
        let s : Fin 2 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm ![(2 * m.1 0 - m.1 3).toNat, (m.1 3 - m.1 0).toNat]
        have hcoeff0 : (πL_ring k a).coeff s = 0 := by rw [show πL_ring k a = 0 from ha]; simp
        have hmon_of : ∀ (m' : toricMonoid) (c : k),
            MvPolynomial.C c * MvPolynomial.X 0 ^ (2 * m'.1 0 - m'.1 3).toNat *
              (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ (m'.1 3 - m'.1 0).toNat =
              MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
                ![(2 * m'.1 0 - m'.1 3).toNat, (m'.1 3 - m'.1 0).toNat]) c := fun m' c => by
          rw [MvPolynomial.monomial_eq,
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two]; simp; ring
        have hcalc : (πL_ring k a).coeff s = a.coeff m := by
          rw [πL_ring_apply, Finsupp.sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · simp [heq, hmon_of, s]
          · intro m' _ hne
            split_ifs with he'
            · rw [hmon_of, MvPolynomial.coeff_monomial, if_neg]
              intro hse; apply hne
              have e1 : (2 * m'.1 0 - m'.1 3).toNat = (2 * m.1 0 - m.1 3).toNat := by
                simpa [s] using DFunLike.congr_fun hse 0
              have e2 : (m'.1 3 - m'.1 0).toNat = (m.1 3 - m.1 0).toNat := by
                simpa [s] using DFunLike.congr_fun hse 1
              rcases m'.2 with ⟨_, _, _, _, _, _, _⟩
              have p0 : m'.1 0 = m.1 0 := by omega
              have p1 : m'.1 1 = m.1 1 := by omega
              have p2 : m'.1 2 = m.1 2 := by omega
              have p3 : m'.1 3 = m.1 3 := by omega
              apply Subtype.ext; ext j; fin_cases j
              · exact p0
              · exact p1
              · exact p2
              · exact p3
            · simp
          · intro hn; exact False.elim (hn hm)
        exact Finsupp.mem_support_iff.mp hm (hcalc.symm.trans hcoeff0)
      · rw [Algebra.smul_def]
        exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hker m (by omega))
    let J : Ideal (MvPolynomial (Fin 2) k) := Ideal.map (πL_ring k) x.asHomogeneousIdeal.toIdeal
    have hcomap : J.comap (πL_ring k) = x.asHomogeneousIdeal.toIdeal := by
      refine le_antisymm ?_ Ideal.le_comap_map
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective (πL_ring k) (πL_surjective k)] at ha
      obtain ⟨b, hb, hba⟩ := ha
      have hsub : a - b ∈ RingHom.ker (πL_ring k) := by
        rw [RingHom.mem_ker, map_sub, hba, sub_self]
      have h1 := x.asHomogeneousIdeal.toIdeal.add_mem hb (hle hsub)
      rwa [add_sub_cancel] at h1
    have hJp : J.IsPrime := by
      refine ⟨fun htop => x.isPrime.ne_top (by rw [← hcomap, htop]; rfl), fun {p₁ p₂} hp => ?_⟩
      obtain ⟨a₁, rfl⟩ := πL_surjective k p₁
      obtain ⟨a₂, rfl⟩ := πL_surjective k p₂
      have h1 : a₁ * a₂ ∈ J.comap (πL_ring k) := by
        change πL_ring k (a₁ * a₂) ∈ J; rwa [map_mul]
      rw [hcomap] at h1
      exact (x.isPrime.mem_or_mem h1).imp
        (Ideal.mem_map_of_mem (πL_ring k)) (Ideal.mem_map_of_mem (πL_ring k))
    have hJhom : J.IsHomogeneous (𝒜P k 1) :=
      isHomogeneous_map_surj (𝒜X k) (𝒜P k 1) (πL k) (πL_surjective k) x.asHomogeneousIdeal
    have hJnot : ¬ HomogeneousIdeal.irrelevant (𝒜P k 1) ≤ ⟨J, hJhom⟩ := fun hirr => by
      obtain ⟨r, hr⟩ := UX_cover k x
      apply hr
      by_cases hvr : 0 < (vert r).1 1 ∨ 0 < (vert r).1 2
      · exact hker (vert r) hvr
      · have heqr : r = 2 ∨ r = 5 := by fin_cases r <;> simp [vert, mkM] at hvr ⊢
        change monoX k (vert r) ∈ x.asHomogeneousIdeal.toIdeal
        rw [← hcomap]; change πL_ring k (monoX k (vert r)) ∈ J
        rcases heqr with rfl | rfl
        · have h1 : πL_ring k (monoX k (vert 2)) = MvPolynomial.X 0 := by
            change πL_ring k (AddMonoidAlgebra.single (vert 2) 1) = _
            rw [πL_ring_single]; simp [vert, mkM]
          rw [h1]; exact hirr (DirectSum.decompose_of_mem_ne (𝒜P k 1) (X_mem_𝒜P1 k 1 0)
            one_ne_zero)
        · have h1 : πL_ring k (monoX k (vert 5)) = MvPolynomial.X 1 := by
            change πL_ring k (AddMonoidAlgebra.single (vert 5) 1) = _
            rw [πL_ring_single]; simp [vert, mkM]
          rw [h1]; exact hirr (DirectSum.decompose_of_mem_ne (𝒜P k 1) (X_mem_𝒜P1 k 1 1)
            one_ne_zero)
    exact ⟨⟨⟨J, hJhom⟩, hJp, hJnot⟩, ProjectiveSpectrum.ext (HomogeneousIdeal.ext hcomap)⟩

private lemma excE_props :
    IsClosed (excE k) ∧ IsIrreducible (excE k) ∧
      topologicalKrullDim (excE k) = (2 : WithBot ℕ∞) := by
  have _ := ιE_isClosedImmersion k
  have hce : Topology.IsClosedEmbedding (ιE k) := (ιE k).isClosedEmbedding
  have hY2 := projSpace_props k 2
  have _ := hY2.1.1
  let fE : ↥(ProjectiveSpace k 2) → ↥(schX k) := ⇑(ιE k)
  have hirr : IsIrreducible (excE k) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ (ProjectiveSpace k 2)).image fE
      (ιE k).continuous.continuousOn
    rwa [Set.image_univ] at h1
  exact ⟨hce.isClosed_range, hirr,
    (topologicalKrullDim_of_homeomorph hce.isEmbedding.toHomeomorph.symm).trans hY2.2.2⟩

private lemma curveL_props :
    IsClosed (curveL k) ∧ IsIrreducible (curveL k) ∧
      topologicalKrullDim (curveL k) = (1 : WithBot ℕ∞) := by
  have _ := ιL_isClosedImmersion k
  have hce : Topology.IsClosedEmbedding (ιL k) := (ιL k).isClosedEmbedding
  have hY1 := projSpace_props k 1
  have _ := hY1.1.1
  let fL : ↥(ProjectiveSpace k 1) → ↥(schX k) := ⇑(ιL k)
  have hirr : IsIrreducible (curveL k) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ (ProjectiveSpace k 1)).image fL
      (ιL k).continuous.continuousOn
    rwa [Set.image_univ] at h1
  exact ⟨hce.isClosed_range, hirr,
    (topologicalKrullDim_of_homeomorph hce.isEmbedding.toHomeomorph.symm).trans hY1.2.2⟩

private lemma excE_inter_curveL_nonempty : (excE k ∩ curveL k).Nonempty := by
  let pt0 : PrimeSpectrum (MvPolynomial (Fin 3) k) :=
    ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 3 → k)),
      RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin 3 → k))⟩
  let x : schX k := (UX k 2).ι ((UXIso k 2).inv pt0)
  have hxr : x ∈ UX k 2 := ((UXIso k 2).inv pt0).2
  have hP : (UXIso k 2).hom ⟨x, hxr⟩ = pt0 := by
    change ((UXIso k 2).inv ≫ (UXIso k 2).hom) pt0 = pt0; rw [Iso.inv_hom_id]; rfl
  have hxj : ∀ j : Fin 3, MvPolynomial.X j ∈ pt0.asIdeal := fun j => by
    change MvPolynomial.eval (0 : Fin 3 → k) (MvPolynomial.X j) = 0; simp
  refine ⟨x, (excE_mem_iff k x).mpr (fun m hm => ?_), (curveL_mem_iff k x).mpr (fun m hm => ?_)⟩
  · rw [chart_monoX_mem_iff k 2 x hxr m, hP, monomial_mem_spec_iff]
    refine ⟨2, ?_, hxj 2⟩
    have hd := degM_coe m
    simp [invEdge, mTail, vert, mkM, hd]; omega
  · rw [chart_monoX_mem_iff k 2 x hxr m, hP, monomial_mem_spec_iff]
    rcases hm with h1 | h2
    · exact ⟨0, by simp [invEdge, mTail, vert, mkM]; omega, hxj 0⟩
    · exact ⟨1, by simp [invEdge, mTail, vert, mkM]; omega, hxj 1⟩

private noncomputable def originSpec2 : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 2 → k)),
    RingHom.ker_isPrime (MvPolynomial.eval (0 : Fin 2 → k))⟩

private lemma originSpec2_eq_of_X_mem (q : PrimeSpectrum (MvPolynomial (Fin 2) k))
    (h0 : MvPolynomial.X 0 ∈ q.asIdeal) (h1 : MvPolynomial.X 1 ∈ q.asIdeal) :
    q = originSpec2 k := by
  have hmax : (originSpec2 k).asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)
  have hle : (originSpec2 k).asIdeal ≤ q.asIdeal := by
    intro p hp
    have hp0 : p.coeff 0 = 0 := by
      have hpe : MvPolynomial.eval (0 : Fin 2 → k) p = 0 := hp
      rwa [MvPolynomial.eval_eq', Finset.sum_eq_single 0
        (fun s _ hs => by
          have : ∃ b : Fin 2, s b ≠ 0 := by
            by_contra hn; apply hs; ext b; by_contra hb; exact hn ⟨b, hb⟩
          obtain ⟨b, hb⟩ := this
          rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb]), mul_zero])
        (fun h0s => by rw [MvPolynomial.notMem_support_iff.mp h0s, zero_mul]),
        Finset.prod_eq_one (fun _ _ => by simp), mul_one] at hpe
    rw [p.as_sum]
    refine Submodule.sum_mem _ (fun s hs => ?_)
    have hsne : s ≠ 0 := fun hz => MvPolynomial.mem_support_iff.mp hs (hz ▸ hp0)
    have hpos : 0 < s 0 ∨ 0 < s 1 := by
      by_contra hn
      have hs0 : s 0 = 0 := by omega
      have hs1 : s 1 = 0 := by omega
      apply hsne; ext b; fin_cases b
      · exact hs0
      · exact hs1
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Fin.prod_univ_two]
    rcases hpos with h0p | h1p
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0p)
      rw [hl, pow_succ]
      exact q.asIdeal.mul_mem_left _ (q.asIdeal.mul_mem_right _ (q.asIdeal.mul_mem_left _ h0))
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1p)
      rw [hl, pow_succ]
      exact q.asIdeal.mul_mem_left _ (q.asIdeal.mul_mem_left _ (q.asIdeal.mul_mem_left _ h1))
  exact PrimeSpectrum.ext (hmax.eq_of_le q.isPrime.ne_top hle).symm

private noncomputable def y0 : schY k := (UY k 2 0).ι ((UYIso k 2 0).inv (originSpec2 k))

private lemma y0_not_in_UY1 : y0 k ∉ UY k 2 1 := by
  change ¬((UY k 2 0).ι ((UYIso k 2 0).inv (originSpec2 k)) ∈ UY k 2 ((0 : Fin 3).succAbove 0))
  rw [proj_chart_inv_mem_UY, not_not]
  change MvPolynomial.eval (0 : Fin 2 → k) (MvPolynomial.X 0) = 0; simp

private lemma y0_not_in_UY2 : y0 k ∉ UY k 2 2 := by
  change ¬((UY k 2 0).ι ((UYIso k 2 0).inv (originSpec2 k)) ∈ UY k 2 ((0 : Fin 3).succAbove 1))
  rw [proj_chart_inv_mem_UY, not_not]
  change MvPolynomial.eval (0 : Fin 2 → k) (MvPolynomial.X 1) = 0; simp

private lemma y_eq_y0_or_mem_UY12 (y : schY k) :
    y = y0 k ∨ y ∈ UY k 2 1 ∨ y ∈ UY k 2 2 := by
  by_cases h1 : y ∈ UY k 2 1
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : y ∈ UY k 2 2
    · exact Or.inr (Or.inr h2)
    · left
      have h0 : y ∈ UY k 2 0 := by
        obtain ⟨i, hi⟩ := UY_cover k 2 y
        fin_cases i
        · exact hi
        · exact False.elim (h1 hi)
        · exact False.elim (h2 hi)
      have hx0 : MvPolynomial.X 0 ∈ ((UYIso k 2 0).hom ⟨y, h0⟩).asIdeal :=
        (proj_chart_X_mem_iff k 0 y h0 0).mp (by by_contra hn; exact h1 hn)
      have hx1 : MvPolynomial.X 1 ∈ ((UYIso k 2 0).hom ⟨y, h0⟩).asIdeal :=
        (proj_chart_X_mem_iff k 0 y h0 1).mp (by by_contra hn; exact h2 hn)
      have hq := originSpec2_eq_of_X_mem k _ hx0 hx1
      change (UY k 2 0).ι ⟨y, h0⟩ = (UY k 2 0).ι ((UYIso k 2 0).inv (originSpec2 k))
      rw [← hq]
      change _ = (UY k 2 0).ι (((UYIso k 2 0).hom ≫ (UYIso k 2 0).inv) ⟨y, h0⟩)
      rw [Iso.hom_inv_id]; rfl

private lemma isClosed_singleton_y0 : IsClosed ({y0 k} : Set (schY k)) := by
  have heq : ({y0 k} : Set (schY k)) =
      (UY k 2 1 : Set (schY k))ᶜ ∩ (UY k 2 2 : Set (schY k))ᶜ := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, SetLike.mem_coe]
    exact ⟨fun h => h ▸ ⟨y0_not_in_UY1 k, y0_not_in_UY2 k⟩,
      fun ⟨h1, h2⟩ => (y_eq_y0_or_mem_UY12 k y).resolve_right (fun h => h.elim h1 h2)⟩
  rw [heq]
  exact (UY k 2 1).isOpen.isClosed_compl.inter (UY k 2 2).isOpen.isClosed_compl

private lemma fiber_y0_eq : fMor k ⁻¹' {y0 k} = excE k ∪ curveL k := by
  have hchart0_y0 : ∀ (r : Fin 8) (hr : fIdx r = 0) (x : schX k) (hxr : x ∈ UX k r),
      fMor k x = y0 k ↔
        fPoly k r (MvPolynomial.X 0) ∈ ((UXIso k r).hom ⟨x, hxr⟩).asIdeal ∧
        fPoly k r (MvPolynomial.X 1) ∈ ((UXIso k r).hom ⟨x, hxr⟩).asIdeal := by
    intro r hr x hxr
    rw [fMor_apply_chart k r x hxr]
    let Q : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
      PrimeSpectrum.comap (fPoly k r).toRingHom ((UXIso k r).hom ⟨x, hxr⟩)
    have hfeq : fChart k r ⟨x, hxr⟩ = (UY k 2 0).ι ((UYIso k 2 0).inv Q) := by
      unfold fChart; generalize fIdx r = ir at hr ⊢; subst hr; rfl
    rw [hfeq]
    have hinj : Function.Injective (fun q => (UY k 2 0).ι ((UYIso k 2 0).inv q)) :=
      (UY k 2 0).ι.isOpenEmbedding.injective.comp
        (schemeIsoToHomeo (UYIso k 2 0)).symm.injective
    refine ⟨fun heq => ?_, fun ⟨h0, h1⟩ =>
      congr_arg (fun q => (UY k 2 0).ι ((UYIso k 2 0).inv q))
        (originSpec2_eq_of_X_mem k Q h0 h1)⟩
    have hQ : Q = originSpec2 k := hinj heq
    exact ⟨by change MvPolynomial.X 0 ∈ Q.asIdeal; rw [hQ]; change MvPolynomial.eval 0 _ = 0; simp,
      by change MvPolynomial.X 1 ∈ Q.asIdeal; rw [hQ]; change MvPolynomial.eval 0 _ = 0; simp⟩
  ext x
  obtain ⟨r, hxr⟩ := UX_cover k x
  let P := (UXIso k r).hom ⟨x, hxr⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
  fin_cases r
  · rw [hchart0_y0 0 rfl x hxr]
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨hx0, -⟩; left; rw [excE_mem_iff]; intro m hm
      rw [chart_monoX_var_iff k 0 x hxr m]
      exact ⟨0, by have := degM_coe m; simp [invEdge, mTail, vert, mkM, this]; omega, hx0⟩
    · rintro (hE | hL)
      · have h1 := (chart_monoX_var_iff k 0 x hxr (vert 3)).mp
          ((excE_mem_iff k x).mp hE (vert 3) (by simp [vert, mkM]))
        obtain ⟨j, hj, hxj⟩ := h1
        fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
        exact ⟨hxj, ((UXIso k 0).hom ⟨x, hxr⟩).asIdeal.mul_mem_right _ hxj⟩
      · exact False.elim (hxr ((curveL_mem_iff k x).mp hL (vert 0) (Or.inl (by simp [vert, mkM]))))
  · rw [hchart0_y0 1 rfl x hxr]
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨-, hx1⟩; left; rw [excE_mem_iff]; intro m hm
      rw [chart_monoX_var_iff k 1 x hxr m]
      exact ⟨1, by have := degM_coe m; simp [invEdge, mTail, vert, mkM, this]; omega, hx1⟩
    · rintro (hE | hL)
      · have h1 := (chart_monoX_var_iff k 1 x hxr (vert 4)).mp
          ((excE_mem_iff k x).mp hE (vert 4) (by simp [vert, mkM]))
        obtain ⟨j, hj, hxj⟩ := h1
        fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
        exact ⟨((UXIso k 1).hom ⟨x, hxr⟩).asIdeal.mul_mem_left _ hxj, hxj⟩
      · exact False.elim (hxr ((curveL_mem_iff k x).mp hL (vert 1) (Or.inr (by simp [vert, mkM]))))
  · rw [hchart0_y0 2 rfl x hxr]
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    let P2 := (UXIso k 2).hom ⟨x, hxr⟩
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx2 : MvPolynomial.X 2 ∈ P2.asIdeal
      · left; rw [excE_mem_iff]; intro m hm
        rw [chart_monoX_var_iff k 2 x hxr m]
        exact ⟨2, by have := degM_coe m; simp [invEdge, mTail, vert, mkM, this]; omega, hx2⟩
      · right; rw [curveL_mem_iff]; intro m hm
        rw [chart_monoX_var_iff k 2 x hxr m]
        rcases hm with ha | hb
        · exact ⟨0, by simp [invEdge, mTail, vert, mkM]; omega,
            (P2.isPrime.mem_or_mem h1).resolve_right hx2⟩
        · exact ⟨1, by simp [invEdge, mTail, vert, mkM]; omega,
            (P2.isPrime.mem_or_mem h2).resolve_right hx2⟩
    · rintro (hE | hL)
      · have h1 := (chart_monoX_var_iff k 2 x hxr (vert 5)).mp
          ((excE_mem_iff k x).mp hE (vert 5) (by simp [vert, mkM]))
        obtain ⟨j, hj, hxj⟩ := h1
        fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
        exact ⟨P2.asIdeal.mul_mem_left _ hxj, P2.asIdeal.mul_mem_left _ hxj⟩
      · have ha := (chart_monoX_var_iff k 2 x hxr (vert 0)).mp
          ((curveL_mem_iff k x).mp hL (vert 0) (Or.inl (by simp [vert, mkM])))
        have hb := (chart_monoX_var_iff k 2 x hxr (vert 1)).mp
          ((curveL_mem_iff k x).mp hL (vert 1) (Or.inr (by simp [vert, mkM])))
        obtain ⟨ja, hja, hxja⟩ := ha; obtain ⟨jb, hjb, hxjb⟩ := hb
        have hx0 : MvPolynomial.X 0 ∈ P2.asIdeal := by
          fin_cases ja <;> simp [invEdge, mTail, vert, mkM, degM] at hja; exact hxja
        have hx1 : MvPolynomial.X 1 ∈ P2.asIdeal := by
          fin_cases jb <;> simp [invEdge, mTail, vert, mkM, degM] at hjb; exact hxjb
        exact ⟨P2.asIdeal.mul_mem_right _ hx0, P2.asIdeal.mul_mem_right _ hx1⟩
  · refine ⟨fun heq => False.elim (y0_not_in_UY1 k (heq ▸ fMor_apply_chart k 3 x hxr ▸
      ((UYIso k 2 1).inv _).2)), fun h => False.elim (hxr ?_)⟩
    exact h.elim (fun hE => (excE_mem_iff k x).mp hE (vert 3) (by simp [vert, mkM]))
      (fun hL => (curveL_mem_iff k x).mp hL (vert 3) (Or.inl (by simp [vert, mkM])))
  · refine ⟨fun heq => False.elim (y0_not_in_UY2 k (heq ▸ fMor_apply_chart k 4 x hxr ▸
      ((UYIso k 2 2).inv _).2)), fun h => False.elim (hxr ?_)⟩
    exact h.elim (fun hE => (excE_mem_iff k x).mp hE (vert 4) (by simp [vert, mkM]))
      (fun hL => (curveL_mem_iff k x).mp hL (vert 4) (Or.inr (by simp [vert, mkM])))
  · rw [hchart0_y0 5 rfl x hxr]
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨hx0, hx1⟩; right; rw [curveL_mem_iff]; intro m hm
      rw [chart_monoX_var_iff k 5 x hxr m]
      rcases hm with ha | hb
      · exact ⟨0, by simp [invEdge, mTail, vert, mkM]; omega, hx0⟩
      · exact ⟨1, by simp [invEdge, mTail, vert, mkM]; omega, hx1⟩
    · rintro (hE | hL)
      · exact False.elim (hxr ((excE_mem_iff k x).mp hE (vert 5) (by simp [vert, mkM])))
      · have ha := (chart_monoX_var_iff k 5 x hxr (mkM 1 1 0 2 (by omega))).mp
          ((curveL_mem_iff k x).mp hL _ (Or.inl (by simp [mkM])))
        have hb := (chart_monoX_var_iff k 5 x hxr (mkM 1 0 1 2 (by omega))).mp
          ((curveL_mem_iff k x).mp hL _ (Or.inr (by simp [mkM])))
        obtain ⟨ja, hja, hxja⟩ := ha; obtain ⟨jb, hjb, hxjb⟩ := hb
        refine ⟨?_, ?_⟩
        · fin_cases ja <;> simp [invEdge, mTail, vert, mkM, degM] at hja; exact hxja
        · fin_cases jb <;> simp [invEdge, mTail, vert, mkM, degM] at hjb; exact hxjb
  · refine ⟨fun heq => False.elim (y0_not_in_UY1 k (heq ▸ fMor_apply_chart k 6 x hxr ▸
      ((UYIso k 2 1).inv _).2)), fun h => False.elim (hxr ?_)⟩
    exact h.elim (fun hE => (excE_mem_iff k x).mp hE (vert 6) (by simp [vert, mkM]))
      (fun hL => (curveL_mem_iff k x).mp hL (vert 6) (Or.inl (by simp [vert, mkM])))
  · refine ⟨fun heq => False.elim (y0_not_in_UY2 k (heq ▸ fMor_apply_chart k 7 x hxr ▸
      ((UYIso k 2 2).inv _).2)), fun h => False.elim (hxr ?_)⟩
    exact h.elim (fun hE => (excE_mem_iff k x).mp hE (vert 7) (by simp [vert, mkM]))
      (fun hL => (curveL_mem_iff k x).mp hL (vert 7) (Or.inr (by simp [vert, mkM])))

private lemma fMor_image_excE : fMor k '' excE k = {y0 k} := by
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxE, rfl⟩
    change x ∈ fMor k ⁻¹' {y0 k}; rw [fiber_y0_eq]; exact Or.inl hxE
  · rintro rfl
    obtain ⟨x, hxE, _⟩ := excE_inter_curveL_nonempty k
    exact ⟨x, hxE, show x ∈ fMor k ⁻¹' {y0 k} by rw [fiber_y0_eq]; exact Or.inl hxE⟩

private lemma fiber_y0_connected : ConnectedSpace ((fMor k).fiber (y0 k)) := by
  have hconn : _root_.IsConnected (fMor k ⁻¹' {y0 k}) := by
    rw [fiber_y0_eq]
    exact ⟨(excE_props k).2.1.1.mono Set.subset_union_left,
      (excE_props k).2.1.isConnected.2.union' (excE_inter_curveL_nonempty k)
        (curveL_props k).2.1.isConnected.2⟩
  exact (Homeomorph.connectedSpace_iff ((fMor k).fiberHomeo (y0 k))).mpr
    (isConnected_iff_connectedSpace.mp hconn)

/-! ### Affine polynomial-line fiber homeomorphism and general fibers `y ≠ y0` -/

private noncomputable def incl23 : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 3) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1]

private lemma incl23_C (c : k) : incl23 k (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.eval₂Hom_C _ _ c

private lemma incl23_X (j : Fin 2) :
    incl23 k (MvPolynomial.X j) = (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → _) j :=
  MvPolynomial.eval₂Hom_X' _ _ j

private noncomputable def polyFiberMap (P : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    have _ : P.asIdeal.IsPrime := P.isPrime
    MvPolynomial (Fin 3) k →+* Polynomial P.asIdeal.ResidueField :=
  have _ : P.asIdeal.IsPrime := P.isPrime
  (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin 2) k) P.asIdeal.ResidueField)).comp
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k))
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X])

private noncomputable def polyFiberHomeo (P : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    have _ : P.asIdeal.IsPrime := P.isPrime
    {Q : PrimeSpectrum (MvPolynomial (Fin 3) k) | PrimeSpectrum.comap (incl23 k) Q = P} ≃ₜ
      PrimeSpectrum (Polynomial P.asIdeal.ResidueField) := by
  have _ : P.asIdeal.IsPrime := P.isPrime
  let R := MvPolynomial (Fin 2) k
  let K := P.asIdeal.ResidueField
  let toPolyR : MvPolynomial (Fin 3) k →+* Polynomial R :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1), Polynomial.X]
  let fromPolyR : Polynomial R →+* MvPolynomial (Fin 3) k :=
    Polynomial.eval₂RingHom (incl23 k) (MvPolynomial.X 2)
  have htf : toPolyR.comp fromPolyR = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply MvPolynomial.ringHom_ext
      · intro c; simp [toPolyR, fromPolyR, incl23_C k]
      · intro j; fin_cases j <;> simp [toPolyR, fromPolyR, incl23_X k]
    · simp [toPolyR, fromPolyR]
  have hft : fromPolyR.comp toPolyR = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toPolyR, fromPolyR, incl23_C k]
    · intro j; fin_cases j <;> simp [toPolyR, fromPolyR, incl23_X k]
  let e3 : MvPolynomial (Fin 3) k ≃+* Polynomial R :=
    { toFun := toPolyR
      invFun := fromPolyR
      left_inv := RingHom.congr_fun hft
      right_inv := RingHom.congr_fun htf
      map_mul' := map_mul toPolyR
      map_add' := map_add toPolyR }
  let πK : Polynomial R →+* Polynomial K := Polynomial.mapRingHom (algebraMap R K)
  let ψ : MvPolynomial (Fin 3) k →+* Polynomial K := polyFiberMap k P
  have hψ_def : ψ = πK.comp e3.toRingHom := rfl
  have hψ_incl : ψ.comp (incl23 k) = Polynomial.C.comp (algebraMap R K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [hψ_def, πK, e3, toPolyR, incl23_C k]
    · intro j; fin_cases j <;> simp [hψ_def, πK, e3, toPolyR, incl23_X k]
  have hker_K : RingHom.ker (algebraMap R K) = P.asIdeal :=
    Ideal.ker_algebraMap_residueField P.asIdeal
  let invF : PrimeSpectrum (Polynomial K) →
      {Q : PrimeSpectrum (MvPolynomial (Fin 3) k) | PrimeSpectrum.comap (incl23 k) Q = P} :=
    fun T => ⟨PrimeSpectrum.comap ψ T, by
      apply PrimeSpectrum.ext; ext r
      change ψ (incl23 k r) ∈ T.asIdeal ↔ r ∈ P.asIdeal
      rw [show ψ (incl23 k r) = Polynomial.C (algebraMap R K r) from
        RingHom.congr_fun hψ_incl r]
      refine ⟨fun hmem => ?_, fun hrP => ?_⟩
      · by_contra hnr
        have hne : algebraMap R K r ≠ 0 := fun h0 => hnr (hker_K ▸ h0)
        exact T.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem T.asIdeal hmem
          ((Ne.isUnit hne).map Polynomial.C))
      · have h0 : algebraMap R K r = 0 := by rw [← RingHom.mem_ker, hker_K]; exact hrP
        rw [h0, map_zero]; exact T.asIdeal.zero_mem⟩
  have hsurj_frac : ∀ f : Polynomial K, ∃ (g : Polynomial R) (s : R),
      s ∉ P.asIdeal ∧ Polynomial.C (algebraMap R K s) * f = πK g := by
    intro f
    let n := f.natDegree + 1
    have hcoeff : ∀ i : Fin n, ∃ (r s : R), s ∉ P.asIdeal ∧
        algebraMap R K s * f.coeff i.1 = algebraMap R K r := fun i => by
      obtain ⟨⟨q1, ⟨q2, hq2⟩⟩, heq⟩ :=
        IsLocalization.surj (nonZeroDivisors (R ⧸ P.asIdeal)) (f.coeff i.1)
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q1
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q2
      refine ⟨r, s, fun hm => nonZeroDivisors.ne_zero hq2
        (Ideal.Quotient.eq_zero_iff_mem.mpr hm), by rw [mul_comm]; exact heq⟩
    choose r s hsP hsr using hcoeff
    let S : R := ∏ i : Fin n, s i
    have hSP : S ∉ P.asIdeal := fun hm => by
      obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm; exact hsP i hi
    let g : Polynomial R := ∑ i : Fin n,
      Polynomial.monomial i.1 (r i * ∏ j ∈ Finset.univ.erase i, s j)
    refine ⟨g, S, hSP, ?_⟩
    ext m
    rw [Polynomial.coeff_C_mul]
    simp only [g, πK, Polynomial.coe_mapRingHom, Polynomial.map_sum, Polynomial.map_monomial,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hm : m < n
    · let im : Fin n := ⟨m, hm⟩
      rw [Finset.sum_eq_single im]
      · simp only [im, ↓reduceIte]
        have hSfac : S = s im * ∏ j ∈ Finset.univ.erase im, s j :=
          (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ im)).symm
        rw [hSfac, map_mul, map_mul, mul_assoc, mul_comm (algebraMap R K (∏ j ∈ _, s j)),
          ← mul_assoc, hsr im]
      · intro i _ hne; simp [show i.1 ≠ m from fun h => hne (Fin.ext h)]
      · intro hn; exact False.elim (hn (Finset.mem_univ im))
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · intro i _; simp [show i.1 ≠ m by omega]
  have hker_ψ : ∀ Q : PrimeSpectrum (MvPolynomial (Fin 3) k),
      PrimeSpectrum.comap (incl23 k) Q = P → ∀ p, ψ p = 0 → p ∈ Q.asIdeal := by
    intro Q hQP p hp
    have hcoeff : ∀ m, (e3 p).coeff m ∈ P.asIdeal := fun m => by
      rw [← hker_K, RingHom.mem_ker]
      simpa [hψ_def, πK] using congr_arg (fun f : Polynomial K => f.coeff m) hp
    have hpoly : fromPolyR (e3 p) ∈ Q.asIdeal := by
      rw [(e3 p).as_sum_range, map_sum]
      refine Submodule.sum_mem _ (fun m _ => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hcm : fromPolyR (Polynomial.C ((e3 p).coeff m)) = incl23 k ((e3 p).coeff m) := by
        simp [fromPolyR]
      rw [hcm]
      have hinQ : incl23 k ((e3 p).coeff m) ∈ Q.asIdeal := by
        change (e3 p).coeff m ∈ (PrimeSpectrum.comap (incl23 k) Q).asIdeal
        rw [hQP]; exact hcoeff m
      exact Q.asIdeal.mul_mem_right _ hinQ
    rwa [show fromPolyR (e3 p) = p from RingHom.congr_fun hft p] at hpoly
  let toF : {Q : PrimeSpectrum (MvPolynomial (Fin 3) k) | PrimeSpectrum.comap (incl23 k) Q = P} →
      PrimeSpectrum (Polynomial K) := fun ⟨Q, hQP⟩ =>
    let J : Ideal (Polynomial K) :=
      { carrier := {f | ∃ (p : MvPolynomial (Fin 3) k) (s : R),
          p ∈ Q.asIdeal ∧ s ∉ P.asIdeal ∧ Polynomial.C (algebraMap R K s) * f = ψ p}
        add_mem' := by
          rintro f₁ f₂ ⟨p₁, s₁, hp₁, hs₁, h₁⟩ ⟨p₂, s₂, hp₂, hs₂, h₂⟩
          refine ⟨incl23 k s₂ * p₁ + incl23 k s₁ * p₂, s₁ * s₂,
            Q.asIdeal.add_mem (Q.asIdeal.mul_mem_left _ hp₁) (Q.asIdeal.mul_mem_left _ hp₂),
            fun hm => (P.isPrime.mem_or_mem hm).elim hs₁ hs₂, ?_⟩
          have hi1 := RingHom.congr_fun hψ_incl s₁
          have hi2 := RingHom.congr_fun hψ_incl s₂
          simp only [RingHom.comp_apply] at hi1 hi2
          simp only [map_add, map_mul, hi1, hi2, ← h₁, ← h₂]; ring
        zero_mem' := ⟨0, 1, Q.asIdeal.zero_mem, P.isPrime.one_notMem, by simp⟩
        smul_mem' := by
          rintro c f ⟨p, s, hp, hs, hf⟩
          obtain ⟨g, t, ht, hg⟩ := hsurj_frac c
          refine ⟨e3.symm g * p, t * s, Q.asIdeal.mul_mem_left _ hp,
            fun hm => (P.isPrime.mem_or_mem hm).elim ht hs, ?_⟩
          have heg : ψ (e3.symm g) = πK g := by simp [hψ_def]
          simp only [smul_eq_mul, map_mul, heg, ← hg, ← hf]; ring }
    have hcomapJ : J.comap ψ = Q.asIdeal := by
      ext p
      refine ⟨?_, fun hp => ⟨p, 1, hp, P.isPrime.one_notMem, by simp⟩⟩
      rintro ⟨p', s, hp', hs, heq⟩
      have h0 : ψ (incl23 k s * p - p') = 0 := by
        have his : ψ (incl23 k s) = Polynomial.C (algebraMap R K s) :=
          RingHom.congr_fun hψ_incl s
        rw [map_sub, map_mul, his, heq, sub_self]
      have hmem := Q.asIdeal.add_mem (hker_ψ Q hQP _ h0) hp'
      rw [sub_add_cancel] at hmem
      have hsnot : incl23 k s ∉ Q.asIdeal := by
        change s ∉ (PrimeSpectrum.comap (incl23 k) Q).asIdeal; rwa [hQP]
      exact (Q.isPrime.mem_or_mem hmem).resolve_left hsnot
    ⟨J, ⟨fun htop => Q.isPrime.ne_top (by
        have h1 : (1 : MvPolynomial (Fin 3) k) ∈ J.comap ψ := by
          change ψ 1 ∈ J; rw [htop]; trivial
        rw [hcomapJ] at h1; exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
      fun {f₁ f₂} hf => by
        obtain ⟨g₁, s₁, hs₁, h₁⟩ := hsurj_frac f₁
        obtain ⟨g₂, s₂, hs₂, h₂⟩ := hsurj_frac f₂
        have hmem : e3.symm g₁ * e3.symm g₂ ∈ J.comap ψ := by
          change ψ (e3.symm g₁ * e3.symm g₂) ∈ J
          have heq : ψ (e3.symm g₁ * e3.symm g₂) =
              Polynomial.C (algebraMap R K (s₁ * s₂)) * (f₁ * f₂) := by
            have hg1 : ψ (e3.symm g₁) = πK g₁ := by simp [hψ_def]
            have hg2 : ψ (e3.symm g₂) = πK g₂ := by simp [hψ_def]
            rw [map_mul, hg1, hg2, ← h₁, ← h₂, map_mul, map_mul]; ring
          rw [heq]; exact J.mul_mem_left _ hf
        rw [hcomapJ] at hmem
        exact (Q.isPrime.mem_or_mem hmem).imp
          (fun hq1 => ⟨e3.symm g₁, s₁, hq1, hs₁, by simpa [hψ_def] using h₁⟩)
          (fun hq2 => ⟨e3.symm g₂, s₂, hq2, hs₂, by simpa [hψ_def] using h₂⟩)⟩⟩
  have hleft : Function.LeftInverse invF toF := by
    rintro ⟨Q, hQP⟩
    apply Subtype.ext; apply PrimeSpectrum.ext; ext p
    change p ∈ (toF ⟨Q, hQP⟩).asIdeal.comap ψ ↔ p ∈ Q.asIdeal
    refine ⟨?_, fun hp => ⟨p, 1, hp, P.isPrime.one_notMem, by simp⟩⟩
    rintro ⟨p', s, hp', hs, heq⟩
    have h0 : ψ (incl23 k s * p - p') = 0 := by
      have his : ψ (incl23 k s) = Polynomial.C (algebraMap R K s) := RingHom.congr_fun hψ_incl s
      rw [map_sub, map_mul, his, heq, sub_self]
    have hmem := Q.asIdeal.add_mem (hker_ψ Q hQP _ h0) hp'
    rw [sub_add_cancel] at hmem
    have hsnot : incl23 k s ∉ Q.asIdeal := by
      change s ∉ (PrimeSpectrum.comap (incl23 k) Q).asIdeal; rwa [hQP]
    exact (Q.isPrime.mem_or_mem hmem).resolve_left hsnot
  have hright : Function.RightInverse invF toF := fun T => by
    apply PrimeSpectrum.ext; ext f
    refine ⟨?_, fun hfT => ?_⟩
    · rintro ⟨p, s, hp, hs, heq⟩
      have hpT : ψ p ∈ T.asIdeal := hp
      rw [← heq] at hpT
      have hsne : algebraMap R K s ≠ 0 := fun h0 => hs (hker_K ▸ h0)
      exact (T.isPrime.mem_or_mem hpT).resolve_left (fun hm =>
        T.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem T.asIdeal hm
          ((Ne.isUnit hsne).map Polynomial.C)))
    · obtain ⟨g, s, hs, hg⟩ := hsurj_frac f
      refine ⟨e3.symm g, s, ?_, hs, by simpa [hψ_def] using hg⟩
      change ψ (e3.symm g) ∈ T.asIdeal
      have heg : ψ (e3.symm g) = πK g := by simp [hψ_def]
      rw [heg, ← hg]; exact T.asIdeal.mul_mem_left _ hfT
  have hcont_to : Continuous toF := by
    refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, s, hs, hg⟩ := hsurj_frac f
    let SubQ := {Q : PrimeSpectrum (MvPolynomial (Fin 3) k) |
      PrimeSpectrum.comap (incl23 k) Q = P}
    have hpre : toF ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial K))) =
        (Subtype.val : SubQ → PrimeSpectrum (MvPolynomial (Fin 3) k)) ⁻¹'
          (PrimeSpectrum.basicOpen (e3.symm g) :
            Set (PrimeSpectrum (MvPolynomial (Fin 3) k))) := by
      ext ⟨Q, hQP⟩
      have hsne : algebraMap R K s ≠ 0 := fun h0 => hs (hker_K ▸ h0)
      have hsunit : IsUnit (Polynomial.C (algebraMap R K s)) :=
        (Ne.isUnit hsne).map Polynomial.C
      change f ∉ (toF ⟨Q, hQP⟩).asIdeal ↔ e3.symm g ∉ Q.asIdeal
      have hiff1 : e3.symm g ∈ Q.asIdeal ↔ ψ (e3.symm g) ∈ (toF ⟨Q, hQP⟩).asIdeal :=
        (SetLike.ext_iff.mp (PrimeSpectrum.ext_iff.mp
          (congr_arg Subtype.val (hleft ⟨Q, hQP⟩))) (e3.symm g)).symm
      have heg : ψ (e3.symm g) = Polynomial.C (algebraMap R K s) * f := by
        simpa [hψ_def] using hg.symm
      rw [hiff1, heg]
      exact not_congr ⟨fun hf => (toF ⟨Q, hQP⟩).asIdeal.mul_mem_left _ hf, fun hm =>
        ((toF ⟨Q, hQP⟩).isPrime.mem_or_mem hm).resolve_left (fun hsu =>
          (toF ⟨Q, hQP⟩).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hsu hsunit))⟩
    rw [hpre]
    exact (PrimeSpectrum.basicOpen (e3.symm g)).isOpen.preimage continuous_subtype_val
  exact
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := (PrimeSpectrum.continuous_comap ψ).subtype_mk _ }

private lemma polyFiberHomeo_symm_val (P : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    have _ : P.asIdeal.IsPrime := P.isPrime
    ∀ T : PrimeSpectrum (Polynomial P.asIdeal.ResidueField),
      ((polyFiberHomeo k P).symm T).1 = PrimeSpectrum.comap (polyFiberMap k P) T := by
  intro _ T; rfl

private lemma preimage_UY12_subset (x : schX k) :
    (fMor k x ∈ UY k 2 1 → x ∈ UX k 3 ∨ x ∈ UX k 6) ∧
    (fMor k x ∈ UY k 2 2 → x ∈ UX k 4 ∨ x ∈ UX k 7) := by
  obtain ⟨r, hxr⟩ := UX_cover k x
  have hf := fMor_apply_chart k r x hxr
  let P := (UXIso k r).hom ⟨x, hxr⟩
  have hY_to : ∀ (i : Fin 3) (b : Fin 2) (q : PrimeSpectrum (MvPolynomial (Fin 2) k)),
      (UY k 2 i).ι ((UYIso k 2 i).inv q) ∈ UY k 2 (i.succAbove b) →
        MvPolynomial.X b ∉ q.asIdeal := fun i b q => (proj_chart_inv_mem_UY k i q b).mp
  have hnot_vert : ∀ s : Fin 8,
      (∀ j : Fin 3, 0 < invEdge r (mTail (vert s) - mTail (vert r)) j →
        MvPolynomial.X j ∉ P.asIdeal) → x ∈ UX k s := fun s hall hmem => by
    change monoX k (vert s) ∈ x.asHomogeneousIdeal.toIdeal at *
    rw [chart_monoX_var_iff k r x hxr (vert s)] at hmem
    obtain ⟨j, hj, hxj⟩ := hmem
    change 0 < (invEdge r (mTail (vert s) - (degM (vert s) : ℤ) • mTail (vert r)) j).toNat at hj
    rw [vert_deg s, Nat.cast_one, one_smul] at hj
    exact hall j (by omega) hxj
  fin_cases r
  · refine ⟨fun h => Or.inl (hnot_vert 3 ?_), fun h => Or.inl (hnot_vert 4 ?_)⟩
    · have hx : fPoly k 0 (MvPolynomial.X 0) ∉ P.asIdeal := hY_to 0 0 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
    · have hx : fPoly k 0 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 0 1 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
      · exact fun h0 => hx (P.asIdeal.mul_mem_right _ h0)
      · exact fun h1 => hx (P.asIdeal.mul_mem_left _ h1)
  · refine ⟨fun h => Or.inl (hnot_vert 3 ?_), fun h => Or.inl (hnot_vert 4 ?_)⟩
    · have hx : fPoly k 1 (MvPolynomial.X 0) ∉ P.asIdeal := hY_to 0 0 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
      · exact fun h0 => hx (P.asIdeal.mul_mem_right _ h0)
      · exact fun h1 => hx (P.asIdeal.mul_mem_left _ h1)
    · have hx : fPoly k 1 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 0 1 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
  · refine ⟨fun h => Or.inl (hnot_vert 3 ?_), fun h => Or.inl (hnot_vert 4 ?_)⟩
    · have hx : fPoly k 2 (MvPolynomial.X 0) ∉ P.asIdeal := hY_to 0 0 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
      · exact fun h0 => hx (P.asIdeal.mul_mem_right _ h0)
      · exact fun h2 => hx (P.asIdeal.mul_mem_left _ h2)
    · have hx : fPoly k 2 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 0 1 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj
      · exact fun h1 => hx (P.asIdeal.mul_mem_right _ h1)
      · exact fun h2 => hx (P.asIdeal.mul_mem_left _ h2)
  · refine ⟨fun _ => Or.inl hxr, fun h => Or.inl (hnot_vert 4 ?_)⟩
    have hx : fPoly k 3 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 1 1 _ (hf ▸ h)
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
    intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
  · refine ⟨fun h => Or.inl (hnot_vert 3 ?_), fun _ => Or.inl hxr⟩
    have hx : fPoly k 4 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 2 1 _ (hf ▸ h)
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
    intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
  · refine ⟨fun h => Or.inr (hnot_vert 6 ?_), fun h => Or.inr (hnot_vert 7 ?_)⟩
    · have hx : fPoly k 5 (MvPolynomial.X 0) ∉ P.asIdeal := hY_to 0 0 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
    · have hx : fPoly k 5 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 0 1 _ (hf ▸ h)
      simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
      intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
  · refine ⟨fun _ => Or.inr hxr, fun h => Or.inr (hnot_vert 7 ?_)⟩
    have hx : fPoly k 6 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 1 1 _ (hf ▸ h)
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
    intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx
  · refine ⟨fun h => Or.inr (hnot_vert 6 ?_), fun _ => Or.inr hxr⟩
    have hx : fPoly k 7 (MvPolynomial.X 1) ∉ P.asIdeal := hY_to 2 1 _ (hf ▸ h)
    simp only [fPoly, MvPolynomial.aeval_X, Matrix.cons_val_one] at hx
    intro j hj; fin_cases j <;> simp [invEdge, mTail, vert, mkM] at hj; exact hx

private lemma fiber_away_props (i : Fin 3) (r₁ r₂ : Fin 8)
    (hidx1 : fIdx r₁ = i) (hidx2 : fIdx r₂ = i)
    (hfp1 : (fPoly k r₁).toRingHom = incl23 k)
    (hfp2 : (fPoly k r₂).toRingHom = incl23 k)
    (htrans : invEdge r₁ (mTail (vert r₂) - mTail (vert r₁)) = ![0, 0, 2])
    (y : schY k) (hyi : y ∈ UY k 2 i)
    (hcov_fib : ∀ x : schX k, fMor k x = y → x ∈ UX k r₁ ∨ x ∈ UX k r₂) :
    ConnectedSpace ((fMor k).fiber y) ∧
      topologicalKrullDim (fMor k ⁻¹' {y}) = (1 : WithBot ℕ∞) := by
  let P : PrimeSpectrum (MvPolynomial (Fin 2) k) := (UYIso k 2 i).hom ⟨y, hyi⟩
  have _ : P.asIdeal.IsPrime := P.isPrime
  let K := P.asIdeal.ResidueField
  let Fib := fMor k ⁻¹' {y}
  let O : Fin 2 → Set Fib :=
    ![((↑) : Fib → schX k) ⁻¹' (UX k r₁ : Set (schX k)),
      ((↑) : Fib → schX k) ⁻¹' (UX k r₂ : Set (schX k))]
  have hOo : ∀ b : Fin 2, IsOpen (O b) := fun b => by
    fin_cases b
    · exact (UX k r₁).isOpen.preimage continuous_subtype_val
    · exact (UX k r₂).isOpen.preimage continuous_subtype_val
  have hOcov : ∀ z : Fib, ∃ b : Fin 2, z ∈ O b := fun ⟨x, hx⟩ =>
    (hcov_fib x hx).elim (fun h1 => ⟨0, h1⟩) (fun h2 => ⟨1, h2⟩)
  have hy_rep : y = (UY k 2 i).ι ((UYIso k 2 i).inv P) := by
    change (UY k 2 i).ι ⟨y, hyi⟩ =
      (UY k 2 i).ι (((UYIso k 2 i).hom ≫ (UYIso k 2 i).inv) ⟨y, hyi⟩)
    rw [Iso.hom_inv_id]; rfl
  have chartHomeo : ∀ (r : Fin 8), fIdx r = i → (fPoly k r).toRingHom = incl23 k →
      Nonempty (((↑) : Fib → schX k) ⁻¹' (UX k r : Set (schX k)) ≃ₜ
        PrimeSpectrum (Polynomial K)) := by
    intro r hri hfpr
    let eh : ↥(UX k r : Scheme.{u}) ≃ₜ PrimeSpectrum (MvPolynomial (Fin 3) k) :=
      schemeIsoToHomeo (UXIso k r)
    have hiff : ∀ z : (UX k r : Scheme.{u}),
        fMor k ((UX k r).ι z) = y ↔ PrimeSpectrum.comap (incl23 k) (eh z) = P := fun z => by
      have hf : fMor k ((UX k r).ι z) = fChart k r z := by
        rw [← UX_ι_fMor]; exact (Scheme.Hom.comp_apply (UX k r).ι (fMor k) z).symm
      have hfc : fChart k r z =
          (UY k 2 i).ι ((UYIso k 2 i).inv (PrimeSpectrum.comap (incl23 k) (eh z))) := by
        unfold fChart
        generalize fIdx r = ir at hri ⊢; subst hri
        change (UY k 2 ir).ι ((UYIso k 2 ir).inv
          (PrimeSpectrum.comap (fPoly k r).toRingHom (eh z))) = _
        rw [hfpr]
      rw [hf, hfc]; conv_lhs => rw [hy_rep]
      exact ((UY k 2 i).ι.isOpenEmbedding.injective.comp
        (schemeIsoToHomeo (UYIso k 2 i)).symm.injective).eq_iff
    let h1 : ((↑) : Fib → schX k) ⁻¹' (UX k r : Set (schX k)) ≃ₜ
        {Q : PrimeSpectrum (MvPolynomial (Fin 3) k) | PrimeSpectrum.comap (incl23 k) Q = P} :=
      { toFun := fun ⟨⟨x, hfx⟩, hxr⟩ => ⟨eh ⟨x, hxr⟩, (hiff ⟨x, hxr⟩).mp hfx⟩
        invFun := fun ⟨Q, hQ⟩ =>
          ⟨⟨(UX k r).ι (eh.symm Q), (hiff (eh.symm Q)).mpr
            (by have he : eh (eh.symm Q) = Q := eh.apply_symm_apply Q; rwa [he])⟩,
            (eh.symm Q).2⟩
        left_inv := fun ⟨⟨x, _⟩, hxr⟩ => by
          apply Subtype.ext; apply Subtype.ext
          have he : eh.symm (eh ⟨x, hxr⟩) = ⟨x, hxr⟩ := eh.symm_apply_apply ⟨x, hxr⟩
          exact congr_arg (UX k r).ι he
        right_inv := fun ⟨Q, _⟩ => Subtype.ext (eh.apply_symm_apply Q)
        continuous_toFun := by
          have hc : Continuous (fun w : ((↑) : Fib → schX k) ⁻¹' (UX k r : Set (schX k)) =>
              (⟨w.1.1, w.2⟩ : (UX k r : Scheme.{u}))) :=
            (UX k r).ι.isOpenEmbedding.continuous_iff.mpr
              (show Continuous (fun w : ((↑) : Fib → schX k) ⁻¹' (UX k r : Set (schX k)) =>
                  w.1.1) from continuous_subtype_val.comp continuous_subtype_val)
          exact (eh.continuous.comp hc).subtype_mk _
        continuous_invFun :=
          (((UX k r).ι.continuous.comp
            (eh.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
    exact ⟨h1.trans (polyFiberHomeo k P)⟩
  obtain ⟨e1⟩ := chartHomeo r₁ hidx1 hfp1
  obtain ⟨e2⟩ := chartHomeo r₂ hidx2 hfp2
  have hdim : topologicalKrullDim Fib = (1 : WithBot ℕ∞) :=
    topologicalKrullDim_eq_of_open_cover O hOo hOcov 1 (fun b => by
      fin_cases b
      · exact (topologicalKrullDim_of_homeomorph e1).trans (topologicalKrullDim_poly K)
      · exact (topologicalKrullDim_of_homeomorph e2).trans (topologicalKrullDim_poly K))
  have hOinter : (O 0 ∩ O 1).Nonempty := by
    let genP : PrimeSpectrum (Polynomial K) := ⟨⊥, Ideal.isPrime_bot⟩
    let Q0 := (polyFiberHomeo k P).symm genP
    let x0 : schX k := (UX k r₁).ι ((UXIso k r₁).inv Q0.1)
    have hxr1 : x0 ∈ UX k r₁ := ((UXIso k r₁).inv Q0.1).2
    have hhom : (UXIso k r₁).hom ⟨x0, hxr1⟩ = Q0.1 := by
      change ((UXIso k r₁).inv ≫ (UXIso k r₁).hom) Q0.1 = Q0.1; rw [Iso.inv_hom_id]; rfl
    have hfx0 : fMor k x0 = y := by
      rw [fMor_apply_chart k r₁ x0 hxr1]
      have hQ : PrimeSpectrum.comap (fPoly k r₁).toRingHom ((UXIso k r₁).hom ⟨x0, hxr1⟩) = P := by
        rw [hhom, hfp1]; exact Q0.2
      unfold fChart
      generalize fIdx r₁ = ir at hidx1 ⊢; subst hidx1
      exact (congr_arg (fun q => (UY k 2 ir).ι ((UYIso k 2 ir).inv q)) hQ).trans hy_rep.symm
    have hx2_not : MvPolynomial.X 2 ∉ Q0.1.asIdeal := fun hmem => by
      have h1 : polyFiberMap k P (MvPolynomial.X 2) = 0 := by
        rw [show Q0.1 = PrimeSpectrum.comap (polyFiberMap k P) genP from
          polyFiberHomeo_symm_val k P genP] at hmem
        exact hmem
      simp [polyFiberMap] at h1
    have hxr2 : x0 ∈ UX k r₂ := fun hmem => by
      change monoX k (vert r₂) ∈ x0.asHomogeneousIdeal.toIdeal at hmem
      rw [chart_monoX_mem_iff k r₁ x0 hxr1 (vert r₂), hhom, monomial_mem_spec_iff] at hmem
      obtain ⟨j, hj, hxj⟩ := hmem
      change 0 < (invEdge r₁ (mTail (vert r₂) - (degM (vert r₂) : ℤ) • mTail (vert r₁)) j).toNat
        at hj
      rw [vert_deg r₂, Nat.cast_one, one_smul, htrans] at hj
      fin_cases j <;> simp at hj
      exact hx2_not hxj
    exact ⟨⟨x0, hfx0⟩, hxr1, hxr2⟩
  have hO0c : _root_.IsConnected (O 0) :=
    isConnected_iff_connectedSpace.mpr ((Homeomorph.connectedSpace_iff e1).mpr inferInstance)
  have hO1c : _root_.IsConnected (O 1) :=
    isConnected_iff_connectedSpace.mpr ((Homeomorph.connectedSpace_iff e2).mpr inferInstance)
  have huniv : O 0 ∪ O 1 = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨b, hb⟩ := hOcov z; fin_cases b
    · exact Or.inl hb
    · exact Or.inr hb
  have hconnFib : ConnectedSpace Fib := by
    have hu : _root_.IsConnected (Set.univ : Set Fib) :=
      huniv ▸ ⟨hO0c.1.mono Set.subset_union_left, hO0c.2.union' hOinter hO1c.2⟩
    exact { isPreconnected_univ := hu.2, toNonempty := ⟨hu.1.choose⟩ }
  exact ⟨(Homeomorph.connectedSpace_iff ((fMor k).fiberHomeo y)).mpr hconnFib, hdim⟩

private lemma fMor_connected_fibers (y : schY k) : ConnectedSpace ((fMor k).fiber y) := by
  rcases y_eq_y0_or_mem_UY12 k y with rfl | hy1 | hy2
  · exact fiber_y0_connected k
  · have hfp : ∀ r : Fin 8, r = 3 ∨ r = 6 → (fPoly k r).toRingHom = incl23 k := by
      rintro r (rfl | rfl) <;> apply MvPolynomial.ringHom_ext
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
    exact (fiber_away_props k 1 3 6 rfl rfl (hfp 3 (Or.inl rfl)) (hfp 6 (Or.inr rfl))
      (by ext j; fin_cases j <;> simp [invEdge, mTail, vert, mkM]) y hy1
      (fun x hfx => (preimage_UY12_subset k x).1 (hfx ▸ hy1))).1
  · have hfp : ∀ r : Fin 8, r = 4 ∨ r = 7 → (fPoly k r).toRingHom = incl23 k := by
      rintro r (rfl | rfl) <;> apply MvPolynomial.ringHom_ext
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
    exact (fiber_away_props k 2 4 7 rfl rfl (hfp 4 (Or.inl rfl)) (hfp 7 (Or.inr rfl))
      (by ext j; fin_cases j <;> simp [invEdge, mTail, vert, mkM]) y hy2
      (fun x hfx => (preimage_UY12_subset k x).2 (hfx ▸ hy2))).1

private lemma excE_isPrimeDivisor : IsPrimeDivisor (schX k) (excE k) := by
  obtain ⟨hc, hi, hd⟩ := excE_props k
  exact ⟨hc, hi, by rw [hd, (schX_props k).2.2]; rfl⟩

private lemma excE_isExceptional : IsExceptionalDivisor (fMor k) (excE k) := by
  refine ⟨excE_isPrimeDivisor k, ?_⟩
  rw [fMor_image_excE, (isClosed_singleton_y0 k).closure_eq, topologicalKrullDim_singleton,
    (projSpace_props k 2).2.2, zero_add]
  exact le_refl _

private lemma excE_unique (D : Set (schX k)) (hD : IsExceptionalDivisor (fMor k) D) :
    D = excE k := by
  obtain ⟨⟨hDc, hDi, hDdim1⟩, hDcod⟩ := hD
  rw [(schX_props k).2.2] at hDdim1
  have hDdim : topologicalKrullDim D = (2 : WithBot ℕ∞) := by
    cases hd : topologicalKrullDim D with
    | bot => rw [hd] at hDdim1; simp at hDdim1
    | coe v =>
      cases v with
      | top =>
        rw [hd] at hDdim1
        have h1 : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) = ((3 : ℕ∞) : WithBot ℕ∞) := hDdim1
        exact False.elim (by have h2 := WithBot.coe_inj.mp h1; simp at h2)
      | coe n =>
        rw [hd] at hDdim1
        have h1 : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) := hDdim1
        have h2 : ((n + 1 : ℕ) : ℕ∞) = ((3 : ℕ) : ℕ∞) := WithBot.coe_inj.mp h1
        have hn : n + 1 = 3 := Nat.cast_injective h2
        have hn2 : n = 2 := by omega
        subst hn2; rfl
  rw [(projSpace_props k 2).2.2] at hDcod
  let Z : Set (schY k) := closure (fMor k '' D)
  let fFn : ↥(schX k) → ↥(schY k) := ⇑(fMor k)
  have hZi : IsIrreducible Z :=
    (hDi.image fFn (fMor k).continuous.continuousOn).closure
  have hZdim : topologicalKrullDim Z ≤ 0 := by
    cases hz : topologicalKrullDim Z with
    | bot => exact bot_le
    | coe v =>
      cases v with
      | top =>
        rw [hz] at hDcod
        have h1 : ((⊤ + 2 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := hDcod
        exact False.elim (by have h2 := WithBot.coe_le_coe.mp h1; simp at h2)
      | coe n =>
        rw [hz] at hDcod
        have h1 : (((n + 2 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((2 : ℕ) : ℕ∞) : WithBot ℕ∞) := hDcod
        have h2 : ((n + 2 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp h1
        have hn : n + 2 ≤ 2 := ENat.natCast_le_natCast.mp h2
        have hn0 : n = 0 := by omega
        subst hn0; exact le_refl _
  obtain ⟨y, hy⟩ := eq_singleton_of_irred_closed_dim_le_zero isClosed_closure hZi hZdim
  have hDsub : D ⊆ fMor k ⁻¹' {y} := fun x hx => by
    have h1 : fMor k x ∈ Z := subset_closure (Set.mem_image_of_mem fFn hx)
    have hZ : Z = {y} := hy
    rw [hZ] at h1; exact h1
  have sub_dim_le : ∀ {S T : Set (schX k)}, S ⊆ T →
      topologicalKrullDim S ≤ topologicalKrullDim T := fun {S T} hST => by
    let emb : S → T := fun z => ⟨z.1, hST z.2⟩
    have hemb : Topology.IsEmbedding emb :=
      { eq_induced := by
          rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]; rfl
        injective := fun _ _ hab => Subtype.ext (congr_arg (fun t : T => t.1) hab) }
    rw [topologicalKrullDim_of_homeomorph hemb.toHomeomorph]
    exact topologicalKrullDim_subspace_le T (Set.range emb)
  rcases y_eq_y0_or_mem_UY12 k y with rfl | hy1 | hy2
  · rw [fiber_y0_eq] at hDsub
    rcases preirred_closed_union hDi.2 (excE_props k).1 (curveL_props k).1 hDsub with hDE | hDL
    · exact eq_of_irred_closed_subset_of_dim_eq hDc hDi (excE_props k).2.1 hDE 2
        hDdim (excE_props k).2.2
    · exfalso
      have hle := sub_dim_le hDL
      rw [hDdim, (curveL_props k).2.2] at hle
      have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
      omega
  · exfalso
    have hfp : ∀ r : Fin 8, r = 3 ∨ r = 6 → (fPoly k r).toRingHom = incl23 k := by
      rintro r (rfl | rfl) <;> apply MvPolynomial.ringHom_ext
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
    have hfd := (fiber_away_props k 1 3 6 rfl rfl (hfp 3 (Or.inl rfl)) (hfp 6 (Or.inr rfl))
      (by ext j; fin_cases j <;> simp [invEdge, mTail, vert, mkM]) y hy1
      (fun x hfx => (preimage_UY12_subset k x).1 (hfx ▸ hy1))).2
    have hle := sub_dim_le hDsub
    rw [hDdim, hfd] at hle
    have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
    omega
  · exfalso
    have hfp : ∀ r : Fin 8, r = 4 ∨ r = 7 → (fPoly k r).toRingHom = incl23 k := by
      rintro r (rfl | rfl) <;> apply MvPolynomial.ringHom_ext
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
      · intro c; simp [fPoly, incl23_C k]
      · intro j; fin_cases j <;> simp [fPoly, incl23_X k]
    have hfd := (fiber_away_props k 2 4 7 rfl rfl (hfp 4 (Or.inl rfl)) (hfp 7 (Or.inr rfl))
      (by ext j; fin_cases j <;> simp [invEdge, mTail, vert, mkM]) y hy2
      (fun x hfx => (preimage_UY12_subset k x).2 (hfx ▸ hy2))).2
    have hle := sub_dim_le hDsub
    rw [hDdim, hfd] at hle
    have hbad : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
    omega

end ToricScheme

/-! ### Section 6: Refutation of the statement in every universe `u` -/

end OMA

open AlgebraicGeometry CategoryTheory OMA OMA.S_mo_448252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448252.main) := by
  intro hmain
  let k := AlgebraicClosure (ULift ℚ)
  have _ : CharZero k := ⟨fun a b hab => by
    have h1 : algebraMap (ULift ℚ) k (a : ULift ℚ) =
        algebraMap (ULift ℚ) k (b : ULift ℚ) := by simpa only [map_natCast] using hab
    have h2 : (a : ULift ℚ) = (b : ULift ℚ) :=
      (algebraMap (ULift ℚ) k).injective h1
    exact Nat.cast_injective (R := ℚ) (congr_arg ULift.down h2)⟩
  have hX := schX_props k
  have hY := projSpace_props k 2
  obtain ⟨Y', pY', g, h, hY'var, _, hhp, hgh, hbir, hno⟩ :=
    hmain k (schX k) (schY k) (pX k) (pY k) (fMor k) (excE k)
      hX.1 hY.1 hX.2.1 (fMor_over_k k) (fMor_surjective k) (fMor_connected_fibers k)
      (excE_isExceptional k) (excE_unique k)
  let s : schY k ⟶ Y' := σMor k ≫ g
  have hsh : s ≫ h = 𝟙 (schY k) := by simp only [s, Category.assoc, hgh, σMor_comp_fMor]
  have _ : AlgebraicGeometry.IsIntegral (schY k) := hY.1.1
  have _ : AlgebraicGeometry.IsIntegral Y' := hY'var.1
  have hhs : h ≫ s = 𝟙 Y' :=
    birational_isIso_of_section k (pY k) pY' hY'var.2.2 h s hhp hsh hbir
  let sIso : schY k ≅ Y' := { hom := s, inv := h, hom_inv_id := hsh, inv_hom_id := hhs }
  let sh : schY k ≃ₜ Y' := schemeIsoToHomeo sIso
  have hfg : g = fMor k ≫ s := by
    calc g = g ≫ 𝟙 Y' := (Category.comp_id g).symm
      _ = g ≫ h ≫ s := by rw [hhs]
      _ = (g ≫ h) ≫ s := (Category.assoc g h s).symm
      _ = fMor k ≫ s := by rw [hgh]
  have hgE : g '' excE k = {s (y0 k)} := by
    have hfn : (⇑g : ↥(schX k) → ↥Y') = ⇑s ∘ ⇑(fMor k) := by
      ext x; rw [hfg]; exact Scheme.Hom.comp_apply (fMor k) s x
    rw [hfn, Set.image_comp, fMor_image_excE, Set.image_singleton]
  have hcl_s : IsClosed ({s (y0 k)} : Set Y') := by
    have h1 : ({s (y0 k)} : Set Y') = sh '' {y0 k} := (Set.image_singleton (f := sh) (a :=
      y0 k)).symm
    rw [h1]
    exact sh.isClosed_image.mpr (isClosed_singleton_y0 k)
  have hdimY' : topologicalKrullDim Y' = (2 : WithBot ℕ∞) :=
    (topologicalKrullDim_of_homeomorph sh.symm).trans hY.2.2
  have hgExc : IsExceptionalDivisor g (excE k) := by
    refine ⟨excE_isPrimeDivisor k, ?_⟩
    rw [hgE, hcl_s.closure_eq, topologicalKrullDim_singleton, hdimY', zero_add]
  exact hno (excE k) hgExc
