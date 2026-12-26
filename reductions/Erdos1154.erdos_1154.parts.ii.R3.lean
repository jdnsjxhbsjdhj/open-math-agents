import FormalConjectures.ErdosProblems.«1154»
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

-- Reduction Erdos1154.erdos_1154.parts.ii.R3 of Erdős Problem 1154 — ii
-- Credit: @Ethant35

/-!
# A category bound and a covering obstruction for the field spectrum

For a fixed dimension a, use an uncountable cardinal κ. Suppose that on
every nonempty closed subspace of Baire space, a closed cover by fewer than
κ sets has a member of nonempty relative interior. Suppose also that κ sets
of dimension below a suffice to capture all subfields of size κ and
dimension below a. Capture means that one of the sets contains the
subfield up to fewer than κ exceptions.

H1 isolates a countable geometric lemma. Under the two cardinal conditions,
the proof below lifts it to all families of size less than κ, then uses
a recursion of length κ. If no exact field exists, each generator can
be chosen distinct and each small set avoided at κ many stages. The size
at each proper initial segment is bounded by its generators. This works
also for singular κ.
At κ equal to the continuum, all Borel sets of dimension below a can be
listed and they suffice, even without exceptions. H2 therefore concerns only
the case where a nonempty closed subspace of Baire space has a closed cover
of size below the continuum with all relative interiors empty and every
admissible smaller κ fails the capture condition.

The steps make no additional set-theoretic assumptions. The unrestricted
spectrum and the reported independence claim remain outside this proof.
Related work includes R. D. Mauldin, DOI 10.1017/S0305004116000207, and the
category hypothesis in aiXiv:2612.00764.
-/

namespace OMA.R_Erdos1154_erdos_1154_parts_ii_R3

open Set MeasureTheory TopologicalSpace Polynomial
open scoped Cardinal ENNReal NNReal Topology Polynomial

/-- A G-delta set that contains simultaneous images for every countable
list of nonconstant rational functions on a set of dimension at least a. -/
def H1 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1, ∃ D : Set ℝ, IsGδ D ∧ dimH D ≤ a ∧
    ∀ p q : ℕ → ℝ[X], (∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) →
      a ≤ dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ D}

/-- The remaining case. For every admissible κ, every list of κ sets of
dimension below a has a subfield of dimension below a and size κ
with κ points outside each set on the list. -/
def H2 : Prop :=
  ∀ a ∈ Ioo (0 : ℝ≥0∞) 1,
    (∃ K : Set (ℕ → ℕ), IsClosed K ∧ K.Nonempty ∧
      ∃ I : Type, #I < 𝔠 ∧ ∃ T : I → Set K, (∀ i, IsClosed (T i)) ∧
        (∀ z, ∃ i, z ∈ T i) ∧ (∀ i, interior (T i) = ∅)) →
    (∀ κ : Cardinal.{0}, ℵ₀ < κ → κ < 𝔠 →
      (∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
        ∀ I : Type, #I < κ → ∀ T : I → Set K,
        (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty) →
      ∀ E : κ.ord.ToType → Set ℝ, (∀ i, dimH (E i) < a) →
        ∃ F : Subfield ℝ, #F = κ ∧ dimH (F : Set ℝ) < a ∧
          ∀ i, #↥((F : Set ℝ) \ E i) = κ) →
    ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a

lemma closed_reflection {κ : Cardinal.{0}} (hcat :
    ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < κ → ∀ T : I → Set K,
      (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty)
    {I : Type} (hi : #I < κ) (T : I → Set (ℕ → ℕ))
    (hT : ∀ i, IsClosed (T i)) (hcov : ∀ x, ∃ i, x ∈ T i) :
    ∃ C : Set I, C.Countable ∧ ∀ x, ∃ i ∈ C, x ∈ T i := by
  classical
  let Good := {s : Set (ℕ → ℕ) // IsOpen s ∧
    ∃ C : Set I, C.Countable ∧ ∀ x ∈ s, ∃ i ∈ C, x ∈ T i}
  let V (s : Good) := s.val
  let U := ⋃ s, V s
  have ho : IsOpen U := isOpen_iUnion (fun s => s.property.1)
  obtain ⟨S,hS,hunion⟩ := isOpen_iUnion_countable V (fun s => s.property.1)
  choose c hc hcc using (fun s : Good => s.property.2)
  let C := ⋃ s ∈ S, c s
  have hC : C.Countable := hS.biUnion (fun s _ => hc s)
  have hU : ∀ x ∈ U, ∃ i ∈ C, x ∈ T i := by
    intro x hx
    change x ∈ ⋃ s, V s at hx
    rw [← hunion] at hx
    obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,his,hxi⟩ := hcc s x hxs
    exact ⟨i,mem_iUnion₂.mpr ⟨s,hs,his⟩,hxi⟩
  refine ⟨C,hC,fun x => hU x ?_⟩
  by_contra hn
  let K := Uᶜ
  let F (i : I) : Set K := Subtype.val ⁻¹' T i
  have hF : ∀ i, IsClosed (F i) := fun i => (hT i).preimage continuous_subtype_val
  obtain ⟨i,z,hz⟩ := hcat K ho.isClosed_compl ⟨x,hn⟩ I hi F hF (fun z => hcov z.val)
  obtain ⟨W,hW,hpre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F i))
  have hgood : ∀ y ∈ W, ∃ j ∈ insert i C, y ∈ T j := by
    intro y hy
    by_cases hu : y ∈ U
    · obtain ⟨j,hj,hj'⟩ := hU y hu
      exact ⟨j,mem_insert_of_mem _ hj,hj'⟩
    · let w : K := ⟨y,hu⟩
      have hw : w ∈ interior (F i) := by rw [← hpre]; exact hy
      exact ⟨i,mem_insert i C,(show w ∈ F i from interior_subset hw)⟩
  let s : Good := ⟨W,hW,insert i C,hC.insert _,hgood⟩
  have hw : z.val ∈ W := by
    rw [← hpre] at hz
    exact hz
  exact z.property (mem_iUnion.mpr ⟨s,hw⟩)


/-- If an intersection of fewer than κ many G-delta sets lies inside a Borel
set, a countable subfamily of the same intersection already witnesses this. -/
lemma gdelta_reflection {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcat :
    ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < κ → ∀ T : I → Set K,
      (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty)
    {I : Type} (hi : #I < κ) (V : I → Set ℝ) (hv : ∀ i, IsGδ (V i))
    {E : Set ℝ} (he : MeasurableSet E) (hsub : (⋂ i, V i) ⊆ E) :
    ∃ S : Set I, S.Countable ∧ (⋂ i ∈ S, V i) ⊆ E := by
  classical
  have ha := he.compl.analyticSet
  rw [AnalyticSet] at ha
  rcases ha with he' | ⟨f,hf,hr⟩
  · refine ⟨∅,countable_empty,?_⟩
    have heq : E = univ := by simpa using congrArg (fun s : Set ℝ => sᶜ) he'
    rw [heq]
    exact subset_univ _
  choose O hO hV using (fun i => (hv i).eq_iInter_nat)
  let T (p : I × ℕ) := f ⁻¹' (O p.1 p.2)ᶜ
  have hT : ∀ p, IsClosed (T p) := fun p => (hO _ _).isClosed_compl.preimage hf
  have hc : ∀ x, ∃ p, x ∈ T p := by
    intro x
    by_contra! hn
    have hx : f x ∈ Eᶜ := hr ▸ mem_range_self x
    apply hx
    apply hsub
    refine mem_iInter.mpr (fun i => ?_)
    rw [hV i]
    refine mem_iInter.mpr (fun n => ?_)
    by_contra h
    exact hn (i,n) h
  have hcard : #(I × ℕ) < κ := by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat]
    exact Cardinal.mul_lt_of_lt hκ.le hi hκ
  obtain ⟨S,hS,hsc⟩ := closed_reflection hcat hcard T hT hc
  refine ⟨Prod.fst '' S,hS.image _,?_⟩
  intro y hy
  by_contra he'
  have hr' : y ∈ range f := by rw [hr]; exact he'
  obtain ⟨x,rfl⟩ := hr'
  obtain ⟨p,hps,hxp⟩ := hsc x
  have hv' := mem_iInter₂.mp hy p.1 (mem_image_of_mem _ hps)
  rw [hV p.1] at hv'
  exact hxp (mem_iInter.mp hv' p.2)

/-- Countable lower bounds on dimension lift through G-delta intersections. -/
lemma dim_reflection {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcat :
    ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < κ → ∀ T : I → Set K,
      (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty)
    {I : Type} (hi : #I < κ) (V : I → Set ℝ) (hv : ∀ i, IsGδ (V i)) :
    ∃ S : Set I, S.Countable ∧ dimH (⋂ i ∈ S, V i) = dimH (⋂ i, V i) := by
  classical
  let K := ⋂ i, V i
  obtain ⟨E,hE,hKE,hde⟩ : ∃ E : Set ℝ, MeasurableSet E ∧ K ⊆ E ∧ dimH E ≤ dimH K := by
    by_cases ht : dimH K = ⊤
    · exact ⟨univ,MeasurableSet.univ,subset_univ _,ht ▸ le_top⟩
    obtain ⟨u,_,hu,hlim⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.mpr ht)
    have hex (n : ℕ) : ∃ B : Set ℝ, MeasurableSet B ∧ K ⊆ B ∧ dimH B < u n := by
      obtain ⟨b,hb,hbu⟩ := exists_between (hu n).1
      have hbt : b ≠ ⊤ := hbu.ne_top
      lift b to ℝ≥0 using hbt
      let B := toMeasurable μH[b] K
      have hz : μH[b] B = 0 := (measure_toMeasurable K).trans (hausdorffMeasure_of_dimH_lt hb)
      exact ⟨B,measurableSet_toMeasurable _ _,subset_toMeasurable _ _,
        (dimH_le_of_hausdorffMeasure_ne_top (by rw [hz]; simp)).trans_lt hbu⟩
    choose B hB hK hBu using hex
    exact ⟨⋂ n, B n, MeasurableSet.iInter hB, subset_iInter hK,
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
        (fun n => (dimH_mono (iInter_subset B n)).trans (hBu n).le)⟩
  obtain ⟨S,hS,hs⟩ := gdelta_reflection hκ hcat hi V hv hE hKE
  refine ⟨S,hS,le_antisymm ((dimH_mono hs).trans hde) (dimH_mono ?_)⟩
  exact fun x hx => mem_iInter₂.mpr (fun i _ => mem_iInter.mp hx i)

-- Credit: @josephabickel and the upstream Mauldin formalization.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos1154.erdos_1154.parts.ii.R1.H2.R1.H1.lean#L23-L1320 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1154.erdos_1154.variants.continuumHypothesis_field.lean (via LTS Wiki)
theorem quotient_representation (F : Subfield ℝ) (x y : ℝ) (hy : y ∈ Subfield.closure (insert x (F : Set ℝ))) :
    ∃ p q : F[X], y = (p.map F.subtype).eval x / (q.map F.subtype).eval x := by
  have hrange : range (algebraMap F ℝ) = (F : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact u.2
    · intro h
      exact ⟨⟨z, h⟩, rfl⟩
  have he : (IntermediateField.adjoin F ({x} : Set ℝ)).toSubfield = Subfield.closure (insert x (F : Set ℝ)) := by
    rw [IntermediateField.adjoin_toSubfield, hrange]
    congr 1
    ext z
    simp
  have hmem : y ∈ IntermediateField.adjoin F ({x} : Set ℝ) :=
    show y ∈ (IntermediateField.adjoin F ({x} : Set ℝ)).toSubfield from he.symm ▸ hy
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff F y).mp hmem
  exact ⟨p, q, by simpa only [Polynomial.aeval_def, Polynomial.eval_map, Subfield.algebraMap_ofSubfield] using h⟩

private theorem ratio_mem_of_proportional (F : Subfield ℝ) (p q : F[X]) (x : ℝ)
    (hq : q ≠ 0) {c : ℝ} (hp : p.map F.subtype = Polynomial.C c * q.map F.subtype) :
    (p.map F.subtype).eval x / (q.map F.subtype).eval x ∈ F := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, q.coeff i ≠ 0 := by
    by_contra! h
    exact hq (Polynomial.ext (fun i => by simpa using h i))
  have hc := congrArg (fun r : ℝ[X] => r.coeff i) hp
  simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
  have hqi : F.subtype (q.coeff i) ≠ 0 := fun h => hi (F.subtype.injective (h.trans F.subtype.map_zero.symm))
  have hcF : c ∈ F := by
    have he : F.subtype (p.coeff i) / F.subtype (q.coeff i) = c := (div_eq_iff hqi).mpr hc
    rw [← he]
    exact F.div_mem (p.coeff i).2 (q.coeff i).2
  rw [hp, Polynomial.eval_mul, Polynomial.eval_C]
  by_cases he : (q.map F.subtype).eval x = 0
  · simp [he]
  · rwa [mul_div_cancel_right₀ _ he]

lemma rational_isGδ {D : Set ℝ} (hD : IsGδ D) (p q : ℝ[X]) :
    IsGδ {x : ℝ | p.eval x / q.eval x ∈ D} := by
  let U := {x : ℝ | q.eval x ≠ 0}
  let f : ℝ → ℝ := fun x => p.eval x / q.eval x
  have ho : IsOpen U := isOpen_ne_fun q.continuous continuous_const
  have hf : ContinuousOn f U :=
    p.continuous.continuousOn.div q.continuous.continuousOn (fun _ h => h)
  have hu : IsGδ (U ∩ f ⁻¹' D) := by
    obtain ⟨O,hO,h⟩ := hD.eq_iInter_nat
    rw [h,preimage_iInter, inter_iInter]
    exact IsGδ.iInter_of_isOpen (fun n => hf.isOpen_inter_preimage ho (hO _))
  by_cases hz : 0 ∈ D
  · have he : {x : ℝ | p.eval x / q.eval x ∈ D} = (U ∩ f ⁻¹' D) ∪ Uᶜ := by
      ext x
      by_cases h : q.eval x = 0 <;> simp [U,f,h,hz]
    rw [he]
    exact hu.union ho.isClosed_compl.isGδ
  · have he : {x : ℝ | p.eval x / q.eval x ∈ D} = U ∩ f ⁻¹' D := by
      ext x
      by_cases h : q.eval x = 0 <;> simp [U,f,h,hz]
    rwa [he]

/-- Countable lists suffice because the dimension of the full intersection
is attained on a countable sublist. -/
lemma common_many {D : Set ℝ} {a : ℝ≥0∞} (hD : IsGδ D)
    (hl :
    ∀ p q : ℕ → ℝ[X], (∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) →
      a ≤ dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ D}) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ)
    (hcat :
    ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < κ → ∀ T : I → Set K,
      (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty)
    {I : Type} [Nonempty I] (hi : #I < κ)
    (P Q : I → ℝ[X]) (hn : ∀ i, Q i ≠ 0 ∧ ∀ c : ℝ, P i ≠ Polynomial.C c * Q i) :
    a ≤ dimH {x : ℝ | ∀ i, (P i).eval x / (Q i).eval x ∈ D} := by
  classical
  let V (i : I) := {x : ℝ | (P i).eval x / (Q i).eval x ∈ D}
  have hv : ∀ i, IsGδ (V i) := fun i => rational_isGδ hD _ _
  obtain ⟨S,hS,hs⟩ := dim_reflection hκ hcat hi V hv
  let i₀ := Classical.arbitrary I
  obtain ⟨e,he⟩ := (hS.insert i₀).exists_eq_range (insert_nonempty _ _)
  have hsub : {x : ℝ | ∀ n, (P (e n)).eval x / (Q (e n)).eval x ∈ D} ⊆ ⋂ i ∈ S, V i := by
    intro x hx
    refine mem_iInter₂.mpr (fun i his => ?_)
    have h : i ∈ insert i₀ S := mem_insert_of_mem _ his
    rw [he] at h
    obtain ⟨n,rfl⟩ := h
    exact hx n
  have heq : {x : ℝ | ∀ i, (P i).eval x / (Q i).eval x ∈ D} = ⋂ i, V i := by
    ext x
    simp [V]
  rw [heq,← hs]
  exact (hl (P ∘ e) (Q ∘ e) (fun i => hn (e i))).trans (dimH_mono hsub)

-- Adapted from @josephabickel to support arbitrary subfields of size below κ.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/proofs/Erdos1154.erdos_1154.parts.ii.R1.H2.R1.H1.lean#L100-L123 (via LTS Wiki)
lemma extend_small {D : Set ℝ} {a : ℝ≥0∞} (hD : IsGδ D)
    (hl :
    ∀ p q : ℕ → ℝ[X], (∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ Polynomial.C c * q n) →
      a ≤ dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈ D}) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ)
    (hcat :
    ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < κ → ∀ T : I → Set K,
      (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty)
    (F : Subfield ℝ) (hF : #F < κ) {E : Set ℝ} (hE : dimH E < a) :
    ∃ x ∉ E, (Subfield.closure (insert x (F : Set ℝ)) : Set ℝ) ⊆ (F : Set ℝ) ∪ D := by
  classical
  let I := {p : F[X] × F[X] // p.2 ≠ 0 ∧
    ∀ c : ℝ, p.1.map F.subtype ≠ Polynomial.C c * p.2.map F.subtype}
  let P (p : I) := p.val.1.map F.subtype
  let Q (p : I) := p.val.2.map F.subtype
  have hpoly : #(F[X]) < κ := Polynomial.cardinalMk_le_max.trans_lt (max_lt hF hκ)
  have hpp : #(F[X] × F[X]) < κ := by
    rw [Cardinal.mk_prod,Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hκ.le hpoly hpoly
  have hi : #I < κ := (Cardinal.mk_subtype_le _).trans_lt hpp
  let : Nonempty I := by
    refine ⟨⟨(Polynomial.X, 1), one_ne_zero, fun c h => ?_⟩⟩
    have hh := congrArg (fun p : ℝ[X] => p.coeff 1) h
    simp at hh
  have hn : ∀ i, Q i ≠ 0 ∧ ∀ c : ℝ, P i ≠ Polynomial.C c * Q i := by
    intro i
    refine ⟨?_,i.property.2⟩
    intro he
    exact i.property.1 (Polynomial.map_injective F.subtype Subtype.val_injective (by simpa [Q] using he))
  have hK := common_many hD hl hκ hcat hi P Q hn
  obtain ⟨x,hx,hxE⟩ := not_subset.mp
    (show ¬ {x : ℝ | ∀ i, (P i).eval x / (Q i).eval x ∈ D} ⊆ E
      from fun h => hE.not_ge (hK.trans (dimH_mono h)))
  refine ⟨x,hxE, fun y hy => ?_⟩
  obtain ⟨p,q,rfl⟩ := quotient_representation F x y hy
  by_cases hq : q = 0
  · left
    simp [hq]
  by_cases hc : ∃ c : ℝ, p.map F.subtype = Polynomial.C c * q.map F.subtype
  · obtain ⟨c,hc⟩ := hc
    exact Or.inl (ratio_mem_of_proportional F p q x hq hc)
  · exact Or.inr (hx ⟨(p,q),hq,fun c he => hc ⟨c,he⟩⟩)

-- Directed-union lemma adapted from @Alewawa.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c2357d636d71591db4ce3aa52ff817c2a71451/reductions/Erdos1154.erdos_1154.parts.ii.R1.H2.R1.lean#L44-L54 (via LTS Wiki)
lemma sup_subset {I : Type} [LinearOrder I] {F : I → Subfield ℝ}
    (hF : Monotone F) {D : Set ℝ}
    (h : ∀ i, (F i : Set ℝ) ⊆ (↑(⊥ : Subfield ℝ) : Set ℝ) ∪ D) :
    (↑(⨆ i, F i) : Set ℝ) ⊆ (↑(⊥ : Subfield ℝ) : Set ℝ) ∪ D := by
  cases isEmpty_or_nonempty I
  · rw [iSup_of_empty]
    exact subset_union_left
  · rw [Subfield.coe_iSup_of_directed hF.directed_le]
    exact iUnion_subset h

set_option maxHeartbeats 450000 in
/-- Build the field by adjoining one generator at each stage. Bounding the
cardinality by the generators avoids any regularity assumption on κ. -/
theorem diagonalize {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) {D : Set ℝ} {a : ℝ≥0∞}
    (hd : dimH D ≤ a)
    (E : κ.ord.ToType → Set ℝ)
    (hE : ∀ i, dimH (E i) < a)
    (hn : ¬ ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a)
    (hex : ∀ F : Subfield ℝ, #F < κ → ∀ B : Set ℝ, dimH B < a →
      ∃ x ∉ B, (Subfield.closure (insert x (F : Set ℝ)) : Set ℝ) ⊆ (F : Set ℝ) ∪ D) :
    ∃ F : Subfield ℝ, #F = κ ∧ dimH (F : Set ℝ) < a ∧
      ∀ i, #↥((F : Set ℝ) \ E i) = κ := by
  classical
  let I := κ.ord.ToType
  have hsmall (i : I) : #(Iio i) < κ := by
    have h : #I = κ := Cardinal.mk_ord_toType _
    exact (Cardinal.mk_Iio_lt i (by rw [h,Ordinal.type_toType])).trans_eq h
  let prior (i : I) (prev : ∀ j : I, j < i → ℝ) :=
    Subfield.closure (range (fun j : Iio i => prev j j.property))
  have hprior (i : I) (p : ∀ j : I, j < i → ℝ) : #(prior i p) < κ :=
    (Subfield.cardinalMk_closure_le_max _).trans_lt
      (max_lt (Cardinal.mk_range_le.trans_lt (hsmall i)) hκ)
  have hI : #I = κ := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ : Nonempty (I ≃ I × I) := Cardinal.eq.mp (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,hI,Cardinal.mul_eq_self hκ.le])
  have hstep (i : I) (p : ∀ j : I, j < i → ℝ) :
      ∃ x ∉ E (e i).1, (dimH (prior i p : Set ℝ) < a → x ∉ prior i p) ∧
        (Subfield.closure (insert x (prior i p : Set ℝ)) : Set ℝ) ⊆ (prior i p : Set ℝ) ∪ D := by
    by_cases h : dimH (prior i p : Set ℝ) < a
    · obtain ⟨x,hx,hsub⟩ := hex _ (hprior i p) (E (e i).1 ∪ (prior i p : Set ℝ))
        (by rw [dimH_union]; exact max_lt (hE _) h)
      exact ⟨x,fun h => hx (Or.inl h),fun _ h => hx (Or.inr h),hsub⟩
    · obtain ⟨x,hx,hsub⟩ := hex _ (hprior i p) _ (hE (e i).1)
      exact ⟨x,hx,fun h' => (h h').elim,hsub⟩
  choose step havoid hfresh hnext using hstep
  let x : I → ℝ := wellFounded_lt.fix step
  let K (i : I) := Subfield.closure (x '' Iic i)
  let P (i : I) := prior i (fun j _ => x j)
  have hx (i : I) : x i = step i (fun j _ => x j) :=
    WellFounded.fix_eq _ _ _
  have hmem (i : I) : x i ∈ K i :=
    Subfield.subset_closure (mem_image_of_mem x (mem_Iic.mpr le_rfl))
  have hmono : Monotone K := fun _ _ h =>
    Subfield.closure_mono (image_mono (Iic_subset_Iic.mpr h))
  have hKP (i : I) : K i ≤ Subfield.closure (insert (x i) (P i : Set ℝ)) := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rcases (mem_Iic.mp hj).eq_or_lt with h | h
    · subst j
      exact Subfield.subset_closure (mem_insert _ _)
    · exact Subfield.subset_closure (Or.inr (Subfield.subset_closure
        (mem_range.mpr ⟨(⟨j,h⟩ : Iio i),rfl⟩)))
  let W := (↑(⊥ : Subfield ℝ) : Set ℝ) ∪ D
  have hK : ∀ i, (K i : Set ℝ) ⊆ W := by
    intro i
    let wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    refine wf.induction (C := fun j => (K j : Set ℝ) ⊆ W) i ?_
    intro i ih
    have hle : P i ≤ ⨆ j : Iio i, K j.val := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨j,rfl⟩
      exact le_iSup (fun j : Iio i => K j.val) j (hmem j.val)
    have hsub : (P i : Set ℝ) ⊆ W := fun z hz =>
      sup_subset (F := fun j : Iio i => K j.val)
        (fun _ _ h => hmono h) (fun j => ih j.val (mem_Iio.mp j.property)) (hle hz)
    have ha : (Subfield.closure (insert (x i) (P i : Set ℝ)) : Set ℝ) ⊆ (P i : Set ℝ) ∪ D := by
      rw [hx i]
      exact hnext i (fun j _ => x j)
    exact fun z hz => (ha (hKP i hz)).elim (fun h => hsub h) Or.inr
  let L := ⨆ i, K i
  have hh : (L : Set ℝ) ⊆ W := sup_subset hmono hK
  have hbot : dimH (↑(⊥ : Subfield ℝ) : Set ℝ) = 0 := by
    refine Set.Countable.dimH_zero ((countable_range ((↑) : ℚ → ℝ)).mono ?_)
    simpa using SetLike.coe_subset_coe.2 (bot_le : ⊥ ≤ (Rat.castHom ℝ).fieldRange)
  have hW : dimH W ≤ a := by
    unfold W
    rw [dimH_union,hbot,zero_max]
    exact hd
  have hl : dimH (L : Set ℝ) < a :=
    lt_of_le_of_ne ((dimH_mono hh).trans hW) (fun h => hn ⟨L,h⟩)
  have hinj : Function.Injective x := by
    have hne (i j : I) (hij : i < j) : x i ≠ x j := by
      have hpl : P j ≤ L := by
        apply Subfield.closure_le.mpr
        rintro _ ⟨z,rfl⟩
        exact le_iSup K z.val (hmem z.val)
      have hnew : x j ∉ P j := by
        rw [hx j]
        exact hfresh j (fun i _ => x i) ((dimH_mono (show (P j : Set ℝ) ⊆ (L : Set ℝ) from hpl)).trans_lt hl)
      have hold : x i ∈ P j := Subfield.subset_closure (mem_range.mpr ⟨⟨i,hij⟩,rfl⟩)
      exact fun h => hnew (Eq.mp (congrArg (fun z => z ∈ P j) h) hold)
    intro i j hij
    exact le_antisymm (le_of_not_gt (fun h => hne j i h hij.symm))
      (le_of_not_gt (fun h => hne i j h hij))
  have hsize : #L ≤ κ := by
    have hle : L ≤ Subfield.closure (range x) := by
      apply iSup_le
      intro i
      exact Subfield.closure_mono (image_subset_range _ _)
    have hcard : #(Subfield.closure (range x)) ≤ κ :=
      (Subfield.cardinalMk_closure_le_max _).trans
        (max_le (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType _)) hκ.le)
    have hi : #L ≤ #(Subfield.closure (range x)) :=
      Cardinal.mk_le_of_injective (f := fun z : L =>
        (⟨z.val, hle z.property⟩ : Subfield.closure (range x)))
        (fun _ _ h => Subtype.ext (congrArg (fun z : Subfield.closure (range x) => z.val) h))
    exact hi.trans hcard
  have hxL (i : I) : x i ∈ L := le_iSup K i (hmem i)
  have hcard : #L = κ := le_antisymm hsize (by
    rw [← hI]
    exact Cardinal.mk_le_of_injective (f := fun i => (⟨x i,hxL i⟩ : L))
      (fun _ _ h => hinj (congrArg (fun z : L => z.val) h)))
  refine ⟨L,hcard,hl,fun i => ?_⟩
  have hu : #↥((L : Set ℝ) \ E i) ≤ κ :=
    (Cardinal.mk_le_mk_of_subset sdiff_subset).trans hsize
  have ht (j : I) : x (e.symm (i,j)) ∈ (L : Set ℝ) \ E i := by
    refine ⟨hxL _,?_⟩
    have h : x (e.symm (i,j)) ∉ E (e (e.symm (i,j))).1 := by
      rw [hx (e.symm (i,j))]
      exact havoid (e.symm (i,j)) (fun z _ => x z)
    simpa using h
  refine le_antisymm hu (?_ : κ ≤ #↥((L : Set ℝ) \ E i))
  rw [← hI]
  apply Cardinal.mk_le_of_injective
    (f := fun j => (⟨x (e.symm (i,j)), ht j⟩ : ↥((L : Set ℝ) \ E i)))
  intro j j' hj
  exact congrArg Prod.snd (e.symm.injective (hinj
    (congrArg (fun z : ↥((L : Set ℝ) \ E i) => z.val) hj)))

-- The measurable hull and cardinality arguments use @Genbox, with
-- enumeration at the continuum so no continuum hypothesis is required.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/Erdos1154.erdos_1154.variants.continuumHypothesis_field.lean#L30-L67 (via LTS Wiki)
theorem measurable_superset_of_dimH_lt {s : Set ℝ} {a : ℝ≥0∞} (h : dimH s < a) :
    ∃ t : Set ℝ, MeasurableSet t ∧ dimH t < a ∧ s ⊆ t := by
  obtain ⟨b, hsb, hba⟩ := exists_between h
  have hb : b ≠ ⊤ := hba.ne_top
  lift b to ℝ≥0 using hb
  let t := toMeasurable μH[b] s
  have ht : μH[b] t = 0 := (measure_toMeasurable s).trans (hausdorffMeasure_of_dimH_lt hsb)
  exact ⟨t, measurableSet_toMeasurable _ _, (dimH_le_of_hausdorffMeasure_ne_top (by rw [ht]; simp)).trans_lt hba,
    subset_toMeasurable _ _⟩

private theorem cardinal_borel_le : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
  have hbase : #(countableBasis ℝ) ≤ 𝔠 :=
    (Cardinal.le_aleph0_iff_set_countable.mpr (countable_countableBasis ℝ)).trans
      Cardinal.aleph0_le_continuum
  have hB := (isBasis_countableBasis ℝ).borel_eq_generateFrom
  have hm : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (countableBasis ℝ) :=
    (BorelSpace.measurable_eq (α := ℝ)).trans hB
  change #{t : Set ℝ | @MeasurableSet ℝ (inferInstance : MeasurableSpace ℝ) t} ≤ 𝔠
  rw [hm]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hbase

lemma small_enumeration {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ E : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ, (∀ i, dimH (E i) < a) ∧
      ∀ s : Set ℝ, dimH s < a → ∃ i, s ⊆ E i := by
  classical
  let S := {t : Set ℝ // MeasurableSet t ∧ dimH t < a}
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  have hS : #S ≤ #I := by
    have hs : #S ≤ #{t : Set ℝ | MeasurableSet t} :=
      Cardinal.mk_le_of_injective (f := fun t : S => (⟨t.val,t.2.1⟩ : {s : Set ℝ // MeasurableSet s}))
        (fun _ _ h => Subtype.ext (congrArg (fun s : {s : Set ℝ // MeasurableSet s} => s.val) h))
    exact hs.trans (cardinal_borel_le.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hS
  let : Nonempty S := ⟨⟨∅, MeasurableSet.empty, by simpa using ha⟩⟩
  let f : I → S := Function.invFun e
  refine ⟨fun i => (f i).val, fun i => (f i).2.2, ?_⟩
  intro s hs
  obtain ⟨t,ht,htd,hst⟩ := measurable_superset_of_dimH_lt hs
  have hsurj : Function.Surjective f := Function.invFun_surjective e.injective
  obtain ⟨i,hi⟩ := hsurj ⟨t,ht,htd⟩
  exact ⟨i, by change s ⊆ (f i).val; rw [hi]; exact hst⟩

lemma category_counterexample (hgeom : H1) {a : ℝ≥0∞} (ha : a ∈ Ioo (0 : ℝ≥0∞) 1)
    (hn : ¬ ∃ F : Subfield ℝ, dimH (F : Set ℝ) = a) :
    ∃ K : Set (ℕ → ℕ), IsClosed K ∧ K.Nonempty ∧
      ∃ I : Type, #I < 𝔠 ∧ ∃ T : I → Set K, (∀ i, IsClosed (T i)) ∧
        (∀ z, ∃ i, z ∈ T i) ∧ (∀ i, interior (T i) = ∅) := by
  by_contra hncat
  have hc : ∀ K : Set (ℕ → ℕ), IsClosed K → K.Nonempty →
      ∀ I : Type, #I < 𝔠 → ∀ T : I → Set K,
        (∀ i, IsClosed (T i)) → (∀ z, ∃ i, z ∈ T i) → ∃ i, (interior (T i)).Nonempty := by
    intro K hK hk I hi T ht hv
    by_contra! h
    exact hncat ⟨K,hK,hk,I,hi,T,ht,hv,h⟩
  obtain ⟨D,hD,hd,hl⟩ := hgeom a ha
  obtain ⟨E,hE,hcov⟩ := small_enumeration ha.1
  obtain ⟨F,_,hf,hcard⟩ := diagonalize Cardinal.aleph0_lt_continuum hd E hE hn
    (fun F hf _ h => extend_small hD hl Cardinal.aleph0_lt_continuum hc F hf h)
  obtain ⟨i,hi⟩ := hcov F hf
  have hh := hcard i
  have he : (F : Set ℝ) \ E i = ∅ := sdiff_eq_empty.mpr hi
  rw [he] at hh
  exact Cardinal.aleph0_lt_continuum.not_ge
    (hh.symm.trans_le (Cardinal.le_aleph0_iff_set_countable.mpr countable_empty))

theorem main : H1 → H2 → type_of% @Erdos1154.erdos_1154.parts.ii := by
  intro hgeom hgap a ha
  rcases ha.1.eq_or_lt with h | h₀
  · rw [← h]
    exact Erdos1154.erdos_1154.variants.exists_subfield_dimH_eq_zero
  rcases ha.2.eq_or_lt with h | h₁
  · rw [h]
    exact Erdos1154.erdos_1154.variants.exists_subfield_dimH_eq_one
  obtain ⟨D,hD,hd,hl⟩ := hgeom a ⟨h₀,h₁⟩
  by_contra hn
  apply hn
  apply hgap a ⟨h₀,h₁⟩ (category_counterexample hgeom ⟨h₀,h₁⟩ hn)
  intro κ hκ _ hcat E hE
  exact diagonalize hκ hd E hE hn (fun F hf _ h => extend_small hD hl hκ hcat F hf h)

end OMA.R_Erdos1154_erdos_1154_parts_ii_R3
