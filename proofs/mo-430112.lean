import OMAStatements.S_mo_430112
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bases

open scoped BigOperators ContDiff Manifold Topology Matrix

namespace OMA.P_mo_430112

open OMA.S_mo_430112

/-! ## Section 1: Complex projective space `CP n` as a `SmoothProj n` -/

lemma cpMk_eq_iff {n : ℕ} {u v : Fin (n + 1) → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cpMk u hu = cpMk v hv ↔ ∃ c : ℂˣ, (c : ℂ) • u = v :=
  Quotient.eq (r := cpSetoid n)

lemma cpMk_out {n : ℕ} (p : CP n) :
    cpMk (Quotient.out p).1 (Quotient.out p).2 = p :=
  Quotient.out_eq p

lemma cpMk_smul {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    cpMk (c • v) (smul_ne_zero hc hv) = cpMk v hv := by
  rw [cpMk_eq_iff]
  refine ⟨(Units.mk0 c hc)⁻¹, ?_⟩
  simp [smul_smul, hc]

lemma cpMk_mem_cpOpen_iff {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (k : Fin (n + 1)) :
    cpMk v hv ∈ cpOpen n k ↔ v k ≠ 0 := by
  constructor
  · intro h
    exact h v hv rfl
  · intro hvk u hu huv
    rcases (cpMk_eq_iff hu hv).mp huv with ⟨c, hc⟩
    intro huk
    have : v k = 0 := by
      have := congrFun hc k
      simp [Pi.smul_apply, huk] at this
      exact this.symm
    exact hvk this

lemma cpRatio_cpMk {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (a b : Fin (n + 1)) :
    cpRatio n a b (cpMk v hv) = v b / v a := by
  unfold cpRatio
  have h := (cpMk_eq_iff (Quotient.out (cpMk v hv)).2 hv).mp (cpMk_out (cpMk v hv))
  rcases h with ⟨c, hc⟩
  have ha : (c : ℂ) * (Quotient.out (cpMk v hv)).1 a = v a := congrFun hc a
  have hb : (c : ℂ) * (Quotient.out (cpMk v hv)).1 b = v b := congrFun hc b
  rw [← ha, ← hb, mul_div_mul_left _ _ c.ne_zero]

lemma cpCoord_cpMk {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (k : Fin (n + 1)) (i : Fin n) :
    cpCoord n k (cpMk v hv) i = v (k.succAbove i) / v k := by
  simpa [cpCoord, cpRatio] using cpRatio_cpMk v hv k (k.succAbove i)

lemma cpAffine_mem_cpOpen (n : ℕ) (k : Fin (n + 1)) (w : Coordinates n) :
    cpAffine n k w ∈ cpOpen n k := by
  rw [cpAffine, cpMk_mem_cpOpen_iff]
  simp [Fin.insertNth_apply_same]

lemma cpCoord_cpAffine (n : ℕ) (k : Fin (n + 1)) (w : Coordinates n) :
    cpCoord n k (cpAffine n k w) = w := by
  ext i
  rw [cpAffine, cpCoord_cpMk]
  simp [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]

lemma cpAffine_cpCoord {n : ℕ} {k : Fin (n + 1)} {p : CP n} (hp : p ∈ cpOpen n k) :
    cpAffine n k (cpCoord n k p) = p := by
  induction p using Quotient.ind with
  | _ u =>
    have huk : u.1 k ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 k).mp hp
    rw [cpAffine]
    change cpMk _ _ = cpMk u.1 u.2
    rw [cpMk_eq_iff]
    refine ⟨Units.mk0 (u.1 k) huk, ?_⟩
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]
    by_cases hjk : j = k
    · subst hjk
      simp [Fin.insertNth_apply_same]
    · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
      rw [Fin.insertNth_apply_succAbove]
      change u.1 k * cpCoord n k (cpMk u.1 u.2) i = u.1 (k.succAbove i)
      rw [cpCoord_cpMk]
      exact mul_div_cancel₀ _ huk

lemma cpOpen_cover {n : ℕ} (p : CP n) : ∃ k : Fin (n + 1), p ∈ cpOpen n k := by
  induction p using Quotient.ind with
  | _ u =>
    have : ∃ k : Fin (n + 1), u.1 k ≠ 0 := by
      by_contra h
      push Not at h
      exact u.2 (funext h)
    rcases this with ⟨k, hk⟩
    exact ⟨k, (cpMk_mem_cpOpen_iff u.1 u.2 k).mpr hk⟩

lemma cpRatio_self {n : ℕ} {a : Fin (n + 1)} {p : CP n} (hp : p ∈ cpOpen n a) :
    cpRatio n a a p = 1 := by
  induction p using Quotient.ind with
  | _ u =>
    have hua : u.1 a ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 a).mp hp
    change cpRatio n a a (cpMk u.1 u.2) = 1
    rw [cpRatio_cpMk, div_self hua]

lemma cpRatio_mul {n : ℕ} {a b c : Fin (n + 1)} {p : CP n} (hb : p ∈ cpOpen n b) :
    cpRatio n a b p * cpRatio n b c p = cpRatio n a c p := by
  induction p using Quotient.ind with
  | _ u =>
    have hub : u.1 b ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 b).mp hb
    change cpRatio n a b (cpMk u.1 u.2) * cpRatio n b c (cpMk u.1 u.2) =
      cpRatio n a c (cpMk u.1 u.2)
    rw [cpRatio_cpMk, cpRatio_cpMk, cpRatio_cpMk]
    field_simp [hub]

lemma isOpen_cpOpen (n : ℕ) (k : Fin (n + 1)) : IsOpen (cpOpen n k) := by
  rw [isOpen_coinduced]
  change IsOpen (Quotient.mk (cpSetoid n) ⁻¹' cpOpen n k)
  have hpre : Quotient.mk (cpSetoid n) ⁻¹' cpOpen n k = {u : NonzeroVec n | u.1 k ≠ 0} := by
    ext u
    exact cpMk_mem_cpOpen_iff u.1 u.2 k
  rw [hpre]
  exact isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)

lemma continuous_cpAffine (n : ℕ) (k : Fin (n + 1)) : Continuous (cpAffine n k) := by
  have hvec : Continuous (fun w : Coordinates n =>
      (⟨k.insertNth (α := fun _ => ℂ) (1 : ℂ) w, fun h =>
        one_ne_zero ((Fin.insertNth_apply_same (α := fun _ => ℂ) k (1 : ℂ) w).symm.trans
          (congrFun h k))⟩ : NonzeroVec n)) := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    by_cases hjk : j = k
    · subst hjk
      simpa [Fin.insertNth_apply_same] using continuous_const
    · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
      simpa [Fin.insertNth_apply_succAbove] using continuous_apply i
  exact continuous_quotient_mk'.comp hvec

lemma continuousOn_of_quotient_open {n : ℕ} {Y : Type*} [TopologicalSpace Y]
    {f : CP n → Y} {s : Set (CP n)} (hs : IsOpen s)
    (h : ContinuousOn (fun u : NonzeroVec n => f (cpMk u.1 u.2))
      (Quotient.mk (cpSetoid n) ⁻¹' s)) :
    ContinuousOn f s := by
  rw [continuousOn_open_iff hs]
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (Quotient.mk (cpSetoid n) ⁻¹' (s ∩ f ⁻¹' U))
  have hpre : IsOpen (Quotient.mk (cpSetoid n) ⁻¹' s) := hs.preimage continuous_quotient_mk'
  have := (continuousOn_open_iff hpre).mp h U hU
  simpa [Set.preimage_inter, Set.preimage_preimage, cpMk] using this

lemma continuousOn_cpRatio (n : ℕ) (a b : Fin (n + 1)) :
    ContinuousOn (cpRatio n a b) (cpOpen n a) := by
  refine continuousOn_of_quotient_open (isOpen_cpOpen n a) ?_
  have hcont : ContinuousOn (fun u : NonzeroVec n => u.1 b / u.1 a)
      (Quotient.mk (cpSetoid n) ⁻¹' cpOpen n a) :=
    ContinuousOn.div
      ((continuous_apply b).comp continuous_subtype_val).continuousOn
      ((continuous_apply a).comp continuous_subtype_val).continuousOn
      fun u hu => (cpMk_mem_cpOpen_iff u.1 u.2 a).mp hu
  refine hcont.congr fun u _ => ?_
  exact cpRatio_cpMk u.1 u.2 a b

lemma continuousOn_cpCoord (n : ℕ) (k : Fin (n + 1)) :
    ContinuousOn (cpCoord n k) (cpOpen n k) := by
  refine continuousOn_pi.mpr fun i => ?_
  exact continuousOn_cpRatio n k (k.succAbove i)

noncomputable def cpChart (n : ℕ) (k : Fin (n + 1)) :
    OpenPartialHomeomorph (CP n) (Coordinates n) where
  toFun := cpCoord n k
  invFun := cpAffine n k
  source := cpOpen n k
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := cpAffine_mem_cpOpen n k w
  left_inv' _ hp := cpAffine_cpCoord hp
  right_inv' w _ := cpCoord_cpAffine n k w
  open_source := isOpen_cpOpen n k
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_cpCoord n k
  continuousOn_invFun := (continuous_cpAffine n k).continuousOn

instance t2Space_CP (n : ℕ) : T2Space (CP n) := by
  rw [t2Space_iff_disjoint_nhds]
  intro p q hpq
  rcases cpOpen_cover p with ⟨k, hpk⟩
  by_cases hqk : q ∈ cpOpen n k
  · have hne : cpCoord n k p ≠ cpCoord n k q := by
      intro heq
      apply hpq
      rw [← cpAffine_cpCoord hpk, ← cpAffine_cpCoord hqk, heq]
    rcases t2_separation hne with ⟨U, V, hU, hV, hpU, hqV, hdisj⟩
    have hU' : IsOpen (cpOpen n k ∩ cpCoord n k ⁻¹' U) :=
      (continuousOn_cpCoord n k).isOpen_inter_preimage (isOpen_cpOpen n k) hU
    have hV' : IsOpen (cpOpen n k ∩ cpCoord n k ⁻¹' V) :=
      (continuousOn_cpCoord n k).isOpen_inter_preimage (isOpen_cpOpen n k) hV
    exact Filter.disjoint_iff.mpr ⟨_, hU'.mem_nhds ⟨hpk, hpU⟩, _, hV'.mem_nhds ⟨hqk, hqV⟩,
      Set.disjoint_iff.mpr fun r ⟨⟨_, hrU⟩, ⟨_, hrV⟩⟩ => Set.disjoint_left.mp hdisj hrU hrV⟩
  · rcases cpOpen_cover q with ⟨l, hql⟩
    rcases (em (p ∈ cpOpen n l)).symm with hpl_not | hpl_in
    · have hp_zero : cpRatio n k l p = 0 := by
        induction p using Quotient.ind with
        | _ u =>
          have hul : u.1 l = 0 := by
            by_contra h
            exact hpl_not ((cpMk_mem_cpOpen_iff u.1 u.2 l).mpr h)
          change cpRatio n k l (cpMk u.1 u.2) = 0
          rw [cpRatio_cpMk, hul, zero_div]
      have hq_zero : cpRatio n l k q = 0 := by
        induction q using Quotient.ind with
        | _ v =>
          have hvk : v.1 k = 0 := by
            by_contra h
            exact hqk ((cpMk_mem_cpOpen_iff v.1 v.2 k).mpr h)
          change cpRatio n l k (cpMk v.1 v.2) = 0
          rw [cpRatio_cpMk, hvk, zero_div]
      let U₁ : Set (CP n) := cpOpen n k ∩ (fun r => ‖cpRatio n k l r‖) ⁻¹' Set.Iio 1
      let U₂ : Set (CP n) := cpOpen n l ∩ (fun r => ‖cpRatio n l k r‖) ⁻¹' Set.Iio 1
      have hU₁ : IsOpen U₁ :=
        ((continuousOn_cpRatio n k l).norm).isOpen_inter_preimage (isOpen_cpOpen n k) isOpen_Iio
      have hU₂ : IsOpen U₂ :=
        ((continuousOn_cpRatio n l k).norm).isOpen_inter_preimage (isOpen_cpOpen n l) isOpen_Iio
      have hpU₁ : p ∈ U₁ := ⟨hpk, by simp [hp_zero]⟩
      have hqU₂ : q ∈ U₂ := ⟨hql, by simp [hq_zero]⟩
      have hdisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro r ⟨hrk, hr1⟩ ⟨hrl, hr2⟩
        have hmul : cpRatio n k l r * cpRatio n l k r = 1 := by
          rw [cpRatio_mul hrl, cpRatio_self hrk]
        have hnorm : ‖cpRatio n k l r‖ * ‖cpRatio n l k r‖ = 1 := by
          rw [← norm_mul, hmul, norm_one]
        have hlt : ‖cpRatio n k l r‖ * ‖cpRatio n l k r‖ < 1 := by
          have h1 : ‖cpRatio n k l r‖ < 1 := hr1
          have h2 : ‖cpRatio n l k r‖ < 1 := hr2
          have h0 : 0 ≤ ‖cpRatio n k l r‖ := norm_nonneg _
          nlinarith
        linarith
      exact Filter.disjoint_iff.mpr ⟨U₁, hU₁.mem_nhds hpU₁, U₂, hU₂.mem_nhds hqU₂, hdisj⟩
    · have hne : cpCoord n l p ≠ cpCoord n l q := by
        intro heq
        apply hpq
        rw [← cpAffine_cpCoord hpl_in, ← cpAffine_cpCoord hql, heq]
      rcases t2_separation hne with ⟨U, V, hU, hV, hpU, hqV, hdisj⟩
      have hU' : IsOpen (cpOpen n l ∩ cpCoord n l ⁻¹' U) :=
        (continuousOn_cpCoord n l).isOpen_inter_preimage (isOpen_cpOpen n l) hU
      have hV' : IsOpen (cpOpen n l ∩ cpCoord n l ⁻¹' V) :=
        (continuousOn_cpCoord n l).isOpen_inter_preimage (isOpen_cpOpen n l) hV
      exact Filter.disjoint_iff.mpr ⟨_, hU'.mem_nhds ⟨hpl_in, hpU⟩, _, hV'.mem_nhds ⟨hql, hqV⟩,
        Set.disjoint_iff.mpr fun r ⟨⟨_, hrU⟩, ⟨_, hrV⟩⟩ => Set.disjoint_left.mp hdisj hrU hrV⟩

instance compactSpace_CP (n : ℕ) : CompactSpace (CP n) := by
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  let f : S → CP n := fun x => cpMk x.1 fun h => by
    have hx : ‖x.1‖ = 1 := by
      have h2 := x.2
      simp only [S, Metric.mem_sphere, dist_zero_right] at h2
      exact h2
    simp [h] at hx
  have hf_cont : Continuous f :=
    continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
  have hf_surj : Function.Surjective f := by
    intro p
    induction p using Quotient.ind with
    | _ u =>
      have hnorm : ‖u.1‖ ≠ 0 := norm_ne_zero_iff.mpr u.2
      let v : Fin (n + 1) → ℂ := ((‖u.1‖ : ℂ)⁻¹) • u.1
      have hvS : v ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, v, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u.1)]
        exact inv_mul_cancel₀ hnorm
      refine ⟨⟨v, hvS⟩, ?_⟩
      change cpMk (((‖u.1‖ : ℂ)⁻¹) • u.1) _ = cpMk u.1 u.2
      exact cpMk_smul u.2 (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm))
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [← isCompact_univ_iff, ← hf_surj.range_eq]
  exact isCompact_range hf_cont

instance connectedSpace_CP (n : ℕ) : ConnectedSpace (CP n) := by
  let p₀ : CP n := cpMk (fun _ => (1 : ℂ)) (fun h => one_ne_zero (congrFun h 0))
  have hpre : IsPreconnected (Set.univ : Set (CP n)) := by
    have hunion : (⋃ k : Fin (n + 1), cpOpen n k) = Set.univ := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact cpOpen_cover p
    rw [← hunion]
    refine isPreconnected_iUnion ⟨p₀, Set.mem_iInter.mpr fun k =>
      (cpMk_mem_cpOpen_iff _ _ k).mpr one_ne_zero⟩ (fun k => ?_)
    have hrange : Set.range (cpAffine n k) = cpOpen n k := by
      ext p
      constructor
      · rintro ⟨w, rfl⟩; exact cpAffine_mem_cpOpen n k w
      · intro hp; exact ⟨cpCoord n k p, cpAffine_cpCoord hp⟩
    rw [← hrange, ← Set.image_univ]
    exact isPreconnected_univ.image (cpAffine n k) (continuous_cpAffine n k).continuousOn
  exact { isPreconnected_univ := hpre, toNonempty := ⟨p₀⟩ }

instance secondCountableTopology_CP (n : ℕ) : SecondCountableTopology (CP n) := by
  have hsc : ∀ k : Fin (n + 1), SecondCountableTopology (cpOpen n k) := fun k => by
    let e : cpOpen n k ≃ₜ (Set.univ : Set (Coordinates n)) :=
      (cpChart n k).toHomeomorphSourceTarget
    exact (e.trans (Homeomorph.Set.univ (Coordinates n))).secondCountableTopology
  have hunion : (⋃ k : Fin (n + 1), cpOpen n k) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact cpOpen_cover p
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (isOpen_cpOpen n) hunion

lemma contDiff_insertNth_apply {n : ℕ} (b j : Fin (n + 1)) :
    ContDiff ℂ ω (fun w : Coordinates n => b.insertNth (α := fun _ => ℂ) (1 : ℂ) w j) := by
  by_cases hjb : j = b
  · subst hjb
    simpa [Fin.insertNth_apply_same] using contDiff_const
  · rcases Fin.exists_succAbove_eq hjb with ⟨i, rfl⟩
    simpa [Fin.insertNth_apply_succAbove] using contDiff_apply ℂ ℂ i

lemma contDiffOn_cpChart_trans (n : ℕ) (a b : Fin (n + 1)) :
    ContDiffOn ℂ ω (cpChart n a ∘ (cpChart n b).symm)
      ((cpChart n b).symm.trans (cpChart n a)).source := by
  have heq : Set.EqOn (cpChart n a ∘ (cpChart n b).symm)
      (fun w i => (b.insertNth (α := fun _ => ℂ) 1 w (a.succAbove i)) /
        (b.insertNth (α := fun _ => ℂ) 1 w a))
      ((cpChart n b).symm.trans (cpChart n a)).source := by
    intro w _
    ext i
    exact cpCoord_cpMk _ _ a i
  refine (contDiffOn_pi.mpr fun i => ?_).congr heq
  refine ContDiffOn.div (contDiff_insertNth_apply b (a.succAbove i)).contDiffOn
    (contDiff_insertNth_apply b a).contDiffOn fun w hw => ?_
  have hw' : cpAffine n b w ∈ cpOpen n a := hw.2
  exact (cpMk_mem_cpOpen_iff _ _ a).mp hw'

noncomputable def cpChartedSpace (n : ℕ) : ChartedSpace (Coordinates n) (CP n) where
  atlas := Set.range (cpChart n)
  chartAt p := cpChart n (Classical.choose (cpOpen_cover p))
  mem_chart_source p := Classical.choose_spec (cpOpen_cover p)
  chart_mem_atlas _ := ⟨_, rfl⟩

lemma isManifold_CP (n : ℕ) :
    letI := cpChartedSpace n
    IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := by
  let _ := cpChartedSpace n
  have hgroup : HasGroupoid (CP n) (contDiffGroupoid ω 𝓘(ℂ, Coordinates n)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    rcases he with ⟨b, rfl⟩
    rcases he' with ⟨a, rfl⟩
    change _ ∈ (contDiffPregroupoid ω 𝓘(ℂ, Coordinates n)).groupoid
    rw [mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_cpChart_trans n a b
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_cpChart_trans n b a
  exact ⟨⟩

lemma isStandardCPManifold_cpChartedSpace (n : ℕ) :
    letI := cpChartedSpace n
    IsStandardCPManifold n := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  refine ⟨this, fun k => ⟨?_, ?_⟩⟩
  · have hmem : cpChart n k ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates n) ω (CP n) :=
      StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates n)) ⟨k, rfl⟩
    exact contMDiffOn_univ.mp (by
      simpa [cpChart] using
        contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates n)) hmem)
  · have hmem : cpChart n k ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates n) ω (CP n) :=
      StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates n)) ⟨k, rfl⟩
    simpa [cpChart] using
      contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates n)) hmem

noncomputable def cpSmoothProj (n : ℕ) : SmoothProj n := by
  letI := cpChartedSpace n
  haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  exact
    { Carrier := CP n
      ambDim := n
      cpCharted := cpChartedSpace n
      cpStandard := isStandardCPManifold_cpChartedSpace n
      polys := ∅
      polys_homog := fun _ h => (Finset.notMem_empty _ h).elim
      emb := id
      emb_holo := contMDiff_id
      emb_inj := Function.injective_id
      emb_range := by
        ext p
        simp [cpZeroLocus]
      emb_immersion := fun x => by
        rw [mfderiv_id]
        exact Function.injective_id }

/-! ## Section 2: Holomorphic vector bundle infrastructure -/

lemma contMDiffOn_of_locally {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f : X → ℂ} {s : Set X}
    (h : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f (s ∩ U)) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s := by
  intro x hx
  rcases h x hx with ⟨U, hU, hxU, hfU⟩
  have h1 := hfU x ⟨hx, hxU⟩
  exact (contMDiffWithinAt_inter (hU.mem_nhds hxU)).mp h1

lemma contMDiffOn_add_c {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f g : X → ℂ} {s : Set X}
    (hf : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s)
    (hg : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω g s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => f x + g x) s :=
  (contDiff_add (𝕜 := ℂ) (F := ℂ)).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

lemma contMDiffOn_mul_c {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f g : X → ℂ} {s : Set X}
    (hf : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s)
    (hg : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω g s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => f x * g x) s :=
  (contDiff_mul (𝕜 := ℂ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

lemma contMDiffOn_inv_complex {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f : X → ℂ} {s : Set X}
    (hf : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s) (h0 : ∀ x ∈ s, f x ≠ 0) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => (f x)⁻¹) s := by
  have hinv : ContDiffOn ℂ ω (fun z : ℂ => z⁻¹) {z : ℂ | z ≠ 0} :=
    contDiffOn_id.inv fun z hz => hz
  exact hinv.contMDiffOn.comp hf h0

lemma contMDiffOn_div_c {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f g : X → ℂ} {s : Set X}
    (hf : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s)
    (hg : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω g s) (h0 : ∀ x ∈ s, g x ≠ 0) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => f x / g x) s := by
  simpa [div_eq_mul_inv] using contMDiffOn_mul_c hf (contMDiffOn_inv_complex hg h0)

lemma contMDiffOn_finset_sum {d : ℕ} {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] (t : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ t, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (f i) s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact contMDiffOn_add_c (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contMDiffOn_finset_prod {d : ℕ} {X ι : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] (t : Finset ι) {f : ι → X → ℂ} {s : Set X}
    (hf : ∀ i ∈ t, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (f i) s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a t ha ih =>
    have hprod : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hprod]
    exact contMDiffOn_mul_c (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contMDiffOn_matrix_det {d r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {A : X → Matrix (Fin r) (Fin r) ℂ} {s : Set X}
    (hA : ∀ p q, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => A x p q) s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => (A x).det) s := by
  have heq : (fun x => (A x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin r, A x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine contMDiffOn_finset_sum Finset.univ fun σ _ => ?_
  refine contMDiffOn_mul_c contMDiffOn_const ?_
  exact contMDiffOn_finset_prod Finset.univ fun i _ => hA (σ i) i

lemma contMDiffOn_matrix_mul {d r₁ r₂ r₃ : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X]
    {A : X → Matrix (Fin r₁) (Fin r₂) ℂ} {B : X → Matrix (Fin r₂) (Fin r₃) ℂ} {s : Set X}
    (hA : ∀ p k, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => A x p k) s)
    (hB : ∀ k q, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => B x k q) s)
    (p : Fin r₁) (q : Fin r₃) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => (A x * B x) p q) s := by
  have heq : (fun x => (A x * B x) p q) = fun x => ∑ k : Fin r₂, A x p k * B x k q := by
    ext x; rfl
  rw [heq]
  exact contMDiffOn_finset_sum Finset.univ fun k _ => contMDiffOn_mul_c (hA p k) (hB k q)

lemma bundle_trans_inv {d r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E : BundleData X r} (hE : IsHolVecBundle d E) {i j : E.Idx} {x : X}
    (hx : x ∈ E.openSet i ∩ E.openSet j) :
    E.trans i j x * E.trans j i x = 1 := by
  have h1 := hE.2.2.2.2 i j i x ⟨⟨hx.1, hx.2⟩, hx.1⟩
  rw [hE.2.2.2.1 i x hx.1] at h1
  exact h1

lemma bundle_trans_det_inv {d r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E : BundleData X r} (hE : IsHolVecBundle d E) {i j : E.Idx} {x : X}
    (hx : x ∈ E.openSet i ∩ E.openSet j) :
    (E.trans i j x).det * (E.trans j i x).det = 1 := by
  rw [← Matrix.det_mul, bundle_trans_inv hE hx, Matrix.det_one]

lemma clm_pi_comp_matrix {d : ℕ} (L₁ L₂ : Coordinates d →L[ℂ] Coordinates d) (p q : Fin d) :
    (∑ k : Fin d, L₁ (Pi.single k 1) p * L₂ (Pi.single q 1) k) =
      (L₁.comp L₂) (Pi.single q 1) p := by
  have hv : L₂ (Pi.single q 1) = ∑ k : Fin d, L₂ (Pi.single q 1) k • Pi.single k (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma isHolVecBundle_tangentBundleData (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X] :
    IsHolVecBundle d (tangentBundleData d X) := by
  refine ⟨fun (a : X) => (chartAt (Coordinates d) a).open_source,
          fun x => ⟨x, mem_chart_source (Coordinates d) x⟩, ?_, ?_, ?_⟩
  · intro (a : X) (b : X) p q
    let ea := chartAt (Coordinates d) a
    let eb := chartAt (Coordinates d) b
    have hcomp_mem : eb.symm.trans ea ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates d) :=
      HasGroupoid.compatible (chart_mem_atlas (Coordinates d) b)
        (chart_mem_atlas (Coordinates d) a)
    have hcd : ContDiffOn ℂ ω (ea ∘ eb.symm) (eb.symm.trans ea).source := by
      have h1 := (mem_groupoid_of_pregroupoid.mp hcomp_mem).1
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using h1
    have hopen : IsOpen (eb.symm.trans ea).source := (eb.symm.trans ea).open_source
    have hfderiv : ContDiffOn ℂ ω (fderiv ℂ (ea ∘ eb.symm)) (eb.symm.trans ea).source :=
      hcd.fderiv_of_isOpen hopen (by simp)
    have hcoord : ContDiffOn ℂ ω
        (fun w => fderiv ℂ (ea ∘ eb.symm) w (Pi.single q 1) p) (eb.symm.trans ea).source := by
      let ev : (Coordinates d →L[ℂ] Coordinates d) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) p).comp
          (ContinuousLinearMap.apply ℂ (Coordinates d) (Pi.single q 1))
      exact ev.contDiff.comp_contDiffOn hfderiv
    have hchart : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates d) ω eb
        (ea.source ∩ eb.source) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, Coordinates d)) (x := b)).mono Set.inter_subset_right
    have hmaps : Set.MapsTo eb (ea.source ∩ eb.source) (eb.symm.trans ea).source := by
      intro x hx
      refine ⟨eb.map_source hx.2, ?_⟩
      change eb.symm (eb x) ∈ ea.source
      rw [eb.left_inv hx.2]
      exact hx.1
    exact hcoord.contMDiffOn.comp hchart hmaps
  · intro (a : X) x (hx : x ∈ (chartAt (Coordinates d) a).source)
    let ea := chartAt (Coordinates d) a
    have htarget : ea x ∈ ea.target := ea.map_source hx
    have hev : (ea ∘ ea.symm) =ᶠ[𝓝 (ea x)] id := by
      filter_upwards [ea.open_target.mem_nhds htarget] with w hw
      exact ea.right_inv hw
    have hfd : fderiv ℂ (ea ∘ ea.symm) (ea x) = ContinuousLinearMap.id ℂ (Coordinates d) := by
      rw [hev.fderiv_eq, fderiv_id]
    ext p q
    change fderiv ℂ (ea ∘ ea.symm) (ea x) (Pi.single q 1) p = (1 : Matrix (Fin d) (Fin d) ℂ) p q
    rw [hfd]
    simp only [ContinuousLinearMap.id_apply, Matrix.one_apply, Pi.single_apply]
  · intro (a : X) (b : X) (c : X) x ⟨⟨(hxa : x ∈ (chartAt (Coordinates d) a).source),
      (hxb : x ∈ (chartAt (Coordinates d) b).source)⟩,
      (hxc : x ∈ (chartAt (Coordinates d) c).source)⟩
    let ea := chartAt (Coordinates d) a
    let eb := chartAt (Coordinates d) b
    let ec := chartAt (Coordinates d) c
    have hcb_mem : ec.symm.trans eb ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates d) :=
      HasGroupoid.compatible (chart_mem_atlas (Coordinates d) c)
        (chart_mem_atlas (Coordinates d) b)
    have hba_mem : eb.symm.trans ea ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates d) :=
      HasGroupoid.compatible (chart_mem_atlas (Coordinates d) b)
        (chart_mem_atlas (Coordinates d) a)
    have hcd_cb : ContDiffOn ℂ ω (eb ∘ ec.symm) (ec.symm.trans eb).source := by
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using (mem_groupoid_of_pregroupoid.mp hcb_mem).1
    have hcd_ba : ContDiffOn ℂ ω (ea ∘ eb.symm) (eb.symm.trans ea).source := by
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using (mem_groupoid_of_pregroupoid.mp hba_mem).1
    have hx_cb : ec x ∈ (ec.symm.trans eb).source := by
      refine ⟨ec.map_source hxc, ?_⟩
      change ec.symm (ec x) ∈ eb.source
      rw [ec.left_inv hxc]
      exact hxb
    have hx_ba : eb x ∈ (eb.symm.trans ea).source := by
      refine ⟨eb.map_source hxb, ?_⟩
      change eb.symm (eb x) ∈ ea.source
      rw [eb.left_inv hxb]
      exact hxa
    have hdiff_cb : DifferentiableAt ℂ (eb ∘ ec.symm) (ec x) :=
      (hcd_cb.differentiableOn (by simp)).differentiableAt
        ((ec.symm.trans eb).open_source.mem_nhds hx_cb)
    have hdiff_ba : DifferentiableAt ℂ (ea ∘ eb.symm) (eb x) :=
      (hcd_ba.differentiableOn (by simp)).differentiableAt
        ((eb.symm.trans ea).open_source.mem_nhds hx_ba)
    have hval_cb : (eb ∘ ec.symm) (ec x) = eb x := by
      change eb (ec.symm (ec x)) = eb x
      rw [ec.left_inv hxc]
    have hev : (ea ∘ ec.symm) =ᶠ[𝓝 (ec x)] ((ea ∘ eb.symm) ∘ (eb ∘ ec.symm)) := by
      filter_upwards [(ec.symm.trans eb).open_source.mem_nhds hx_cb] with w hw
      have hmem : ec.symm w ∈ eb.source := hw.2
      change ea (ec.symm w) = ea (eb.symm (eb (ec.symm w)))
      rw [eb.left_inv hmem]
    have hfd : fderiv ℂ (ea ∘ ec.symm) (ec x) =
        (fderiv ℂ (ea ∘ eb.symm) (eb x)).comp (fderiv ℂ (eb ∘ ec.symm) (ec x)) := by
      rw [hev.fderiv_eq, fderiv_comp (ec x) (hval_cb.symm ▸ hdiff_ba) hdiff_cb, hval_cb]
    ext p q
    simp only [tangentBundleData, Matrix.mul_apply, Matrix.of_apply]
    rw [clm_pi_comp_matrix, ← hfd]

lemma isHolVecBundle_pullbackData {d₁ d₂ r : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d₁) X] [IsManifold 𝓘(ℂ, Coordinates d₁) ω X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates d₂) Y] [IsManifold 𝓘(ℂ, Coordinates d₂) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f)
    {E : BundleData Y r} (hE : IsHolVecBundle d₂ E) :
    IsHolVecBundle d₁ (pullbackData f E) := by
  refine ⟨fun i => (hE.1 i).preimage hf.continuous,
          fun x => let ⟨i, hi⟩ := hE.2.1 (f x); ⟨i, hi⟩,
          fun i j p q => (hE.2.2.1 i j p q).comp hf.contMDiffOn (fun _ hx => hx),
          fun i x hx => hE.2.2.2.1 i (f x) hx,
          fun i j k x hx => hE.2.2.2.2 i j k (f x) hx⟩

lemma isHolVecBundle_detData {d r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E : BundleData X r} (hE : IsHolVecBundle d E) :
    IsHolVecBundle d (detData E) := by
  refine ⟨hE.1, hE.2.1,
          fun i j _ _ => contMDiffOn_matrix_det (hE.2.2.1 i j),
          fun i x hx => by
            ext p q
            rw [Fin.eq_zero p, Fin.eq_zero q]
            simp [detData, hE.2.2.2.1 i x hx],
          fun i j k x hx => by
            ext p q
            rw [Fin.eq_zero p, Fin.eq_zero q]
            simp [detData, Matrix.mul_apply, ← Matrix.det_mul, hE.2.2.2.2 i j k x hx]⟩

lemma isHolVecBundle_tensorLineData {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {L₁ L₂ : BundleData X 1} (h₁ : IsHolVecBundle d L₁) (h₂ : IsHolVecBundle d L₂) :
    IsHolVecBundle d (tensorLineData L₁ L₂) := by
  refine ⟨fun p => (h₁.1 p.1).inter (h₂.1 p.2),
          fun x => let ⟨i, hi⟩ := h₁.2.1 x; let ⟨j, hj⟩ := h₂.2.1 x; ⟨(i, j), hi, hj⟩,
          fun p q _ _ =>
            contMDiffOn_mul_c
              ((h₁.2.2.1 p.1 q.1 0 0).mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩))
              ((h₂.2.2.1 p.2 q.2 0 0).mono (fun _ hx => ⟨hx.1.2, hx.2.2⟩)),
          fun p x hx => by
            ext a b
            rw [Fin.eq_zero a, Fin.eq_zero b]
            simp [tensorLineData, h₁.2.2.2.1 p.1 x hx.1, h₂.2.2.2.1 p.2 x hx.2],
          fun p q r x hx => by
            ext a b
            rw [Fin.eq_zero a, Fin.eq_zero b]
            have h1 := congrFun (congrFun (h₁.2.2.2.2 p.1 q.1 r.1 x
              ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩) 0) 0
            have h2 := congrFun (congrFun (h₂.2.2.2.2 p.2 q.2 r.2 x
              ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩) 0) 0
            simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1 h2
            simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
            rw [← h1, ← h2]
            ring⟩

lemma isHolVecBundle_directSumData {d r₁ r₂ : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E₁ : BundleData X r₁} {E₂ : BundleData X r₂}
    (h₁ : IsHolVecBundle d E₁) (h₂ : IsHolVecBundle d E₂) :
    IsHolVecBundle d (directSumData E₁ E₂) := by
  refine ⟨fun p => (h₁.1 p.1).inter (h₂.1 p.2),
          fun x => let ⟨i, hi⟩ := h₁.2.1 x; let ⟨j, hj⟩ := h₂.2.1 x; ⟨(i, j), hi, hj⟩,
          fun p q a b => by
            refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ => ?_) (fun _ => ?_) b)
              (fun a₂ => Fin.addCases (fun _ => ?_) (fun b₂ => ?_) b) a
            · simpa [directSumData] using
                (h₁.2.2.1 p.1 q.1 a₁ b₁).mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
            · simpa [directSumData] using contMDiffOn_const
            · simpa [directSumData] using contMDiffOn_const
            · simpa [directSumData] using
                (h₂.2.2.1 p.2 q.2 a₂ b₂).mono (fun _ hx => ⟨hx.1.2, hx.2.2⟩),
          fun p x hx => by
            ext a b
            refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b)
              (fun a₂ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b) a
            · simp [directSumData, h₁.2.2.2.1 p.1 x hx.1, Matrix.one_apply]
            · simp only [directSumData, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
                Matrix.one_apply]
              rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
            · simp only [directSumData, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
                Matrix.one_apply]
              rw [if_neg (fun h => by have := congrArg Fin.val h; simp at this; omega)]
            · simp [directSumData, h₂.2.2.2.1 p.2 x hx.2, Matrix.one_apply],
          fun p q r x hx => by
            ext a b
            have h1 := h₁.2.2.2.2 p.1 q.1 r.1 x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩
            have h2 := h₂.2.2.2.2 p.2 q.2 r.2 x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
            simp only [Matrix.mul_apply, Fin.sum_univ_add]
            refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b)
              (fun a₂ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b) a
            · have := congrFun (congrFun h1 a₁) b₁
              simpa [directSumData, Matrix.mul_apply] using this
            · simp [directSumData]
            · simp [directSumData]
            · have := congrFun (congrFun h2 a₂) b₂
              simpa [directSumData, Matrix.mul_apply] using this⟩

lemma isHolVecBundle_trivialLineData (d : ℕ) (X : Type)
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X] :
    IsHolVecBundle d (trivialLineData X) :=
  ⟨fun _ => isOpen_univ, fun _ => ⟨(), trivial⟩, fun _ _ _ _ => contMDiffOn_const,
   fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1⟩

/-- Composition of holomorphic bundle morphisms. -/
noncomputable def holBundleHom_comp {d r₁ r₂ r₃ : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E₁ : BundleData X r₁} {E₂ : BundleData X r₂} {E₃ : BundleData X r₃}
    (hE₁ : IsHolVecBundle d E₁) (hE₂ : IsHolVecBundle d E₂) (hE₃ : IsHolVecBundle d E₃)
    (ψ : HolBundleHom d E₂ E₃) (φ : HolBundleHom d E₁ E₂) :
    HolBundleHom d E₁ E₃ where
  map i j x :=
    let k := Classical.choose (hE₂.2.1 x)
    ψ.map i k x * φ.map k j x
  map_holo i j p q := by
    refine contMDiffOn_of_locally fun x hx => ?_
    rcases hE₂.2.1 x with ⟨k, hxk⟩
    refine ⟨E₂.openSet k, hE₂.1 k, hxk, ?_⟩
    have hlocal : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
        (fun y => (ψ.map i k y * φ.map k j y) p q) ((E₃.openSet i ∩ E₁.openSet j) ∩ E₂.openSet k) :=
      contMDiffOn_matrix_mul
        (fun a b => (ψ.map_holo i k a b).mono fun _ hy => ⟨hy.1.1, hy.2⟩)
        (fun a b => (φ.map_holo k j a b).mono fun _ hy => ⟨hy.2, hy.1.2⟩) p q
    refine hlocal.congr fun y hy => ?_
    let k' := Classical.choose (hE₂.2.1 y)
    have hyk' : y ∈ E₂.openSet k' := Classical.choose_spec (hE₂.2.1 y)
    have hψ := ψ.map_compat i i k' k y ⟨⟨⟨hy.1.1, hy.1.1⟩, hyk'⟩, hy.2⟩
    have hφ := φ.map_compat k' k j j y ⟨⟨⟨hyk', hy.2⟩, hy.1.2⟩, hy.1.2⟩
    rw [hE₃.2.2.2.1 i y hy.1.1, Matrix.one_mul] at hψ
    rw [hE₁.2.2.2.1 j y hy.1.2, Matrix.mul_one] at hφ
    have hmul : ψ.map i k' y * φ.map k' j y = ψ.map i k y * φ.map k j y := by
      rw [hψ, hφ, Matrix.mul_assoc, ← Matrix.mul_assoc (E₂.trans k k' y),
        bundle_trans_inv hE₂ ⟨hy.2, hyk'⟩, Matrix.one_mul]
    exact congrFun (congrFun hmul p) q
  map_compat i i' j j' x hx := by
    let k := Classical.choose (hE₂.2.1 x)
    have hxk : x ∈ E₂.openSet k := Classical.choose_spec (hE₂.2.1 x)
    have hψ := ψ.map_compat i i' k k x ⟨⟨⟨hx.1.1.1, hx.1.1.2⟩, hxk⟩, hxk⟩
    have hφ := φ.map_compat k k j j' x ⟨⟨⟨hxk, hxk⟩, hx.1.2⟩, hx.2⟩
    rw [hE₂.2.2.2.1 k x hxk, Matrix.mul_one] at hψ
    rw [hE₂.2.2.2.1 k x hxk, Matrix.one_mul] at hφ
    change ψ.map i k x * φ.map k j x =
      E₃.trans i i' x * (ψ.map i' k x * φ.map k j' x) * E₁.trans j' j x
    rw [hψ, hφ]
    simp only [Matrix.mul_assoc]

lemma holBundleIso_refl {d r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E : BundleData X r} (hE : IsHolVecBundle d E) :
    HolBundleIso d E E := by
  let idHom : HolBundleHom d E E :=
    { map := E.trans
      map_holo := hE.2.2.1
      map_compat := fun i i' j j' x hx => by
        rw [hE.2.2.2.2 i i' j' x ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩,
            hE.2.2.2.2 i j' j x ⟨⟨hx.1.1.1, hx.2⟩, hx.1.2⟩] }
  exact ⟨idHom, idHom, fun i j x hx => bundle_trans_inv hE hx,
    fun i j x hx => bundle_trans_inv hE hx⟩

lemma holBundleIso_symm {d r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E₁ E₂ : BundleData X r} (h : HolBundleIso d E₁ E₂) :
    HolBundleIso d E₂ E₁ := by
  rcases h with ⟨φ, ψ, h₁, h₂⟩
  exact ⟨ψ, φ, h₂, h₁⟩

lemma holBundleIso_trans {d r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E₁ E₂ E₃ : BundleData X r}
    (hE₁ : IsHolVecBundle d E₁) (hE₂ : IsHolVecBundle d E₂) (hE₃ : IsHolVecBundle d E₃)
    (h₁₂ : HolBundleIso d E₁ E₂) (h₂₃ : HolBundleIso d E₂ E₃) :
    HolBundleIso d E₁ E₃ := by
  rcases h₁₂ with ⟨φ₁, ψ₁, hl₁, hr₁⟩
  rcases h₂₃ with ⟨φ₂, ψ₂, hl₂, hr₂⟩
  refine ⟨holBundleHom_comp hE₁ hE₂ hE₃ φ₂ φ₁, holBundleHom_comp hE₃ hE₂ hE₁ ψ₁ ψ₂, ?_, ?_⟩
  · intro i j x hx
    let k := Classical.choose (hE₂.2.1 x)
    have hxk : x ∈ E₂.openSet k := Classical.choose_spec (hE₂.2.1 x)
    change (ψ₁.map i k x * ψ₂.map k j x) * (φ₂.map j k x * φ₁.map k i x) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (ψ₂.map k j x), hl₂ k j x ⟨hxk, hx.2⟩,
      one_mul, hl₁ i k x ⟨hx.1, hxk⟩]
  · intro i j x hx
    let k := Classical.choose (hE₂.2.1 x)
    have hxk : x ∈ E₂.openSet k := Classical.choose_spec (hE₂.2.1 x)
    change (φ₂.map i k x * φ₁.map k j x) * (ψ₁.map j k x * ψ₂.map k i x) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (φ₁.map k j x), hr₁ k j x ⟨hxk, hx.2⟩,
      one_mul, hr₂ i k x ⟨hx.1, hxk⟩]

def holBundleHom_pullback {d₁ d₂ r₁ r₂ : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d₁) X] [IsManifold 𝓘(ℂ, Coordinates d₁) ω X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates d₂) Y] [IsManifold 𝓘(ℂ, Coordinates d₂) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f)
    {E₁ : BundleData Y r₁} {E₂ : BundleData Y r₂} (φ : HolBundleHom d₂ E₁ E₂) :
    HolBundleHom d₁ (pullbackData f E₁) (pullbackData f E₂) where
  map i j x := φ.map i j (f x)
  map_holo i j p q := (φ.map_holo i j p q).comp hf.contMDiffOn (fun _ hx => hx)
  map_compat i i' j j' x hx := φ.map_compat i i' j j' (f x) hx

lemma holBundleIso_pullback {d₁ d₂ r : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d₁) X] [IsManifold 𝓘(ℂ, Coordinates d₁) ω X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates d₂) Y] [IsManifold 𝓘(ℂ, Coordinates d₂) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f)
    {E₁ E₂ : BundleData Y r} (h : HolBundleIso d₂ E₁ E₂) :
    HolBundleIso d₁ (pullbackData f E₁) (pullbackData f E₂) := by
  rcases h with ⟨φ, ψ, hl, hr⟩
  exact ⟨holBundleHom_pullback hf φ, holBundleHom_pullback hf ψ,
    fun i j x hx => hl i j (f x) hx, fun i j x hx => hr i j (f x) hx⟩

lemma holBundleSES_pullback {d₁ d₂ r' r'' : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d₁) X] [IsManifold 𝓘(ℂ, Coordinates d₁) ω X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates d₂) Y] [IsManifold 𝓘(ℂ, Coordinates d₂) ω Y]
    {f : X → Y} (hf : ContMDiff 𝓘(ℂ, Coordinates d₁) 𝓘(ℂ, Coordinates d₂) ω f)
    {E' : BundleData Y r'} {E : BundleData Y (r' + r'')} {E'' : BundleData Y r''}
    (h : HolBundleSES d₂ E' E E'') :
    HolBundleSES d₁ (pullbackData f E') (pullbackData f E) (pullbackData f E'') := by
  rcases h with ⟨ι, π, hses⟩
  exact ⟨holBundleHom_pullback hf ι, holBundleHom_pullback hf π,
    fun i' i i'' x hx => hses i' i i'' (f x) hx⟩

lemma holBundleIso_tensor {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {A₁ A₂ B₁ B₂ : BundleData X 1}
    (hA : HolBundleIso d A₁ A₂) (hB : HolBundleIso d B₁ B₂) :
    HolBundleIso d (tensorLineData A₁ B₁) (tensorLineData A₂ B₂) := by
  rcases hA with ⟨φA, ψA, hlA, hrA⟩
  rcases hB with ⟨φB, ψB, hlB, hrB⟩
  let φ : HolBundleHom d (tensorLineData A₁ B₁) (tensorLineData A₂ B₂) :=
    { map := fun p q x => Matrix.of fun _ _ => φA.map p.1 q.1 x 0 0 * φB.map p.2 q.2 x 0 0
      map_holo := fun p q _ _ =>
        contMDiffOn_mul_c
          ((φA.map_holo p.1 q.1 0 0).mono fun _ hx => ⟨hx.1.1, hx.2.1⟩)
          ((φB.map_holo p.2 q.2 0 0).mono fun _ hx => ⟨hx.1.2, hx.2.2⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have h1 := congrFun (congrFun (φA.map_compat i.1 i'.1 j.1 j'.1 x
          ⟨⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.1.2.1⟩, hx.2.1⟩) 0) 0
        have h2 := congrFun (congrFun (φB.map_compat i.2 i'.2 j.2 j'.2 x
          ⟨⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.1.2.2⟩, hx.2.2⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1 h2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [h1, h2]
        ring }
  let ψ : HolBundleHom d (tensorLineData A₂ B₂) (tensorLineData A₁ B₁) :=
    { map := fun p q x => Matrix.of fun _ _ => ψA.map p.1 q.1 x 0 0 * ψB.map p.2 q.2 x 0 0
      map_holo := fun p q _ _ =>
        contMDiffOn_mul_c
          ((ψA.map_holo p.1 q.1 0 0).mono fun _ hx => ⟨hx.1.1, hx.2.1⟩)
          ((ψB.map_holo p.2 q.2 0 0).mono fun _ hx => ⟨hx.1.2, hx.2.2⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have h1 := congrFun (congrFun (ψA.map_compat i.1 i'.1 j.1 j'.1 x
          ⟨⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.1.2.1⟩, hx.2.1⟩) 0) 0
        have h2 := congrFun (congrFun (ψB.map_compat i.2 i'.2 j.2 j'.2 x
          ⟨⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.1.2.2⟩, hx.2.2⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1 h2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [h1, h2]
        ring }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have h1 := congrFun (congrFun (hlA i.1 j.1 x ⟨hx.1.1, hx.2.1⟩) 0) 0
    have h2 := congrFun (congrFun (hlB i.2 j.2 x ⟨hx.1.2, hx.2.2⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h1 h2
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (ψA.map i.1 j.1 x 0 0 * ψB.map i.2 j.2 x 0 0) *
          (φA.map j.1 i.1 x 0 0 * φB.map j.2 i.2 x 0 0)
        = (ψA.map i.1 j.1 x 0 0 * φA.map j.1 i.1 x 0 0) *
          (ψB.map i.2 j.2 x 0 0 * φB.map j.2 i.2 x 0 0) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have h1 := congrFun (congrFun (hrA i.1 j.1 x ⟨hx.1.1, hx.2.1⟩) 0) 0
    have h2 := congrFun (congrFun (hrB i.2 j.2 x ⟨hx.1.2, hx.2.2⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h1 h2
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (φA.map i.1 j.1 x 0 0 * φB.map i.2 j.2 x 0 0) *
          (ψA.map j.1 i.1 x 0 0 * ψB.map j.2 i.2 x 0 0)
        = (φA.map i.1 j.1 x 0 0 * ψA.map j.1 i.1 x 0 0) *
          (φB.map i.2 j.2 x 0 0 * ψB.map j.2 i.2 x 0 0) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

lemma holBundleIso_tensor_trivial_left {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {L : BundleData X 1} (hL : IsHolVecBundle d L) :
    HolBundleIso d (tensorLineData (trivialLineData X) L) L := by
  let φ : HolBundleHom d (tensorLineData (trivialLineData X) L) L :=
    { map := fun i j x => L.trans i j.2 x
      map_holo := fun i j p q => (hL.2.2.1 i j.2 p q).mono fun _ hx => ⟨hx.1, hx.2.2⟩
      map_compat := fun i i' j j' x hx => by
        have h1 := hL.2.2.2.2 i i' j'.2 x ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2.2⟩
        have h2 := hL.2.2.2.2 i j'.2 j.2 x ⟨⟨hx.1.1.1, hx.2.2⟩, hx.1.2.2⟩
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have h1' := congrFun (congrFun h1 0) 0
        have h2' := congrFun (congrFun h2 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1' h2'
        simp only [tensorLineData, trivialLineData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.one_apply_eq, one_mul]
        rw [h1', h2'] }
  let ψ : HolBundleHom d L (tensorLineData (trivialLineData X) L) :=
    { map := fun i j x => L.trans i.2 j x
      map_holo := fun i j p q => (hL.2.2.1 i.2 j p q).mono fun _ hx => ⟨hx.1.2, hx.2⟩
      map_compat := fun i i' j j' x hx => by
        have h1 := hL.2.2.2.2 i.2 i'.2 j' x ⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.2⟩
        have h2 := hL.2.2.2.2 i.2 j' j x ⟨⟨hx.1.1.1.2, hx.2⟩, hx.1.2⟩
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have h1' := congrFun (congrFun h1 0) 0
        have h2' := congrFun (congrFun h2 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at h1' h2'
        simp only [tensorLineData, trivialLineData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.one_apply_eq, one_mul]
        rw [h1', h2'] }
  exact ⟨φ, ψ,
    fun i j x hx => bundle_trans_inv hL ⟨hx.1.2, hx.2⟩,
    fun i j x hx => bundle_trans_inv hL ⟨hx.1, hx.2.2⟩⟩

lemma holBundleIso_tensor_assoc {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {A B C : BundleData X 1}
    (hA : IsHolVecBundle d A) (hB : IsHolVecBundle d B) (hC : IsHolVecBundle d C) :
    HolBundleIso d (tensorLineData (tensorLineData A B) C)
      (tensorLineData A (tensorLineData B C)) := by
  let φ : HolBundleHom d (tensorLineData (tensorLineData A B) C)
      (tensorLineData A (tensorLineData B C)) :=
    { map := fun i j x => Matrix.of fun _ _ =>
        A.trans i.1 j.1.1 x 0 0 * B.trans i.2.1 j.1.2 x 0 0 * C.trans i.2.2 j.2 x 0 0
      map_holo := fun i j _ _ =>
        contMDiffOn_mul_c
          (contMDiffOn_mul_c
            ((hA.2.2.1 i.1 j.1.1 0 0).mono fun _ hx => ⟨hx.1.1, hx.2.1.1⟩)
            ((hB.2.2.1 i.2.1 j.1.2 0 0).mono fun _ hx => ⟨hx.1.2.1, hx.2.1.2⟩))
          ((hC.2.2.1 i.2.2 j.2 0 0).mono fun _ hx => ⟨hx.1.2.2, hx.2.2⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hA1 := congrFun (congrFun (hA.2.2.2.2 i.1 i'.1 j'.1.1 x
          ⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.2.1.1⟩) 0) 0
        have hA2 := congrFun (congrFun (hA.2.2.2.2 i.1 j'.1.1 j.1.1 x
          ⟨⟨hx.1.1.1.1, hx.2.1.1⟩, hx.1.2.1.1⟩) 0) 0
        have hB1 := congrFun (congrFun (hB.2.2.2.2 i.2.1 i'.2.1 j'.1.2 x
          ⟨⟨hx.1.1.1.2.1, hx.1.1.2.2.1⟩, hx.2.1.2⟩) 0) 0
        have hB2 := congrFun (congrFun (hB.2.2.2.2 i.2.1 j'.1.2 j.1.2 x
          ⟨⟨hx.1.1.1.2.1, hx.2.1.2⟩, hx.1.2.1.2⟩) 0) 0
        have hC1 := congrFun (congrFun (hC.2.2.2.2 i.2.2 i'.2.2 j'.2 x
          ⟨⟨hx.1.1.1.2.2, hx.1.1.2.2.2⟩, hx.2.2⟩) 0) 0
        have hC2 := congrFun (congrFun (hC.2.2.2.2 i.2.2 j'.2 j.2 x
          ⟨⟨hx.1.1.1.2.2, hx.2.2⟩, hx.1.2.2⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at hA1 hA2 hB1 hB2 hC1 hC2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [← hA2, ← hA1, ← hB2, ← hB1, ← hC2, ← hC1]
        ring }
  let ψ : HolBundleHom d (tensorLineData A (tensorLineData B C))
      (tensorLineData (tensorLineData A B) C) :=
    { map := fun i j x => Matrix.of fun _ _ =>
        A.trans i.1.1 j.1 x 0 0 * B.trans i.1.2 j.2.1 x 0 0 * C.trans i.2 j.2.2 x 0 0
      map_holo := fun i j _ _ =>
        contMDiffOn_mul_c
          (contMDiffOn_mul_c
            ((hA.2.2.1 i.1.1 j.1 0 0).mono fun _ hx => ⟨hx.1.1.1, hx.2.1⟩)
            ((hB.2.2.1 i.1.2 j.2.1 0 0).mono fun _ hx => ⟨hx.1.1.2, hx.2.2.1⟩))
          ((hC.2.2.1 i.2 j.2.2 0 0).mono fun _ hx => ⟨hx.1.2, hx.2.2.2⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hA1 := congrFun (congrFun (hA.2.2.2.2 i.1.1 i'.1.1 j'.1 x
          ⟨⟨hx.1.1.1.1.1, hx.1.1.2.1.1⟩, hx.2.1⟩) 0) 0
        have hA2 := congrFun (congrFun (hA.2.2.2.2 i.1.1 j'.1 j.1 x
          ⟨⟨hx.1.1.1.1.1, hx.2.1⟩, hx.1.2.1⟩) 0) 0
        have hB1 := congrFun (congrFun (hB.2.2.2.2 i.1.2 i'.1.2 j'.2.1 x
          ⟨⟨hx.1.1.1.1.2, hx.1.1.2.1.2⟩, hx.2.2.1⟩) 0) 0
        have hB2 := congrFun (congrFun (hB.2.2.2.2 i.1.2 j'.2.1 j.2.1 x
          ⟨⟨hx.1.1.1.1.2, hx.2.2.1⟩, hx.1.2.2.1⟩) 0) 0
        have hC1 := congrFun (congrFun (hC.2.2.2.2 i.2 i'.2 j'.2.2 x
          ⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.2.2.2⟩) 0) 0
        have hC2 := congrFun (congrFun (hC.2.2.2.2 i.2 j'.2.2 j.2.2 x
          ⟨⟨hx.1.1.1.2, hx.2.2.2⟩, hx.1.2.2.2⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at hA1 hA2 hB1 hB2 hC1 hC2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [← hA2, ← hA1, ← hB2, ← hB1, ← hC2, ← hC1]
        ring }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hA1 := congrFun (congrFun (bundle_trans_inv hA ⟨hx.1.1.1, hx.2.1⟩) 0) 0
    have hB1 := congrFun (congrFun (bundle_trans_inv hB ⟨hx.1.1.2, hx.2.2.1⟩) 0) 0
    have hC1 := congrFun (congrFun (bundle_trans_inv hC ⟨hx.1.2, hx.2.2.2⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hA1 hB1 hC1
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (A.trans i.1.1 j.1 x 0 0 * B.trans i.1.2 j.2.1 x 0 0 * C.trans i.2 j.2.2 x 0 0) *
          (A.trans j.1 i.1.1 x 0 0 * B.trans j.2.1 i.1.2 x 0 0 * C.trans j.2.2 i.2 x 0 0)
        = (A.trans i.1.1 j.1 x 0 0 * A.trans j.1 i.1.1 x 0 0) *
          (B.trans i.1.2 j.2.1 x 0 0 * B.trans j.2.1 i.1.2 x 0 0) *
          (C.trans i.2 j.2.2 x 0 0 * C.trans j.2.2 i.2 x 0 0) := by ring
      _ = 1 * 1 * 1 := by rw [hA1, hB1, hC1]
      _ = 1 := by ring
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hA1 := congrFun (congrFun (bundle_trans_inv hA ⟨hx.1.1, hx.2.1.1⟩) 0) 0
    have hB1 := congrFun (congrFun (bundle_trans_inv hB ⟨hx.1.2.1, hx.2.1.2⟩) 0) 0
    have hC1 := congrFun (congrFun (bundle_trans_inv hC ⟨hx.1.2.2, hx.2.2⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hA1 hB1 hC1
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (A.trans i.1 j.1.1 x 0 0 * B.trans i.2.1 j.1.2 x 0 0 * C.trans i.2.2 j.2 x 0 0) *
          (A.trans j.1.1 i.1 x 0 0 * B.trans j.1.2 i.2.1 x 0 0 * C.trans j.2 i.2.2 x 0 0)
        = (A.trans i.1 j.1.1 x 0 0 * A.trans j.1.1 i.1 x 0 0) *
          (B.trans i.2.1 j.1.2 x 0 0 * B.trans j.1.2 i.2.1 x 0 0) *
          (C.trans i.2.2 j.2 x 0 0 * C.trans j.2 i.2.2 x 0 0) := by ring
      _ = 1 * 1 * 1 := by rw [hA1, hB1, hC1]
      _ = 1 := by ring

lemma holBundleIso_tensor_comm {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {A B : BundleData X 1} (hA : IsHolVecBundle d A) (hB : IsHolVecBundle d B) :
    HolBundleIso d (tensorLineData A B) (tensorLineData B A) := by
  let φ : HolBundleHom d (tensorLineData A B) (tensorLineData B A) :=
    { map := fun i j x => Matrix.of fun _ _ => B.trans i.1 j.2 x 0 0 * A.trans i.2 j.1 x 0 0
      map_holo := fun i j _ _ =>
        contMDiffOn_mul_c
          ((hB.2.2.1 i.1 j.2 0 0).mono fun _ hx => ⟨hx.1.1, hx.2.2⟩)
          ((hA.2.2.1 i.2 j.1 0 0).mono fun _ hx => ⟨hx.1.2, hx.2.1⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hB1 := congrFun (congrFun (hB.2.2.2.2 i.1 i'.1 j'.2 x
          ⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.2.2⟩) 0) 0
        have hB2 := congrFun (congrFun (hB.2.2.2.2 i.1 j'.2 j.2 x
          ⟨⟨hx.1.1.1.1, hx.2.2⟩, hx.1.2.2⟩) 0) 0
        have hA1 := congrFun (congrFun (hA.2.2.2.2 i.2 i'.2 j'.1 x
          ⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.2.1⟩) 0) 0
        have hA2 := congrFun (congrFun (hA.2.2.2.2 i.2 j'.1 j.1 x
          ⟨⟨hx.1.1.1.2, hx.2.1⟩, hx.1.2.1⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at hA1 hA2 hB1 hB2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [← hA2, ← hA1, ← hB2, ← hB1]
        ring }
  let ψ : HolBundleHom d (tensorLineData B A) (tensorLineData A B) :=
    { map := fun i j x => Matrix.of fun _ _ => A.trans i.1 j.2 x 0 0 * B.trans i.2 j.1 x 0 0
      map_holo := fun i j _ _ =>
        contMDiffOn_mul_c
          ((hA.2.2.1 i.1 j.2 0 0).mono fun _ hx => ⟨hx.1.1, hx.2.2⟩)
          ((hB.2.2.1 i.2 j.1 0 0).mono fun _ hx => ⟨hx.1.2, hx.2.1⟩)
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hA1 := congrFun (congrFun (hA.2.2.2.2 i.1 i'.1 j'.2 x
          ⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.2.2⟩) 0) 0
        have hA2 := congrFun (congrFun (hA.2.2.2.2 i.1 j'.2 j.2 x
          ⟨⟨hx.1.1.1.1, hx.2.2⟩, hx.1.2.2⟩) 0) 0
        have hB1 := congrFun (congrFun (hB.2.2.2.2 i.2 i'.2 j'.1 x
          ⟨⟨hx.1.1.1.2, hx.1.1.2.2⟩, hx.2.1⟩) 0) 0
        have hB2 := congrFun (congrFun (hB.2.2.2.2 i.2 j'.1 j.1 x
          ⟨⟨hx.1.1.1.2, hx.2.1⟩, hx.1.2.1⟩) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one] at hA1 hA2 hB1 hB2
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        rw [← hA2, ← hA1, ← hB2, ← hB1]
        ring }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hA1 := congrFun (congrFun (bundle_trans_inv hA ⟨hx.1.1, hx.2.2⟩) 0) 0
    have hB1 := congrFun (congrFun (bundle_trans_inv hB ⟨hx.1.2, hx.2.1⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hA1 hB1
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (A.trans i.1 j.2 x 0 0 * B.trans i.2 j.1 x 0 0) *
          (B.trans j.1 i.2 x 0 0 * A.trans j.2 i.1 x 0 0)
        = (A.trans i.1 j.2 x 0 0 * A.trans j.2 i.1 x 0 0) *
          (B.trans i.2 j.1 x 0 0 * B.trans j.1 i.2 x 0 0) := by ring
      _ = 1 * 1 := by rw [hA1, hB1]
      _ = 1 := one_mul 1
  · intro i j x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hB1 := congrFun (congrFun (bundle_trans_inv hB ⟨hx.1.1, hx.2.2⟩) 0) 0
    have hA1 := congrFun (congrFun (bundle_trans_inv hA ⟨hx.1.2, hx.2.1⟩) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hA1 hB1
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    calc (B.trans i.1 j.2 x 0 0 * A.trans i.2 j.1 x 0 0) *
          (A.trans j.1 i.2 x 0 0 * B.trans j.2 i.1 x 0 0)
        = (B.trans i.1 j.2 x 0 0 * B.trans j.2 i.1 x 0 0) *
          (A.trans i.2 j.1 x 0 0 * A.trans j.1 i.2 x 0 0) := by ring
      _ = 1 * 1 := by rw [hB1, hA1]
      _ = 1 := one_mul 1

lemma holBundleIso_tensor_cancel_right {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {A B C : BundleData X 1}
    (hA : IsHolVecBundle d A) (hB : IsHolVecBundle d B) (hC : IsHolVecBundle d C)
    (h : HolBundleIso d (tensorLineData A C) (tensorLineData B C)) :
    HolBundleIso d A B := by
  rcases h with ⟨φ, ψ, hl, hr⟩
  let cancelHom {P Q : BundleData X 1} (hP : IsHolVecBundle d P) (hQ : IsHolVecBundle d Q)
      (F : HolBundleHom d (tensorLineData P C) (tensorLineData Q C)) : HolBundleHom d P Q :=
    { map := fun i j x =>
        let k := Classical.choose (hC.2.1 x)
        F.map (i, k) (j, k) x
      map_holo := fun i j p q => by
        refine contMDiffOn_of_locally fun x hx => ?_
        rcases hC.2.1 x with ⟨k, hxk⟩
        refine ⟨C.openSet k, hC.1 k, hxk, ?_⟩
        have hloc : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
            (fun y => F.map (i, k) (j, k) y p q) ((Q.openSet i ∩ P.openSet j) ∩ C.openSet k) :=
          (F.map_holo (i, k) (j, k) p q).mono fun _ hy => ⟨⟨hy.1.1, hy.2⟩, ⟨hy.1.2, hy.2⟩⟩
        refine hloc.congr fun y hy => ?_
        let k' := Classical.choose (hC.2.1 y)
        have hyk' : y ∈ C.openSet k' := Classical.choose_spec (hC.2.1 y)
        have hc := F.map_compat (i, k') (i, k) (j, k') (j, k) y
          ⟨⟨⟨⟨hy.1.1, hyk'⟩, ⟨hy.1.1, hy.2⟩⟩, ⟨hy.1.2, hyk'⟩⟩, ⟨hy.1.2, hy.2⟩⟩
        have hCinv := congrFun (congrFun (bundle_trans_inv hC ⟨hyk', hy.2⟩) 0) 0
        have hQi := congrFun (congrFun (hQ.2.2.2.1 i y hy.1.1) 0) 0
        have hPj := congrFun (congrFun (hP.2.2.2.1 j y hy.1.2) 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hCinv hQi hPj
        rw [Fin.eq_zero p, Fin.eq_zero q]
        have hc0 := congrFun (congrFun hc 0) 0
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at hc0
        rw [hQi, hPj, one_mul, one_mul] at hc0
        calc F.map (i, k') (j, k') y 0 0
            = C.trans k' k y 0 0 * F.map (i, k) (j, k) y 0 0 * C.trans k k' y 0 0 := hc0
          _ = (C.trans k' k y 0 0 * C.trans k k' y 0 0) * F.map (i, k) (j, k) y 0 0 := by ring
          _ = F.map (i, k) (j, k) y 0 0 := by rw [hCinv, one_mul]
      map_compat := fun i i' j j' x hx => by
        let k := Classical.choose (hC.2.1 x)
        have hxk : x ∈ C.openSet k := Classical.choose_spec (hC.2.1 x)
        have hc := F.map_compat (i, k) (i', k) (j, k) (j', k) x
          ⟨⟨⟨⟨hx.1.1.1, hxk⟩, ⟨hx.1.1.2, hxk⟩⟩, ⟨hx.1.2, hxk⟩⟩, ⟨hx.2, hxk⟩⟩
        have hCk := congrFun (congrFun (hC.2.2.2.1 k x hxk) 0) 0
        simp only [Matrix.one_apply_eq] at hCk
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hc0 := congrFun (congrFun hc 0) 0
        simp only [tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply] at hc0 ⊢
        rw [hCk, mul_one, mul_one] at hc0
        exact hc0 }
  refine ⟨cancelHom hA hB φ, cancelHom hB hA ψ, ?_, ?_⟩
  · intro i j x hx
    let k := Classical.choose (hC.2.1 x)
    have hxk : x ∈ C.openSet k := Classical.choose_spec (hC.2.1 x)
    exact hl (i, k) (j, k) x ⟨⟨hx.1, hxk⟩, ⟨hx.2, hxk⟩⟩
  · intro i j x hx
    let k := Classical.choose (hC.2.1 x)
    have hxk : x ∈ C.openSet k := Classical.choose_spec (hC.2.1 x)
    exact hr (i, k) (j, k) x ⟨⟨hx.1, hxk⟩, ⟨hx.2, hxk⟩⟩

lemma holBundleSES_directSum {d r₁ r₂ : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E₁ : BundleData X r₁} {E₂ : BundleData X r₂}
    (h₁ : IsHolVecBundle d E₁) (h₂ : IsHolVecBundle d E₂) :
    HolBundleSES d E₁ (directSumData E₁ E₂) E₂ := by
  let ι : HolBundleHom d E₁ (directSumData E₁ E₂) :=
    { map := fun i j x => Matrix.of fun p q =>
        Fin.addCases (fun p₁ => E₁.trans i.1 j x p₁ q) (fun _ => 0) p
      map_holo := fun i j p q => by
        refine Fin.addCases (fun p₁ => ?_) (fun _ => ?_) p
        · simpa using (h₁.2.2.1 i.1 j p₁ q).mono fun _ hx => ⟨hx.1.1, hx.2⟩
        · simpa using contMDiffOn_const
      map_compat := fun i i' j j' x hx => by
        have hA := h₁.2.2.2.2 i.1 i'.1 j' x ⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.2⟩
        have hB := h₁.2.2.2.2 i.1 j' j x ⟨⟨hx.1.1.1.1, hx.2⟩, hx.1.2⟩
        ext p q
        simp only [Matrix.mul_apply, Fin.sum_univ_add, directSumData, Matrix.of_apply]
        refine Fin.addCases (fun p₁ => ?_) (fun p₂ => ?_) p
        · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero,
            Finset.sum_const_zero, add_zero]
          have h1 : ∀ k, (∑ m : Fin r₁, E₁.trans i.1 i'.1 x p₁ m * E₁.trans i'.1 j' x m k) =
              E₁.trans i.1 j' x p₁ k := fun k => congrFun (congrFun hA p₁) k
          simp_rw [h1]
          exact (congrFun (congrFun hB p₁) q).symm
        · simp [Fin.addCases_right] }
  let π : HolBundleHom d (directSumData E₁ E₂) E₂ :=
    { map := fun i j x => Matrix.of fun p q =>
        Fin.addCases (fun _ => 0) (fun q₂ => E₂.trans i j.2 x p q₂) q
      map_holo := fun i j p q => by
        refine Fin.addCases (fun _ => ?_) (fun q₂ => ?_) q
        · simpa using contMDiffOn_const
        · simpa using (h₂.2.2.1 i j.2 p q₂).mono fun _ hx => ⟨hx.1, hx.2.2⟩
      map_compat := fun i i' j j' x hx => by
        have hA := h₂.2.2.2.2 i i' j'.2 x ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2.2⟩
        have hB := h₂.2.2.2.2 i j'.2 j.2 x ⟨⟨hx.1.1.1, hx.2.2⟩, hx.1.2.2⟩
        ext p q
        simp only [Matrix.mul_apply, Fin.sum_univ_add, directSumData, Matrix.of_apply]
        refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q
        · simp [Fin.addCases_left]
        · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero,
            Finset.sum_const_zero, zero_add]
          have h1 : ∀ m, (∑ k : Fin r₂, E₂.trans i i' x p k * E₂.trans i' j'.2 x k m) =
              E₂.trans i j'.2 x p m := fun m => congrFun (congrFun hA p) m
          simp_rw [h1]
          exact (congrFun (congrFun hB p) q₂).symm }
  refine ⟨ι, π, fun i' i i'' x hx => ⟨?_, ?_, ?_⟩⟩
  · ext p q
    simp [ι, π, Matrix.mul_apply, Fin.sum_univ_add]
  · intro u v huv
    have hinv := bundle_trans_inv h₁ ⟨hx.1.1, hx.1.2.1⟩
    have h1 : E₁.trans i.1 i' x *ᵥ u = E₁.trans i.1 i' x *ᵥ v := by
      ext p₁
      have := congrFun huv (Fin.castAdd r₂ p₁)
      simpa [ι, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
    have h2 : E₁.trans i' i.1 x *ᵥ (E₁.trans i.1 i' x *ᵥ u) =
        E₁.trans i' i.1 x *ᵥ (E₁.trans i.1 i' x *ᵥ v) := congrArg _ h1
    simpa [Matrix.mulVec_mulVec, hinv] using h2
  · intro w
    have hinv := bundle_trans_inv h₂ ⟨hx.2, hx.1.2.2⟩
    refine ⟨fun q => Fin.addCases (fun _ => 0) (fun q₂ => (E₂.trans i.2 i'' x *ᵥ w) q₂) q, ?_⟩
    ext p
    have h1 : (E₂.trans i'' i.2 x *ᵥ (E₂.trans i.2 i'' x *ᵥ w)) p = w p := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    simpa [π, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add] using h1

/-! ### Determinant isomorphism for an arbitrary short exact sequence -/

def blockCols {r' r'' : ℕ} (A : Matrix (Fin (r' + r'')) (Fin r') ℂ)
    (B : Matrix (Fin (r' + r'')) (Fin r'') ℂ) :
    Matrix (Fin (r' + r'')) (Fin (r' + r'')) ℂ :=
  Matrix.of fun p q => Fin.addCases (fun q₁ => A p q₁) (fun q₂ => B p q₂) q

def upperBlock {r' r'' : ℕ} (A : Matrix (Fin r') (Fin r') ℂ)
    (B : Matrix (Fin r') (Fin r'') ℂ) (D : Matrix (Fin r'') (Fin r'') ℂ) :
    Matrix (Fin (r' + r'')) (Fin (r' + r'')) ℂ :=
  Matrix.of fun p q =>
    Fin.addCases
      (fun p₁ => Fin.addCases (fun q₁ => A p₁ q₁) (fun q₂ => B p₁ q₂) q)
      (fun p₂ => Fin.addCases (fun _ => 0) (fun q₂ => D p₂ q₂) q) p

lemma det_upperBlock {r' r'' : ℕ} (A : Matrix (Fin r') (Fin r') ℂ)
    (B : Matrix (Fin r') (Fin r'') ℂ) (D : Matrix (Fin r'') (Fin r'') ℂ) :
    (upperBlock A B D).det = A.det * D.det := by
  have heq : (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (upperBlock A B D)) =
      Matrix.fromBlocks A B 0 D := by
    ext p q
    cases p with
    | inl p₁ =>
      cases q with
      | inl q₁ => simp [upperBlock, Matrix.fromBlocks]
      | inr q₂ => simp [upperBlock, Matrix.fromBlocks]
    | inr p₂ =>
      cases q with
      | inl q₁ => simp [upperBlock, Matrix.fromBlocks]
      | inr q₂ => simp [upperBlock, Matrix.fromBlocks]
  rw [← Matrix.det_reindex_self finSumFinEquiv.symm (upperBlock A B D), heq,
      Matrix.det_fromBlocks_zero₂₁]

lemma mul_blockCols {r' r'' : ℕ} (G : Matrix (Fin (r' + r'')) (Fin (r' + r'')) ℂ)
    (A : Matrix (Fin (r' + r'')) (Fin r') ℂ) (B : Matrix (Fin (r' + r'')) (Fin r'') ℂ) :
    G * blockCols A B = blockCols (G * A) (G * B) := by
  ext p q
  refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q
  · simp [blockCols, Matrix.mul_apply]
  · simp [blockCols, Matrix.mul_apply]

lemma blockCols_mul_upperBlock {r' r'' : ℕ}
    (A : Matrix (Fin (r' + r'')) (Fin r') ℂ) (B : Matrix (Fin (r' + r'')) (Fin r'') ℂ)
    (G' : Matrix (Fin r') (Fin r') ℂ) (K : Matrix (Fin r') (Fin r'') ℂ)
    (D : Matrix (Fin r'') (Fin r'') ℂ) :
    blockCols A B * upperBlock G' K D = blockCols (A * G') (A * K + B * D) := by
  ext p q
  simp only [Matrix.mul_apply, Fin.sum_univ_add, blockCols, upperBlock, Matrix.of_apply]
  refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q
  · simp [Fin.addCases_left]
  · simp [Fin.addCases_right, Matrix.add_apply, Matrix.mul_apply]

lemma ses_exists_right_inv {m n : ℕ} (π : Matrix (Fin m) (Fin n) ℂ)
    (hsurj : Function.Surjective (Matrix.mulVecLin π)) :
    ∃ σ : Matrix (Fin n) (Fin m) ℂ, π * σ = 1 := by
  have hcol : ∀ j : Fin m, ∃ u : Fin n → ℂ, π *ᵥ u = Pi.single j 1 :=
    fun j => hsurj (Pi.single j 1)
  let σ : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun i j => Classical.choose (hcol j) i
  refine ⟨σ, ?_⟩
  ext p q
  have hq := congrFun (Classical.choose_spec (hcol q)) p
  simpa [σ, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
    eq_comm] using hq

lemma ses_range_eq_ker {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ)
    (h0 : π * ι = 0) (hinj : Function.Injective (Matrix.mulVecLin ι))
    (hsurj : Function.Surjective (Matrix.mulVecLin π)) :
    LinearMap.range (Matrix.mulVecLin ι) = LinearMap.ker (Matrix.mulVecLin π) := by
  have hle : LinearMap.range (Matrix.mulVecLin ι) ≤ LinearMap.ker (Matrix.mulVecLin π) := by
    rintro _ ⟨u, rfl⟩
    change π *ᵥ (ι *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hfr_range_ι : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin ι)) = r' := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfr_range_π : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin π)) = r'' := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hfr_rn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin π)
  rw [Module.finrank_fin_fun, hfr_range_π] at hfr_rn
  have hfr_ker_π : Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin π)) = r' := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr_range_ι, hfr_ker_π])

lemma ses_det_ratio_indep {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ)
    (h0 : π * ι = 0) (hinj : Function.Injective (Matrix.mulVecLin ι))
    (hsurj : Function.Surjective (Matrix.mulVecLin π))
    (σ₁ σ₂ : Matrix (Fin (r' + r'')) (Fin r'') ℂ)
    (h₁ : (π * σ₁).det ≠ 0) (h₂ : (π * σ₂).det ≠ 0) :
    (blockCols ι σ₁).det / (π * σ₁).det = (blockCols ι σ₂).det / (π * σ₂).det := by
  let U₁ := σ₁ * (π * σ₁)⁻¹
  let U₂ := σ₂ * (π * σ₂)⁻¹
  have hπU₁ : π * U₁ = 1 := by
    simp only [U₁, ← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (π * σ₁) (isUnit_iff_ne_zero.mpr h₁)
  have hπU₂ : π * U₂ = 1 := by
    simp only [U₂, ← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv (π * σ₂) (isUnit_iff_ne_zero.mpr h₂)
  have hdiff : π * (U₂ - U₁) = 0 := by rw [Matrix.mul_sub, hπU₂, hπU₁, sub_self]
  have hrk := ses_range_eq_ker ι π h0 hinj hsurj
  have hcol : ∀ j : Fin r'', ∃ k : Fin r' → ℂ, ι *ᵥ k = fun i => (U₂ - U₁) i j := by
    intro j
    have hmem : (fun i => (U₂ - U₁) i j) ∈ LinearMap.ker (Matrix.mulVecLin π) := by
      change π *ᵥ (fun i => (U₂ - U₁) i j) = 0
      ext p
      have := congrFun (congrFun hdiff p) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    rw [← hrk] at hmem
    exact hmem
  let K : Matrix (Fin r') (Fin r'') ℂ := Matrix.of fun i j => Classical.choose (hcol j) i
  have hιK : ι * K = U₂ - U₁ := by
    ext p q
    have := congrFun (Classical.choose_spec (hcol q)) p
    simpa [K, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hU₂ : blockCols ι U₂ = blockCols ι U₁ * upperBlock 1 K 1 := by
    rw [blockCols_mul_upperBlock, Matrix.mul_one, Matrix.mul_one, hιK, sub_add_cancel]
  have hdetU : (blockCols ι U₂).det = (blockCols ι U₁).det := by
    rw [hU₂, Matrix.det_mul, det_upperBlock, Matrix.det_one, Matrix.det_one, mul_one, mul_one]
  have hσ₁ : blockCols ι σ₁ = blockCols ι U₁ * upperBlock 1 0 (π * σ₁) := by
    rw [blockCols_mul_upperBlock, Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    simp only [U₁, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (π * σ₁) (isUnit_iff_ne_zero.mpr h₁), Matrix.mul_one]
  have hσ₂ : blockCols ι σ₂ = blockCols ι U₂ * upperBlock 1 0 (π * σ₂) := by
    rw [blockCols_mul_upperBlock, Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    simp only [U₂, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (π * σ₂) (isUnit_iff_ne_zero.mpr h₂), Matrix.mul_one]
  have hd₁ : (blockCols ι σ₁).det = (blockCols ι U₁).det * (π * σ₁).det := by
    rw [hσ₁, Matrix.det_mul, det_upperBlock, Matrix.det_one, one_mul]
  have hd₂ : (blockCols ι σ₂).det = (blockCols ι U₂).det * (π * σ₂).det := by
    rw [hσ₂, Matrix.det_mul, det_upperBlock, Matrix.det_one, one_mul]
  rw [hd₁, hd₂, hdetU, mul_div_cancel_right₀ _ h₁, mul_div_cancel_right₀ _ h₂]

lemma ses_det_ratio_ne_zero {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ)
    (h0 : π * ι = 0) (hinj : Function.Injective (Matrix.mulVecLin ι))
    (hsurj : Function.Surjective (Matrix.mulVecLin π))
    (σ : Matrix (Fin (r' + r'')) (Fin r'') ℂ) (hσ : (π * σ).det ≠ 0) :
    (blockCols ι σ).det / (π * σ).det ≠ 0 := by
  rcases ses_exists_right_inv π hsurj with ⟨σ₀, hσ₀⟩
  have hdet₀ : (π * σ₀).det ≠ 0 := by rw [hσ₀, Matrix.det_one]; exact one_ne_zero
  rw [ses_det_ratio_indep ι π h0 hinj hsurj σ σ₀ hσ hdet₀, hσ₀, Matrix.det_one, div_one]
  have hB_inj : Function.Injective (Matrix.mulVecLin (blockCols ι σ₀)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v₁ : Fin r' → ℂ := fun i => v (Fin.castAdd r'' i)
    let v₂ : Fin r'' → ℂ := fun j => v (Fin.natAdd r' j)
    have hsplit : ι *ᵥ v₁ + σ₀ *ᵥ v₂ = 0 := by
      ext p
      have := congrFun hv p
      simpa [blockCols, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        v₁, v₂] using this
    have hv₂ : v₂ = 0 := by
      have := congrArg (Matrix.mulVec π) hsplit
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, hσ₀,
        Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, Matrix.mulVec_zero] at this
      exact this
    have hv₁ : v₁ = 0 := by
      rw [hv₂, Matrix.mulVec_zero, add_zero] at hsplit
      exact hinj (by simpa [Matrix.mulVecLin_apply] using hsplit)
    ext k
    refine Fin.addCases (fun k₁ => congrFun hv₁ k₁) (fun k₂ => congrFun hv₂ k₂) k
  have hB_surj : Function.Surjective (Matrix.mulVecLin (blockCols ι σ₀)) :=
    LinearMap.injective_iff_surjective.mp hB_inj
  rcases ses_exists_right_inv (blockCols ι σ₀) hB_surj with ⟨R, hR⟩
  intro hdet
  have : ((blockCols ι σ₀) * R).det = 0 := by rw [Matrix.det_mul, hdet, zero_mul]
  rw [hR, Matrix.det_one] at this
  exact one_ne_zero this

open Classical in
noncomputable def sesDetScalar {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ) : ℂ :=
  if h : ∃ σ : Matrix (Fin (r' + r'')) (Fin r'') ℂ, (π * σ).det ≠ 0 then
    (blockCols ι (Classical.choose h)).det / (π * Classical.choose h).det
  else 0

lemma sesDetScalar_eq {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ)
    (h0 : π * ι = 0) (hinj : Function.Injective (Matrix.mulVecLin ι))
    (hsurj : Function.Surjective (Matrix.mulVecLin π))
    (σ : Matrix (Fin (r' + r'')) (Fin r'') ℂ) (hσ : (π * σ).det ≠ 0) :
    sesDetScalar ι π = (blockCols ι σ).det / (π * σ).det := by
  have hex : ∃ σ' : Matrix (Fin (r' + r'')) (Fin r'') ℂ, (π * σ').det ≠ 0 := ⟨σ, hσ⟩
  simp only [sesDetScalar, dif_pos hex]
  exact ses_det_ratio_indep ι π h0 hinj hsurj _ σ (Classical.choose_spec hex) hσ

lemma sesDetScalar_ne_zero {r' r'' : ℕ}
    (ι : Matrix (Fin (r' + r'')) (Fin r') ℂ) (π : Matrix (Fin r'') (Fin (r' + r'')) ℂ)
    (h0 : π * ι = 0) (hinj : Function.Injective (Matrix.mulVecLin ι))
    (hsurj : Function.Surjective (Matrix.mulVecLin π)) :
    sesDetScalar ι π ≠ 0 := by
  rcases ses_exists_right_inv π hsurj with ⟨σ, hσ⟩
  have hdet : (π * σ).det ≠ 0 := by rw [hσ, Matrix.det_one]; exact one_ne_zero
  rw [sesDetScalar_eq ι π h0 hinj hsurj σ hdet]
  exact ses_det_ratio_ne_zero ι π h0 hinj hsurj σ hdet

lemma detBundle_ses_iso {d r' r'' : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold 𝓘(ℂ, Coordinates d) ω X]
    {E' : BundleData X r'} {E : BundleData X (r' + r'')} {E'' : BundleData X r''}
    (hE' : IsHolVecBundle d E') (hE : IsHolVecBundle d E) (hE'' : IsHolVecBundle d E'')
    (hses : HolBundleSES d E' E E'') :
    HolBundleIso d (tensorLineData (detData E') (detData E'')) (detData E) := by
  rcases hses with ⟨ι, π, hEX⟩
  have hholo : ∀ i j k, ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
      (fun x => sesDetScalar (ι.map i j x) (π.map k i x))
      (E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) := by
    intro i j k
    refine contMDiffOn_of_locally fun x hx => ?_
    have hex_x := hEX j i k x ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩
    rcases ses_exists_right_inv (π.map k i x) hex_x.2.2 with ⟨σ₀, hσ₀⟩
    have hcont_det : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
        (fun y => (π.map k i y * σ₀).det) (E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) :=
      contMDiffOn_matrix_det fun p q =>
        contMDiffOn_matrix_mul (B := fun _ => σ₀)
          (fun a b => (π.map_holo k i a b).mono
            (fun (_ : X) (hy : _ ∈ E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) =>
              ⟨hy.2.2, hy.1⟩))
          (fun _ _ => contMDiffOn_const) p q
    have hopen_s : IsOpen (E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) :=
      (hE.1 i).inter ((hE'.1 j).inter (hE''.1 k))
    let U : Set X := (E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) ∩
      (fun y => (π.map k i y * σ₀).det) ⁻¹' {z : ℂ | z ≠ 0}
    have hU_open : IsOpen U :=
      hcont_det.continuousOn.isOpen_inter_preimage hopen_s isOpen_ne
    have hxU : x ∈ U := ⟨hx, by
      change (π.map k i x * σ₀).det ≠ 0
      rw [hσ₀, Matrix.det_one]
      exact one_ne_zero⟩
    refine ⟨U, hU_open, hxU, ?_⟩
    have hnum : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
        (fun y => (blockCols (ι.map i j y) σ₀).det)
        ((E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) ∩ U) :=
      contMDiffOn_matrix_det fun p q => by
        refine Fin.addCases (fun q₁ => ?_) (fun _ => ?_) q
        · simpa [blockCols] using (ι.map_holo i j p q₁).mono fun _ hy => ⟨hy.1.1, hy.1.2.1⟩
        · simpa [blockCols] using contMDiffOn_const
    have hden : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
        (fun y => (π.map k i y * σ₀).det)
        ((E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) ∩ U) :=
      hcont_det.mono Set.inter_subset_left
    have hdiv : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω
        (fun y => (blockCols (ι.map i j y) σ₀).det / (π.map k i y * σ₀).det)
        ((E.openSet i ∩ (E'.openSet j ∩ E''.openSet k)) ∩ U) :=
      contMDiffOn_div_c hnum hden fun y hy => hy.2.2
    refine hdiv.congr fun y hy => ?_
    have hex_y := hEX j i k y ⟨⟨hy.1.2.1, hy.1.1⟩, hy.1.2.2⟩
    exact sesDetScalar_eq _ _ hex_y.1 hex_y.2.1 hex_y.2.2 σ₀ hy.2.2
  have hcompat : ∀ i i' j j' k k' x,
      x ∈ E.openSet i ∩ E.openSet i' ∩ E'.openSet j ∩ E'.openSet j' ∩
        E''.openSet k ∩ E''.openSet k' →
      sesDetScalar (ι.map i j x) (π.map k i x) =
        (E.trans i i' x).det * sesDetScalar (ι.map i' j' x) (π.map k' i' x) *
          ((E'.trans j' j x).det * (E''.trans k' k x).det) := by
    intro i i' j j' k k' x hx
    have hxi : x ∈ E.openSet i := hx.1.1.1.1.1
    have hxi' : x ∈ E.openSet i' := hx.1.1.1.1.2
    have hxj : x ∈ E'.openSet j := hx.1.1.1.2
    have hxj' : x ∈ E'.openSet j' := hx.1.1.2
    have hxk : x ∈ E''.openSet k := hx.1.2
    have hxk' : x ∈ E''.openSet k' := hx.2
    have hex1 := hEX j i k x ⟨⟨hxj, hxi⟩, hxk⟩
    have hex2 := hEX j' i' k' x ⟨⟨hxj', hxi'⟩, hxk'⟩
    have hι := ι.map_compat i i' j j' x ⟨⟨⟨hxi, hxi'⟩, hxj⟩, hxj'⟩
    have hπ := π.map_compat k k' i i' x ⟨⟨⟨hxk, hxk'⟩, hxi⟩, hxi'⟩
    rcases ses_exists_right_inv (π.map k' i' x) hex2.2.2 with ⟨σ₀, hσ₀⟩
    have hdet₀ : (π.map k' i' x * σ₀).det ≠ 0 := by rw [hσ₀, Matrix.det_one]; exact one_ne_zero
    let σ := E.trans i i' x * σ₀
    have hπσ : π.map k i x * σ = E''.trans k k' x := by
      simp only [σ, hπ, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (E.trans i' i x), bundle_trans_inv hE ⟨hxi', hxi⟩, Matrix.one_mul,
        hσ₀, Matrix.mul_one]
    have hdetE'' : (E''.trans k k' x).det * (E''.trans k' k x).det = 1 :=
      bundle_trans_det_inv hE'' ⟨hxk, hxk'⟩
    have hdetE''_ne : (E''.trans k k' x).det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdetE''; exact zero_ne_one hdetE''
    have hdetσ : (π.map k i x * σ).det ≠ 0 := by rw [hπσ]; exact hdetE''_ne
    rw [sesDetScalar_eq _ _ hex1.1 hex1.2.1 hex1.2.2 σ hdetσ,
        sesDetScalar_eq _ _ hex2.1 hex2.2.1 hex2.2.2 σ₀ hdet₀, hσ₀, Matrix.det_one, div_one, hπσ]
    have hB : blockCols (ι.map i j x) σ =
        E.trans i i' x * blockCols (ι.map i' j' x) σ₀ * upperBlock (E'.trans j' j x) 0 1 := by
      rw [mul_blockCols, blockCols_mul_upperBlock, Matrix.mul_zero, Matrix.mul_one, zero_add,
        ← hι]
    rw [hB, Matrix.det_mul, Matrix.det_mul, det_upperBlock, Matrix.det_one, mul_one]
    have hinv_eq : ((E''.trans k k' x).det)⁻¹ = (E''.trans k' k x).det :=
      inv_eq_of_mul_eq_one_right hdetE''
    rw [div_eq_mul_inv, hinv_eq]
    ring
  let φ : HolBundleHom d (tensorLineData (detData E') (detData E'')) (detData E) :=
    { map := fun i jk x => Matrix.of fun _ _ => sesDetScalar (ι.map i jk.1 x) (π.map jk.2 i x)
      map_holo := fun i jk _ _ => hholo i jk.1 jk.2
      map_compat := fun i i' j j' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        simp only [detData, tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        exact hcompat i i' j.1 j'.1 j.2 j'.2 x
          ⟨⟨⟨⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2.1⟩, hx.2.1⟩, hx.1.2.2⟩, hx.2.2⟩ }
  let ψ : HolBundleHom d (detData E) (tensorLineData (detData E') (detData E'')) :=
    { map := fun jk i x => Matrix.of fun _ _ => (sesDetScalar (ι.map i jk.1 x) (π.map jk.2 i x))⁻¹
      map_holo := fun jk i _ _ =>
        contMDiffOn_inv_complex
          ((hholo i jk.1 jk.2).mono fun (_ : X)
            (hx : _ ∈ (E'.openSet jk.1 ∩ E''.openSet jk.2) ∩ E.openSet i) => ⟨hx.2, hx.1⟩)
          (fun x hx =>
            let hex := hEX jk.1 i jk.2 x ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
            sesDetScalar_ne_zero _ _ hex.1 hex.2.1 hex.2.2)
      map_compat := fun j j' i i' x hx => by
        ext a b
        rw [Fin.eq_zero a, Fin.eq_zero b]
        have hcomp := hcompat i' i j'.1 j.1 j'.2 j.2 x
          ⟨⟨⟨⟨⟨hx.2, hx.1.2⟩, hx.1.1.2.1⟩, hx.1.1.1.1⟩, hx.1.1.2.2⟩, hx.1.1.1.2⟩
        have hEinv := bundle_trans_det_inv hE ⟨hx.1.2, hx.2⟩
        have hE'inv := bundle_trans_det_inv hE' ⟨hx.1.1.1.1, hx.1.1.2.1⟩
        have hE''inv := bundle_trans_det_inv hE'' ⟨hx.1.1.1.2, hx.1.1.2.2⟩
        have hex1 := hEX j.1 i j.2 x ⟨⟨hx.1.1.1.1, hx.1.2⟩, hx.1.1.1.2⟩
        have hex2 := hEX j'.1 i' j'.2 x ⟨⟨hx.1.1.2.1, hx.2⟩, hx.1.1.2.2⟩
        have hs1 : sesDetScalar (ι.map i j.1 x) (π.map j.2 i x) ≠ 0 :=
          sesDetScalar_ne_zero _ _ hex1.1 hex1.2.1 hex1.2.2
        have hs2 : sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x) ≠ 0 :=
          sesDetScalar_ne_zero _ _ hex2.1 hex2.2.1 hex2.2.2
        simp only [detData, tensorLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
        have hmul_eq : sesDetScalar (ι.map i j.1 x) (π.map j.2 i x) *
            ((E'.trans j.1 j'.1 x).det * (E''.trans j.2 j'.2 x).det *
              (sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x))⁻¹ *
              (E.trans i' i x).det) = 1 := by
          calc sesDetScalar (ι.map i j.1 x) (π.map j.2 i x) *
                ((E'.trans j.1 j'.1 x).det * (E''.trans j.2 j'.2 x).det *
                  (sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x))⁻¹ *
                  (E.trans i' i x).det)
              = ((E.trans i' i x).det * sesDetScalar (ι.map i j.1 x) (π.map j.2 i x) *
                  ((E'.trans j.1 j'.1 x).det * (E''.trans j.2 j'.2 x).det)) *
                  (sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x))⁻¹ := by ring
            _ = sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x) *
                  (sesDetScalar (ι.map i' j'.1 x) (π.map j'.2 i' x))⁻¹ := by rw [← hcomp]
            _ = 1 := mul_inv_cancel₀ hs2
        exact inv_eq_of_mul_eq_one_right hmul_eq }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro jk i x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hex := hEX jk.1 i jk.2 x ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
    simp [φ, ψ, Matrix.mul_apply, inv_mul_cancel₀ (sesDetScalar_ne_zero _ _ hex.1 hex.2.1 hex.2.2)]
  · intro i jk x hx
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    have hex := hEX jk.1 i jk.2 x ⟨⟨hx.2.1, hx.1⟩, hx.2.2⟩
    simp [φ, ψ, Matrix.mul_apply, mul_inv_cancel₀ (sesDetScalar_ne_zero _ _ hex.1 hex.2.1 hex.2.2)]

/-! ## Section 3: Euler sequence on `CP n`, product `CP 2 × CP 5`, and Segre embedding -/

lemma contMDiffOn_cpRatio (n : ℕ) (a b : Fin (n + 1)) :
    letI := cpChartedSpace n
    ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ) ω (cpRatio n a b) (cpOpen n a) := by
  let _ := cpChartedSpace n
  haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  have hcoord : ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) ω (cpCoord n a) (cpOpen n a) :=
    (isStandardCPManifold_cpChartedSpace n).2 a |>.2
  have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ) ω
      (fun p => a.insertNth (α := fun _ => ℂ) 1 (cpCoord n a p) b) (cpOpen n a) :=
    (contDiff_insertNth_apply a b).contMDiff.comp_contMDiffOn hcoord
  refine hcomp.congr fun p hp => ?_
  have haff : cpAffine n a (cpCoord n a p) = p := cpAffine_cpCoord hp
  conv_lhs => rw [← haff]
  rw [cpAffine, cpRatio_cpMk, Fin.insertNth_apply_same, div_one]

lemma isHolVecBundle_oLineCPData (n : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    IsHolVecBundle n (oLineCPData n) := by
  let _ := cpChartedSpace n
  haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  refine ⟨isOpen_cpOpen n, cpOpen_cover,
          fun (a b : Fin (n + 1)) _ _ => (contMDiffOn_cpRatio n a b).mono Set.inter_subset_left,
          fun (a : Fin (n + 1)) p (hp : p ∈ cpOpen n a) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp [oLineCPData, cpRatio_self hp],
          fun (a b c : Fin (n + 1)) p (hp : p ∈ cpOpen n a ∩ cpOpen n b ∩ cpOpen n c) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp only [oLineCPData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
            exact cpRatio_mul hp.1.2⟩

/-- Diagonal sum `𝒪_{ℂℙ^n}(1)^k` with single index `Fin (n + 1)`. -/
noncomputable def oDiagCPData (n k : ℕ) : BundleData (CP n) k where
  Idx := Fin (n + 1)
  openSet := cpOpen n
  trans a b p := cpRatio n a b p • (1 : Matrix (Fin k) (Fin k) ℂ)

lemma isHolVecBundle_oDiagCPData (n k : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    IsHolVecBundle n (oDiagCPData n k) := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  refine ⟨isOpen_cpOpen n, cpOpen_cover,
          fun (a b : Fin (n + 1)) p q => by
            by_cases hpq : p = q
            · subst hpq
              simpa [oDiagCPData] using (contMDiffOn_cpRatio n a b).mono Set.inter_subset_left
            · simpa [oDiagCPData, Matrix.one_apply, hpq] using contMDiffOn_const,
          fun (a : Fin (n + 1)) p (hp : p ∈ cpOpen n a) => by
            simp [oDiagCPData, cpRatio_self hp],
          fun (a b c : Fin (n + 1)) p (hp : p ∈ cpOpen n a ∩ cpOpen n b ∩ cpOpen n c) => by
            simp only [oDiagCPData, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
            rw [mul_comm, cpRatio_mul hp.1.2]⟩

/-- Line bundle `𝒪_{ℂℙ^n}(m)` with transition `(z_b / z_a)^m`. -/
noncomputable def oPowCPData (n m : ℕ) : BundleData (CP n) 1 where
  Idx := Fin (n + 1)
  openSet := cpOpen n
  trans a b p := Matrix.of fun _ _ => (cpRatio n a b p) ^ m

lemma contMDiffOn_pow_c {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] {f : X → ℂ} {s : Set X} (m : ℕ)
    (hf : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω f s) :
    ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ) ω (fun x => (f x) ^ m) s := by
  induction m with
  | zero => simpa using contMDiffOn_const
  | succ m ih =>
    have heq : (fun x => (f x) ^ (m + 1)) = fun x => (f x) ^ m * f x := by
      ext x; exact pow_succ (f x) m
    rw [heq]
    exact contMDiffOn_mul_c ih hf

lemma isHolVecBundle_oPowCPData (n m : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    IsHolVecBundle n (oPowCPData n m) := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  refine ⟨isOpen_cpOpen n, cpOpen_cover,
          fun (a b : Fin (n + 1)) _ _ =>
            contMDiffOn_pow_c m ((contMDiffOn_cpRatio n a b).mono Set.inter_subset_left),
          fun (a : Fin (n + 1)) p (hp : p ∈ cpOpen n a) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp [oPowCPData, cpRatio_self hp],
          fun (a b c : Fin (n + 1)) p (hp : p ∈ cpOpen n a ∩ cpOpen n b ∩ cpOpen n c) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp only [oPowCPData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, ← mul_pow]
            rw [cpRatio_mul hp.1.2]⟩

lemma holBundleIso_oDiagCP_one (n : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    HolBundleIso n (oLineCPData n) (oDiagCPData n 1) := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  have heq : oDiagCPData n 1 = oLineCPData n := by
    unfold oDiagCPData oLineCPData
    congr 1
    ext a b p i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  rw [heq]
  exact holBundleIso_refl (isHolVecBundle_oLineCPData n)

lemma holBundleIso_det_oDiagCP (n k : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    HolBundleIso n (detData (oDiagCPData n k)) (oPowCPData n k) := by
  let _ := cpChartedSpace n
  haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  have heq : detData (oDiagCPData n k) = oPowCPData n k := by
    unfold detData oDiagCPData oPowCPData
    congr 1
    ext a b p i j
    simp [Matrix.det_smul, Fintype.card_fin]
  rw [heq]
  exact holBundleIso_refl (isHolVecBundle_oPowCPData n k)

lemma castAdd_ne_natAdd' {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h; simp at this; omega

lemma holBundleIso_oDiagCP_succ (n k : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    HolBundleIso n (directSumData (oLineCPData n) (oDiagCPData n k)) (oDiagCPData n (1 + k)) := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  let φ : HolBundleHom n (directSumData (oLineCPData n) (oDiagCPData n k))
      (oDiagCPData n (1 + k)) :=
    { map := fun c ab p => Matrix.of fun i j =>
        Fin.addCases
          (fun _ => Fin.addCases (fun _ => cpRatio n c ab.1 p) (fun _ => 0) j)
          (fun i₂ => Fin.addCases (fun _ => 0)
            (fun j₂ => if i₂ = j₂ then cpRatio n c ab.2 p else 0) j) i
      map_holo := fun c ab i j => by
        refine Fin.addCases (fun _ => Fin.addCases (fun _ => ?_) (fun _ => ?_) j)
          (fun i₂ => Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j) i
        · simpa using (contMDiffOn_cpRatio n c ab.1).mono fun _ hp => hp.1
        · simpa using contMDiffOn_const
        · simpa using contMDiffOn_const
        · by_cases hij : i₂ = j₂
          · subst hij; simpa using (contMDiffOn_cpRatio n c ab.2).mono fun _ hp => hp.1
          · simpa [hij] using contMDiffOn_const
      map_compat := fun (c c' : Fin (n + 1)) (ab ab' : Fin (n + 1) × Fin (n + 1)) p
          (hp : p ∈ cpOpen n c ∩ cpOpen n c' ∩ (cpOpen n ab.1 ∩ cpOpen n ab.2) ∩
            (cpOpen n ab'.1 ∩ cpOpen n ab'.2)) => by
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_add, oDiagCPData, directSumData, oLineCPData,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        refine Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j)
          (fun i₂ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j) i
        · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one, ↓reduceIte,
            mul_one, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
          rw [cpRatio_mul hp.1.1.2, cpRatio_mul hp.2.1]
        · simp only [Fin.addCases_left, Fin.addCases_right, castAdd_ne_natAdd', ↓reduceIte,
            mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        · simp only [Fin.addCases_left, Fin.addCases_right,
            (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
        · simp only [Fin.addCases_left, Fin.addCases_right,
            (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, mul_zero, zero_mul,
            Finset.sum_const_zero, zero_add, add_zero]
          have h1 : ∀ m : Fin k,
              (∑ r : Fin k, (cpRatio n c c' p * if Fin.natAdd 1 i₂ = Fin.natAdd 1 r then 1 else 0) *
                (if r = m then cpRatio n c' ab'.2 p else 0)) =
              if i₂ = m then cpRatio n c ab'.2 p else 0 := by
            intro m
            simp only [Fin.natAdd_inj]
            rw [Finset.sum_eq_single m]
            · by_cases h : i₂ = m
              · subst h; simp only [↓reduceIte, mul_one]; exact cpRatio_mul hp.1.1.2
              · simp [h]
            · intro r _ hrm; simp [hrm]
            · intro hm; exact (hm (Finset.mem_univ m)).elim
          simp_rw [h1]
          rw [Finset.sum_eq_single j₂]
          · by_cases h : i₂ = j₂
            · subst h; simp only [↓reduceIte, mul_one]; exact (cpRatio_mul hp.2.2).symm
            · simp [h]
          · intro m _ hmj; simp [hmj]
          · intro hj; exact (hj (Finset.mem_univ j₂)).elim }
  let ψ : HolBundleHom n (oDiagCPData n (1 + k))
      (directSumData (oLineCPData n) (oDiagCPData n k)) :=
    { map := fun ab c p => Matrix.of fun i j =>
        Fin.addCases
          (fun _ => Fin.addCases (fun _ => cpRatio n ab.1 c p) (fun _ => 0) j)
          (fun i₂ => Fin.addCases (fun _ => 0)
            (fun j₂ => if i₂ = j₂ then cpRatio n ab.2 c p else 0) j) i
      map_holo := fun ab c i j => by
        refine Fin.addCases (fun _ => Fin.addCases (fun _ => ?_) (fun _ => ?_) j)
          (fun i₂ => Fin.addCases (fun _ => ?_) (fun j₂ => ?_) j) i
        · simpa using (contMDiffOn_cpRatio n ab.1 c).mono fun _ hp => hp.1.1
        · simpa using contMDiffOn_const
        · simpa using contMDiffOn_const
        · by_cases hij : i₂ = j₂
          · subst hij; simpa using (contMDiffOn_cpRatio n ab.2 c).mono fun _ hp => hp.1.2
          · simpa [hij] using contMDiffOn_const
      map_compat := fun (ab ab' : Fin (n + 1) × Fin (n + 1)) (c c' : Fin (n + 1)) p
          (hp : p ∈ (cpOpen n ab.1 ∩ cpOpen n ab.2) ∩ (cpOpen n ab'.1 ∩ cpOpen n ab'.2) ∩
            cpOpen n c ∩ cpOpen n c') => by
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_add, oDiagCPData, directSumData, oLineCPData,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        refine Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j)
          (fun i₂ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j) i
        · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one,
            (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [cpRatio_mul hp.1.1.2.1, cpRatio_mul hp.2]
        · simp only [Fin.addCases_left, Fin.addCases_right, castAdd_ne_natAdd', ↓reduceIte,
            mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        · simp only [Fin.addCases_left, Fin.addCases_right,
            (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
        · simp only [Fin.addCases_left, Fin.addCases_right, castAdd_ne_natAdd',
            (castAdd_ne_natAdd' _ _).symm, ↓reduceIte, mul_zero, zero_mul,
            Finset.sum_const_zero, zero_add, add_zero]
          have h1 : ∀ m : Fin k,
              (∑ r : Fin k, (cpRatio n ab.2 ab'.2 p * if i₂ = r then 1 else 0) *
                (if r = m then cpRatio n ab'.2 c' p else 0)) =
              if i₂ = m then cpRatio n ab.2 c' p else 0 := by
            intro m
            rw [Finset.sum_eq_single m]
            · by_cases h : i₂ = m
              · subst h; simp only [↓reduceIte, mul_one]; exact cpRatio_mul hp.1.1.2.2
              · simp [h]
            · intro r _ hrm; simp [hrm]
            · intro hm; exact (hm (Finset.mem_univ m)).elim
          simp_rw [h1]
          rw [Finset.sum_eq_single j₂]
          · by_cases h : i₂ = j₂
            · subst h; simp only [↓reduceIte, mul_one]; exact (cpRatio_mul hp.2).symm
            · simp [h, Fin.natAdd_inj]
          · intro m _ hmj; simp [hmj, Fin.natAdd_inj]
          · intro hj; exact (hj (Finset.mem_univ j₂)).elim }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro (ab : Fin (n + 1) × Fin (n + 1)) (c : Fin (n + 1)) p
      (hp : p ∈ (cpOpen n ab.1 ∩ cpOpen n ab.2) ∩ cpOpen n c)
    ext i j
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_add, Matrix.of_apply, Matrix.one_apply]
    refine Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j)
      (fun i₂ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j) i
    · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [cpRatio_mul hp.2, cpRatio_self hp.1.1]
    · simp only [Fin.addCases_left, Fin.addCases_right, castAdd_ne_natAdd', ↓reduceIte,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Fin.addCases_left, Fin.addCases_right, (castAdd_ne_natAdd' _ _).symm, ↓reduceIte,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.natAdd_inj]
      rw [Finset.sum_eq_single j₂]
      · by_cases h : i₂ = j₂
        · subst h; simp only [↓reduceIte]; rw [cpRatio_mul hp.2, cpRatio_self hp.1.2]
        · simp [h]
      · intro m _ hmj; simp [hmj]
      · intro hj; exact (hj (Finset.mem_univ j₂)).elim
  · intro (c : Fin (n + 1)) (ab : Fin (n + 1) × Fin (n + 1)) p
      (hp : p ∈ cpOpen n c ∩ (cpOpen n ab.1 ∩ cpOpen n ab.2))
    ext i j
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_add, Matrix.of_apply, Matrix.one_apply]
    refine Fin.addCases (fun i₁ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j)
      (fun i₂ => Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j) i
    · rw [Fin.eq_zero i₁, Fin.eq_zero j₁]
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_one, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [cpRatio_mul hp.2.1, cpRatio_self hp.1]
    · simp only [Fin.addCases_left, Fin.addCases_right, castAdd_ne_natAdd', ↓reduceIte,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Fin.addCases_left, Fin.addCases_right, (castAdd_ne_natAdd' _ _).symm, ↓reduceIte,
        mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add, Fin.natAdd_inj]
      rw [Finset.sum_eq_single j₂]
      · by_cases h : i₂ = j₂
        · subst h; simp only [↓reduceIte]; rw [cpRatio_mul hp.2.2, cpRatio_self hp.1]
        · simp [h]
      · intro m _ hmj; simp [hmj]
      · intro hj; exact (hj (Finset.mem_univ j₂)).elim

/-! ### Euler short exact sequence `0 → 𝒪 → 𝒪(1)^{1+n} → T_{ℂℙ^n} → 0` -/

noncomputable def eulerIdx (n : ℕ) : Fin (1 + n) ≃ Fin (n + 1) :=
  finCongr (Nat.add_comm 1 n)

noncomputable def eulerProjMat (n : ℕ) (a : Fin (n + 1)) (p : CP n) :
    Matrix (Fin n) (Fin (1 + n)) ℂ :=
  Matrix.of fun i j =>
    (if eulerIdx n j = a.succAbove i then (1 : ℂ) else 0) -
      (if eulerIdx n j = a then cpCoord n a p i else 0)

lemma fderiv_cpProjMap {n : ℕ} (a : Fin (n + 1)) (z : Fin (n + 1) → ℂ) (hza : z a ≠ 0)
    (v : Fin (n + 1) → ℂ) (i : Fin n) :
    fderiv ℂ (fun u : Fin (n + 1) → ℂ => fun r : Fin n => u (a.succAbove r) / u a) z v i =
      (v (a.succAbove i) - (z (a.succAbove i) / z a) * v a) / z a := by
  let g : (Fin (n + 1) → ℂ) → Coordinates n := fun u r => u (a.succAbove r) / u a
  have hhas : ∀ r : Fin n, HasFDerivAt (fun u : Fin (n + 1) → ℂ => u (a.succAbove r) / u a)
      ((z a)⁻¹ •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (a.succAbove r) -
        (z (a.succAbove r) / z a) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a)) z := by
    intro r
    have hnum : HasFDerivAt (fun u : Fin (n + 1) → ℂ => u (a.succAbove r))
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (a.succAbove r)) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (a.succAbove r)).hasFDerivAt
    have hden : HasFDerivAt (fun u : Fin (n + 1) → ℂ => u a)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a).hasFDerivAt
    have hinv : HasFDerivAt (fun u : Fin (n + 1) → ℂ => (u a)⁻¹)
        ((-(z a ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a) z := by
      have h1 := ((hasDerivAt_inv hza).hasFDerivAt).comp z hden
      have hfd_eq : (-(z a ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a =
          (ContinuousLinearMap.toSpanSingleton ℂ (-(z a ^ 2)⁻¹)).comp
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a) := by
        ext w
        simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
      rw [hfd_eq]
      exact h1
    have hdiv := hnum.mul hinv
    have hfn : (fun u : Fin (n + 1) → ℂ => u (a.succAbove r) / u a) =
        fun u => u (a.succAbove r) * (u a)⁻¹ := by ext u; exact div_eq_mul_inv _ _
    have hfd_eq2 : ((z a)⁻¹ •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (a.succAbove r) -
          (z (a.succAbove r) / z a) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a)) =
        (z (a.succAbove r) •
          ((-(z a ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a) +
          (z a)⁻¹ • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (a.succAbove r)) := by
      ext w
      simp only [ContinuousLinearMap.add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp [hza]
      ring
    rw [hfn, hfd_eq2]
    exact hdiv
  have hpi : HasFDerivAt g (ContinuousLinearMap.pi fun r =>
      (z a)⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) (a.succAbove r) -
        (z (a.succAbove r) / z a) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a)) z :=
    hasFDerivAt_pi.mpr hhas
  rw [hpi.fderiv]
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul]

lemma eulerProjMat_trans (n : ℕ) (a a' : Fin (n + 1)) (p : CP n)
    (ha : p ∈ cpOpen n a) (ha' : p ∈ cpOpen n a') :
    cpRatio n a a' p • eulerProjMat n a p =
      (Matrix.of fun r s =>
        fderiv ℂ (cpChart n a ∘ (cpChart n a').symm) (cpChart n a' p) (Pi.single s 1) r) *
        eulerProjMat n a' p := by
  let w := cpCoord n a' p
  let z : Fin (n + 1) → ℂ := a'.insertNth (α := fun _ => ℂ) 1 w
  have hz_mk : cpMk z (fun h => one_ne_zero
      ((Fin.insertNth_apply_same (α := fun _ => ℂ) a' 1 w).symm.trans (congrFun h a'))) = p :=
    cpAffine_cpCoord ha'
  have hza' : z a' = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) a' 1 w
  have hza : z a ≠ 0 := by
    have := (cpMk_mem_cpOpen_iff z _ a).mp (hz_mk.symm ▸ ha)
    exact this
  have hratio : cpRatio n a a' p = (z a)⁻¹ := by
    rw [← hz_mk, cpRatio_cpMk, hza', one_div]
  let γa : (Fin (n + 1) → ℂ) → Coordinates n := fun u r => u (a.succAbove r) / u a
  let γa' : (Fin (n + 1) → ℂ) → Coordinates n := fun u r => u (a'.succAbove r) / u a'
  have hγa'_z : γa' z = cpChart n a' p := by
    ext r
    simp [γa', z, cpChart, hza', Fin.insertNth_apply_succAbove, w]
  have hopen_u : IsOpen {u : Fin (n + 1) → ℂ | u a ≠ 0 ∧ u a' ≠ 0} :=
    (isOpen_ne.preimage (continuous_apply a)).inter (isOpen_ne.preimage (continuous_apply a'))
  have hz_mem : z ∈ {u : Fin (n + 1) → ℂ | u a ≠ 0 ∧ u a' ≠ 0} := ⟨hza, by simp [hza']⟩
  have hev : γa =ᶠ[𝓝 z] ((cpChart n a ∘ (cpChart n a').symm) ∘ γa') := by
    filter_upwards [hopen_u.mem_nhds hz_mem] with u hu
    have hune : u ≠ 0 := fun h => hu.2 (congrFun h a')
    have hu_aff : cpAffine n a' (γa' u) = cpMk u hune := by
      have hcoord : cpCoord n a' (cpMk u hune) = γa' u := by
        ext r; exact cpCoord_cpMk u hune a' r
      rw [← hcoord]
      exact cpAffine_cpCoord ((cpMk_mem_cpOpen_iff u hune a').mpr hu.2)
    ext r
    change u (a.succAbove r) / u a = cpCoord n a (cpAffine n a' (γa' u)) r
    rw [hu_aff, cpCoord_cpMk]
  have hdiff_trans : DifferentiableAt ℂ (cpChart n a ∘ (cpChart n a').symm) (cpChart n a' p) := by
    have hcd := contDiffOn_cpChart_trans n a a'
    have hmem : cpChart n a' p ∈ ((cpChart n a').symm.trans (cpChart n a)).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change cpAffine n a' (cpCoord n a' p) ∈ cpOpen n a
      rw [cpAffine_cpCoord ha']
      exact ha
    exact (hcd.differentiableOn (by simp)).differentiableAt
      (((cpChart n a').symm.trans (cpChart n a)).open_source.mem_nhds hmem)
  have hdiff_γa' : DifferentiableAt ℂ γa' z := by
    refine differentiableAt_pi.mpr fun r => ?_
    have hnum : DifferentiableAt ℂ (fun u : Fin (n + 1) → ℂ => u (a'.succAbove r)) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ)
        (a'.succAbove r)).differentiableAt
    have hden : DifferentiableAt ℂ (fun u : Fin (n + 1) → ℂ => u a') z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) a').differentiableAt
    have hinv : DifferentiableAt ℂ (fun u : Fin (n + 1) → ℂ => (u a')⁻¹) z :=
      (differentiableAt_inv (by simp [hza'])).comp z hden
    have hfn : (fun u : Fin (n + 1) → ℂ => u (a'.succAbove r) / u a') =
        fun u => u (a'.succAbove r) * (u a')⁻¹ := by ext u; exact div_eq_mul_inv _ _
    rw [hfn]
    exact hnum.mul hinv
  have hfd : fderiv ℂ γa z =
      (fderiv ℂ (cpChart n a ∘ (cpChart n a').symm) (cpChart n a' p)).comp (fderiv ℂ γa' z) := by
    rw [hev.fderiv_eq, fderiv_comp z (hγa'_z.symm ▸ hdiff_trans) hdiff_γa', hγa'_z]
  ext i j
  have hL : fderiv ℂ γa z (Pi.single (eulerIdx n j) 1) i =
      cpRatio n a a' p * eulerProjMat n a p i j := by
    rw [fderiv_cpProjMap a z hza]
    have hcoord_a : z (a.succAbove i) / z a = cpCoord n a p i := by
      rw [← hz_mk, cpCoord_cpMk]
    rw [hcoord_a, hratio, div_eq_inv_mul]
    simp only [eulerProjMat, Matrix.of_apply, Pi.single_apply]
    congr 1
    by_cases h1 : a.succAbove i = eulerIdx n j <;> by_cases h2 : a = eulerIdx n j
    · exact ((Fin.succAbove_ne a i) (h1.trans h2.symm)).elim
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
  have hR_vec : fderiv ℂ γa' z (Pi.single (eulerIdx n j) 1) =
      fun s => eulerProjMat n a' p s j := by
    ext s
    rw [fderiv_cpProjMap a' z (by simp [hza']), hza', div_one, div_one]
    have hcoord_a' : z (a'.succAbove s) = cpCoord n a' p s := by
      simp [z, Fin.insertNth_apply_succAbove, w]
    rw [hcoord_a']
    simp only [eulerProjMat, Matrix.of_apply, Pi.single_apply]
    by_cases h1 : a'.succAbove s = eulerIdx n j <;> by_cases h2 : a' = eulerIdx n j
    · exact ((Fin.succAbove_ne a' s) (h1.trans h2.symm)).elim
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
    · simp [h1, h2, eq_comm]
  have hvec_sum : (fun s : Fin n => eulerProjMat n a' p s j) =
      ∑ s : Fin n, eulerProjMat n a' p s j • Pi.single s (1 : ℂ) := by
    ext s
    simp [Finset.sum_apply, Pi.single_apply]
  have hcomp_eval := congrFun (congrArg (fun L => L (Pi.single (eulerIdx n j) 1)) hfd) i
  rw [hL, ContinuousLinearMap.comp_apply, hR_vec, hvec_sum, map_sum] at hcomp_eval
  simpa [Matrix.mul_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm] using
    hcomp_eval

lemma eulerSES (n : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    HolBundleSES n (trivialLineData (CP n)) (oDiagCPData n (1 + n))
      (tangentBundleData n (CP n)) := by
  let _ := cpChartedSpace n
  haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  let kOf : CP n → Fin (n + 1) := fun x => Classical.choose (cpOpen_cover x)
  let ι : HolBundleHom n (trivialLineData (CP n)) (oDiagCPData n (1 + n)) :=
    { map := fun b _ p => Matrix.of fun j _ => cpRatio n b (eulerIdx n j) p
      map_holo := fun b _ j _ => (contMDiffOn_cpRatio n b (eulerIdx n j)).mono Set.inter_subset_left
      map_compat := fun b b' _ _ p hp => by
        ext j r
        rw [Fin.eq_zero r]
        simp only [oDiagCPData, trivialLineData, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        exact (cpRatio_mul hp.1.1.2).symm }
  let π : HolBundleHom n (oDiagCPData n (1 + n)) (tangentBundleData n (CP n)) :=
    { map := fun x b p => cpRatio n (kOf x) b p • eulerProjMat n (kOf x) p
      map_holo := fun (x : CP n) b i j => by
        have hopen_eq : (tangentBundleData n (CP n)).openSet x = cpOpen n (kOf x) := rfl
        rw [hopen_eq]
        refine contMDiffOn_mul_c
          ((contMDiffOn_cpRatio n (kOf x) b).mono Set.inter_subset_left) ?_
        have hcoord : ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ) ω
            (fun p => cpCoord n (kOf x) p i) (cpOpen n (kOf x) ∩ cpOpen n b) := by
          have hc := ((isStandardCPManifold_cpChartedSpace n).2 (kOf x)).2
          exact ((contDiff_apply ℂ ℂ i).contMDiff.comp_contMDiffOn hc).mono Set.inter_subset_left
        have hsub : ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ) ω
            (fun p => (if eulerIdx n j = (kOf x).succAbove i then (1 : ℂ) else 0) +
              (- (if eulerIdx n j = kOf x then (1 : ℂ) else 0)) * cpCoord n (kOf x) p i)
            (cpOpen n (kOf x) ∩ cpOpen n b) :=
          contMDiffOn_add_c contMDiffOn_const (contMDiffOn_mul_c contMDiffOn_const hcoord)
        refine hsub.congr fun p _ => ?_
        by_cases h2 : eulerIdx n j = kOf x <;> simp [eulerProjMat, h2, sub_eq_add_neg]
      map_compat := fun (x : CP n) (x' : CP n) (b b' : Fin (n + 1)) p
          (hp : p ∈ cpOpen n (kOf x) ∩ cpOpen n (kOf x') ∩ cpOpen n b ∩ cpOpen n b') => by
        have hpx : p ∈ cpOpen n (kOf x) := hp.1.1.1
        have hpx' : p ∈ cpOpen n (kOf x') := hp.1.1.2
        have hpb' : p ∈ cpOpen n b' := hp.2
        have htr := eulerProjMat_trans n (kOf x) (kOf x') p hpx hpx'
        have htan : (tangentBundleData n (CP n)).trans x x' p =
            Matrix.of fun r s =>
              fderiv ℂ (cpChart n (kOf x) ∘ (cpChart n (kOf x')).symm)
                (cpChart n (kOf x') p) (Pi.single s 1) r := rfl
        rw [htan]
        simp only [oDiagCPData, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
        rw [← htr, smul_smul]
        congr 1
        rw [mul_comm (cpRatio n b' b p) (cpRatio n (kOf x') b' p), cpRatio_mul hpb',
          mul_comm (cpRatio n (kOf x') b p), cpRatio_mul hpx'] }
  refine ⟨ι, π, fun _ (b : Fin (n + 1)) (x : CP n) p hp => ⟨?_, ?_, ?_⟩⟩
  · have hpx : p ∈ cpOpen n (kOf x) := hp.2
    have hpb : p ∈ cpOpen n b := hp.1.2
    ext i r
    rw [Fin.eq_zero r]
    simp only [ι, π, Matrix.smul_mul, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply, eulerProjMat]
    have hsum : (∑ j : Fin (1 + n),
        ((if eulerIdx n j = (kOf x).succAbove i then (1 : ℂ) else 0) -
          (if eulerIdx n j = kOf x then cpCoord n (kOf x) p i else 0)) *
          cpRatio n b (eulerIdx n j) p) =
        cpRatio n b ((kOf x).succAbove i) p -
          cpCoord n (kOf x) p i * cpRatio n b (kOf x) p := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
      have h1 : (∑ j : Fin (1 + n),
          if eulerIdx n j = (kOf x).succAbove i then cpRatio n b (eulerIdx n j) p else 0) =
          cpRatio n b ((kOf x).succAbove i) p := by
        rw [Finset.sum_eq_single ((eulerIdx n).symm ((kOf x).succAbove i))]
        · simp
        · intro j _ hj; rw [if_neg]; intro h; exact hj ((eulerIdx n).injective (by simpa using h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : (∑ j : Fin (1 + n),
          if eulerIdx n j = kOf x then
            cpCoord n (kOf x) p i * cpRatio n b (eulerIdx n j) p
          else 0) =
          cpCoord n (kOf x) p i * cpRatio n b (kOf x) p := by
        rw [Finset.sum_eq_single ((eulerIdx n).symm (kOf x))]
        · simp
        · intro j _ hj; rw [if_neg]; intro h; exact hj ((eulerIdx n).injective (by simpa using h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_sub, cpRatio_mul hpb, ← mul_assoc,
      mul_comm (cpRatio n (kOf x) b p), mul_assoc, cpRatio_mul hpb, cpRatio_self hpx, mul_one]
    have hcoord_eq : cpRatio n (kOf x) ((kOf x).succAbove i) p = cpCoord n (kOf x) p i := rfl
    rw [hcoord_eq, sub_self]
  · intro u v huv
    have hpb : p ∈ cpOpen n b := hp.1.2
    ext r
    rw [Fin.eq_zero r]
    have hrow := congrFun huv ((eulerIdx n).symm b)
    simp only [ι, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, Equiv.apply_symm_apply, cpRatio_self hpb, one_mul] at hrow
    exact hrow
  · intro w
    have hpx : p ∈ cpOpen n (kOf x) := hp.2
    have hpb : p ∈ cpOpen n b := hp.1.2
    let u : Fin (1 + n) → ℂ := fun j =>
      if h : eulerIdx n j = kOf x then 0
      else cpRatio n b (kOf x) p * w (Classical.choose (Fin.exists_succAbove_eq h))
    refine ⟨u, ?_⟩
    ext i
    simp only [π, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      smul_eq_mul, eulerProjMat, Matrix.of_apply]
    have hu_a : u ((eulerIdx n).symm (kOf x)) = 0 := by simp [u]
    have hu_succ : u ((eulerIdx n).symm ((kOf x).succAbove i)) = cpRatio n b (kOf x) p * w i := by
      have hne : (kOf x).succAbove i ≠ kOf x := Fin.succAbove_ne (kOf x) i
      simp only [u, Equiv.apply_symm_apply, dif_neg hne]
      have hch := Classical.choose_spec (Fin.exists_succAbove_eq hne)
      rw [Fin.succAbove_right_injective hch]
    have hsimp : (∑ j : Fin (1 + n),
        ((if eulerIdx n j = (kOf x).succAbove i then (1 : ℂ) else 0) -
          (if eulerIdx n j = kOf x then cpCoord n (kOf x) p i else 0)) * u j) =
        u ((eulerIdx n).symm ((kOf x).succAbove i)) -
          cpCoord n (kOf x) p i * u ((eulerIdx n).symm (kOf x)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
      have h1 : (∑ j : Fin (1 + n),
          if eulerIdx n j = (kOf x).succAbove i then u j else 0) =
          u ((eulerIdx n).symm ((kOf x).succAbove i)) := by
        rw [Finset.sum_eq_single ((eulerIdx n).symm ((kOf x).succAbove i))]
        · simp
        · intro j _ hj; rw [if_neg]; intro h; exact hj ((eulerIdx n).injective (by simpa using h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : (∑ j : Fin (1 + n),
          if eulerIdx n j = kOf x then cpCoord n (kOf x) p i * u j else 0) =
          cpCoord n (kOf x) p i * u ((eulerIdx n).symm (kOf x)) := by
        rw [Finset.sum_eq_single ((eulerIdx n).symm (kOf x))]
        · simp
        · intro j _ hj; rw [if_neg]; intro h; exact hj ((eulerIdx n).injective (by simpa using h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hsimp, hu_a, hu_succ, mul_zero, sub_zero, ← mul_assoc,
      cpRatio_mul hpb, cpRatio_self hpx, one_mul]

/-! ### Product manifold `V = CP 2 × CP 5`, `prodTangentSES`, and Segre embedding into `CP 17` -/

def splitCoord (w : Coordinates 7) : Coordinates 2 × Coordinates 5 :=
  (fun i => w (Fin.castAdd 5 i), fun j => w (Fin.natAdd 2 j))

def joinCoord (p : Coordinates 2 × Coordinates 5) : Coordinates 7 :=
  fun k => Fin.addCases p.1 p.2 k

lemma joinCoord_splitCoord (w : Coordinates 7) : joinCoord (splitCoord w) = w := by
  ext k
  refine Fin.addCases (m := 2) (n := 5) (fun i => ?_) (fun j => ?_) k
  · simp [joinCoord, splitCoord]
  · simp [joinCoord, splitCoord]

lemma splitCoord_joinCoord (p : Coordinates 2 × Coordinates 5) : splitCoord (joinCoord p) = p := by
  rcases p with ⟨w₁, w₂⟩
  ext i <;> simp [splitCoord, joinCoord]

lemma contDiff_splitCoord : ContDiff ℂ ω splitCoord :=
  (contDiff_pi.mpr fun i => contDiff_apply ℂ ℂ (Fin.castAdd 5 i)).prodMk
    (contDiff_pi.mpr fun j => contDiff_apply ℂ ℂ (Fin.natAdd 2 j))

lemma contDiff_joinCoord : ContDiff ℂ ω joinCoord := by
  refine contDiff_pi.mpr fun k => ?_
  refine Fin.addCases (m := 2) (n := 5) (fun i => ?_) (fun j => ?_) k
  · have h : (fun p : Coordinates 2 × Coordinates 5 => joinCoord p (Fin.castAdd 5 i)) =
        (fun w : Coordinates 2 => w i) ∘ Prod.fst := by ext p; simp [joinCoord]
    rw [h]
    exact (contDiff_apply ℂ ℂ i).comp
      (contDiff_fst (𝕜 := ℂ) (E := Coordinates 2) (F := Coordinates 5))
  · have h : (fun p : Coordinates 2 × Coordinates 5 => joinCoord p (Fin.natAdd 2 j)) =
        (fun w : Coordinates 5 => w j) ∘ Prod.snd := by ext p; simp [joinCoord]
    rw [h]
    exact (contDiff_apply ℂ ℂ j).comp
      (contDiff_snd (𝕜 := ℂ) (E := Coordinates 2) (F := Coordinates 5))

noncomputable def cpProdChart (a : Fin 3) (b : Fin 6) :
    OpenPartialHomeomorph (CP 2 × CP 5) (Coordinates 7) where
  toFun p := joinCoord (cpCoord 2 a p.1, cpCoord 5 b p.2)
  invFun w := (cpAffine 2 a (splitCoord w).1, cpAffine 5 b (splitCoord w).2)
  source := cpOpen 2 a ×ˢ cpOpen 5 b
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := ⟨cpAffine_mem_cpOpen 2 a _, cpAffine_mem_cpOpen 5 b _⟩
  left_inv' p hp := by
    simp only [splitCoord_joinCoord]
    exact Prod.ext (cpAffine_cpCoord hp.1) (cpAffine_cpCoord hp.2)
  right_inv' w _ := by
    simp only [cpCoord_cpAffine]
    exact joinCoord_splitCoord w
  open_source := (isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)
  open_target := isOpen_univ
  continuousOn_toFun :=
    contDiff_joinCoord.continuous.comp_continuousOn
      (((continuousOn_cpCoord 2 a).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
        ((continuousOn_cpCoord 5 b).comp continuous_snd.continuousOn (fun _ h => h.2)))
  continuousOn_invFun :=
    (((continuous_cpAffine 2 a).comp (continuous_fst.comp contDiff_splitCoord.continuous)).prodMk
      ((continuous_cpAffine 5 b).comp
        (continuous_snd.comp contDiff_splitCoord.continuous))).continuousOn

lemma contDiffOn_cpProdChart_trans (a a' : Fin 3) (b b' : Fin 6) :
    ContDiffOn ℂ ω (cpProdChart a b ∘ (cpProdChart a' b').symm)
      ((cpProdChart a' b').symm.trans (cpProdChart a b)).source := by
  have h1 : ContDiffOn ℂ ω (fun w => (cpChart 2 a ∘ (cpChart 2 a').symm) (splitCoord w).1)
      ((cpProdChart a' b').symm.trans (cpProdChart a b)).source := by
    refine (contDiffOn_cpChart_trans 2 a a').comp
      (contDiff_fst.comp contDiff_splitCoord).contDiffOn fun w hw => ?_
    exact ⟨Set.mem_univ _, hw.2.1⟩
  have h2 : ContDiffOn ℂ ω (fun w => (cpChart 5 b ∘ (cpChart 5 b').symm) (splitCoord w).2)
      ((cpProdChart a' b').symm.trans (cpProdChart a b)).source := by
    refine (contDiffOn_cpChart_trans 5 b b').comp
      (contDiff_snd.comp contDiff_splitCoord).contDiffOn fun w hw => ?_
    exact ⟨Set.mem_univ _, hw.2.2⟩
  exact contDiff_joinCoord.comp_contDiffOn (h1.prodMk h2)

noncomputable def cpProdChartedSpace : ChartedSpace (Coordinates 7) (CP 2 × CP 5) where
  atlas := Set.range (fun ab : Fin 3 × Fin 6 => cpProdChart ab.1 ab.2)
  chartAt p :=
    cpProdChart (Classical.choose (cpOpen_cover p.1)) (Classical.choose (cpOpen_cover p.2))
  mem_chart_source p :=
    ⟨Classical.choose_spec (cpOpen_cover p.1), Classical.choose_spec (cpOpen_cover p.2)⟩
  chart_mem_atlas p :=
    ⟨(Classical.choose (cpOpen_cover p.1), Classical.choose (cpOpen_cover p.2)), rfl⟩

lemma isManifold_cpProd :
    letI := cpProdChartedSpace
    IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := by
  let _ := cpProdChartedSpace
  have hgroup : HasGroupoid (CP 2 × CP 5) (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    rcases he with ⟨⟨a', b'⟩, rfl⟩
    rcases he' with ⟨⟨a, b⟩, rfl⟩
    change _ ∈ (contDiffPregroupoid ω 𝓘(ℂ, Coordinates 7)).groupoid
    rw [mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_cpProdChart_trans a a' b b'
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_cpProdChart_trans a' a b' b
  exact ⟨⟩

lemma contMDiff_fst_cpProd :
    letI := cpProdChartedSpace
    letI := cpChartedSpace 2
    ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 2) ω (Prod.fst : CP 2 × CP 5 → CP 2) := by
  let _ := cpProdChartedSpace
  let _ := cpChartedSpace 2
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  have : IsManifold 𝓘(ℂ, Coordinates 2) ω (CP 2) := isManifold_CP 2
  intro p
  rcases cpOpen_cover p.1 with ⟨a, ha⟩
  rcases cpOpen_cover p.2 with ⟨b, hb⟩
  have hmem_dom : cpProdChart a b ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(a, b), rfl⟩
  have hchart : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart a b)
      (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_dom
  have haff : ContMDiff 𝓘(ℂ, Coordinates 2) 𝓘(ℂ, Coordinates 2) ω (cpAffine 2 a) :=
    ((isStandardCPManifold_cpChartedSpace 2).2 a).1
  have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 2) ω
      (fun q => cpAffine 2 a (splitCoord (cpProdChart a b q)).1) (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    haff.comp_contMDiffOn
      ((contDiff_fst.comp contDiff_splitCoord).contMDiff.comp_contMDiffOn hchart)
  have hcongr : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 2) ω Prod.fst
      (cpOpen 2 a ×ˢ cpOpen 5 b) := by
    refine hcomp.congr fun q hq => ?_
    change q.1 = cpAffine 2 a (splitCoord (joinCoord (cpCoord 2 a q.1, cpCoord 5 b q.2))).1
    rw [splitCoord_joinCoord, cpAffine_cpCoord hq.1]
  exact (hcongr p ⟨ha, hb⟩).contMDiffAt
    (((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).mem_nhds ⟨ha, hb⟩)

lemma contMDiff_snd_cpProd :
    letI := cpProdChartedSpace
    letI := cpChartedSpace 5
    ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 5) ω (Prod.snd : CP 2 × CP 5 → CP 5) := by
  let _ := cpProdChartedSpace
  let _ := cpChartedSpace 5
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  have : IsManifold 𝓘(ℂ, Coordinates 5) ω (CP 5) := isManifold_CP 5
  intro p
  rcases cpOpen_cover p.1 with ⟨a, ha⟩
  rcases cpOpen_cover p.2 with ⟨b, hb⟩
  have hmem_dom : cpProdChart a b ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(a, b), rfl⟩
  have hchart : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart a b)
      (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_dom
  have haff : ContMDiff 𝓘(ℂ, Coordinates 5) 𝓘(ℂ, Coordinates 5) ω (cpAffine 5 b) :=
    ((isStandardCPManifold_cpChartedSpace 5).2 b).1
  have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 5) ω
      (fun q => cpAffine 5 b (splitCoord (cpProdChart a b q)).2) (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    haff.comp_contMDiffOn
      ((contDiff_snd.comp contDiff_splitCoord).contMDiff.comp_contMDiffOn hchart)
  have hcongr : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 5) ω Prod.snd
      (cpOpen 2 a ×ˢ cpOpen 5 b) := by
    refine hcomp.congr fun q hq => ?_
    change q.2 = cpAffine 5 b (splitCoord (joinCoord (cpCoord 2 a q.1, cpCoord 5 b q.2))).2
    rw [splitCoord_joinCoord, cpAffine_cpCoord hq.2]
  exact (hcongr p ⟨ha, hb⟩).contMDiffAt
    (((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).mem_nhds ⟨ha, hb⟩)

lemma fderiv_cpProdChart_trans (a a' : Fin 3) (b b' : Fin 6) (x : CP 2 × CP 5)
    (hx : x ∈ (cpOpen 2 a ×ˢ cpOpen 5 b) ∩ (cpOpen 2 a' ×ˢ cpOpen 5 b')) :
    ∀ p q : Fin 7,
      fderiv ℂ (cpProdChart a b ∘ (cpProdChart a' b').symm)
        (cpProdChart a' b' x) (Pi.single q 1) p =
        Fin.addCases (m := 2) (n := 5)
          (fun p₁ => Fin.addCases (m := 2) (n := 5)
            (fun q₁ => fderiv ℂ (cpChart 2 a ∘ (cpChart 2 a').symm) (cpChart 2 a' x.1)
              (Pi.single q₁ 1) p₁)
            (fun _ => 0) q)
          (fun p₂ => Fin.addCases (m := 2) (n := 5)
            (fun _ => 0)
            (fun q₂ => fderiv ℂ (cpChart 5 b ∘ (cpChart 5 b').symm) (cpChart 5 b' x.2)
              (Pi.single q₂ 1) p₂) q) p := by
  let g₁ := cpChart 2 a ∘ (cpChart 2 a').symm
  let g₂ := cpChart 5 b ∘ (cpChart 5 b').symm
  have hd₁ : DifferentiableAt ℂ g₁ (cpChart 2 a' x.1) := by
    have hm : cpChart 2 a' x.1 ∈ ((cpChart 2 a').symm.trans (cpChart 2 a)).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change cpAffine 2 a' (cpCoord 2 a' x.1) ∈ cpOpen 2 a
      rw [cpAffine_cpCoord hx.2.1]; exact hx.1.1
    exact ((contDiffOn_cpChart_trans 2 a a').differentiableOn (by simp)).differentiableAt
      (((cpChart 2 a').symm.trans (cpChart 2 a)).open_source.mem_nhds hm)
  have hd₂ : DifferentiableAt ℂ g₂ (cpChart 5 b' x.2) := by
    have hm : cpChart 5 b' x.2 ∈ ((cpChart 5 b').symm.trans (cpChart 5 b)).source := by
      refine ⟨Set.mem_univ _, ?_⟩
      change cpAffine 5 b' (cpCoord 5 b' x.2) ∈ cpOpen 5 b
      rw [cpAffine_cpCoord hx.2.2]; exact hx.1.2
    exact ((contDiffOn_cpChart_trans 5 b b').differentiableOn (by simp)).differentiableAt
      (((cpChart 5 b').symm.trans (cpChart 5 b)).open_source.mem_nhds hm)
  let L₁ : Coordinates 7 →L[ℂ] Coordinates 2 :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd 5 i)
  let L₂ : Coordinates 7 →L[ℂ] Coordinates 5 :=
    ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd 2 j)
  have hL₁_eq : ∀ w, L₁ w = (splitCoord w).1 := fun _ => rfl
  have hL₂_eq : ∀ w, L₂ w = (splitCoord w).2 := fun _ => rfl
  have hJ : ∀ k : Fin 7, HasFDerivAt (fun w => (cpProdChart a b ∘ (cpProdChart a' b').symm) w k)
      (Fin.addCases (m := 2) (n := 5)
        (fun p₁ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p₁).comp
          (fderiv ℂ g₁ (cpChart 2 a' x.1))).comp L₁)
        (fun p₂ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p₂).comp
          (fderiv ℂ g₂ (cpChart 5 b' x.2))).comp L₂) k)
      (cpProdChart a' b' x) := by
    intro k
    refine Fin.addCases (m := 2) (n := 5) (fun p₁ => ?_) (fun p₂ => ?_) k
    · simp only [Fin.addCases_left]
      have hfn : (fun w => (cpProdChart a b ∘ (cpProdChart a' b').symm) w (Fin.castAdd 5 p₁)) =
          (fun u : Coordinates 2 => u p₁) ∘ g₁ ∘ L₁ := by
        ext w; simp [cpProdChart, joinCoord, g₁, L₁, splitCoord, cpChart]
      rw [hfn]
      have hval : L₁ (cpProdChart a' b' x) = cpChart 2 a' x.1 := by
        ext i; simp [L₁, cpProdChart, joinCoord, cpChart]
      have hd₁' : HasFDerivAt g₁ (fderiv ℂ g₁ (cpChart 2 a' x.1)) (L₁ (cpProdChart a' b' x)) := by
        rw [hval]; exact hd₁.hasFDerivAt
      have h1 : HasFDerivAt (g₁ ∘ L₁) ((fderiv ℂ g₁ (cpChart 2 a' x.1)).comp L₁)
          (cpProdChart a' b' x) :=
        hd₁'.comp (cpProdChart a' b' x) L₁.hasFDerivAt
      have h1' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p₁).hasFDerivAt.comp
        (cpProdChart a' b' x) h1
      rw [← ContinuousLinearMap.comp_assoc] at h1'
      exact h1'
    · simp only [Fin.addCases_right]
      have hfn : (fun w => (cpProdChart a b ∘ (cpProdChart a' b').symm) w (Fin.natAdd 2 p₂)) =
          (fun u : Coordinates 5 => u p₂) ∘ g₂ ∘ L₂ := by
        ext w; simp [cpProdChart, joinCoord, g₂, L₂, splitCoord, cpChart]
      rw [hfn]
      have hval : L₂ (cpProdChart a' b' x) = cpChart 5 b' x.2 := by
        ext j; simp [L₂, cpProdChart, joinCoord, cpChart]
      have hd₂' : HasFDerivAt g₂ (fderiv ℂ g₂ (cpChart 5 b' x.2)) (L₂ (cpProdChart a' b' x)) := by
        rw [hval]; exact hd₂.hasFDerivAt
      have h2 : HasFDerivAt (g₂ ∘ L₂) ((fderiv ℂ g₂ (cpChart 5 b' x.2)).comp L₂)
          (cpProdChart a' b' x) :=
        hd₂'.comp (cpProdChart a' b' x) L₂.hasFDerivAt
      have h2' := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p₂).hasFDerivAt.comp
        (cpProdChart a' b' x) h2
      rw [← ContinuousLinearMap.comp_assoc] at h2'
      exact h2'
  have hpi := hasFDerivAt_pi.mpr hJ
  intro p q
  rw [hpi.fderiv, ContinuousLinearMap.pi_apply]
  refine Fin.addCases (m := 2) (n := 5) (fun p₁ => ?_) (fun p₂ => ?_) p
  · simp only [Fin.addCases_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    refine Fin.addCases (m := 2) (n := 5) (fun q₁ => ?_) (fun q₂ => ?_) q
    · have hLq : L₁ (Pi.single (Fin.castAdd 5 q₁) 1) = Pi.single q₁ 1 := by
        ext i
        by_cases h : i = q₁
        · subst h; simp [L₁, Pi.single_apply]
        · have hne : Fin.castAdd 5 i ≠ Fin.castAdd 5 q₁ := by
            intro heq; exact h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [L₁, Pi.single_apply, h, hne]
      simp only [Fin.addCases_left, hLq]; rfl
    · have hLq : L₁ (Pi.single (Fin.natAdd 2 q₂) 1) = 0 := by
        ext i
        simp only [L₁, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.single_apply, Pi.zero_apply]
        rw [if_neg (castAdd_ne_natAdd' i q₂)]
      simp [hLq]
  · simp only [Fin.addCases_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    refine Fin.addCases (m := 2) (n := 5) (fun q₁ => ?_) (fun q₂ => ?_) q
    · have hLq : L₂ (Pi.single (Fin.castAdd 5 q₁) 1) = 0 := by
        ext j
        simp only [L₂, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
          Pi.single_apply, Pi.zero_apply]
        rw [if_neg (castAdd_ne_natAdd' q₁ j).symm]
      simp [hLq]
    · have hLq : L₂ (Pi.single (Fin.natAdd 2 q₂) 1) = Pi.single q₂ 1 := by
        ext j
        by_cases h : j = q₂
        · subst h; simp [L₂, Pi.single_apply]
        · have hne : Fin.natAdd 2 j ≠ Fin.natAdd 2 q₂ := by
            intro heq
            exact h (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          simp [L₂, Pi.single_apply, h, hne]
      simp only [Fin.addCases_right, hLq]; rfl

lemma prodTangentSES :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    HolBundleSES 7
      (pullbackData Prod.fst (letI := cpChartedSpace 2; tangentBundleData 2 (CP 2)))
      (tangentBundleData 7 (CP 2 × CP 5))
      (pullbackData Prod.snd (letI := cpChartedSpace 5; tangentBundleData 5 (CP 5))) := by
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  let T₂ := letI := cpChartedSpace 2; tangentBundleData 2 (CP 2)
  let T₅ := letI := cpChartedSpace 5; tangentBundleData 5 (CP 5)
  have hT₂ : letI := cpChartedSpace 2; haveI := isManifold_CP 2; IsHolVecBundle 2 T₂ :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2; isHolVecBundle_tangentBundleData 2 (CP 2)
  have hT₅ : letI := cpChartedSpace 5; haveI := isManifold_CP 5; IsHolVecBundle 5 T₅ :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5; isHolVecBundle_tangentBundleData 5 (CP 5)
  have hP₂ : IsHolVecBundle 7 (pullbackData Prod.fst T₂) :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2
    isHolVecBundle_pullbackData contMDiff_fst_cpProd hT₂
  have hP₅ : IsHolVecBundle 7 (pullbackData Prod.snd T₅) :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5
    isHolVecBundle_pullbackData contMDiff_snd_cpProd hT₅
  have htrans_eq : ∀ (p q x : CP 2 × CP 5),
      x ∈ (tangentBundleData 7 (CP 2 × CP 5)).openSet p ∩
        (tangentBundleData 7 (CP 2 × CP 5)).openSet q →
      (tangentBundleData 7 (CP 2 × CP 5)).trans p q x =
        (directSumData (pullbackData Prod.fst T₂) (pullbackData Prod.snd T₅)).trans
          (p.1, p.2) (q.1, q.2) x := by
    intro p q x hx
    ext r s
    exact fderiv_cpProdChart_trans _ _ _ _ x hx r s
  let ι : HolBundleHom 7 (pullbackData Prod.fst T₂) (tangentBundleData 7 (CP 2 × CP 5)) :=
    { map := fun (p : CP 2 × CP 5) (q₁ : CP 2) x => Matrix.of fun r s =>
        Fin.addCases (m := 2) (n := 5) (fun r₁ => T₂.trans p.1 q₁ x.1 r₁ s) (fun _ => 0) r
      map_holo := fun (p : CP 2 × CP 5) (q₁ : CP 2) r s => by
        refine Fin.addCases (m := 2) (n := 5) (fun r₁ => ?_) (fun _ => ?_) r
        · simp only [Matrix.of_apply, Fin.addCases_left]
          exact (hP₂.2.2.1 p.1 q₁ r₁ s).mono fun _ hx => ⟨hx.1.1, hx.2⟩
        · simp only [Matrix.of_apply, Fin.addCases_right]
          exact contMDiffOn_const
      map_compat := fun (p : CP 2 × CP 5) (p' : CP 2 × CP 5) (q₁ : CP 2) (q₁' : CP 2) x hx => by
        rw [htrans_eq p p' x ⟨hx.1.1.1, hx.1.1.2⟩]
        have hA := hP₂.2.2.2.2 p.1 p'.1 q₁' x ⟨⟨hx.1.1.1.1, hx.1.1.2.1⟩, hx.2⟩
        have hB := hP₂.2.2.2.2 p.1 q₁' q₁ x ⟨⟨hx.1.1.1.1, hx.2⟩, hx.1.2⟩
        ext r s
        simp only [Matrix.mul_apply, Fin.sum_univ_add, directSumData, pullbackData, Matrix.of_apply]
        refine Fin.addCases (m := 2) (n := 5) (fun r₁ => ?_) (fun r₂ => ?_) r
        · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero,
            Finset.sum_const_zero, add_zero]
          have h1 : ∀ k, (∑ m : Fin 2, T₂.trans p.1 p'.1 x.1 r₁ m * T₂.trans p'.1 q₁' x.1 m k) =
              T₂.trans p.1 q₁' x.1 r₁ k := fun k => congrFun (congrFun hA r₁) k
          simp_rw [h1]
          exact (congrFun (congrFun hB r₁) s).symm
        · simp [Fin.addCases_right] }
  let π : HolBundleHom 7 (tangentBundleData 7 (CP 2 × CP 5)) (pullbackData Prod.snd T₅) :=
    { map := fun (q₂ : CP 5) (p : CP 2 × CP 5) x => Matrix.of fun r s =>
        Fin.addCases (m := 2) (n := 5) (fun _ => 0) (fun s₂ => T₅.trans q₂ p.2 x.2 r s₂) s
      map_holo := fun (q₂ : CP 5) (p : CP 2 × CP 5) r s => by
        refine Fin.addCases (m := 2) (n := 5) (fun _ => ?_) (fun s₂ => ?_) s
        · simp only [Matrix.of_apply, Fin.addCases_left]
          exact contMDiffOn_const
        · simp only [Matrix.of_apply, Fin.addCases_right]
          exact (hP₅.2.2.1 q₂ p.2 r s₂).mono fun _ hx => ⟨hx.1, hx.2.2⟩
      map_compat := fun (q₂ : CP 5) (q₂' : CP 5) (p : CP 2 × CP 5) (p' : CP 2 × CP 5) x hx => by
        rw [htrans_eq p' p x ⟨hx.2, hx.1.2⟩]
        have hA := hP₅.2.2.2.2 q₂ q₂' p'.2 x ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2.2⟩
        have hB := hP₅.2.2.2.2 q₂ p'.2 p.2 x ⟨⟨hx.1.1.1, hx.2.2⟩, hx.1.2.2⟩
        ext r s
        simp only [Matrix.mul_apply, directSumData, pullbackData, Matrix.of_apply]
        rw [Fin.sum_univ_add (a := 2) (b := 5)]
        refine Fin.addCases (m := 2) (n := 5) (fun s₁ => ?_) (fun s₂ => ?_) s
        · simp [Fin.addCases_left, Fin.addCases_right]
        · simp only [Fin.addCases_left, Fin.addCases_right, mul_zero, zero_mul,
            Finset.sum_const_zero, zero_add]
          have h1 : ∀ m, (∑ k : Fin 5, T₅.trans q₂ q₂' x.2 r k * T₅.trans q₂' p'.2 x.2 k m) =
              T₅.trans q₂ p'.2 x.2 r m := fun m => congrFun (congrFun hA r) m
          have h2 : (∑ m : Fin 5,
              (∑ k : Fin 5, T₅.trans q₂ q₂' x.2 r k * T₅.trans q₂' p'.2 x.2 k m) *
                T₅.trans p'.2 p.2 x.2 m s₂) = T₅.trans q₂ p.2 x.2 r s₂ := by
            simp_rw [h1]
            exact congrFun (congrFun hB r) s₂
          exact h2.symm }
  refine ⟨ι, π, fun (q₁ : CP 2) (p : CP 2 × CP 5) (q₂ : CP 5) x hx => ⟨?_, ?_, ?_⟩⟩
  · ext r s
    simp only [ι, π, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [Fin.sum_univ_add (a := 2) (b := 5)]
    simp [Fin.addCases_left, Fin.addCases_right]
  · intro u v huv
    have hinv : T₂.trans q₁ p.1 x.1 * T₂.trans p.1 q₁ x.1 = 1 :=
      bundle_trans_inv hP₂ ⟨hx.1.1, hx.1.2.1⟩
    have h1 : T₂.trans p.1 q₁ x.1 *ᵥ u = T₂.trans p.1 q₁ x.1 *ᵥ v := by
      ext r₁
      have := congrFun huv (Fin.castAdd 5 r₁)
      simpa [ι, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
    have h2 := congrArg (Matrix.mulVec (T₂.trans q₁ p.1 x.1)) h1
    simpa [Matrix.mulVec_mulVec, hinv] using h2
  · intro w
    have hinv : T₅.trans q₂ p.2 x.2 * T₅.trans p.2 q₂ x.2 = 1 :=
      bundle_trans_inv hP₅ ⟨hx.2, hx.1.2.2⟩
    refine ⟨fun s => Fin.addCases (m := 2) (n := 5)
      (fun _ => 0) (fun s₂ => (T₅.trans p.2 q₂ x.2 *ᵥ w) s₂) s, ?_⟩
    ext r
    have h1 : (T₅.trans q₂ p.2 x.2 *ᵥ (T₅.trans p.2 q₂ x.2 *ᵥ w)) r = w r := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    simp only [π, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Fin.sum_univ_add (a := 2) (b := 5)]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add]
    exact h1

/-- Bidegree line bundle `𝒪_{ℂℙ^2 × ℂℙ^5}(m₁, m₂)`. -/
noncomputable def bidegLineData (m₁ m₂ : ℕ) : BundleData (CP 2 × CP 5) 1 where
  Idx := Fin 3 × Fin 6
  openSet ab := cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2
  trans ab ab' p := Matrix.of fun _ _ =>
    (cpRatio 2 ab.1 ab'.1 p.1) ^ m₁ * (cpRatio 5 ab.2 ab'.2 p.2) ^ m₂

lemma isHolVecBundle_bidegLineData (m₁ m₂ : ℕ) :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    IsHolVecBundle 7 (bidegLineData m₁ m₂) := by
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  refine ⟨fun (ab : Fin 3 × Fin 6) => (isOpen_cpOpen 2 ab.1).prod (isOpen_cpOpen 5 ab.2),
          fun p =>
            let ⟨a, ha⟩ := cpOpen_cover p.1
            let ⟨b, hb⟩ := cpOpen_cover p.2
            ⟨(a, b), ha, hb⟩,
          fun (ab ab' : Fin 3 × Fin 6) _ _ => by
            have h1 : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω
                (fun p : CP 2 × CP 5 => cpRatio 2 ab.1 ab'.1 p.1)
                ((bidegLineData m₁ m₂).openSet ab ∩ (bidegLineData m₁ m₂).openSet ab') := by
              let _ := cpChartedSpace 2
              exact (contMDiffOn_cpRatio 2 ab.1 ab'.1).comp contMDiff_fst_cpProd.contMDiffOn
                (fun _ hp => hp.1.1)
            have h2 : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω
                (fun p : CP 2 × CP 5 => cpRatio 5 ab.2 ab'.2 p.2)
                ((bidegLineData m₁ m₂).openSet ab ∩ (bidegLineData m₁ m₂).openSet ab') := by
              let _ := cpChartedSpace 5
              exact (contMDiffOn_cpRatio 5 ab.2 ab'.2).comp contMDiff_snd_cpProd.contMDiffOn
                (fun _ hp => hp.1.2)
            exact contMDiffOn_mul_c (contMDiffOn_pow_c m₁ h1) (contMDiffOn_pow_c m₂ h2),
          fun (ab : Fin 3 × Fin 6) p (hp : p ∈ cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp [bidegLineData, cpRatio_self hp.1, cpRatio_self hp.2],
          fun (ab ab' ab'' : Fin 3 × Fin 6) p
              (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩
                (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2) ∩
                (cpOpen 2 ab''.1 ×ˢ cpOpen 5 ab''.2)) => by
            ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            simp only [bidegLineData, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
            calc ((cpRatio 2 ab.1 ab'.1 p.1) ^ m₁ * (cpRatio 5 ab.2 ab'.2 p.2) ^ m₂) *
                  ((cpRatio 2 ab'.1 ab''.1 p.1) ^ m₁ * (cpRatio 5 ab'.2 ab''.2 p.2) ^ m₂)
                = (cpRatio 2 ab.1 ab'.1 p.1 * cpRatio 2 ab'.1 ab''.1 p.1) ^ m₁ *
                  (cpRatio 5 ab.2 ab'.2 p.2 * cpRatio 5 ab'.2 ab''.2 p.2) ^ m₂ := by
                    rw [mul_pow, mul_pow]; ring
              _ = (cpRatio 2 ab.1 ab''.1 p.1) ^ m₁ * (cpRatio 5 ab.2 ab''.2 p.2) ^ m₂ := by
                    rw [cpRatio_mul hp.1.2.1, cpRatio_mul hp.1.2.2]⟩

lemma holBundleIso_bideg_tensor (m₁ m₂ n₁ n₂ : ℕ) :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    HolBundleIso 7 (tensorLineData (bidegLineData m₁ m₂) (bidegLineData n₁ n₂))
      (bidegLineData (m₁ + n₁) (m₂ + n₂)) := by
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  have hratio1 : ∀ (a a' : Fin 3) (s : Set (CP 2 × CP 5)), (∀ p ∈ s, p.1 ∈ cpOpen 2 a) →
      ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω (fun p : CP 2 × CP 5 => cpRatio 2 a a' p.1) s := by
    intro a a' s hs
    letI := cpChartedSpace 2
    exact (contMDiffOn_cpRatio 2 a a').comp contMDiff_fst_cpProd.contMDiffOn hs
  have hratio2 : ∀ (b b' : Fin 6) (s : Set (CP 2 × CP 5)), (∀ p ∈ s, p.2 ∈ cpOpen 5 b) →
      ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω (fun p : CP 2 × CP 5 => cpRatio 5 b b' p.2) s := by
    intro b b' s hs
    letI := cpChartedSpace 5
    exact (contMDiffOn_cpRatio 5 b b').comp contMDiff_snd_cpProd.contMDiffOn hs
  let φ : HolBundleHom 7 (tensorLineData (bidegLineData m₁ m₂) (bidegLineData n₁ n₂))
      (bidegLineData (m₁ + n₁) (m₂ + n₂)) :=
    { map := fun ab cd p => Matrix.of fun _ _ =>
        (cpRatio 2 ab.1 cd.1.1 p.1) ^ m₁ * (cpRatio 5 ab.2 cd.1.2 p.2) ^ m₂ *
          ((cpRatio 2 ab.1 cd.2.1 p.1) ^ n₁ * (cpRatio 5 ab.2 cd.2.2 p.2) ^ n₂)
      map_holo := fun ab cd _ _ =>
        contMDiffOn_mul_c
          (contMDiffOn_mul_c
            (contMDiffOn_pow_c m₁ (hratio1 ab.1 cd.1.1 _ fun _ hp => hp.1.1))
            (contMDiffOn_pow_c m₂ (hratio2 ab.2 cd.1.2 _ fun _ hp => hp.1.2)))
          (contMDiffOn_mul_c
            (contMDiffOn_pow_c n₁ (hratio1 ab.1 cd.2.1 _ fun _ hp => hp.1.1))
            (contMDiffOn_pow_c n₂ (hratio2 ab.2 cd.2.2 _ fun _ hp => hp.1.2)))
      map_compat := fun (ab ab' : Fin 3 × Fin 6) (cd cd' : (Fin 3 × Fin 6) × (Fin 3 × Fin 6)) p
          (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2) ∩
            ((cpOpen 2 cd.1.1 ×ˢ cpOpen 5 cd.1.2) ∩ (cpOpen 2 cd.2.1 ×ˢ cpOpen 5 cd.2.2)) ∩
            ((cpOpen 2 cd'.1.1 ×ˢ cpOpen 5 cd'.1.2) ∩ (cpOpen 2 cd'.2.1 ×ˢ cpOpen 5 cd'.2.2))) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, tensorLineData, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.of_apply]
        have h11 : cpRatio 2 ab.1 ab'.1 p.1 * cpRatio 2 ab'.1 cd'.1.1 p.1 *
            cpRatio 2 cd'.1.1 cd.1.1 p.1 =
            cpRatio 2 ab.1 cd.1.1 p.1 := by rw [cpRatio_mul hp.1.1.2.1, cpRatio_mul hp.2.1.1]
        have h12 : cpRatio 5 ab.2 ab'.2 p.2 * cpRatio 5 ab'.2 cd'.1.2 p.2 *
            cpRatio 5 cd'.1.2 cd.1.2 p.2 =
            cpRatio 5 ab.2 cd.1.2 p.2 := by rw [cpRatio_mul hp.1.1.2.2, cpRatio_mul hp.2.1.2]
        have h21 : cpRatio 2 ab.1 ab'.1 p.1 * cpRatio 2 ab'.1 cd'.2.1 p.1 *
            cpRatio 2 cd'.2.1 cd.2.1 p.1 =
            cpRatio 2 ab.1 cd.2.1 p.1 := by rw [cpRatio_mul hp.1.1.2.1, cpRatio_mul hp.2.2.1]
        have h22 : cpRatio 5 ab.2 ab'.2 p.2 * cpRatio 5 ab'.2 cd'.2.2 p.2 *
            cpRatio 5 cd'.2.2 cd.2.2 p.2 =
            cpRatio 5 ab.2 cd.2.2 p.2 := by rw [cpRatio_mul hp.1.1.2.2, cpRatio_mul hp.2.2.2]
        rw [← h11, ← h12, ← h21, ← h22, pow_add, pow_add]
        simp only [mul_pow]
        ring }
  let ψ : HolBundleHom 7 (bidegLineData (m₁ + n₁) (m₂ + n₂))
      (tensorLineData (bidegLineData m₁ m₂) (bidegLineData n₁ n₂)) :=
    { map := fun cd ab p => Matrix.of fun _ _ =>
        (cpRatio 2 cd.1.1 ab.1 p.1) ^ m₁ * (cpRatio 5 cd.1.2 ab.2 p.2) ^ m₂ *
          ((cpRatio 2 cd.2.1 ab.1 p.1) ^ n₁ * (cpRatio 5 cd.2.2 ab.2 p.2) ^ n₂)
      map_holo := fun cd ab _ _ =>
        contMDiffOn_mul_c
          (contMDiffOn_mul_c
            (contMDiffOn_pow_c m₁ (hratio1 cd.1.1 ab.1 _ fun _ hp => hp.1.1.1))
            (contMDiffOn_pow_c m₂ (hratio2 cd.1.2 ab.2 _ fun _ hp => hp.1.1.2)))
          (contMDiffOn_mul_c
            (contMDiffOn_pow_c n₁ (hratio1 cd.2.1 ab.1 _ fun _ hp => hp.1.2.1))
            (contMDiffOn_pow_c n₂ (hratio2 cd.2.2 ab.2 _ fun _ hp => hp.1.2.2)))
      map_compat := fun (cd cd' : (Fin 3 × Fin 6) × (Fin 3 × Fin 6)) (ab ab' : Fin 3 × Fin 6) p
          (hp : p ∈ ((cpOpen 2 cd.1.1 ×ˢ cpOpen 5 cd.1.2) ∩ (cpOpen 2 cd.2.1 ×ˢ cpOpen 5 cd.2.2)) ∩
            ((cpOpen 2 cd'.1.1 ×ˢ cpOpen 5 cd'.1.2) ∩ (cpOpen 2 cd'.2.1 ×ˢ cpOpen 5 cd'.2.2)) ∩
            (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2)) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, tensorLineData, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.of_apply]
        have h11 : cpRatio 2 cd.1.1 cd'.1.1 p.1 * cpRatio 2 cd'.1.1 ab'.1 p.1 *
            cpRatio 2 ab'.1 ab.1 p.1 =
            cpRatio 2 cd.1.1 ab.1 p.1 := by rw [cpRatio_mul hp.1.1.2.1.1, cpRatio_mul hp.2.1]
        have h12 : cpRatio 5 cd.1.2 cd'.1.2 p.2 * cpRatio 5 cd'.1.2 ab'.2 p.2 *
            cpRatio 5 ab'.2 ab.2 p.2 =
            cpRatio 5 cd.1.2 ab.2 p.2 := by rw [cpRatio_mul hp.1.1.2.1.2, cpRatio_mul hp.2.2]
        have h21 : cpRatio 2 cd.2.1 cd'.2.1 p.1 * cpRatio 2 cd'.2.1 ab'.1 p.1 *
            cpRatio 2 ab'.1 ab.1 p.1 =
            cpRatio 2 cd.2.1 ab.1 p.1 := by rw [cpRatio_mul hp.1.1.2.2.1, cpRatio_mul hp.2.1]
        have h22 : cpRatio 5 cd.2.2 cd'.2.2 p.2 * cpRatio 5 cd'.2.2 ab'.2 p.2 *
            cpRatio 5 ab'.2 ab.2 p.2 =
            cpRatio 5 cd.2.2 ab.2 p.2 := by rw [cpRatio_mul hp.1.1.2.2.2, cpRatio_mul hp.2.2]
        rw [← h11, ← h12, ← h21, ← h22, pow_add, pow_add]
        simp only [mul_pow]
        ring }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro (cd : (Fin 3 × Fin 6) × (Fin 3 × Fin 6)) (ab : Fin 3 × Fin 6) p
      (hp : p ∈ ((cpOpen 2 cd.1.1 ×ˢ cpOpen 5 cd.1.2) ∩ (cpOpen 2 cd.2.1 ×ˢ cpOpen 5 cd.2.2)) ∩
        (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    have h11 : cpRatio 2 cd.1.1 ab.1 p.1 * cpRatio 2 ab.1 cd.1.1 p.1 = 1 := by
      rw [cpRatio_mul hp.2.1, cpRatio_self hp.1.1.1]
    have h12 : cpRatio 5 cd.1.2 ab.2 p.2 * cpRatio 5 ab.2 cd.1.2 p.2 = 1 := by
      rw [cpRatio_mul hp.2.2, cpRatio_self hp.1.1.2]
    have h21 : cpRatio 2 cd.2.1 ab.1 p.1 * cpRatio 2 ab.1 cd.2.1 p.1 = 1 := by
      rw [cpRatio_mul hp.2.1, cpRatio_self hp.1.2.1]
    have h22 : cpRatio 5 cd.2.2 ab.2 p.2 * cpRatio 5 ab.2 cd.2.2 p.2 = 1 := by
      rw [cpRatio_mul hp.2.2, cpRatio_self hp.1.2.2]
    calc _ = (cpRatio 2 cd.1.1 ab.1 p.1 * cpRatio 2 ab.1 cd.1.1 p.1) ^ m₁ *
             (cpRatio 5 cd.1.2 ab.2 p.2 * cpRatio 5 ab.2 cd.1.2 p.2) ^ m₂ *
             (cpRatio 2 cd.2.1 ab.1 p.1 * cpRatio 2 ab.1 cd.2.1 p.1) ^ n₁ *
             (cpRatio 5 cd.2.2 ab.2 p.2 * cpRatio 5 ab.2 cd.2.2 p.2) ^ n₂ := by
          simp only [mul_pow]; ring
      _ = 1 := by rw [h11, h12, h21, h22]; simp
  · intro (ab : Fin 3 × Fin 6) (cd : (Fin 3 × Fin 6) × (Fin 3 × Fin 6)) p
      (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩
        ((cpOpen 2 cd.1.1 ×ˢ cpOpen 5 cd.1.2) ∩ (cpOpen 2 cd.2.1 ×ˢ cpOpen 5 cd.2.2)))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
    have h11 : cpRatio 2 ab.1 cd.1.1 p.1 * cpRatio 2 cd.1.1 ab.1 p.1 = 1 := by
      rw [cpRatio_mul hp.2.1.1, cpRatio_self hp.1.1]
    have h12 : cpRatio 5 ab.2 cd.1.2 p.2 * cpRatio 5 cd.1.2 ab.2 p.2 = 1 := by
      rw [cpRatio_mul hp.2.1.2, cpRatio_self hp.1.2]
    have h21 : cpRatio 2 ab.1 cd.2.1 p.1 * cpRatio 2 cd.2.1 ab.1 p.1 = 1 := by
      rw [cpRatio_mul hp.2.2.1, cpRatio_self hp.1.1]
    have h22 : cpRatio 5 ab.2 cd.2.2 p.2 * cpRatio 5 cd.2.2 ab.2 p.2 = 1 := by
      rw [cpRatio_mul hp.2.2.2, cpRatio_self hp.1.2]
    calc _ = (cpRatio 2 ab.1 cd.1.1 p.1 * cpRatio 2 cd.1.1 ab.1 p.1) ^ m₁ *
             (cpRatio 5 ab.2 cd.1.2 p.2 * cpRatio 5 cd.1.2 ab.2 p.2) ^ m₂ *
             (cpRatio 2 ab.1 cd.2.1 p.1 * cpRatio 2 cd.2.1 ab.1 p.1) ^ n₁ *
             (cpRatio 5 ab.2 cd.2.2 p.2 * cpRatio 5 cd.2.2 ab.2 p.2) ^ n₂ := by
          simp only [mul_pow]; ring
      _ = 1 := by rw [h11, h12, h21, h22]; simp

lemma holBundleIso_pullback_oPow_fst (m : ℕ) :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    HolBundleIso 7 (pullbackData Prod.fst (oPowCPData 2 m)) (bidegLineData m 0) := by
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  have hr : ∀ (a a' : Fin 3) (s : Set (CP 2 × CP 5)), (∀ p ∈ s, p.1 ∈ cpOpen 2 a) →
      ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω (fun p : CP 2 × CP 5 => cpRatio 2 a a' p.1) s := by
    intro a a' s hs; letI := cpChartedSpace 2
    exact (contMDiffOn_cpRatio 2 a a').comp contMDiff_fst_cpProd.contMDiffOn hs
  let φ : HolBundleHom 7 (pullbackData Prod.fst (oPowCPData 2 m)) (bidegLineData m 0) :=
    { map := fun ab c p => Matrix.of fun _ _ => (cpRatio 2 ab.1 c p.1) ^ m
      map_holo := fun ab c _ _ => contMDiffOn_pow_c m (hr ab.1 c _ fun _ hp => hp.1.1)
      map_compat := fun (ab ab' : Fin 3 × Fin 6) (c c' : Fin 3) p
          (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2) ∩
            (Prod.fst ⁻¹' cpOpen 2 c) ∩ (Prod.fst ⁻¹' cpOpen 2 c')) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, pullbackData, oPowCPData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, pow_zero, mul_one, ← mul_pow]
        rw [cpRatio_mul hp.1.1.2.1, cpRatio_mul hp.2] }
  let ψ : HolBundleHom 7 (bidegLineData m 0) (pullbackData Prod.fst (oPowCPData 2 m)) :=
    { map := fun c ab p => Matrix.of fun _ _ => (cpRatio 2 c ab.1 p.1) ^ m
      map_holo := fun c ab _ _ => contMDiffOn_pow_c m (hr c ab.1 _ fun _ hp => hp.1)
      map_compat := fun (c c' : Fin 3) (ab ab' : Fin 3 × Fin 6) p
          (hp : p ∈ (Prod.fst ⁻¹' cpOpen 2 c) ∩ (Prod.fst ⁻¹' cpOpen 2 c') ∩
            (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2)) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, pullbackData, oPowCPData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, pow_zero, mul_one, ← mul_pow]
        rw [cpRatio_mul hp.1.1.2, cpRatio_mul hp.2.1] }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro (c : Fin 3) (ab : Fin 3 × Fin 6) p
      (hp : p ∈ (Prod.fst ⁻¹' cpOpen 2 c) ∩ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      ← mul_pow]
    rw [cpRatio_mul hp.2.1, cpRatio_self hp.1, one_pow]
  · intro (ab : Fin 3 × Fin 6) (c : Fin 3) p
      (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (Prod.fst ⁻¹' cpOpen 2 c))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      ← mul_pow]
    rw [cpRatio_mul hp.2, cpRatio_self hp.1.1, one_pow]

lemma holBundleIso_pullback_oPow_snd (m : ℕ) :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    HolBundleIso 7 (pullbackData Prod.snd (oPowCPData 5 m)) (bidegLineData 0 m) := by
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  have hr : ∀ (b b' : Fin 6) (s : Set (CP 2 × CP 5)), (∀ p ∈ s, p.2 ∈ cpOpen 5 b) →
      ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) ω (fun p : CP 2 × CP 5 => cpRatio 5 b b' p.2) s := by
    intro b b' s hs; let _ := cpChartedSpace 5
    exact (contMDiffOn_cpRatio 5 b b').comp contMDiff_snd_cpProd.contMDiffOn hs
  let φ : HolBundleHom 7 (pullbackData Prod.snd (oPowCPData 5 m)) (bidegLineData 0 m) :=
    { map := fun ab c p => Matrix.of fun _ _ => (cpRatio 5 ab.2 c p.2) ^ m
      map_holo := fun ab c _ _ => contMDiffOn_pow_c m (hr ab.2 c _ fun _ hp => hp.1.2)
      map_compat := fun (ab ab' : Fin 3 × Fin 6) (c c' : Fin 6) p
          (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2) ∩
            (Prod.snd ⁻¹' cpOpen 5 c) ∩ (Prod.snd ⁻¹' cpOpen 5 c')) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, pullbackData, oPowCPData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, pow_zero, one_mul, ← mul_pow]
        rw [cpRatio_mul hp.1.1.2.2, cpRatio_mul hp.2] }
  let ψ : HolBundleHom 7 (bidegLineData 0 m) (pullbackData Prod.snd (oPowCPData 5 m)) :=
    { map := fun c ab p => Matrix.of fun _ _ => (cpRatio 5 c ab.2 p.2) ^ m
      map_holo := fun c ab _ _ => contMDiffOn_pow_c m (hr c ab.2 _ fun _ hp => hp.1)
      map_compat := fun (c c' : Fin 6) (ab ab' : Fin 3 × Fin 6) p
          (hp : p ∈ (Prod.snd ⁻¹' cpOpen 5 c) ∩ (Prod.snd ⁻¹' cpOpen 5 c') ∩
            (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2)) => by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [bidegLineData, pullbackData, oPowCPData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply, pow_zero, one_mul, ← mul_pow]
        rw [cpRatio_mul hp.1.1.2, cpRatio_mul hp.2.2] }
  refine ⟨φ, ψ, ?_, ?_⟩
  · intro (c : Fin 6) (ab : Fin 3 × Fin 6) p
      (hp : p ∈ (Prod.snd ⁻¹' cpOpen 5 c) ∩ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      ← mul_pow]
    rw [cpRatio_mul hp.2.2, cpRatio_self hp.1, one_pow]
  · intro (ab : Fin 3 × Fin 6) (c : Fin 6) p
      (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (Prod.snd ⁻¹' cpOpen 5 c))
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [φ, ψ, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      ← mul_pow]
    rw [cpRatio_mul hp.2, cpRatio_self hp.1.2, one_pow]

/-! ### Segre embedding `CP 2 × CP 5 ↪ CP 17` and `V_smoothProj : SmoothProj 7` -/

def segreIdx : Fin 3 × Fin 6 ≃ Fin 18 := finProdFinEquiv

def segreVec (x : Fin 3 → ℂ) (y : Fin 6 → ℂ) : Fin 18 → ℂ :=
  fun k => x (segreIdx.symm k).1 * y (segreIdx.symm k).2

lemma segreVec_ne_zero {x : Fin 3 → ℂ} {y : Fin 6 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    segreVec x y ≠ 0 := by
  have hxa : ∃ a, x a ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have hyb : ∃ b, y b ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
  rcases hxa with ⟨a, ha⟩
  rcases hyb with ⟨b, hb⟩
  intro h0
  have := congrFun h0 (segreIdx (a, b))
  simp only [segreVec, Equiv.symm_apply_apply, Pi.zero_apply] at this
  exact mul_ne_zero ha hb this

def segre : CP 2 × CP 5 → CP 17 :=
  fun p => Quotient.liftOn₂ p.1 p.2
    (fun u v => cpMk (segreVec u.1 v.1) (segreVec_ne_zero u.2 v.2))
    (fun u₁ v₁ u₂ v₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => by
      rw [cpMk_eq_iff]
      refine ⟨c₁ * c₂, ?_⟩
      ext k
      have h1 := congrFun hc₁ (segreIdx.symm k).1
      have h2 := congrFun hc₂ (segreIdx.symm k).2
      simp only [Pi.smul_apply, smul_eq_mul, Units.val_mul, segreVec] at h1 h2 ⊢
      rw [← h1, ← h2]
      ring)

lemma segre_cpMk {x : Fin 3 → ℂ} {y : Fin 6 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    segre (cpMk x hx, cpMk y hy) = cpMk (segreVec x y) (segreVec_ne_zero hx hy) := rfl

lemma segre_mem_cpOpen {a : Fin 3} {b : Fin 6} {p : CP 2 × CP 5}
    (hp : p ∈ cpOpen 2 a ×ˢ cpOpen 5 b) :
    segre p ∈ cpOpen 17 (segreIdx (a, b)) := by
  rcases p with ⟨p₁, p₂⟩
  induction p₁ using Quotient.ind with | _ u =>
  induction p₂ using Quotient.ind with | _ v =>
  have ha : u.1 a ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 a).mp hp.1
  have hb : v.1 b ≠ 0 := (cpMk_mem_cpOpen_iff v.1 v.2 b).mp hp.2
  change cpMk (segreVec u.1 v.1) _ ∈ cpOpen 17 (segreIdx (a, b))
  rw [cpMk_mem_cpOpen_iff]
  simpa [segreVec] using mul_ne_zero ha hb

lemma segre_cpRatio (a : Fin 3) (b : Fin 6) (i : Fin 3) (j : Fin 6) (p : CP 2 × CP 5)
    (hp : p ∈ cpOpen 2 a ×ˢ cpOpen 5 b) :
    cpRatio 17 (segreIdx (a, b)) (segreIdx (i, j)) (segre p) =
      cpRatio 2 a i p.1 * cpRatio 5 b j p.2 := by
  rcases p with ⟨p₁, p₂⟩
  induction p₁ using Quotient.ind with | _ u =>
  induction p₂ using Quotient.ind with | _ v =>
  have ha : u.1 a ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 a).mp hp.1
  have hb : v.1 b ≠ 0 := (cpMk_mem_cpOpen_iff v.1 v.2 b).mp hp.2
  change cpRatio 17 (segreIdx (a, b)) (segreIdx (i, j)) (cpMk (segreVec u.1 v.1) _) =
    cpRatio 2 a i (cpMk u.1 u.2) * cpRatio 5 b j (cpMk v.1 v.2)
  rw [cpRatio_cpMk, cpRatio_cpMk, cpRatio_cpMk]
  simp only [segreVec, Equiv.symm_apply_apply]
  field_simp [ha, hb]

lemma segre_holo :
    letI := cpProdChartedSpace
    letI := cpChartedSpace 17
    ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 17) ω segre := by
  let _ := cpProdChartedSpace
  let _ := cpChartedSpace 17
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  haveI : IsManifold 𝓘(ℂ, Coordinates 17) ω (CP 17) := isManifold_CP 17
  intro p
  rcases cpOpen_cover p.1 with ⟨a, ha⟩
  rcases cpOpen_cover p.2 with ⟨b, hb⟩
  let k0 := segreIdx (a, b)
  have hmem_dom : cpProdChart a b ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(a, b), rfl⟩
  have hmem_cod : cpChart 17 k0 ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 17) ω (CP 17) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 17)) ⟨k0, rfl⟩
  have hlocal : ContDiff ℂ ω (cpCoord 17 k0 ∘ segre ∘ (cpProdChart a b).symm) := by
    have heq : (cpCoord 17 k0 ∘ segre ∘ (cpProdChart a b).symm) =
        fun w r =>
          a.insertNth (α := fun _ => ℂ) 1 (splitCoord w).1 (segreIdx.symm (k0.succAbove r)).1 *
          b.insertNth (α := fun _ => ℂ) 1 (splitCoord w).2 (segreIdx.symm (k0.succAbove r)).2 := by
      ext w r
      change cpCoord 17 k0
        (segre (cpAffine 2 a (splitCoord w).1, cpAffine 5 b (splitCoord w).2)) r = _
      rw [cpAffine, cpAffine, segre_cpMk, cpCoord_cpMk]
      simp [segreVec, k0, Fin.insertNth_apply_same]
    rw [heq]
    refine contDiff_pi.mpr fun r => ?_
    exact ((contDiff_insertNth_apply a _).comp (contDiff_fst.comp contDiff_splitCoord)).mul
      ((contDiff_insertNth_apply b _).comp (contDiff_snd.comp contDiff_splitCoord))
  have hchart_p : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart a b)
      (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_dom
  have haff_cod : ContMDiff 𝓘(ℂ, Coordinates 17) 𝓘(ℂ, Coordinates 17) ω (cpAffine 17 k0) :=
    ((isStandardCPManifold_cpChartedSpace 17).2 k0).1
  have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 17) ω
      (cpAffine 17 k0 ∘ (cpCoord 17 k0 ∘ segre ∘ (cpProdChart a b).symm) ∘ cpProdChart a b)
      (cpOpen 2 a ×ˢ cpOpen 5 b) :=
    haff_cod.comp_contMDiffOn (hlocal.contMDiff.comp_contMDiffOn hchart_p)
  have hseg_on : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 17) ω segre
      (cpOpen 2 a ×ˢ cpOpen 5 b) := by
    refine hcomp.congr fun q hq => ?_
    change segre q =
      cpAffine 17 k0 (cpCoord 17 k0 (segre ((cpProdChart a b).symm (cpProdChart a b q))))
    rw [(cpProdChart a b).left_inv hq, cpAffine_cpCoord (segre_mem_cpOpen hq)]
  exact (hseg_on p ⟨ha, hb⟩).contMDiffAt
    (((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).mem_nhds ⟨ha, hb⟩)

lemma segre_inj : Function.Injective segre := by
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ heq
  induction p₁ using Quotient.ind with | _ u =>
  induction p₂ using Quotient.ind with | _ v =>
  induction q₁ using Quotient.ind with | _ u' =>
  induction q₂ using Quotient.ind with | _ v' =>
  change cpMk (segreVec u.1 v.1) _ = cpMk (segreVec u'.1 v'.1) _ at heq
  rcases (cpMk_eq_iff _ _).mp heq with ⟨c, hc⟩
  have hxa : ∃ a, u.1 a ≠ 0 := by by_contra h; push Not at h; exact u.2 (funext h)
  have hyb : ∃ b, v.1 b ≠ 0 := by by_contra h; push Not at h; exact v.2 (funext h)
  rcases hxa with ⟨a, ha⟩
  rcases hyb with ⟨b, hb⟩
  have hab : (c : ℂ) * (u.1 a * v.1 b) = u'.1 a * v'.1 b := by
    have := congrFun hc (segreIdx (a, b))
    simpa [segreVec, Pi.smul_apply, smul_eq_mul] using this
  have hprod_ne : u'.1 a * v'.1 b ≠ 0 := by
    rw [← hab]; exact mul_ne_zero c.ne_zero (mul_ne_zero ha hb)
  have hua' : u'.1 a ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hvb' : v'.1 b ≠ 0 := right_ne_zero_of_mul hprod_ne
  refine Prod.ext ?_ ?_
  · change cpMk u.1 u.2 = cpMk u'.1 u'.2
    rw [cpMk_eq_iff]
    refine ⟨Units.mk0 ((c : ℂ) * v.1 b / v'.1 b) (div_ne_zero (mul_ne_zero c.ne_zero hb) hvb'), ?_⟩
    ext i
    have hi := congrFun hc (segreIdx (i, b))
    simp only [segreVec, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0] at hi ⊢
    field_simp [hvb']
    linear_combination hi
  · change cpMk v.1 v.2 = cpMk v'.1 v'.2
    rw [cpMk_eq_iff]
    refine ⟨Units.mk0 ((c : ℂ) * u.1 a / u'.1 a) (div_ne_zero (mul_ne_zero c.ne_zero ha) hua'), ?_⟩
    ext j
    have hj := congrFun hc (segreIdx (a, j))
    simp only [segreVec, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0] at hj ⊢
    field_simp [hua']
    linear_combination hj

noncomputable def segrePolys : Finset (MvPolynomial (Fin 18) ℂ) :=
  Finset.univ.image fun t : (Fin 3 × Fin 6) × (Fin 3 × Fin 6) =>
    MvPolynomial.X (segreIdx t.1) * MvPolynomial.X (segreIdx t.2) -
      MvPolynomial.X (segreIdx (t.1.1, t.2.2)) * MvPolynomial.X (segreIdx (t.2.1, t.1.2))

lemma segrePolys_homog : ∀ f ∈ segrePolys, ∃ deg : ℕ, 0 < deg ∧ f.IsHomogeneous deg := by
  intro f hf
  rcases Finset.mem_image.mp hf with ⟨t, _, rfl⟩
  refine ⟨2, by norm_num, ?_⟩
  exact ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _)).sub
    ((MvPolynomial.isHomogeneous_X ℂ _).mul (MvPolynomial.isHomogeneous_X ℂ _))

lemma segre_range : Set.range segre = cpZeroLocus segrePolys := by
  ext q
  constructor
  · rintro ⟨⟨p₁, p₂⟩, rfl⟩
    induction p₁ using Quotient.ind with | _ u =>
    induction p₂ using Quotient.ind with | _ v =>
    intro f hf z hz hmk
    rcases Finset.mem_image.mp hf with ⟨t, _, rfl⟩
    rcases (cpMk_eq_iff hz (segreVec_ne_zero u.2 v.2)).mp hmk with ⟨c, hc⟩
    have hval : ∀ r, z r = (c⁻¹ : ℂˣ) * segreVec u.1 v.1 r := fun r => by
      have hr := congrFun hc r
      simp only [Pi.smul_apply, smul_eq_mul] at hr
      rw [← hr, ← mul_assoc, Units.inv_mul, one_mul]
    simp only [map_sub, map_mul, MvPolynomial.eval_X, hval, segreVec, Equiv.symm_apply_apply]
    ring
  · intro hq
    induction q using Quotient.ind with | _ z =>
    have hne : ∃ k : Fin 18, z.1 k ≠ 0 := by by_contra h; push Not at h; exact z.2 (funext h)
    rcases hne with ⟨k₀, hk₀⟩
    let a := (segreIdx.symm k₀).1
    let b := (segreIdx.symm k₀).2
    have hzab : z.1 (segreIdx (a, b)) ≠ 0 := by simpa [a, b] using hk₀
    let x : Fin 3 → ℂ := fun i => z.1 (segreIdx (i, b))
    let y : Fin 6 → ℂ := fun j => z.1 (segreIdx (a, j))
    have hx : x ≠ 0 := fun h => hzab (congrFun h a)
    have hy : y ≠ 0 := fun h => hzab (congrFun h b)
    refine ⟨(cpMk x hx, cpMk y hy), ?_⟩
    change cpMk (segreVec x y) _ = cpMk z.1 z.2
    rw [cpMk_eq_iff]
    refine ⟨(Units.mk0 (z.1 (segreIdx (a, b))) hzab)⁻¹, ?_⟩
    ext k
    let i := (segreIdx.symm k).1
    let j := (segreIdx.symm k).2
    have hk_eq : segreIdx (i, j) = k := segreIdx.apply_symm_apply k
    let f : MvPolynomial (Fin 18) ℂ :=
      MvPolynomial.X (segreIdx (i, j)) * MvPolynomial.X (segreIdx (a, b)) -
        MvPolynomial.X (segreIdx (i, b)) * MvPolynomial.X (segreIdx (a, j))
    have hf : f ∈ segrePolys := Finset.mem_image.mpr ⟨((i, j), (a, b)), Finset.mem_univ _, rfl⟩
    have hev := hq f hf z.1 z.2 rfl
    simp only [f, map_sub, map_mul, MvPolynomial.eval_X, hk_eq] at hev
    have hmul : z.1 (segreIdx (i, b)) * z.1 (segreIdx (a, j)) =
        z.1 k * z.1 (segreIdx (a, b)) := (sub_eq_zero.mp hev).symm
    simp only [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0, segreVec, x, y]
    change (z.1 (segreIdx (a, b)))⁻¹ * (z.1 (segreIdx (i, b)) * z.1 (segreIdx (a, j))) = z.1 k
    rw [hmul, mul_comm (z.1 k), inv_mul_cancel_left₀ hzab]

lemma segre_immersion :
    letI := cpProdChartedSpace
    letI := cpChartedSpace 17
    ∀ p : CP 2 × CP 5,
      Function.Injective (mfderiv 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 17) segre p) := by
  let _ := cpProdChartedSpace
  let _ := cpChartedSpace 17
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  haveI : IsManifold 𝓘(ℂ, Coordinates 17) ω (CP 17) := isManifold_CP 17
  intro p
  rcases cpOpen_cover p.1 with ⟨a, ha⟩
  rcases cpOpen_cover p.2 with ⟨b, hb⟩
  let k0 := segreIdx (a, b)
  let g : CP 17 → CP 2 × CP 5 := fun q =>
    (cpProdChart a b).symm (joinCoord
      (fun i => cpRatio 17 k0 (segreIdx (a.succAbove i, b)) q,
       fun j => cpRatio 17 k0 (segreIdx (a, b.succAbove j)) q))
  have hg_cont : ContMDiffAt 𝓘(ℂ, Coordinates 17) 𝓘(ℂ, Coordinates 7) ω g (segre p) := by
    have h1 : ContMDiffOn 𝓘(ℂ, Coordinates 17) 𝓘(ℂ, Coordinates 7) ω
        (fun q => joinCoord
          (fun i => cpRatio 17 k0 (segreIdx (a.succAbove i, b)) q,
           fun j => cpRatio 17 k0 (segreIdx (a, b.succAbove j)) q))
        (cpOpen 17 k0) := by
      refine contMDiffOn_pi_space.mpr fun k => ?_
      refine Fin.addCases (m := 2) (n := 5) (fun i => ?_) (fun j => ?_) k
      · simpa [joinCoord] using contMDiffOn_cpRatio 17 k0 (segreIdx (a.succAbove i, b))
      · simpa [joinCoord] using contMDiffOn_cpRatio 17 k0 (segreIdx (a, b.succAbove j))
    have hmem_dom : cpProdChart a b ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
      StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(a, b), rfl⟩
    have hsymm : ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart a b).symm :=
      contMDiffOn_univ.mp (by
        simpa [cpProdChart] using
          contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_dom)
    have hcomp := hsymm.comp_contMDiffOn h1
    exact (hcomp (segre p) (segre_mem_cpOpen ⟨ha, hb⟩)).contMDiffAt
      ((isOpen_cpOpen 17 k0).mem_nhds (segre_mem_cpOpen ⟨ha, hb⟩))
  have hleft : g ∘ segre =ᶠ[𝓝 p] id := by
    filter_upwards [((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).mem_nhds ⟨ha, hb⟩] with q hq
    change g (segre q) = q
    have hjoin : joinCoord
        (fun i => cpRatio 17 k0 (segreIdx (a.succAbove i, b)) (segre q),
         fun j => cpRatio 17 k0 (segreIdx (a, b.succAbove j)) (segre q)) = cpProdChart a b q := by
      congr 1
      refine Prod.ext ?_ ?_
      · ext i
        change cpRatio 17 (segreIdx (a, b)) (segreIdx (a.succAbove i, b)) (segre q) =
          cpCoord 2 a q.1 i
        rw [segre_cpRatio a b (a.succAbove i) b q hq, cpRatio_self hq.2, mul_one]; rfl
      · ext j
        change cpRatio 17 (segreIdx (a, b)) (segreIdx (a, b.succAbove j)) (segre q) =
          cpCoord 5 b q.2 j
        rw [segre_cpRatio a b a (b.succAbove j) q hq, cpRatio_self hq.1, one_mul]; rfl
    simp only [g, hjoin]
    exact (cpProdChart a b).left_inv hq
  have hcomp_mf : (mfderiv 𝓘(ℂ, Coordinates 17) 𝓘(ℂ, Coordinates 7) g (segre p)).comp
      (mfderiv 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 17) segre p) =
      ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp p (hg_cont.mdifferentiableAt (by simp))
      ((segre_holo p).mdifferentiableAt (by simp)), hleft.mfderiv_eq, mfderiv_id]
  intro u v huv
  exact (congrArg (fun L => L u) hcomp_mf).symm.trans
    ((congrArg (mfderiv 𝓘(ℂ, Coordinates 17) 𝓘(ℂ, Coordinates 7) g (segre p)) huv).trans
      (congrArg (fun L => L v) hcomp_mf))

noncomputable def V_smoothProj : SmoothProj 7 := by
  letI := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  exact
    { Carrier := CP 2 × CP 5
      ambDim := 17
      cpCharted := cpChartedSpace 17
      cpStandard := isStandardCPManifold_cpChartedSpace 17
      polys := segrePolys
      polys_homog := segrePolys_homog
      emb := segre
      emb_holo := segre_holo
      emb_inj := segre_inj
      emb_range := segre_range
      emb_immersion := segre_immersion }

/-! ## Section 4: Smooth spin 6-fold `M ⊂ CP 2 × CP 5` and `M_smoothProj : SmoothProj 6` -/

def Lcoeff (j : Fin 6) (x : Fin 3 → ℂ) : ℂ :=
  x 0 + (j : ℂ) * x 1 + ((j : ℂ) ^ 2) * x 2

def Qquad (k : Fin 3) (y : Fin 6 → ℂ) : ℂ :=
  ∑ j : Fin 6, ((j : ℂ) ^ (k : ℕ)) * (y j) ^ 2

def Fhyp (x : Fin 3 → ℂ) (y : Fin 6 → ℂ) : ℂ :=
  ∑ j : Fin 6, Lcoeff j x * (y j) ^ 2

lemma Fhyp_eq_sum_Q (x : Fin 3 → ℂ) (y : Fin 6 → ℂ) :
    Fhyp x y = ∑ k : Fin 3, x k * Qquad k y := by
  simp only [Fhyp, Lcoeff, Qquad, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Fhyp_smul (cx cy : ℂ) (x : Fin 3 → ℂ) (y : Fin 6 → ℂ) :
    Fhyp (cx • x) (cy • y) = cx * cy ^ 2 * Fhyp x y := by
  simp only [Fhyp, Lcoeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Lcoeff_at_most_two_zeros {x : Fin 3 → ℂ} (hx : x ≠ 0)
    {j₁ j₂ j₃ : Fin 6} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (hz1 : Lcoeff j₁ x = 0) (hz2 : Lcoeff j₂ x = 0) (hz3 : Lcoeff j₃ x = 0) : False := by
  have hc12 : (j₂ : ℂ) - (j₁ : ℂ) ≠ 0 := by
    intro h
    have hEq : (j₂ : ℂ) = (j₁ : ℂ) := sub_eq_zero.mp h
    exact h12 (Fin.ext (Nat.cast_injective hEq.symm))
  have hc13 : (j₃ : ℂ) - (j₁ : ℂ) ≠ 0 := by
    intro h
    have hEq : (j₃ : ℂ) = (j₁ : ℂ) := sub_eq_zero.mp h
    exact h13 (Fin.ext (Nat.cast_injective hEq.symm))
  have hc23 : (j₃ : ℂ) - (j₂ : ℂ) ≠ 0 := by
    intro h
    have hEq : (j₃ : ℂ) = (j₂ : ℂ) := sub_eq_zero.mp h
    exact h23 (Fin.ext (Nat.cast_injective hEq.symm))
  have hd12 : ((j₂ : ℂ) - (j₁ : ℂ)) * (x 1 + ((j₂ : ℂ) + (j₁ : ℂ)) * x 2) = 0 := by
    have hcalc : ((j₂ : ℂ) - (j₁ : ℂ)) * (x 1 + ((j₂ : ℂ) + (j₁ : ℂ)) * x 2) =
        Lcoeff j₂ x - Lcoeff j₁ x := by simp only [Lcoeff]; ring
    rw [hcalc, hz2, hz1, sub_self]
  have hd13 : ((j₃ : ℂ) - (j₁ : ℂ)) * (x 1 + ((j₃ : ℂ) + (j₁ : ℂ)) * x 2) = 0 := by
    have hcalc : ((j₃ : ℂ) - (j₁ : ℂ)) * (x 1 + ((j₃ : ℂ) + (j₁ : ℂ)) * x 2) =
        Lcoeff j₃ x - Lcoeff j₁ x := by simp only [Lcoeff]; ring
    rw [hcalc, hz3, hz1, sub_self]
  have he12 : x 1 + ((j₂ : ℂ) + (j₁ : ℂ)) * x 2 = 0 := (mul_eq_zero.mp hd12).resolve_left hc12
  have he13 : x 1 + ((j₃ : ℂ) + (j₁ : ℂ)) * x 2 = 0 := (mul_eq_zero.mp hd13).resolve_left hc13
  have hd23 : ((j₃ : ℂ) - (j₂ : ℂ)) * x 2 = 0 := by linear_combination he13 - he12
  have hx2 : x 2 = 0 := (mul_eq_zero.mp hd23).resolve_left hc23
  have hx1 : x 1 = 0 := by linear_combination he12 - ((j₂ : ℂ) + (j₁ : ℂ)) * hx2
  have hx0 : x 0 = 0 := by
    simp only [Lcoeff, hx1, hx2, mul_zero, add_zero] at hz1
    exact hz1
  apply hx
  ext k
  fin_cases k
  · exact hx0
  · exact hx1
  · exact hx2

lemma Fhyp_smooth {x : Fin 3 → ℂ} {y : Fin 6 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ k : Fin 3, Qquad k y ≠ 0) ∨ (∃ c : Fin 6, Lcoeff c x ≠ 0 ∧ y c ≠ 0) := by
  by_contra h
  push Not at h
  rcases h with ⟨hQ, hL⟩
  have hy1 : ∃ j₁ : Fin 6, y j₁ ≠ 0 := by by_contra h0; push Not at h0; exact hy (funext h0)
  rcases hy1 with ⟨j₁, hj₁⟩
  by_cases hy2 : ∃ j₂ : Fin 6, j₂ ≠ j₁ ∧ y j₂ ≠ 0
  · rcases hy2 with ⟨j₂, h21, hj₂⟩
    have hrest : ∀ j : Fin 6, j ≠ j₁ → j ≠ j₂ → y j = 0 := by
      intro j h1 h2
      by_contra hj
      have hz1 : Lcoeff j₁ x = 0 := by
        by_contra hne; exact hj₁ (hL j₁ hne)
      have hz2 : Lcoeff j₂ x = 0 := by
        by_contra hne; exact hj₂ (hL j₂ hne)
      have hz3 : Lcoeff j x = 0 := by
        by_contra hne; exact hj (hL j hne)
      exact Lcoeff_at_most_two_zeros hx h21.symm h1.symm h2.symm hz1 hz2 hz3
    have hQ0 : (y j₁) ^ 2 + (y j₂) ^ 2 = 0 := by
      have h0 := hQ 0
      simp only [Qquad, Fin.val_zero, pow_zero, one_mul] at h0
      have hsum : (∑ j : Fin 6, (y j) ^ 2) = (y j₁) ^ 2 + (y j₂) ^ 2 := by
        rw [← Finset.sum_subset (s₁ := {j₁, j₂}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h21.symm]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hrest j hj.1 hj.2, zero_pow (by norm_num)]
      rw [hsum] at h0
      exact h0
    have hQ1 : (j₁ : ℂ) * (y j₁) ^ 2 + (j₂ : ℂ) * (y j₂) ^ 2 = 0 := by
      have h1 := hQ 1
      simp only [Qquad, Fin.val_one, pow_one] at h1
      have hsum : (∑ j : Fin 6, (j : ℂ) * (y j) ^ 2) =
          (j₁ : ℂ) * (y j₁) ^ 2 + (j₂ : ℂ) * (y j₂) ^ 2 := by
        rw [← Finset.sum_subset (s₁ := {j₁, j₂}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h21.symm]
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hrest j hj.1 hj.2, zero_pow (by norm_num), mul_zero]
      rw [hsum] at h1
      exact h1
    have hdiff : ((j₂ : ℂ) - (j₁ : ℂ)) * (y j₂) ^ 2 = 0 := by
      linear_combination hQ1 - (j₁ : ℂ) * hQ0
    have hc : (j₂ : ℂ) - (j₁ : ℂ) ≠ 0 := by
      intro h0
      exact h21 (Fin.ext (Nat.cast_injective (sub_eq_zero.mp h0)))
    have hsq : (y j₂) ^ 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left hc
    exact hj₂ (sq_eq_zero_iff.mp hsq)
  · push Not at hy2
    have h0 := hQ 0
    simp only [Qquad, Fin.val_zero, pow_zero, one_mul] at h0
    have hsum : (∑ j : Fin 6, (y j) ^ 2) = (y j₁) ^ 2 := by
      rw [Finset.sum_eq_single j₁]
      · intro j _ hne; rw [hy2 j hne, zero_pow (by norm_num)]
      · intro hm; exact (hm (Finset.mem_univ j₁)).elim
    rw [hsum] at h0
    exact hj₁ (sq_eq_zero_iff.mp h0)

def MSet : Set (CP 2 × CP 5) :=
  {p | ∀ x hx y hy, cpMk x hx = p.1 → cpMk y hy = p.2 → Fhyp x y = 0}

lemma mem_MSet_iff {x : Fin 3 → ℂ} {y : Fin 6 → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (cpMk x hx, cpMk y hy) ∈ MSet ↔ Fhyp x y = 0 := by
  constructor
  · intro h; exact h x hx y hy rfl rfl
  · intro h0 u hu v hv hxu hyv
    rcases (cpMk_eq_iff hu hx).mp hxu with ⟨cx, hcx⟩
    rcases (cpMk_eq_iff hv hy).mp hyv with ⟨cy, hcy⟩
    have hu_eq : u = ((cx⁻¹ : ℂˣ) : ℂ) • x := by
      rw [← hcx, smul_smul, Units.inv_mul, one_smul]
    have hv_eq : v = ((cy⁻¹ : ℂˣ) : ℂ) • y := by
      rw [← hcy, smul_smul, Units.inv_mul, one_smul]
    rw [hu_eq, hv_eq, Fhyp_smul, h0, mul_zero]

noncomputable def mHypPoly (a : Fin 3) : MvPolynomial (Fin 18) ℂ :=
  ∑ j : Fin 6,
    (MvPolynomial.X (segreIdx (0, j)) +
      MvPolynomial.C (j : ℂ) * MvPolynomial.X (segreIdx (1, j)) +
      MvPolynomial.C ((j : ℂ) ^ 2) * MvPolynomial.X (segreIdx (2, j))) *
      MvPolynomial.X (segreIdx (a, j))

noncomputable def mPolys : Finset (MvPolynomial (Fin 18) ℂ) :=
  segrePolys ∪ Finset.univ.image mHypPoly

lemma mPolys_homog : ∀ f ∈ mPolys, ∃ deg : ℕ, 0 < deg ∧ f.IsHomogeneous deg := by
  intro f hf
  rcases Finset.mem_union.mp hf with hs | hh
  · exact segrePolys_homog f hs
  · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
    refine ⟨2, by norm_num, ?_⟩
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun j _ => ?_
    have hL : (MvPolynomial.X (segreIdx (0, j)) +
        MvPolynomial.C (j : ℂ) * MvPolynomial.X (segreIdx (1, j)) +
        MvPolynomial.C ((j : ℂ) ^ 2) * MvPolynomial.X (segreIdx (2, j))).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_X ℂ _).add
        ((MvPolynomial.isHomogeneous_X ℂ _).C_mul _)).add
        ((MvPolynomial.isHomogeneous_X ℂ _).C_mul _)
    exact hL.mul (MvPolynomial.isHomogeneous_X ℂ _)

lemma eval_mHypPoly_segreVec (a : Fin 3) (x : Fin 3 → ℂ) (y : Fin 6 → ℂ) :
    MvPolynomial.eval (segreVec x y) (mHypPoly a) = x a * Fhyp x y := by
  simp only [mHypPoly, map_sum, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    segreVec, Equiv.symm_apply_apply, Fhyp, Lcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma isHomogeneous_eval_smul {N deg : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f.IsHomogeneous deg) (c : ℂ) (v : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (c • v) f = c ^ deg * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hwt : ∑ i : Fin (N + 1), d i = deg := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  have hprod : (∏ i : Fin (N + 1), (c • v) i ^ d i) = c ^ deg * ∏ i : Fin (N + 1), v i ^ d i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hwt]
  rw [hprod]
  ring

lemma MSet_eq_preimage_mPolys : MSet = segre ⁻¹' cpZeroLocus mPolys := by
  ext ⟨p₁, p₂⟩
  induction p₁ using Quotient.ind with | _ u =>
  induction p₂ using Quotient.ind with | _ v =>
  change (cpMk u.1 u.2, cpMk v.1 v.2) ∈ MSet ↔
    segre (cpMk u.1 u.2, cpMk v.1 v.2) ∈ cpZeroLocus mPolys
  rw [mem_MSet_iff u.2 v.2]
  constructor
  · intro hF f hf z hz hmk
    rcases Finset.mem_union.mp hf with hs | hh
    · have hmem : segre (cpMk u.1 u.2, cpMk v.1 v.2) ∈ cpZeroLocus segrePolys := by
        rw [← segre_range]; exact ⟨_, rfl⟩
      exact hmem f hs z hz hmk
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      rcases (cpMk_eq_iff hz (segreVec_ne_zero u.2 v.2)).mp hmk with ⟨c, hc⟩
      have hz_eq : z = ((c⁻¹ : ℂˣ) : ℂ) • segreVec u.1 v.1 := by
        rw [← hc, smul_smul, Units.inv_mul, one_smul]
      have hhom : (mHypPoly a).IsHomogeneous 2 := by
        refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 fun j _ => ?_
        exact (((MvPolynomial.isHomogeneous_X ℂ _).add
          ((MvPolynomial.isHomogeneous_X ℂ _).C_mul _)).add
          ((MvPolynomial.isHomogeneous_X ℂ _).C_mul _)).mul (MvPolynomial.isHomogeneous_X ℂ _)
      rw [hz_eq, isHomogeneous_eval_smul hhom, eval_mHypPoly_segreVec, hF, mul_zero, mul_zero]
  · intro hzero
    have hxa : ∃ a : Fin 3, u.1 a ≠ 0 := by by_contra h; push Not at h; exact u.2 (funext h)
    rcases hxa with ⟨a, ha⟩
    have hf : mHypPoly a ∈ mPolys :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    have hev := hzero (mHypPoly a) hf (segreVec u.1 v.1) (segreVec_ne_zero u.2 v.2) rfl
    rw [eval_mHypPoly_segreVec] at hev
    exact (mul_eq_zero.mp hev).resolve_left ha

lemma isClosed_cpZeroLocus {N : ℕ} (P : Finset (MvPolynomial (Fin (N + 1)) ℂ))
    (hP : ∀ f ∈ P, ∃ deg : ℕ, 0 < deg ∧ f.IsHomogeneous deg) :
    IsClosed (cpZeroLocus P) := by
  rw [← isOpen_compl_iff, isOpen_coinduced]
  change IsOpen (Quotient.mk (cpSetoid N) ⁻¹' (cpZeroLocus P)ᶜ)
  have hpre : Quotient.mk (cpSetoid N) ⁻¹' (cpZeroLocus P)ᶜ =
      ⋃ f ∈ P, {u : NonzeroVec N | MvPolynomial.eval u.1 f ≠ 0} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, cpZeroLocus]
    constructor
    · intro h
      push Not at h
      rcases h with ⟨f, hf, v, hv, hmk, hne⟩
      rcases (cpMk_eq_iff hv u.2).mp hmk with ⟨c, hc⟩
      rcases hP f hf with ⟨deg, _, hdeg⟩
      refine ⟨f, hf, ?_⟩
      intro hev0
      apply hne
      have hv_eq : v = ((c⁻¹ : ℂˣ) : ℂ) • u.1 := by
        rw [← hc, smul_smul, Units.inv_mul, one_smul]
      rw [hv_eq, isHomogeneous_eval_smul hdeg, hev0, mul_zero]
    · rintro ⟨f, hf, hne⟩ hzero
      exact hne (hzero f hf u.1 u.2 rfl)
  rw [hpre]
  refine isOpen_biUnion fun f _ => ?_
  have hcont : Continuous (fun u : NonzeroVec N => MvPolynomial.eval u.1 f) := by
    refine MvPolynomial.induction_on (motive := fun f =>
      Continuous (fun u : NonzeroVec N => MvPolynomial.eval u.1 f)) f
      (fun c => by simpa using continuous_const)
      (fun p q hp hq => by
        have h : (fun u : NonzeroVec N => MvPolynomial.eval u.1 (p + q)) =
            fun u => MvPolynomial.eval u.1 p + MvPolynomial.eval u.1 q := by
          ext u; exact map_add _ _ _
        rw [h]; exact hp.add hq)
      (fun p i hp => by
        have h : (fun u : NonzeroVec N => MvPolynomial.eval u.1 (p * MvPolynomial.X i)) =
            fun u => MvPolynomial.eval u.1 p * u.1 i := by
          ext u; simp [map_mul]
        rw [h]; exact hp.mul ((continuous_apply i).comp continuous_subtype_val))
  exact isOpen_ne.preimage hcont

lemma isClosed_MSet : IsClosed MSet := by
  rw [MSet_eq_preimage_mPolys]
  have hcont : Continuous segre :=
    letI := cpProdChartedSpace; letI := cpChartedSpace 17; segre_holo.continuous
  exact (isClosed_cpZeroLocus mPolys mPolys_homog).preimage hcont

abbrev MCarrier := {p : CP 2 × CP 5 // p ∈ MSet}

instance : CompactSpace MCarrier :=
  isCompact_iff_compactSpace.mp isClosed_MSet.isCompact

lemma isPreconnected_of_closed_surj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace Y] {f : X → Y} (hf : Continuous f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f) (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) :
    IsPreconnected (Set.univ : Set X) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro A B hA hB hcov hdisj
  have hAB : ∀ x : X, x ∈ A ∨ x ∈ B := fun x => hcov (Set.mem_univ x)
  have hfib_split : ∀ y : Y, f ⁻¹' {y} ⊆ A ∨ f ⁻¹' {y} ⊆ B := by
    intro y
    exact isPreconnected_iff_subset_of_disjoint_closed.mp (hfib y) A B hA hB
      (fun x _ => hAB x)
      (Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨Set.mem_univ x, hx.2⟩)
  have hdisj_img : (Set.univ : Set Y) ∩ (f '' A ∩ f '' B) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_image, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro ⟨x₁, hx₁A, rfl⟩ ⟨x₂, hx₂B, heq⟩
    rcases hfib_split (f x₁) with hsubA | hsubB
    · have hx₂A : x₂ ∈ A := hsubA (by simp [heq])
      have : x₂ ∈ (Set.univ : Set X) ∩ (A ∩ B) := ⟨trivial, hx₂A, hx₂B⟩
      rw [hdisj] at this; exact this
    · have hx₁B : x₁ ∈ B := hsubB (by simp)
      have : x₁ ∈ (Set.univ : Set X) ∩ (A ∩ B) := ⟨trivial, hx₁A, hx₁B⟩
      rw [hdisj] at this; exact this
  have hcov_img : (Set.univ : Set Y) ⊆ f '' A ∪ f '' B := by
    intro y _
    rcases hsurj y with ⟨x, rfl⟩
    rcases hAB x with hxA | hxB
    · exact Or.inl ⟨x, hxA, rfl⟩
    · exact Or.inr ⟨x, hxB, rfl⟩
  have hy := isPreconnected_iff_subset_of_disjoint_closed.mp
    (PreconnectedSpace.isPreconnected_univ (α := Y)) (f '' A) (f '' B)
    (hclosed A hA) (hclosed B hB) hcov_img hdisj_img
  rcases hy with hyA | hyB
  · left
    intro x _
    have hfx : f x ∈ f '' A := hyA (Set.mem_univ _)
    rcases hfx with ⟨x', hx'A, heq⟩
    rcases hfib_split (f x) with hsubA | hsubB
    · exact hsubA rfl
    · have : x' ∈ (Set.univ : Set X) ∩ (A ∩ B) := ⟨trivial, hx'A, hsubB heq⟩
      rw [hdisj] at this; exact this.elim
  · right
    intro x _
    have hfx : f x ∈ f '' B := hyB (Set.mem_univ _)
    rcases hfx with ⟨x', hx'B, heq⟩
    rcases hfib_split (f x) with hsubA | hsubB
    · have : x' ∈ (Set.univ : Set X) ∩ (A ∩ B) := ⟨trivial, hsubA heq, hx'B⟩
      rw [hdisj] at this; exact this.elim
    · exact hsubB rfl

instance connectedSpace_MCarrier : ConnectedSpace MCarrier := by
  let π₂ : MCarrier → CP 5 := fun p => p.1.2
  have hcont : Continuous π₂ := continuous_snd.comp continuous_subtype_val
  have hclosed : IsClosedMap π₂ := hcont.isClosedMap
  have hfib_info : ∀ q : CP 5, (π₂ ⁻¹' {q}).Nonempty ∧ IsPreconnected (π₂ ⁻¹' {q}) := by
    intro q
    induction q using Quotient.ind with | _ v =>
    by_cases hQ : ∀ k : Fin 3, Qquad k v.1 = 0
    · let g : CP 2 → MCarrier := fun p₁ =>
        ⟨(p₁, cpMk v.1 v.2), by
          induction p₁ using Quotient.ind with | _ u =>
          change (cpMk u.1 u.2, cpMk v.1 v.2) ∈ MSet
          rw [mem_MSet_iff u.2 v.2, Fhyp_eq_sum_Q]
          simp [hQ]⟩
      have hg_cont : Continuous g :=
        (continuous_id.prodMk continuous_const).subtype_mk _
      have hrange : Set.range g = π₂ ⁻¹' {cpMk v.1 v.2} := by
        ext p
        constructor
        · rintro ⟨p₁, rfl⟩; rfl
        · intro hp; exact ⟨p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩
      change (π₂ ⁻¹' {cpMk v.1 v.2}).Nonempty ∧ IsPreconnected (π₂ ⁻¹' {cpMk v.1 v.2})
      rw [← hrange]
      refine ⟨⟨g (cpMk (fun _ => 1) fun h => one_ne_zero (congrFun h 0)), ⟨_, rfl⟩⟩, ?_⟩
      rw [← Set.image_univ]
      exact isPreconnected_univ.image g hg_cont.continuousOn
    · push Not at hQ
      rcases hQ with ⟨k₀, hk₀⟩
      let liftVec : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun u =>
        k₀.insertNth (α := fun _ => ℂ)
          (-(u 0 * Qquad (k₀.succAbove 0) v.1 + u 1 * Qquad (k₀.succAbove 1) v.1) / Qquad k₀ v.1) u
      have hlift_ne : ∀ u : Fin 2 → ℂ, u ≠ 0 → liftVec u ≠ 0 := by
        intro u hu h0
        apply hu
        ext i
        have := congrFun h0 (k₀.succAbove i)
        simpa [liftVec, Fin.insertNth_apply_succAbove] using this
      have hlift_smul : ∀ (c : ℂ) (u : Fin 2 → ℂ), liftVec (c • u) = c • liftVec u := by
        intro c u
        ext j
        by_cases hjk : j = k₀
        · subst hjk
          simp only [liftVec, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul]
          ring
        · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
          simp [liftVec, Fin.insertNth_apply_succAbove]
      have hlift_F : ∀ u : Fin 2 → ℂ, Fhyp (liftVec u) v.1 = 0 := by
        intro u
        rw [Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ k₀]
        simp only [liftVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Fin.sum_univ_two]
        field_simp [hk₀]
        ring
      let g : CP 1 → MCarrier := fun r =>
        Quotient.liftOn r
          (fun u => ⟨(cpMk (liftVec u.1) (hlift_ne u.1 u.2), cpMk v.1 v.2),
            (mem_MSet_iff _ v.2).mpr (hlift_F u.1)⟩)
          (fun u₁ u₂ ⟨c, hc⟩ => by
            apply Subtype.ext
            refine Prod.ext ?_ rfl
            rw [cpMk_eq_iff]
            exact ⟨c, by rw [← hc, hlift_smul]⟩)
      have hg_cont : Continuous g := by
        refine continuous_quot_lift _ ?_
        have hvec : Continuous (fun u : NonzeroVec 1 =>
            (⟨liftVec u.1, hlift_ne u.1 u.2⟩ : NonzeroVec 2)) := by
          refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
          by_cases hjk : j = k₀
          · subst hjk
            simp only [liftVec, Fin.insertNth_apply_same]
            exact (((((continuous_apply 0).comp continuous_subtype_val).mul continuous_const).add
              (((continuous_apply 1).comp continuous_subtype_val).mul
                continuous_const)).neg).div_const _
          · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
            change Continuous (fun u : NonzeroVec 1 =>
              k₀.insertNth (α := fun _ => ℂ) _ u.1 (k₀.succAbove i))
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply i).comp continuous_subtype_val
        exact ((continuous_quotient_mk'.comp hvec).prodMk continuous_const).subtype_mk _
      have hrange : Set.range g = π₂ ⁻¹' {cpMk v.1 v.2} := by
        ext p
        constructor
        · rintro ⟨r, rfl⟩
          induction r using Quotient.ind with | _ u => rfl
        · intro hp
          rcases p with ⟨⟨p₁, p₂⟩, hpM⟩
          change p₂ = cpMk v.1 v.2 at hp
          subst hp
          induction p₁ using Quotient.ind with | _ x =>
          have hFx : Fhyp x.1 v.1 = 0 := (mem_MSet_iff x.2 v.2).mp hpM
          let u : Fin 2 → ℂ := fun i => x.1 (k₀.succAbove i)
          have hu : u ≠ 0 := by
            intro hu0
            have hsum := hFx
            rw [Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ k₀, Fin.sum_univ_two] at hsum
            have hx0 : x.1 (k₀.succAbove 0) = 0 := congrFun hu0 0
            have hx1 : x.1 (k₀.succAbove 1) = 0 := congrFun hu0 1
            rw [hx0, hx1, zero_mul, zero_mul, add_zero, add_zero] at hsum
            have hxk : x.1 k₀ = 0 := (mul_eq_zero.mp hsum).resolve_right hk₀
            apply x.2
            ext j
            by_cases hjk : j = k₀
            · subst hjk; exact hxk
            · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
              exact congrFun hu0 i
          refine ⟨cpMk u hu, ?_⟩
          apply Subtype.ext
          refine Prod.ext ?_ rfl
          change cpMk (liftVec u) _ = cpMk x.1 x.2
          congr 1
          ext j
          by_cases hjk : j = k₀
          · rw [hjk]
            simp only [liftVec, Fin.insertNth_apply_same, u]
            rw [Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ k₀, Fin.sum_univ_two] at hFx
            field_simp [hk₀]
            linear_combination -hFx
          · rcases Fin.exists_succAbove_eq hjk with ⟨i, rfl⟩
            simp [liftVec, Fin.insertNth_apply_succAbove, u]
      change (π₂ ⁻¹' {cpMk v.1 v.2}).Nonempty ∧ IsPreconnected (π₂ ⁻¹' {cpMk v.1 v.2})
      rw [← hrange]
      refine ⟨⟨g (cpMk (fun _ => 1) fun h => one_ne_zero (congrFun h 0)), ⟨_, rfl⟩⟩, ?_⟩
      rw [← Set.image_univ]
      exact isPreconnected_univ.image g hg_cont.continuousOn
  have hsurj : Function.Surjective π₂ := fun q =>
    let ⟨p, hp⟩ := (hfib_info q).1; ⟨p, hp⟩
  have hne : Nonempty MCarrier :=
    let ⟨p, _⟩ := (hfib_info (cpMk (fun _ => 1) fun h => one_ne_zero (congrFun h 0))).1; ⟨p⟩
  exact { isPreconnected_univ := isPreconnected_of_closed_surj hcont hclosed hsurj
            (fun q => (hfib_info q).2),
          toNonempty := hne }

/-! ### Unified coordinate-graph holomorphic charts on `MCarrier` -/

def dropCoord (m : Fin 7) (w : Coordinates 7) : Coordinates 6 :=
  fun i => w (m.succAbove i)

lemma contDiff_dropCoord (m : Fin 7) : ContDiff ℂ ω (dropCoord m) :=
  contDiff_pi.mpr fun i => contDiff_apply ℂ ℂ (m.succAbove i)

lemma dropCoord_insertNth (m : Fin 7) (z : ℂ) (t : Coordinates 6) :
    dropCoord m (m.insertNth (α := fun _ => ℂ) z t) = t := by
  ext i
  simp [dropCoord, Fin.insertNth_apply_succAbove]

lemma insertNth_dropCoord (m : Fin 7) (w : Coordinates 7) :
    m.insertNth (α := fun _ => ℂ) (w m) (dropCoord m w) = w := by
  ext j
  by_cases h : j = m
  · subst h; simp [Fin.insertNth_apply_same]
  · rcases Fin.exists_succAbove_eq h with ⟨i, rfl⟩
    simp [dropCoord, Fin.insertNth_apply_succAbove]

lemma contDiffOn_insertNth_graph (m : Fin 7) {g : Coordinates 6 → ℂ} {W : Set (Coordinates 6)}
    (hg : ContDiffOn ℂ ω g W) :
    ContDiffOn ℂ ω (fun t => m.insertNth (α := fun _ => ℂ) (g t) t) W := by
  refine contDiffOn_pi.mpr fun j => ?_
  by_cases h : j = m
  · subst h; simpa [Fin.insertNth_apply_same] using hg
  · rcases Fin.exists_succAbove_eq h with ⟨i, rfl⟩
    simpa [Fin.insertNth_apply_succAbove] using (contDiff_apply ℂ ℂ i).contDiffOn

structure GraphChartData where
  a : Fin 3
  b : Fin 6
  m : Fin 7
  W : Set (Coordinates 6)
  hW : IsOpen W
  g : Coordinates 6 → ℂ
  hg : ContDiffOn ℂ ω g W
  S : Set MCarrier
  hS : IsOpen S
  hS_sub : ∀ p ∈ S, p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b
  hS_graph : ∀ p ∈ S,
    dropCoord m (cpProdChart a b p.1) ∈ W ∧
      cpProdChart a b p.1 m = g (dropCoord m (cpProdChart a b p.1))
  hW_mem : ∀ t ∈ W,
    (cpProdChart a b).symm (m.insertNth (α := fun _ => ℂ) (g t) t) ∈ MSet
  hW_S : ∀ t (ht : t ∈ W),
    (⟨(cpProdChart a b).symm (m.insertNth (α := fun _ => ℂ) (g t) t), hW_mem t ht⟩ : MCarrier) ∈ S

open Classical in
noncomputable def GraphChartData.toChart (D : GraphChartData) :
    OpenPartialHomeomorph MCarrier (Coordinates 6) where
  toFun p := dropCoord D.m (cpProdChart D.a D.b p.1)
  invFun t :=
    if ht : t ∈ D.W then
      ⟨(cpProdChart D.a D.b).symm (D.m.insertNth (α := fun _ => ℂ) (D.g t) t), D.hW_mem t ht⟩
    else Classical.choice connectedSpace_MCarrier.toNonempty
  source := D.S
  target := D.W
  map_source' p hp := (D.hS_graph p hp).1
  map_target' t ht := by simp only [dif_pos ht]; exact D.hW_S t ht
  left_inv' p hp := by
    have hgr := D.hS_graph p hp
    apply Subtype.ext
    simp only [dif_pos hgr.1]
    rw [← hgr.2, insertNth_dropCoord, (cpProdChart D.a D.b).left_inv (D.hS_sub p hp)]
  right_inv' t ht := by
    simp only [dif_pos ht]
    rw [(cpProdChart D.a D.b).right_inv (Set.mem_univ _), dropCoord_insertNth]
  open_source := D.hS
  open_target := D.hW
  continuousOn_toFun :=
    (contDiff_dropCoord D.m).continuous.comp_continuousOn
      ((cpProdChart D.a D.b).continuousOn.comp continuous_subtype_val.continuousOn D.hS_sub)
  continuousOn_invFun := by
    have hcont_val : ContinuousOn
        (fun t => (cpProdChart D.a D.b).symm (D.m.insertNth (α := fun _ => ℂ) (D.g t) t)) D.W :=
      (cpProdChart D.a D.b).symm.continuousOn.comp
        (contDiffOn_insertNth_graph D.m D.hg).continuousOn (fun _ _ => Set.mem_univ _)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hfun : (fun t : D.W =>
        (if ht : t.1 ∈ D.W then
          (⟨(cpProdChart D.a D.b).symm (D.m.insertNth (α := fun _ => ℂ) (D.g t.1) t.1),
            D.hW_mem t.1 ht⟩ : MCarrier)
        else Classical.choice connectedSpace_MCarrier.toNonempty).1) =
        D.W.restrict (fun t =>
          (cpProdChart D.a D.b).symm (D.m.insertNth (α := fun _ => ℂ) (D.g t) t)) := by
      funext t
      simp only [dif_pos t.2]
      rfl
    change Continuous (fun t : D.W =>
      (if ht : t.1 ∈ D.W then
        (⟨(cpProdChart D.a D.b).symm (D.m.insertNth (α := fun _ => ℂ) (D.g t.1) t.1),
          D.hW_mem t.1 ht⟩ : MCarrier)
      else Classical.choice connectedSpace_MCarrier.toNonempty).1)
    rw [hfun]
    exact continuousOn_iff_continuous_domRestrict.mp hcont_val

lemma contDiffOn_graphChart_trans (D₁ D₂ : GraphChartData) :
    ContDiffOn ℂ ω (D₂.toChart ∘ D₁.toChart.symm) (D₁.toChart.symm.trans D₂.toChart).source := by
  classical
  have heq : Set.EqOn (D₂.toChart ∘ D₁.toChart.symm)
      (fun t => dropCoord D₂.m
        ((cpProdChart D₂.a D₂.b ∘ (cpProdChart D₁.a D₁.b).symm)
          (D₁.m.insertNth (α := fun _ => ℂ) (D₁.g t) t)))
      (D₁.toChart.symm.trans D₂.toChart).source := by
    intro t ht
    have htW : t ∈ D₁.W := ht.1
    change dropCoord D₂.m (cpProdChart D₂.a D₂.b (D₁.toChart.symm t).1) = _
    simp [GraphChartData.toChart, dif_pos htW]
  refine ((contDiff_dropCoord D₂.m).comp_contDiffOn
    ((contDiffOn_cpProdChart_trans D₂.a D₁.a D₂.b D₁.b).comp
      ((contDiffOn_insertNth_graph D₁.m D₁.hg).mono Set.inter_subset_left)
        fun t ht => ?_)).congr heq
  have htW : t ∈ D₁.W := ht.1
  have htS₂ : D₁.toChart.symm t ∈ D₂.S := ht.2
  have hval : (D₁.toChart.symm t).1 =
      (cpProdChart D₁.a D₁.b).symm (D₁.m.insertNth (α := fun _ => ℂ) (D₁.g t) t) := by
    simp [GraphChartData.toChart, dif_pos htW]
  refine ⟨Set.mem_univ _, ?_⟩
  change (cpProdChart D₁.a D₁.b).symm (D₁.m.insertNth (α := fun _ => ℂ) (D₁.g t) t) ∈
    cpOpen 2 D₂.a ×ˢ cpOpen 5 D₂.b
  rw [← hval]
  exact D₂.hS_sub _ htS₂

/-! ### Explicit Type A (linear) and Type B (quadratic square-root) charts on `MCarrier` -/

def affX (a : Fin 3) (w : Coordinates 7) : Fin 3 → ℂ :=
  a.insertNth (α := fun _ => ℂ) 1 (splitCoord w).1

def affY (b : Fin 6) (w : Coordinates 7) : Fin 6 → ℂ :=
  b.insertNth (α := fun _ => ℂ) 1 (splitCoord w).2

lemma contDiff_affX (a : Fin 3) (i : Fin 3) : ContDiff ℂ ω (fun w => affX a w i) :=
  (contDiff_insertNth_apply a i).comp (contDiff_fst.comp contDiff_splitCoord)

lemma contDiff_affY (b : Fin 6) (j : Fin 6) : ContDiff ℂ ω (fun w => affY b w j) :=
  (contDiff_insertNth_apply b j).comp (contDiff_snd.comp contDiff_splitCoord)

lemma contDiff_Fhyp_aff (a : Fin 3) (b : Fin 6) :
    ContDiff ℂ ω (fun w : Coordinates 7 => Fhyp (affX a w) (affY b w)) := by
  unfold Fhyp Lcoeff
  refine ContDiff.sum fun j _ => ?_
  exact (((contDiff_affX a 0).add (contDiff_const.mul (contDiff_affX a 1))).add
    (contDiff_const.mul (contDiff_affX a 2))).mul ((contDiff_affY b j).pow 2)

lemma contDiff_Qquad_aff (b : Fin 6) (k : Fin 3) :
    ContDiff ℂ ω (fun w : Coordinates 7 => Qquad k (affY b w)) := by
  unfold Qquad
  refine ContDiff.sum fun j _ => ?_
  exact contDiff_const.mul ((contDiff_affY b j).pow 2)

lemma contDiff_Lcoeff_aff (a : Fin 3) (c : Fin 6) :
    ContDiff ℂ ω (fun w : Coordinates 7 => Lcoeff c (affX a w)) := by
  unfold Lcoeff
  exact ((contDiff_affX a 0).add (contDiff_const.mul (contDiff_affX a 1))).add
    (contDiff_const.mul (contDiff_affX a 2))

lemma cpProdChart_symm_mem_MSet_iff (a : Fin 3) (b : Fin 6) (w : Coordinates 7) :
    (cpProdChart a b).symm w ∈ MSet ↔ Fhyp (affX a w) (affY b w) = 0 :=
  mem_MSet_iff _ _

lemma Fhyp_aff_linear_in_x (a k : Fin 3) (b : Fin 6) (i₀ : Fin 2) (hi₀ : a.succAbove i₀ = k)
    (t : Coordinates 6) (z : ℂ) :
    Fhyp (affX a ((Fin.castAdd 5 i₀).insertNth (α := fun _ => ℂ) z t))
      (affY b ((Fin.castAdd 5 i₀).insertNth (α := fun _ => ℂ) z t)) =
      z * Qquad k (affY b ((Fin.castAdd 5 i₀).insertNth (α := fun _ => ℂ) 0 t)) +
        Fhyp (affX a ((Fin.castAdd 5 i₀).insertNth (α := fun _ => ℂ) 0 t))
          (affY b ((Fin.castAdd 5 i₀).insertNth (α := fun _ => ℂ) 0 t)) := by
  let m : Fin 7 := Fin.castAdd 5 i₀
  change Fhyp (affX a (m.insertNth (α := fun _ => ℂ) z t))
      (affY b (m.insertNth (α := fun _ => ℂ) z t)) =
    z * Qquad k (affY b (m.insertNth (α := fun _ => ℂ) 0 t)) +
      Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 t))
        (affY b (m.insertNth (α := fun _ => ℂ) 0 t))
  have hy_eq : affY b (m.insertNth (α := fun _ => ℂ) z t) =
      affY b (m.insertNth (α := fun _ => ℂ) 0 t) := by
    ext j
    simp only [affY, splitCoord]
    congr 1
    ext r
    have hne : Fin.natAdd 2 r ≠ m := fun h => by
      have := congrArg Fin.val h; simp [m] at this; omega
    rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
    rw [← hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [hy_eq, Fhyp_eq_sum_Q, Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ k, Fin.sum_univ_succAbove _ k]
  have hxk_z : affX a (m.insertNth (α := fun _ => ℂ) z t) k = z := by
    rw [← hi₀, affX, Fin.insertNth_apply_succAbove]
    simp [splitCoord, m, Fin.insertNth_apply_same]
  have hxk_0 : affX a (m.insertNth (α := fun _ => ℂ) 0 t) k = 0 := by
    rw [← hi₀, affX, Fin.insertNth_apply_succAbove]
    simp [splitCoord, m, Fin.insertNth_apply_same]
  have hx_other : ∀ r : Fin 2, affX a (m.insertNth (α := fun _ => ℂ) z t) (k.succAbove r) =
      affX a (m.insertNth (α := fun _ => ℂ) 0 t) (k.succAbove r) := by
    intro r
    have hne_k : k.succAbove r ≠ k := Fin.succAbove_ne k r
    by_cases hja : k.succAbove r = a
    · rw [hja]; simp [affX, Fin.insertNth_apply_same]
    · rcases Fin.exists_succAbove_eq hja with ⟨i, hi⟩
      rw [← hi, affX, Fin.insertNth_apply_succAbove, affX, Fin.insertNth_apply_succAbove]
      have him : Fin.castAdd 5 i ≠ m := by
        intro h
        have hi_eq : i = i₀ := by have := congrArg Fin.val h; simp [m] at this; exact Fin.ext this
        exact hne_k (hi.symm.trans (hi_eq ▸ hi₀))
      rcases Fin.exists_succAbove_eq him with ⟨s, hs⟩
      simp [splitCoord, ← hs, Fin.insertNth_apply_succAbove]
  rw [hxk_z, hxk_0, zero_mul, zero_add]
  simp_rw [hx_other]

noncomputable def typeAData (a k : Fin 3) (hak : a ≠ k) (b : Fin 6) : GraphChartData := by
  let i₀ := Classical.choose (Fin.exists_succAbove_eq hak.symm)
  have hi₀ : a.succAbove i₀ = k := Classical.choose_spec (Fin.exists_succAbove_eq hak.symm)
  let m : Fin 7 := Fin.castAdd 5 i₀
  let ins0 : Coordinates 6 → Coordinates 7 := fun t => m.insertNth (α := fun _ => ℂ) 0 t
  have hins0 : ContDiff ℂ ω ins0 := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases h : j = m
    · subst h; simpa [ins0, Fin.insertNth_apply_same] using contDiff_const
    · rcases Fin.exists_succAbove_eq h with ⟨s, rfl⟩
      simpa [ins0, Fin.insertNth_apply_succAbove] using contDiff_apply ℂ ℂ s
  let QA : Coordinates 6 → ℂ := fun t => Qquad k (affY b (ins0 t))
  let RA : Coordinates 6 → ℂ := fun t => Fhyp (affX a (ins0 t)) (affY b (ins0 t))
  have hQA : ContDiff ℂ ω QA := (contDiff_Qquad_aff b k).comp hins0
  have hRA : ContDiff ℂ ω RA := (contDiff_Fhyp_aff a b).comp hins0
  let W : Set (Coordinates 6) := {t | QA t ≠ 0}
  let g : Coordinates 6 → ℂ := fun t => -RA t / QA t
  let S : Set MCarrier :=
    {p | p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b ∧ QA (dropCoord m (cpProdChart a b p.1)) ≠ 0}
  refine
    { a := a, b := b, m := m, W := W,
      hW := isOpen_ne.preimage hQA.continuous,
      g := g,
      hg := hRA.neg.contDiffOn.div hQA.contDiffOn fun _ ht => ht,
      S := S,
      hS := by
        have hopenV : IsOpen (Subtype.val ⁻¹' (cpOpen 2 a ×ˢ cpOpen 5 b) : Set MCarrier) :=
          ((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).preimage continuous_subtype_val
        have hcont : ContinuousOn (fun p : MCarrier => QA (dropCoord m (cpProdChart a b p.1)))
            (Subtype.val ⁻¹' (cpOpen 2 a ×ˢ cpOpen 5 b)) :=
          (hQA.continuous.comp (contDiff_dropCoord m).continuous).comp_continuousOn
            ((cpProdChart a b).continuousOn.comp continuous_subtype_val.continuousOn
              (fun _ hp => hp))
        exact hcont.isOpen_inter_preimage hopenV isOpen_ne,
      hS_sub := fun _ hp => hp.1,
      hS_graph := fun p hp => ⟨hp.2, by
        have hF : Fhyp (affX a (cpProdChart a b p.1)) (affY b (cpProdChart a b p.1)) = 0 := by
          rw [← cpProdChart_symm_mem_MSet_iff, (cpProdChart a b).left_inv hp.1]
          exact p.2
        have hlin := Fhyp_aff_linear_in_x a k b i₀ hi₀
          (dropCoord m (cpProdChart a b p.1)) (cpProdChart a b p.1 m)
        rw [insertNth_dropCoord] at hlin
        rw [hF] at hlin
        have hq : QA (dropCoord m (cpProdChart a b p.1)) ≠ 0 := hp.2
        change cpProdChart a b p.1 m = -RA (dropCoord m (cpProdChart a b p.1)) /
          QA (dropCoord m (cpProdChart a b p.1))
        field_simp [hq]
        linear_combination -hlin⟩,
      hW_mem := fun t ht => by
        rw [cpProdChart_symm_mem_MSet_iff, Fhyp_aff_linear_in_x a k b i₀ hi₀ t (g t)]
        have hq : QA t ≠ 0 := ht
        change (-RA t / QA t) * QA t + RA t = 0
        field_simp [hq]
        ring,
      hW_S := fun t ht => by
        refine ⟨⟨cpAffine_mem_cpOpen 2 a _, cpAffine_mem_cpOpen 5 b _⟩, ?_⟩
        change QA (dropCoord m (cpProdChart a b ((cpProdChart a b).symm
          (m.insertNth (α := fun _ => ℂ) (g t) t)))) ≠ 0
        rw [(cpProdChart a b).right_inv (Set.mem_univ _), dropCoord_insertNth]
        exact ht }

lemma Fhyp_aff_quad_in_y (a : Fin 3) (b c : Fin 6) (j₀ : Fin 5) (hj₀ : b.succAbove j₀ = c)
    (t : Coordinates 6) (z : ℂ) :
    Fhyp (affX a ((Fin.natAdd 2 j₀).insertNth (α := fun _ => ℂ) z t))
      (affY b ((Fin.natAdd 2 j₀).insertNth (α := fun _ => ℂ) z t)) =
      Lcoeff c (affX a ((Fin.natAdd 2 j₀).insertNth (α := fun _ => ℂ) 0 t)) * z ^ 2 +
        Fhyp (affX a ((Fin.natAdd 2 j₀).insertNth (α := fun _ => ℂ) 0 t))
          (affY b ((Fin.natAdd 2 j₀).insertNth (α := fun _ => ℂ) 0 t)) := by
  let m : Fin 7 := Fin.natAdd 2 j₀
  change Fhyp (affX a (m.insertNth (α := fun _ => ℂ) z t))
      (affY b (m.insertNth (α := fun _ => ℂ) z t)) =
    Lcoeff c (affX a (m.insertNth (α := fun _ => ℂ) 0 t)) * z ^ 2 +
      Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 t))
        (affY b (m.insertNth (α := fun _ => ℂ) 0 t))
  have hx_eq : affX a (m.insertNth (α := fun _ => ℂ) z t) =
      affX a (m.insertNth (α := fun _ => ℂ) 0 t) := by
    ext i
    simp only [affX, splitCoord]
    congr 1
    ext r
    have hne : Fin.castAdd 5 r ≠ m := fun h => by
      have := congrArg Fin.val h; simp [m] at this; omega
    rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
    rw [← hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  rw [hx_eq, Fhyp, Fhyp, Fin.sum_univ_succAbove _ c, Fin.sum_univ_succAbove _ c]
  have hyc_z : affY b (m.insertNth (α := fun _ => ℂ) z t) c = z := by
    rw [← hj₀, affY, Fin.insertNth_apply_succAbove]
    simp [splitCoord, m, Fin.insertNth_apply_same]
  have hyc_0 : affY b (m.insertNth (α := fun _ => ℂ) 0 t) c = 0 := by
    rw [← hj₀, affY, Fin.insertNth_apply_succAbove]
    simp [splitCoord, m, Fin.insertNth_apply_same]
  have hy_other : ∀ r : Fin 5, affY b (m.insertNth (α := fun _ => ℂ) z t) (c.succAbove r) =
      affY b (m.insertNth (α := fun _ => ℂ) 0 t) (c.succAbove r) := by
    intro r
    have hne_c : c.succAbove r ≠ c := Fin.succAbove_ne c r
    by_cases hjb : c.succAbove r = b
    · rw [hjb]; simp [affY, Fin.insertNth_apply_same]
    · rcases Fin.exists_succAbove_eq hjb with ⟨j, hj⟩
      rw [← hj, affY, Fin.insertNth_apply_succAbove, affY, Fin.insertNth_apply_succAbove]
      have hjm : Fin.natAdd 2 j ≠ m := by
        intro h
        have hj_eq : j = j₀ := by have := congrArg Fin.val h; simp [m] at this; exact Fin.ext this
        exact hne_c (hj.symm.trans (hj_eq ▸ hj₀))
      rcases Fin.exists_succAbove_eq hjm with ⟨s, hs⟩
      simp [splitCoord, ← hs, Fin.insertNth_apply_succAbove]
  rw [hyc_z, hyc_0, zero_pow (by norm_num), mul_zero, zero_add]
  simp_rw [hy_other]

lemma complex_sqrt_ball {w : ℂ} (hw : ‖w - 1‖ < 1 / 3) :
    0 < (w ^ 2).re ∧ Complex.exp (Complex.log (w ^ 2) / 2) = w := by
  have hnorm_sq : ‖w ^ 2 - 1‖ < 1 := by
    have hfac : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
    have hw1 : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
      have : w + 1 = (w - 1) + 2 := by ring
      rw [this]
      calc ‖(w - 1) + 2‖ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = ‖w - 1‖ + 2 := by norm_num
    rw [hfac, norm_mul]
    have h0 : 0 ≤ ‖w - 1‖ := norm_nonneg _
    nlinarith
  have hre_sq : 0 < (w ^ 2).re := by
    have hle : |(w ^ 2 - 1).re| ≤ ‖w ^ 2 - 1‖ := Complex.abs_re_le_norm _
    have h1 : (w ^ 2 - 1).re = (w ^ 2).re - 1 := by simp
    rw [h1] at hle
    have := (abs_lt.mp (lt_of_le_of_lt hle hnorm_sq)).1
    linarith
  have hre_w : 0 < w.re := by
    have hle : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
    have h1 : (w - 1).re = w.re - 1 := by simp
    rw [h1] at hle
    have := (abs_lt.mp (lt_of_le_of_lt hle hw)).1
    linarith
  have hne_sq : w ^ 2 ≠ 0 := by intro h0; rw [h0] at hre_sq; simp at hre_sq
  let u := Complex.exp (Complex.log (w ^ 2) / 2)
  have hu_sq : u ^ 2 = w ^ 2 := by
    rw [sq]
    simp only [u, ← Complex.exp_add]
    have hadd : Complex.log (w ^ 2) / 2 + Complex.log (w ^ 2) / 2 = Complex.log (w ^ 2) := by ring
    rw [hadd, Complex.exp_log hne_sq]
  have hu_re : 0 < u.re := by
    simp only [u, Complex.exp_re, Complex.div_ofNat_im, Complex.log_im]
    refine mul_pos (Real.exp_pos _) ?_
    have hlt_pi : Complex.arg (w ^ 2) < Real.pi := by
      refine lt_of_le_of_ne (Complex.arg_le_pi _) ?_
      intro hpi
      have := (Complex.arg_eq_pi_iff.mp hpi).1
      linarith
    have hgt_neg_pi : -Real.pi < Complex.arg (w ^ 2) := Complex.neg_pi_lt_arg _
    have hhalf : Complex.arg (w ^ 2) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith
    exact Real.cos_pos_of_mem_Ioo hhalf
  have hpm : u = w ∨ u = -w := sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq
  rcases hpm with h | h
  · exact ⟨hre_sq, h⟩
  · exfalso
    rw [h] at hu_re
    simp only [Complex.neg_re] at hu_re
    linarith

noncomputable def typeBData (a : Fin 3) (b c : Fin 6) (hbc : b ≠ c) (u₀ : ℂ) (hu₀ : u₀ ≠ 0) :
    GraphChartData := by
  let j₀ := Classical.choose (Fin.exists_succAbove_eq hbc.symm)
  have hj₀ : b.succAbove j₀ = c := Classical.choose_spec (Fin.exists_succAbove_eq hbc.symm)
  let m : Fin 7 := Fin.natAdd 2 j₀
  let ins0 : Coordinates 6 → Coordinates 7 := fun t => m.insertNth (α := fun _ => ℂ) 0 t
  have hins0 : ContDiff ℂ ω ins0 := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases h : j = m
    · subst h; simpa [ins0, Fin.insertNth_apply_same] using contDiff_const
    · rcases Fin.exists_succAbove_eq h with ⟨s, rfl⟩
      simpa [ins0, Fin.insertNth_apply_succAbove] using contDiff_apply ℂ ℂ s
  let LB : Coordinates 6 → ℂ := fun t => Lcoeff c (affX a (ins0 t))
  let RB : Coordinates 6 → ℂ := fun t => Fhyp (affX a (ins0 t)) (affY b (ins0 t))
  have hLB : ContDiff ℂ ω LB := (contDiff_Lcoeff_aff a c).comp hins0
  have hRB : ContDiff ℂ ω RB := (contDiff_Fhyp_aff a b).comp hins0
  let qB : Coordinates 6 → ℂ := fun t => -RB t / (LB t * u₀ ^ 2)
  let W0 : Set (Coordinates 6) := {t | LB t ≠ 0 ∧ 0 < (qB t).re}
  have hqB_cd : ContDiffOn ℂ ω qB {t | LB t ≠ 0} :=
    hRB.neg.contDiffOn.div (hLB.mul contDiff_const).contDiffOn
      (fun _ ht => mul_ne_zero ht (pow_ne_zero 2 hu₀))
  have hW0_open : IsOpen W0 := by
    have hopenL : IsOpen {t : Coordinates 6 | LB t ≠ 0} := isOpen_ne.preimage hLB.continuous
    have hcont_re : ContinuousOn (fun t => (qB t).re) {t | LB t ≠ 0} :=
      Complex.continuous_re.comp_continuousOn hqB_cd.continuousOn
    exact hcont_re.isOpen_inter_preimage hopenL isOpen_Ioi
  let srB : Coordinates 6 → ℂ := fun t => Complex.exp (Complex.log (qB t) / 2)
  have hsrB_cd : ContDiffOn ℂ ω srB W0 := by
    intro t ht
    have hslit : qB t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht.2)
    have hlog : ContDiffAt ℂ ω Complex.log (qB t) := Complex.contDiffAt_log hslit
    have hq_at : ContDiffAt ℂ ω qB t :=
      (hqB_cd t ht.1).contDiffAt ((isOpen_ne.preimage hLB.continuous).mem_nhds ht.1)
    have hcomp := (Complex.contDiff_exp.contDiffAt.comp t
      ((hlog.comp t hq_at).div_const 2))
    exact hcomp.contDiffWithinAt
  let W : Set (Coordinates 6) := {t | t ∈ W0 ∧ ‖srB t - 1‖ < 1 / 3}
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (fun t => ‖srB t - 1‖) W0 :=
      (hsrB_cd.continuousOn.sub continuousOn_const).norm
    exact hcont.isOpen_inter_preimage hW0_open isOpen_Iio
  let g : Coordinates 6 → ℂ := fun t => u₀ * srB t
  have hg_cd : ContDiffOn ℂ ω g W :=
    contDiffOn_const.mul (hsrB_cd.mono Set.inter_subset_left)
  let S : Set MCarrier :=
    {p | p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b ∧
      LB (dropCoord m (cpProdChart a b p.1)) ≠ 0 ∧
      ‖cpProdChart a b p.1 m / u₀ - 1‖ < 1 / 3}
  have hS_open : IsOpen S := by
    have hopenV : IsOpen (Subtype.val ⁻¹' (cpOpen 2 a ×ˢ cpOpen 5 b) : Set MCarrier) :=
      ((isOpen_cpOpen 2 a).prod (isOpen_cpOpen 5 b)).preimage continuous_subtype_val
    have hcont_chart : ContinuousOn (fun p : MCarrier => cpProdChart a b p.1)
        (Subtype.val ⁻¹' (cpOpen 2 a ×ˢ cpOpen 5 b)) :=
      (cpProdChart a b).continuousOn.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
    have hopen1 : IsOpen {p : MCarrier | p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b ∧
        LB (dropCoord m (cpProdChart a b p.1)) ≠ 0} :=
      ((hLB.continuous.comp (contDiff_dropCoord m).continuous).comp_continuousOn
        hcont_chart).isOpen_inter_preimage
        hopenV isOpen_ne
    have hcont2 : ContinuousOn (fun p : MCarrier => ‖cpProdChart a b p.1 m / u₀ - 1‖)
        {p : MCarrier | p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b ∧
          LB (dropCoord m (cpProdChart a b p.1)) ≠ 0} :=
      ((((continuous_apply m).comp_continuousOn
        (hcont_chart.mono Set.inter_subset_left)).div_const u₀).sub
        continuousOn_const).norm
    have hS_eq : S =
        {p : MCarrier | p.1 ∈ cpOpen 2 a ×ˢ cpOpen 5 b ∧
          LB (dropCoord m (cpProdChart a b p.1)) ≠ 0} ∩
        (fun p : MCarrier => ‖cpProdChart a b p.1 m / u₀ - 1‖) ⁻¹' Set.Iio (1 / 3) := by
      ext p; simp [S, and_assoc]
    rw [hS_eq]
    exact hcont2.isOpen_inter_preimage hopen1 isOpen_Iio
  refine
    { a := a, b := b, m := m, W := W, hW := hW_open, g := g, hg := hg_cd,
      S := S, hS := hS_open,
      hS_sub := fun _ hp => hp.1,
      hS_graph := fun p hp => by
        let w := cpProdChart a b p.1
        let t := dropCoord m w
        have hF : Fhyp (affX a w) (affY b w) = 0 := by
          rw [← cpProdChart_symm_mem_MSet_iff, (cpProdChart a b).left_inv hp.1]
          exact p.2
        have hq_eq : qB t = (w m / u₀) ^ 2 := by
          have hqd := Fhyp_aff_quad_in_y a b c j₀ hj₀ t (w m)
          rw [insertNth_dropCoord, hF] at hqd
          have hLne : LB t ≠ 0 := hp.2.1
          change -RB t / (LB t * u₀ ^ 2) = (w m / u₀) ^ 2
          field_simp [hLne, hu₀]
          linear_combination hqd
        have hball := complex_sqrt_ball hp.2.2
        have hre : 0 < (qB t).re := hq_eq.symm ▸ hball.1
        have hsr : srB t = w m / u₀ := by
          change Complex.exp (Complex.log (qB t) / 2) = w m / u₀
          rw [hq_eq, hball.2]
        refine ⟨⟨⟨hp.2.1, hre⟩, by rw [hsr]; exact hp.2.2⟩, ?_⟩
        change w m = u₀ * srB t
        rw [hsr, mul_div_cancel₀ _ hu₀],
      hW_mem := fun t ht => by
        rw [cpProdChart_symm_mem_MSet_iff, Fhyp_aff_quad_in_y a b c j₀ hj₀ t (g t)]
        have hqne : qB t ≠ 0 := by
          intro h0; have := ht.1.2; rw [h0] at this; simp at this
        have hsr_sq : (srB t) ^ 2 = qB t := by
          simp only [srB, sq, ← Complex.exp_add]
          have : Complex.log (qB t) / 2 + Complex.log (qB t) / 2 = Complex.log (qB t) := by ring
          rw [this, Complex.exp_log hqne]
        have hLne : LB t ≠ 0 := ht.1.1
        change LB t * (u₀ * srB t) ^ 2 + RB t = 0
        rw [mul_pow, hsr_sq]
        change LB t * (u₀ ^ 2 * (-RB t / (LB t * u₀ ^ 2))) + RB t = 0
        field_simp [hLne, hu₀]
        ring,
      hW_S := fun t ht => by
        have hch : cpProdChart a b ((cpProdChart a b).symm
            (m.insertNth (α := fun _ => ℂ) (g t) t)) =
            m.insertNth (α := fun _ => ℂ) (g t) t :=
          (cpProdChart a b).right_inv (Set.mem_univ _)
        refine ⟨⟨cpAffine_mem_cpOpen 2 a _, cpAffine_mem_cpOpen 5 b _⟩, ?_, ?_⟩
        · change LB (dropCoord m (cpProdChart a b ((cpProdChart a b).symm _))) ≠ 0
          rw [hch, dropCoord_insertNth]
          exact ht.1.1
        · change ‖cpProdChart a b ((cpProdChart a b).symm _) m / u₀ - 1‖ < 1 / 3
          rw [hch, Fin.insertNth_apply_same]
          simpa [g, mul_div_cancel_left₀ _ hu₀] using ht.2 }

lemma mChartCover (p : MCarrier) : ∃ D : GraphChartData, p ∈ D.S := by
  rcases p with ⟨⟨p₁, p₂⟩, hpM⟩
  induction p₁ using Quotient.ind with | _ u =>
  induction p₂ using Quotient.ind with | _ v =>
  have hF : Fhyp u.1 v.1 = 0 := (mem_MSet_iff u.2 v.2).mp hpM
  rcases Fhyp_smooth u.2 v.2 with ⟨k, hk⟩ | ⟨c, hLc, hvc⟩
  · have hxa : ∃ a : Fin 3, a ≠ k ∧ u.1 a ≠ 0 := by
      by_contra h
      push Not at h
      have hsum := hF
      rw [Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ k] at hsum
      have hzero : (∑ i : Fin 2, u.1 (k.succAbove i) * Qquad (k.succAbove i) v.1) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h _ (Fin.succAbove_ne k i), zero_mul]
      rw [hzero, add_zero] at hsum
      have huk : u.1 k = 0 := (mul_eq_zero.mp hsum).resolve_right hk
      apply u.2
      ext j
      by_cases hj : j = k
      · subst hj; exact huk
      · exact h j hj
    rcases hxa with ⟨a, hak, hua⟩
    have hyb : ∃ b : Fin 6, v.1 b ≠ 0 := by by_contra h; push Not at h; exact v.2 (funext h)
    rcases hyb with ⟨b, hvb⟩
    refine ⟨typeAData a k hak b, ?_⟩
    have hmemV : (cpMk u.1 u.2, cpMk v.1 v.2) ∈ cpOpen 2 a ×ˢ cpOpen 5 b :=
      ⟨(cpMk_mem_cpOpen_iff u.1 u.2 a).mpr hua, (cpMk_mem_cpOpen_iff v.1 v.2 b).mpr hvb⟩
    refine ⟨hmemV, ?_⟩
    let i₀ := Classical.choose (Fin.exists_succAbove_eq hak.symm)
    let m : Fin 7 := Fin.castAdd 5 i₀
    have hy_eq : affY b (m.insertNth (α := fun _ => ℂ) 0
        (dropCoord m (cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2)))) =
        ((v.1 b)⁻¹) • v.1 := by
      ext j
      simp only [affY, splitCoord, Pi.smul_apply, smul_eq_mul]
      by_cases hjb : j = b
      · subst hjb; simp [Fin.insertNth_apply_same, hvb]
      · rcases Fin.exists_succAbove_eq hjb with ⟨r, rfl⟩
        rw [Fin.insertNth_apply_succAbove]
        have hne : Fin.natAdd 2 r ≠ m := fun h => by
          have := congrArg Fin.val h; simp [m] at this; omega
        rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
        rw [← hs, Fin.insertNth_apply_succAbove, dropCoord, hs]
        change joinCoord (cpCoord 2 a (cpMk u.1 u.2), cpCoord 5 b (cpMk v.1 v.2))
          (Fin.natAdd 2 r) = _
        simp only [joinCoord, Fin.addCases_right, cpCoord_cpMk, div_eq_inv_mul]
    change Qquad k (affY b (m.insertNth (α := fun _ => ℂ) 0
        (dropCoord m (cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2))))) ≠ 0
    rw [hy_eq]
    have hQsmul : Qquad k ((v.1 b)⁻¹ • v.1) = ((v.1 b)⁻¹) ^ 2 * Qquad k v.1 := by
      simp only [Qquad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hQsmul]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hvb)) hk
  · have hyb : ∃ b : Fin 6, b ≠ c ∧ v.1 b ≠ 0 := by
      by_contra h
      push Not at h
      have hsum := hF
      rw [Fhyp, Fin.sum_univ_succAbove _ c] at hsum
      have hzero : (∑ j : Fin 5, Lcoeff (c.succAbove j) u.1 * (v.1 (c.succAbove j)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [h _ (Fin.succAbove_ne c j), zero_pow (by norm_num), mul_zero]
      rw [hzero, add_zero] at hsum
      exact hvc (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsum).resolve_left hLc))
    rcases hyb with ⟨b, hbc, hvb⟩
    have hxa : ∃ a : Fin 3, u.1 a ≠ 0 := by by_contra h; push Not at h; exact u.2 (funext h)
    rcases hxa with ⟨a, hua⟩
    let u₀ : ℂ := v.1 c / v.1 b
    have hu₀ : u₀ ≠ 0 := div_ne_zero hvc hvb
    refine ⟨typeBData a b c hbc u₀ hu₀, ?_⟩
    have hmemV : (cpMk u.1 u.2, cpMk v.1 v.2) ∈ cpOpen 2 a ×ˢ cpOpen 5 b :=
      ⟨(cpMk_mem_cpOpen_iff u.1 u.2 a).mpr hua, (cpMk_mem_cpOpen_iff v.1 v.2 b).mpr hvb⟩
    let j₀ := Classical.choose (Fin.exists_succAbove_eq hbc.symm)
    have hj₀ : b.succAbove j₀ = c := Classical.choose_spec (Fin.exists_succAbove_eq hbc.symm)
    let m : Fin 7 := Fin.natAdd 2 j₀
    have hx_eq : affX a (m.insertNth (α := fun _ => ℂ) 0
        (dropCoord m (cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2)))) =
        ((u.1 a)⁻¹) • u.1 := by
      ext i
      simp only [affX, splitCoord, Pi.smul_apply, smul_eq_mul]
      by_cases hia : i = a
      · subst hia; simp [Fin.insertNth_apply_same, hua]
      · rcases Fin.exists_succAbove_eq hia with ⟨r, rfl⟩
        rw [Fin.insertNth_apply_succAbove]
        have hne : Fin.castAdd 5 r ≠ m := fun h => by
          have := congrArg Fin.val h; simp [m] at this; omega
        rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
        rw [← hs, Fin.insertNth_apply_succAbove, dropCoord, hs]
        change joinCoord (cpCoord 2 a (cpMk u.1 u.2), cpCoord 5 b (cpMk v.1 v.2))
          (Fin.castAdd 5 r) = _
        simp only [joinCoord, Fin.addCases_left, cpCoord_cpMk, div_eq_inv_mul]
    have hwm : cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2) m = u₀ := by
      change joinCoord (cpCoord 2 a (cpMk u.1 u.2), cpCoord 5 b (cpMk v.1 v.2))
        (Fin.natAdd 2 j₀) = _
      simp only [joinCoord, Fin.addCases_right, cpCoord_cpMk, hj₀, u₀]
    refine ⟨hmemV, ?_, ?_⟩
    · change Lcoeff c (affX a (m.insertNth (α := fun _ => ℂ) 0
        (dropCoord m (cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2))))) ≠ 0
      rw [hx_eq]
      have hLsmul : Lcoeff c ((u.1 a)⁻¹ • u.1) = (u.1 a)⁻¹ * Lcoeff c u.1 := by
        simp only [Lcoeff, Pi.smul_apply, smul_eq_mul]; ring
      rw [hLsmul]
      exact mul_ne_zero (inv_ne_zero hua) hLc
    · change ‖cpProdChart a b (cpMk u.1 u.2, cpMk v.1 v.2) m / u₀ - 1‖ < 1 / 3
      rw [hwm, div_self hu₀, sub_self, norm_zero]
      norm_num

noncomputable def mChartedSpace : ChartedSpace (Coordinates 6) MCarrier where
  atlas := Set.range GraphChartData.toChart
  chartAt p := (Classical.choose (mChartCover p)).toChart
  mem_chart_source p := Classical.choose_spec (mChartCover p)
  chart_mem_atlas p := ⟨Classical.choose (mChartCover p), rfl⟩

lemma isManifold_M :
    letI := mChartedSpace
    IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := by
  let _ := mChartedSpace
  have hgroup : HasGroupoid MCarrier (contDiffGroupoid ω 𝓘(ℂ, Coordinates 6)) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    rcases he with ⟨D₁, rfl⟩
    rcases he' with ⟨D₂, rfl⟩
    change _ ∈ (contDiffPregroupoid ω 𝓘(ℂ, Coordinates 6)).groupoid
    rw [mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_graphChart_trans D₁ D₂
    · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_assoc] using contDiffOn_graphChart_trans D₂ D₁
  exact ⟨⟩

lemma contMDiff_mIncl :
    letI := mChartedSpace
    letI := cpProdChartedSpace
    ContMDiff 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7) ω (Subtype.val : MCarrier → CP 2 × CP 5) := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  intro p
  let D := Classical.choose (mChartCover p)
  have hpD : p ∈ D.S := Classical.choose_spec (mChartCover p)
  have hmem_dom : D.toChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 6) ω MCarrier :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 6)) ⟨D, rfl⟩
  have hmem_cod : cpProdChart D.a D.b ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(D.a, D.b), rfl⟩
  have hchart_M : ContMDiffOn 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 6) ω D.toChart D.S :=
    contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 6)) hmem_dom
  have hsymm_V : ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart D.a D.b).symm :=
    contMDiffOn_univ.mp (by
      simpa [cpProdChart] using
        contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_cod)
  have hins : ContMDiffOn 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7) ω
      (fun t => D.m.insertNth (α := fun _ => ℂ) (D.g t) t) D.W :=
    (contDiffOn_insertNth_graph D.m D.hg).contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7) ω
      (fun q => (cpProdChart D.a D.b).symm
        (D.m.insertNth (α := fun _ => ℂ) (D.g (D.toChart q)) (D.toChart q))) D.S :=
    hsymm_V.comp_contMDiffOn (hins.comp hchart_M fun q hq => (D.hS_graph q hq).1)
  have hcongr : ContMDiffOn 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7) ω
      (Subtype.val : MCarrier → CP 2 × CP 5) D.S := by
    refine hcomp.congr fun q hq => ?_
    have hgr := D.hS_graph q hq
    change q.1 = (cpProdChart D.a D.b).symm
      (D.m.insertNth (α := fun _ => ℂ) (D.g (dropCoord D.m (cpProdChart D.a D.b q.1)))
        (dropCoord D.m (cpProdChart D.a D.b q.1)))
    rw [← hgr.2, insertNth_dropCoord, (cpProdChart D.a D.b).left_inv (D.hS_sub q hq)]
  exact (hcongr p hpD).contMDiffAt (D.hS.mem_nhds hpD)

lemma mIncl_immersion :
    letI := mChartedSpace
    letI := cpProdChartedSpace
    ∀ p : MCarrier,
      Function.Injective (mfderiv 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7)
        (Subtype.val : MCarrier → CP 2 × CP 5) p) := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  intro p
  let D := Classical.choose (mChartCover p)
  have hpD : p ∈ D.S := Classical.choose_spec (mChartCover p)
  let r : CP 2 × CP 5 → MCarrier := fun v => D.toChart.symm (dropCoord D.m (cpProdChart D.a D.b v))
  have hmem_dom : D.toChart ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 6) ω MCarrier :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 6)) ⟨D, rfl⟩
  have hmem_cod : cpProdChart D.a D.b ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨(D.a, D.b), rfl⟩
  have hr_at : ContMDiffAt 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 6) ω r p.1 := by
    have hV : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart D.a D.b)
        (cpOpen 2 D.a ×ˢ cpOpen 5 D.b) :=
      contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem_cod
    have hdrop : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 6) ω
        (fun v => dropCoord D.m (cpProdChart D.a D.b v)) (cpOpen 2 D.a ×ˢ cpOpen 5 D.b) :=
      (contDiff_dropCoord D.m).contMDiff.comp_contMDiffOn hV
    have hopen : IsOpen ((cpOpen 2 D.a ×ˢ cpOpen 5 D.b) ∩
        (fun v => dropCoord D.m (cpProdChart D.a D.b v)) ⁻¹' D.W) :=
      hdrop.continuousOn.isOpen_inter_preimage
        ((isOpen_cpOpen 2 D.a).prod (isOpen_cpOpen 5 D.b)) D.hW
    have hsymm : ContMDiffOn 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 6) ω D.toChart.symm D.W :=
      contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 6)) hmem_dom
    have hcomp : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 6) ω r
        ((cpOpen 2 D.a ×ˢ cpOpen 5 D.b) ∩
          (fun v => dropCoord D.m (cpProdChart D.a D.b v)) ⁻¹' D.W) :=
      hsymm.comp (hdrop.mono Set.inter_subset_left) (fun _ hv => hv.2)
    have hpmem : p.1 ∈ (cpOpen 2 D.a ×ˢ cpOpen 5 D.b) ∩
        (fun v => dropCoord D.m (cpProdChart D.a D.b v)) ⁻¹' D.W :=
      ⟨D.hS_sub p hpD, (D.hS_graph p hpD).1⟩
    exact (hcomp p.1 hpmem).contMDiffAt (hopen.mem_nhds hpmem)
  have hleft : r ∘ (Subtype.val : MCarrier → CP 2 × CP 5) =ᶠ[𝓝 p] id := by
    filter_upwards [D.hS.mem_nhds hpD] with q hq
    exact D.toChart.left_inv hq
  have hcomp_mf : (mfderiv 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 6) r p.1).comp
      (mfderiv 𝓘(ℂ, Coordinates 6) 𝓘(ℂ, Coordinates 7) Subtype.val p) =
      ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp p (hr_at.mdifferentiableAt (by simp))
      ((contMDiff_mIncl p).mdifferentiableAt (by simp)), hleft.mfderiv_eq, mfderiv_id]
  intro u v huv
  exact (congrArg (fun L => L u) hcomp_mf).symm.trans
    ((congrArg (mfderiv 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 6) r p.1) huv).trans
      (congrArg (fun L => L v) hcomp_mf))

noncomputable def M_smoothProj : SmoothProj 6 := by
  letI := mChartedSpace
  letI := cpProdChartedSpace
  haveI : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  exact
    { Carrier := MCarrier
      ambDim := 17
      cpCharted := cpChartedSpace 17
      cpStandard := isStandardCPManifold_cpChartedSpace 17
      polys := mPolys
      polys_homog := mPolys_homog
      emb := segre ∘ Subtype.val
      emb_holo :=
        letI := cpChartedSpace 17
        segre_holo.comp contMDiff_mIncl
      emb_inj := segre_inj.comp Subtype.val_injective
      emb_range := by
        ext q
        constructor
        · rintro ⟨p, rfl⟩
          exact (Set.ext_iff.mp MSet_eq_preimage_mPolys p.1).mp p.2
        · intro hq
          have hseg : q ∈ cpZeroLocus segrePolys := fun f hf =>
            hq f (Finset.mem_union_left _ hf)
          rw [← segre_range] at hseg
          rcases hseg with ⟨v, rfl⟩
          exact ⟨⟨v, (Set.ext_iff.mp MSet_eq_preimage_mPolys v).mpr hq⟩, rfl⟩
      emb_immersion := fun p => by
        letI := cpChartedSpace 17
        rw [mfderiv_comp p ((segre_holo p.1).mdifferentiableAt (by simp))
          ((contMDiff_mIncl p).mdifferentiableAt (by simp))]
        exact (segre_immersion p.1).comp (mIncl_immersion p) }

/-! ## Section 5: Transverse zero locus, Adjunction SES, and concrete Spin isomorphism -/

lemma affX_cpProdChart (a : Fin 3) (b : Fin 6) (u : Fin 3 → ℂ) (hu : u ≠ 0) (v : Fin 6 → ℂ)
    (hv : v ≠ 0) (hua : u a ≠ 0) :
    affX a (cpProdChart a b (cpMk u hu, cpMk v hv)) = (u a)⁻¹ • u := by
  ext i
  simp only [affX, splitCoord, Pi.smul_apply, smul_eq_mul]
  by_cases hia : i = a
  · rw [hia]; simp [Fin.insertNth_apply_same, hua]
  · rcases Fin.exists_succAbove_eq hia with ⟨r, rfl⟩
    rw [Fin.insertNth_apply_succAbove]
    change joinCoord (cpCoord 2 a (cpMk u hu), cpCoord 5 b (cpMk v hv)) (Fin.castAdd 5 r) = _
    simp only [joinCoord, Fin.addCases_left, cpCoord_cpMk, div_eq_inv_mul]

lemma affY_cpProdChart (a : Fin 3) (b : Fin 6) (u : Fin 3 → ℂ) (hu : u ≠ 0) (v : Fin 6 → ℂ)
    (hv : v ≠ 0) (hvb : v b ≠ 0) :
    affY b (cpProdChart a b (cpMk u hu, cpMk v hv)) = (v b)⁻¹ • v := by
  ext j
  simp only [affY, splitCoord, Pi.smul_apply, smul_eq_mul]
  by_cases hjb : j = b
  · rw [hjb]; simp [Fin.insertNth_apply_same, hvb]
  · rcases Fin.exists_succAbove_eq hjb with ⟨r, rfl⟩
    rw [Fin.insertNth_apply_succAbove]
    change joinCoord (cpCoord 2 a (cpMk u hu), cpCoord 5 b (cpMk v hv)) (Fin.natAdd 2 r) = _
    simp only [joinCoord, Fin.addCases_right, cpCoord_cpMk, div_eq_inv_mul]

noncomputable def sHyp :
    letI := cpProdChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
    HolSection 7 (bidegLineData 1 2) := by
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  refine
    { sec := fun ab p => Fhyp (affX ab.1 (cpProdChart ab.1 ab.2 p))
        (affY ab.2 (cpProdChart ab.1 ab.2 p))
      sec_holo := fun (ab : Fin 3 × Fin 6) => by
        have hmem : cpProdChart ab.1 ab.2 ∈
            IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
          StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7))
            ⟨ab, rfl⟩
        have hchart : ContMDiffOn 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω
            (cpProdChart ab.1 ab.2) (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) :=
          contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem
        exact (contDiff_Fhyp_aff ab.1 ab.2).contMDiff.comp_contMDiffOn hchart
      sec_compat := fun (ab ab' : Fin 3 × Fin 6) p
          (hp : p ∈ (cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2) ∩ (cpOpen 2 ab'.1 ×ˢ cpOpen 5 ab'.2)) => by
        rcases p with ⟨p₁, p₂⟩
        induction p₁ using Quotient.ind with | _ u =>
        induction p₂ using Quotient.ind with | _ v =>
        have ha : u.1 ab.1 ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 ab.1).mp hp.1.1
        have hb : v.1 ab.2 ≠ 0 := (cpMk_mem_cpOpen_iff v.1 v.2 ab.2).mp hp.1.2
        have ha' : u.1 ab'.1 ≠ 0 := (cpMk_mem_cpOpen_iff u.1 u.2 ab'.1).mp hp.2.1
        have hb' : v.1 ab'.2 ≠ 0 := (cpMk_mem_cpOpen_iff v.1 v.2 ab'.2).mp hp.2.2
        change Fhyp (affX ab.1 (cpProdChart ab.1 ab.2 (cpMk u.1 u.2, cpMk v.1 v.2)))
            (affY ab.2 (cpProdChart ab.1 ab.2 (cpMk u.1 u.2, cpMk v.1 v.2))) =
          ((cpRatio 2 ab.1 ab'.1 (cpMk u.1 u.2)) ^ 1 *
            (cpRatio 5 ab.2 ab'.2 (cpMk v.1 v.2)) ^ 2) *
          Fhyp (affX ab'.1 (cpProdChart ab'.1 ab'.2 (cpMk u.1 u.2, cpMk v.1 v.2)))
            (affY ab'.2 (cpProdChart ab'.1 ab'.2 (cpMk u.1 u.2, cpMk v.1 v.2)))
        rw [affX_cpProdChart ab.1 ab.2 u.1 u.2 v.1 v.2 ha,
            affY_cpProdChart ab.1 ab.2 u.1 u.2 v.1 v.2 hb,
            affX_cpProdChart ab'.1 ab'.2 u.1 u.2 v.1 v.2 ha',
            affY_cpProdChart ab'.1 ab'.2 u.1 u.2 v.1 v.2 hb',
            Fhyp_smul, Fhyp_smul, cpRatio_cpMk, cpRatio_cpMk]
        field_simp [ha, hb, ha', hb'] }

lemma fderiv_Fhyp_aff_ne_zero (a : Fin 3) (b : Fin 6) (w : Coordinates 7)
    (hF : Fhyp (affX a w) (affY b w) = 0) :
    fderiv ℂ (fun u : Coordinates 7 => Fhyp (affX a u) (affY b u)) w ≠ 0 := by
  let x := affX a w
  let y := affY b w
  have hxa : x a = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) a 1 _
  have hyb : y b = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) b 1 _
  have hx : x ≠ 0 := fun h => one_ne_zero (hxa.symm.trans (congrFun h a))
  have hy : y ≠ 0 := fun h => one_ne_zero (hyb.symm.trans (congrFun h b))
  have hdiff : DifferentiableAt ℂ (fun u : Coordinates 7 => Fhyp (affX a u) (affY b u)) w :=
    ((contDiff_Fhyp_aff a b).differentiable (by simp)).differentiableAt
  rcases Fhyp_smooth hx hy with ⟨k₀, hk₀⟩ | ⟨c₀, hLc₀, hyc₀⟩
  · have hex : ∃ i₀ : Fin 2, Qquad (a.succAbove i₀) y ≠ 0 := by
      by_contra h
      push Not at h
      have hsum := hF
      rw [Fhyp_eq_sum_Q, Fin.sum_univ_succAbove _ a] at hsum
      have h0 : (∑ i : Fin 2, x (a.succAbove i) * Qquad (a.succAbove i) y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
      change x a * Qquad a y + ∑ i : Fin 2, x (a.succAbove i) * Qquad (a.succAbove i) y = 0 at hsum
      rw [h0, add_zero, hxa, one_mul] at hsum
      by_cases hka : k₀ = a
      · subst hka; exact hk₀ hsum
      · rcases Fin.exists_succAbove_eq hka with ⟨i, rfl⟩
        exact hk₀ (h i)
    rcases hex with ⟨i₀, hi₀⟩
    let m : Fin 7 := Fin.castAdd 5 i₀
    let γ : ℂ → Coordinates 7 := fun z => m.insertNth (α := fun _ => ℂ) z (dropCoord m w)
    have hγ_w : γ (w m) = w := insertNth_dropCoord m w
    have hγ_deriv : HasDerivAt γ (Pi.single m 1) (w m) := by
      rw [hasDerivAt_iff_hasFDerivAt]
      let Lγ : ℂ →L[ℂ] Coordinates 7 :=
        ContinuousLinearMap.toSpanSingleton ℂ (Pi.single (M := fun _ : Fin 7 => ℂ) m (1 : ℂ))
      let v₀ : Coordinates 7 := m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)
      have hγ_eq : γ = fun z => v₀ + Lγ z := by
        ext z j
        by_cases hjm : j = m
        · rw [hjm]
          simp [γ, v₀, Lγ, Fin.insertNth_apply_same, ContinuousLinearMap.toSpanSingleton_apply]
        · rcases Fin.exists_succAbove_eq hjm with ⟨s, rfl⟩
          have hne : m.succAbove s ≠ m := Fin.succAbove_ne m s
          simp [γ, v₀, Lγ, Fin.insertNth_apply_succAbove,
            ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply, hne]
      rw [hγ_eq]
      have hsum := (hasFDerivAt_const (𝕜 := ℂ) v₀ (w m)).add Lγ.hasFDerivAt
      rw [zero_add] at hsum
      exact hsum
    have hcomp_deriv : HasDerivAt (fun z => Fhyp (affX a (γ z)) (affY b (γ z)))
        ((fderiv ℂ (fun u => Fhyp (affX a u) (affY b u)) w) (Pi.single m 1)) (w m) := by
      have h1 : HasFDerivAt (fun u => Fhyp (affX a u) (affY b u))
          (fderiv ℂ (fun u => Fhyp (affX a u) (affY b u)) w) (γ (w m)) := by
        rw [hγ_w]; exact hdiff.hasFDerivAt
      exact h1.comp_hasDerivAt (w m) hγ_deriv
    have hfun : (fun z => Fhyp (affX a (γ z)) (affY b (γ z))) =
        fun z => z * Qquad (a.succAbove i₀)
            (affY b (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) +
          Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)))
            (affY b (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) := by
      ext z; exact Fhyp_aff_linear_in_x a (a.succAbove i₀) b i₀ rfl (dropCoord m w) z
    have haffY_eq : affY b (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)) = y := by
      have hlin1 := Fhyp_aff_linear_in_x a (a.succAbove i₀) b i₀ rfl (dropCoord m w) (w m)
      ext j
      simp only [y, affY, splitCoord]
      congr 1
      ext r
      have hne : Fin.natAdd 2 r ≠ m := (castAdd_ne_natAdd' i₀ r).symm
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, Fin.insertNth_apply_succAbove, dropCoord]
    rw [hfun, haffY_eq] at hcomp_deriv
    have hlin_deriv : HasDerivAt
        (fun z => z * Qquad (a.succAbove i₀) y +
          Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) y)
        (Qquad (a.succAbove i₀) y) (w m) := by
      simpa using ((hasDerivAt_id (w m)).mul_const (Qquad (a.succAbove i₀) y)).add_const
        (Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) y)
    have heq := hcomp_deriv.unique hlin_deriv
    intro hf0
    rw [hf0, ContinuousLinearMap.zero_apply] at heq
    exact hi₀ heq.symm
  · have hex : ∃ j₀ : Fin 5, Lcoeff (b.succAbove j₀) x ≠ 0 ∧ y (b.succAbove j₀) ≠ 0 := by
      by_contra h
      push Not at h
      have hsum := hF
      rw [Fhyp, Fin.sum_univ_succAbove _ b] at hsum
      have h0 : (∑ j : Fin 5, Lcoeff (b.succAbove j) x * (y (b.succAbove j)) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          by_cases hL : Lcoeff (b.succAbove j) x = 0
          · rw [hL, zero_mul]
          · rw [h j hL, zero_pow (by norm_num), mul_zero]
      change Lcoeff b x * (y b) ^ 2 +
        ∑ j : Fin 5, Lcoeff (b.succAbove j) x * (y (b.succAbove j)) ^ 2 = 0 at hsum
      rw [h0, add_zero, hyb, one_pow, mul_one] at hsum
      by_cases hcb : c₀ = b
      · subst hcb; exact hLc₀ hsum
      · rcases Fin.exists_succAbove_eq hcb with ⟨j, rfl⟩
        exact hyc₀ (h j hLc₀)
    rcases hex with ⟨j₀, hLj₀, hyj₀⟩
    let m : Fin 7 := Fin.natAdd 2 j₀
    let γ : ℂ → Coordinates 7 := fun z => m.insertNth (α := fun _ => ℂ) z (dropCoord m w)
    have hγ_w : γ (w m) = w := insertNth_dropCoord m w
    have hγ_deriv : HasDerivAt γ (Pi.single m 1) (w m) := by
      rw [hasDerivAt_iff_hasFDerivAt]
      let Lγ : ℂ →L[ℂ] Coordinates 7 :=
        ContinuousLinearMap.toSpanSingleton ℂ (Pi.single (M := fun _ : Fin 7 => ℂ) m (1 : ℂ))
      let v₀ : Coordinates 7 := m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)
      have hγ_eq : γ = fun z => v₀ + Lγ z := by
        ext z j
        by_cases hjm : j = m
        · rw [hjm]
          simp [γ, v₀, Lγ, Fin.insertNth_apply_same, ContinuousLinearMap.toSpanSingleton_apply]
        · rcases Fin.exists_succAbove_eq hjm with ⟨s, rfl⟩
          have hne : m.succAbove s ≠ m := Fin.succAbove_ne m s
          simp [γ, v₀, Lγ, Fin.insertNth_apply_succAbove,
            ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply, hne]
      rw [hγ_eq]
      have hsum := (hasFDerivAt_const (𝕜 := ℂ) v₀ (w m)).add Lγ.hasFDerivAt
      rw [zero_add] at hsum
      exact hsum
    have hcomp_deriv : HasDerivAt (fun z => Fhyp (affX a (γ z)) (affY b (γ z)))
        ((fderiv ℂ (fun u => Fhyp (affX a u) (affY b u)) w) (Pi.single m 1)) (w m) := by
      have h1 : HasFDerivAt (fun u => Fhyp (affX a u) (affY b u))
          (fderiv ℂ (fun u => Fhyp (affX a u) (affY b u)) w) (γ (w m)) := by
        rw [hγ_w]; exact hdiff.hasFDerivAt
      exact h1.comp_hasDerivAt (w m) hγ_deriv
    have hfun : (fun z => Fhyp (affX a (γ z)) (affY b (γ z))) =
        fun z => Lcoeff (b.succAbove j₀)
            (affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) * z ^ 2 +
          Fhyp (affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)))
            (affY b (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))) := by
      ext z; exact Fhyp_aff_quad_in_y a b (b.succAbove j₀) j₀ rfl (dropCoord m w) z
    have haffX_eq : affX a (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w)) = x := by
      ext i
      simp only [x, affX, splitCoord]
      congr 1
      ext r
      have hne : Fin.castAdd 5 r ≠ m := castAdd_ne_natAdd' r j₀
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, Fin.insertNth_apply_succAbove, dropCoord]
    have hwm_eq : w m = y (b.succAbove j₀) := by
      simp [y, affY, Fin.insertNth_apply_succAbove, splitCoord, m]
    rw [hfun, haffX_eq] at hcomp_deriv
    have hqd_deriv : HasDerivAt
        (fun z => Lcoeff (b.succAbove j₀) x * z ^ 2 +
          Fhyp x (affY b (m.insertNth (α := fun _ => ℂ) 0 (dropCoord m w))))
        (Lcoeff (b.succAbove j₀) x * (2 * w m)) (w m) := by
      have hsq : HasDerivAt (fun z : ℂ => z ^ 2) (2 * w m) (w m) := by
        simpa [pow_one] using hasDerivAt_pow 2 (w m)
      exact (hsq.const_mul (Lcoeff (b.succAbove j₀) x)).add_const _
    have heq := hcomp_deriv.unique hqd_deriv
    intro hf0
    rw [hf0, ContinuousLinearMap.zero_apply, hwm_eq] at heq
    have hne : Lcoeff (b.succAbove j₀) x * (2 * y (b.succAbove j₀)) ≠ 0 :=
      mul_ne_zero hLj₀ (mul_ne_zero (by norm_num) hyj₀)
    exact hne heq.symm

lemma hTZL_M :
    IsTransverseZeroLocus M_smoothProj V_smoothProj Subtype.val (bidegLineData 1 2) := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  refine ⟨contMDiff_mIncl, Subtype.val_injective, mIncl_immersion,
          isHolVecBundle_bidegLineData 1 2, sHyp, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨p, rfl⟩ ab hab
      have hF : Fhyp (affX ab.1 (cpProdChart ab.1 ab.2 p.1))
          (affY ab.2 (cpProdChart ab.1 ab.2 p.1)) = 0 := by
        rw [← cpProdChart_symm_mem_MSet_iff, (cpProdChart ab.1 ab.2).left_inv hab]
        exact p.2
      exact hF
    · intro hv
      rcases cpOpen_cover v.1 with ⟨a, ha⟩
      rcases cpOpen_cover v.2 with ⟨b, hb⟩
      have h0 := hv (a, b) ⟨ha, hb⟩
      have hvM : v ∈ MSet := by
        rw [← (cpProdChart a b).left_inv ⟨ha, hb⟩]
        exact (cpProdChart_symm_mem_MSet_iff a b _).mpr h0
      exact ⟨⟨v, hvM⟩, rfl⟩
  · intro p (ab : Fin 3 × Fin 6) (hab : p.1 ∈ cpOpen 2 ab.1 ×ˢ cpOpen 5 ab.2)
    have hF : Fhyp (affX ab.1 (cpProdChart ab.1 ab.2 p.1))
        (affY ab.2 (cpProdChart ab.1 ab.2 p.1)) = 0 := by
      rw [← cpProdChart_symm_mem_MSet_iff, (cpProdChart ab.1 ab.2).left_inv hab]
      exact p.2
    have hfd_ne := fderiv_Fhyp_aff_ne_zero ab.1 ab.2 (cpProdChart ab.1 ab.2 p.1) hF
    have hmem : cpProdChart ab.1 ab.2 ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) :=
      StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, Coordinates 7)) ⟨ab, rfl⟩
    have hsymm : ContMDiff 𝓘(ℂ, Coordinates 7) 𝓘(ℂ, Coordinates 7) ω (cpProdChart ab.1 ab.2).symm :=
      contMDiffOn_univ.mp (by
        simpa [cpProdChart] using
          contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℂ, Coordinates 7)) hmem)
    have hsec_at : MDifferentiableAt 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) (sHyp.sec ab) p.1 :=
      ((sHyp.sec_holo ab p.1 hab).contMDiffAt
        (((isOpen_cpOpen 2 ab.1).prod (isOpen_cpOpen 5 ab.2)).mem_nhds hab)).mdifferentiableAt
          (by simp)
    have hcomp_eq : (sHyp.sec ab ∘ (cpProdChart ab.1 ab.2).symm) =
        fun u => Fhyp (affX ab.1 u) (affY ab.2 u) := by
      ext u
      change Fhyp (affX ab.1 (cpProdChart ab.1 ab.2 ((cpProdChart ab.1 ab.2).symm u)))
        (affY ab.2 (cpProdChart ab.1 ab.2 ((cpProdChart ab.1 ab.2).symm u))) = _
      rw [(cpProdChart ab.1 ab.2).right_inv (Set.mem_univ u)]
    have hval : (cpProdChart ab.1 ab.2).symm (cpProdChart ab.1 ab.2 p.1) = p.1 :=
      (cpProdChart ab.1 ab.2).left_inv hab
    have hmf_comp := mfderiv_comp (I := 𝓘(ℂ, Coordinates 7)) (I' := 𝓘(ℂ, Coordinates 7))
      (I'' := 𝓘(ℂ)) (cpProdChart ab.1 ab.2 p.1) (hval.symm ▸ hsec_at)
      ((hsymm (cpProdChart ab.1 ab.2 p.1)).mdifferentiableAt (by simp))
    rw [hcomp_eq, mfderiv_eq_fderiv, hval] at hmf_comp
    intro hzero
    have hzero' : mfderiv 𝓘(ℂ, Coordinates 7) 𝓘(ℂ) (sHyp.sec ab) p.1 = 0 := hzero
    rw [hzero'] at hmf_comp
    exact hfd_ne (hmf_comp.trans (ContinuousLinearMap.zero_comp _))

/-! ### Generic Adjunction SES from `IsTransverseZeroLocus` -/

lemma clm_pi_comp_rect {m n k : ℕ} (L₁ : Coordinates n →L[ℂ] Coordinates m)
    (L₂ : Coordinates k →L[ℂ] Coordinates n) (p : Fin m) (q : Fin k) :
    (∑ r : Fin n, L₁ (Pi.single r 1) p * L₂ (Pi.single q 1) r) =
      (L₁.comp L₂) (Pi.single q 1) p := by
  have hv : L₂ (Pi.single q 1) = ∑ r : Fin n, L₂ (Pi.single q 1) r • Pi.single r (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma clm_pi_comp_scalar {n k : ℕ} (L₁ : Coordinates n →L[ℂ] ℂ)
    (L₂ : Coordinates k →L[ℂ] Coordinates n) (q : Fin k) :
    (∑ r : Fin n, L₁ (Pi.single r 1) * L₂ (Pi.single q 1) r) =
      (L₁.comp L₂) (Pi.single q 1) := by
  have hv : L₂ (Pi.single q 1) = ∑ r : Fin n, L₂ (Pi.single q 1) r • Pi.single r (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

lemma adjunctionSES_of_transverse {d : ℕ} (M : SmoothProj d) (V : SmoothProj (d + 1))
    (j : M.Carrier → V.Carrier) (L : BundleData V.Carrier 1)
    (hTZL : IsTransverseZeroLocus M V j L) :
    letI := M.top; letI := M.charted; letI := M.manifold
    letI := V.top; letI := V.charted
    HolBundleSES d (tangentBundleData d M.Carrier)
      (pullbackData j (tangentBundleData (d + 1) V.Carrier)) (pullbackData j L) := by
  let _ := M.top; let _ := M.charted; have _ := M.manifold
  let _ := V.top; let _ := V.charted; have _ := V.manifold
  rcases hTZL with ⟨hj_holo, _, hj_imm, hL, s, hrange, htrans⟩
  have hs_zero : ∀ (x : M.Carrier) (i : L.Idx), j x ∈ L.openSet i → s.sec i (j x) = 0 := by
    intro x i hi
    have hmem : j x ∈ {v : V.Carrier | ∀ i, v ∈ L.openSet i → s.sec i v = 0} := by
      rw [← hrange]; exact ⟨x, rfl⟩
    exact hmem i hi
  have hj_cd : ∀ (v : V.Carrier) (m : M.Carrier),
      ContDiffOn ℂ ω (chartAt (Coordinates (d + 1)) v ∘ j ∘ (chartAt (Coordinates d) m).symm)
        ((chartAt (Coordinates d) m).target ∩
          (chartAt (Coordinates d) m).symm ⁻¹'
            (j ⁻¹' (chartAt (Coordinates (d + 1)) v).source)) := by
    intro v m
    have h := (contMDiff_iff.mp hj_holo).2 m v
    simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, Set.inter_comm] using h
  have hs_cd : ∀ (i : L.Idx) (v : V.Carrier),
      ContDiffOn ℂ ω (s.sec i ∘ (chartAt (Coordinates (d + 1)) v).symm)
        ((chartAt (Coordinates (d + 1)) v).target ∩
          (chartAt (Coordinates (d + 1)) v).symm ⁻¹' L.openSet i) := by
    intro i v
    have h := (contMDiffOn_iff.mp (s.sec_holo i)).2 v (0 : ℂ)
    simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      chartAt_self_eq, Function.comp_def, Set.inter_comm] using h
  let ι : HolBundleHom d (tangentBundleData d M.Carrier)
      (pullbackData j (tangentBundleData (d + 1) V.Carrier)) :=
    { map := fun (v : V.Carrier) (m : M.Carrier) x => Matrix.of fun p q =>
        fderiv ℂ (chartAt (Coordinates (d + 1)) v ∘ j ∘ (chartAt (Coordinates d) m).symm)
          (chartAt (Coordinates d) m x) (Pi.single q 1) p
      map_holo := fun (v : V.Carrier) (m : M.Carrier) p q => by
        let em := chartAt (Coordinates d) m
        let ev := chartAt (Coordinates (d + 1)) v
        let U : Set (Coordinates d) := em.target ∩ em.symm ⁻¹' (j ⁻¹' ev.source)
        have hU_open : IsOpen U :=
          em.symm.continuousOn.isOpen_inter_preimage em.open_target
            (ev.open_source.preimage hj_holo.continuous)
        have hfd : ContDiffOn ℂ ω (fderiv ℂ (ev ∘ j ∘ em.symm)) U :=
          (hj_cd v m).fderiv_of_isOpen hU_open (by simp)
        let ev_clm : (Coordinates d →L[ℂ] Coordinates (d + 1)) →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p).comp
            (ContinuousLinearMap.apply ℂ (Coordinates (d + 1)) (Pi.single q 1))
        have hcoord : ContDiffOn ℂ ω
            (fun w => fderiv ℂ (ev ∘ j ∘ em.symm) w (Pi.single q 1) p) U :=
          ev_clm.contDiff.comp_contDiffOn hfd
        have hchart : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates d) ω em
            ((j ⁻¹' ev.source) ∩ em.source) :=
          (contMDiffOn_chart (I := 𝓘(ℂ, Coordinates d)) (x := m)).mono Set.inter_subset_right
        have hmaps : Set.MapsTo em ((j ⁻¹' ev.source) ∩ em.source) U := by
          intro x hx
          refine ⟨em.map_source hx.2, ?_⟩
          change j (em.symm (em x)) ∈ ev.source
          rw [em.left_inv hx.2]; exact hx.1
        exact hcoord.contMDiffOn.comp hchart hmaps
      map_compat := fun (v v' : V.Carrier) (m m' : M.Carrier) x
          (hx : x ∈ (j ⁻¹' (chartAt (Coordinates (d + 1)) v).source) ∩
            (j ⁻¹' (chartAt (Coordinates (d + 1)) v').source) ∩
            (chartAt (Coordinates d) m).source ∩
            (chartAt (Coordinates d) m').source) => by
        let ev := chartAt (Coordinates (d + 1)) v
        let ev' := chartAt (Coordinates (d + 1)) v'
        let em := chartAt (Coordinates d) m
        let em' := chartAt (Coordinates d) m'
        have hxv : j x ∈ ev.source := hx.1.1.1
        have hxv' : j x ∈ ev'.source := hx.1.1.2
        have hxm : x ∈ em.source := hx.1.2
        have hxm' : x ∈ em'.source := hx.2
        have htrV : ContDiffOn ℂ ω (ev ∘ ev'.symm) (ev'.symm.trans ev).source := by
          have hc : ev'.symm.trans ev ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates (d + 1)) :=
            HasGroupoid.compatible (chart_mem_atlas _ v') (chart_mem_atlas _ v)
          simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Function.comp_assoc] using (mem_groupoid_of_pregroupoid.mp hc).1
        have htrM : ContDiffOn ℂ ω (em' ∘ em.symm) (em.symm.trans em').source := by
          have hc : em.symm.trans em' ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates d) :=
            HasGroupoid.compatible (chart_mem_atlas _ m) (chart_mem_atlas _ m')
          simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Function.comp_assoc] using (mem_groupoid_of_pregroupoid.mp hc).1
        have hdiff_trV : DifferentiableAt ℂ (ev ∘ ev'.symm) (ev' (j x)) := by
          have hmem : ev' (j x) ∈ (ev'.symm.trans ev).source := by
            refine ⟨ev'.map_source hxv', ?_⟩
            change ev'.symm (ev' (j x)) ∈ ev.source; rw [ev'.left_inv hxv']; exact hxv
          exact (htrV.differentiableOn (by simp)).differentiableAt
            ((ev'.symm.trans ev).open_source.mem_nhds hmem)
        have hdiff_trM : DifferentiableAt ℂ (em' ∘ em.symm) (em x) := by
          have hmem : em x ∈ (em.symm.trans em').source := by
            refine ⟨em.map_source hxm, ?_⟩
            change em.symm (em x) ∈ em'.source; rw [em.left_inv hxm]; exact hxm'
          exact (htrM.differentiableOn (by simp)).differentiableAt
            ((em.symm.trans em').open_source.mem_nhds hmem)
        have hdiff_j' : DifferentiableAt ℂ (ev' ∘ j ∘ em'.symm) (em' x) := by
          let U' := em'.target ∩ em'.symm ⁻¹' (j ⁻¹' ev'.source)
          have hU'_open : IsOpen U' :=
            em'.symm.continuousOn.isOpen_inter_preimage em'.open_target
              (ev'.open_source.preimage hj_holo.continuous)
          have hmem : em' x ∈ U' := by
            refine ⟨em'.map_source hxm', ?_⟩
            change j (em'.symm (em' x)) ∈ ev'.source; rw [em'.left_inv hxm']; exact hxv'
          exact ((hj_cd v' m').differentiableOn (by simp)).differentiableAt (hU'_open.mem_nhds hmem)
        have hvalM : (em' ∘ em.symm) (em x) = em' x := by
          change em' (em.symm (em x)) = em' x; rw [em.left_inv hxm]
        have hvalJ : (ev' ∘ j ∘ em'.symm) (em' x) = ev' (j x) := by
          change ev' (j (em'.symm (em' x))) = ev' (j x); rw [em'.left_inv hxm']
        have hev : (ev ∘ j ∘ em.symm) =ᶠ[𝓝 (em x)]
            ((ev ∘ ev'.symm) ∘ ((ev' ∘ j ∘ em'.symm) ∘ (em' ∘ em.symm))) := by
          let W := (em.symm.trans em').source ∩ (em.symm ⁻¹' (j ⁻¹' ev'.source))
          have hW_open : IsOpen W := by
            have h1 := em.symm.continuousOn.isOpen_inter_preimage em.open_target
              (ev'.open_source.preimage hj_holo.continuous)
            have h2 : W = (em.symm.trans em').source ∩
                (em.target ∩ em.symm ⁻¹' (j ⁻¹' ev'.source)) := by
              ext w; simp only [W, Set.mem_inter_iff]; constructor
              · intro ⟨h1, h2⟩; exact ⟨h1, h1.1, h2⟩
              · intro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            rw [h2]; exact (em.symm.trans em').open_source.inter h1
          have hxW : em x ∈ W := by
            refine ⟨⟨em.map_source hxm, ?_⟩, ?_⟩
            · change em.symm (em x) ∈ em'.source; rw [em.left_inv hxm]; exact hxm'
            · change j (em.symm (em x)) ∈ ev'.source; rw [em.left_inv hxm]; exact hxv'
          filter_upwards [hW_open.mem_nhds hxW] with w hw
          have hm' : em.symm w ∈ em'.source := hw.1.2
          have hv' : j (em.symm w) ∈ ev'.source := hw.2
          change ev (j (em.symm w)) = ev (ev'.symm (ev' (j (em'.symm (em' (em.symm w))))))
          rw [em'.left_inv hm', ev'.left_inv hv']
        have hfd : fderiv ℂ (ev ∘ j ∘ em.symm) (em x) =
            ((fderiv ℂ (ev ∘ ev'.symm) (ev' (j x))).comp
              (fderiv ℂ (ev' ∘ j ∘ em'.symm) (em' x))).comp
              (fderiv ℂ (em' ∘ em.symm) (em x)) := by
          have hdiff_23 : DifferentiableAt ℂ ((ev' ∘ j ∘ em'.symm) ∘ (em' ∘ em.symm)) (em x) :=
            (hvalM.symm ▸ hdiff_j').comp (em x) hdiff_trM
          have hval_23 : ((ev' ∘ j ∘ em'.symm) ∘ (em' ∘ em.symm)) (em x) = ev' (j x) := by
            change (ev' ∘ j ∘ em'.symm) ((em' ∘ em.symm) (em x)) = ev' (j x)
            rw [hvalM, hvalJ]
          rw [hev.fderiv_eq,
              fderiv_comp (em x) (hval_23.symm ▸ hdiff_trV) hdiff_23,
              hval_23,
              fderiv_comp (em x) (hvalM.symm ▸ hdiff_j') hdiff_trM,
              hvalM, ContinuousLinearMap.comp_assoc]
        ext p q
        change fderiv ℂ (ev ∘ j ∘ em.symm) (em x) (Pi.single q 1) p =
          ∑ r : Fin d, (∑ k : Fin (d + 1),
            fderiv ℂ (ev ∘ ev'.symm) (ev' (j x)) (Pi.single k 1) p *
              fderiv ℂ (ev' ∘ j ∘ em'.symm) (em' x) (Pi.single r 1) k) *
            fderiv ℂ (em' ∘ em.symm) (em x) (Pi.single q 1) r
        have hmid : ∀ r, (∑ k : Fin (d + 1),
            fderiv ℂ (ev ∘ ev'.symm) (ev' (j x)) (Pi.single k 1) p *
              fderiv ℂ (ev' ∘ j ∘ em'.symm) (em' x) (Pi.single r 1) k) =
            ((fderiv ℂ (ev ∘ ev'.symm) (ev' (j x))).comp
              (fderiv ℂ (ev' ∘ j ∘ em'.symm) (em' x))) (Pi.single r 1) p :=
          fun r => clm_pi_comp_rect _ _ p r
        simp_rw [hmid]
        rw [clm_pi_comp_rect, ← hfd] }
  let π : HolBundleHom d (pullbackData j (tangentBundleData (d + 1) V.Carrier))
      (pullbackData j L) :=
    { map := fun (i : L.Idx) (v : V.Carrier) x => Matrix.of fun _ q =>
        fderiv ℂ (s.sec i ∘ (chartAt (Coordinates (d + 1)) v).symm)
          (chartAt (Coordinates (d + 1)) v (j x)) (Pi.single q 1)
      map_holo := fun (i : L.Idx) (v : V.Carrier) _ q => by
        let ev := chartAt (Coordinates (d + 1)) v
        let U : Set (Coordinates (d + 1)) := ev.target ∩ ev.symm ⁻¹' L.openSet i
        have hU_open : IsOpen U :=
          ev.symm.continuousOn.isOpen_inter_preimage ev.open_target (hL.1 i)
        have hfd : ContDiffOn ℂ ω (fderiv ℂ (s.sec i ∘ ev.symm)) U :=
          (hs_cd i v).fderiv_of_isOpen hU_open (by simp)
        let ev_clm : (Coordinates (d + 1) →L[ℂ] ℂ) →L[ℂ] ℂ :=
          ContinuousLinearMap.apply ℂ ℂ (Pi.single q 1)
        have hcoord : ContDiffOn ℂ ω (fun w => fderiv ℂ (s.sec i ∘ ev.symm) w (Pi.single q 1)) U :=
          ev_clm.contDiff.comp_contDiffOn hfd
        have hchart : ContMDiffOn 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) ω (ev ∘ j)
            ((j ⁻¹' L.openSet i) ∩ (j ⁻¹' ev.source)) :=
          (contMDiffOn_chart (I := 𝓘(ℂ, Coordinates (d + 1))) (x := v)).comp hj_holo.contMDiffOn
            (fun _ hx => hx.2)
        have hmaps : Set.MapsTo (ev ∘ j) ((j ⁻¹' L.openSet i) ∩ (j ⁻¹' ev.source)) U := by
          intro x hx
          refine ⟨ev.map_source hx.2, ?_⟩
          change ev.symm (ev (j x)) ∈ L.openSet i
          rw [ev.left_inv hx.2]; exact hx.1
        exact hcoord.contMDiffOn.comp hchart hmaps
      map_compat := fun (i i' : L.Idx) (v v' : V.Carrier) x
          (hx : x ∈ (j ⁻¹' L.openSet i) ∩ (j ⁻¹' L.openSet i') ∩
            (j ⁻¹' (chartAt (Coordinates (d + 1)) v).source) ∩
            (j ⁻¹' (chartAt (Coordinates (d + 1)) v').source)) => by
        let ev := chartAt (Coordinates (d + 1)) v
        let ev' := chartAt (Coordinates (d + 1)) v'
        have hxi : j x ∈ L.openSet i := hx.1.1.1
        have hxi' : j x ∈ L.openSet i' := hx.1.1.2
        have hxv : j x ∈ ev.source := hx.1.2
        have hxv' : j x ∈ ev'.source := hx.2
        have htrV : ContDiffOn ℂ ω (ev' ∘ ev.symm) (ev.symm.trans ev').source := by
          have hc : ev.symm.trans ev' ∈ contDiffGroupoid ω 𝓘(ℂ, Coordinates (d + 1)) :=
            HasGroupoid.compatible (chart_mem_atlas _ v) (chart_mem_atlas _ v')
          simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
            Function.comp_assoc] using (mem_groupoid_of_pregroupoid.mp hc).1
        have hdiff_trV : DifferentiableAt ℂ (ev' ∘ ev.symm) (ev (j x)) := by
          have hmem : ev (j x) ∈ (ev.symm.trans ev').source := by
            refine ⟨ev.map_source hxv, ?_⟩
            change ev.symm (ev (j x)) ∈ ev'.source; rw [ev.left_inv hxv]; exact hxv'
          exact (htrV.differentiableOn (by simp)).differentiableAt
            ((ev.symm.trans ev').open_source.mem_nhds hmem)
        have hdiff_s' : DifferentiableAt ℂ (s.sec i' ∘ ev'.symm) (ev' (j x)) := by
          let U' := ev'.target ∩ ev'.symm ⁻¹' L.openSet i'
          have hU'_open : IsOpen U' :=
            ev'.symm.continuousOn.isOpen_inter_preimage ev'.open_target (hL.1 i')
          have hmem : ev' (j x) ∈ U' := by
            refine ⟨ev'.map_source hxv', ?_⟩
            change ev'.symm (ev' (j x)) ∈ L.openSet i'; rw [ev'.left_inv hxv']; exact hxi'
          exact ((hs_cd i' v').differentiableOn (by simp)).differentiableAt (hU'_open.mem_nhds hmem)
        have hdiff_L : DifferentiableAt ℂ (fun w => L.trans i i' (ev.symm w) 0 0) (ev (j x)) := by
          have hL_cd := (contMDiffOn_iff.mp (hL.2.2.1 i i' 0 0)).2 v (0 : ℂ)
          let UL := ev.target ∩ ev.symm ⁻¹' (L.openSet i ∩ L.openSet i')
          have hUL_open : IsOpen UL :=
            ev.symm.continuousOn.isOpen_inter_preimage ev.open_target ((hL.1 i).inter (hL.1 i'))
          have hmem : ev (j x) ∈ UL := by
            refine ⟨ev.map_source hxv, ?_⟩
            change ev.symm (ev (j x)) ∈ L.openSet i ∩ L.openSet i'
            rw [ev.left_inv hxv]; exact ⟨hxi, hxi'⟩
          have hL_cd' : ContDiffOn ℂ ω (fun w => L.trans i i' (ev.symm w) 0 0) UL := by
            simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
              chartAt_self_eq, Function.comp_def, UL, Set.preimage_inter] using hL_cd
          exact (hL_cd'.differentiableOn (by simp)).differentiableAt (hUL_open.mem_nhds hmem)
        have hvalV : (ev' ∘ ev.symm) (ev (j x)) = ev' (j x) := by
          change ev' (ev.symm (ev (j x))) = ev' (j x); rw [ev.left_inv hxv]
        have hdiff_g : DifferentiableAt ℂ ((s.sec i' ∘ ev'.symm) ∘ (ev' ∘ ev.symm)) (ev (j x)) :=
          (hvalV.symm ▸ hdiff_s').comp (ev (j x)) hdiff_trV
        have hg_zero : ((s.sec i' ∘ ev'.symm) ∘ (ev' ∘ ev.symm)) (ev (j x)) = 0 := by
          change s.sec i' (ev'.symm (ev' (ev.symm (ev (j x))))) = 0
          rw [ev.left_inv hxv, ev'.left_inv hxv']
          exact hs_zero x i' hxi'
        have hL_val : L.trans i i' (ev.symm (ev (j x))) 0 0 = L.trans i i' (j x) 0 0 := by
          rw [ev.left_inv hxv]
        have hev : (s.sec i ∘ ev.symm) =ᶠ[𝓝 (ev (j x))]
            (fun w => L.trans i i' (ev.symm w) 0 0 *
              ((s.sec i' ∘ ev'.symm) ((ev' ∘ ev.symm) w))) := by
          let W := (ev.symm.trans ev').source ∩ ev.symm ⁻¹' (L.openSet i ∩ L.openSet i')
          have hW_open : IsOpen W := by
            have h1 := ev.symm.continuousOn.isOpen_inter_preimage ev.open_target
              ((hL.1 i).inter (hL.1 i'))
            have h2 : W = (ev.symm.trans ev').source ∩
                (ev.target ∩ ev.symm ⁻¹' (L.openSet i ∩ L.openSet i')) := by
              ext w; simp only [W, Set.mem_inter_iff]; constructor
              · intro ⟨h1, h2⟩; exact ⟨h1, h1.1, h2⟩
              · intro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
            rw [h2]; exact (ev.symm.trans ev').open_source.inter h1
          have hxW : ev (j x) ∈ W := by
            refine ⟨⟨ev.map_source hxv, ?_⟩, ?_⟩
            · change ev.symm (ev (j x)) ∈ ev'.source; rw [ev.left_inv hxv]; exact hxv'
            · change ev.symm (ev (j x)) ∈ L.openSet i ∩ L.openSet i'
              rw [ev.left_inv hxv]; exact ⟨hxi, hxi'⟩
          filter_upwards [hW_open.mem_nhds hxW] with w hw
          have hv' : ev.symm w ∈ ev'.source := hw.1.2
          change s.sec i (ev.symm w) =
            L.trans i i' (ev.symm w) 0 0 * s.sec i' (ev'.symm (ev' (ev.symm w)))
          rw [ev'.left_inv hv']
          exact s.sec_compat i i' (ev.symm w) hw.2
        have hfd_mul : fderiv ℂ (s.sec i ∘ ev.symm) (ev (j x)) =
            L.trans i i' (j x) 0 0 •
              ((fderiv ℂ (s.sec i' ∘ ev'.symm) (ev' (j x))).comp
                (fderiv ℂ (ev' ∘ ev.symm) (ev (j x)))) := by
          have hmul := (hdiff_L.hasFDerivAt.mul hdiff_g.hasFDerivAt).fderiv
          rw [hev.fderiv_eq]
          change fderiv ℂ ((fun w => L.trans i i' (ev.symm w) 0 0) *
            ((s.sec i' ∘ ev'.symm) ∘ (ev' ∘ ev.symm))) (ev (j x)) = _
          rw [hmul, hg_zero, hL_val]
          rw [fderiv_comp (ev (j x)) (hvalV.symm ▸ hdiff_s') hdiff_trV, hvalV]
          ext v
          simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
        ext a q
        rw [Fin.eq_zero a]
        simp only [pullbackData, tangentBundleData, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.of_apply]
        change fderiv ℂ (s.sec i ∘ ev.symm) (ev (j x)) (Pi.single q 1) =
          ∑ r : Fin (d + 1), (L.trans i i' (j x) 0 0 *
            fderiv ℂ (s.sec i' ∘ ev'.symm) (ev' (j x)) (Pi.single r 1)) *
            fderiv ℂ (ev' ∘ ev.symm) (ev (j x)) (Pi.single q 1) r
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, clm_pi_comp_scalar, hfd_mul, ContinuousLinearMap.smul_apply,
          smul_eq_mul] }
  refine ⟨ι, π, fun (m : M.Carrier) (v : V.Carrier) (i : L.Idx) x
      (hx : x ∈ (chartAt (Coordinates d) m).source ∩
        (j ⁻¹' (chartAt (Coordinates (d + 1)) v).source) ∩ (j ⁻¹' L.openSet i)) => ⟨?_, ?_, ?_⟩⟩
  · -- `π * ι = 0`
    let em := chartAt (Coordinates d) m
    let ev := chartAt (Coordinates (d + 1)) v
    have hxm : x ∈ em.source := hx.1.1
    have hxv : j x ∈ ev.source := hx.1.2
    have hxi : j x ∈ L.openSet i := hx.2
    have hdiff_s : DifferentiableAt ℂ (s.sec i ∘ ev.symm) (ev (j x)) := by
      let U := ev.target ∩ ev.symm ⁻¹' L.openSet i
      have hU_open : IsOpen U :=
        ev.symm.continuousOn.isOpen_inter_preimage ev.open_target (hL.1 i)
      have hmem : ev (j x) ∈ U := by
        refine ⟨ev.map_source hxv, ?_⟩
        change ev.symm (ev (j x)) ∈ L.openSet i; rw [ev.left_inv hxv]; exact hxi
      exact ((hs_cd i v).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hmem)
    have hdiff_j : DifferentiableAt ℂ (ev ∘ j ∘ em.symm) (em x) := by
      let U := em.target ∩ em.symm ⁻¹' (j ⁻¹' ev.source)
      have hU_open : IsOpen U :=
        em.symm.continuousOn.isOpen_inter_preimage em.open_target
          (ev.open_source.preimage hj_holo.continuous)
      have hmem : em x ∈ U := by
        refine ⟨em.map_source hxm, ?_⟩
        change j (em.symm (em x)) ∈ ev.source; rw [em.left_inv hxm]; exact hxv
      exact ((hj_cd v m).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hmem)
    have hvalJ : (ev ∘ j ∘ em.symm) (em x) = ev (j x) := by
      change ev (j (em.symm (em x))) = ev (j x); rw [em.left_inv hxm]
    have hev0 : ((s.sec i ∘ ev.symm) ∘ (ev ∘ j ∘ em.symm)) =ᶠ[𝓝 (em x)]
        Function.const (Coordinates d) (0 : ℂ) := by
      let W := em.target ∩ em.symm ⁻¹' (j ⁻¹' (ev.source ∩ L.openSet i))
      have hW_open : IsOpen W :=
        em.symm.continuousOn.isOpen_inter_preimage em.open_target
          ((ev.open_source.inter (hL.1 i)).preimage hj_holo.continuous)
      have hxW : em x ∈ W := by
        refine ⟨em.map_source hxm, ?_⟩
        change j (em.symm (em x)) ∈ ev.source ∩ L.openSet i
        rw [em.left_inv hxm]; exact ⟨hxv, hxi⟩
      filter_upwards [hW_open.mem_nhds hxW] with w hw
      change s.sec i (ev.symm (ev (j (em.symm w)))) = 0
      rw [ev.left_inv hw.2.1]
      exact hs_zero (em.symm w) i hw.2.2
    have hfd0 : (fderiv ℂ (s.sec i ∘ ev.symm) (ev (j x))).comp
        (fderiv ℂ (ev ∘ j ∘ em.symm) (em x)) = 0 := by
      rw [← hvalJ, ← fderiv_comp (em x) (hvalJ.symm ▸ hdiff_s) hdiff_j, hev0.fderiv_eq,
        fderiv_const]
      rfl
    ext a q
    rw [Fin.eq_zero a]
    simp only [ι, π, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [clm_pi_comp_scalar, hfd0, ContinuousLinearMap.zero_apply]
  · -- `ι` injective
    have hxm : x ∈ (chartAt (Coordinates d) m).source := hx.1.1
    have hxv : j x ∈ (chartAt (Coordinates (d + 1)) v).source := hx.1.2
    have hxx : x ∈ (chartAt (Coordinates d) x).source := mem_chart_source _ x
    have hjx : j x ∈ (chartAt (Coordinates (d + 1)) (j x)).source := mem_chart_source _ (j x)
    have hT_M := isHolVecBundle_tangentBundleData d M.Carrier
    have hT_V := isHolVecBundle_tangentBundleData (d + 1) V.Carrier
    have hmf_eq : Matrix.mulVecLin (ι.map (j x) x x) =
        (mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) j x).toLinearMap := by
      apply LinearMap.ext
      intro u
      ext p
      have hmf : mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) j x =
          fderiv ℂ (chartAt (Coordinates (d + 1)) (j x) ∘ j ∘ (chartAt (Coordinates d) x).symm)
            (chartAt (Coordinates d) x x) := by
        rw [MDifferentiableAt.mfderiv ((hj_holo x).mdifferentiableAt (by simp))]
        simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Set.range_id, fderivWithin_univ, Function.comp_def]
        rfl
      let L : Coordinates d →L[ℂ] Coordinates (d + 1) :=
        fderiv ℂ (chartAt (Coordinates (d + 1)) (j x) ∘ j ∘ (chartAt (Coordinates d) x).symm)
          (chartAt (Coordinates d) x x)
      have hmf_u : mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) j x u = L u :=
        congrArg (fun F => F u) hmf
      have hu : u = ∑ q : Fin d, u q • Pi.single q (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      change (ι.map (j x) x x *ᵥ u) p =
        (mfderiv 𝓘(ℂ, Coordinates d) 𝓘(ℂ, Coordinates (d + 1)) j x u) p
      rw [hmf_u]
      have hLu : L u = ∑ q : Fin d, u q • L (Pi.single q (1 : ℂ)) := by
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        exact map_smul L (u q) (Pi.single q (1 : ℂ))
      rw [hLu]
      simp only [ι, L, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    intro u₁ u₂ hu
    have h1 : ι.map (j x) x x *ᵥ ((tangentBundleData d M.Carrier).trans x m x *ᵥ u₁) =
        ι.map (j x) x x *ᵥ ((tangentBundleData d M.Carrier).trans x m x *ᵥ u₂) := by
      have hmul : (tangentBundleData (d + 1) V.Carrier).trans (j x) v (j x) *ᵥ (ι.map v m x *ᵥ u₁) =
          (tangentBundleData (d + 1) V.Carrier).trans (j x) v (j x) *ᵥ (ι.map v m x *ᵥ u₂) :=
        congrArg _ hu
      have hL : (tangentBundleData (d + 1) V.Carrier).trans (j x) v (j x) *
          ι.map v m x = ι.map (j x) x x * (tangentBundleData d M.Carrier).trans x m x := by
        have hc := ι.map_compat (j x) v m m x ⟨⟨⟨hjx, hxv⟩, hxm⟩, hxm⟩
        have hc2 := ι.map_compat (j x) (j x) m x x ⟨⟨⟨hjx, hjx⟩, hxm⟩, hxx⟩
        simp only [pullbackData] at hc hc2
        rw [hT_M.2.2.2.1 m x hxm, Matrix.mul_one] at hc
        rw [hT_V.2.2.2.1 (j x) (j x) hjx, Matrix.one_mul] at hc2
        rw [← hc, hc2]
      simpa only [Matrix.mulVec_mulVec, hL] using hmul
    have h2 : (tangentBundleData d M.Carrier).trans x m x *ᵥ u₁ =
        (tangentBundleData d M.Carrier).trans x m x *ᵥ u₂ := by
      apply hj_imm x
      have h1' : Matrix.mulVecLin (ι.map (j x) x x) _ = Matrix.mulVecLin (ι.map (j x) x x) _ := h1
      rw [hmf_eq] at h1'
      exact h1'
    have hinv := bundle_trans_inv hT_M ⟨hxm, hxx⟩
    have h3 := congrArg (Matrix.mulVec ((tangentBundleData d M.Carrier).trans m x x)) h2
    simpa [Matrix.mulVec_mulVec, hinv] using h3
  · -- `π` surjective
    have hxv : j x ∈ (chartAt (Coordinates (d + 1)) v).source := hx.1.2
    have hxi : j x ∈ L.openSet i := hx.2
    have hjx : j x ∈ (chartAt (Coordinates (d + 1)) (j x)).source := mem_chart_source _ (j x)
    have hne_mat : π.map i v x ≠ 0 := by
      intro h0
      have hc := π.map_compat i i (j x) v x ⟨⟨⟨hxi, hxi⟩, hjx⟩, hxv⟩
      rw [h0, Matrix.mul_zero, Matrix.zero_mul] at hc
      apply htrans x i hxi
      have hmdiff : MDifferentiableAt 𝓘(ℂ, Coordinates (d + 1)) 𝓘(ℂ) (s.sec i) (j x) :=
        ((s.sec_holo i (j x) hxi).contMDiffAt ((hL.1 i).mem_nhds hxi)).mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℂ, Coordinates (d + 1)) 𝓘(ℂ) (s.sec i) (j x) =
          fderiv ℂ (s.sec i ∘ (chartAt (Coordinates (d + 1)) (j x)).symm)
            (chartAt (Coordinates (d + 1)) (j x) (j x)) := by
        rw [MDifferentiableAt.mfderiv hmdiff]
        simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm, Set.range_id, chartAt_self_eq, fderivWithin_univ,
          Function.comp_def]
        rfl
      rw [hmf]
      ext u
      have hu : u = ∑ q : Fin (d + 1), u q • Pi.single q (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu, map_sum]
      change (∑ q : Fin (d + 1),
        (fderiv ℂ (s.sec i ∘ (chartAt (Coordinates (d + 1)) (j x)).symm)
          (chartAt (Coordinates (d + 1)) (j x) (j x))) (u q • Pi.single q 1)) = 0
      refine Finset.sum_eq_zero fun q _ => ?_
      have hq : fderiv ℂ (s.sec i ∘ (chartAt (Coordinates (d + 1)) (j x)).symm)
          (chartAt (Coordinates (d + 1)) (j x) (j x)) (Pi.single q 1) = 0 :=
        congrFun (congrFun hc 0) q
      rw [map_smul, hq, smul_zero]
    have hex : ∃ q₀ : Fin (d + 1), π.map i v x 0 q₀ ≠ 0 := by
      by_contra h
      push Not at h
      apply hne_mat
      ext a q
      rw [Fin.eq_zero a]
      exact h q
    rcases hex with ⟨q₀, hq₀⟩
    intro w
    refine ⟨(w 0 / π.map i v x 0 q₀) • Pi.single q₀ 1, ?_⟩
    ext a
    rw [Fin.eq_zero a]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm, div_mul_cancel₀ _ hq₀]

/-! ### Concrete Spin Isomorphism `L_M ⊗ L_M ≅ det(T_M)` -/

noncomputable def L_M : BundleData MCarrier 1 :=
  pullbackData Subtype.val (bidegLineData 1 2)

lemma isHolVecBundle_L_M :
    letI := mChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
    IsHolVecBundle 6 L_M := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  exact isHolVecBundle_pullbackData contMDiff_mIncl (isHolVecBundle_bidegLineData 1 2)

lemma det_T_CP_iso (n : ℕ) :
    letI := cpChartedSpace n
    haveI : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
    HolBundleIso n (detData (tangentBundleData n (CP n))) (oPowCPData n (1 + n)) := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  have hO := isHolVecBundle_trivialLineData n (CP n)
  have hD := isHolVecBundle_oDiagCPData n (1 + n)
  have hT := isHolVecBundle_tangentBundleData n (CP n)
  have hdetO : detData (trivialLineData (CP n)) = trivialLineData (CP n) := by
    unfold detData trivialLineData
    congr 1
    ext _ _ _ i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
  have hses_det := detBundle_ses_iso hO hD hT (eulerSES n)
  rw [hdetO] at hses_det
  have h1 := holBundleIso_trans (isHolVecBundle_detData hT)
    (isHolVecBundle_tensorLineData hO (isHolVecBundle_detData hT))
    (isHolVecBundle_detData hD)
    (holBundleIso_symm (holBundleIso_tensor_trivial_left (isHolVecBundle_detData hT))) hses_det
  exact holBundleIso_trans (isHolVecBundle_detData hT) (isHolVecBundle_detData hD)
    (isHolVecBundle_oPowCPData n (1 + n)) h1 (holBundleIso_det_oDiagCP n (1 + n))

lemma spin_iso_M :
    letI := mChartedSpace
    haveI : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
    HolBundleIso 6 (tensorLineData L_M L_M) (detData (tangentBundleData 6 MCarrier)) := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  -- Step 1: `det(T_V) ≅ bidegLineData 3 6` on `V = CP 2 × CP 5`
  let T₂ := letI := cpChartedSpace 2; tangentBundleData 2 (CP 2)
  let T₅ := letI := cpChartedSpace 5; tangentBundleData 5 (CP 5)
  have hT₂ : letI := cpChartedSpace 2; haveI := isManifold_CP 2; IsHolVecBundle 2 T₂ :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2; isHolVecBundle_tangentBundleData 2 (CP 2)
  have hT₅ : letI := cpChartedSpace 5; haveI := isManifold_CP 5; IsHolVecBundle 5 T₅ :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5; isHolVecBundle_tangentBundleData 5 (CP 5)
  have hP₂ : IsHolVecBundle 7 (pullbackData Prod.fst T₂) :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2
    isHolVecBundle_pullbackData contMDiff_fst_cpProd hT₂
  have hP₅ : IsHolVecBundle 7 (pullbackData Prod.snd T₅) :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5
    isHolVecBundle_pullbackData contMDiff_snd_cpProd hT₅
  have hTV : IsHolVecBundle 7 (tangentBundleData 7 (CP 2 × CP 5)) :=
    isHolVecBundle_tangentBundleData 7 (CP 2 × CP 5)
  have hdet_V_prod := detBundle_ses_iso hP₂ hTV hP₅ prodTangentSES
  have hdet_2 : HolBundleIso 7 (detData (pullbackData Prod.fst T₂)) (bidegLineData 3 0) := by
    have hpb : HolBundleIso 7 (pullbackData Prod.fst (detData T₂))
        (pullbackData Prod.fst (oPowCPData 2 3)) :=
      letI := cpChartedSpace 2; haveI := isManifold_CP 2
      holBundleIso_pullback contMDiff_fst_cpProd (det_T_CP_iso 2)
    have hO3 : IsHolVecBundle 7 (pullbackData Prod.fst (oPowCPData 2 3)) :=
      letI := cpChartedSpace 2; haveI := isManifold_CP 2
      isHolVecBundle_pullbackData contMDiff_fst_cpProd (isHolVecBundle_oPowCPData 2 3)
    exact holBundleIso_trans (isHolVecBundle_detData hP₂) hO3
      (isHolVecBundle_bidegLineData 3 0) hpb (holBundleIso_pullback_oPow_fst 3)
  have hdet_5 : HolBundleIso 7 (detData (pullbackData Prod.snd T₅)) (bidegLineData 0 6) := by
    have hpb : HolBundleIso 7 (pullbackData Prod.snd (detData T₅))
        (pullbackData Prod.snd (oPowCPData 5 6)) :=
      letI := cpChartedSpace 5; haveI := isManifold_CP 5
      holBundleIso_pullback contMDiff_snd_cpProd (det_T_CP_iso 5)
    have hO6 : IsHolVecBundle 7 (pullbackData Prod.snd (oPowCPData 5 6)) :=
      letI := cpChartedSpace 5; haveI := isManifold_CP 5
      isHolVecBundle_pullbackData contMDiff_snd_cpProd (isHolVecBundle_oPowCPData 5 6)
    exact holBundleIso_trans (isHolVecBundle_detData hP₅) hO6
      (isHolVecBundle_bidegLineData 0 6) hpb (holBundleIso_pullback_oPow_snd 6)
  have hdet_V_36 : HolBundleIso 7 (detData (tangentBundleData 7 (CP 2 × CP 5)))
      (bidegLineData 3 6) := by
    have h1 := holBundleIso_trans (isHolVecBundle_detData hTV)
      (isHolVecBundle_tensorLineData (isHolVecBundle_detData hP₂) (isHolVecBundle_detData hP₅))
      (isHolVecBundle_tensorLineData (isHolVecBundle_bidegLineData 3 0)
        (isHolVecBundle_bidegLineData 0 6))
      (holBundleIso_symm hdet_V_prod) (holBundleIso_tensor hdet_2 hdet_5)
    exact holBundleIso_trans (isHolVecBundle_detData hTV)
      (isHolVecBundle_tensorLineData (isHolVecBundle_bidegLineData 3 0)
        (isHolVecBundle_bidegLineData 0 6))
      (isHolVecBundle_bidegLineData 3 6) h1 (holBundleIso_bideg_tensor 3 0 0 6)
  -- Step 2: `O(1,2) ⊗ O(1,2) ⊗ O(1,2) ≅ O(3,6)` on `V`
  have hL3_36 : HolBundleIso 7
      (tensorLineData (tensorLineData (bidegLineData 1 2) (bidegLineData 1 2)) (bidegLineData 1 2))
      (bidegLineData 3 6) :=
    holBundleIso_trans
      (isHolVecBundle_tensorLineData
        (isHolVecBundle_tensorLineData (isHolVecBundle_bidegLineData 1 2)
          (isHolVecBundle_bidegLineData 1 2))
        (isHolVecBundle_bidegLineData 1 2))
      (isHolVecBundle_tensorLineData (isHolVecBundle_bidegLineData 2 4)
        (isHolVecBundle_bidegLineData 1 2))
      (isHolVecBundle_bidegLineData 3 6)
      (holBundleIso_tensor (holBundleIso_bideg_tensor 1 2 1 2)
        (holBundleIso_refl (isHolVecBundle_bidegLineData 1 2)))
      (holBundleIso_bideg_tensor 2 4 1 2)
  have hL3_detV : HolBundleIso 7
      (tensorLineData (tensorLineData (bidegLineData 1 2) (bidegLineData 1 2)) (bidegLineData 1 2))
      (detData (tangentBundleData 7 (CP 2 × CP 5))) :=
    holBundleIso_trans
      (isHolVecBundle_tensorLineData
        (isHolVecBundle_tensorLineData (isHolVecBundle_bidegLineData 1 2)
          (isHolVecBundle_bidegLineData 1 2))
        (isHolVecBundle_bidegLineData 1 2))
      (isHolVecBundle_bidegLineData 3 6)
      (isHolVecBundle_detData hTV)
      hL3_36 (holBundleIso_symm hdet_V_36)
  -- Step 3: Pull back to `M` and combine with Adjunction SES + line-bundle cancellation
  have hTM : IsHolVecBundle 6 (tangentBundleData 6 MCarrier) :=
    isHolVecBundle_tangentBundleData 6 MCarrier
  have hjTV : IsHolVecBundle 6 (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) :=
    isHolVecBundle_pullbackData contMDiff_mIncl hTV
  have hLM := isHolVecBundle_L_M
  have hpb_L3 : HolBundleIso 6 (tensorLineData (tensorLineData L_M L_M) L_M)
      (detData (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5)))) :=
    holBundleIso_pullback contMDiff_mIncl hL3_detV
  have hadj : HolBundleSES 6 (tangentBundleData 6 MCarrier)
      (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) L_M :=
    adjunctionSES_of_transverse M_smoothProj V_smoothProj Subtype.val (bidegLineData 1 2) hTZL_M
  have hdet_LM : detData L_M = L_M := by
    unfold detData L_M
    cases h : pullbackData Subtype.val (bidegLineData 1 2)
    congr 1
    ext i j x a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [Matrix.det_fin_one]
  have hdet_adj := detBundle_ses_iso hTM hjTV hLM hadj
  rw [hdet_LM] at hdet_adj
  have hcancel := holBundleIso_trans
    (isHolVecBundle_tensorLineData (isHolVecBundle_tensorLineData hLM hLM) hLM)
    (isHolVecBundle_detData hjTV)
    (isHolVecBundle_tensorLineData (isHolVecBundle_detData hTM) hLM)
    hpb_L3 (holBundleIso_symm hdet_adj)
  exact holBundleIso_tensor_cancel_right (isHolVecBundle_tensorLineData hLM hLM)
    (isHolVecBundle_detData hTM) hLM hcancel

/-! ## Section 6: Cohomology, Spin class, and Hirzebruch signature `-16` -/

lemma c1_trivial_eq_zero (T : ProjectiveCohomologyTheory) {d : ℕ} (X : SmoothProj d) :
    letI := T.ring X
    T.c X (trivialLineData X.Carrier) 1 = 0 := by
  let _ := X.top; let _ := X.charted; have _ := X.manifold
  let _ := T.ring X
  have hO := isHolVecBundle_trivialLineData d X.Carrier
  have hiso := holBundleIso_tensor_trivial_left hO
  have h1 : T.c X (tensorLineData (trivialLineData X.Carrier) (trivialLineData X.Carrier)) 1 =
      T.c X (trivialLineData X.Carrier) 1 :=
    T.c_iso X _ _ 1 (isHolVecBundle_tensorLineData hO hO) hO hiso
  rw [T.c1_tensor X _ _ hO hO] at h1
  have hsub := congrArg (fun a => a - T.c X (trivialLineData X.Carrier) 1) h1
  simpa using hsub

lemma c_oDiagCP_succ (T : ProjectiveCohomologyTheory) (n k m : ℕ) :
    letI := T.ring (cpSmoothProj n)
    T.c (cpSmoothProj n) (oDiagCPData n (1 + k)) (m + 1) =
      T.c (cpSmoothProj n) (oDiagCPData n k) (m + 1) +
        T.c (cpSmoothProj n) (oLineCPData n) 1 * T.c (cpSmoothProj n) (oDiagCPData n k) m := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  let _ := T.ring (cpSmoothProj n)
  have hL := isHolVecBundle_oLineCPData n
  have hD := isHolVecBundle_oDiagCPData n k
  have hD' := isHolVecBundle_oDiagCPData n (1 + k)
  have hDS : IsHolVecBundle n (directSumData (oLineCPData n) (oDiagCPData n k)) :=
    isHolVecBundle_directSumData hL hD
  have hiso := holBundleIso_oDiagCP_succ n k
  have hses := holBundleSES_directSum hL hD
  have h1 : T.c (cpSmoothProj n) (oDiagCPData n (1 + k)) (m + 1) =
      T.c (cpSmoothProj n) (directSumData (oLineCPData n) (oDiagCPData n k)) (m + 1) :=
    (T.c_iso (cpSmoothProj n) _ _ (m + 1) hDS hD' hiso).symm
  rw [h1]
  have hses_c := T.c_ses (cpSmoothProj n) (oLineCPData n)
    (directSumData (oLineCPData n) (oDiagCPData n k)) (oDiagCPData n k) (m + 1)
    hL hDS hD hses
  rw [hses_c, Finset.sum_range_succ', T.c_zero (cpSmoothProj n) (oLineCPData n) hL,
      one_mul, Nat.sub_zero]
  rw [Finset.sum_range_succ', Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hrest : (∑ x ∈ Finset.range m,
      T.c (cpSmoothProj n) (oLineCPData n) (x + 1 + 1) *
        T.c (cpSmoothProj n) (oDiagCPData n k) (m + 1 - (x + 1 + 1))) = 0 :=
    Finset.sum_eq_zero fun x _ => by
      rw [T.c_gt (cpSmoothProj n) (oLineCPData n) (x + 1 + 1) hL (by omega), zero_mul]
  rw [hrest, zero_add, add_comm]

lemma c_T_CP_eq_oDiag (T : ProjectiveCohomologyTheory) (n k : ℕ) :
    letI := cpChartedSpace n
    T.c (cpSmoothProj n) (tangentBundleData n (CP n)) k =
      T.c (cpSmoothProj n) (oDiagCPData n (1 + n)) k := by
  let _ := cpChartedSpace n
  have : IsManifold 𝓘(ℂ, Coordinates n) ω (CP n) := isManifold_CP n
  let _ := T.ring (cpSmoothProj n)
  have hO := isHolVecBundle_trivialLineData n (CP n)
  have hD := isHolVecBundle_oDiagCPData n (1 + n)
  have hT := isHolVecBundle_tangentBundleData n (CP n)
  have hses := T.c_ses (cpSmoothProj n) (trivialLineData (CP n)) (oDiagCPData n (1 + n))
    (tangentBundleData n (CP n)) k hO hD hT (eulerSES n)
  rw [hses, Finset.sum_range_succ', T.c_zero (cpSmoothProj n) (trivialLineData (CP n)) hO,
      one_mul, Nat.sub_zero]
  have hrest : (∑ i ∈ Finset.range k,
      T.c (cpSmoothProj n) (trivialLineData (CP n)) (i + 1) *
        T.c (cpSmoothProj n) (tangentBundleData n (CP n)) (k - (i + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    cases i with
    | zero =>
      have h0 : T.c (cpSmoothProj n) (trivialLineData (CP n)) 1 = 0 :=
        c1_trivial_eq_zero T (cpSmoothProj n)
      rw [zero_add, h0, zero_mul]
    | succ i' =>
      rw [T.c_gt (cpSmoothProj n) (trivialLineData (CP n)) (i' + 2) hO (by omega), zero_mul]
  rw [hrest, zero_add]

lemma c_CP2_values (T : ProjectiveCohomologyTheory) :
    letI := cpChartedSpace 2
    letI := T.ring (cpSmoothProj 2)
    let H := T.c (cpSmoothProj 2) (oLineCPData 2) 1
    T.c (cpSmoothProj 2) (tangentBundleData 2 (CP 2)) 1 = 3 * H ∧
    T.c (cpSmoothProj 2) (tangentBundleData 2 (CP 2)) 2 = 3 * H ^ 2 ∧
    H ^ 3 = 0 := by
  let _ := cpChartedSpace 2
  have : IsManifold 𝓘(ℂ, Coordinates 2) ω (CP 2) := isManifold_CP 2
  let _ := T.ring (cpSmoothProj 2)
  set H := T.c (cpSmoothProj 2) (oLineCPData 2) 1
  have hL := isHolVecBundle_oLineCPData 2
  have hD1 := isHolVecBundle_oDiagCPData 2 1
  have hD2 := isHolVecBundle_oDiagCPData 2 2
  have hD3 := isHolVecBundle_oDiagCPData 2 3
  have hT := isHolVecBundle_tangentBundleData 2 (CP 2)
  have h10 : T.c (cpSmoothProj 2) (oDiagCPData 2 1) 0 = 1 := T.c_zero _ _ hD1
  have h11 : T.c (cpSmoothProj 2) (oDiagCPData 2 1) 1 = H :=
    (T.c_iso (cpSmoothProj 2) _ _ 1 hL hD1 (holBundleIso_oDiagCP_one 2)).symm
  have h12 : T.c (cpSmoothProj 2) (oDiagCPData 2 1) 2 = 0 := T.c_gt _ _ 2 hD1 (by omega)
  have h13 : T.c (cpSmoothProj 2) (oDiagCPData 2 1) 3 = 0 := T.c_gt _ _ 3 hD1 (by omega)
  have h20 : T.c (cpSmoothProj 2) (oDiagCPData 2 2) 0 = 1 := T.c_zero _ _ hD2
  have h21 : T.c (cpSmoothProj 2) (oDiagCPData 2 2) 1 = 2 * H := by
    have := c_oDiagCP_succ T 2 1 0; rw [h11, h10] at this; linear_combination this
  have h22 : T.c (cpSmoothProj 2) (oDiagCPData 2 2) 2 = H ^ 2 := by
    have := c_oDiagCP_succ T 2 1 1; rw [h12, h11] at this; linear_combination this
  have h23 : T.c (cpSmoothProj 2) (oDiagCPData 2 2) 3 = 0 := T.c_gt _ _ 3 hD2 (by omega)
  have h31 : T.c (cpSmoothProj 2) (oDiagCPData 2 3) 1 = 3 * H := by
    have := c_oDiagCP_succ T 2 2 0; rw [h21, h20] at this; linear_combination this
  have h32 : T.c (cpSmoothProj 2) (oDiagCPData 2 3) 2 = 3 * H ^ 2 := by
    have := c_oDiagCP_succ T 2 2 1; rw [h22, h21] at this; linear_combination this
  have h33 : T.c (cpSmoothProj 2) (oDiagCPData 2 3) 3 = H ^ 3 := by
    have := c_oDiagCP_succ T 2 2 2; rw [h23, h22] at this; linear_combination this
  refine ⟨by rw [c_T_CP_eq_oDiag, h31], by rw [c_T_CP_eq_oDiag, h32], ?_⟩
  have h0 : T.c (cpSmoothProj 2) (tangentBundleData 2 (CP 2)) 3 = 0 := T.c_gt _ _ 3 hT (by omega)
  rw [c_T_CP_eq_oDiag, h33] at h0
  exact h0

lemma c_CP5_values (T : ProjectiveCohomologyTheory) :
    letI := cpChartedSpace 5
    letI := T.ring (cpSmoothProj 5)
    let H := T.c (cpSmoothProj 5) (oLineCPData 5) 1
    T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 1 = 6 * H ∧
    T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 2 = 15 * H ^ 2 ∧
    T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 3 = 20 * H ^ 3 ∧
    T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 4 = 15 * H ^ 4 ∧
    T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 5 = 6 * H ^ 5 ∧
    H ^ 6 = 0 := by
  let _ := cpChartedSpace 5
  have : IsManifold 𝓘(ℂ, Coordinates 5) ω (CP 5) := isManifold_CP 5
  let _ := T.ring (cpSmoothProj 5)
  set H := T.c (cpSmoothProj 5) (oLineCPData 5) 1
  have hL := isHolVecBundle_oLineCPData 5
  have hD1 := isHolVecBundle_oDiagCPData 5 1
  have hD2 := isHolVecBundle_oDiagCPData 5 2
  have hD3 := isHolVecBundle_oDiagCPData 5 3
  have hD4 := isHolVecBundle_oDiagCPData 5 4
  have hD5 := isHolVecBundle_oDiagCPData 5 5
  have hT := isHolVecBundle_tangentBundleData 5 (CP 5)
  have h10 := T.c_zero (cpSmoothProj 5) _ hD1
  have h11 : T.c (cpSmoothProj 5) (oDiagCPData 5 1) 1 = H :=
    (T.c_iso (cpSmoothProj 5) _ _ 1 hL hD1 (holBundleIso_oDiagCP_one 5)).symm
  have h12 := T.c_gt (cpSmoothProj 5) _ 2 hD1 (by omega)
  have h20 := T.c_zero (cpSmoothProj 5) _ hD2
  have h21 : T.c (cpSmoothProj 5) (oDiagCPData 5 2) 1 = 2 * H := by
    have := c_oDiagCP_succ T 5 1 0; rw [h11, h10] at this; linear_combination this
  have h22 : T.c (cpSmoothProj 5) (oDiagCPData 5 2) 2 = H ^ 2 := by
    have := c_oDiagCP_succ T 5 1 1; rw [h12, h11] at this; linear_combination this
  have h23 := T.c_gt (cpSmoothProj 5) _ 3 hD2 (by omega)
  have h30 := T.c_zero (cpSmoothProj 5) _ hD3
  have h31 : T.c (cpSmoothProj 5) (oDiagCPData 5 3) 1 = 3 * H := by
    have := c_oDiagCP_succ T 5 2 0; rw [h21, h20] at this; linear_combination this
  have h32 : T.c (cpSmoothProj 5) (oDiagCPData 5 3) 2 = 3 * H ^ 2 := by
    have := c_oDiagCP_succ T 5 2 1; rw [h22, h21] at this; linear_combination this
  have h33 : T.c (cpSmoothProj 5) (oDiagCPData 5 3) 3 = H ^ 3 := by
    have := c_oDiagCP_succ T 5 2 2; rw [h23, h22] at this; linear_combination this
  have h34 := T.c_gt (cpSmoothProj 5) _ 4 hD3 (by omega)
  have h40 := T.c_zero (cpSmoothProj 5) _ hD4
  have h41 : T.c (cpSmoothProj 5) (oDiagCPData 5 4) 1 = 4 * H := by
    have := c_oDiagCP_succ T 5 3 0; rw [h31, h30] at this; linear_combination this
  have h42 : T.c (cpSmoothProj 5) (oDiagCPData 5 4) 2 = 6 * H ^ 2 := by
    have := c_oDiagCP_succ T 5 3 1; rw [h32, h31] at this; linear_combination this
  have h43 : T.c (cpSmoothProj 5) (oDiagCPData 5 4) 3 = 4 * H ^ 3 := by
    have := c_oDiagCP_succ T 5 3 2; rw [h33, h32] at this; linear_combination this
  have h44 : T.c (cpSmoothProj 5) (oDiagCPData 5 4) 4 = H ^ 4 := by
    have := c_oDiagCP_succ T 5 3 3; rw [h34, h33] at this; linear_combination this
  have h45 := T.c_gt (cpSmoothProj 5) _ 5 hD4 (by omega)
  have h50 := T.c_zero (cpSmoothProj 5) _ hD5
  have h51 : T.c (cpSmoothProj 5) (oDiagCPData 5 5) 1 = 5 * H := by
    have := c_oDiagCP_succ T 5 4 0; rw [h41, h40] at this; linear_combination this
  have h52 : T.c (cpSmoothProj 5) (oDiagCPData 5 5) 2 = 10 * H ^ 2 := by
    have := c_oDiagCP_succ T 5 4 1; rw [h42, h41] at this; linear_combination this
  have h53 : T.c (cpSmoothProj 5) (oDiagCPData 5 5) 3 = 10 * H ^ 3 := by
    have := c_oDiagCP_succ T 5 4 2; rw [h43, h42] at this; linear_combination this
  have h54 : T.c (cpSmoothProj 5) (oDiagCPData 5 5) 4 = 5 * H ^ 4 := by
    have := c_oDiagCP_succ T 5 4 3; rw [h44, h43] at this; linear_combination this
  have h55 : T.c (cpSmoothProj 5) (oDiagCPData 5 5) 5 = H ^ 5 := by
    have := c_oDiagCP_succ T 5 4 4; rw [h45, h44] at this; linear_combination this
  have h56 := T.c_gt (cpSmoothProj 5) _ 6 hD5 (by omega)
  have h61 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 1 = 6 * H := by
    have := c_oDiagCP_succ T 5 5 0; rw [h51, h50] at this; linear_combination this
  have h62 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 2 = 15 * H ^ 2 := by
    have := c_oDiagCP_succ T 5 5 1; rw [h52, h51] at this; linear_combination this
  have h63 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 3 = 20 * H ^ 3 := by
    have := c_oDiagCP_succ T 5 5 2; rw [h53, h52] at this; linear_combination this
  have h64 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 4 = 15 * H ^ 4 := by
    have := c_oDiagCP_succ T 5 5 3; rw [h54, h53] at this; linear_combination this
  have h65 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 5 = 6 * H ^ 5 := by
    have := c_oDiagCP_succ T 5 5 4; rw [h55, h54] at this; linear_combination this
  have h66 : T.c (cpSmoothProj 5) (oDiagCPData 5 6) 6 = H ^ 6 := by
    have := c_oDiagCP_succ T 5 5 5; rw [h56, h55] at this; linear_combination this
  refine ⟨by rw [c_T_CP_eq_oDiag, h61], by rw [c_T_CP_eq_oDiag, h62],
          by rw [c_T_CP_eq_oDiag, h63], by rw [c_T_CP_eq_oDiag, h64],
          by rw [c_T_CP_eq_oDiag, h65], ?_⟩
  have h0 : T.c (cpSmoothProj 5) (tangentBundleData 5 (CP 5)) 6 = 0 := T.c_gt _ _ 6 hT (by omega)
  rw [c_T_CP_eq_oDiag, h66] at h0
  exact h0

lemma bideg_1_2_c1 (T : ProjectiveCohomologyTheory) :
    letI := T.ring V_smoothProj
    T.c V_smoothProj (bidegLineData 1 2) 1 =
      T.c V_smoothProj (pullbackData Prod.fst (oLineCPData 2)) 1 +
        2 * T.c V_smoothProj (pullbackData Prod.snd (oLineCPData 5)) 1 := by
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  let _ := T.ring V_smoothProj
  have hO1_2 : oPowCPData 2 1 = oLineCPData 2 := by
    unfold oPowCPData oLineCPData; congr 1; ext a b p i j; simp
  have hO1_5 : oPowCPData 5 1 = oLineCPData 5 := by
    unfold oPowCPData oLineCPData; congr 1; ext a b p i j; simp
  have h10 : HolBundleIso 7 (pullbackData Prod.fst (oLineCPData 2)) (bidegLineData 1 0) :=
    hO1_2 ▸ holBundleIso_pullback_oPow_fst 1
  have h01 : HolBundleIso 7 (pullbackData Prod.snd (oLineCPData 5)) (bidegLineData 0 1) :=
    hO1_5 ▸ holBundleIso_pullback_oPow_snd 1
  have hP1 : IsHolVecBundle 7 (pullbackData Prod.fst (oLineCPData 2)) :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2
    isHolVecBundle_pullbackData contMDiff_fst_cpProd (isHolVecBundle_oLineCPData 2)
  have hP2 : IsHolVecBundle 7 (pullbackData Prod.snd (oLineCPData 5)) :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5
    isHolVecBundle_pullbackData contMDiff_snd_cpProd (isHolVecBundle_oLineCPData 5)
  have hc10 : T.c V_smoothProj (bidegLineData 1 0) 1 =
      T.c V_smoothProj (pullbackData Prod.fst (oLineCPData 2)) 1 :=
    (T.c_iso V_smoothProj _ _ 1 hP1 (isHolVecBundle_bidegLineData 1 0) h10).symm
  have hc01 : T.c V_smoothProj (bidegLineData 0 1) 1 =
      T.c V_smoothProj (pullbackData Prod.snd (oLineCPData 5)) 1 :=
    (T.c_iso V_smoothProj _ _ 1 hP2 (isHolVecBundle_bidegLineData 0 1) h01).symm
  have hB10 := isHolVecBundle_bidegLineData 1 0
  have hB01 := isHolVecBundle_bidegLineData 0 1
  have hB02 := isHolVecBundle_bidegLineData 0 2
  have hB12 := isHolVecBundle_bidegLineData 1 2
  have hT01 : IsHolVecBundle 7 (tensorLineData (bidegLineData 0 1) (bidegLineData 0 1)) :=
    isHolVecBundle_tensorLineData hB01 hB01
  have hT12 : IsHolVecBundle 7 (tensorLineData (bidegLineData 1 0) (bidegLineData 0 2)) :=
    isHolVecBundle_tensorLineData hB10 hB02
  have hc02 : T.c V_smoothProj (bidegLineData 0 2) 1 =
      2 * T.c V_smoothProj (pullbackData Prod.snd (oLineCPData 5)) 1 := by
    have hiso := holBundleIso_bideg_tensor 0 1 0 1
    have h := (T.c_iso V_smoothProj _ _ 1 hT01 hB02 hiso).symm
    have ht := T.c1_tensor V_smoothProj (bidegLineData 0 1) (bidegLineData 0 1) hB01 hB01
    exact h.trans (ht.trans (by rw [hc01]; ring))
  have hiso := holBundleIso_bideg_tensor 1 0 0 2
  have h := (T.c_iso V_smoothProj _ _ 1 hT12 hB12 hiso).symm
  have ht := T.c1_tensor V_smoothProj (bidegLineData 1 0) (bidegLineData 0 2) hB10 hB02
  exact h.trans (ht.trans (by rw [hc10, hc02]))

lemma cohomology_spin_and_sig (T : ProjectiveCohomologyTheory) :
    (letI := M_smoothProj.top; letI := M_smoothProj.charted; letI := T.ring M_smoothProj
      ∃ η ∈ T.H2 M_smoothProj,
        T.c M_smoothProj (tangentBundleData 6 M_smoothProj.Carrier) 1 = 2 * η) ∧
    (T.sig M_smoothProj = 16 ∨ T.sig M_smoothProj = -16) := by
  let _ := mChartedSpace
  let _ := cpProdChartedSpace
  have : IsManifold 𝓘(ℂ, Coordinates 6) ω MCarrier := isManifold_M
  have : IsManifold 𝓘(ℂ, Coordinates 7) ω (CP 2 × CP 5) := isManifold_cpProd
  let _ := T.ring M_smoothProj
  let _ := T.ring V_smoothProj
  let _ := T.ring (cpSmoothProj 2)
  let _ := T.ring (cpSmoothProj 5)
  -- Part 1: Spin cohomology class `c₁(T_M) = 2 * c₁(L_M)`
  have hTM : IsHolVecBundle 6 (tangentBundleData 6 MCarrier) :=
    isHolVecBundle_tangentBundleData 6 MCarrier
  have hLM := isHolVecBundle_L_M
  have hspin_coh : ∃ η ∈ T.H2 M_smoothProj,
      T.c M_smoothProj (tangentBundleData 6 MCarrier) 1 = 2 * η := by
    refine ⟨T.c M_smoothProj L_M 1, T.c_one_mem_H2 M_smoothProj L_M hLM, ?_⟩
    have hd := T.c1_det M_smoothProj (tangentBundleData 6 MCarrier) hTM
    have hLL : IsHolVecBundle 6 (tensorLineData L_M L_M) := isHolVecBundle_tensorLineData hLM hLM
    have hdetTM : IsHolVecBundle 6 (detData (tangentBundleData 6 MCarrier)) :=
      isHolVecBundle_detData hTM
    have hi := T.c_iso M_smoothProj (tensorLineData L_M L_M)
      (detData (tangentBundleData 6 MCarrier)) 1 hLL hdetTM spin_iso_M
    have ht := T.c1_tensor M_smoothProj L_M L_M hLM hLM
    rw [← hd, ← hi, ht]
    ring
  refine ⟨hspin_coh, Or.inr ?_⟩
  -- Part 2: Compute Chern classes on `V = CP 2 × CP 5`
  set H₁ := T.c V_smoothProj (pullbackData Prod.fst (oLineCPData 2)) 1
  set H₂ := T.c V_smoothProj (pullbackData Prod.snd (oLineCPData 5)) 1
  let T₂ := letI := cpChartedSpace 2; tangentBundleData 2 (CP 2)
  let T₅ := letI := cpChartedSpace 5; tangentBundleData 5 (CP 5)
  have hT₂ : letI := cpChartedSpace 2; haveI := isManifold_CP 2; IsHolVecBundle 2 T₂ :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2; isHolVecBundle_tangentBundleData 2 (CP 2)
  have hT₅ : letI := cpChartedSpace 5; haveI := isManifold_CP 5; IsHolVecBundle 5 T₅ :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5; isHolVecBundle_tangentBundleData 5 (CP 5)
  have hP₂ : IsHolVecBundle 7 (pullbackData Prod.fst T₂) :=
    letI := cpChartedSpace 2; haveI := isManifold_CP 2
    isHolVecBundle_pullbackData contMDiff_fst_cpProd hT₂
  have hP₅ : IsHolVecBundle 7 (pullbackData Prod.snd T₅) :=
    letI := cpChartedSpace 5; haveI := isManifold_CP 5
    isHolVecBundle_pullbackData contMDiff_snd_cpProd hT₅
  have hTV : IsHolVecBundle 7 (tangentBundleData 7 (CP 2 × CP 5)) :=
    isHolVecBundle_tangentBundleData 7 (CP 2 × CP 5)
  have hpb₁ : ∀ k, T.c V_smoothProj (pullbackData Prod.fst T₂) k =
      T.pullback V_smoothProj (cpSmoothProj 2) Prod.fst contMDiff_fst_cpProd
        (T.c (cpSmoothProj 2) T₂ k) := fun k =>
    T.c_pullback V_smoothProj (cpSmoothProj 2) Prod.fst contMDiff_fst_cpProd T₂ k hT₂
  have hpb₂ : ∀ k, T.c V_smoothProj (pullbackData Prod.snd T₅) k =
      T.pullback V_smoothProj (cpSmoothProj 5) Prod.snd contMDiff_snd_cpProd
        (T.c (cpSmoothProj 5) T₅ k) := fun k =>
    T.c_pullback V_smoothProj (cpSmoothProj 5) Prod.snd contMDiff_snd_cpProd T₅ k hT₅
  have hH₁_pb : H₁ = T.pullback V_smoothProj (cpSmoothProj 2) Prod.fst contMDiff_fst_cpProd
      (T.c (cpSmoothProj 2) (oLineCPData 2) 1) :=
    T.c_pullback V_smoothProj (cpSmoothProj 2) Prod.fst contMDiff_fst_cpProd (oLineCPData 2) 1
      (isHolVecBundle_oLineCPData 2)
  have hH₂_pb : H₂ = T.pullback V_smoothProj (cpSmoothProj 5) Prod.snd contMDiff_snd_cpProd
      (T.c (cpSmoothProj 5) (oLineCPData 5) 1) :=
    T.c_pullback V_smoothProj (cpSmoothProj 5) Prod.snd contMDiff_snd_cpProd (oLineCPData 5) 1
      (isHolVecBundle_oLineCPData 5)
  rcases c_CP2_values T with ⟨h2_1, h2_2, h2_3⟩
  rcases c_CP5_values T with ⟨h5_1, h5_2, h5_3, h5_4, h5_5, h5_6⟩
  have hH₁_cube : H₁ ^ 3 = 0 := by
    rw [hH₁_pb, ← map_pow, h2_3, map_zero]
  have hH₂_six : H₂ ^ 6 = 0 := by
    rw [hH₂_pb, ← map_pow, h5_6, map_zero]
  have ha0 : T.c V_smoothProj (pullbackData Prod.fst T₂) 0 = 1 := T.c_zero _ _ hP₂
  have ha1 : T.c V_smoothProj (pullbackData Prod.fst T₂) 1 = 3 * H₁ := by
    rw [hpb₁ 1, h2_1, map_mul, map_ofNat, hH₁_pb]
  have ha2 : T.c V_smoothProj (pullbackData Prod.fst T₂) 2 = 3 * H₁ ^ 2 := by
    rw [hpb₁ 2, h2_2, map_mul, map_ofNat, map_pow, hH₁_pb]
  have ha3 : T.c V_smoothProj (pullbackData Prod.fst T₂) 3 = 0 := T.c_gt _ _ 3 hP₂ (by omega)
  have ha4 : T.c V_smoothProj (pullbackData Prod.fst T₂) 4 = 0 := T.c_gt _ _ 4 hP₂ (by omega)
  have ha5 : T.c V_smoothProj (pullbackData Prod.fst T₂) 5 = 0 := T.c_gt _ _ 5 hP₂ (by omega)
  have ha6 : T.c V_smoothProj (pullbackData Prod.fst T₂) 6 = 0 := T.c_gt _ _ 6 hP₂ (by omega)
  have hb0 : T.c V_smoothProj (pullbackData Prod.snd T₅) 0 = 1 := T.c_zero _ _ hP₅
  have hb1 : T.c V_smoothProj (pullbackData Prod.snd T₅) 1 = 6 * H₂ := by
    rw [hpb₂ 1, h5_1, map_mul, map_ofNat, hH₂_pb]
  have hb2 : T.c V_smoothProj (pullbackData Prod.snd T₅) 2 = 15 * H₂ ^ 2 := by
    rw [hpb₂ 2, h5_2, map_mul, map_ofNat, map_pow, hH₂_pb]
  have hb3 : T.c V_smoothProj (pullbackData Prod.snd T₅) 3 = 20 * H₂ ^ 3 := by
    rw [hpb₂ 3, h5_3, map_mul, map_ofNat, map_pow, hH₂_pb]
  have hb4 : T.c V_smoothProj (pullbackData Prod.snd T₅) 4 = 15 * H₂ ^ 4 := by
    rw [hpb₂ 4, h5_4, map_mul, map_ofNat, map_pow, hH₂_pb]
  have hb5 : T.c V_smoothProj (pullbackData Prod.snd T₅) 5 = 6 * H₂ ^ 5 := by
    rw [hpb₂ 5, h5_5, map_mul, map_ofNat, map_pow, hH₂_pb]
  have hb6 : T.c V_smoothProj (pullbackData Prod.snd T₅) 6 = 0 := T.c_gt _ _ 6 hP₅ (by omega)
  have hTV_c : ∀ k, T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) k =
      ∑ i ∈ Finset.range (k + 1),
        T.c V_smoothProj (pullbackData Prod.fst T₂) i *
          T.c V_smoothProj (pullbackData Prod.snd T₅) (k - i) := fun k =>
    T.c_ses V_smoothProj _ _ _ k hP₂ hTV hP₅ prodTangentSES
  have hv1 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 1 = 3 * H₁ + 6 * H₂ := by
    rw [hTV_c 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1, hb0, hb1]; ring
  have hv2 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 2 =
      3 * H₁ ^ 2 + 18 * H₁ * H₂ + 15 * H₂ ^ 2 := by
    rw [hTV_c 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1, ha2, hb0, hb1, hb2]; ring
  have hv3 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 3 =
      18 * H₁ ^ 2 * H₂ + 45 * H₁ * H₂ ^ 2 + 20 * H₂ ^ 3 := by
    rw [hTV_c 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; ring
  have hv4 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 4 =
      45 * H₁ ^ 2 * H₂ ^ 2 + 60 * H₁ * H₂ ^ 3 + 15 * H₂ ^ 4 := by
    rw [hTV_c 4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4]; ring
  have hv5 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 5 =
      60 * H₁ ^ 2 * H₂ ^ 3 + 45 * H₁ * H₂ ^ 4 + 6 * H₂ ^ 5 := by
    rw [hTV_c 5, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1, ha2, ha3, ha4, ha5, hb0, hb1, hb2, hb3, hb4, hb5]; ring
  have hv6 : T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) 6 =
      45 * H₁ ^ 2 * H₂ ^ 4 + 18 * H₁ * H₂ ^ 5 := by
    rw [hTV_c 6, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, hb0, hb1, hb2, hb3, hb4, hb5, hb6]; ring
  -- Part 3: Pull back to `M` and solve Adjunction SES for `c₁..c₆(T_M)`
  let jstar := T.pullback M_smoothProj V_smoothProj Subtype.val contMDiff_mIncl
  set h₁ := jstar H₁
  set h₂ := jstar H₂
  have hh₁_cube : h₁ ^ 3 = 0 := by rw [← map_pow, hH₁_cube, map_zero]
  have hh₂_six : h₂ ^ 6 = 0 := by rw [← map_pow, hH₂_six, map_zero]
  have hL_V_c1 : T.c V_smoothProj (bidegLineData 1 2) 1 = H₁ + 2 * H₂ := bideg_1_2_c1 T
  have hLM_c1 : T.c M_smoothProj L_M 1 = h₁ + 2 * h₂ := by
    have hpb : T.c M_smoothProj L_M 1 = jstar (T.c V_smoothProj (bidegLineData 1 2) 1) :=
      T.c_pullback M_smoothProj V_smoothProj Subtype.val contMDiff_mIncl
        (bidegLineData 1 2) 1 (isHolVecBundle_bidegLineData 1 2)
    rw [hpb, hL_V_c1, map_add, map_mul, map_ofNat]
  have hadj : HolBundleSES 6 (tangentBundleData 6 MCarrier)
      (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) L_M :=
    adjunctionSES_of_transverse M_smoothProj V_smoothProj Subtype.val
      (bidegLineData 1 2) hTZL_M
  have hjTV : IsHolVecBundle 6 (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) :=
    isHolVecBundle_pullbackData contMDiff_mIncl hTV
  have hadj_rec : ∀ k, T.c M_smoothProj (tangentBundleData 6 MCarrier) (k + 1) =
      jstar (T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) (k + 1)) -
        (h₁ + 2 * h₂) * T.c M_smoothProj (tangentBundleData 6 MCarrier) k := by
    intro k
    have hpb : T.c M_smoothProj
        (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) (k + 1) =
        jstar (T.c V_smoothProj (tangentBundleData 7 (CP 2 × CP 5)) (k + 1)) :=
      T.c_pullback M_smoothProj V_smoothProj Subtype.val contMDiff_mIncl
        (tangentBundleData 7 (CP 2 × CP 5)) (k + 1) hTV
    have hses : T.c M_smoothProj
        (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) (k + 1) =
        ∑ i ∈ Finset.range (k + 1 + 1),
          T.c M_smoothProj (tangentBundleData 6 MCarrier) i * T.c M_smoothProj L_M (k + 1 - i) :=
      T.c_ses M_smoothProj (tangentBundleData 6 MCarrier)
        (pullbackData Subtype.val (tangentBundleData 7 (CP 2 × CP 5))) L_M (k + 1)
        hTM hjTV hLM hadj
    rw [hpb] at hses
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self,
        Nat.add_sub_cancel_left, T.c_zero M_smoothProj _ hLM, mul_one, hLM_c1] at hses
    have hrest : (∑ i ∈ Finset.range k,
        T.c M_smoothProj (tangentBundleData 6 MCarrier) i *
          T.c M_smoothProj L_M (k + 1 - i)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt : i < k := Finset.mem_range.mp hi
        rw [T.c_gt M_smoothProj _ (k + 1 - i) hLM (by omega), mul_zero]
    rw [hrest, zero_add] at hses
    linear_combination -hses
  have hc0 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 0 = 1 := T.c_zero _ _ hTM
  have hc1 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 1 = 2 * h₁ + 4 * h₂ := by
    rw [hadj_rec 0, hv1, hc0]
    simp only [map_add, map_mul, map_ofNat]
    ring
  have hc2 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 2 =
      h₁ ^ 2 + 10 * h₁ * h₂ + 7 * h₂ ^ 2 := by
    rw [hadj_rec 1, hv2, hc1]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hc3 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 3 =
      6 * h₁ ^ 2 * h₂ + 18 * h₁ * h₂ ^ 2 + 6 * h₂ ^ 3 := by
    rw [hadj_rec 2, hv3, hc2]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination -hh₁_cube
  have hc4 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 4 =
      15 * h₁ ^ 2 * h₂ ^ 2 + 18 * h₁ * h₂ ^ 3 + 3 * h₂ ^ 4 := by
    rw [hadj_rec 3, hv4, hc3]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination -6 * h₂ * hh₁_cube
  have hc5 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 5 =
      12 * h₁ ^ 2 * h₂ ^ 3 + 6 * h₁ * h₂ ^ 4 := by
    rw [hadj_rec 4, hv5, hc4]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination -15 * h₂ ^ 2 * hh₁_cube
  have hc6 : T.c M_smoothProj (tangentBundleData 6 MCarrier) 6 =
      15 * h₁ ^ 2 * h₂ ^ 4 + 6 * h₁ * h₂ ^ 5 := by
    rw [hadj_rec 5, hv6, hc5]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination -12 * h₂ ^ 3 * hh₁_cube
  -- Part 4: Pontryagin classes, Hirzebruch L_3 genus, and evaluation
  set c1 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 1
  set c2 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 2
  set c3 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 3
  set c4 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 4
  set c5 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 5
  set c6 := T.c M_smoothProj (tangentBundleData 6 MCarrier) 6
  set p1 := c1 ^ 2 - 2 * c2
  set p2 := c2 ^ 2 - 2 * c1 * c3 + 2 * c4
  set p3 := c3 ^ 2 - 2 * c2 * c4 + 2 * c1 * c5 - 2 * c6
  have hp1 : p1 = 2 * h₁ ^ 2 - 4 * h₁ * h₂ + 2 * h₂ ^ 2 := by
    simp only [p1, hc1, hc2]; ring
  have hp2 : p2 = 24 * h₁ ^ 2 * h₂ ^ 2 + 8 * h₁ * h₂ ^ 3 + 7 * h₂ ^ 4 := by
    simp only [p2, hc1, hc2, hc3, hc4]
    linear_combination (h₁ - 4 * h₂) * hh₁_cube
  have hp3 : p3 = -90 * h₁ ^ 2 * h₂ ^ 4 - 60 * h₁ * h₂ ^ 5 := by
    simp only [p3, hc1, hc2, hc3, hc4, hc5, hc6]
    linear_combination (6 * h₁ * h₂ ^ 2 - 72 * h₂ ^ 3) * hh₁_cube - 6 * hh₂_six
  let P_V : T.H V_smoothProj := -5730 * H₁ ^ 2 * H₂ ^ 4 - 3660 * H₁ * H₂ ^ 5
  have hL3_eq : 62 * p3 - 13 * p2 * p1 + 2 * p1 ^ 3 = jstar P_V := by
    simp only [P_V, map_sub, map_mul, map_neg, map_pow, map_ofNat, hp1, hp2, hp3]
    linear_combination
      (16 * h₁ ^ 3 - 96 * h₁ ^ 2 * h₂ - 384 * h₁ * h₂ ^ 2 + 720 * h₂ ^ 3) * hh₁_cube -
        166 * hh₂_six
  have hhirz := T.hirzebruch_sig6 M_smoothProj
  change 945 * T.sig M_smoothProj =
    T.eval M_smoothProj (62 * p3 - 13 * p2 * p1 + 2 * p1 ^ 3) at hhirz
  rw [hL3_eq] at hhirz
  have heval_hyp := T.eval_hypersurface M_smoothProj V_smoothProj Subtype.val
    (bidegLineData 1 2) hTZL_M P_V
  rw [heval_hyp, hL_V_c1] at hhirz
  have hprod_eq : P_V * (H₁ + 2 * H₂) = (-15120 : ℤ) • (H₁ ^ 2 * H₂ ^ 5) := by
    simp only [P_V, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat]
    linear_combination -5730 * H₂ ^ 4 * hH₁_cube - 7320 * H₁ * hH₂_six
  rw [hprod_eq, map_zsmul] at hhirz
  have heval_prod := T.eval_CP_prod V_smoothProj (cpChartedSpace 2) (cpChartedSpace 5)
    (isStandardCPManifold_cpChartedSpace 2) (isStandardCPManifold_cpChartedSpace 5)
    Prod.fst Prod.snd ⟨contMDiff_fst_cpProd, contMDiff_snd_cpProd⟩ Function.bijective_id 2 5
  simp only [and_self, ↓reduceIte] at heval_prod
  change T.eval V_smoothProj (H₁ ^ 2 * H₂ ^ 5) = 1 at heval_prod
  rw [heval_prod, zsmul_eq_mul, mul_one] at hhirz
  have hsig : (945 : ℤ) * T.sig M_smoothProj = -15120 := hhirz
  omega

theorem solution_proof :
    ∃ (M : SmoothProj 6) (L : BundleData M.Carrier 1),
      (letI := M.top; letI := M.charted; letI := M.manifold
        IsHolVecBundle 6 L ∧
        HolBundleIso 6 (tensorLineData L L) (detData (tangentBundleData 6 M.Carrier))) ∧
      ∀ T : ProjectiveCohomologyTheory,
        (letI := M.top; letI := M.charted; letI := T.ring M
          ∃ η ∈ T.H2 M, T.c M (tangentBundleData 6 M.Carrier) 1 = 2 * η) ∧
        (T.sig M = 16 ∨ T.sig M = -16) :=
  ⟨M_smoothProj, L_M, ⟨isHolVecBundle_L_M, spin_iso_M⟩, cohomology_spin_and_sig⟩

end OMA.P_mo_430112

theorem OMA.solution : type_of% @OMA.S_mo_430112.main :=
  OMA.P_mo_430112.solution_proof
