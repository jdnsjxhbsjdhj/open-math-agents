import OMAStatements.S_mo_384855
import Mathlib

/-!
# Proof of mo-384855 (singular homology of manifold with corners)

We prove that for every `d : ℕ`, every smooth `d`-manifold with corners `X` (modeled on
`EuclideanQuadrant d`), and every degree `k : ℕ`, the canonical inclusion-induced homomorphism
`H_k^{trans}(X; ℤ) → H_k(X; ℤ)` is bijective.

Proof architecture (5-step Mayer–Vietoris and compact-exhaustion induction):
1. Corner-diffeomorphism chart invariance (via a nonnegative-inverse-matrix lemma on
   `fderivWithin`) and universal affine precomposition closure for transversally smooth simplices.
2. Polymorphic affine barycentric subdivision (`sdAff` / `hAff`), exact `(k / (k + 1))` diameter
   shrinking, Lebesgue number lemma, 12-line Small Chains Theorem, and 25-line element-level
   Mayer–Vietoris comparison for arbitrary affine-closed simplex families.
3. Convex open base case in `EuclideanQuadrant d` via straight-line prism contraction to a strictly
   interior point `x₀ ∈ C ∩ ℝ_{>0}^d`, preserving transversal smoothness.
4. Finite unions of convex open sets (induction via Mayer–Vietoris), arbitrary open subsets of
   `EuclideanQuadrant d` (compact exhaustion), chart transport to open subsets of chart domains on
   `X`, finite unions of chart domains, and compact exhaustion of `X`.
-/

namespace OMA.P_mo_384855

open OMA.S_mo_384855 Set Filter
open scoped Topology ContDiff Manifold

/-! ### Section 1: Simplex–Quadrant Coordinate Basics -/

abbrev QRange (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  Set.range (modelWithCornersEuclideanQuadrant m)

lemma mem_QRange_iff {m : ℕ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ QRange m ↔ ∀ i : Fin m, 0 ≤ u i := by
  change u ∈ Set.range (Subtype.val : EuclideanQuadrant m → _) ↔ _
  rw [range_euclideanQuadrant]
  rfl

lemma uniqueDiffOn_QRange (m : ℕ) : UniqueDiffOn ℝ (QRange m) :=
  (modelWithCornersEuclideanQuadrant m).uniqueDiffOn

lemma simplexToQuadrant_apply (k : ℕ) (r : Fin (k + 1)) (x : Fin (k + 1) → ℝ) (i : Fin k) :
    simplexToQuadrant k r x i = x (r.succAbove i) := rfl

lemma simplexToQuadrant_mem_QRange (k : ℕ) (r : Fin (k + 1)) (p : StdSimplex k) :
    simplexToQuadrant k r p.1 ∈ QRange k := by
  rw [mem_QRange_iff]
  intro i
  exact p.2.1 (r.succAbove i)

lemma sum_simplexToQuadrant (k : ℕ) (r : Fin (k + 1)) (p : StdSimplex k) :
    ∑ i : Fin k, simplexToQuadrant k r p.1 i = 1 - p.1 r := by
  have hsum : p.1 r + ∑ i : Fin k, p.1 (r.succAbove i) = 1 := by
    have := p.2.2
    rwa [Fin.sum_univ_succAbove _ r] at this
  change ∑ i : Fin k, p.1 (r.succAbove i) = 1 - p.1 r
  linarith

lemma quadrantToSimplex_self (k : ℕ) (r : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) :
    quadrantToSimplex k r u r = 1 - ∑ i : Fin k, u i := by
  simp [quadrantToSimplex]

lemma quadrantToSimplex_succAbove (k : ℕ) (r : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k))
    (i : Fin k) :
    quadrantToSimplex k r u (r.succAbove i) = u i := by
  simp [quadrantToSimplex]

lemma quadrantToSimplex_mem_stdSimplex {k : ℕ} {r : Fin (k + 1)}
    {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ QRange k) (hsum : ∑ i : Fin k, u i ≤ 1) :
    quadrantToSimplex k r u ∈ stdSimplex ℝ (Fin (k + 1)) := by
  rw [mem_QRange_iff] at hu
  refine ⟨?_, ?_⟩
  · intro m
    refine Fin.succAboveCases r ?_ ?_ m
    · rw [quadrantToSimplex_self]; linarith
    · intro i; rw [quadrantToSimplex_succAbove]; exact hu i
  · rw [Fin.sum_univ_succAbove _ r, quadrantToSimplex_self]
    simp [quadrantToSimplex_succAbove]

lemma quadrantToSimplex_simplexToQuadrant {k : ℕ} (r : Fin (k + 1)) (p : StdSimplex k) :
    quadrantToSimplex k r (simplexToQuadrant k r p.1) = p.1 := by
  ext m
  refine Fin.succAboveCases r ?_ ?_ m
  · rw [quadrantToSimplex_self, sum_simplexToQuadrant]; ring
  · intro i; rw [quadrantToSimplex_succAbove, simplexToQuadrant_apply]

lemma simplexToQuadrant_quadrantToSimplex {k : ℕ} (r : Fin (k + 1))
    (u : EuclideanSpace ℝ (Fin k)) :
    simplexToQuadrant k r (quadrantToSimplex k r u) = u := by
  ext i
  rw [simplexToQuadrant_apply, quadrantToSimplex_succAbove]

lemma continuous_quadrantToSimplex (k : ℕ) (r : Fin (k + 1)) :
    Continuous (quadrantToSimplex k r) := by
  rw [continuous_pi_iff]
  intro m
  refine Fin.succAboveCases r ?_ ?_ m
  · simp only [quadrantToSimplex_self]
    exact continuous_const.sub (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i)
  · intro i
    simp only [quadrantToSimplex_succAbove]
    exact PiLp.continuous_apply 2 _ i

lemma continuous_simplexToQuadrant (k : ℕ) (r : Fin (k + 1)) :
    Continuous (simplexToQuadrant k r) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (r.succAbove i))

lemma eventually_quadrantToSimplex_mem_stdSimplex {k : ℕ} {r : Fin (k + 1)}
    {p : StdSimplex k} (hr : 0 < p.1 r) :
    ∀ᶠ u in nhdsWithin (simplexToQuadrant k r p.1) (QRange k),
      quadrantToSimplex k r u ∈ stdSimplex ℝ (Fin (k + 1)) := by
  have hsum_lt : ∑ i : Fin k, simplexToQuadrant k r p.1 i < 1 := by
    rw [sum_simplexToQuadrant]; linarith
  have hopen : IsOpen {u : EuclideanSpace ℝ (Fin k) | ∑ i : Fin k, u i < 1} :=
    isOpen_lt (continuous_finsetSum _ fun i _ => PiLp.continuous_apply 2 _ i) continuous_const
  have hmem : {u : EuclideanSpace ℝ (Fin k) | ∑ i : Fin k, u i < 1} ∈
      nhds (simplexToQuadrant k r p.1) :=
    hopen.mem_nhds hsum_lt
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with u hu hQ
  exact quadrantToSimplex_mem_stdSimplex hQ (le_of_lt hu)

lemma chartCoordRep_apply_of_mem {d : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanQuadrant d))
    {k : ℕ} (σ : C(StdSimplex k, X)) (r : Fin (k + 1))
    {u : EuclideanSpace ℝ (Fin k)} (h : quadrantToSimplex k r u ∈ stdSimplex ℝ (Fin (k + 1))) :
    chartCoordRep d X e k σ r u = (e (σ ⟨quadrantToSimplex k r u, h⟩)).1 := by
  simp [chartCoordRep, h]

lemma chartCoordRep_at_point {d : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanQuadrant d))
    {k : ℕ} (σ : C(StdSimplex k, X)) (r : Fin (k + 1)) (p : StdSimplex k) :
    chartCoordRep d X e k σ r (simplexToQuadrant k r p.1) = (e (σ p)).1 := by
  have h : quadrantToSimplex k r (simplexToQuadrant k r p.1) ∈ stdSimplex ℝ (Fin (k + 1)) := by
    rw [quadrantToSimplex_simplexToQuadrant]; exact p.2
  rw [chartCoordRep_apply_of_mem e σ r h]
  have hp : (⟨quadrantToSimplex k r (simplexToQuadrant k r p.1), h⟩ : StdSimplex k) = p :=
    Subtype.ext (quadrantToSimplex_simplexToQuadrant r p)
  rw [hp]

lemma eventually_mem_chart_source {d : ℕ} {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (EuclideanQuadrant d))
    {k : ℕ} (σ : C(StdSimplex k, X)) {p : StdSimplex k} {r : Fin (k + 1)}
    (hr : 0 < p.1 r) (he : σ p ∈ e.source) :
    ∀ᶠ u in nhdsWithin (simplexToQuadrant k r p.1) (QRange k),
      ∃ h : quadrantToSimplex k r u ∈ stdSimplex ℝ (Fin (k + 1)),
        σ ⟨quadrantToSimplex k r u, h⟩ ∈ e.source := by
  have hopen_sub : IsOpen (σ ⁻¹' e.source) := e.open_source.preimage σ.continuous
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_sub
  have hpW : p.1 ∈ W := by
    have : p ∈ σ ⁻¹' e.source := he
    rwa [← hW_eq, Set.mem_preimage] at this
  have hpre : quadrantToSimplex k r ⁻¹' W ∈ nhds (simplexToQuadrant k r p.1) := by
    refine (hW_open.preimage (continuous_quadrantToSimplex k r)).mem_nhds ?_
    change quadrantToSimplex k r (simplexToQuadrant k r p.1) ∈ W
    rwa [quadrantToSimplex_simplexToQuadrant]
  filter_upwards [eventually_quadrantToSimplex_mem_stdSimplex hr,
    nhdsWithin_le_nhds hpre] with u h huW
  refine ⟨h, ?_⟩
  have : (⟨quadrantToSimplex k r u, h⟩ : StdSimplex k) ∈
      (Subtype.val : StdSimplex k → _) ⁻¹' W := huW
  rwa [hW_eq] at this

/-! ### Section 2: Quadrant `fderivWithin` Lemmas -/

lemma single_apply_eq {m : ℕ} (i j : Fin m) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin m)) j = if j = i then c else 0 := by
  exact PiLp.single_apply 2 ℝ i c j

lemma add_smul_single_mem_QRange {m : ℕ} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hu₀ : u₀ ∈ QRange m) (i : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    u₀ + t • EuclideanSpace.single i (1 : ℝ) ∈ QRange m := by
  rw [mem_QRange_iff] at hu₀ ⊢
  intro a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply_eq]
  split_ifs
  · linarith [hu₀ a]
  · linarith [hu₀ a]

lemma add_smul_single_mem_QRange_of_pos {m : ℕ} {u₀ : EuclideanSpace ℝ (Fin m)}
    (hu₀ : u₀ ∈ QRange m) {i : Fin m} (hi : 0 < u₀ i) {t : ℝ} (ht : |t| < u₀ i) :
    u₀ + t • EuclideanSpace.single i (1 : ℝ) ∈ QRange m := by
  rw [mem_QRange_iff] at hu₀ ⊢
  intro a
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply_eq]
  split_ifs with h
  · subst h
    have := (abs_lt.mp ht).1
    linarith
  · linarith [hu₀ a]

lemma hasDerivWithinAt_coord_ray {m d : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ QRange m)
    (hg : DifferentiableWithinAt ℝ g (QRange m) u₀) (i : Fin m) (j : Fin d) :
    HasDerivWithinAt (fun t : ℝ => g (u₀ + t • EuclideanSpace.single i 1) j)
      (fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j)
      (Set.Ici 0) 0 := by
  have hray : HasDerivWithinAt (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (Set.Ici 0) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add u₀
    simpa using h1.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (Set.Ici 0) (QRange m) :=
    fun t ht => add_smul_single_mem_QRange hu₀ i ht
  have hcomp1 : HasDerivWithinAt (fun t : ℝ => g (u₀ + t • EuclideanSpace.single i (1 : ℝ)))
      (fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i (1 : ℝ))) (Set.Ici 0) 0 := by
    have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (QRange m) u₀) (QRange m)
        (u₀ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hg.hasFDerivWithinAt
    exact hfd.comp_hasDerivWithinAt 0 hray hmaps
  let projJ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp2 := projJ.hasFDerivAt.comp_hasDerivWithinAt 0 (by simpa using hcomp1)
  exact hcomp2

lemma hasDerivAt_coord_line_of_pos {m d : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ QRange m)
    (hg : DifferentiableWithinAt ℝ g (QRange m) u₀) {i : Fin m} (hi : 0 < u₀ i) (j : Fin d) :
    HasDerivAt (fun t : ℝ => g (u₀ + t • EuclideanSpace.single i 1) j)
      (fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j) 0 := by
  have hball : Set.Ioo (-(u₀ i)) (u₀ i) ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by linarith, hi⟩
  have hmaps : Set.MapsTo (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (Set.Ioo (-(u₀ i)) (u₀ i)) (QRange m) := by
    intro t ht
    exact add_smul_single_mem_QRange_of_pos hu₀ hi (abs_lt.mpr ht)
  have hray : HasDerivWithinAt (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (Set.Ioo (-(u₀ i)) (u₀ i)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add u₀
    simpa using h1.hasDerivWithinAt
  have hfd : HasFDerivWithinAt g (fderivWithin ℝ g (QRange m) u₀) (QRange m)
      (u₀ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hg.hasFDerivWithinAt
  have hcomp1 := hfd.comp_hasDerivWithinAt 0 hray hmaps
  let projJ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp2 := projJ.hasFDerivAt.comp_hasDerivWithinAt 0 (by simpa using hcomp1)
  exact hcomp2.hasDerivAt hball

lemma fderivWithin_quadrant_zero_of_ray_zero {m d : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ QRange m)
    (hg : DifferentiableWithinAt ℝ g (QRange m) u₀) (i : Fin m) (j : Fin d)
    (hzero : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      g (u₀ + t • EuclideanSpace.single i 1) j = 0) :
    fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j = 0 := by
  have hd := hasDerivWithinAt_coord_ray hu₀ hg i j
  have hd0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici 0) 0 :=
    hasDerivWithinAt_const 0 (Set.Ici 0) 0
  have h0 : g (u₀ + (0 : ℝ) • EuclideanSpace.single i 1) j = 0 :=
    hzero.self_of_nhdsWithin (by simp)
  have hd' : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j) (Set.Ici 0) 0 :=
    hd.congr_of_eventuallyEq (hzero.mono fun t ht => ht.symm) h0.symm
  rw [← hd'.derivWithin (uniqueDiffWithinAt_Ici 0), hd0.derivWithin (uniqueDiffWithinAt_Ici 0)]

lemma fderivWithin_quadrant_nonneg_of_nonneg {m d : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ QRange m)
    (hg : DifferentiableWithinAt ℝ g (QRange m) u₀) (i : Fin m) (j : Fin d)
    (hg0 : g u₀ j = 0)
    (hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      0 ≤ g (u₀ + t • EuclideanSpace.single i 1) j) :
    0 ≤ fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j := by
  have hd := hasDerivWithinAt_coord_ray hu₀ hg i j
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hslope_nn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0 \ {0}),
      0 ≤ slope (fun t : ℝ => g (u₀ + t • EuclideanSpace.single i 1) j) 0 t := by
    have hle : nhdsWithin (0 : ℝ) (Set.Ici 0 \ {0}) ≤ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      nhdsWithin_mono 0 Set.sdiff_subset
    filter_upwards [hle hnn, self_mem_nhdsWithin] with t ht hmem
    have ht_pos : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm hmem.2)
    rw [slope_def_field]
    simp only [zero_smul, add_zero, sub_zero, hg0]
    exact div_nonneg ht (le_of_lt ht_pos)
  have hne : (nhdsWithin (0 : ℝ) (Set.Ici 0 \ {0})).NeBot := by
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
      ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset]
    exact nhdsGT_neBot 0
  exact ge_of_tendsto hd hslope_nn

lemma fderivWithin_quadrant_zero_of_pos_coord {m d : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : u₀ ∈ QRange m)
    (hg : DifferentiableWithinAt ℝ g (QRange m) u₀) {i : Fin m} (hi : 0 < u₀ i) (j : Fin d)
    (hg0 : g u₀ j = 0)
    (hnn : ∀ᶠ u in nhdsWithin u₀ (QRange m), 0 ≤ g u j) :
    fderivWithin ℝ g (QRange m) u₀ (EuclideanSpace.single i 1) j = 0 := by
  have hd := hasDerivAt_coord_line_of_pos hu₀ hg hi j
  have hmin : IsLocalMin (fun t : ℝ => g (u₀ + t • EuclideanSpace.single i 1) j) 0 := by
    have hball : Set.Ioo (-(u₀ i)) (u₀ i) ∈ nhds (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, hi⟩
    have hcont : ContinuousAt (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ t in nhds (0 : ℝ), u₀ + t • EuclideanSpace.single i (1 : ℝ) ∈ QRange m := by
      filter_upwards [hball] with t ht
      exact add_smul_single_mem_QRange_of_pos hu₀ hi (abs_lt.mpr ht)
    have htend : Tendsto (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
        (nhds 0) (nhdsWithin u₀ (QRange m)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont.tendsto, hmem⟩
    have hnn' := htend.eventually hnn
    filter_upwards [hnn'] with t ht
    simpa [hg0] using ht
  have := hmin.deriv_eq_zero
  rwa [hd.deriv] at this

lemma fderivWithin_trans_not_mem_zero {k d : ℕ}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin k)} (hu₀ : u₀ ∈ QRange k)
    (hg : DifferentiableWithinAt ℝ g (QRange k) u₀)
    {j : Fin d} {S : Set (Fin k)} (hS : ∀ i ∈ S, u₀ i = 0)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ nhdsWithin u₀ (QRange k))
    (hpre : ∀ u ∈ U, g u j = 0 ↔ ∀ i ∈ S, u i = 0)
    {i : Fin k} (hi : i ∉ S) :
    fderivWithin ℝ g (QRange k) u₀ (EuclideanSpace.single i 1) j = 0 := by
  refine fderivWithin_quadrant_zero_of_ray_zero hu₀ hg i j ?_
  have hcont : ContinuousWithinAt (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (Set.Ici 0) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (Set.Ici 0) (QRange k) :=
    fun t ht => add_smul_single_mem_QRange hu₀ i ht
  have htend : Tendsto (fun t : ℝ => u₀ + t • EuclideanSpace.single i (1 : ℝ))
      (nhdsWithin 0 (Set.Ici 0)) (nhdsWithin u₀ (QRange k)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont.tendsto, eventually_nhdsWithin_of_forall hmaps⟩
  filter_upwards [htend.eventually hU] with t ht
  rw [hpre _ ht]
  intro a ha
  have hne : a ≠ i := fun h => hi (h ▸ ha)
  simp [hne, hS a ha]

lemma fderivWithin_apply_expand {m d : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin d) :
    L v j = ∑ i : Fin m, v i * L (EuclideanSpace.single i 1) j := by
  have hv : v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      single_apply_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]

/-! ### Section 3: Nonnegative Inverse Matrix & Corner-Diffeomorphism Chart Invariance -/

lemma nonneg_inv_monomial {d : ℕ} {Z₁ Z₂ : Set (Fin d)}
    (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hBA : B.comp A = ContinuousLinearMap.id ℝ _)
    (hAB : A.comp B = ContinuousLinearMap.id ℝ _)
    (hA_zero : ∀ l ∈ Z₂, ∀ j, j ∉ Z₁ → A (EuclideanSpace.single j 1) l = 0)
    (hA_nn : ∀ l ∈ Z₂, ∀ j ∈ Z₁, 0 ≤ A (EuclideanSpace.single j 1) l)
    (hB_zero : ∀ j ∈ Z₁, ∀ l, l ∉ Z₂ → B (EuclideanSpace.single l 1) j = 0)
    (hB_nn : ∀ j ∈ Z₁, ∀ l ∈ Z₂, 0 ≤ B (EuclideanSpace.single l 1) j) :
    ∀ l ∈ Z₂, ∃ j ∈ Z₁,
      0 < A (EuclideanSpace.single j 1) l ∧
      0 < B (EuclideanSpace.single l 1) j ∧
      (∀ j', j' ≠ j → A (EuclideanSpace.single j' 1) l = 0) ∧
      (∀ l', l' ≠ l → B (EuclideanSpace.single l' 1) j = 0) := by
  intro l hl
  -- From (A ∘ B)(e_l)_l = 1:
  have h1 : ∑ j : Fin d, B (EuclideanSpace.single l 1) j * A (EuclideanSpace.single j 1) l = 1 := by
    have hAB' := congrArg (fun (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =>
      T (EuclideanSpace.single l 1) l) hAB
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      single_apply_eq, ↓reduceIte] at hAB'
    rw [← fderivWithin_apply_expand A (B (EuclideanSpace.single l 1)) l]
    exact hAB'
  -- Every term is ≥ 0, and sum is 1, so some term is > 0
  have hex : ∃ j : Fin d,
      0 < B (EuclideanSpace.single l 1) j * A (EuclideanSpace.single j 1) l := by
    by_contra hall
    push Not at hall
    have hle : ∑ j : Fin d,
        B (EuclideanSpace.single l 1) j * A (EuclideanSpace.single j 1) l ≤ 0 :=
      Finset.sum_nonpos fun j _ => hall j
    linarith
  obtain ⟨j, hj_pos⟩ := hex
  have hjZ1 : j ∈ Z₁ := by
    by_contra hjnot
    rw [hA_zero l hl j hjnot, mul_zero] at hj_pos
    exact lt_irrefl 0 hj_pos
  have hAj_nn : 0 ≤ A (EuclideanSpace.single j 1) l := hA_nn l hl j hjZ1
  have hBl_nn : 0 ≤ B (EuclideanSpace.single l 1) j := hB_nn j hjZ1 l hl
  have hAj_pos : 0 < A (EuclideanSpace.single j 1) l := by
    refine lt_of_le_of_ne hAj_nn ?_
    intro h0; rw [← h0, mul_zero] at hj_pos; exact lt_irrefl 0 hj_pos
  have hBl_pos : 0 < B (EuclideanSpace.single l 1) j := by
    refine lt_of_le_of_ne hBl_nn ?_
    intro h0; rw [← h0, zero_mul] at hj_pos; exact lt_irrefl 0 hj_pos
  refine ⟨j, hjZ1, hAj_pos, hBl_pos, ?_, ?_⟩
  · intro j' hj'
    by_cases hj'Z1 : j' ∈ Z₁
    · -- Use (B ∘ A)(e_{j'})_j = 0
      have h0 : ∑ l' : Fin d,
          A (EuclideanSpace.single j' 1) l' * B (EuclideanSpace.single l' 1) j = 0 := by
        have hBA' := congrArg (fun (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =>
          T (EuclideanSpace.single j' 1) j) hBA
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          single_apply_eq, hj'.symm, ↓reduceIte] at hBA'
        rw [← fderivWithin_apply_expand B (A (EuclideanSpace.single j' 1)) j]
        exact hBA'
      have hterm_nn : ∀ l' ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ A (EuclideanSpace.single j' 1) l' * B (EuclideanSpace.single l' 1) j := by
        intro l' _
        by_cases hl'Z2 : l' ∈ Z₂
        · exact mul_nonneg (hA_nn l' hl'Z2 j' hj'Z1) (hB_nn j hjZ1 l' hl'Z2)
        · rw [hB_zero j hjZ1 l' hl'Z2, mul_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0 l (Finset.mem_univ l)
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hBl_pos)
    · exact hA_zero l hl j' hj'Z1
  · intro l' hl'
    by_cases hl'Z2 : l' ∈ Z₂
    · -- Use (A ∘ B)(e_{l'})_l = 0
      have h0 : ∑ j' : Fin d,
          B (EuclideanSpace.single l' 1) j' * A (EuclideanSpace.single j' 1) l = 0 := by
        have hAB' := congrArg (fun (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =>
          T (EuclideanSpace.single l' 1) l) hAB
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          single_apply_eq, hl'.symm, ↓reduceIte] at hAB'
        rw [← fderivWithin_apply_expand A (B (EuclideanSpace.single l' 1)) l]
        exact hAB'
      have hterm_nn : ∀ j' ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ B (EuclideanSpace.single l' 1) j' * A (EuclideanSpace.single j' 1) l := by
        intro j' _
        by_cases hj'Z1 : j' ∈ Z₁
        · exact mul_nonneg (hB_nn j' hj'Z1 l' hl'Z2) (hA_nn l hl j' hj'Z1)
        · rw [hA_zero l hl j' hj'Z1, mul_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp h0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hAj_pos)
    · exact hB_zero j hjZ1 l' hl'Z2

/-- Corner-diffeomorphism derivative & local zero-preservation lemma for two smooth charts
`e₁, e₂` on a smooth manifold with corners `X`. -/
lemma corner_diffeo_local {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
    {e₁ e₂ : OpenPartialHomeomorph X (EuclideanQuadrant d)}
    (he₁ : e₁ ∈ atlas (EuclideanQuadrant d) X)
    (he₂ : e₂ ∈ atlas (EuclideanQuadrant d) X)
    {x : X} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    let Id := modelWithCornersEuclideanQuadrant d
    let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y => Id (e₂ (e₁.symm (Id.symm y)))
    let q₁ := (e₁ x).1
    let q₂ := (e₂ x).1
    ContDiffWithinAt ℝ (⊤ : ℕ∞) ψ (QRange d) q₁ ∧
    ∀ l : Fin d, q₂ l = 0 →
      ∃ j : Fin d, q₁ j = 0 ∧
        0 < fderivWithin ℝ ψ (QRange d) q₁ (EuclideanSpace.single j 1) l ∧
        (∀ j' : Fin d, j' ≠ j →
          fderivWithin ℝ ψ (QRange d) q₁ (EuclideanSpace.single j' 1) l = 0) ∧
        (∃ V ∈ nhdsWithin q₁ (QRange d), ∀ y ∈ V, ψ y l = 0 ↔ y j = 0) := by
  intro Id ψ q₁ q₂
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => Id (e₁ (e₂.symm (Id.symm z)))
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid (⊤ : ℕ∞) Id :=
    HasGroupoid.compatible he₁ he₂
  have hmem_symm : (e₁.symm.trans e₂).symm ∈ contDiffGroupoid (⊤ : ℕ∞) Id :=
    StructureGroupoid.symm _ hmem
  -- Transition source and target in QRange d
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    Id.symm ⁻¹' (e₁.symm.trans e₂).source ∩ QRange d
  let S₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    Id.symm ⁻¹' (e₁.symm.trans e₂).target ∩ QRange d
  have hψ_on : ContDiffOn ℝ (⊤ : ℕ∞) ψ S₁ := hmem.1
  have hφ_on : ContDiffOn ℝ (⊤ : ℕ∞) φ S₂ := hmem_symm.1
  have hq₁_Q : q₁ ∈ QRange d := ⟨e₁ x, rfl⟩
  have hq₂_Q : q₂ ∈ QRange d := ⟨e₂ x, rfl⟩
  have hq₁_S₁ : q₁ ∈ S₁ := by
    refine ⟨?_, hq₁_Q⟩
    show Id.symm q₁ ∈ (e₁.symm.trans e₂).source
    have hId1 : Id.symm q₁ = e₁ x := Id.left_inv (e₁ x)
    rw [hId1]
    exact ⟨e₁.map_source hx₁, by simpa [e₁.left_inv hx₁] using hx₂⟩
  have hq₂_S₂ : q₂ ∈ S₂ := by
    refine ⟨?_, hq₂_Q⟩
    show Id.symm q₂ ∈ (e₁.symm.trans e₂).target
    have hId2 : Id.symm q₂ = e₂ x := Id.left_inv (e₂ x)
    rw [hId2]
    exact ⟨e₂.map_source hx₂, by simpa [e₂.left_inv hx₂] using hx₁⟩
  have hS₁_open : IsOpen (Id.symm ⁻¹' (e₁.symm.trans e₂).source) :=
    (e₁.symm.trans e₂).open_source.preimage Id.continuous_symm
  have hS₂_open : IsOpen (Id.symm ⁻¹' (e₁.symm.trans e₂).target) :=
    (e₁.symm.trans e₂).open_target.preimage Id.continuous_symm
  have hS₁_nhds : ∀ y ∈ S₁, S₁ ∈ nhdsWithin y (QRange d) := fun y hy =>
    inter_mem (nhdsWithin_le_nhds (hS₁_open.mem_nhds hy.1)) self_mem_nhdsWithin
  have hS₂_nhds : ∀ z ∈ S₂, S₂ ∈ nhdsWithin z (QRange d) := fun z hz =>
    inter_mem (nhdsWithin_le_nhds (hS₂_open.mem_nhds hz.1)) self_mem_nhdsWithin
  have hψ_at : ∀ y ∈ S₁, ContDiffWithinAt ℝ (⊤ : ℕ∞) ψ (QRange d) y := fun y hy =>
    (hψ_on y hy).mono_of_mem_nhdsWithin (hS₁_nhds y hy)
  have hφ_at : ∀ z ∈ S₂, ContDiffWithinAt ℝ (⊤ : ℕ∞) φ (QRange d) z := fun z hz =>
    (hφ_on z hz).mono_of_mem_nhdsWithin (hS₂_nhds z hz)
  have hψ_maps : Set.MapsTo ψ S₁ S₂ := by
    intro y hy
    refine ⟨?_, ⟨e₂ (e₁.symm (Id.symm y)), rfl⟩⟩
    show Id.symm (Id (e₂ (e₁.symm (Id.symm y)))) ∈ (e₁.symm.trans e₂).target
    rw [Id.left_inv]
    exact (e₁.symm.trans e₂).map_source hy.1
  have hφ_maps : Set.MapsTo φ S₂ S₁ := by
    intro z hz
    refine ⟨?_, ⟨e₁ (e₂.symm (Id.symm z)), rfl⟩⟩
    show Id.symm (Id (e₁ (e₂.symm (Id.symm z)))) ∈ (e₁.symm.trans e₂).source
    rw [Id.left_inv]
    exact (e₁.symm.trans e₂).map_target hz.1
  have hφψ : ∀ y ∈ S₁, φ (ψ y) = y := by
    intro y hy
    change Id (e₁ (e₂.symm (Id.symm (Id (e₂ (e₁.symm (Id.symm y))))))) = y
    rw [Id.left_inv]
    have := (e₁.symm.trans e₂).left_inv hy.1
    change e₁ (e₂.symm (e₂ (e₁.symm (Id.symm y)))) = Id.symm y at this
    rw [this]
    exact Id.right_inv hy.2
  have hψφ : ∀ z ∈ S₂, ψ (φ z) = z := by
    intro z hz
    change Id (e₂ (e₁.symm (Id.symm (Id (e₁ (e₂.symm (Id.symm z))))))) = z
    rw [Id.left_inv]
    have := (e₁.symm.trans e₂).right_inv hz.1
    change e₂ (e₁.symm (e₁ (e₂.symm (Id.symm z)))) = Id.symm z at this
    rw [this]
    exact Id.right_inv hz.2
  have hψq₁ : ψ q₁ = q₂ := by
    change Id (e₂ (e₁.symm (Id.symm (Id (e₁ x))))) = Id (e₂ x)
    rw [Id.left_inv, e₁.left_inv hx₁]
  -- Helper: at ANY y ∈ S₁, A_y = dψ_y and B_y = dφ_{ψ y} satisfy the monomial matrix lemma
  have hmono_at : ∀ y ∈ S₁,
      let A := fderivWithin ℝ ψ (QRange d) y
      let B := fderivWithin ℝ φ (QRange d) (ψ y)
      (∀ l : Fin d, ψ y l = 0 →
        ∃ j : Fin d, y j = 0 ∧
          0 < A (EuclideanSpace.single j 1) l ∧
          0 < B (EuclideanSpace.single l 1) j ∧
          (∀ j', j' ≠ j → A (EuclideanSpace.single j' 1) l = 0) ∧
          (∀ l', l' ≠ l → B (EuclideanSpace.single l' 1) j = 0)) ∧
      (∀ j : Fin d, y j = 0 →
        ∃ l : Fin d, ψ y l = 0 ∧
          0 < B (EuclideanSpace.single l 1) j ∧
          0 < A (EuclideanSpace.single j 1) l ∧
          (∀ l', l' ≠ l → B (EuclideanSpace.single l' 1) j = 0) ∧
          (∀ j', j' ≠ j → A (EuclideanSpace.single j' 1) l = 0)) := by
    intro y hy
    have hz : ψ y ∈ S₂ := hψ_maps hy
    have hψ_diff : DifferentiableWithinAt ℝ ψ (QRange d) y :=
      (hψ_at y hy).differentiableWithinAt (by simp)
    have hφ_diff : DifferentiableWithinAt ℝ φ (QRange d) (ψ y) :=
      (hφ_at (ψ y) hz).differentiableWithinAt (by simp)
    have hBA : (fderivWithin ℝ φ (QRange d) (ψ y)).comp (fderivWithin ℝ ψ (QRange d) y) =
        ContinuousLinearMap.id ℝ _ := by
      have hcomp := fderivWithin_comp y hφ_diff hψ_diff
        (fun w _ => (⟨e₂ (e₁.symm (Id.symm w)), rfl⟩ : ψ w ∈ QRange d))
        (uniqueDiffOn_QRange d y hy.2)
      rw [← hcomp]
      have heq : (φ ∘ ψ) =ᶠ[nhdsWithin y (QRange d)] id :=
        Filter.eventuallyEq_of_mem (hS₁_nhds y hy) (fun w hw => hφψ w hw)
      rw [heq.fderivWithin_eq (hφψ y hy), fderivWithin_id (uniqueDiffOn_QRange d y hy.2)]
    have hAB : (fderivWithin ℝ ψ (QRange d) y).comp (fderivWithin ℝ φ (QRange d) (ψ y)) =
        ContinuousLinearMap.id ℝ _ := by
      have hψ_diff' : DifferentiableWithinAt ℝ ψ (QRange d) (φ (ψ y)) := by
        rwa [hφψ y hy]
      have hcomp := fderivWithin_comp (ψ y) hψ_diff' hφ_diff
        (fun w _ => (⟨e₁ (e₂.symm (Id.symm w)), rfl⟩ : φ w ∈ QRange d))
        (uniqueDiffOn_QRange d (ψ y) hz.2)
      rw [hφψ y hy] at hcomp
      rw [← hcomp]
      have heq : (ψ ∘ φ) =ᶠ[nhdsWithin (ψ y) (QRange d)] id :=
        Filter.eventuallyEq_of_mem (hS₂_nhds (ψ y) hz) (fun w hw => hψφ w hw)
      rw [heq.fderivWithin_eq (hψφ (ψ y) hz), fderivWithin_id (uniqueDiffOn_QRange d (ψ y) hz.2)]
    have hψ_nn_all : ∀ w, ∀ l, 0 ≤ ψ w l := fun w l => (e₂ (e₁.symm (Id.symm w))).2 l
    have hφ_nn_all : ∀ w, ∀ j, 0 ≤ φ w j := fun w j => (e₁ (e₂.symm (Id.symm w))).2 j
    have hA_zero : ∀ l ∈ {l : Fin d | ψ y l = 0}, ∀ j, j ∉ {j : Fin d | y j = 0} →
        fderivWithin ℝ ψ (QRange d) y (EuclideanSpace.single j 1) l = 0 := by
      intro l hl j hj
      have hj_pos : 0 < y j := lt_of_le_of_ne ((mem_QRange_iff.mp hy.2) j) (Ne.symm hj)
      exact fderivWithin_quadrant_zero_of_pos_coord hy.2 hψ_diff hj_pos l hl
        (Eventually.of_forall fun w => hψ_nn_all w l)
    have hA_nn : ∀ l ∈ {l : Fin d | ψ y l = 0}, ∀ j ∈ {j : Fin d | y j = 0},
        0 ≤ fderivWithin ℝ ψ (QRange d) y (EuclideanSpace.single j 1) l := by
      intro l hl j _
      exact fderivWithin_quadrant_nonneg_of_nonneg hy.2 hψ_diff j l hl
        (Eventually.of_forall fun t => hψ_nn_all _ l)
    have hB_zero : ∀ j ∈ {j : Fin d | y j = 0}, ∀ l, l ∉ {l : Fin d | ψ y l = 0} →
        fderivWithin ℝ φ (QRange d) (ψ y) (EuclideanSpace.single l 1) j = 0 := by
      intro j hj l hl
      have hl_pos : 0 < ψ y l := lt_of_le_of_ne ((mem_QRange_iff.mp hz.2) l) (Ne.symm hl)
      exact fderivWithin_quadrant_zero_of_pos_coord hz.2 hφ_diff hl_pos j
        (by rw [hφψ y hy]; exact hj) (Eventually.of_forall fun w => hφ_nn_all w j)
    have hB_nn : ∀ j ∈ {j : Fin d | y j = 0}, ∀ l ∈ {l : Fin d | ψ y l = 0},
        0 ≤ fderivWithin ℝ φ (QRange d) (ψ y) (EuclideanSpace.single l 1) j := by
      intro j hj l _
      exact fderivWithin_quadrant_nonneg_of_nonneg hz.2 hφ_diff l j
        (by rw [hφψ y hy]; exact hj) (Eventually.of_forall fun t => hφ_nn_all _ j)
    exact ⟨nonneg_inv_monomial _ _ hBA hAB hA_zero hA_nn hB_zero hB_nn,
      nonneg_inv_monomial _ _ hAB hBA hB_zero hB_nn hA_zero hA_nn⟩
  -- Now prove the main claim using continuity of fderivWithin at q₁ and q₂
  refine ⟨hψ_at q₁ hq₁_S₁, ?_⟩
  intro l hl
  have hl' : ψ q₁ l = 0 := by rwa [hψq₁]
  obtain ⟨j, hj, hAj_pos, hBl_pos, hA_other, hB_other⟩ := (hmono_at q₁ hq₁_S₁).1 l hl'
  refine ⟨j, hj, hAj_pos, hA_other, ?_⟩
  -- Continuity of y ↦ (fderivWithin ψ y (e_j)) l at q₁
  have hcont_dψ : ContinuousWithinAt (fderivWithin ℝ ψ (QRange d)) (QRange d) q₁ :=
    (hψ_at q₁ hq₁_S₁).continuousWithinAt_fderivWithin (uniqueDiffOn_QRange d) (by simp) hq₁_Q
  have hcont_dψ_jl : ContinuousWithinAt
      (fun y => fderivWithin ℝ ψ (QRange d) y (EuclideanSpace.single j (1 : ℝ)) l)
      (QRange d) q₁ := by
    have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt.comp_continuousWithinAt hcont_dψ)
    exact (PiLp.continuous_apply 2 _ l).continuousAt.comp_continuousWithinAt h1
  have hpos_dψ : ∀ᶠ y in nhdsWithin q₁ (QRange d),
      0 < fderivWithin ℝ ψ (QRange d) y (EuclideanSpace.single j 1) l :=
    hcont_dψ_jl.eventually (isOpen_Ioi.mem_nhds hAj_pos)
  -- Continuity of z ↦ (fderivWithin φ z (e_l)) j at q₂, composed with ψ
  have hcont_dφ : ContinuousWithinAt (fderivWithin ℝ φ (QRange d)) (QRange d) q₂ :=
    (hφ_at q₂ hq₂_S₂).continuousWithinAt_fderivWithin (uniqueDiffOn_QRange d) (by simp) hq₂_Q
  have hcont_dφ_lj : ContinuousWithinAt
      (fun z => fderivWithin ℝ φ (QRange d) z (EuclideanSpace.single l (1 : ℝ)) j)
      (QRange d) q₂ := by
    have h1 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace.single l (1 : ℝ))).continuous.continuousAt.comp_continuousWithinAt hcont_dφ)
    exact (PiLp.continuous_apply 2 _ j).continuousAt.comp_continuousWithinAt h1
  have hcont_ψ : ContinuousWithinAt ψ (QRange d) q₁ := (hψ_at q₁ hq₁_S₁).continuousWithinAt
  have htend_ψ : Tendsto ψ (nhdsWithin q₁ (QRange d)) (nhdsWithin q₂ (QRange d)) := by
    rw [← hψq₁]
    exact tendsto_nhdsWithin_iff.mpr ⟨hcont_ψ,
      Eventually.of_forall fun w => (⟨e₂ (e₁.symm (Id.symm w)), rfl⟩ : ψ w ∈ QRange d)⟩
  have hpos_dφ : ∀ᶠ y in nhdsWithin q₁ (QRange d),
      0 < fderivWithin ℝ φ (QRange d) (ψ y) (EuclideanSpace.single l 1) j := by
    have hBl_pos' : 0 < fderivWithin ℝ φ (QRange d) q₂ (EuclideanSpace.single l 1) j := by
      rwa [← hψq₁]
    exact htend_ψ.eventually (hcont_dφ_lj.eventually (isOpen_Ioi.mem_nhds hBl_pos'))
  -- Combine into a single neighborhood V ∈ nhdsWithin q₁ (QRange d)
  refine ⟨{y | y ∈ S₁ ∧
      0 < fderivWithin ℝ ψ (QRange d) y (EuclideanSpace.single j 1) l ∧
      0 < fderivWithin ℝ φ (QRange d) (ψ y) (EuclideanSpace.single l 1) j},
    inter_mem (hS₁_nhds q₁ hq₁_S₁) (inter_mem hpos_dψ hpos_dφ), ?_⟩
  rintro y ⟨hyS₁, hposA, hposB⟩
  constructor
  · intro hψyl
    obtain ⟨j_y, hj_y, _, _, hAy_other, _⟩ := (hmono_at y hyS₁).1 l hψyl
    have hjeq : j = j_y := by
      by_contra hne
      have := hAy_other j hne
      linarith
    rwa [hjeq]
  · intro hyj
    obtain ⟨l_y, hl_y, _, _, hBy_other, _⟩ := (hmono_at y hyS₁).2 j hyj
    have hleq : l = l_y := by
      by_contra hne
      have := hBy_other l hne
      linarith
    rwa [hleq]

/-! ### Section 4: Universal Affine Precomposition Closure & Chart-Invariance Corollaries -/

/-- Affine map `Δ^m → Δ^k` sending vertex `a : Fin (m + 1)` to `w a : Δ^k`. -/
noncomputable def affineSimplexMap {m k : ℕ} (w : Fin (m + 1) → StdSimplex k) :
    C(StdSimplex m, StdSimplex k) where
  toFun t :=
    ⟨fun r => ∑ a : Fin (m + 1), t.1 a * (w a).1 r, by
      refine ⟨?_, ?_⟩
      · intro r
        exact Finset.sum_nonneg fun a _ => mul_nonneg (t.2.1 a) ((w a).2.1 r)
      · rw [Finset.sum_comm]
        calc
          ∑ a : Fin (m + 1), ∑ r : Fin (k + 1), t.1 a * (w a).1 r
              = ∑ a : Fin (m + 1), t.1 a * ∑ r : Fin (k + 1), (w a).1 r := by
                congr 1; ext a; rw [Finset.mul_sum]
          _ = ∑ a : Fin (m + 1), t.1 a * 1 := by
                congr 1; ext a; rw [(w a).2.2]
          _ = 1 := by simp [t.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

@[simp]
lemma affineSimplexMap_apply {m k : ℕ} (w : Fin (m + 1) → StdSimplex k)
    (t : StdSimplex m) (r : Fin (k + 1)) :
    (affineSimplexMap w t).1 r = ∑ a : Fin (m + 1), t.1 a * (w a).1 r := rfl

/-- Raw ambient affine map `ℝ^m → ℝ^k` representing `affineSimplexMap w` in charts `a₀` and `r₀`. -/
noncomputable def affineChartMap {m k : ℕ} (w : Fin (m + 1) → StdSimplex k)
    (a₀ : Fin (m + 1)) (r₀ : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin k) :=
  simplexToQuadrant k r₀ (fun r => ∑ a : Fin (m + 1), quadrantToSimplex m a₀ u a * (w a).1 r)

lemma affineChartMap_apply {m k : ℕ} (w : Fin (m + 1) → StdSimplex k)
    (a₀ : Fin (m + 1)) (r₀ : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin m)) (i : Fin k) :
    affineChartMap w a₀ r₀ u i =
      (w a₀).1 (r₀.succAbove i) +
      ∑ b : Fin m, u b * ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) := by
  simp only [affineChartMap, simplexToQuadrant_apply]
  rw [Fin.sum_univ_succAbove _ a₀, quadrantToSimplex_self]
  simp only [quadrantToSimplex_succAbove]
  rw [sub_mul, one_mul, Finset.sum_mul]
  have : ∀ x y z : ℝ, x - y + z = x + (z - y) := fun x y z => by ring
  rw [this, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ => by ring

lemma contDiff_affineChartMap {m k : ℕ} (w : Fin (m + 1) → StdSimplex k)
    (a₀ : Fin (m + 1)) (r₀ : Fin (k + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (affineChartMap w a₀ r₀) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun (u : EuclideanSpace ℝ (Fin m)) (i : Fin k) =>
      affineChartMap w a₀ r₀ u i) := by
    rw [contDiff_pi]
    intro i
    have : (fun u => affineChartMap w a₀ r₀ u i) =
        fun u => (w a₀).1 (r₀.succAbove i) +
          ∑ b : Fin m, u b *
            ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) := by
      ext u; exact affineChartMap_apply w a₀ r₀ u i
    rw [this]
    refine contDiff_const.add (ContDiff.sum fun b _ => ?_)
    exact ((EuclideanSpace.proj b : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff).mul contDiff_const
  exact (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma fderiv_affineChartMap_single {m k : ℕ} (w : Fin (m + 1) → StdSimplex k)
    (a₀ : Fin (m + 1)) (r₀ : Fin (k + 1)) (u₀ : EuclideanSpace ℝ (Fin m))
    (b : Fin m) (i : Fin k) :
    (fderiv ℝ (affineChartMap w a₀ r₀) u₀ (EuclideanSpace.single b 1)) i =
      (w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i) := by
  have hdiff : DifferentiableAt ℝ (affineChartMap w a₀ r₀) u₀ :=
    (contDiff_affineChartMap w a₀ r₀).differentiable (by simp) u₀
  have hray : HasDerivAt (fun t : ℝ => u₀ + t • EuclideanSpace.single b (1 : ℝ))
      (EuclideanSpace.single b (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single b (1 : ℝ))).const_add u₀
  have hfd : HasFDerivAt (affineChartMap w a₀ r₀) (fderiv ℝ (affineChartMap w a₀ r₀) u₀)
      (u₀ + (0 : ℝ) • EuclideanSpace.single b (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have hd1 : HasDerivAt
      (fun t : ℝ => affineChartMap w a₀ r₀ (u₀ + t • EuclideanSpace.single b (1 : ℝ)) i)
      ((fderiv ℝ (affineChartMap w a₀ r₀) u₀ (EuclideanSpace.single b (1 : ℝ))) i) 0 := by
    let projI : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    exact projI.hasFDerivAt.comp_hasDerivAt 0 (by simpa using hfd.comp_hasDerivAt 0 hray)
  have hfun : (fun t : ℝ => affineChartMap w a₀ r₀ (u₀ + t • EuclideanSpace.single b 1) i) =
      fun t : ℝ => affineChartMap w a₀ r₀ u₀ i +
        t * ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) := by
    ext t
    rw [affineChartMap_apply, affineChartMap_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply_eq]
    have hsplit : ∑ c : Fin m, (u₀ c + t * if c = b then (1 : ℝ) else 0) *
          ((w (a₀.succAbove c)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) =
        (∑ c : Fin m, u₀ c *
          ((w (a₀.succAbove c)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i))) +
        t * ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    linarith
  have hd2 : HasDerivAt
      (fun t : ℝ => affineChartMap w a₀ r₀ u₀ i +
        t * ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)))
      ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ((w (a₀.succAbove b)).1 (r₀.succAbove i) - (w a₀).1 (r₀.succAbove i))).const_add
      (affineChartMap w a₀ r₀ u₀ i)
  rw [hfun] at hd1
  exact hd1.unique hd2

/-- **Core transfer lemma**: If `σ` satisfies the transversal smoothness condition at `p = L p₀`
for ONE pair `(r₀, e)`, then `σ ∘ L` satisfies it at `p₀` for EVERY `a₀` with `0 < p₀ a₀` and
the same chart `e`! -/
lemma trans_at_comp_affine_same_chart {d : ℕ} {X : Type*} [TopologicalSpace X]
    {m k : ℕ} (σ : C(StdSimplex k, X)) (w : Fin (m + 1) → StdSimplex k)
    (e : OpenPartialHomeomorph X (EuclideanQuadrant d))
    (p₀ : StdSimplex m) (a₀ : Fin (m + 1)) (ha₀ : 0 < p₀.1 a₀)
    (r₀ : Fin (k + 1)) (_hr₀ : 0 < (affineSimplexMap w p₀).1 r₀)
    (hcd : ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartCoordRep d X e k σ r₀)
      (QRange k) (simplexToQuadrant k r₀ (affineSimplexMap w p₀).1))
    (htrans : ∀ j : Fin d, (e (σ (affineSimplexMap w p₀))).1 j = 0 →
      ∃ S : Set (Fin k),
        (∀ i ∈ S, simplexToQuadrant k r₀ (affineSimplexMap w p₀).1 i = 0) ∧
        (∃ V ∈ nhdsWithin (simplexToQuadrant k r₀ (affineSimplexMap w p₀).1) (QRange k),
          ∀ v ∈ V, chartCoordRep d X e k σ r₀ v j = 0 ↔ ∀ i ∈ S, v i = 0) ∧
        (∀ i ∈ S, 0 < fderivWithin ℝ (chartCoordRep d X e k σ r₀) (QRange k)
          (simplexToQuadrant k r₀ (affineSimplexMap w p₀).1) (EuclideanSpace.single i 1) j)) :
    let u₀ := simplexToQuadrant m a₀ p₀.1
    let g' := chartCoordRep d X e m (σ.comp (affineSimplexMap w)) a₀
    ContDiffWithinAt ℝ (⊤ : ℕ∞) g' (QRange m) u₀ ∧
    ∀ j : Fin d, (e (σ (affineSimplexMap w p₀))).1 j = 0 →
      ∃ T : Set (Fin m), (∀ b ∈ T, u₀ b = 0) ∧
        (∃ U ∈ nhdsWithin u₀ (QRange m), ∀ u ∈ U, g' u j = 0 ↔ ∀ b ∈ T, u b = 0) ∧
        (∀ b ∈ T, 0 < fderivWithin ℝ g' (QRange m) u₀ (EuclideanSpace.single b 1) j) := by
  intro u₀ g'
  let p := affineSimplexMap w p₀
  let v₀ := simplexToQuadrant k r₀ p.1
  let g := chartCoordRep d X e k σ r₀
  let Φ := affineChartMap w a₀ r₀
  have hu₀_Q : u₀ ∈ QRange m := simplexToQuadrant_mem_QRange m a₀ p₀
  have hv₀_Q : v₀ ∈ QRange k := simplexToQuadrant_mem_QRange k r₀ p
  have hΦu₀ : Φ u₀ = v₀ := by
    ext i
    simp only [Φ, affineChartMap, simplexToQuadrant_apply, v₀, p, affineSimplexMap_apply, u₀]
    rw [quadrantToSimplex_simplexToQuadrant]
  -- Near u₀ in QRange m, Φ maps into QRange k and g' agrees with g ∘ Φ
  have hΦ_maps_ev : ∀ᶠ u in nhdsWithin u₀ (QRange m),
      Φ u ∈ QRange k ∧ g' u = g (Φ u) := by
    filter_upwards [eventually_quadrantToSimplex_mem_stdSimplex ha₀] with u hu
    let t : StdSimplex m := ⟨quadrantToSimplex m a₀ u, hu⟩
    let q : StdSimplex k := affineSimplexMap w t
    have hΦ_eq : Φ u = simplexToQuadrant k r₀ q.1 := rfl
    have hΦ_Q : Φ u ∈ QRange k := by rw [hΦ_eq]; exact simplexToQuadrant_mem_QRange k r₀ q
    have hq_mem : quadrantToSimplex k r₀ (Φ u) ∈ stdSimplex ℝ (Fin (k + 1)) := by
      rw [hΦ_eq, quadrantToSimplex_simplexToQuadrant]; exact q.2
    refine ⟨hΦ_Q, ?_⟩
    change chartCoordRep d X e m (σ.comp (affineSimplexMap w)) a₀ u =
      chartCoordRep d X e k σ r₀ (Φ u)
    rw [chartCoordRep_apply_of_mem e (σ.comp (affineSimplexMap w)) a₀ hu,
      chartCoordRep_apply_of_mem e σ r₀ hq_mem]
    have hpt : (⟨quadrantToSimplex k r₀ (Φ u), hq_mem⟩ : StdSimplex k) = affineSimplexMap w t := by
      refine Subtype.ext ?_
      change quadrantToSimplex k r₀ (Φ u) = q.1
      rw [hΦ_eq, quadrantToSimplex_simplexToQuadrant]
    rw [hpt]
    rfl
  have hΦ_maps_set : ∃ W ∈ nhdsWithin u₀ (QRange m),
      Set.MapsTo Φ W (QRange k) ∧ ∀ u ∈ W, g' u = g (Φ u) :=
    ⟨{u | Φ u ∈ QRange k ∧ g' u = g (Φ u)}, hΦ_maps_ev,
      fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨W, hW_nhds, hW_maps, hW_eq⟩ := hΦ_maps_set
  have hΦ_cd : ContDiffWithinAt ℝ (⊤ : ℕ∞) Φ (QRange m) u₀ :=
    (contDiff_affineChartMap w a₀ r₀).contDiffWithinAt
  -- ContDiffWithinAt of g' at u₀
  have hcd_comp : ContDiffWithinAt ℝ (⊤ : ℕ∞) (g ∘ Φ) (QRange m) u₀ := by
    have h1 : ContDiffWithinAt ℝ (⊤ : ℕ∞) g (QRange k) (Φ u₀) := by rwa [hΦu₀]
    have h2 : ContDiffWithinAt ℝ (⊤ : ℕ∞) Φ (W ∩ QRange m) u₀ :=
      hΦ_cd.mono Set.inter_subset_right
    have h3 : ContDiffWithinAt ℝ (⊤ : ℕ∞) (g ∘ Φ) (W ∩ QRange m) u₀ :=
      h1.comp u₀ h2 (fun u hu => hW_maps hu.1)
    exact h3.mono_of_mem_nhdsWithin (inter_mem hW_nhds self_mem_nhdsWithin)
  have hg'_eq_ev : g' =ᶠ[nhdsWithin u₀ (QRange m)] (g ∘ Φ) :=
    Filter.eventuallyEq_of_mem hW_nhds hW_eq
  have hg'_eq_at : g' u₀ = g (Φ u₀) := by
    rw [hΦu₀]
    change chartCoordRep d X e m (σ.comp (affineSimplexMap w)) a₀ (simplexToQuadrant m a₀ p₀.1) =
      chartCoordRep d X e k σ r₀ (simplexToQuadrant k r₀ p.1)
    rw [chartCoordRep_at_point, chartCoordRep_at_point]; rfl
  have hcd' : ContDiffWithinAt ℝ (⊤ : ℕ∞) g' (QRange m) u₀ :=
    hcd_comp.congr_of_eventuallyEq hg'_eq_ev hg'_eq_at
  refine ⟨hcd', ?_⟩
  intro j hj
  obtain ⟨S, hS_zero, ⟨V, hV_nhds, hV_pre⟩, hS_pos⟩ := htrans j hj
  -- For every i ∈ S: v₀ i = 0, so p (r₀.succAbove i) = 0, hence (w a) (r₀.succAbove i) = 0 for all
  -- a with p₀ a > 0 (in particular a = a₀, and a = a₀.succAbove b whenever u₀ b > 0)!
  have hw_zero_of_pos : ∀ i ∈ S, ∀ a : Fin (m + 1), 0 < p₀.1 a →
      (w a).1 (r₀.succAbove i) = 0 := by
    intro i hi a ha
    have hsum0 : ∑ c : Fin (m + 1), p₀.1 c * (w c).1 (r₀.succAbove i) = 0 := hS_zero i hi
    have hnn : ∀ c ∈ (Finset.univ : Finset (Fin (m + 1))),
        0 ≤ p₀.1 c * (w c).1 (r₀.succAbove i) :=
      fun c _ => mul_nonneg (p₀.2.1 c) ((w c).2.1 _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt ha)
  -- For every i ∈ S, Φ u i = ∑ b, u b * (w (a₀.succAbove b)) (r₀.succAbove i)
  have hΦ_formula : ∀ i ∈ S, ∀ u : EuclideanSpace ℝ (Fin m),
      Φ u i = ∑ b : Fin m, u b * (w (a₀.succAbove b)).1 (r₀.succAbove i) := by
    intro i hi u
    rw [affineChartMap_apply, hw_zero_of_pos i hi a₀ ha₀, zero_add]
    simp_rw [sub_zero]
  have hΦ_deriv_i : ∀ i ∈ S, ∀ b : Fin m,
      (fderiv ℝ Φ u₀ (EuclideanSpace.single b 1)) i = (w (a₀.succAbove b)).1 (r₀.succAbove i) := by
    intro i hi b
    rw [fderiv_affineChartMap_single, hw_zero_of_pos i hi a₀ ha₀, sub_zero]
  -- Define T = {b : Fin m | u₀ b = 0 ∧ ∃ i ∈ S, 0 < (w (a₀.succAbove b)) (r₀.succAbove i)}
  let T : Set (Fin m) :=
    {b : Fin m | u₀ b = 0 ∧ ∃ i ∈ S, 0 < (w (a₀.succAbove b)).1 (r₀.succAbove i)}
  refine ⟨T, fun b hb => hb.1, ?_, ?_⟩
  · -- Preimage condition
    have htend_Φ : Tendsto Φ (nhdsWithin u₀ (QRange m)) (nhdsWithin v₀ (QRange k)) := by
      rw [← hΦu₀]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨(contDiff_affineChartMap w a₀ r₀).continuous.continuousWithinAt,
          Filter.eventually_of_mem hW_nhds hW_maps⟩
    refine ⟨W ∩ QRange m ∩ Φ ⁻¹' V,
      inter_mem (inter_mem hW_nhds self_mem_nhdsWithin) (htend_Φ.eventually hV_nhds), ?_⟩
    rintro u ⟨⟨huW, huQ⟩, huV⟩
    rw [hW_eq u huW, hV_pre (Φ u) huV]
    constructor
    · intro h i hiT
      obtain ⟨_, i₀, hi₀S, hwpos⟩ := hiT
      have h0 : ∑ b : Fin m, u b * (w (a₀.succAbove b)).1 (r₀.succAbove i₀) = 0 := by
        rw [← hΦ_formula i₀ hi₀S u]; exact h i₀ hi₀S
      have hnn : ∀ b ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ u b * (w (a₀.succAbove b)).1 (r₀.succAbove i₀) :=
        fun b _ => mul_nonneg (mem_QRange_iff.mp huQ b) ((w _).2.1 _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt hwpos)
    · intro hT i hiS
      rw [hΦ_formula i hiS u]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hub : u₀ b = 0
      · by_cases hw0 : (w (a₀.succAbove b)).1 (r₀.succAbove i) = 0
        · rw [hw0, mul_zero]
        · have hwpos : 0 < (w (a₀.succAbove b)).1 (r₀.succAbove i) :=
            lt_of_le_of_ne ((w _).2.1 _) (Ne.symm hw0)
          rw [hT b ⟨hub, i, hiS, hwpos⟩, zero_mul]
      · have hbpos : 0 < p₀.1 (a₀.succAbove b) :=
          lt_of_le_of_ne (p₀.2.1 _) (Ne.symm hub)
        rw [hw_zero_of_pos i hiS (a₀.succAbove b) hbpos, mul_zero]
  · -- Normal direction condition via chain rule
    intro b hb
    obtain ⟨_, i₀, hi₀S, hwpos₀⟩ := hb
    have hg_diff : DifferentiableWithinAt ℝ g (QRange k) v₀ :=
      hcd.differentiableWithinAt (by simp)
    have hΦ_diff : DifferentiableAt ℝ Φ u₀ :=
      (contDiff_affineChartMap w a₀ r₀).differentiable (by simp) u₀
    have hfd_eq : fderivWithin ℝ g' (QRange m) u₀ =
        (fderivWithin ℝ g (QRange k) v₀).comp (fderiv ℝ Φ u₀) := by
      have hΦ_has : HasFDerivWithinAt Φ (fderiv ℝ Φ u₀) (W ∩ QRange m) u₀ :=
        hΦ_diff.hasFDerivAt.hasFDerivWithinAt
      have hg_has : HasFDerivWithinAt g (fderivWithin ℝ g (QRange k) v₀) (QRange k) (Φ u₀) := by
        rw [hΦu₀]; exact hg_diff.hasFDerivWithinAt
      have hcomp := (hg_has.comp u₀ hΦ_has (fun u hu => hW_maps hu.1)).mono_of_mem_nhdsWithin
        (inter_mem hW_nhds self_mem_nhdsWithin)
      exact (hg'_eq_ev.fderivWithin_eq hg'_eq_at).trans
        (hcomp.fderivWithin (uniqueDiffOn_QRange m u₀ hu₀_Q))
    rw [hfd_eq, ContinuousLinearMap.comp_apply,
      fderivWithin_apply_expand (fderivWithin ℝ g (QRange k) v₀)]
    have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ (fderiv ℝ Φ u₀ (EuclideanSpace.single b 1)) i *
          (fderivWithin ℝ g (QRange k) v₀ (EuclideanSpace.single i 1)) j := by
      intro i _
      by_cases hiS : i ∈ S
      · rw [hΦ_deriv_i i hiS b]
        exact mul_nonneg ((w _).2.1 _) (le_of_lt (hS_pos i hiS))
      · rw [fderivWithin_trans_not_mem_zero hv₀_Q hg_diff hS_zero hV_nhds hV_pre hiS, mul_zero]
    have hterm_pos :
        0 < (fderiv ℝ Φ u₀ (EuclideanSpace.single b 1)) i₀ *
          (fderivWithin ℝ g (QRange k) v₀ (EuclideanSpace.single i₀ 1)) j := by
      rw [hΦ_deriv_i i₀ hi₀S b]
      exact mul_pos hwpos₀ (hS_pos i₀ hi₀S)
    exact Finset.sum_pos' hterm_nn ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩

/-- Transfer transversal smoothness at `(p, r)` from atlas chart `e₁` to `e₂` at `σ p`. -/
lemma trans_at_change_chart {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
    {k : ℕ} (σ : C(StdSimplex k, X))
    (p : StdSimplex k) (r : Fin (k + 1)) (hr : 0 < p.1 r)
    {e₁ e₂ : OpenPartialHomeomorph X (EuclideanQuadrant d)}
    (he₁ : e₁ ∈ atlas (EuclideanQuadrant d) X) (he₂ : e₂ ∈ atlas (EuclideanQuadrant d) X)
    (hx₁ : σ p ∈ e₁.source) (hx₂ : σ p ∈ e₂.source)
    (hcd₁ : ContDiffWithinAt ℝ (⊤ : ℕ∞) (chartCoordRep d X e₁ k σ r)
      (QRange k) (simplexToQuadrant k r p.1))
    (htrans₁ : ∀ j : Fin d, (e₁ (σ p)).1 j = 0 →
      ∃ S : Set (Fin k),
        (∀ i ∈ S, simplexToQuadrant k r p.1 i = 0) ∧
        (∃ U ∈ nhdsWithin (simplexToQuadrant k r p.1) (QRange k),
          ∀ u ∈ U, chartCoordRep d X e₁ k σ r u j = 0 ↔ ∀ i ∈ S, u i = 0) ∧
        (∀ i ∈ S, 0 < fderivWithin ℝ (chartCoordRep d X e₁ k σ r) (QRange k)
          (simplexToQuadrant k r p.1) (EuclideanSpace.single i 1) j)) :
    let u₀ := simplexToQuadrant k r p.1
    let g₂ := chartCoordRep d X e₂ k σ r
    ContDiffWithinAt ℝ (⊤ : ℕ∞) g₂ (QRange k) u₀ ∧
    ∀ l : Fin d, (e₂ (σ p)).1 l = 0 →
      ∃ S : Set (Fin k), (∀ i ∈ S, u₀ i = 0) ∧
        (∃ U ∈ nhdsWithin u₀ (QRange k), ∀ u ∈ U, g₂ u l = 0 ↔ ∀ i ∈ S, u i = 0) ∧
        (∀ i ∈ S, 0 < fderivWithin ℝ g₂ (QRange k) u₀ (EuclideanSpace.single i 1) l) := by
  intro u₀ g₂
  let Id := modelWithCornersEuclideanQuadrant d
  let g₁ := chartCoordRep d X e₁ k σ r
  let ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => Id (e₂ (e₁.symm (Id.symm y)))
  let q₁ := (e₁ (σ p)).1
  have hu₀_Q : u₀ ∈ QRange k := simplexToQuadrant_mem_QRange k r p
  have hg₁_u₀ : g₁ u₀ = q₁ := chartCoordRep_at_point e₁ σ r p
  obtain ⟨hψ_cd, hψ_local⟩ := corner_diffeo_local he₁ he₂ hx₁ hx₂
  -- On a neighborhood W of u₀ in QRange k, g₁ u ∈ QRange d and g₂ u = ψ (g₁ u)
  have hW_ev : ∀ᶠ u in nhdsWithin u₀ (QRange k), g₁ u ∈ QRange d ∧ g₂ u = ψ (g₁ u) := by
    filter_upwards [eventually_mem_chart_source e₁ σ hr hx₁] with u ⟨h, hu_src⟩
    refine ⟨?_, ?_⟩
    · rw [show g₁ u = (e₁ (σ ⟨quadrantToSimplex k r u, h⟩)).1 from
        chartCoordRep_apply_of_mem e₁ σ r h]
      exact ⟨e₁ (σ ⟨quadrantToSimplex k r u, h⟩), rfl⟩
    · show chartCoordRep d X e₂ k σ r u = ψ (chartCoordRep d X e₁ k σ r u)
      rw [chartCoordRep_apply_of_mem e₂ σ r h, chartCoordRep_apply_of_mem e₁ σ r h]
      change (e₂ (σ ⟨quadrantToSimplex k r u, h⟩)).1 =
        Id (e₂ (e₁.symm (Id.symm (Id (e₁ (σ ⟨quadrantToSimplex k r u, h⟩))))))
      rw [Id.left_inv, e₁.left_inv hu_src]
      rfl
  let W := {u | g₁ u ∈ QRange d ∧ g₂ u = ψ (g₁ u)}
  have hW_nhds : W ∈ nhdsWithin u₀ (QRange k) := hW_ev
  have hg₂_eq_ev : g₂ =ᶠ[nhdsWithin u₀ (QRange k)] (ψ ∘ g₁) :=
    Filter.eventuallyEq_of_mem hW_nhds (fun u hu => hu.2)
  have hg₂_eq_at : g₂ u₀ = ψ (g₁ u₀) := by
    change chartCoordRep d X e₂ k σ r (simplexToQuadrant k r p.1) = ψ (g₁ u₀)
    rw [chartCoordRep_at_point e₂ σ r p, hg₁_u₀]
    change (e₂ (σ p)).1 = Id (e₂ (e₁.symm (Id.symm (Id (e₁ (σ p))))))
    rw [Id.left_inv, e₁.left_inv hx₁]; rfl
  have hcd_comp : ContDiffWithinAt ℝ (⊤ : ℕ∞) (ψ ∘ g₁) (QRange k) u₀ := by
    have h1 : ContDiffWithinAt ℝ (⊤ : ℕ∞) ψ (QRange d) (g₁ u₀) := by rwa [hg₁_u₀]
    have h2 : ContDiffWithinAt ℝ (⊤ : ℕ∞) g₁ (W ∩ QRange k) u₀ :=
      hcd₁.mono Set.inter_subset_right
    exact (h1.comp u₀ h2 (fun u hu => hu.1.1)).mono_of_mem_nhdsWithin
      (inter_mem hW_nhds self_mem_nhdsWithin)
  have hcd₂ : ContDiffWithinAt ℝ (⊤ : ℕ∞) g₂ (QRange k) u₀ :=
    hcd_comp.congr_of_eventuallyEq hg₂_eq_ev hg₂_eq_at
  refine ⟨hcd₂, ?_⟩
  intro l hl
  obtain ⟨j, hj, hA_pos, hA_other, ⟨V, hV_nhds, hV_pre⟩⟩ := hψ_local l hl
  obtain ⟨S, hS_zero, ⟨U₁, hU₁_nhds, hU₁_pre⟩, hS_pos⟩ := htrans₁ j hj
  refine ⟨S, hS_zero, ?_, ?_⟩
  · -- Preimage condition
    have htend_g₁ : Tendsto g₁ (nhdsWithin u₀ (QRange k)) (nhdsWithin q₁ (QRange d)) := by
      rw [← hg₁_u₀]
      exact tendsto_nhdsWithin_iff.mpr
        ⟨hcd₁.continuousWithinAt, Filter.eventually_of_mem hW_nhds (fun u hu => hu.1)⟩
    refine ⟨W ∩ U₁ ∩ g₁ ⁻¹' V,
      inter_mem (inter_mem hW_nhds hU₁_nhds) (htend_g₁.eventually hV_nhds), ?_⟩
    rintro u ⟨⟨huW, huU₁⟩, huV⟩
    rw [huW.2, hV_pre (g₁ u) huV, hU₁_pre u huU₁]
  · -- Normal direction condition via chain rule
    intro i hi
    have hψ_diff : DifferentiableWithinAt ℝ ψ (QRange d) q₁ :=
      hψ_cd.differentiableWithinAt (by simp)
    have hg₁_diff : DifferentiableWithinAt ℝ g₁ (QRange k) u₀ :=
      hcd₁.differentiableWithinAt (by simp)
    have hfd_eq : fderivWithin ℝ g₂ (QRange k) u₀ =
        (fderivWithin ℝ ψ (QRange d) q₁).comp (fderivWithin ℝ g₁ (QRange k) u₀) := by
      have hg₁_has : HasFDerivWithinAt g₁ (fderivWithin ℝ g₁ (QRange k) u₀) (W ∩ QRange k) u₀ :=
        hg₁_diff.hasFDerivWithinAt.mono Set.inter_subset_right
      have hψ_has : HasFDerivWithinAt ψ (fderivWithin ℝ ψ (QRange d) q₁) (QRange d) (g₁ u₀) := by
        rw [hg₁_u₀]; exact hψ_diff.hasFDerivWithinAt
      have hcomp := (hψ_has.comp u₀ hg₁_has (fun u hu => hu.1.1)).mono_of_mem_nhdsWithin
        (inter_mem hW_nhds self_mem_nhdsWithin)
      exact (hg₂_eq_ev.fderivWithin_eq hg₂_eq_at).trans
        (hcomp.fderivWithin (uniqueDiffOn_QRange k u₀ hu₀_Q))
    rw [hfd_eq, ContinuousLinearMap.comp_apply,
      fderivWithin_apply_expand (fderivWithin ℝ ψ (QRange d) q₁)]
    rw [Finset.sum_eq_single j]
    · exact mul_pos (hS_pos i hi) hA_pos
    · intro j' _ hj'; rw [hA_other j' hj', mul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'

/-- Standard vertex `v_i` of `Δ^k`. -/
noncomputable def stdSimplexVertex {k : ℕ} (i : Fin (k + 1)) : StdSimplex k :=
  ⟨fun r => if r = i then 1 else 0, by
    refine ⟨fun r => ?_, ?_⟩
    · dsimp; split_ifs <;> norm_num
    · simp⟩

lemma affineSimplexMap_id (k : ℕ) :
    affineSimplexMap (stdSimplexVertex (k := k)) = ContinuousMap.id (StdSimplex k) := by
  ext t r
  change (affineSimplexMap (stdSimplexVertex (k := k)) t).1 r = t.1 r
  rw [affineSimplexMap_apply]
  simp [stdSimplexVertex]

lemma exists_pos_coord {k : ℕ} (p : StdSimplex k) : ∃ r : Fin (k + 1), 0 < p.1 r := by
  by_contra h
  push Not at h
  have h0 : ∑ r : Fin (k + 1), p.1 r = 0 :=
    Finset.sum_eq_zero fun r _ => le_antisymm (h r) (p.2.1 r)
  linarith [p.2.2]

/-- **Universal Affine Precomposition Closure**: If `σ : Δ^k → X` is transversally smooth,
then `σ ∘ L : Δ^m → X` is transversally smooth for EVERY affine map `L = affineSimplexMap w`! -/
theorem isTransversallySmooth_comp_affine {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    {m k : ℕ} {σ : C(StdSimplex k, X)} (hσ : IsTransversallySmooth d X σ)
    (w : Fin (m + 1) → StdSimplex k) :
    IsTransversallySmooth d X (σ.comp (affineSimplexMap w)) := by
  intro p₀ a₀ ha₀ e he hsrc
  obtain ⟨r₀, hr₀⟩ := exists_pos_coord (affineSimplexMap w p₀)
  obtain ⟨hcd, htrans⟩ := hσ (affineSimplexMap w p₀) r₀ hr₀ e he hsrc
  exact trans_at_comp_affine_same_chart σ w e p₀ a₀ ha₀ r₀ hr₀ hcd htrans

/-- **Single-chart criterion**: To prove `IsTransversallySmooth d X σ`, it suffices to check
the condition at each `p` for ONE `r` with `0 < p.1 r` and ONE atlas chart `e` containing `σ p`! -/
theorem isTransversallySmooth_of_one_chart {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
    {k : ℕ} {σ : C(StdSimplex k, X)}
    (h : ∀ p : StdSimplex k,
      ∃ (r : Fin (k + 1)), 0 < p.1 r ∧
      ∃ e ∈ atlas (EuclideanQuadrant d) X, σ p ∈ e.source ∧
        let u₀ := simplexToQuadrant k r p.1
        let g := chartCoordRep d X e k σ r
        ContDiffWithinAt ℝ (⊤ : ℕ∞) g (QRange k) u₀ ∧
        ∀ j : Fin d, (e (σ p)).1 j = 0 →
          ∃ S : Set (Fin k), (∀ i ∈ S, u₀ i = 0) ∧
            (∃ U ∈ nhdsWithin u₀ (QRange k), ∀ u ∈ U, g u j = 0 ↔ ∀ i ∈ S, u i = 0) ∧
            (∀ i ∈ S, 0 < fderivWithin ℝ g (QRange k) u₀ (EuclideanSpace.single i 1) j)) :
    IsTransversallySmooth d X σ := by
  intro p r' hr' e' he' hsrc'
  obtain ⟨r₀, hr₀, e₀, he₀, hsrc₀, hcd₀, htrans₀⟩ := h p
  -- First transfer r₀ → r' (same chart e₀) via affineSimplexMap_id
  have hid : σ.comp (affineSimplexMap (stdSimplexVertex (k := k))) = σ := by
    rw [affineSimplexMap_id]; rfl
  have hp_id : affineSimplexMap (stdSimplexVertex (k := k)) p = p := by
    rw [affineSimplexMap_id]; rfl
  have h1 := trans_at_comp_affine_same_chart σ (stdSimplexVertex (k := k)) e₀ p r' hr' r₀
    (by rwa [hp_id]) (by rwa [hp_id]) (by simpa [hp_id] using htrans₀)
  rw [hid, hp_id] at h1
  -- Next transfer e₀ → e' (same simplex chart r')
  exact trans_at_change_chart σ p r' hr' he₀ he' hsrc₀ hsrc' h1.1 h1.2

lemma faceMap_eq_affineSimplexMap (k : ℕ) (i : Fin (k + 2)) :
    faceMap k i = affineSimplexMap (fun a => stdSimplexVertex (i.succAbove a)) := by
  ext t r
  change (stdSimplex.map (Fin.succAbove i) t).1 r =
    (affineSimplexMap (fun a => stdSimplexVertex (i.succAbove a)) t).1 r
  rw [affineSimplexMap_apply,
    show (stdSimplex.map (Fin.succAbove i) t).1 = FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i) t.1
      from rfl,
    FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [stdSimplexVertex]
  by_cases h : i.succAbove a = r
  · simp [h]
  · have h' : r ≠ i.succAbove a := Ne.symm h
    simp [h, h']

/-- **Chart-transport equivalence**: For any chart `e ∈ atlas` on `X` and any simplex `σ : Δ^k → X`
whose range lies in `e.source`, `σ` is transversally smooth in `X` iff `e ∘ σ` is transversally
smooth in `EuclideanQuadrant d`! -/
theorem isTransversallySmooth_iff_chart_comp {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
    {e : OpenPartialHomeomorph X (EuclideanQuadrant d)}
    (he : e ∈ atlas (EuclideanQuadrant d) X)
    {k : ℕ} {σ : C(StdSimplex k, X)} (hsub : Set.range σ ⊆ e.source) :
    let eσ : C(StdSimplex k, EuclideanQuadrant d) :=
      ⟨fun p => e (σ p), e.continuousOn.comp_continuous σ.continuous (fun p => hsub ⟨p, rfl⟩)⟩
    IsTransversallySmooth d X σ ↔ IsTransversallySmooth d (EuclideanQuadrant d) eσ := by
  intro eσ
  constructor
  · intro hσ
    refine isTransversallySmooth_of_one_chart fun p => ?_
    obtain ⟨r, hr⟩ := exists_pos_coord p
    refine ⟨r, hr, OpenPartialHomeomorph.refl (EuclideanQuadrant d),
      by simp [atlas], trivial, ?_⟩
    have hrep : chartCoordRep d (EuclideanQuadrant d)
        (OpenPartialHomeomorph.refl (EuclideanQuadrant d)) k eσ r =
        chartCoordRep d X e k σ r := by
      ext u j
      simp [chartCoordRep, eσ]
    rw [hrep]
    exact hσ p r hr e he (hsub ⟨p, rfl⟩)
  · intro heσ
    refine isTransversallySmooth_of_one_chart fun p => ?_
    obtain ⟨r, hr⟩ := exists_pos_coord p
    refine ⟨r, hr, e, he, hsub ⟨p, rfl⟩, ?_⟩
    have hrep : chartCoordRep d X e k σ r =
        chartCoordRep d (EuclideanQuadrant d)
          (OpenPartialHomeomorph.refl (EuclideanQuadrant d)) k eσ r := by
      ext u j
      simp [chartCoordRep, eσ]
    rw [hrep]
    exact heσ p r hr (OpenPartialHomeomorph.refl (EuclideanQuadrant d))
      (by simp [atlas]) trivial


lemma affineSimplexMap_comp {m k n : ℕ} (w : Fin (k + 1) → StdSimplex n)
    (v : Fin (m + 1) → StdSimplex k) :
    (affineSimplexMap w).comp (affineSimplexMap v) =
      affineSimplexMap (fun a => affineSimplexMap w (v a)) := by
  ext t r
  change (affineSimplexMap w (affineSimplexMap v t)).1 r =
    (affineSimplexMap (fun a => affineSimplexMap w (v a)) t).1 r
  simp only [affineSimplexMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma affineSimplexMap_vertex {m k : ℕ} (w : Fin (m + 1) → StdSimplex k) (a : Fin (m + 1)) :
    affineSimplexMap w (stdSimplexVertex a) = w a := by
  ext r
  change (affineSimplexMap w (stdSimplexVertex a)).1 r = (w a).1 r
  rw [affineSimplexMap_apply]
  simp [stdSimplexVertex]

lemma affineSimplexMap_comp_faceMap {k n : ℕ} (w : Fin (k + 2) → StdSimplex n)
    (i : Fin (k + 2)) :
    (affineSimplexMap w).comp (faceMap k i) = affineSimplexMap (w ∘ i.succAbove) := by
  rw [faceMap_eq_affineSimplexMap, affineSimplexMap_comp]
  congr 1
  ext a r
  simp [affineSimplexMap_vertex]

/-! ### Section 5: Affine Chains, `∂ ∘ ∂ = 0`, Barycentric Subdivision `Sd`, and Homotopy `T` -/

abbrev AffineSimplex (k n : ℕ) : Type := Fin (k + 1) → StdSimplex n
abbrev AffineChain (k n : ℕ) : Type := AffineSimplex k n →₀ ℤ

noncomputable def affBoundary (k n : ℕ) : AffineChain (k + 1) n →+ AffineChain k n :=
  (Finsupp.lsum ℤ fun w : AffineSimplex (k + 1) n =>
    LinearMap.toSpanSingleton ℤ (AffineChain k n)
      (∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (w ∘ i.succAbove) (1 : ℤ))).toAddMonoidHom

lemma affBoundary_single (k n : ℕ) (w : AffineSimplex (k + 1) n) :
    affBoundary k n (Finsupp.single w 1) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (w ∘ i.succAbove) (1 : ℤ) := by
  simp [affBoundary]

lemma singularBoundary_single {k : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex (k + 1), X)) :
    singularBoundary k X (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (σ.comp (faceMap k i)) (1 : ℤ) := by
  simp [singularBoundary]

lemma succAbove_comp_succAbove_of_le {k : ℕ} {i j : Fin (k + 2)} (h : i ≤ j) :
    (j.succ.succAbove ∘ i.succAbove) = (i.castSucc.succAbove ∘ j.succAbove) := by
  ext a
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;>
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.le_def] at * <;>
    omega

lemma finsupp_single_eq_zsmul {α : Type*} (a : α) (z : ℤ) :
    Finsupp.single a z = z • Finsupp.single a (1 : ℤ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma affBoundary_comp_affBoundary (k n : ℕ) (c : AffineChain (k + 2) n) :
    affBoundary k n (affBoundary (k + 1) n c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro w m
  rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul]
  suffices h : affBoundary k n (affBoundary (k + 1) n (Finsupp.single w 1)) = 0 by
    rw [h, smul_zero]
  rw [affBoundary_single, map_sum]
  simp_rw [map_zsmul, affBoundary_single, Finset.smul_sum, smul_smul]
  -- Double sum over (j : Fin (k + 3), i : Fin (k + 2))
  let F : Fin (k + 3) × Fin (k + 2) → AffineChain k n := fun p =>
    ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
      Finsupp.single (w ∘ p.1.succAbove ∘ p.2.succAbove) (1 : ℤ)
  have hsum :
      (∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
        ((-1 : ℤ) ^ (j : ℕ) * (-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.single ((w ∘ j.succAbove) ∘ i.succAbove) (1 : ℤ)) =
      ∑ p : Fin (k + 3) × Fin (k + 2), F p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [F, pow_add, Function.comp_assoc]
  rw [hsum]
  -- Partition Fin (k + 3) × Fin (k + 2) into S₁ = {p.2.castSucc < p.1} and S₂ = complement
  let S₁ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => p.2.castSucc < p.1
  let S₂ : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter fun p => ¬ (p.2.castSucc < p.1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) =>
    p.2.castSucc < p.1)]
  -- Show ∑ p ∈ S₁, F p = - ∑ p ∈ S₂, F p via explicit bijection!
  have hbij : ∑ p ∈ S₁, F p = ∑ p ∈ S₂, (-F p) := by
    refine Finset.sum_bij (fun p hp =>
      (p.2.castSucc, ⟨p.1.1 - 1, by
        have hlt := (Finset.mem_filter.mp hp).2
        simp only [Fin.lt_def, Fin.val_castSucc] at hlt
        omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        Fin.val_castSucc] at hlt ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq
      simp only [Fin.lt_def, Fin.val_castSucc] at h1 h2
      ext
      · omega
      · exact heq.1
    · intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at hle
      refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc, Fin.val_succ]
        omega
      · ext <;> simp [Fin.val_succ]
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [Fin.lt_def, Fin.val_castSucc] at hlt
      let j' : Fin (k + 2) := ⟨p.1.1 - 1, by omega⟩
      have hp1 : p.1 = j'.succ := by ext; simp [j']; omega
      have hle : p.2 ≤ j' := by simp [Fin.le_def, j']; omega
      have hcomp := succAbove_comp_succAbove_of_le hle
      simp only [F, hp1]
      rw [hcomp]
      change ((-1 : ℤ) ^ ((j'.succ : ℕ) + (p.2 : ℕ))) •
          Finsupp.single (w ∘ (p.2.castSucc.succAbove ∘ j'.succAbove)) (1 : ℤ) =
        - (((-1 : ℤ) ^ ((p.2.castSucc : ℕ) + (j' : ℕ))) •
          Finsupp.single (w ∘ (p.2.castSucc.succAbove ∘ j'.succAbove)) (1 : ℤ))
      rw [← neg_smul]
      congr 1
      have hexp : (j'.succ : ℕ) + (p.2 : ℕ) = ((p.2.castSucc : ℕ) + (j' : ℕ)) + 1 := by
        simp [Fin.val_succ]; omega
      rw [hexp, pow_succ]
      ring
  change ∑ p ∈ S₁, F p + ∑ p ∈ S₂, F p = 0
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

/-- Evaluate an affine `k`-chain in `Δ^n` along a singular `n`-simplex `σ : Δ^n → X`. -/
noncomputable def evalAff {k n : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex n, X)) : AffineChain k n →+ SingularChain k X :=
  (Finsupp.lsum ℤ fun w : AffineSimplex k n =>
    LinearMap.toSpanSingleton ℤ (SingularChain k X)
      (Finsupp.single (σ.comp (affineSimplexMap w)) (1 : ℤ))).toAddMonoidHom

lemma evalAff_single {k n : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex n, X)) (w : AffineSimplex k n) :
    evalAff σ (Finsupp.single w 1) = Finsupp.single (σ.comp (affineSimplexMap w)) (1 : ℤ) := by
  simp [evalAff]

lemma singularBoundary_evalAff {k n : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex n, X)) (c : AffineChain (k + 1) n) :
    singularBoundary k X (evalAff σ c) = evalAff σ (affBoundary k n c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro w m
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul]
  congr 1
  rw [evalAff_single, singularBoundary_single, affBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, evalAff_single]
  congr 2
  ext t
  change σ (((affineSimplexMap w).comp (faceMap k i)) t) = σ (affineSimplexMap (w ∘ i.succAbove) t)
  rw [affineSimplexMap_comp_faceMap]

lemma singularBoundary_comp_singularBoundary (k : ℕ) (X : Type*) [TopologicalSpace X]
    (c : SingularChain (k + 2) X) :
    singularBoundary k X (singularBoundary (k + 1) X c) = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro σ m
  rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul]
  have hsingle : Finsupp.single σ (1 : ℤ) =
      evalAff σ (Finsupp.single (stdSimplexVertex (k := k + 2)) (1 : ℤ)) := by
    rw [evalAff_single, affineSimplexMap_id]; rfl
  rw [hsingle, singularBoundary_evalAff, singularBoundary_evalAff,
    affBoundary_comp_affBoundary, map_zero, smul_zero]

/-- Pushforward of affine chains along an affine map `L : Δ^m → Δ^n`. -/
noncomputable def mapAff {k m n : ℕ} (L : AffineSimplex m n) :
    AffineChain k m →+ AffineChain k n :=
  (Finsupp.lsum ℤ fun w : AffineSimplex k m =>
    LinearMap.toSpanSingleton ℤ (AffineChain k n)
      (Finsupp.single (fun a => affineSimplexMap L (w a)) (1 : ℤ))).toAddMonoidHom

lemma mapAff_single {k m n : ℕ} (L : AffineSimplex m n) (w : AffineSimplex k m) :
    mapAff L (Finsupp.single w 1) =
      Finsupp.single (fun a => affineSimplexMap L (w a)) (1 : ℤ) := by
  simp [mapAff]

lemma evalAff_mapAff {k m n : ℕ} {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex n, X)) (L : AffineSimplex m n) (c : AffineChain k m) :
    evalAff σ (mapAff L c) = evalAff (σ.comp (affineSimplexMap L)) c := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro w z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul]
  congr 1
  rw [mapAff_single, evalAff_single, evalAff_single, ← affineSimplexMap_comp]
  rfl

lemma mapAff_affBoundary {k m n : ℕ} (L : AffineSimplex m n) (c : AffineChain (k + 1) m) :
    mapAff L (affBoundary k m c) = affBoundary k n (mapAff L c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro w z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul]
  congr 1
  rw [affBoundary_single, mapAff_single, affBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, mapAff_single]
  rfl

/-- Cone operator prepending apex `b : Δ^n` to every affine `k`-simplex. -/
noncomputable def affCone {k n : ℕ} (b : StdSimplex n) :
    AffineChain k n →+ AffineChain (k + 1) n :=
  (Finsupp.lsum ℤ fun w : AffineSimplex k n =>
    LinearMap.toSpanSingleton ℤ (AffineChain (k + 1) n)
      (Finsupp.single (Fin.cons b w) (1 : ℤ))).toAddMonoidHom

lemma affCone_single {k n : ℕ} (b : StdSimplex n) (w : AffineSimplex k n) :
    affCone b (Finsupp.single w 1) = Finsupp.single (Fin.cons b w) (1 : ℤ) := by
  simp [affCone]

lemma mapAff_affCone {k m n : ℕ} (L : AffineSimplex m n) (b : StdSimplex m)
    (c : AffineChain k m) :
    mapAff L (affCone b c) = affCone (affineSimplexMap L b) (mapAff L c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b' ha hb => by simp [ha, hb]) ?_
  intro w z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul]
  congr 1
  rw [affCone_single, mapAff_single, mapAff_single, affCone_single]
  congr 1
  ext a
  refine Fin.cases ?_ ?_ a <;> simp

lemma affBoundary_affCone_zero {n : ℕ} (b : StdSimplex n) (w : AffineSimplex 0 n) :
    affBoundary 0 n (affCone b (Finsupp.single w 1)) =
      Finsupp.single w (1 : ℤ) - Finsupp.single (fun _ => b) (1 : ℤ) := by
  rw [affCone_single, affBoundary_single, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
  rw [sub_eq_add_neg]
  have h0 : Fin.cons b w ∘ (0 : Fin 2).succAbove = w := by
    funext a; fin_cases a; simp
  have h1 : Fin.cons b w ∘ (1 : Fin 2).succAbove = fun _ => b := by
    funext a; fin_cases a; simp
  rw [h0, h1]

lemma affBoundary_affCone_succ {k n : ℕ} (b : StdSimplex n) (c : AffineChain (k + 1) n) :
    affBoundary (k + 1) n (affCone b c) = c - affCone b (affBoundary k n c) := by
  refine Finsupp.induction_linear c (by simp) (fun x y hx hy => by
    simp only [map_add, hx, hy]; abel) ?_
  intro w z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul, ← smul_sub]
  congr 1
  rw [affCone_single, affBoundary_single, Fin.sum_univ_succ, affBoundary_single, map_sum]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul,
    Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  have h0 : Fin.cons b w ∘ (0 : Fin (k + 3)).succAbove = w := by
    funext a; simp
  rw [h0]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, affCone_single]
  congr 2
  funext a
  refine Fin.cases ?_ ?_ a
  · simp
  · intro x
    simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- Barycenter of an affine `k`-simplex `w : Fin (k + 1) → Δ^n`. -/
noncomputable def affBary {k n : ℕ} (w : AffineSimplex k n) : StdSimplex n :=
  ⟨fun r => ((k + 1 : ℝ)⁻¹) * ∑ a : Fin (k + 1), (w a).1 r, by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨fun r => mul_nonneg (inv_nonneg.mpr (le_of_lt hk))
      (Finset.sum_nonneg fun a _ => (w a).2.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [(w _).2.2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (ne_of_gt hk)⟩

@[simp]
lemma affBary_apply {k n : ℕ} (w : AffineSimplex k n) (r : Fin (n + 1)) :
    (affBary w).1 r = ((k + 1 : ℝ)⁻¹) * ∑ a : Fin (k + 1), (w a).1 r := rfl

lemma affineSimplexMap_affBary {k m n : ℕ} (L : AffineSimplex m n) (w : AffineSimplex k m) :
    affineSimplexMap L (affBary w) = affBary (fun a => affineSimplexMap L (w a)) := by
  ext r
  change (affineSimplexMap L (affBary w)).1 r = (affBary (fun a => affineSimplexMap L (w a))).1 r
  simp only [affineSimplexMap_apply, affBary_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Inductive affine barycentric subdivision `sdAff k n : AffineChain k n →+ AffineChain k n`. -/
noncomputable def sdAff : ∀ (k n : ℕ), AffineChain k n →+ AffineChain k n
  | 0, _ => AddMonoidHom.id _
  | k + 1, n =>
    (Finsupp.lsum ℤ fun w : AffineSimplex (k + 1) n =>
      LinearMap.toSpanSingleton ℤ (AffineChain (k + 1) n)
        (affCone (affBary w) (sdAff k n (affBoundary k n (Finsupp.single w 1))))).toAddMonoidHom

lemma sdAff_zero (n : ℕ) (c : AffineChain 0 n) : sdAff 0 n c = c := rfl

lemma sdAff_succ_single (k n : ℕ) (w : AffineSimplex (k + 1) n) :
    sdAff (k + 1) n (Finsupp.single w 1) =
      affCone (affBary w) (sdAff k n (affBoundary k n (Finsupp.single w 1))) := by
  simp [sdAff]

lemma affBoundary_sdAff : ∀ (k n : ℕ) (c : AffineChain (k + 1) n),
    affBoundary k n (sdAff (k + 1) n c) = sdAff k n (affBoundary k n c)
  | 0, n, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul]
    congr 1
    rw [sdAff_succ_single, sdAff_zero, affBoundary_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, map_add,
      map_neg, affBoundary_affCone_zero]
    abel
  | k + 1, n, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul]
    congr 1
    rw [sdAff_succ_single, affBoundary_affCone_succ, affBoundary_sdAff k n,
      affBoundary_comp_affBoundary, map_zero, map_zero, sub_zero]

lemma mapAff_sdAff : ∀ (k m n : ℕ) (L : AffineSimplex m n) (c : AffineChain k m),
    mapAff L (sdAff k m c) = sdAff k n (mapAff L c)
  | 0, _, _, _, _ => rfl
  | k + 1, m, n, L, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul]
    congr 1
    rw [sdAff_succ_single, mapAff_single, sdAff_succ_single, mapAff_affCone,
      affineSimplexMap_affBary, mapAff_sdAff k m n L, mapAff_affBoundary, mapAff_single]

/-- Inductive affine subdivision homotopy `hAff k n : AffineChain k n →+ AffineChain (k + 1) n`. -/
noncomputable def hAff : ∀ (k n : ℕ), AffineChain k n →+ AffineChain (k + 1) n
  | 0, _ => 0
  | k + 1, n =>
    (Finsupp.lsum ℤ fun w : AffineSimplex (k + 1) n =>
      LinearMap.toSpanSingleton ℤ (AffineChain (k + 2) n)
        (affCone (affBary w)
          (sdAff (k + 1) n (Finsupp.single w 1) - Finsupp.single w 1 -
            hAff k n (affBoundary k n (Finsupp.single w 1))))).toAddMonoidHom

lemma hAff_zero (n : ℕ) (c : AffineChain 0 n) : hAff 0 n c = 0 := rfl

lemma hAff_succ_single (k n : ℕ) (w : AffineSimplex (k + 1) n) :
    hAff (k + 1) n (Finsupp.single w 1) =
      affCone (affBary w)
        (sdAff (k + 1) n (Finsupp.single w 1) - Finsupp.single w 1 -
          hAff k n (affBoundary k n (Finsupp.single w 1))) := by
  simp [hAff]

lemma affBoundary_hAff_succ : ∀ (k n : ℕ) (c : AffineChain (k + 1) n),
    affBoundary (k + 1) n (hAff (k + 1) n c) + hAff k n (affBoundary k n c) =
      sdAff (k + 1) n c - c
  | 0, n, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by
      simp only [map_add] at ha hb ⊢
      have := congrArg₂ (· + ·) ha hb; convert this using 1 <;> abel) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul, ← smul_add, ← smul_sub]
    congr 1
    rw [hAff_succ_single, hAff_zero, sub_zero, add_zero, affBoundary_affCone_succ,
      map_sub, affBoundary_sdAff 0 n, sdAff_zero, sub_self, map_zero, sub_zero]
  | k + 1, n, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by
      simp only [map_add] at ha hb ⊢
      have := congrArg₂ (· + ·) ha hb; convert this using 1 <;> abel) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul, ← smul_add, ← smul_sub]
    congr 1
    rw [hAff_succ_single, affBoundary_affCone_succ]
    have hinner :
        affBoundary (k + 1) n (sdAff (k + 2) n (Finsupp.single w 1) - Finsupp.single w 1 -
          hAff (k + 1) n (affBoundary (k + 1) n (Finsupp.single w 1))) = 0 := by
      simp only [map_sub, affBoundary_sdAff (k + 1) n]
      have hih := affBoundary_hAff_succ k n (affBoundary (k + 1) n (Finsupp.single w 1))
      rw [affBoundary_comp_affBoundary, map_zero, add_zero] at hih
      rw [hih, sub_self]
    rw [hinner, map_zero, sub_zero, sub_add_cancel]

lemma mapAff_hAff : ∀ (k m n : ℕ) (L : AffineSimplex m n) (c : AffineChain k m),
    mapAff L (hAff k m c) = hAff k n (mapAff L c)
  | 0, _, _, _, _ => by simp [hAff_zero]
  | k + 1, m, n, L, c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul]
    congr 1
    rw [hAff_succ_single, mapAff_single, hAff_succ_single, mapAff_affCone,
      affineSimplexMap_affBary]
    congr 1
    simp only [map_sub, mapAff_sdAff, mapAff_single, mapAff_hAff k m n L, mapAff_affBoundary]

/-! ### Section 6: Singular Subdivision `sdChain`, Homotopy `sdHomotopy`, and Iterates -/

noncomputable def sdChain (k : ℕ) (X : Type*) [TopologicalSpace X] :
    SingularChain k X →+ SingularChain k X :=
  (Finsupp.lsum ℤ fun σ : C(StdSimplex k, X) =>
    LinearMap.toSpanSingleton ℤ (SingularChain k X)
      (evalAff σ (sdAff k k (Finsupp.single stdSimplexVertex 1)))).toAddMonoidHom

noncomputable def sdHomotopy (k : ℕ) (X : Type*) [TopologicalSpace X] :
    SingularChain k X →+ SingularChain (k + 1) X :=
  (Finsupp.lsum ℤ fun σ : C(StdSimplex k, X) =>
    LinearMap.toSpanSingleton ℤ (SingularChain (k + 1) X)
      (evalAff σ (hAff k k (Finsupp.single stdSimplexVertex 1)))).toAddMonoidHom

lemma sdChain_single {k : ℕ} {X : Type*} [TopologicalSpace X] (σ : C(StdSimplex k, X)) :
    sdChain k X (Finsupp.single σ 1) =
      evalAff σ (sdAff k k (Finsupp.single stdSimplexVertex 1)) := by
  simp [sdChain]

lemma sdHomotopy_single {k : ℕ} {X : Type*} [TopologicalSpace X] (σ : C(StdSimplex k, X)) :
    sdHomotopy k X (Finsupp.single σ 1) =
      evalAff σ (hAff k k (Finsupp.single stdSimplexVertex 1)) := by
  simp [sdHomotopy]

lemma sdChain_zero (X : Type*) [TopologicalSpace X] (c : SingularChain 0 X) :
    sdChain 0 X c = c := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul, map_zsmul]
  congr 1
  rw [sdChain_single, sdAff_zero, evalAff_single, affineSimplexMap_id]; rfl

lemma sdHomotopy_zero (X : Type*) [TopologicalSpace X] (c : SingularChain 0 X) :
    sdHomotopy 0 X c = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul, map_zsmul]
  rw [sdHomotopy_single, hAff_zero, map_zero, smul_zero]

lemma singularBoundary_sdChain (k : ℕ) (X : Type*) [TopologicalSpace X]
    (c : SingularChain (k + 1) X) :
    singularBoundary k X (sdChain (k + 1) X c) = sdChain k X (singularBoundary k X c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul]
  congr 1
  rw [sdChain_single, singularBoundary_evalAff, affBoundary_sdAff, affBoundary_single,
    singularBoundary_single, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, sdChain_single]
  congr 1
  let L : AffineSimplex k (k + 1) := stdSimplexVertex ∘ i.succAbove
  have hsingle : Finsupp.single L (1 : ℤ) = mapAff L (Finsupp.single stdSimplexVertex 1) := by
    rw [mapAff_single]
    congr 1; funext a; exact (affineSimplexMap_vertex L a).symm
  rw [hsingle, ← mapAff_sdAff, evalAff_mapAff]
  have hface : affineSimplexMap L = faceMap k i := (faceMap_eq_affineSimplexMap k i).symm
  rw [hface]

lemma singularBoundary_sdHomotopy_succ (k : ℕ) (X : Type*) [TopologicalSpace X]
    (c : SingularChain (k + 1) X) :
    singularBoundary (k + 1) X (sdHomotopy (k + 1) X c) +
      sdHomotopy k X (singularBoundary k X c) = sdChain (k + 1) X c - c := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by
    simp only [map_add] at ha hb ⊢
    have := congrArg₂ (· + ·) ha hb; convert this using 1 <;> abel) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul, ← smul_add, ← smul_sub]
  congr 1
  rw [sdHomotopy_single, singularBoundary_evalAff, singularBoundary_single, map_sum,
    sdChain_single]
  have hterm :
      (∑ i : Fin (k + 2), sdHomotopy k X (((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (σ.comp (faceMap k i)) 1)) =
      evalAff σ (hAff k (k + 1) (affBoundary k (k + 1) (Finsupp.single stdSimplexVertex 1))) := by
    rw [affBoundary_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, sdHomotopy_single]
    congr 1
    let L : AffineSimplex k (k + 1) := stdSimplexVertex ∘ i.succAbove
    have hsingle : Finsupp.single L (1 : ℤ) = mapAff L (Finsupp.single stdSimplexVertex 1) := by
      rw [mapAff_single]
      congr 1; funext a; exact (affineSimplexMap_vertex L a).symm
    rw [hsingle, ← mapAff_hAff, evalAff_mapAff]
    have hface : affineSimplexMap L = faceMap k i := (faceMap_eq_affineSimplexMap k i).symm
    rw [hface]
  rw [hterm, ← map_add, affBoundary_hAff_succ, map_sub, evalAff_single, affineSimplexMap_id]
  rfl

/-- `r`-fold iterated subdivision `Sd^r`. -/
noncomputable def sdIter (r k : ℕ) (X : Type*) [TopologicalSpace X] :
    SingularChain k X →+ SingularChain k X :=
  match r with
  | 0 => AddMonoidHom.id _
  | r' + 1 => (sdChain k X).comp (sdIter r' k X)

/-- Chain homotopy `T^{(r)} = ∑_{j < r} T ∘ Sd^j` between `id` and `Sd^r`. -/
noncomputable def sdIterHomotopy (r k : ℕ) (X : Type*) [TopologicalSpace X] :
    SingularChain k X →+ SingularChain (k + 1) X :=
  match r with
  | 0 => 0
  | r' + 1 => sdIterHomotopy r' k X + (sdHomotopy k X).comp (sdIter r' k X)

lemma singularBoundary_sdIter (r k : ℕ) (X : Type*) [TopologicalSpace X]
    (c : SingularChain (k + 1) X) :
    singularBoundary k X (sdIter r (k + 1) X c) = sdIter r k X (singularBoundary k X c) := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    simp only [sdIter, AddMonoidHom.comp_apply, singularBoundary_sdChain, ih]

lemma sdIter_zero_deg (r : ℕ) (X : Type*) [TopologicalSpace X] (c : SingularChain 0 X) :
    sdIter r 0 X c = c := by
  induction r with
  | zero => rfl
  | succ r' ih => simp only [sdIter, AddMonoidHom.comp_apply, sdChain_zero, ih]

lemma sdIterHomotopy_zero_deg (r : ℕ) (X : Type*) [TopologicalSpace X] (c : SingularChain 0 X) :
    sdIterHomotopy r 0 X c = 0 := by
  induction r with
  | zero => rfl
  | succ r' ih => simp [sdIterHomotopy, ih, sdHomotopy_zero]

lemma singularBoundary_sdIterHomotopy_succ (r k : ℕ) (X : Type*) [TopologicalSpace X]
    (c : SingularChain (k + 1) X) :
    singularBoundary (k + 1) X (sdIterHomotopy r (k + 1) X c) +
      sdIterHomotopy r k X (singularBoundary k X c) = sdIter r (k + 1) X c - c := by
  induction r with
  | zero => simp [sdIterHomotopy, sdIter]
  | succ r' ih =>
    simp only [sdIterHomotopy, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add,
      sdIter, ← singularBoundary_sdIter r' k X c]
    have hstep := singularBoundary_sdHomotopy_succ k X (sdIter r' (k + 1) X c)
    calc
      singularBoundary (k + 1) X (sdIterHomotopy r' (k + 1) X c) +
          singularBoundary (k + 1) X (sdHomotopy (k + 1) X (sdIter r' (k + 1) X c)) +
          (sdIterHomotopy r' k X (singularBoundary k X c) +
            sdHomotopy k X (singularBoundary k X (sdIter r' (k + 1) X c)))
          = (singularBoundary (k + 1) X (sdIterHomotopy r' (k + 1) X c) +
              sdIterHomotopy r' k X (singularBoundary k X c)) +
            (singularBoundary (k + 1) X (sdHomotopy (k + 1) X (sdIter r' (k + 1) X c)) +
              sdHomotopy k X (singularBoundary k X (sdIter r' (k + 1) X c))) := by abel
      _ = (sdIter r' (k + 1) X c - c) +
          (sdChain (k + 1) X (sdIter r' (k + 1) X c) - sdIter r' (k + 1) X c) := by
            rw [ih, hstep]
      _ = sdChain (k + 1) X (sdIter r' (k + 1) X c) - c := by abel

/-! ### Section 7: Diameter Shrinking Bound & Small Chains Theorem -/

lemma dist_stdSimplex_le_iff {n : ℕ} {x y : StdSimplex n} {R : ℝ} (hR : 0 ≤ R) :
    dist x y ≤ R ↔ ∀ r : Fin (n + 1), |x.1 r - y.1 r| ≤ R := by
  change dist x.1 y.1 ≤ R ↔ _
  rw [dist_pi_le_iff hR]
  simp [Real.dist_eq]

lemma dist_affineSimplexMap_le {m n : ℕ} {w : AffineSimplex m n} {z : StdSimplex n} {R : ℝ}
    (hR : 0 ≤ R) (hw : ∀ a : Fin (m + 1), dist z (w a) ≤ R) (t : StdSimplex m) :
    dist z (affineSimplexMap w t) ≤ R := by
  rw [dist_stdSimplex_le_iff hR]
  intro r
  have hdiff : z.1 r - (affineSimplexMap w t).1 r =
      ∑ a : Fin (m + 1), t.1 a * (z.1 r - (w a).1 r) := by
    simp only [affineSimplexMap_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t.2.2,
      one_mul]
  rw [hdiff]
  calc
    |∑ a : Fin (m + 1), t.1 a * (z.1 r - (w a).1 r)|
        ≤ ∑ a : Fin (m + 1), |t.1 a * (z.1 r - (w a).1 r)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin (m + 1), t.1 a * |z.1 r - (w a).1 r| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 a)]
    _ ≤ ∑ a : Fin (m + 1), t.1 a * R := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left ((dist_stdSimplex_le_iff hR).mp (hw a) r) (t.2.1 a)
    _ = R := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma dist_affBary_le {k n : ℕ} {w : AffineSimplex k n} {z : StdSimplex n} {R : ℝ}
    (hR : 0 ≤ R) (hw : ∀ a : Fin (k + 1), dist z (w a) ≤ R) :
    dist z (affBary w) ≤ R := by
  rw [dist_stdSimplex_le_iff hR]
  intro r
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hdiff : z.1 r - (affBary w).1 r =
      ((k + 1 : ℝ)⁻¹) * ∑ a : Fin (k + 1), (z.1 r - (w a).1 r) := by
    rw [affBary_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (ne_of_gt hk), one_mul]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hk))]
  calc
    (k + 1 : ℝ)⁻¹ * |∑ a : Fin (k + 1), (z.1 r - (w a).1 r)|
        ≤ (k + 1 : ℝ)⁻¹ * ∑ a : Fin (k + 1), |z.1 r - (w a).1 r| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hk))
    _ ≤ (k + 1 : ℝ)⁻¹ * ∑ _a : Fin (k + 1), R :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => (dist_stdSimplex_le_iff hR).mp (hw a) r)
            (inv_nonneg.mpr (le_of_lt hk))
    _ = R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hk), one_mul]

lemma dist_affBary_vertex_le {k n : ℕ} {w : AffineSimplex k n} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ D) (c : Fin (k + 1)) :
    dist (affBary w) (w c) ≤ ((k : ℝ) / (k + 1 : ℝ)) * D := by
  have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hR : 0 ≤ ((k : ℝ) / (k + 1 : ℝ)) * D := by positivity
  rw [dist_stdSimplex_le_iff hR]
  intro r
  have hdiff : (affBary w).1 r - (w c).1 r =
      ((k + 1 : ℝ)⁻¹) * ∑ a ∈ Finset.univ.erase c, ((w a).1 r - (w c).1 r) := by
    have hsplit : ∑ a ∈ Finset.univ.erase c, ((w a).1 r - (w c).1 r) =
        ∑ a : Fin (k + 1), ((w a).1 r - (w c).1 r) := by
      have := Finset.add_sum_erase Finset.univ (fun a : Fin (k + 1) => (w a).1 r - (w c).1 r)
        (Finset.mem_univ c)
      simpa using this
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (ne_of_gt hk), one_mul, affBary_apply]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hk))]
  calc
    (k + 1 : ℝ)⁻¹ * |∑ a ∈ Finset.univ.erase c, ((w a).1 r - (w c).1 r)|
        ≤ (k + 1 : ℝ)⁻¹ * ∑ a ∈ Finset.univ.erase c, |(w a).1 r - (w c).1 r| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hk))
    _ ≤ (k + 1 : ℝ)⁻¹ * ∑ _a ∈ Finset.univ.erase c, D :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => (dist_stdSimplex_le_iff hD).mp (hw a c) r)
            (inv_nonneg.mpr (le_of_lt hk))
    _ = ((k : ℝ) / (k + 1 : ℝ)) * D := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          ring

lemma support_affCone_subset {k n : ℕ} (b : StdSimplex n) (c : AffineChain k n)
    {v : AffineSimplex (k + 1) n} (hv : v ∈ (affCone b c).support) :
    ∃ u ∈ c.support, v = Fin.cons b u := by
  classical
  have hc : affCone b c = ∑ u ∈ c.support, c u • Finsupp.single (Fin.cons b u) (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [finsupp_single_eq_zsmul, map_zsmul, affCone_single]
  rw [hc] at hv
  have hsub := Finsupp.support_finsetSum hv
  obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hsub
  have hv1 := Finsupp.support_smul hvu
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hv1
  exact ⟨u, hu, hv1⟩

lemma support_affBoundary_subset {k n : ℕ} (w : AffineSimplex (k + 1) n)
    {v : AffineSimplex k n} (hv : v ∈ (affBoundary k n (Finsupp.single w 1)).support) :
    ∃ i : Fin (k + 2), v = w ∘ i.succAbove := by
  rw [affBoundary_single] at hv
  obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
  have hv1 := Finsupp.support_smul hvi
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hv1
  exact ⟨i, hv1⟩

lemma support_sdAff_bound : ∀ (k n : ℕ) (w : AffineSimplex k n)
    {v : AffineSimplex k n}, v ∈ (sdAff k n (Finsupp.single w 1)).support →
    (∀ (z : StdSimplex n) (R : ℝ), 0 ≤ R → (∀ a, dist z (w a) ≤ R) → ∀ b, dist z (v b) ≤ R) ∧
    (∀ (D : ℝ), 0 ≤ D → (∀ a b, dist (w a) (w b) ≤ D) →
      ∀ a b, dist (v a) (v b) ≤ ((k : ℝ) / (k + 1 : ℝ)) * D)
  | 0, n, w, v, hv => by
    rw [sdAff_zero, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hv
    subst hv
    refine ⟨fun z R _ hw b => hw b, fun D _ _ a b => ?_⟩
    have hab : a = b := by fin_cases a; fin_cases b; rfl
    subst hab
    simp
  | k + 1, n, w, v, hv => by
    rw [sdAff_succ_single] at hv
    obtain ⟨u, hu_supp, rfl⟩ := support_affCone_subset _ _ hv
    -- u lies in support of sdAff k n of some face w ∘ i.succAbove
    have hu_face : ∃ i : Fin (k + 2),
        u ∈ (sdAff k n (Finsupp.single (w ∘ i.succAbove) 1)).support := by
      rw [affBoundary_single, map_sum] at hu_supp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu_supp)
      rw [map_zsmul] at hi
      exact ⟨i, Finsupp.support_smul hi⟩
    obtain ⟨i, hi_supp⟩ := hu_face
    obtain ⟨hih_hull, hih_diam⟩ := support_sdAff_bound k n (w ∘ i.succAbove) hi_supp
    refine ⟨?_, ?_⟩
    · intro z R hR hw b
      refine Fin.cases ?_ ?_ b
      · simpa using dist_affBary_le hR hw
      · intro b'
        simpa using hih_hull z R hR (fun a => hw (i.succAbove a)) b'
    · intro D hD hw a b
      have hratio : ((k : ℝ) / (k + 1 : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) := by
        have h1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((k + 1 : ℕ) + 1 : ℝ) := by positivity
        rw [div_le_div_iff₀ h1 h2]
        push_cast
        nlinarith
      refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
      · simp; positivity
      · intro b'
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hR : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) * D := by positivity
        exact hih_hull (affBary w) _ hR
          (fun c => dist_affBary_vertex_le hD hw (i.succAbove c)) b'
      · intro a'
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        have hR : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) * D := by positivity
        exact hih_hull (affBary w) _ hR
          (fun c => dist_affBary_vertex_le hD hw (i.succAbove c)) a'
      · intro b' a'
        simp only [Fin.cons_succ]
        calc
          dist (u a') (u b') ≤ ((k : ℝ) / (k + 1 : ℝ)) * D :=
            hih_diam D hD (fun x y => hw (i.succAbove x) (i.succAbove y)) a' b'
          _ ≤ (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) * D :=
            mul_le_mul_of_nonneg_right hratio hD

lemma support_sdAff_iter_diam (r k n : ℕ) (w : AffineSimplex k n) {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ a b, dist (w a) (w b) ≤ D) :
    ∀ v ∈ ((sdAff k n)^[r] (Finsupp.single w 1)).support,
      ∀ a b, dist (v a) (v b) ≤ (((k : ℝ) / (k + 1 : ℝ)) ^ r) * D := by
  induction r with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at hv
    subst hv
    simpa using hw
  | succ r' ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    let c := (sdAff k n)^[r'] (Finsupp.single w 1)
    have hc : sdAff k n c = ∑ u ∈ c.support, c u • sdAff k n (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [finsupp_single_eq_zsmul, map_zsmul]
    rw [hc] at hv
    obtain ⟨u, hu_supp, huv⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    have hv_u := Finsupp.support_smul huv
    have hu_diam := ih u hu_supp
    have hD' : 0 ≤ (((k : ℝ) / (k + 1 : ℝ)) ^ r') * D := by positivity
    have hstep := (support_sdAff_bound k n u hv_u).2 _ hD' hu_diam
    intro a b
    calc
      dist (v a) (v b) ≤ ((k : ℝ) / (k + 1 : ℝ)) * ((((k : ℝ) / (k + 1 : ℝ)) ^ r') * D) :=
        hstep a b
      _ = (((k : ℝ) / (k + 1 : ℝ)) ^ (r' + 1)) * D := by rw [pow_succ']; ring

lemma sdIter_single_eq_evalAff (r k : ℕ) {X : Type*} [TopologicalSpace X]
    (σ : C(StdSimplex k, X)) :
    sdIter r k X (Finsupp.single σ 1) =
      evalAff σ ((sdAff k k)^[r] (Finsupp.single stdSimplexVertex 1)) := by
  induction r with
  | zero =>
    simp only [sdIter, AddMonoidHom.id_apply, Function.iterate_zero, id_eq, evalAff_single,
      affineSimplexMap_id]
    rfl
  | succ r' ih =>
    simp only [sdIter, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']
    let c := (sdAff k k)^[r'] (Finsupp.single stdSimplexVertex 1)
    change sdChain k X (evalAff σ c) = evalAff σ (sdAff k k c)
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
    intro w z
    rw [finsupp_single_eq_zsmul]
    simp only [map_zsmul]
    congr 1
    rw [evalAff_single, sdChain_single]
    have hw : Finsupp.single w (1 : ℤ) = mapAff w (Finsupp.single stdSimplexVertex 1) := by
      rw [mapAff_single]
      congr 1; funext a; exact (affineSimplexMap_vertex w a).symm
    rw [hw, ← mapAff_sdAff, evalAff_mapAff]

/-! ### Section 8: Polymorphic `SimplexFamily`, Subcomplexes, Mayer–Vietoris & Small Chains -/

structure SimplexFamily (X : Type*) [TopologicalSpace X] where
  mem : ∀ {k : ℕ}, C(StdSimplex k, X) → Prop
  comp_affine : ∀ {m k : ℕ} {σ : C(StdSimplex k, X)} (w : Fin (m + 1) → StdSimplex k),
    mem σ → mem (σ.comp (affineSimplexMap w))

def SimplexFamily.restrict {X : Type*} [TopologicalSpace X]
    (F : SimplexFamily X) (U : Set X) : SimplexFamily X where
  mem σ := F.mem σ ∧ Set.range σ ⊆ U
  comp_affine w h := ⟨F.comp_affine w h.1, by
    rintro _ ⟨t, rfl⟩
    exact h.2 ⟨affineSimplexMap w t, rfl⟩⟩

def familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X) (k : ℕ) :
    AddSubgroup (SingularChain k X) where
  carrier := {c | ∀ σ ∈ c.support, F.mem σ}
  zero_mem' := by simp
  add_mem' {a b} ha hb σ hσ := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
    · exact ha σ h
    · exact hb σ h
  neg_mem' {a} ha σ hσ := ha σ (by rwa [Finsupp.support_neg] at hσ)

lemma mem_familySubgroup_iff {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k : ℕ} {c : SingularChain k X} :
    c ∈ familySubgroup F k ↔ ∀ σ ∈ c.support, F.mem σ := Iff.rfl

lemma single_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k : ℕ} {σ : C(StdSimplex k, X)} (h : F.mem σ) (z : ℤ) :
    Finsupp.single σ z ∈ familySubgroup F k := by
  intro τ hτ
  have := Finsupp.support_single_subset hτ
  rw [Finset.mem_singleton] at this
  rwa [this]

lemma evalAff_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k n : ℕ} {σ : C(StdSimplex n, X)} (hσ : F.mem σ) (c : AffineChain k n) :
    evalAff σ c ∈ familySubgroup F k := by
  refine Finsupp.induction_linear c (by rw [map_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
  intro w z
  rw [finsupp_single_eq_zsmul, map_zsmul, evalAff_single]
  exact zsmul_mem (single_mem_familySubgroup F (F.comp_affine w hσ) 1) z

lemma singularBoundary_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k : ℕ} {c : SingularChain (k + 1) X} (hc : c ∈ familySubgroup F (k + 1)) :
    singularBoundary k X c ∈ familySubgroup F k := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul, singularBoundary_single]
  refine zsmul_mem (AddSubgroup.sum_mem _ fun i _ => ?_) (c σ)
  rw [faceMap_eq_affineSimplexMap]
  exact zsmul_mem (single_mem_familySubgroup F (F.comp_affine _ (hc σ hσ)) 1) _

lemma sdChain_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k : ℕ} {c : SingularChain k X} (hc : c ∈ familySubgroup F k) :
    sdChain k X c ∈ familySubgroup F k := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul, sdChain_single]
  exact zsmul_mem (evalAff_mem_familySubgroup F (hc σ hσ) _) _

lemma sdHomotopy_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    {k : ℕ} {c : SingularChain k X} (hc : c ∈ familySubgroup F k) :
    sdHomotopy k X c ∈ familySubgroup F (k + 1) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul, sdHomotopy_single]
  exact zsmul_mem (evalAff_mem_familySubgroup F (hc σ hσ) _) _

lemma sdIter_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    (r : ℕ) {k : ℕ} {c : SingularChain k X} (hc : c ∈ familySubgroup F k) :
    sdIter r k X c ∈ familySubgroup F k := by
  induction r with
  | zero => exact hc
  | succ r' ih => exact sdChain_mem_familySubgroup F ih

lemma sdIterHomotopy_mem_familySubgroup {X : Type*} [TopologicalSpace X] (F : SimplexFamily X)
    (r : ℕ) {k : ℕ} {c : SingularChain k X} (hc : c ∈ familySubgroup F k) :
    sdIterHomotopy r k X c ∈ familySubgroup F (k + 1) := by
  induction r with
  | zero => exact zero_mem _
  | succ r' ih =>
    exact add_mem ih (sdHomotopy_mem_familySubgroup F (sdIter_mem_familySubgroup F r' hc))

/-- Quasi-isomorphism predicate between two chain subcomplexes `A ≤ B` of `SingularChain * X`. -/
def IsQuasiIso {X : Type*} [TopologicalSpace X]
    (A B : ∀ k : ℕ, AddSubgroup (SingularChain k X)) : Prop :=
  (∀ k, A k ≤ B k) ∧
  (∀ k, ∀ z ∈ B k ⊓ singularCycles k X,
    ∃ w ∈ A k ⊓ singularCycles k X, ∃ b ∈ B (k + 1), z - w = singularBoundary k X b) ∧
  (∀ k, ∀ w ∈ A k ⊓ singularCycles k X, ∀ b ∈ B (k + 1),
    w = singularBoundary k X b → ∃ a ∈ A (k + 1), w = singularBoundary k X a)

lemma isQuasiIso_trans {X : Type*} [TopologicalSpace X]
    {A B C : ∀ k : ℕ, AddSubgroup (SingularChain k X)}
    (hAB : IsQuasiIso A B) (hBC : IsQuasiIso B C) :
    IsQuasiIso A C := by
  refine ⟨fun k => le_trans (hAB.1 k) (hBC.1 k), ?_, ?_⟩
  · intro k z hz
    obtain ⟨y, hy, c₁, hc₁, hzy⟩ := hBC.2.1 k z hz
    obtain ⟨w, hw, b₁, hb₁, hyw⟩ := hAB.2.1 k y hy
    refine ⟨w, hw, c₁ + b₁, add_mem hc₁ (hBC.1 (k + 1) hb₁), ?_⟩
    rw [map_add, ← hzy, ← hyw]; abel
  · intro k w hw c hc hwc
    have hwB : w ∈ B k ⊓ singularCycles k X := ⟨hAB.1 k hw.1, hw.2⟩
    obtain ⟨b, hb, hwb⟩ := hBC.2.2 k w hwB c hc hwc
    exact hAB.2.2 k w hw b hb hwb

/-- 2-out-of-3 right cancellation for `IsQuasiIso` (used to transfer from `U ⊔ V` to `U ∪ V`!). -/
lemma isQuasiIso_of_comp_left {X : Type*} [TopologicalSpace X]
    {A₀ A B₀ B : ∀ k : ℕ, AddSubgroup (SingularChain k X)}
    (hA₀A : IsQuasiIso A₀ A) (hB₀B : IsQuasiIso B₀ B) (hA₀B₀ : IsQuasiIso A₀ B₀)
    (hAB : ∀ k, A k ≤ B k) :
    IsQuasiIso A B := by
  refine ⟨hAB, ?_, ?_⟩
  · intro k z hz
    obtain ⟨y, hy, b₁, hb₁, hzy⟩ := hB₀B.2.1 k z hz
    obtain ⟨w, hw, b₂, hb₂, hyw⟩ := hA₀B₀.2.1 k y hy
    refine ⟨w, ⟨hA₀A.1 k hw.1, hw.2⟩, b₁ + b₂, add_mem hb₁ (hB₀B.1 (k + 1) hb₂), ?_⟩
    rw [map_add, ← hzy, ← hyw]; abel
  · intro k w hw b hb hwb
    obtain ⟨w₀, hw₀, a₁, ha₁, hww₀⟩ := hA₀A.2.1 k w hw
    have hw₀_bd : w₀ = singularBoundary k X (b - a₁) := by
      rw [map_sub, ← hwb, ← hww₀]; abel
    have hba₁ : b - a₁ ∈ B (k + 1) := sub_mem hb (hAB (k + 1) ha₁)
    have hw₀B₀ : w₀ ∈ B₀ k ⊓ singularCycles k X := ⟨hA₀B₀.1 k hw₀.1, hw₀.2⟩
    obtain ⟨b₀, hb₀, hw₀b₀⟩ := hB₀B.2.2 k w₀ hw₀B₀ (b - a₁) hba₁ hw₀_bd
    obtain ⟨a₀, ha₀, hw₀a₀⟩ := hA₀B₀.2.2 k w₀ hw₀ b₀ hb₀ hw₀b₀
    refine ⟨a₁ + a₀, add_mem ha₁ (hA₀A.1 (k + 1) ha₀), ?_⟩
    rw [map_add, ← hww₀, ← hw₀a₀]; abel

lemma singularBoundary_mem_singularCycles {X : Type*} [TopologicalSpace X]
    {k : ℕ} (c : SingularChain (k + 1) X) :
    singularBoundary k X c ∈ singularCycles k X := by
  cases k with
  | zero => trivial
  | succ k' =>
    change singularBoundary k' X (singularBoundary (k' + 1) X c) = 0
    exact singularBoundary_comp_singularBoundary k' X c

/-- **25-line Element-Level Mayer–Vietoris Comparison Theorem**:
If `A_U ≤ B_U`, `A_V ≤ B_V`, and `A_U ⊓ A_V ≤ B_U ⊓ B_V` are quasi-isomorphisms of chain
subcomplexes, then `A_U ⊔ A_V ≤ B_U ⊔ B_V` is a quasi-isomorphism! -/
theorem isQuasiIso_sup_of_inf {X : Type*} [TopologicalSpace X]
    {AU AV BU BV : ∀ k : ℕ, AddSubgroup (SingularChain k X)}
    (hAU_bd : ∀ k, ∀ c ∈ AU (k + 1), singularBoundary k X c ∈ AU k)
    (hAV_bd : ∀ k, ∀ c ∈ AV (k + 1), singularBoundary k X c ∈ AV k)
    (hBU_bd : ∀ k, ∀ c ∈ BU (k + 1), singularBoundary k X c ∈ BU k)
    (hBV_bd : ∀ k, ∀ c ∈ BV (k + 1), singularBoundary k X c ∈ BV k)
    (hU : IsQuasiIso AU BU) (hV : IsQuasiIso AV BV)
    (hI : IsQuasiIso (fun k => AU k ⊓ AV k) (fun k => BU k ⊓ BV k)) :
    IsQuasiIso (fun k => AU k ⊔ AV k) (fun k => BU k ⊔ BV k) := by
  refine ⟨fun k => sup_le_sup (hU.1 k) (hV.1 k), ?_, ?_⟩
  · -- Surjectivity on homology
    intro k z ⟨hz_sup, hz_cyc⟩
    obtain ⟨zU, hzU, zV, hzV, rfl⟩ := AddSubgroup.mem_sup.mp hz_sup
    cases k with
    | zero =>
      obtain ⟨wU, hwU, bU, hbU, h1⟩ := hU.2.1 0 zU ⟨hzU, trivial⟩
      obtain ⟨wV, hwV, bV, hbV, h2⟩ := hV.2.1 0 zV ⟨hzV, trivial⟩
      refine ⟨wU + wV, ⟨AddSubgroup.add_mem_sup hwU.1 hwV.1, trivial⟩,
        bU + bV, AddSubgroup.add_mem_sup hbU hbV, ?_⟩
      rw [map_add, ← h1, ← h2]; abel
    | succ k' =>
      have hdz : singularBoundary k' X zU + singularBoundary k' X zV = 0 := by
        simpa [singularCycles, map_add] using hz_cyc
      have hdzV : singularBoundary k' X zV = -singularBoundary k' X zU :=
        eq_neg_of_add_eq_zero_right hdz
      let c := singularBoundary k' X zU
      have hcI : c ∈ (BU k' ⊓ BV k') ⊓ singularCycles k' X := by
        refine ⟨⟨hBU_bd k' zU hzU, ?_⟩, singularBoundary_mem_singularCycles zU⟩
        have : c = -singularBoundary k' X zV := by rw [hdzV, neg_neg]
        rw [this]; exact (BV k').neg_mem (hBV_bd k' zV hzV)
      obtain ⟨a, ha, d, hd, hca⟩ := hI.2.1 k' c hcI
      have ha_bdU : a = singularBoundary k' X (zU - d) := by
        rw [map_sub, ← hca]; dsimp [c]; abel
      obtain ⟨u, hu, hua⟩ := hU.2.2 k' a ⟨ha.1.1, ha.2⟩ (zU - d) (sub_mem hzU hd.1) ha_bdU
      have hnega_bdV : -a = singularBoundary k' X (zV + d) := by
        rw [map_add, hdzV, ← hca]; dsimp [c]; abel
      obtain ⟨v, hv, hva⟩ := hV.2.2 k' (-a)
        ⟨(AV k').neg_mem ha.1.2, (singularCycles k' X).neg_mem ha.2⟩
        (zV + d) (add_mem hzV hd.2) hnega_bdV
      have hcycU : zU - d - u ∈ BU (k' + 1) ⊓ singularCycles (k' + 1) X := by
        refine ⟨(BU (k' + 1)).sub_mem ((BU (k' + 1)).sub_mem hzU hd.1) (hU.1 _ hu), ?_⟩
        change singularBoundary k' X (zU - d - u) = 0
        rw [map_sub, map_sub, ← hua, ← hca]; dsimp [c]; abel
      have hcycV : zV + d - v ∈ BV (k' + 1) ⊓ singularCycles (k' + 1) X := by
        refine ⟨(BV (k' + 1)).sub_mem ((BV (k' + 1)).add_mem hzV hd.2) (hV.1 _ hv), ?_⟩
        change singularBoundary k' X (zV + d - v) = 0
        rw [map_sub, map_add, hdzV, ← hva, ← hca]; dsimp [c]; abel
      obtain ⟨wU, hwU, bU, hbU, h1⟩ := hU.2.1 (k' + 1) _ hcycU
      obtain ⟨wV, hwV, bV, hbV, h2⟩ := hV.2.1 (k' + 1) _ hcycV
      refine ⟨(u + wU) + (v + wV),
        ⟨AddSubgroup.add_mem_sup (add_mem hu hwU.1) (add_mem hv hwV.1), ?_⟩,
        bU + bV, AddSubgroup.add_mem_sup hbU hbV, ?_⟩
      · change singularBoundary k' X ((u + wU) + (v + wV)) = 0
        have hwU0 : singularBoundary k' X wU = 0 := hwU.2
        have hwV0 : singularBoundary k' X wV = 0 := hwV.2
        simp only [map_add, ← hua, ← hva, hwU0, hwV0]; abel
      · rw [map_add, ← h1, ← h2]; abel
  · -- Injectivity on homology
    intro k w ⟨hw_sup, hw_cyc⟩ b hb_sup hwb
    obtain ⟨wU, hwU, wV, hwV, rfl⟩ := AddSubgroup.mem_sup.mp hw_sup
    obtain ⟨bU, hbU, bV, hbV, rfl⟩ := AddSubgroup.mem_sup.mp hb_sup
    -- Reduce to the case where wU and wV are themselves cycles in AU k and AV k!
    have hreduce : ∃ wU' ∈ AU k ⊓ singularCycles k X, ∃ wV' ∈ AV k ⊓ singularCycles k X,
        wU' + wV' = wU + wV := by
      cases k with
      | zero => exact ⟨wU, ⟨hwU, trivial⟩, wV, ⟨hwV, trivial⟩, rfl⟩
      | succ k' =>
        have hdw : singularBoundary k' X wU + singularBoundary k' X wV = 0 := by
          simpa [singularCycles, map_add] using hw_cyc
        have hdwV : singularBoundary k' X wV = -singularBoundary k' X wU :=
          eq_neg_of_add_eq_zero_right hdw
        let e := singularBoundary k' X wU
        have heI : e ∈ (AU k' ⊓ AV k') ⊓ singularCycles k' X := by
          refine ⟨⟨hAU_bd k' wU hwU, ?_⟩, singularBoundary_mem_singularCycles wU⟩
          have : e = -singularBoundary k' X wV := by rw [hdwV, neg_neg]
          rw [this]; exact (AV k').neg_mem (hAV_bd k' wV hwV)
        let c := wU - singularBoundary (k' + 1) X bU
        have hc_eq : c = singularBoundary (k' + 1) X bV - wV := by
          have hwb' : wU + wV =
              singularBoundary (k' + 1) X bU + singularBoundary (k' + 1) X bV := by
            simpa [map_add] using hwb
          dsimp [c]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hwb']; abel)
        have hcI : c ∈ BU (k' + 1) ⊓ BV (k' + 1) := by
          refine ⟨(BU (k' + 1)).sub_mem (hU.1 _ hwU) (hBU_bd _ bU hbU), ?_⟩
          rw [hc_eq]; exact (BV (k' + 1)).sub_mem (hBV_bd _ bV hbV) (hV.1 _ hwV)
        have he_bd : e = singularBoundary k' X c := by
          dsimp [e, c]
          rw [map_sub, singularBoundary_comp_singularBoundary, sub_zero]
        obtain ⟨a₀, ha₀, hea₀⟩ := hI.2.2 k' e heI c hcI he_bd
        refine ⟨wU - a₀, ⟨(AU (k' + 1)).sub_mem hwU ha₀.1, ?_⟩,
          wV + a₀, ⟨(AV (k' + 1)).add_mem hwV ha₀.2, ?_⟩, by abel⟩
        · change singularBoundary k' X (wU - a₀) = 0
          rw [map_sub, ← hea₀]; dsimp [e]; abel
        · change singularBoundary k' X (wV + a₀) = 0
          rw [map_add, hdwV, ← hea₀]; dsimp [e]; abel
    obtain ⟨wU', hwU', wV', hwV', hsum⟩ := hreduce
    let c' := wU' - singularBoundary k X bU
    have hc'_eq : c' = singularBoundary k X bV - wV' := by
      have hwb' : wU' + wV' = singularBoundary k X bU + singularBoundary k X bV := by
        rw [hsum]; simpa [map_add] using hwb
      dsimp [c']; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hwb']; abel)
    have hc'I : c' ∈ (BU k ⊓ BV k) ⊓ singularCycles k X := by
      refine ⟨⟨(BU k).sub_mem (hU.1 _ hwU'.1) (hBU_bd k bU hbU), ?_⟩,
        (singularCycles k X).sub_mem hwU'.2 (singularBoundary_mem_singularCycles bU)⟩
      rw [hc'_eq]; exact (BV k).sub_mem (hBV_bd k bV hbV) (hV.1 _ hwV'.1)
    obtain ⟨a, ha, d, hd, hc'a⟩ := hI.2.1 k c' hc'I
    have h1 : wU' - a = singularBoundary k X (bU + d) := by
      rw [map_add, ← hc'a]; dsimp [c']; abel
    have h2 : wV' + a = singularBoundary k X (bV - d) := by
      rw [map_sub, ← hc'a, hc'_eq]; abel
    obtain ⟨xU, hxU, hxU_eq⟩ := hU.2.2 k (wU' - a)
      ⟨(AU k).sub_mem hwU'.1 ha.1.1, (singularCycles k X).sub_mem hwU'.2 ha.2⟩
      (bU + d) (add_mem hbU hd.1) h1
    obtain ⟨xV, hxV, hxV_eq⟩ := hV.2.2 k (wV' + a)
      ⟨(AV k).add_mem hwV'.1 ha.1.2, (singularCycles k X).add_mem hwV'.2 ha.2⟩
      (bV - d) (sub_mem hbV hd.2) h2
    refine ⟨xU + xV, AddSubgroup.add_mem_sup hxU hxV, ?_⟩
    rw [map_add, ← hxU_eq, ← hxV_eq, ← hsum]; abel

/-- For any open cover `{U, V}` of `U ∪ V` and any finite chain `c` supported in `U ∪ V`,
there exists `r : ℕ` such that `sdIter r k X c` lies in the small-chains sum over `U` and `V`. -/
lemma exists_sdIter_mem_sup {X : Type*} [TopologicalSpace X]
    (F : SimplexFamily X) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {k : ℕ} {c : SingularChain k X} (hc : c ∈ familySubgroup (F.restrict (U ∪ V)) k) :
    ∃ r : ℕ, sdIter r k X c ∈
      familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k := by
  classical
  -- First prove it for a single simplex σ with F.mem σ and range σ ⊆ U ∪ V
  have hsingle : ∀ σ : C(StdSimplex k, X), F.mem σ → Set.range σ ⊆ U ∪ V →
      ∃ r : ℕ, ∀ r' ≥ r, sdIter r' k X (Finsupp.single σ 1) ∈
        familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k := by
    intro σ hF hsub
    -- Open cover of compact metric space StdSimplex k by {σ⁻¹' U, σ⁻¹' V}
    let cover : Bool → Set (StdSimplex k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
    have hcover_open : ∀ b : Bool, IsOpen (cover b) := by
      intro b; cases b
      · exact hV.preimage σ.continuous
      · exact hU.preimage σ.continuous
    have hcover_univ : (Set.univ : Set (StdSimplex k)) ⊆ ⋃ b : Bool, cover b := by
      intro p _
      rcases hsub ⟨p, rfl⟩ with hpU | hpV
      · exact Set.mem_iUnion.mpr ⟨true, hpU⟩
      · exact Set.mem_iUnion.mpr ⟨false, hpV⟩
    have hcomp : IsCompact (Set.univ : Set (StdSimplex k)) := by
      rw [← isCompact_iff_isCompact_univ]
      exact isCompact_stdSimplex ℝ (Fin (k + 1))
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp hcover_open hcover_univ
    -- Find r such that ((k : ℝ) / (k + 1)) ^ r < δ
    have hq_lt : (k : ℝ) / (k + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hq_nn : (0 : ℝ) ≤ (k : ℝ) / (k + 1 : ℝ) := by positivity
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ_pos hq_lt
    refine ⟨r, fun r' hr' => ?_⟩
    have hr'_lt : ((k : ℝ) / (k + 1 : ℝ)) ^ r' < δ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one hq_nn (le_of_lt hq_lt) hr') hr
    rw [sdIter_single_eq_evalAff]
    let d := (sdAff k k)^[r'] (Finsupp.single stdSimplexVertex 1)
    change evalAff σ d ∈ _
    rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun v hv => ?_
    rw [finsupp_single_eq_zsmul, map_zsmul, evalAff_single]
    refine zsmul_mem ?_ (d v)
    -- Every vertex of stdSimplexVertex has pairwise distance ≤ 1
    have hv_diam : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r' := by
      have hstd : ∀ a b : Fin (k + 1),
          dist (stdSimplexVertex (k := k) a) (stdSimplexVertex (k := k) b) ≤ 1 := by
        intro a b
        rw [dist_stdSimplex_le_iff zero_le_one]
        intro j
        simp only [stdSimplexVertex]
        split_ifs <;> norm_num
      have := support_sdAff_iter_diam r' k k stdSimplexVertex zero_le_one hstd v hv
      simpa using this
    -- Pick basepoint x₀ = v 0; every point in range (affineSimplexMap v) lies in Metric.ball x₀ δ
    have hball : Set.range (affineSimplexMap v) ⊆ Metric.ball (v 0) δ := by
      rintro _ ⟨t, rfl⟩
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_lt
        (dist_affineSimplexMap_le (by positivity) (fun a => hv_diam 0 a) t) hr'_lt
    obtain ⟨b, hb⟩ := hleb (v 0) (Set.mem_univ _)
    cases b
    · -- range (affineSimplexMap v) ⊆ σ⁻¹' V
      refine AddSubgroup.mem_sup_right
        (single_mem_familySubgroup (F.restrict V) ⟨F.comp_affine v hF, ?_⟩ 1)
      rintro _ ⟨t, rfl⟩
      exact hb (hball ⟨t, rfl⟩)
    · -- range (affineSimplexMap v) ⊆ σ⁻¹' U
      refine AddSubgroup.mem_sup_left
        (single_mem_familySubgroup (F.restrict U) ⟨F.comp_affine v hF, ?_⟩ 1)
      rintro _ ⟨t, rfl⟩
      exact hb (hball ⟨t, rfl⟩)
  -- Take r = max over σ ∈ c.support
  choose r_of hr_of using fun σ (hσ : σ ∈ c.support) =>
    hsingle σ (hc σ hσ).1 (hc σ hσ).2
  let R : ℕ := c.support.attach.sup fun s => r_of s.1 s.2
  refine ⟨R, ?_⟩
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul]
  refine zsmul_mem (hr_of σ hσ R ?_) (c σ)
  exact Finset.le_sup (f := fun s : {x // x ∈ c.support} => r_of s.1 s.2)
    (Finset.mem_attach _ ⟨σ, hσ⟩)

/-- **12-line Small Chains Theorem** (polymorphic in ANY affine-closed `SimplexFamily X`!):
For open `U, V ⊆ X`, `familySubgroup (F.restrict U) ⊔ familySubgroup (F.restrict V) ≤
familySubgroup (F.restrict (U ∪ V))` is a quasi-isomorphism! -/
theorem isQuasiIso_small_chains {X : Type*} [TopologicalSpace X]
    (F : SimplexFamily X) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    IsQuasiIso
      (fun k => familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k)
      (fun k => familySubgroup (F.restrict (U ∪ V)) k) := by
  have hle : ∀ k, familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k ≤
      familySubgroup (F.restrict (U ∪ V)) k := fun k =>
    sup_le
      (fun c hc σ hσ => ⟨(hc σ hσ).1, (hc σ hσ).2.trans Set.subset_union_left⟩)
      (fun c hc σ hσ => ⟨(hc σ hσ).1, (hc σ hσ).2.trans Set.subset_union_right⟩)
  have hT_sup : ∀ r k, ∀ c ∈ familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k,
      sdIterHomotopy r k X c ∈
        familySubgroup (F.restrict U) (k + 1) ⊔ familySubgroup (F.restrict V) (k + 1) := by
    intro r k c hc
    obtain ⟨cU, hcU, cV, hcV, rfl⟩ := AddSubgroup.mem_sup.mp hc
    rw [map_add]
    exact AddSubgroup.add_mem_sup
      (sdIterHomotopy_mem_familySubgroup (F.restrict U) r hcU)
      (sdIterHomotopy_mem_familySubgroup (F.restrict V) r hcV)
  refine ⟨hle, ?_, ?_⟩
  · -- Surjectivity (6 lines!)
    intro k z ⟨hz_mem, hz_cyc⟩
    obtain ⟨r, hr⟩ := exists_sdIter_mem_sup F hU hV hz_mem
    cases k with
    | zero =>
      refine ⟨sdIter r 0 X z, ⟨hr, trivial⟩, 0, zero_mem _, ?_⟩
      rw [sdIter_zero_deg, sub_self, map_zero]
    | succ k' =>
      have hdz : singularBoundary k' X z = 0 := hz_cyc
      refine ⟨sdIter r (k' + 1) X z, ⟨hr, ?_⟩,
        -sdIterHomotopy r (k' + 1) X z,
        neg_mem (sdIterHomotopy_mem_familySubgroup (F.restrict (U ∪ V)) r hz_mem), ?_⟩
      · change singularBoundary k' X (sdIter r (k' + 1) X z) = 0
        rw [singularBoundary_sdIter, hdz, map_zero]
      · have hhom := singularBoundary_sdIterHomotopy_succ r k' X z
        rw [hdz, map_zero, add_zero] at hhom
        rw [map_neg, hhom]; abel
  · -- Injectivity (6 lines!)
    intro k w ⟨hw_sup, hw_cyc⟩ b hb hwb
    obtain ⟨r, hr⟩ := exists_sdIter_mem_sup F hU hV hb
    cases k with
    | zero =>
      refine ⟨sdIter r 1 X b, hr, ?_⟩
      rw [singularBoundary_sdIter, ← hwb, sdIter_zero_deg]
    | succ k' =>
      have hdw : singularBoundary k' X w = 0 := hw_cyc
      refine ⟨sdIter r (k' + 2) X b - sdIterHomotopy r (k' + 1) X w,
        sub_mem hr (hT_sup r (k' + 1) w hw_sup), ?_⟩
      have hhom := singularBoundary_sdIterHomotopy_succ r k' X w
      rw [hdw, map_zero, add_zero] at hhom
      rw [map_sub, singularBoundary_sdIter, ← hwb, hhom]; abel

/-- **Combined Mayer–Vietoris Step for Open Sets `U, V ⊆ X`**:
If `F ≤ G` is a quasi-isomorphism on `U`, `V`, `U ∩ V`, then it is one on `U ∪ V`. -/
theorem isQuasiIso_union_open {X : Type*} [TopologicalSpace X]
    {F G : SimplexFamily X} (hFG : ∀ {k} {σ : C(StdSimplex k, X)}, F.mem σ → G.mem σ)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hqU : IsQuasiIso (familySubgroup (F.restrict U)) (familySubgroup (G.restrict U)))
    (hqV : IsQuasiIso (familySubgroup (F.restrict V)) (familySubgroup (G.restrict V)))
    (hqI : IsQuasiIso (familySubgroup (F.restrict (U ∩ V))) (familySubgroup (G.restrict (U ∩ V)))) :
    IsQuasiIso (familySubgroup (F.restrict (U ∪ V))) (familySubgroup (G.restrict (U ∪ V))) := by
  have hinfF : (fun k => familySubgroup (F.restrict U) k ⊓ familySubgroup (F.restrict V) k) =
      familySubgroup (F.restrict (U ∩ V)) := by
    funext k; ext c
    simp only [AddSubgroup.mem_inf, mem_familySubgroup_iff, SimplexFamily.restrict,
      Set.subset_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ σ hσ => ⟨(h1 σ hσ).1, (h1 σ hσ).2, (h2 σ hσ).2⟩,
      fun h => ⟨fun σ hσ => ⟨(h σ hσ).1, (h σ hσ).2.1⟩, fun σ hσ => ⟨(h σ hσ).1, (h σ hσ).2.2⟩⟩⟩
  have hinfG : (fun k => familySubgroup (G.restrict U) k ⊓ familySubgroup (G.restrict V) k) =
      familySubgroup (G.restrict (U ∩ V)) := by
    funext k; ext c
    simp only [AddSubgroup.mem_inf, mem_familySubgroup_iff, SimplexFamily.restrict,
      Set.subset_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ σ hσ => ⟨(h1 σ hσ).1, (h1 σ hσ).2, (h2 σ hσ).2⟩,
      fun h => ⟨fun σ hσ => ⟨(h σ hσ).1, (h σ hσ).2.1⟩, fun σ hσ => ⟨(h σ hσ).1, (h σ hσ).2.2⟩⟩⟩
  have hsup : IsQuasiIso
      (fun k => familySubgroup (F.restrict U) k ⊔ familySubgroup (F.restrict V) k)
      (fun k => familySubgroup (G.restrict U) k ⊔ familySubgroup (G.restrict V) k) :=
    isQuasiIso_sup_of_inf
      (fun _ _ => singularBoundary_mem_familySubgroup _)
      (fun _ _ => singularBoundary_mem_familySubgroup _)
      (fun _ _ => singularBoundary_mem_familySubgroup _)
      (fun _ _ => singularBoundary_mem_familySubgroup _)
      hqU hqV (by rw [hinfF, hinfG]; exact hqI)
  exact isQuasiIso_of_comp_left
    (isQuasiIso_small_chains F hU hV)
    (isQuasiIso_small_chains G hU hV)
    hsup
    (fun _ c hc σ hσ => ⟨hFG (hc σ hσ).1, (hc σ hσ).2⟩)



/-! ### Section 9: Convex Open Base Case via Prism Contraction in `EuclideanQuadrant d` -/

def allSimplices (X : Type*) [TopologicalSpace X] : SimplexFamily X where
  mem _ := True
  comp_affine _ _ := trivial

def transSimplices (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] : SimplexFamily X where
  mem σ := IsTransversallySmooth d X σ
  comp_affine w h := isTransversallySmooth_comp_affine h w

lemma transSubcomplex_eq_familySubgroup (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X] (k : ℕ) :
    transSubcomplex d X k = familySubgroup (transSimplices d X) k := by
  apply le_antisymm
  · rw [transSubcomplex, AddSubgroup.closure_le]
    rintro c ⟨σ, hσ, rfl⟩
    exact single_mem_familySubgroup (transSimplices d X) hσ 1
  · intro c hc
    rw [← Finsupp.sum_single c, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun σ hσ => ?_
    rw [finsupp_single_eq_zsmul]
    exact zsmul_mem (AddSubgroup.subset_closure
      (show Finsupp.single σ (1 : ℤ) ∈
        {c : SingularChain k X |
          ∃ τ : C(StdSimplex k, X), IsTransversallySmooth d X τ ∧ c = Finsupp.single τ (1 : ℤ)}
        from ⟨σ, hc σ hσ, rfl⟩)) (c σ)

lemma familySubgroup_allSimplices_eq_top (X : Type*) [TopologicalSpace X] (k : ℕ) :
    familySubgroup (allSimplices X) k = ⊤ := by
  ext c
  simp [mem_familySubgroup_iff, allSimplices]

lemma familySubgroup_restrict_univ {X : Type*} [TopologicalSpace X]
    (F : SimplexFamily X) (k : ℕ) :
    familySubgroup (F.restrict Set.univ) k = familySubgroup F k := by
  ext c
  simp [mem_familySubgroup_iff, SimplexFamily.restrict]

lemma familySubgroup_restrict_empty {X : Type*} [TopologicalSpace X]
    (F : SimplexFamily X) (k : ℕ) :
    familySubgroup (F.restrict (∅ : Set X)) k = ⊥ := by
  ext c
  simp only [mem_familySubgroup_iff, SimplexFamily.restrict, AddSubgroup.mem_bot]
  constructor
  · intro hc
    by_contra hne
    obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.mpr hne
    exact (hc σ hσ).2 ⟨stdSimplexVertex 0, rfl⟩
  · rintro rfl σ hσ
    simp at hσ

lemma exists_pos_mem_of_isOpen_nonempty {d : ℕ} {C : Set (EuclideanQuadrant d)}
    (hC_open : IsOpen C) (hC_ne : C.Nonempty) :
    ∃ x₀ ∈ C, ∀ j : Fin d, 0 < x₀.1 j := by
  obtain ⟨x, hx⟩ := hC_ne
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hC_open
  have hxW : x.1 ∈ W := by
    have : x ∈ (Subtype.val : EuclideanQuadrant d → _) ⁻¹' W := by rwa [hW_eq]
    exact this
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open x.1 hxW
  let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  let x₀ : EuclideanQuadrant d :=
    ⟨WithLp.toLp 2 (fun j : Fin d => x.1 j + δ),
      fun j => by linarith [x.2 j, hδ_pos]⟩
  refine ⟨x₀, ?_, fun j => by change 0 < x.1 j + δ; linarith [x.2 j, hδ_pos]⟩
  rw [← hW_eq, Set.mem_preimage]
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' hε_pos).mpr ?_
  have hcoord : ∀ j : Fin d, ‖(x₀.1 - x.1) j‖ ^ 2 = δ ^ 2 := by
    intro j
    have : (x₀.1 - x.1) j = δ := by
      change (x.1 j + δ) - x.1 j = δ
      ring
    rw [this, Real.norm_of_nonneg (le_of_lt hδ_pos)]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_le : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : (d : ℝ) * δ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * δ ^ 2 :=
    mul_le_mul_of_nonneg_right hd_le (sq_nonneg δ)
  have h3 : ((d : ℝ) + 1) ^ 2 * δ ^ 2 = ε ^ 2 / 4 := by
    dsimp [δ]
    have hne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  nlinarith

lemma isTransversallySmooth_const_pos {d k : ℕ} {x₀ : EuclideanQuadrant d}
    (hx₀ : ∀ j : Fin d, 0 < x₀.1 j) :
    IsTransversallySmooth d (EuclideanQuadrant d) (ContinuousMap.const (StdSimplex k) x₀) := by
  refine isTransversallySmooth_of_one_chart fun p => ?_
  obtain ⟨r, hr⟩ := exists_pos_coord p
  refine ⟨r, hr, OpenPartialHomeomorph.refl (EuclideanQuadrant d), by simp [atlas], trivial, ?_⟩
  refine ⟨?_, fun j hj => absurd hj (ne_of_gt (hx₀ j))⟩
  have heq : chartCoordRep d (EuclideanQuadrant d)
      (OpenPartialHomeomorph.refl (EuclideanQuadrant d)) k
      (ContinuousMap.const (StdSimplex k) x₀) r
        =ᶠ[nhdsWithin (simplexToQuadrant k r p.1) (QRange k)]
      fun _ => x₀.1 := by
    filter_upwards [eventually_quadrantToSimplex_mem_stdSimplex hr] with u hu
    rw [chartCoordRep_apply_of_mem _ _ r hu]
    rfl
  have hat : chartCoordRep d (EuclideanQuadrant d)
      (OpenPartialHomeomorph.refl (EuclideanQuadrant d)) k
      (ContinuousMap.const (StdSimplex k) x₀) r (simplexToQuadrant k r p.1) = x₀.1 := by
    rw [chartCoordRep_at_point]; rfl
  exact contDiffWithinAt_const.congr_of_eventuallyEq heq hat

/-- Constant-point chain map `ptMap k x₀ : C_k →+ C_k` sending every `σ` to `const x₀`. -/
noncomputable def ptMap {d : ℕ} (k : ℕ) (x₀ : EuclideanQuadrant d) :
    SingularChain k (EuclideanQuadrant d) →+ SingularChain k (EuclideanQuadrant d) :=
  (Finsupp.lsum ℤ fun _σ : C(StdSimplex k, EuclideanQuadrant d) =>
    LinearMap.toSpanSingleton ℤ (SingularChain k (EuclideanQuadrant d))
      (Finsupp.single (ContinuousMap.const (StdSimplex k) x₀) (1 : ℤ))).toAddMonoidHom

lemma ptMap_single {d k : ℕ} (x₀ : EuclideanQuadrant d) (σ : C(StdSimplex k, EuclideanQuadrant d)) :
    ptMap k x₀ (Finsupp.single σ 1) =
      Finsupp.single (ContinuousMap.const (StdSimplex k) x₀) (1 : ℤ) := by
  simp [ptMap]

lemma singularBoundary_ptMap {d : ℕ} (k : ℕ) (x₀ : EuclideanQuadrant d)
    (c : SingularChain (k + 1) (EuclideanQuadrant d)) :
    singularBoundary k (EuclideanQuadrant d) (ptMap (k + 1) x₀ c) =
      ptMap k x₀ (singularBoundary k (EuclideanQuadrant d) c) := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul]
  congr 1
  rw [ptMap_single, singularBoundary_single, singularBoundary_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ptMap_single]
  rfl

lemma ptMap_mem_trans {d k : ℕ} {C : Set (EuclideanQuadrant d)} {x₀ : EuclideanQuadrant d}
    (hx₀C : x₀ ∈ C) (hx₀_pos : ∀ j : Fin d, 0 < x₀.1 j)
    (c : SingularChain k (EuclideanQuadrant d)) :
    ptMap k x₀ c ∈ familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C) k := by
  refine Finsupp.induction_linear c (by rw [map_zero]; exact zero_mem _)
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul, map_zsmul, ptMap_single]
  refine zsmul_mem
    (single_mem_familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C)
      ⟨isTransversallySmooth_const_pos hx₀_pos, ?_⟩ 1) z
  rintro _ ⟨_, rfl⟩
  exact hx₀C

/-- Degeneracy index map `Fin (k + 2) → Fin (k + 1)` repeating index `m`. -/
def degenIdx (k : ℕ) (m : Fin (k + 1)) (a : Fin (k + 2)) : Fin (k + 1) :=
  if h : a.1 ≤ m.1 then ⟨a.1, by omega⟩ else ⟨a.1 - 1, by omega⟩

/-- Degeneracy map `Δ^{k+1} → Δ^k` repeating vertex `m`. -/
noncomputable def degenMap (k : ℕ) (m : Fin (k + 1)) :
    C(StdSimplex (k + 1), StdSimplex k) :=
  affineSimplexMap (fun a : Fin (k + 2) => stdSimplexVertex (degenIdx k m a))

/-- Affine time parameter `t_m(λ) = ∑_{r > m} λ_r ∈ [0, 1]` on `Δ^{k+1}`. -/
noncomputable def prismTime (k : ℕ) (m : Fin (k + 1)) (t : StdSimplex (k + 1)) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => m.1 < r.1), t.1 r

lemma prismTime_nonneg (k : ℕ) (m : Fin (k + 1)) (t : StdSimplex (k + 1)) :
    0 ≤ prismTime k m t :=
  Finset.sum_nonneg fun r _ => t.2.1 r

lemma prismTime_le_one (k : ℕ) (m : Fin (k + 1)) (t : StdSimplex (k + 1)) :
    prismTime k m t ≤ 1 := by
  calc
    prismTime k m t ≤ ∑ r : Fin (k + 2), t.1 r :=
      Finset.sum_le_univ_sum_of_nonneg (fun r => t.2.1 r)
    _ = 1 := t.2.2

/-- The `m`-th prism simplex `H_m(σ) : Δ^{k+1} → EuclideanQuadrant d` contracting `σ` to `x₀`. -/
noncomputable def prismSimplex {d k : ℕ} (m : Fin (k + 1)) (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex k, EuclideanQuadrant d)) :
    C(StdSimplex (k + 1), EuclideanQuadrant d) where
  toFun t :=
    ⟨(1 - prismTime k m t) • (σ (degenMap k m t)).1 + prismTime k m t • x₀.1, by
      intro j
      have h1 : 0 ≤ 1 - prismTime k m t := sub_nonneg.mpr (prismTime_le_one k m t)
      have h2 : 0 ≤ prismTime k m t := prismTime_nonneg k m t
      have h3 : 0 ≤ (σ (degenMap k m t)).1 j := (σ (degenMap k m t)).2 j
      have h4 : 0 ≤ x₀.1 j := x₀.2 j
      change 0 ≤ (1 - prismTime k m t) * (σ (degenMap k m t)).1 j + prismTime k m t * x₀.1 j
      nlinarith⟩
  continuous_toFun := by
    have ht : Continuous (prismTime k m) :=
      continuous_finsetSum _ fun r _ => (continuous_apply r).comp continuous_subtype_val
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub ht).smul
      (continuous_subtype_val.comp (σ.continuous.comp (degenMap k m).continuous))).add
      (ht.smul continuous_const)

lemma prismSimplex_range_subset {d k : ℕ} {C : Set (EuclideanQuadrant d)}
    (hC_conv : Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' C))
    {x₀ : EuclideanQuadrant d} (hx₀ : x₀ ∈ C)
    {σ : C(StdSimplex k, EuclideanQuadrant d)} (hσ : Set.range σ ⊆ C) (m : Fin (k + 1)) :
    Set.range (prismSimplex m x₀ σ) ⊆ C := by
  rintro _ ⟨t, rfl⟩
  have h1 : (σ (degenMap k m t)).1 ∈ (Subtype.val : EuclideanQuadrant d → _) '' C :=
    ⟨σ (degenMap k m t), hσ ⟨degenMap k m t, rfl⟩, rfl⟩
  have h2 : x₀.1 ∈ (Subtype.val : EuclideanQuadrant d → _) '' C := ⟨x₀, hx₀, rfl⟩
  have hmem := hC_conv h1 h2 (sub_nonneg.mpr (prismTime_le_one k m t)) (prismTime_nonneg k m t)
    (sub_add_cancel 1 (prismTime k m t))
  obtain ⟨y, hyC, hy_eq⟩ := hmem
  have : prismSimplex m x₀ σ t = y := Subtype.ext hy_eq.symm
  rwa [this]

/-- Transversal smoothness is preserved by every straight-line prism simplex to an interior point
`x₀ ∈ ℝ_{>0}^d`! -/
lemma isTransversallySmooth_prismSimplex {d k : ℕ} {x₀ : EuclideanQuadrant d}
    (hx₀ : ∀ j : Fin d, 0 < x₀.1 j)
    {σ : C(StdSimplex k, EuclideanQuadrant d)}
    (hσ : IsTransversallySmooth d (EuclideanQuadrant d) σ) (m : Fin (k + 1)) :
    IsTransversallySmooth d (EuclideanQuadrant d) (prismSimplex m x₀ σ) := by
  refine isTransversallySmooth_of_one_chart fun p => ?_
  obtain ⟨r, hr⟩ := exists_pos_coord p
  refine ⟨r, hr, OpenPartialHomeomorph.refl (EuclideanQuadrant d), by simp [atlas], trivial, ?_⟩
  let u₀ := simplexToQuadrant (k + 1) r p.1
  let τ : C(StdSimplex (k + 1), EuclideanQuadrant d) := σ.comp (degenMap k m)
  have hτ : IsTransversallySmooth d (EuclideanQuadrant d) τ :=
    isTransversallySmooth_comp_affine hσ _
  obtain ⟨hτ_cd, hτ_trans⟩ := hτ p r hr (OpenPartialHomeomorph.refl (EuclideanQuadrant d))
    (by simp [atlas]) trivial
  let g := chartCoordRep d (EuclideanQuadrant d) (OpenPartialHomeomorph.refl _) (k + 1)
    (prismSimplex m x₀ σ) r
  let gτ := chartCoordRep d (EuclideanQuadrant d) (OpenPartialHomeomorph.refl _) (k + 1) τ r
  let tFun : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun u =>
    ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 2) => m.1 < a.1), quadrantToSimplex (k + 1) r u a
  have htFun_cd : ContDiff ℝ (⊤ : ℕ∞) tFun := by
    refine ContDiff.sum fun a _ => ?_
    refine Fin.succAboveCases r ?_ ?_ a
    · simp only [quadrantToSimplex_self]
      refine contDiff_const.sub (ContDiff.sum fun i _ => ?_)
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)
        |>.contDiff
    · intro i
      simp only [quadrantToSimplex_succAbove]
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (WithLp.linearEquiv 2 ℝ (Fin (k + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)
        |>.contDiff
  have hg_ev : g =ᶠ[nhdsWithin u₀ (QRange (k + 1))]
      fun u => (1 - tFun u) • gτ u + tFun u • x₀.1 := by
    filter_upwards [eventually_quadrantToSimplex_mem_stdSimplex hr] with u hu
    change chartCoordRep d (EuclideanQuadrant d) (OpenPartialHomeomorph.refl _) (k + 1)
        (prismSimplex m x₀ σ) r u =
      (1 - tFun u) • chartCoordRep d (EuclideanQuadrant d) (OpenPartialHomeomorph.refl _) (k + 1)
        τ r u + tFun u • x₀.1
    rw [chartCoordRep_apply_of_mem _ _ r hu, chartCoordRep_apply_of_mem _ _ r hu]
    rfl
  have hg_at : g u₀ = (1 - tFun u₀) • gτ u₀ + tFun u₀ • x₀.1 :=
    hg_ev.self_of_nhdsWithin (simplexToQuadrant_mem_QRange (k + 1) r p)
  have hcd_model : ContDiffWithinAt ℝ (⊤ : ℕ∞)
      (fun u => (1 - tFun u) • gτ u + tFun u • x₀.1) (QRange (k + 1)) u₀ :=
    ((contDiffWithinAt_const.sub htFun_cd.contDiffWithinAt).smul hτ_cd).add
      (htFun_cd.contDiffWithinAt.smul contDiffWithinAt_const)
  have hg_cd : ContDiffWithinAt ℝ (⊤ : ℕ∞) g (QRange (k + 1)) u₀ :=
    hcd_model.congr_of_eventuallyEq hg_ev hg_at
  refine ⟨hg_cd, ?_⟩
  intro j hj
  -- Since (1 - t(p)) * τ(p)_j + t(p) * x₀_j = 0 and x₀_j > 0, both t(p) = 0 and τ(p)_j = 0!
  have hsum0 : (1 - prismTime k m p) * (τ p).1 j + prismTime k m p * x₀.1 j = 0 := hj
  have ht0 : prismTime k m p = 0 := by
    have h1 : 0 ≤ (1 - prismTime k m p) * (τ p).1 j :=
      mul_nonneg (sub_nonneg.mpr (prismTime_le_one k m p)) ((τ p).2 j)
    have h2 : 0 ≤ prismTime k m p := prismTime_nonneg k m p
    have h3 : 0 < x₀.1 j := hx₀ j
    nlinarith
  have hτ0 : (τ p).1 j = 0 := by
    rw [ht0, sub_zero, one_mul, zero_mul, add_zero] at hsum0
    exact hsum0
  have hp_zero_gt : ∀ a : Fin (k + 2), m.1 < a.1 → p.1 a = 0 := by
    intro a ha
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => p.2.1 c)).mp ht0 a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  have hr_le : r.1 ≤ m.1 := by
    by_contra hlt
    push Not at hlt
    linarith [hp_zero_gt r hlt]
  -- Define R = {i : Fin (k + 1) | m.1 < (r.succAbove i).1}
  let R : Set (Fin (k + 1)) := {i : Fin (k + 1) | m.1 < (r.succAbove i).1}
  have hR_zero : ∀ i ∈ R, u₀ i = 0 := fun i hi => hp_zero_gt (r.succAbove i) hi
  -- Exact formula for tFun u when r.1 ≤ m.1!
  have htFun_eq : ∀ u : EuclideanSpace ℝ (Fin (k + 1)),
      tFun u = ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => m.1 < (r.succAbove i).1), u i := by
    intro u
    dsimp [tFun]
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ r]
    have hnot : ¬ (m.1 < r.1) := not_lt.mpr hr_le
    simp only [hnot, ↓reduceIte, zero_add, quadrantToSimplex_succAbove]
  have htFun_u₀ : tFun u₀ = 0 := by
    rw [htFun_eq]
    exact Finset.sum_eq_zero fun i hi => hR_zero i (Finset.mem_filter.mp hi).2
  have hgτ_u₀ : gτ u₀ j = 0 := by
    change chartCoordRep d (EuclideanQuadrant d) (OpenPartialHomeomorph.refl _) (k + 1) τ r
      (simplexToQuadrant (k + 1) r p.1) j = 0
    rw [chartCoordRep_at_point]
    exact hτ0
  obtain ⟨T, hT_zero, ⟨U₁, hU₁_nhds, hU₁_pre⟩, hT_pos⟩ := hτ_trans j hτ0
  refine ⟨T ∪ R, fun i hi => hi.elim (hT_zero i) (hR_zero i), ?_, ?_⟩
  · -- Preimage condition
    have ht_lt_one : ∀ᶠ u in nhdsWithin u₀ (QRange (k + 1)), tFun u < 1 := by
      have hopen : IsOpen {u | tFun u < 1} := isOpen_lt htFun_cd.continuous continuous_const
      exact nhdsWithin_le_nhds (hopen.mem_nhds (show tFun u₀ < 1 by rw [htFun_u₀]; norm_num))
    refine ⟨U₁ ∩ {u | tFun u < 1} ∩ {u | quadrantToSimplex (k + 1) r u ∈ stdSimplex ℝ (Fin (k + 2))}
        ∩ QRange (k + 1),
      inter_mem (inter_mem (inter_mem hU₁_nhds ht_lt_one)
        (eventually_quadrantToSimplex_mem_stdSimplex hr)) self_mem_nhdsWithin, ?_⟩
    rintro u ⟨⟨⟨huU₁, hut1⟩, hu_std⟩, huQ⟩
    have hgu : g u j = (1 - tFun u) * gτ u j + tFun u * x₀.1 j := by
      have : g u = (1 - tFun u) • gτ u + tFun u • x₀.1 := by
        dsimp only [g, gτ]
        rw [chartCoordRep_apply_of_mem _ _ r hu_std, chartCoordRep_apply_of_mem _ _ r hu_std]
        rfl
      rw [this]; rfl
    have hgτ_nn : 0 ≤ gτ u j := by
      change 0 ≤ chartCoordRep _ _ _ _ _ _ u j
      rw [chartCoordRep_apply_of_mem _ _ r hu_std]
      exact (τ ⟨quadrantToSimplex (k + 1) r u, hu_std⟩).2 j
    have ht_nn : 0 ≤ tFun u := by
      rw [htFun_eq]
      exact Finset.sum_nonneg fun i _ => mem_QRange_iff.mp huQ i
    rw [hgu]
    constructor
    · intro h0
      have ht_eq0 : tFun u = 0 := by
        have := mul_nonneg (sub_nonneg.mpr (le_of_lt hut1)) hgτ_nn
        have := hx₀ j
        nlinarith
      have hgτ_eq0 : gτ u j = 0 := by
        rw [ht_eq0, sub_zero, one_mul, zero_mul, add_zero] at h0
        exact h0
      intro i hi
      rcases hi with hiT | hiR
      · exact (hU₁_pre u huU₁).mp hgτ_eq0 i hiT
      · rw [htFun_eq] at ht_eq0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mem_QRange_iff.mp huQ a)).mp ht_eq0 i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiR⟩)
    · intro hall
      have hgτ_eq0 : gτ u j = 0 := (hU₁_pre u huU₁).mpr fun i hiT => hall i (Or.inl hiT)
      have ht_eq0 : tFun u = 0 := by
        rw [htFun_eq]
        exact Finset.sum_eq_zero fun i hi => hall i (Or.inr (Finset.mem_filter.mp hi).2)
      rw [hgτ_eq0, ht_eq0]; ring
  · -- Normal derivative condition via 1-variable HasDerivWithinAt along coordinate ray!
    intro i hi
    have hu₀_Q : u₀ ∈ QRange (k + 1) := simplexToQuadrant_mem_QRange (k + 1) r p
    have hg_diff : DifferentiableWithinAt ℝ g (QRange (k + 1)) u₀ :=
      hg_cd.differentiableWithinAt (by simp)
    have hgτ_diff : DifferentiableWithinAt ℝ gτ (QRange (k + 1)) u₀ :=
      hτ_cd.differentiableWithinAt (by simp)
    have hd_g := hasDerivWithinAt_coord_ray hu₀_Q hg_diff i j
    have hd_gτ := hasDerivWithinAt_coord_ray hu₀_Q hgτ_diff i j
    -- Compute tFun along the ray s ↦ u₀ + s • e_i!
    have ht_ray : ∀ s : ℝ, tFun (u₀ + s • EuclideanSpace.single i 1) =
        if i ∈ R then s else 0 := by
      intro s
      rw [htFun_eq]
      have : ∀ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => m.1 < (r.succAbove a).1),
          (u₀ + s • EuclideanSpace.single i (1 : ℝ)) a = if a = i then s else 0 := by
        intro a ha
        have haR : a ∈ R := (Finset.mem_filter.mp ha).2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, single_apply_eq, hR_zero a haR,
          zero_add, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [R]
    -- Compare g(u₀ + s • e_i)_j with model formula along s ∈ Ici 0 near 0
    have hray_tend : Tendsto (fun s : ℝ => u₀ + s • EuclideanSpace.single i (1 : ℝ))
        (nhdsWithin 0 (Set.Ici 0)) (nhdsWithin u₀ (QRange (k + 1))) := by
      have hcont : ContinuousWithinAt (fun s : ℝ => u₀ + s • EuclideanSpace.single i (1 : ℝ))
          (Set.Ici 0) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousWithinAt
      exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont.tendsto,
        eventually_nhdsWithin_of_forall fun s hs => add_smul_single_mem_QRange hu₀_Q i hs⟩
    have hray_eq :
        (fun s : ℝ => g (u₀ + s • EuclideanSpace.single i 1) j) =ᶠ[nhdsWithin 0 (Set.Ici 0)]
        fun s : ℝ => (1 - (if i ∈ R then s else 0)) * gτ (u₀ + s • EuclideanSpace.single i 1) j +
          (if i ∈ R then s else 0) * x₀.1 j := by
      filter_upwards [hray_tend.eventually hg_ev] with s hs
      rw [← ht_ray s]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) hs
    have hray_at : g (u₀ + (0 : ℝ) • EuclideanSpace.single i 1) j =
        (1 - (if i ∈ R then (0 : ℝ) else 0)) * gτ (u₀ + (0 : ℝ) • EuclideanSpace.single i 1) j +
          (if i ∈ R then (0 : ℝ) else 0) * x₀.1 j := by
      simp [hg_at, htFun_u₀, hgτ_u₀]
    -- Compute HasDerivWithinAt of the RHS at s = 0
    have hd_rhs : HasDerivWithinAt
        (fun s : ℝ => (1 - (if i ∈ R then s else 0)) * gτ (u₀ + s • EuclideanSpace.single i 1) j +
          (if i ∈ R then s else 0) * x₀.1 j)
        (fderivWithin ℝ gτ (QRange (k + 1)) u₀ (EuclideanSpace.single i 1) j +
          if i ∈ R then x₀.1 j else 0) (Set.Ici 0) 0 := by
      by_cases hiR : i ∈ R
      · simp only [hiR, ↓reduceIte]
        have h1 : HasDerivWithinAt (fun s : ℝ => 1 - s) (0 - 1) (Set.Ici 0) 0 :=
          (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (1 : ℝ)).sub
            (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0))
        have hmul := h1.mul hd_gτ
        have hlin : HasDerivWithinAt (fun s : ℝ => s * x₀.1 j) (1 * x₀.1 j) (Set.Ici 0) 0 :=
          (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).mul_const (x₀.1 j)
        have hadd := hmul.add hlin
        have hderiv :
            (0 - 1) * gτ (u₀ + (0 : ℝ) • EuclideanSpace.single i 1) j +
              (1 - 0) * fderivWithin ℝ gτ (QRange (k + 1)) u₀ (EuclideanSpace.single i 1) j +
              1 * x₀.1 j =
            fderivWithin ℝ gτ (QRange (k + 1)) u₀ (EuclideanSpace.single i 1) j + x₀.1 j := by
          simp [hgτ_u₀]
        rw [hderiv] at hadd
        exact hadd
      · simp only [hiR, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
        exact hd_gτ
    have hd_g' := hd_rhs.congr_of_eventuallyEq hray_eq hray_at
    have hderiv_eq :
        fderivWithin ℝ g (QRange (k + 1)) u₀ (EuclideanSpace.single i 1) j =
          fderivWithin ℝ gτ (QRange (k + 1)) u₀ (EuclideanSpace.single i 1) j +
            if i ∈ R then x₀.1 j else 0 := by
      rw [← hd_g.derivWithin (uniqueDiffWithinAt_Ici 0),
        hd_g'.derivWithin (uniqueDiffWithinAt_Ici 0)]
    rw [hderiv_eq]
    rcases hi with hiT | hiR
    · have h1 := hT_pos i hiT
      split_ifs
      · linarith [hx₀ j]
      · linarith
    · simp only [hiR, ↓reduceIte]
      by_cases hiT : i ∈ T
      · linarith [hT_pos i hiT, hx₀ j]
      · rw [fderivWithin_trans_not_mem_zero hu₀_Q hgτ_diff hT_zero hU₁_nhds hU₁_pre hiT, zero_add]
        exact hx₀ j

/-- Prism chain homotopy `prismH k x₀ : C_k(Q_d) →+ C_{k+1}(Q_d)`. -/
noncomputable def prismH {d : ℕ} (k : ℕ) (x₀ : EuclideanQuadrant d) :
    SingularChain k (EuclideanQuadrant d) →+ SingularChain (k + 1) (EuclideanQuadrant d) :=
  (Finsupp.lsum ℤ fun σ : C(StdSimplex k, EuclideanQuadrant d) =>
    LinearMap.toSpanSingleton ℤ (SingularChain (k + 1) (EuclideanQuadrant d))
      (∑ m : Fin (k + 1), ((-1 : ℤ) ^ (m : ℕ)) •
        Finsupp.single (prismSimplex m x₀ σ) (1 : ℤ))).toAddMonoidHom

lemma prismH_single {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex k, EuclideanQuadrant d)) :
    prismH k x₀ (Finsupp.single σ 1) =
      ∑ m : Fin (k + 1), ((-1 : ℤ) ^ (m : ℕ)) • Finsupp.single (prismSimplex m x₀ σ) (1 : ℤ) := by
  simp [prismH]

lemma prismH_mem_all {d k : ℕ} {C : Set (EuclideanQuadrant d)}
    (hC_conv : Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' C))
    {x₀ : EuclideanQuadrant d} (hx₀ : x₀ ∈ C)
    {c : SingularChain k (EuclideanQuadrant d)}
    (hc : c ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict C) k) :
    prismH k x₀ c ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict C) (k + 1) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul, prismH_single]
  refine zsmul_mem (AddSubgroup.sum_mem _ fun m _ => ?_) (c σ)
  exact zsmul_mem
    (single_mem_familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict C)
      ⟨trivial, prismSimplex_range_subset hC_conv hx₀ (hc σ hσ).2 m⟩ 1) _

lemma prismH_mem_trans {d k : ℕ} {C : Set (EuclideanQuadrant d)}
    (hC_conv : Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' C))
    {x₀ : EuclideanQuadrant d} (hx₀ : x₀ ∈ C) (hx₀_pos : ∀ j : Fin d, 0 < x₀.1 j)
    {c : SingularChain k (EuclideanQuadrant d)}
    (hc : c ∈ familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C) k) :
    prismH k x₀ c ∈
      familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C) (k + 1) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun σ hσ => ?_
  rw [finsupp_single_eq_zsmul, map_zsmul, prismH_single]
  refine zsmul_mem (AddSubgroup.sum_mem _ fun m _ => ?_) (c σ)
  exact zsmul_mem
    (single_mem_familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C)
      ⟨isTransversallySmooth_prismSimplex hx₀_pos (hc σ hσ).1 m,
        prismSimplex_range_subset hC_conv hx₀ (hc σ hσ).2 m⟩ 1) _

-- Prism face identities!
lemma degenIdx_val {k : ℕ} (m : Fin (k + 1)) (a : Fin (k + 2)) :
    (degenIdx k m a).1 = if a.1 ≤ m.1 then a.1 else a.1 - 1 := by
  dsimp [degenIdx]
  split_ifs <;> rfl

lemma succAbove_val {k : ℕ} (i : Fin (k + 2)) (a : Fin (k + 1)) :
    (i.succAbove a).1 = if a.1 < i.1 then a.1 else a.1 + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

lemma degenMap_comp_faceMap_eq_id_left {k : ℕ} (m : Fin (k + 1)) :
    (degenMap k m).comp (faceMap k m.castSucc) = ContinuousMap.id (StdSimplex k) := by
  rw [degenMap, affineSimplexMap_comp_faceMap, ← affineSimplexMap_id]
  congr 1; funext a
  apply congrArg stdSimplexVertex
  apply Fin.ext
  rw [degenIdx_val, succAbove_val]
  simp only [Fin.val_castSucc]
  split_ifs <;> omega

lemma degenMap_comp_faceMap_eq_id_right {k : ℕ} (m : Fin (k + 1)) :
    (degenMap k m).comp (faceMap k m.succ) = ContinuousMap.id (StdSimplex k) := by
  rw [degenMap, affineSimplexMap_comp_faceMap, ← affineSimplexMap_id]
  congr 1; funext a
  apply congrArg stdSimplexVertex
  apply Fin.ext
  rw [degenIdx_val, succAbove_val]
  simp only [Fin.val_succ]
  split_ifs <;> omega

lemma prismTime_comp_faceMap {k : ℕ} (m : Fin (k + 1)) (i : Fin (k + 2)) (t : StdSimplex k) :
    prismTime k m (faceMap k i t) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => m.1 < (i.succAbove a).1), t.1 a := by
  dsimp [prismTime]
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ i]
  have hface_i : (faceMap k i t).1 i = 0 := by
    rw [faceMap_eq_affineSimplexMap, affineSimplexMap_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : i ≠ i.succAbove a := (Fin.succAbove_ne i a).symm
    simp [stdSimplexVertex, hne]
  have hface_sa : ∀ a : Fin (k + 1), (faceMap k i t).1 (i.succAbove a) = t.1 a := by
    intro a
    rw [faceMap_eq_affineSimplexMap, affineSimplexMap_apply]
    simp only [stdSimplexVertex]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have hne : i.succAbove a ≠ i.succAbove b :=
        fun h => hba (Fin.succAbove_right_injective h).symm
      simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp [hface_i, hface_sa]

lemma prismSimplex_face_zero_left {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex k, EuclideanQuadrant d)) :
    (prismSimplex (0 : Fin (k + 1)) x₀ σ).comp (faceMap k 0) =
      ContinuousMap.const (StdSimplex k) x₀ := by
  ext t j
  have ht : prismTime k (0 : Fin (k + 1)) (faceMap k 0 t) = 1 := by
    rw [prismTime_comp_faceMap]
    have hfilt : Finset.univ.filter
        (fun a : Fin (k + 1) => (0 : Fin (k + 1)).1 < ((0 : Fin (k + 2)).succAbove a).1) =
        Finset.univ := by
      ext a
      simp
    rw [hfilt, t.2.2]
  change (1 - prismTime k 0 (faceMap k 0 t)) * (σ (degenMap k 0 (faceMap k 0 t))).1 j +
      prismTime k 0 (faceMap k 0 t) * x₀.1 j = x₀.1 j
  rw [ht]; ring

lemma prismSimplex_face_last_right {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex k, EuclideanQuadrant d)) :
    (prismSimplex (Fin.last k) x₀ σ).comp (faceMap k (Fin.last (k + 1))) = σ := by
  ext t j
  have ht : prismTime k (Fin.last k) (faceMap k (Fin.last (k + 1)) t) = 0 := by
    rw [prismTime_comp_faceMap]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hlt := (Finset.mem_filter.mp ha).2
    simp only [Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] at hlt
    omega
  have hd : degenMap k (Fin.last k) (faceMap k (Fin.last (k + 1)) t) = t := by
    have := degenMap_comp_faceMap_eq_id_right (Fin.last k)
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hlast] at this
    exact congrFun (congrArg DFunLike.coe this) t
  change (1 - prismTime k (Fin.last k) (faceMap k (Fin.last (k + 1)) t)) *
      (σ (degenMap k (Fin.last k) (faceMap k (Fin.last (k + 1)) t))).1 j +
      prismTime k (Fin.last k) (faceMap k (Fin.last (k + 1)) t) * x₀.1 j = (σ t).1 j
  rw [ht, hd]; ring

lemma prismSimplex_face_interior_diag {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex (k + 1), EuclideanQuadrant d)) (m : Fin (k + 1)) :
    (prismSimplex m.castSucc x₀ σ).comp (faceMap (k + 1) m.castSucc.succ) =
      (prismSimplex m.succ x₀ σ).comp (faceMap (k + 1) m.succ.castSucc) := by
  ext t j
  have hd1 : degenMap (k + 1) m.castSucc (faceMap (k + 1) m.castSucc.succ t) = t :=
    congrFun (congrArg DFunLike.coe (degenMap_comp_faceMap_eq_id_right m.castSucc)) t
  have hd2 : degenMap (k + 1) m.succ (faceMap (k + 1) m.succ.castSucc t) = t :=
    congrFun (congrArg DFunLike.coe (degenMap_comp_faceMap_eq_id_left m.succ)) t
  have ht : prismTime (k + 1) m.castSucc (faceMap (k + 1) m.castSucc.succ t) =
      prismTime (k + 1) m.succ (faceMap (k + 1) m.succ.castSucc t) := by
    rw [prismTime_comp_faceMap, prismTime_comp_faceMap]
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    rw [succAbove_val, succAbove_val]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  change (1 - prismTime (k + 1) m.castSucc (faceMap (k + 1) m.castSucc.succ t)) *
      (σ (degenMap (k + 1) m.castSucc (faceMap (k + 1) m.castSucc.succ t))).1 j +
      prismTime (k + 1) m.castSucc (faceMap (k + 1) m.castSucc.succ t) * x₀.1 j =
    (1 - prismTime (k + 1) m.succ (faceMap (k + 1) m.succ.castSucc t)) *
      (σ (degenMap (k + 1) m.succ (faceMap (k + 1) m.succ.castSucc t))).1 j +
      prismTime (k + 1) m.succ (faceMap (k + 1) m.succ.castSucc t) * x₀.1 j
  rw [hd1, hd2, ht]

lemma prismSimplex_face_offdiag_lt {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex (k + 1), EuclideanQuadrant d))
    (m : Fin (k + 1)) (i : Fin (k + 2)) (h : i.1 ≤ m.1) :
    (prismSimplex m.succ x₀ σ).comp (faceMap (k + 1) i.castSucc) =
      prismSimplex m x₀ (σ.comp (faceMap k i)) := by
  ext t j
  have ht : prismTime (k + 1) m.succ (faceMap (k + 1) i.castSucc t) = prismTime k m t := by
    rw [prismTime_comp_faceMap]
    dsimp [prismTime]
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    rw [succAbove_val]
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  have hd : (degenMap (k + 1) m.succ).comp (faceMap (k + 1) i.castSucc) =
      (faceMap k i).comp (degenMap k m) := by
    rw [degenMap, affineSimplexMap_comp_faceMap, faceMap_eq_affineSimplexMap, degenMap,
      affineSimplexMap_comp]
    congr 1; funext a
    rw [affineSimplexMap_vertex]
    apply congrArg stdSimplexVertex
    apply Fin.ext
    change (degenIdx (k + 1) m.succ (i.castSucc.succAbove a)).1 = (i.succAbove (degenIdx k m a)).1
    rw [degenIdx_val, succAbove_val, succAbove_val, degenIdx_val]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hdt : degenMap (k + 1) m.succ (faceMap (k + 1) i.castSucc t) =
      faceMap k i (degenMap k m t) := congrFun (congrArg DFunLike.coe hd) t
  change (1 - prismTime (k + 1) m.succ (faceMap (k + 1) i.castSucc t)) *
      (σ (degenMap (k + 1) m.succ (faceMap (k + 1) i.castSucc t))).1 j +
      prismTime (k + 1) m.succ (faceMap (k + 1) i.castSucc t) * x₀.1 j =
    (1 - prismTime k m t) * (σ (faceMap k i (degenMap k m t))).1 j + prismTime k m t * x₀.1 j
  rw [ht, hdt]

lemma prismSimplex_face_offdiag_gt {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (σ : C(StdSimplex (k + 1), EuclideanQuadrant d))
    (m : Fin (k + 1)) (i : Fin (k + 2)) (h : m.1 < i.1) :
    (prismSimplex m.castSucc x₀ σ).comp (faceMap (k + 1) i.succ) =
      prismSimplex m x₀ (σ.comp (faceMap k i)) := by
  ext t j
  have ht : prismTime (k + 1) m.castSucc (faceMap (k + 1) i.succ t) = prismTime k m t := by
    rw [prismTime_comp_faceMap]
    dsimp [prismTime]
    refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
    rw [succAbove_val]
    simp only [Fin.val_succ]
    split_ifs <;> omega
  have hd : (degenMap (k + 1) m.castSucc).comp (faceMap (k + 1) i.succ) =
      (faceMap k i).comp (degenMap k m) := by
    rw [degenMap, affineSimplexMap_comp_faceMap, faceMap_eq_affineSimplexMap, degenMap,
      affineSimplexMap_comp]
    congr 1; funext a
    rw [affineSimplexMap_vertex]
    apply congrArg stdSimplexVertex
    apply Fin.ext
    change (degenIdx (k + 1) m.castSucc (i.succ.succAbove a)).1 = (i.succAbove (degenIdx k m a)).1
    rw [degenIdx_val, succAbove_val, succAbove_val, degenIdx_val]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  have hdt : degenMap (k + 1) m.castSucc (faceMap (k + 1) i.succ t) =
      faceMap k i (degenMap k m t) := congrFun (congrArg DFunLike.coe hd) t
  change (1 - prismTime (k + 1) m.castSucc (faceMap (k + 1) i.succ t)) *
      (σ (degenMap (k + 1) m.castSucc (faceMap (k + 1) i.succ t))).1 j +
      prismTime (k + 1) m.castSucc (faceMap (k + 1) i.succ t) * x₀.1 j =
    (1 - prismTime k m t) * (σ (faceMap k i (degenMap k m t))).1 j + prismTime k m t * x₀.1 j
  rw [ht, hdt]

lemma singularBoundary_prismH_zero {d : ℕ} (x₀ : EuclideanQuadrant d)
    (c : SingularChain 0 (EuclideanQuadrant d)) :
    singularBoundary 0 (EuclideanQuadrant d) (prismH 0 x₀ c) = ptMap 0 x₀ c - c := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by
    simp only [map_add, ha, hb]; abel) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul, ← smul_sub]
  congr 1
  rw [prismH_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_zsmul, singularBoundary_single,
    Fin.sum_univ_two, ptMap_single]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
  rw [prismSimplex_face_zero_left,
    show (0 : Fin 1) = Fin.last 0 from rfl,
    show (1 : Fin 2) = Fin.last 1 from rfl,
    prismSimplex_face_last_right, sub_eq_add_neg]

lemma singularBoundary_prismH_succ {d k : ℕ} (x₀ : EuclideanQuadrant d)
    (c : SingularChain (k + 1) (EuclideanQuadrant d)) :
    singularBoundary (k + 1) (EuclideanQuadrant d) (prismH (k + 1) x₀ c) +
      prismH k x₀ (singularBoundary k (EuclideanQuadrant d) c) = ptMap (k + 1) x₀ c - c := by
  refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by
    simp only [map_add] at ha hb ⊢
    have := congrArg₂ (· + ·) ha hb; convert this using 1 <;> abel) ?_
  intro σ z
  rw [finsupp_single_eq_zsmul]
  simp only [map_zsmul, ← smul_add, ← smul_sub]
  congr 1
  rw [prismH_single, singularBoundary_single, ptMap_single, map_sum, map_sum]
  simp_rw [map_zsmul, singularBoundary_single, prismH_single, Finset.smul_sum, smul_smul]
  -- Define F(m, i) = (-1)^(m + i) • single ((H_m σ) ∘ face_i) 1 on Fin (k + 2) × Fin (k + 3)
  let F : Fin (k + 2) × Fin (k + 3) → SingularChain (k + 1) (EuclideanQuadrant d) := fun p =>
    ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
      Finsupp.single ((prismSimplex p.1 x₀ σ).comp (faceMap (k + 1) p.2)) (1 : ℤ)
  have hLHS1 :
      (∑ m : Fin (k + 2), ∑ i : Fin (k + 3),
        ((-1 : ℤ) ^ (m : ℕ) * (-1 : ℤ) ^ (i : ℕ)) •
          Finsupp.single ((prismSimplex m x₀ σ).comp (faceMap (k + 1) i)) (1 : ℤ)) =
      ∑ p : Fin (k + 2) × Fin (k + 3), F p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [F, pow_add]
  rw [hLHS1]
  -- Partition Fin (k + 2) × Fin (k + 3) into 4 disjoint sets:
  -- D1 = {p | p.2.1 = p.1.1}, D2 = {p | p.2.1 = p.1.1 + 1},
  -- O1 = {p | p.2.1 < p.1.1}, O2 = {p | p.1.1 + 1 < p.2.1}
  let D : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun p => p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1
  let O : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun p => ¬ (p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1)]
  change (∑ p ∈ D, F p + ∑ p ∈ O, F p) + _ = _
  -- Step A: Show ∑ p ∈ D, F p = single (const x₀) 1 - single σ 1 (telescoping sum!)
  have hD : ∑ p ∈ D, F p =
      Finsupp.single (ContinuousMap.const (StdSimplex (k + 1)) x₀) (1 : ℤ) -
        Finsupp.single σ (1 : ℤ) := by
    let D₁ := Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1
    let D₂ := Finset.univ.filter fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1 + 1
    have hD_eq : D = D₁ ∪ D₂ := by
      ext p; simp [D, D₁, D₂]
    have hD_disj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    rw [hD_eq, Finset.sum_union hD_disj]
    have hD₁ : ∑ p ∈ D₁, F p = ∑ m : Fin (k + 2), F (m, m.castSucc) := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Fin.ext (by simp [h1, h2, heq]))
      · intro m _
        exact ⟨(m, m.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        congr 1; ext <;> simp [h1]
    have hD₂ : ∑ p ∈ D₂, F p = ∑ m : Fin (k + 2), F (m, m.succ) := by
      refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (Fin.ext (by simp [h1, h2, heq]))
      · intro m _
        exact ⟨(m, m.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        congr 1; ext <;> simp [h1]
    rw [hD₁, hD₂]
    rw [Fin.sum_univ_succ (f := fun m : Fin (k + 2) => F (m, m.castSucc))]
    rw [Fin.sum_univ_castSucc (f := fun m : Fin (k + 2) => F (m, m.succ))]
    have hfirst : F (0, (0 : Fin (k + 2)).castSucc) =
        Finsupp.single (ContinuousMap.const (StdSimplex (k + 1)) x₀) (1 : ℤ) := by
      simp only [F, Fin.val_zero, add_zero, pow_zero, one_zsmul, Fin.castSucc_zero,
        prismSimplex_face_zero_left]
    have hlast : F (Fin.last (k + 1), (Fin.last (k + 1)).succ) = -Finsupp.single σ (1 : ℤ) := by
      have hsucc : (Fin.last (k + 1)).succ = Fin.last (k + 2) := by ext; simp
      have hpow : (-1 : ℤ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 2) : ℕ)) = -1 := by
        have : (Fin.last (k + 1) : ℕ) + (Fin.last (k + 2) : ℕ) = 2 * (k + 1) + 1 := by
          simp; omega
        rw [this, pow_add, pow_mul]; norm_num
      simp only [F, hsucc, hpow, neg_one_zsmul, prismSimplex_face_last_right]
    have hcancel :
        (∑ m : Fin (k + 1), F (m.succ, m.succ.castSucc)) +
          (∑ m : Fin (k + 1), F (m.castSucc, m.castSucc.succ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m _ => ?_
      have heven : (-1 : ℤ) ^ ((m.succ : ℕ) + (m.succ.castSucc : ℕ)) = 1 := by
        have : (m.succ : ℕ) + (m.succ.castSucc : ℕ) = 2 * (m.1 + 1) := by simp; omega
        rw [this, pow_mul]; norm_num
      have hodd : (-1 : ℤ) ^ ((m.castSucc : ℕ) + (m.castSucc.succ : ℕ)) = -1 := by
        have : (m.castSucc : ℕ) + (m.castSucc.succ : ℕ) = 2 * m.1 + 1 := by simp; omega
        rw [this, pow_add, pow_mul]; norm_num
      simp only [F, heven, hodd, one_zsmul, neg_one_zsmul, prismSimplex_face_interior_diag,
        add_neg_cancel]
    rw [hfirst, hlast]
    calc
      (Finsupp.single (ContinuousMap.const (StdSimplex (k + 1)) x₀) (1 : ℤ) +
          ∑ m : Fin (k + 1), F (m.succ, m.succ.castSucc)) +
          ((∑ m : Fin (k + 1), F (m.castSucc, m.castSucc.succ)) + -Finsupp.single σ (1 : ℤ))
          = (Finsupp.single (ContinuousMap.const (StdSimplex (k + 1)) x₀) (1 : ℤ) -
              Finsupp.single σ (1 : ℤ)) +
            ((∑ m : Fin (k + 1), F (m.succ, m.succ.castSucc)) +
              (∑ m : Fin (k + 1), F (m.castSucc, m.castSucc.succ))) := by abel
      _ = Finsupp.single (ContinuousMap.const (StdSimplex (k + 1)) x₀) (1 : ℤ) -
            Finsupp.single σ (1 : ℤ) := by rw [hcancel, add_zero]
  -- Step B: Show ∑ p ∈ O, F p = -prismH k x₀ (∂ σ) via O ≃ Fin (k + 2) × Fin (k + 1)
  let G : Fin (k + 2) × Fin (k + 1) → SingularChain (k + 1) (EuclideanQuadrant d) := fun q =>
    ((-1 : ℤ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
      Finsupp.single (prismSimplex q.2 x₀ (σ.comp (faceMap k q.1))) (1 : ℤ)
  have hLHS2 :
      (∑ i : Fin (k + 2), ∑ m : Fin (k + 1),
        ((-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (m : ℕ)) •
          Finsupp.single (prismSimplex m x₀ (σ.comp (faceMap k i))) (1 : ℤ)) =
      ∑ q : Fin (k + 2) × Fin (k + 1), G q := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [G, pow_add]
  have hO : ∑ p ∈ O, F p = ∑ q : Fin (k + 2) × Fin (k + 1), (-G q) := by
    refine Finset.sum_bij
      (fun p hp =>
        if h : p.2.1 < p.1.1 then
          (⟨p.2.1, by omega⟩, ⟨p.1.1 - 1, by omega⟩)
        else
          (⟨p.2.1 - 1, by
            have := (Finset.mem_filter.mp hp).2
            omega⟩, ⟨p.1.1, by
            have := (Finset.mem_filter.mp hp).2
            omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      split_ifs at heq with ha hb <;>
        simp only [Prod.mk.injEq, Fin.ext_iff] at heq <;>
        ext <;> omega
    · intro q _
      by_cases hle : q.1.1 ≤ q.2.1
      · refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
        · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Fin.val_castSucc]; omega
        · have hlt : q.1.castSucc.1 < q.2.succ.1 := by simp; omega
          simp only [hlt, ↓reduceDIte]
          ext <;> simp
      · refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
        · simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
            Fin.val_castSucc]; omega
        · have hnot : ¬ (q.1.succ.1 < q.2.castSucc.1) := by simp; omega
          simp only [hnot, ↓reduceDIte]
          ext <;> simp
    · intro p hp
      have hO_mem := (Finset.mem_filter.mp hp).2
      split_ifs with hlt
      · let i : Fin (k + 2) := ⟨p.2.1, by omega⟩
        let m : Fin (k + 1) := ⟨p.1.1 - 1, by omega⟩
        change F p = -G (i, m)
        have hp1 : p.1 = m.succ := by ext; simp [m]; omega
        have hp2 : p.2 = i.castSucc := by ext; simp [i]
        have hle : i.1 ≤ m.1 := by simp [i, m]; omega
        simp only [F, G, hp1, hp2, prismSimplex_face_offdiag_lt x₀ σ m i hle, ← neg_smul]
        congr 1
        have hexp : (m.succ : ℕ) + (i.castSucc : ℕ) = ((i : ℕ) + (m : ℕ)) + 1 := by
          simp; omega
        rw [hexp, pow_succ]; ring
      · let i : Fin (k + 2) := ⟨p.2.1 - 1, by omega⟩
        let m : Fin (k + 1) := ⟨p.1.1, by omega⟩
        change F p = -G (i, m)
        have hp1 : p.1 = m.castSucc := by ext; simp [m]
        have hp2 : p.2 = i.succ := by ext; simp [i]; omega
        have hgt : m.1 < i.1 := by simp [i, m]; omega
        simp only [F, G, hp1, hp2, prismSimplex_face_offdiag_gt x₀ σ m i hgt, ← neg_smul]
        congr 1
        have hexp : (m.castSucc : ℕ) + (i.succ : ℕ) = ((i : ℕ) + (m : ℕ)) + 1 := by
          simp; omega
        rw [hexp, pow_succ]; ring
  rw [hD, hLHS2, hO, Finset.sum_neg_distrib]
  abel

/-- **Step 1 of 5-Step Induction**: Convex open base case in `EuclideanQuadrant d`! -/
theorem isQuasiIso_convex_open {d : ℕ} {C : Set (EuclideanQuadrant d)}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' C)) :
    IsQuasiIso
      (familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict C))
      (familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict C)) := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀C, hx₀_pos⟩ := exists_pos_mem_of_isOpen_nonempty hC_open hne
    refine ⟨fun _ c hc σ hσ => ⟨trivial, (hc σ hσ).2⟩, ?_, ?_⟩
    · -- Surjectivity (6 lines!)
      intro k z ⟨hz_mem, hz_cyc⟩
      cases k with
      | zero =>
        refine ⟨ptMap 0 x₀ z, ⟨ptMap_mem_trans hx₀C hx₀_pos z, trivial⟩,
          -prismH 0 x₀ z, neg_mem (prismH_mem_all hC_conv hx₀C hz_mem), ?_⟩
        rw [map_neg, singularBoundary_prismH_zero]; abel
      | succ k' =>
        have hdz : singularBoundary k' (EuclideanQuadrant d) z = 0 := hz_cyc
        refine ⟨ptMap (k' + 1) x₀ z, ⟨ptMap_mem_trans hx₀C hx₀_pos z, ?_⟩,
          -prismH (k' + 1) x₀ z, neg_mem (prismH_mem_all hC_conv hx₀C hz_mem), ?_⟩
        · change singularBoundary k' _ (ptMap (k' + 1) x₀ z) = 0
          rw [singularBoundary_ptMap, hdz, map_zero]
        · have hhom := singularBoundary_prismH_succ x₀ z
          rw [hdz, map_zero, add_zero] at hhom
          rw [map_neg, hhom]; abel
    · -- Injectivity (6 lines!)
      intro k w ⟨hw_mem, hw_cyc⟩ b hb hwb
      cases k with
      | zero =>
        refine ⟨ptMap 1 x₀ b - prismH 0 x₀ w,
          sub_mem (ptMap_mem_trans hx₀C hx₀_pos b) (prismH_mem_trans hC_conv hx₀C hx₀_pos hw_mem),
          ?_⟩
        rw [map_sub, singularBoundary_ptMap, ← hwb, singularBoundary_prismH_zero]; abel
      | succ k' =>
        have hdw : singularBoundary k' (EuclideanQuadrant d) w = 0 := hw_cyc
        refine ⟨ptMap (k' + 2) x₀ b - prismH (k' + 1) x₀ w,
          sub_mem (ptMap_mem_trans hx₀C hx₀_pos b) (prismH_mem_trans hC_conv hx₀C hx₀_pos hw_mem),
          ?_⟩
        have hhom := singularBoundary_prismH_succ x₀ w
        rw [hdw, map_zero, add_zero] at hhom
        rw [map_sub, singularBoundary_ptMap, ← hwb, hhom]; abel
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine ⟨fun _ c hc σ hσ => ⟨trivial, (hc σ hσ).2⟩, ?_, ?_⟩
    · intro k z ⟨hz, _⟩
      rw [familySubgroup_restrict_empty] at hz
      have hz0 : z = 0 := AddSubgroup.mem_bot.mp hz
      subst hz0
      exact ⟨0, ⟨zero_mem _, zero_mem _⟩, 0, zero_mem _, by simp⟩
    · intro k w ⟨hw, _⟩ _ _ _
      rw [familySubgroup_restrict_empty] at hw
      have hw0 : w = 0 := AddSubgroup.mem_bot.mp hw
      subst hw0
      exact ⟨0, zero_mem _, by simp⟩

/-! ### Section 10: Compact Exhaustion, Chart Transport, 5-Step Induction, and `OMA.solution` -/

/-- Compact exhaustion: if `W` is covered by open sets `B i ⊆ W` and `F ≤ G` is a
quasi-isomorphism on every finite union `⋃ i ∈ s, B i`, then it is a quasi-isomorphism on `W`! -/
theorem isQuasiIso_of_open_cover {X ι : Type*} [TopologicalSpace X]
    {F G : SimplexFamily X} (hFG : ∀ {k} {σ : C(StdSimplex k, X)}, F.mem σ → G.mem σ)
    {W : Set X} (B : ι → Set X)
    (hB_open : ∀ i, IsOpen (B i)) (hB_sub : ∀ i, B i ⊆ W) (hW_cov : W ⊆ ⋃ i, B i)
    (hfin : ∀ s : Finset ι,
      IsQuasiIso (familySubgroup (F.restrict (⋃ i ∈ s, B i)))
        (familySubgroup (G.restrict (⋃ i ∈ s, B i)))) :
    IsQuasiIso (familySubgroup (F.restrict W)) (familySubgroup (G.restrict W)) := by
  have hcover_chain : ∀ {k : ℕ} {c : SingularChain k X},
      c ∈ familySubgroup (G.restrict W) k →
      ∃ s : Finset ι, c ∈ familySubgroup (G.restrict (⋃ i ∈ s, B i)) k := by
    intro k c hc
    have hK_comp : IsCompact (⋃ σ ∈ c.support, Set.range σ) :=
      c.support.isCompact_biUnion fun σ _ => by
        rw [← Set.image_univ]
        exact (isCompact_iff_isCompact_univ.mp
          (isCompact_stdSimplex ℝ (Fin (k + 1)))).image σ.continuous
    have hK_sub : (⋃ σ ∈ c.support, Set.range σ) ⊆ ⋃ i, B i := by
      refine Set.iUnion₂_subset fun σ hσ => (hc σ hσ).2.trans hW_cov
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover B hB_open hK_sub
    refine ⟨s, fun σ hσ => ⟨(hc σ hσ).1, ?_⟩⟩
    exact (Set.subset_biUnion_of_mem hσ).trans hs
  have hsub_W : ∀ (s : Finset ι), (⋃ i ∈ s, B i) ⊆ W := fun s =>
    Set.iUnion₂_subset fun i _ => hB_sub i
  refine ⟨fun _ c hc σ hσ => ⟨hFG (hc σ hσ).1, (hc σ hσ).2⟩, ?_, ?_⟩
  · intro k z ⟨hz_mem, hz_cyc⟩
    obtain ⟨s, hs⟩ := hcover_chain hz_mem
    obtain ⟨w, hw, b, hb, hzw⟩ := (hfin s).2.1 k z ⟨hs, hz_cyc⟩
    refine ⟨w, ⟨fun σ hσ => ⟨(hw.1 σ hσ).1, (hw.1 σ hσ).2.trans (hsub_W s)⟩, hw.2⟩,
      b, fun σ hσ => ⟨(hb σ hσ).1, (hb σ hσ).2.trans (hsub_W s)⟩, hzw⟩
  · intro k w ⟨hw_mem, hw_cyc⟩ b hb hwb
    obtain ⟨s₁, hs₁⟩ := hcover_chain (fun σ hσ => ⟨hFG (hw_mem σ hσ).1, (hw_mem σ hσ).2⟩)
    obtain ⟨s₂, hs₂⟩ := hcover_chain hb
    classical
    let s := s₁ ∪ s₂
    have hw_s : w ∈ familySubgroup (F.restrict (⋃ i ∈ s, B i)) k := fun σ hσ =>
      ⟨(hw_mem σ hσ).1,
        (hs₁ σ hσ).2.trans (Set.biUnion_subset_biUnion_left Finset.subset_union_left)⟩
    have hb_s : b ∈ familySubgroup (G.restrict (⋃ i ∈ s, B i)) (k + 1) := fun σ hσ =>
      ⟨(hb σ hσ).1, (hs₂ σ hσ).2.trans (Set.biUnion_subset_biUnion_left Finset.subset_union_right)⟩
    obtain ⟨a, ha, hwa⟩ := (hfin s).2.2 k w ⟨hw_s, hw_cyc⟩ b hb_s hwb
    exact ⟨a, fun σ hσ => ⟨(ha σ hσ).1, (ha σ hσ).2.trans (hsub_W s)⟩, hwa⟩

/-- **Step 2**: Any finite union of convex open sets in `EuclideanQuadrant d`. -/
theorem isQuasiIso_finset_union_convex_open {d : ℕ} :
    ∀ (n : ℕ) {ι : Type*} (s : Finset ι) (_hs : s.card = n)
      (C : ι → Set (EuclideanQuadrant d)),
      (∀ i ∈ s, IsOpen (C i)) →
      (∀ i ∈ s, Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' C i)) →
      IsQuasiIso
        (familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict (⋃ i ∈ s, C i)))
        (familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict (⋃ i ∈ s, C i)))
  | 0, _, s, hs, C, _, _ => by
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    simpa using isQuasiIso_convex_open (d := d) isOpen_empty (by simp [convex_empty])
  | n + 1, ι, s, hs, C, hopen, hconv => by
    classical
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    let s' := s.erase a
    have hs'_card : s'.card = n := by
      rw [Finset.card_erase_of_mem ha, hs]; omega
    have hunion : (⋃ i ∈ s, C i) = (⋃ i ∈ s', C i) ∪ C a := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, s', Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases hia : i = a
        · exact Or.inr (hia ▸ hxi)
        · exact Or.inl ⟨i, ⟨hia, hi⟩, hxi⟩
      · rintro (⟨i, ⟨_, hi⟩, hxi⟩ | hxa)
        · exact ⟨i, hi, hxi⟩
        · exact ⟨a, ha, hxa⟩
    rw [hunion]
    have hU_open : IsOpen (⋃ i ∈ s', C i) :=
      isOpen_biUnion fun i hi => hopen i (Finset.mem_of_mem_erase hi)
    have hV_open : IsOpen (C a) := hopen a ha
    have hqU := isQuasiIso_finset_union_convex_open n s' hs'_card C
      (fun i hi => hopen i (Finset.mem_of_mem_erase hi))
      (fun i hi => hconv i (Finset.mem_of_mem_erase hi))
    have hqV := isQuasiIso_convex_open hV_open (hconv a ha)
    have hI_eq : (⋃ i ∈ s', C i) ∩ C a = ⋃ i ∈ s', (C i ∩ C a) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      exact ⟨fun ⟨⟨i, hi, h1⟩, h2⟩ => ⟨i, hi, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ => ⟨⟨i, hi, h1⟩, h2⟩⟩
    have hqI : IsQuasiIso
        (familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict ((⋃ i ∈ s', C i) ∩ C a)))
        (familySubgroup
          ((allSimplices (EuclideanQuadrant d)).restrict ((⋃ i ∈ s', C i) ∩ C a))) := by
      rw [hI_eq]
      refine isQuasiIso_finset_union_convex_open n s' hs'_card (fun i => C i ∩ C a)
        (fun i hi => (hopen i (Finset.mem_of_mem_erase hi)).inter hV_open)
        (fun i hi => ?_)
      rw [Set.image_inter Subtype.val_injective]
      exact (hconv i (Finset.mem_of_mem_erase hi)).inter (hconv a ha)
    exact isQuasiIso_union_open (fun _ => trivial) hU_open hV_open hqU hqV hqI

/-- **Step 3 of 5-Step Induction**: Arbitrary open subset `W ⊆ EuclideanQuadrant d`! -/
theorem isQuasiIso_open_quadrant {d : ℕ} {W : Set (EuclideanQuadrant d)} (hW : IsOpen W) :
    IsQuasiIso
      (familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict W))
      (familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W)) := by
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hW
  have hrad : ∀ x : W, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1.1 r ⊆ V := fun x =>
    Metric.isOpen_iff.mp hV_open x.1.1 (by
      have hx' : x.1 ∈ (Subtype.val : EuclideanQuadrant d → _) ⁻¹' V := by rw [hV_eq]; exact x.2
      exact hx')
  choose rad hrad_pos hrad_sub using hrad
  let B : W → Set (EuclideanQuadrant d) := fun x =>
    (Subtype.val : EuclideanQuadrant d → _) ⁻¹' Metric.ball x.1.1 (rad x)
  have hB_open : ∀ x : W, IsOpen (B x) := fun x =>
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hB_sub : ∀ x : W, B x ⊆ W := fun x y hy => by
    rw [← hV_eq]; exact hrad_sub x hy
  have hB_conv : ∀ x : W, Convex ℝ ((Subtype.val : EuclideanQuadrant d → _) '' B x) := by
    intro x
    have : (Subtype.val : EuclideanQuadrant d → _) '' B x =
        Metric.ball x.1.1 (rad x) ∩ {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ y i} := by
      ext y
      simp only [B, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.2⟩
      · rintro ⟨hy, hyQ⟩; exact ⟨⟨y, hyQ⟩, hy, rfl⟩
    rw [this]
    exact (convex_ball x.1.1 (rad x)).inter EuclideanQuadrant.convex
  have hW_cov : W ⊆ ⋃ x : W, B x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrad_pos ⟨y, hy⟩)⟩
  exact isQuasiIso_of_open_cover (fun _ => trivial) B hB_open hB_sub hW_cov fun s =>
    isQuasiIso_finset_union_convex_open s.card s rfl B (fun i _ => hB_open i) (fun i _ => hB_conv i)

/-- **Step 4a (Chart Transport)**: Open subset `U ⊆ e.source` of a chart domain on `X`. -/
theorem isQuasiIso_of_subset_chart {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X]
    {e : OpenPartialHomeomorph X (EuclideanQuadrant d)}
    (he : e ∈ atlas (EuclideanQuadrant d) X)
    {U : Set X} (hU_open : IsOpen U) (hU_sub : U ⊆ e.source) :
    IsQuasiIso
      (familySubgroup ((transSimplices d X).restrict U))
      (familySubgroup ((allSimplices X).restrict U)) := by
  classical
  let W : Set (EuclideanQuadrant d) := e.symm ⁻¹' U ∩ e.target
  have hW_open : IsOpen W := by
    have := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
    simpa [W, Set.inter_comm] using this
  have hqW := isQuasiIso_open_quadrant hW_open
  -- Define pushforward and pullback chain homomorphisms between C_*(X) and C_*(Q_d)
  let pushSimp : ∀ {k : ℕ} (σ : C(StdSimplex k, X)),
      Set.range σ ⊆ e.source → C(StdSimplex k, EuclideanQuadrant d) :=
    fun σ h => ⟨fun p => e (σ p), e.continuousOn.comp_continuous σ.continuous (fun p => h ⟨p, rfl⟩)⟩
  let pullSimp : ∀ {k : ℕ} (τ : C(StdSimplex k, EuclideanQuadrant d)),
      Set.range τ ⊆ e.target → C(StdSimplex k, X) :=
    fun τ h => ⟨fun p => e.symm (τ p),
      e.continuousOn_symm.comp_continuous τ.continuous (fun p => h ⟨p, rfl⟩)⟩
  let pushChain : ∀ k : ℕ, SingularChain k X →+ SingularChain k (EuclideanQuadrant d) := fun k =>
    (Finsupp.lsum ℤ fun σ : C(StdSimplex k, X) =>
      LinearMap.toSpanSingleton ℤ (SingularChain k (EuclideanQuadrant d))
        (if h : Set.range σ ⊆ e.source then Finsupp.single (pushSimp σ h) (1 : ℤ) else 0))
      |>.toAddMonoidHom
  let pullChain : ∀ k : ℕ, SingularChain k (EuclideanQuadrant d) →+ SingularChain k X := fun k =>
    (Finsupp.lsum ℤ fun τ : C(StdSimplex k, EuclideanQuadrant d) =>
      LinearMap.toSpanSingleton ℤ (SingularChain k X)
        (if h : Set.range τ ⊆ e.target then Finsupp.single (pullSimp τ h) (1 : ℤ) else 0))
      |>.toAddMonoidHom
  have hpush_single : ∀ {k} (σ : C(StdSimplex k, X)) (h : Set.range σ ⊆ e.source),
      pushChain k (Finsupp.single σ 1) = Finsupp.single (pushSimp σ h) 1 := by
    intro k σ h; simp [pushChain, h]
  have hpull_single : ∀ {k} (τ : C(StdSimplex k, EuclideanQuadrant d)) (h : Set.range τ ⊆ e.target),
      pullChain k (Finsupp.single τ 1) = Finsupp.single (pullSimp τ h) 1 := by
    intro k τ h; simp [pullChain, h]
  have hpush_W : ∀ {k} {c : SingularChain k X},
      c ∈ familySubgroup ((allSimplices X).restrict U) k →
      pushChain k c ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) k := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun σ hσ => ?_
    have hsrc : Set.range σ ⊆ e.source := (hc σ hσ).2.trans hU_sub
    rw [finsupp_single_eq_zsmul, map_zsmul, hpush_single σ hsrc]
    refine zsmul_mem
      (single_mem_familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W)
        ⟨trivial, ?_⟩ 1) (c σ)
    rintro _ ⟨p, rfl⟩
    have hpU : σ p ∈ U := (hc σ hσ).2 ⟨p, rfl⟩
    exact ⟨by change e.symm (e (σ p)) ∈ U; rwa [e.left_inv (hU_sub hpU)],
      e.map_source (hU_sub hpU)⟩
  have hpush_trans : ∀ {k} {c : SingularChain k X},
      c ∈ familySubgroup ((transSimplices d X).restrict U) k →
      pushChain k c ∈ familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict W) k := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun σ hσ => ?_
    have hsrc : Set.range σ ⊆ e.source := (hc σ hσ).2.trans hU_sub
    rw [finsupp_single_eq_zsmul, map_zsmul, hpush_single σ hsrc]
    refine zsmul_mem
      (single_mem_familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict W)
        ⟨?_, ?_⟩ 1) (c σ)
    · exact (isTransversallySmooth_iff_chart_comp he hsrc).mp (hc σ hσ).1
    · rintro _ ⟨p, rfl⟩
      have hpU : σ p ∈ U := (hc σ hσ).2 ⟨p, rfl⟩
      exact ⟨by change e.symm (e (σ p)) ∈ U; rwa [e.left_inv (hU_sub hpU)],
        e.map_source (hU_sub hpU)⟩
  have hpull_U : ∀ {k} {c : SingularChain k (EuclideanQuadrant d)},
      c ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) k →
      pullChain k c ∈ familySubgroup ((allSimplices X).restrict U) k := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun τ hτ => ?_
    have htgt : Set.range τ ⊆ e.target := (hc τ hτ).2.trans Set.inter_subset_right
    rw [finsupp_single_eq_zsmul, map_zsmul, hpull_single τ htgt]
    refine zsmul_mem
      (single_mem_familySubgroup ((allSimplices X).restrict U) ⟨trivial, ?_⟩ 1) (c τ)
    rintro _ ⟨p, rfl⟩
    exact ((hc τ hτ).2 ⟨p, rfl⟩).1
  have hpull_trans : ∀ {k} {c : SingularChain k (EuclideanQuadrant d)},
      c ∈ familySubgroup ((transSimplices d (EuclideanQuadrant d)).restrict W) k →
      pullChain k c ∈ familySubgroup ((transSimplices d X).restrict U) k := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine AddSubgroup.sum_mem _ fun τ hτ => ?_
    have htgt : Set.range τ ⊆ e.target := (hc τ hτ).2.trans Set.inter_subset_right
    have hsrc : Set.range (pullSimp τ htgt) ⊆ e.source := by
      rintro _ ⟨p, rfl⟩; exact e.map_target (htgt ⟨p, rfl⟩)
    rw [finsupp_single_eq_zsmul, map_zsmul, hpull_single τ htgt]
    refine zsmul_mem
      (single_mem_familySubgroup ((transSimplices d X).restrict U) ⟨?_, ?_⟩ 1) (c τ)
    · have hiff := isTransversallySmooth_iff_chart_comp he hsrc
      have heq : (⟨fun p => e (pullSimp τ htgt p),
          e.continuousOn.comp_continuous (pullSimp τ htgt).continuous (fun p => hsrc ⟨p, rfl⟩)⟩ :
          C(StdSimplex k, EuclideanQuadrant d)) = τ :=
        ContinuousMap.ext fun p => e.right_inv (htgt ⟨p, rfl⟩)
      exact hiff.mpr (heq.symm ▸ (hc τ hτ).1)
    · rintro _ ⟨p, rfl⟩
      exact ((hc τ hτ).2 ⟨p, rfl⟩).1
  have hpull_push : ∀ {k} {c : SingularChain k X},
      c ∈ familySubgroup ((allSimplices X).restrict U) k →
      pullChain k (pushChain k c) = c := by
    intro k c hc
    conv_lhs => rw [← Finsupp.sum_single c]
    conv_rhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hsrc : Set.range σ ⊆ e.source := (hc σ hσ).2.trans hU_sub
    have htgt : Set.range (pushSimp σ hsrc) ⊆ e.target := by
      rintro _ ⟨p, rfl⟩; exact e.map_source (hsrc ⟨p, rfl⟩)
    rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul, hpush_single σ hsrc, hpull_single _ htgt]
    congr 2
    ext p; exact e.left_inv (hsrc ⟨p, rfl⟩)
  have hpush_bd : ∀ {k} {c : SingularChain (k + 1) X},
      c ∈ familySubgroup ((allSimplices X).restrict U) (k + 1) →
      singularBoundary k (EuclideanQuadrant d) (pushChain (k + 1) c) =
        pushChain k (singularBoundary k X c) := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hsrc : Set.range σ ⊆ e.source := (hc σ hσ).2.trans hU_sub
    rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      hpush_single σ hsrc, singularBoundary_single, singularBoundary_single, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsrc_i : Set.range (σ.comp (faceMap k i)) ⊆ e.source := by
      rintro _ ⟨p, rfl⟩; exact hsrc ⟨faceMap k i p, rfl⟩
    rw [map_zsmul, hpush_single _ hsrc_i]
    rfl
  have hpull_bd : ∀ {k} {c : SingularChain (k + 1) (EuclideanQuadrant d)},
      c ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) (k + 1) →
      singularBoundary k X (pullChain (k + 1) c) =
        pullChain k (singularBoundary k (EuclideanQuadrant d) c) := by
    intro k c hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have htgt : Set.range τ ⊆ e.target := (hc τ hτ).2.trans Set.inter_subset_right
    rw [finsupp_single_eq_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
      hpull_single τ htgt, singularBoundary_single, singularBoundary_single, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have htgt_i : Set.range (τ.comp (faceMap k i)) ⊆ e.target := by
      rintro _ ⟨p, rfl⟩; exact htgt ⟨faceMap k i p, rfl⟩
    rw [map_zsmul, hpull_single _ htgt_i]
    rfl
  have hpush_cyc : ∀ {k} {z : SingularChain k X},
      z ∈ familySubgroup ((allSimplices X).restrict U) k → z ∈ singularCycles k X →
      pushChain k z ∈ singularCycles k (EuclideanQuadrant d) := by
    intro k z hz hzc
    cases k with
    | zero => trivial
    | succ k' =>
      change singularBoundary k' _ (pushChain (k' + 1) z) = 0
      rw [hpush_bd hz, show singularBoundary k' X z = 0 from hzc, map_zero]
  have hpull_cyc : ∀ {k} {z : SingularChain k (EuclideanQuadrant d)},
      z ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) k →
      z ∈ singularCycles k (EuclideanQuadrant d) →
      pullChain k z ∈ singularCycles k X := by
    intro k z hz hzc
    cases k with
    | zero => trivial
    | succ k' =>
      change singularBoundary k' X (pullChain (k' + 1) z) = 0
      rw [hpull_bd hz, show singularBoundary k' _ z = 0 from hzc, map_zero]
  refine ⟨fun _ c hc σ hσ => ⟨trivial, (hc σ hσ).2⟩, ?_, ?_⟩
  · -- Surjectivity transported from W
    intro k z ⟨hz_mem, hz_cyc⟩
    obtain ⟨wW, hwW, bW, hbW, hzw⟩ := hqW.2.1 k (pushChain k z)
      ⟨hpush_W hz_mem, hpush_cyc hz_mem hz_cyc⟩
    have hwW_all : wW ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) k :=
      fun τ hτ => ⟨trivial, (hwW.1 τ hτ).2⟩
    refine ⟨pullChain k wW, ⟨hpull_trans hwW.1, hpull_cyc hwW_all hwW.2⟩,
      pullChain (k + 1) bW, hpull_U hbW, ?_⟩
    rw [hpull_bd hbW, ← hzw, map_sub, hpull_push hz_mem]
  · -- Injectivity transported from W
    intro k w ⟨hw_mem, hw_cyc⟩ b hb hwb
    have hw_all : w ∈ familySubgroup ((allSimplices X).restrict U) k :=
      fun σ hσ => ⟨trivial, (hw_mem σ hσ).2⟩
    have hwbW : pushChain k w = singularBoundary k (EuclideanQuadrant d) (pushChain (k + 1) b) := by
      rw [hpush_bd hb, ← hwb]
    obtain ⟨aW, haW, hwaW⟩ := hqW.2.2 k (pushChain k w)
      ⟨hpush_trans hw_mem, hpush_cyc hw_all hw_cyc⟩ (pushChain (k + 1) b) (hpush_W hb) hwbW
    have haW_all : aW ∈ familySubgroup ((allSimplices (EuclideanQuadrant d)).restrict W) (k + 1) :=
      fun τ hτ => ⟨trivial, (haW τ hτ).2⟩
    refine ⟨pullChain (k + 1) aW, hpull_trans haW, ?_⟩
    rw [hpull_bd haW_all, ← hwaW, hpull_push hw_all]

/-- **Step 4b of 5-Step Induction**: Any finite union of chart domains on `X`! -/
theorem isQuasiIso_finset_union_charts {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X] :
    ∀ (n : ℕ) {ι : Type*} (s : Finset ι) (_hs : s.card = n)
      (E : ι → OpenPartialHomeomorph X (EuclideanQuadrant d)),
      (∀ i ∈ s, E i ∈ atlas (EuclideanQuadrant d) X) →
      IsQuasiIso
        (familySubgroup ((transSimplices d X).restrict (⋃ i ∈ s, (E i).source)))
        (familySubgroup ((allSimplices X).restrict (⋃ i ∈ s, (E i).source)))
  | 0, _, s, hs, E, _ => by
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    refine ⟨fun _ c hc σ hσ => ⟨trivial, (hc σ hσ).2⟩, ?_, ?_⟩
    · intro k z ⟨hz, _⟩
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        familySubgroup_restrict_empty] at hz
      have hz0 : z = 0 := AddSubgroup.mem_bot.mp hz
      subst hz0
      exact ⟨0, ⟨zero_mem _, zero_mem _⟩, 0, zero_mem _, by simp⟩
    · intro k w ⟨hw, _⟩ _ _ _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        familySubgroup_restrict_empty] at hw
      have hw0 : w = 0 := AddSubgroup.mem_bot.mp hw
      subst hw0
      exact ⟨0, zero_mem _, by simp⟩
  | n + 1, ι, s, hs, E, hE => by
    classical
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    let s' := s.erase a
    have hs'_card : s'.card = n := by
      rw [Finset.card_erase_of_mem ha, hs]; omega
    have hunion : (⋃ i ∈ s, (E i).source) = (⋃ i ∈ s', (E i).source) ∪ (E a).source := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, s', Finset.mem_erase]
      constructor
      · rintro ⟨i, hi, hxi⟩
        by_cases hia : i = a
        · exact Or.inr (hia ▸ hxi)
        · exact Or.inl ⟨i, ⟨hia, hi⟩, hxi⟩
      · rintro (⟨i, ⟨_, hi⟩, hxi⟩ | hxa)
        · exact ⟨i, hi, hxi⟩
        · exact ⟨a, ha, hxa⟩
    rw [hunion]
    have hU_open : IsOpen (⋃ i ∈ s', (E i).source) :=
      isOpen_biUnion fun i _ => (E i).open_source
    have hV_open : IsOpen (E a).source := (E a).open_source
    have hqU := isQuasiIso_finset_union_charts n s' hs'_card E
      (fun i hi => hE i (Finset.mem_of_mem_erase hi))
    have hqV := isQuasiIso_of_subset_chart (hE a ha) hV_open Set.Subset.rfl
    have hqI := isQuasiIso_of_subset_chart (hE a ha) (hU_open.inter hV_open) Set.inter_subset_right
    exact isQuasiIso_union_open (fun _ => trivial) hU_open hV_open hqU hqV hqI

/-- **Step 5 of 5-Step Induction**: Full smooth manifold with corners `X`! -/
theorem isQuasiIso_manifold (d : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X] :
    IsQuasiIso (transSubcomplex d X) (fun _ => ⊤) := by
  have h1 : IsQuasiIso
      (familySubgroup ((transSimplices d X).restrict Set.univ))
      (familySubgroup ((allSimplices X).restrict Set.univ)) := by
    let E : X → OpenPartialHomeomorph X (EuclideanQuadrant d) := fun x =>
      chartAt (EuclideanQuadrant d) x
    refine isQuasiIso_of_open_cover (fun _ => trivial) (fun x => (E x).source)
      (fun x => (E x).open_source) (fun _ => Set.subset_univ _) ?_ ?_
    · intro x _
      exact Set.mem_iUnion.mpr ⟨x, mem_chart_source (EuclideanQuadrant d) x⟩
    · intro s
      exact isQuasiIso_finset_union_charts s.card s rfl E
        (fun x _ => chart_mem_atlas (EuclideanQuadrant d) x)
  have hF : familySubgroup ((transSimplices d X).restrict Set.univ) = transSubcomplex d X := by
    funext k
    rw [familySubgroup_restrict_univ, transSubcomplex_eq_familySubgroup]
  have hG : familySubgroup ((allSimplices X).restrict Set.univ) = fun _ => ⊤ := by
    funext k
    rw [familySubgroup_restrict_univ, familySubgroup_allSimplices_eq_top]
  rwa [hF, hG] at h1

/-- Final translation from `IsQuasiIso` to `Function.Bijective (transHomologyMap d X k)`. -/
theorem bijective_transHomologyMap (d : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanQuadrant d) X]
    [IsManifold (modelWithCornersEuclideanQuadrant d) (⊤ : ℕ∞) X] (k : ℕ) :
    Function.Bijective (transHomologyMap d X k) := by
  have hq := isQuasiIso_manifold d X
  constructor
  · -- Injective
    rw [injective_iff_map_eq_zero]
    intro q hq0
    obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    change QuotientAddGroup.mk (⟨w, hw.2⟩ : singularCycles k X) = 0 at hq0
    rw [QuotientAddGroup.eq_zero_iff] at hq0
    obtain ⟨b, hwb⟩ := hq0
    obtain ⟨a, ha, hwa⟩ := hq.2.2 k w hw b trivial hwb.symm
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨a, ha, hwa.symm⟩
  · -- Surjective
    intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨w, hw, b, _, hzw⟩ := hq.2.1 k z ⟨trivial, hz⟩
    refine ⟨QuotientAddGroup.mk ⟨w, hw⟩, ?_⟩
    change QuotientAddGroup.mk (⟨w, hw.2⟩ : singularCycles k X) =
      QuotientAddGroup.mk (⟨z, hz⟩ : singularCycles k X)
    rw [QuotientAddGroup.eq]
    refine ⟨b, ?_⟩
    change singularBoundary k X b = -w + z
    rw [← hzw]; abel

end OMA.P_mo_384855

theorem OMA.solution : type_of% @OMA.S_mo_384855.main :=
  fun d X _ _ _ k => OMA.P_mo_384855.bijective_transHomologyMap d X k
