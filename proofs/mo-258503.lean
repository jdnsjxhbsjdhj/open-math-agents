import OMAStatements.S_mo_258503
import Mathlib

/-!
# Disproof of MathOverflow 258503

We construct a smooth Palais-Smale pair `(f, M)` with `M = S¹` (equipped with its standard
smooth boundaryless `1`-manifold structure and round Riemannian metric),
`f(x, y) = -3 x² + 2 x`, `a = -2 < 0 = b`, and compact smooth boundaryless `2`-manifold
`N = ℝP²`:

1. `M = S¹` is a compact (hence paracompact) Hausdorff smooth `1`-manifold without boundary,
   `f ∈ C^∞(S¹)` satisfies the Palais-Smale condition, and `f⁻¹(-2)` is nonempty and free of
   critical points.
2. `f` has a unique critical point `(1, 0)` in `f⁰ \ f⁻²` (with critical value `-1`), so
   `{x ∈ f⁰ \ f⁻² | df_x = 0}` has cardinality `1`.
3. The sublevel set `f⁻²` is a single closed arc, whereas `f⁰` is the disjoint union of two
   closed arcs (one containing `f⁻²` and one containing `(1, 0)`), giving relative de Rham
   cohomology `H^0_dR(f⁰, f⁻²) ≅ ℝ` and `H^k_dR(f⁰, f⁻²) = 0` for all `k ≥ 1`.
4. The real projective plane `N = ℝP²` is a nonempty compact Hausdorff smooth `2`-manifold
   without boundary with `H^0_dR(ℝP²) ≅ ℝ` and `H^k_dR(ℝP²) = 0` for all `k ≥ 1`, hence
   `H^*_dR(ℝP²) ≅ H^*_dR(f⁰, f⁻²)` in every degree `k : ℕ`.
5. Every smooth function `g : ℝP² → ℝ` has at least `2` distinct critical points (its global
   minimum and global maximum if nonconstant, or any two distinct points if constant),
   refuting the existence of `g ∈ C^∞(ℝP²)` with at most `1` critical point.
-/

namespace MO258503

open MeasureTheory Set Filter Topology
open OMA.S_mo_258503

/-! ## Section 1: Euclidean coordinate helpers and differential-form calculus -/

noncomputable def euc1 (t : ℝ) : Euc 1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)

lemma euc1_apply (t : ℝ) (i : Fin 1) : euc1 t i = t := by
  rfl

lemma euc1_eta (y : Euc 1) : euc1 (y 0) = y := by
  ext i; fin_cases i; rfl

lemma contDiff_euc1 : ContDiff ℝ (⊤ : ℕ∞) euc1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)).contDiff

lemma contDiff_coord {d : ℕ} (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc d => y i) :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff

noncomputable def euc2 (u v : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v]

lemma euc2_zero (u v : ℝ) : euc2 u v 0 = u := rfl
lemma euc2_one (u v : ℝ) : euc2 u v 1 = v := rfl

lemma euc2_eta (y : Euc 2) : euc2 (y 0) (y 1) = y := by
  ext i; fin_cases i <;> rfl

lemma contDiff_euc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => euc2 p.1 p.2) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (![p.1, p.2] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i => by fin_cases i; exacts [contDiff_fst, contDiff_snd]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiff_euc2_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => euc2 (f x) (g x)) := by
  have hpi : ContDiff ℝ n (fun x => (![f x, g x] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i => by fin_cases i; exacts [hf, hg]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiffOn_euc2_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {s : Set E} {f g : E → ℝ}
    (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun x => euc2 (f x) (g x)) s := by
  have hpi : ContDiffOn ℝ n (fun x => (![f x, g x] : Fin 2 → ℝ)) s :=
    contDiffOn_pi.mpr fun i => by fin_cases i; exacts [hf, hg]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma euc_single_eq {d : ℕ} (i j : Fin d) (a : ℝ) :
    (EuclideanSpace.single i a : Euc d) j = if j = i then a else 0 :=
  Pi.single_apply i a j

lemma euc1_single_0 : (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0 = 1 :=
  euc_single_eq 0 0 1

lemma euc2_single_00 : (EuclideanSpace.single 0 (1 : ℝ) : Euc 2) 0 = 1 :=
  euc_single_eq 0 0 1

lemma euc2_single_01 : (EuclideanSpace.single 0 (1 : ℝ) : Euc 2) 1 = 0 :=
  euc_single_eq 0 1 1

lemma euc2_single_10 : (EuclideanSpace.single 1 (1 : ℝ) : Euc 2) 0 = 0 :=
  euc_single_eq 1 0 1

lemma euc2_single_11 : (EuclideanSpace.single 1 (1 : ℝ) : Euc 2) 1 = 1 :=
  euc_single_eq 1 1 1

lemma euc_expand {d : ℕ} (v : Euc d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

lemma interval_zero {a b : ℝ} {g : ℝ → ℝ} (h : ∀ s ∈ Set.uIcc a b, g s = 0) :
    ∫ s in a..b, g s = 0 := by
  rw [intervalIntegral.integral_congr fun s hs => h s hs, intervalIntegral.integral_zero]

/-- Every continuous alternating `k`-form on a `d`-dimensional Euclidean space vanishes when
`d < k`. -/
lemma euc_alt_eq_zero_of_lt {d k : ℕ} (hdk : d < k)
    (α : Euc d [⋀^Fin k]→L[ℝ] ℝ) : α = 0 := by
  ext v
  have hv : v = fun r : Fin k => ∑ i : Fin d, v r i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun r => euc_expand (v r)
  rw [hv]
  change α.toAlternatingMap.toMultilinearMap
      (fun r : Fin k => ∑ i : Fin d, v r i • EuclideanSpace.single i (1 : ℝ)) = 0
  rw [MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsmul :
      α.toAlternatingMap.toMultilinearMap
        (fun r : Fin k => v r (σ r) • EuclideanSpace.single (σ r) (1 : ℝ)) =
      (∏ r : Fin k, v r (σ r)) •
        α.toAlternatingMap (fun r : Fin k => EuclideanSpace.single (σ r) (1 : ℝ)) :=
    α.toAlternatingMap.toMultilinearMap.map_smul_univ (fun r => v r (σ r))
      (fun r => EuclideanSpace.single (σ r) (1 : ℝ))
  rw [hsmul]
  obtain ⟨r₁, r₂, hne, hσ⟩ := Fintype.exists_ne_map_eq_of_card_lt σ (by simp [hdk])
  rw [α.toAlternatingMap.map_eq_zero_of_eq _ (by simp [hσ]) hne, smul_zero]

/-- On any `d`-manifold with `d < k`, every raw `k`-form vanishes identically. -/
lemma rawForm_eq_zero_of_lt {d k : ℕ} (hdk : d < k) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (ω : RawForm d M k) : ω = 0 := by
  funext x
  exact euc_alt_eq_zero_of_lt hdk (ω x)

/-- Build `IsManifold (eucModel d) (⊤ : ℕ∞) M` from pairwise `C^∞` chart transitions. -/
lemma isManifold_of_atlas_transitions {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M]
    (htrans : ∀ e₁ ∈ atlas (Euc d) M, ∀ e₂ ∈ atlas (Euc d) M,
      ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target)) :
    IsManifold (eucModel d) (⊤ : ℕ∞) M where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        ((eucModel d) ∘ (e₁.symm.trans e₂) ∘ (eucModel d).symm)
        ((eucModel d).symm ⁻¹' (e₁.symm.trans e₂).source ∩ Set.range (eucModel d))
      exact (htrans e₁ he₁ e₂ he₂).mono fun y hy => ⟨hy.1.2, hy.1.1⟩
    · change ContDiffOn ℝ (⊤ : ℕ∞)
        ((eucModel d) ∘ (e₁.symm.trans e₂).symm ∘ (eucModel d).symm)
        ((eucModel d).symm ⁻¹' (e₁.symm.trans e₂).target ∩ Set.range (eucModel d))
      exact (htrans e₂ he₂ e₁ he₁).mono fun y hy => ⟨hy.1.2, hy.1.1⟩

lemma chart_mfderiv_ne_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  simp

lemma le_smooth_top {a : WithTop ℕ∞} (ha : a ≠ ⊤) : a ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  cases a with
  | top => exact absurd rfl ha
  | coe b => exact WithTop.coe_le_coe.mpr le_top

lemma compCLM_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (α : G [⋀^Fin k]→L[ℝ] ℝ) (L₁ : F →L[ℝ] G) (L₂ : E →L[ℝ] F) :
    (α.compContinuousLinearMap L₁).compContinuousLinearMap L₂ =
      α.compContinuousLinearMap (L₁.comp L₂) := by
  ext v; rfl

lemma smul_compCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (c : ℝ) (α : F [⋀^Fin k]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (c • α).compContinuousLinearMap L = c • α.compContinuousLinearMap L := by
  ext v; rfl

lemma extDeriv_const_zero {d k : ℕ} (c : Euc d [⋀^Fin k]→L[ℝ] ℝ) (y : Euc d) :
    extDeriv (fun _ : Euc d => c) y = 0 := by
  have hf : fderiv ℝ (fun _ : Euc d => c) y = 0 := fderiv_const_apply c
  unfold extDeriv; rw [hf]; exact map_zero _

lemma isOpen_chart_preimage {d : ℕ} {M : Type} [TopologicalSpace M]
    {e : OpenPartialHomeomorph M (Euc d)} {U : Set M} (hU : IsOpen U) :
    IsOpen (e.symm ⁻¹' U ∩ e.target) := by
  simpa [Set.inter_comm] using e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU

/-- Smoothness of chart transition `e₂ ∘ e₁.symm` on `e₁.symm ⁻¹' e₂.source ∩ e₁.target`. -/
lemma chart_transition_contDiffOn {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc d)}
    (he₁ : e₁ ∈ atlas (Euc d) M) (he₂ : e₂ ∈ atlas (Euc d) M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target) := by
  have hmem : e₁.symm.trans e₂ ∈ contDiffGroupoid (⊤ : ℕ∞) (eucModel d) :=
    HasGroupoid.compatible he₁ he₂
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
  exact hmem.1.mono fun z hz => ⟨⟨hz.2, hz.1⟩, Set.mem_range_self z⟩

/-- Inverse differentials of an atlas chart `e` at `x ∈ e.source`. -/
lemma chart_mfderiv_comp {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {e : OpenPartialHomeomorph M (Euc d)} (he : e ∈ atlas (Euc d) M)
    {x : M} (hx : x ∈ e.source) :
    (mfderiv (eucModel d) (eucModel d) e x).comp
      (mfderiv (eucModel d) (eucModel d) e.symm (e x)) =
      ContinuousLinearMap.id ℝ (Euc d) ∧
    (mfderiv (eucModel d) (eucModel d) e.symm (e x)).comp
      (mfderiv (eucModel d) (eucModel d) e x) =
      ContinuousLinearMap.id ℝ (TangentSpace (eucModel d) x) := by
  have hne := chart_mfderiv_ne_top
  have hdiff_e : MDifferentiableAt (eucModel d) (eucModel d) e x :=
    (contMDiffAt_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he) hx).mdifferentiableAt hne
  have hdiff_s : MDifferentiableAt (eucModel d) (eucModel d) e.symm (e x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he) (e.map_source hx)).mdifferentiableAt hne
  constructor
  · have hdiff_e' : MDifferentiableAt (eucModel d) (eucModel d) e (e.symm (e x)) := by
      rwa [e.left_inv hx]
    have h1 := mfderiv_comp (e x) hdiff_e' hdiff_s
    have hev : (e ∘ e.symm) =ᶠ[nhds (e x)] id :=
      Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hx))
        fun y hy => e.right_inv hy
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    have hlinv : e.symm (e x) = x := e.left_inv hx
    ext v
    have hv := DFunLike.congr_fun h1.symm v
    let w : Euc d := mfderiv (eucModel d) (eucModel d) e.symm (e x) v
    have hcongr : (mfderiv (eucModel d) (eucModel d) e (e.symm (e x)) w : Euc d) =
        mfderiv (eucModel d) (eucModel d) e x w :=
      congrArg (fun z : M => (mfderiv (eucModel d) (eucModel d) e z : Euc d →L[ℝ] Euc d) w) hlinv
    exact hcongr.symm.trans hv
  · have h2 : mfderiv (eucModel d) (eucModel d) (e.symm ∘ e) x =
        (mfderiv (eucModel d) (eucModel d) e.symm (e x)).comp
          (mfderiv (eucModel d) (eucModel d) e x) :=
      mfderiv_comp x hdiff_s hdiff_e
    have hev : (e.symm ∘ e) =ᶠ[nhds x] id :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun z hz => e.left_inv hz
    rw [← h2, hev.mfderiv_eq, mfderiv_id]

/-- Transition identity for `chartForm` between two atlas charts. -/
lemma chartForm_transition {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc d)}
    (he₁ : e₁ ∈ atlas (Euc d) M) (he₂ : e₂ ∈ atlas (Euc d) M)
    (ω : RawForm d M k) {y : Euc d} (hy : y ∈ e₁.target) (hy₂ : e₁.symm y ∈ e₂.source) :
    chartForm d k e₁ ω y =
      (chartForm d k e₂ ω (e₂ (e₁.symm y))).compContinuousLinearMap
        (fderiv ℝ (e₂ ∘ e₁.symm) y) := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := chart_mfderiv_ne_top
  have hds₁ : MDifferentiableAt (eucModel d) (eucModel d) e₁.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he₁) hy).mdifferentiableAt hne
  have hde₂ : MDifferentiableAt (eucModel d) (eucModel d) e₂ (e₁.symm y) :=
    (contMDiffAt_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he₂) hy₂).mdifferentiableAt hne
  have htr : fderiv ℝ (e₂ ∘ e₁.symm) y =
      (mfderiv (eucModel d) (eucModel d) e₂ (e₁.symm y)).comp
        (mfderiv (eucModel d) (eucModel d) e₁.symm y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y hde₂ hds₁
  have hcomp :
      (mfderiv (eucModel d) (eucModel d) e₂.symm (e₂ (e₁.symm y))).comp
        (fderiv ℝ (e₂ ∘ e₁.symm) y) =
      mfderiv (eucModel d) (eucModel d) e₁.symm y := by
    ext v
    have h1 := DFunLike.congr_fun htr v
    have h2 := DFunLike.congr_fun (chart_mfderiv_comp he₂ hy₂).2
      (mfderiv (eucModel d) (eucModel d) e₁.symm y v)
    change mfderiv (eucModel d) (eucModel d) e₂.symm (e₂ (e₁.symm y))
      (fderiv ℝ (e₂ ∘ e₁.symm) y v) = _
    rw [h1]; exact h2
  ext v
  let w : Fin k → Euc d := mfderiv (eucModel d) (eucModel d) e₁.symm y ∘ v
  have hw : (fun r => mfderiv (eucModel d) (eucModel d) e₂.symm (e₂ (e₁.symm y))
      (fderiv ℝ (e₂ ∘ e₁.symm) y (v r))) = w :=
    funext fun r => DFunLike.congr_fun hcomp (v r)
  have hlinv : e₂.symm (e₂ (e₁.symm y)) = e₁.symm y := e₂.left_inv hy₂
  have h1 : (chartForm d k e₂ ω (e₂ (e₁.symm y))).compContinuousLinearMap
      (fderiv ℝ (e₂ ∘ e₁.symm) y) v =
      (ω (e₂.symm (e₂ (e₁.symm y))) : Euc d [⋀^Fin k]→L[ℝ] ℝ) w := by
    rw [← hw]; rfl
  rw [h1]
  exact (congrArg (fun z : M => (ω z : Euc d [⋀^Fin k]→L[ℝ] ℝ) w) hlinv).symm

/-- Chart-independence of `extDerivForm`: for any `ω` smooth on an open `U ⊆ M`, any atlas
chart `e`, and any `y ∈ e.symm ⁻¹' U ∩ e.target`, `(e⁻¹)*(dω)(y) = d((e⁻¹)*ω)(y)`. -/
lemma chartForm_extDerivForm {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {U : Set M} (hU : IsOpen U) {ω : RawForm d M k} (hω : IsSmoothFormOn d k U ω)
    {e : OpenPartialHomeomorph M (Euc d)} (he : e ∈ atlas (Euc d) M)
    {y : Euc d} (hy : y ∈ e.symm ⁻¹' U ∩ e.target) :
    chartForm d (k + 1) e (extDerivForm d k ω) y = extDeriv (chartForm d k e ω) y := by
  let x : M := e.symm y
  have hxU : x ∈ U := hy.1
  let e₀ := chartAt (Euc d) x
  have he₀ : e₀ ∈ atlas (Euc d) M := chart_mem_atlas (Euc d) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc d) x
  let W : Set (Euc d) := e.symm ⁻¹' (U ∩ e₀.source) ∩ e.target
  have hW_open : IsOpen W := isOpen_chart_preimage (hU.inter e₀.open_source)
  have hyW : y ∈ W := ⟨⟨hxU, hx₀⟩, hy.2⟩
  have htr_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (e₀ ∘ e.symm) W :=
    (chart_transition_contDiffOn he he₀).mono fun z hz => ⟨hz.1.2, hz.2⟩
  have he₀_open : IsOpen (e₀.symm ⁻¹' U ∩ e₀.target) := isOpen_chart_preimage hU
  have hω₀_at : ContDiffAt ℝ (⊤ : ℕ∞) (chartForm d k e₀ ω) (e₀ x) :=
    (hω e₀ he₀).contDiffAt (he₀_open.mem_nhds
      ⟨by change e₀.symm (e₀ x) ∈ U; rwa [e₀.left_inv hx₀], e₀.map_source hx₀⟩)
  have hω₀_diff : DifferentiableAt ℝ (chartForm d k e₀ ω) ((e₀ ∘ e.symm) y) :=
    hω₀_at.differentiableAt chart_mfderiv_ne_top
  have htr_at : ContDiffAt ℝ (⊤ : ℕ∞) (e₀ ∘ e.symm) y :=
    htr_smooth.contDiffAt (hW_open.mem_nhds hyW)
  have hev : chartForm d k e ω =ᶠ[nhds y]
      fun z => (chartForm d k e₀ ω ((e₀ ∘ e.symm) z)).compContinuousLinearMap
        (fderiv ℝ (e₀ ∘ e.symm) z) :=
    Filter.eventually_of_mem (hW_open.mem_nhds hyW) fun z hz =>
      chartForm_transition he he₀ ω hz.2 hz.1.2
  have hpull :
      extDeriv (fun z => (chartForm d k e₀ ω ((e₀ ∘ e.symm) z)).compContinuousLinearMap
        (fderiv ℝ (e₀ ∘ e.symm) z)) y =
      (extDeriv (chartForm d k e₀ ω) (e₀ x)).compContinuousLinearMap
        (fderiv ℝ (e₀ ∘ e.symm) y) := by
    simpa [Function.comp_apply] using
      extDeriv_pullback (ω := chartForm d k e₀ ω) (f := e₀ ∘ e.symm) (x := y)
        hω₀_diff htr_at (le_smooth_top (by simp))
  rw [Filter.EventuallyEq.extDeriv_eq hev, hpull]
  have hne := chart_mfderiv_ne_top
  have hds : MDifferentiableAt (eucModel d) (eucModel d) e.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he) hy.2).mdifferentiableAt hne
  have hde₀ : MDifferentiableAt (eucModel d) (eucModel d) e₀ x :=
    (contMDiffAt_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he₀) hx₀).mdifferentiableAt hne
  have hfd : fderiv ℝ (e₀ ∘ e.symm) y =
      (mfderiv (eucModel d) (eucModel d) e₀ x).comp
        (mfderiv (eucModel d) (eucModel d) e.symm y) := by
    rw [← mfderiv_eq_fderiv]; exact mfderiv_comp y hde₀ hds
  ext v
  have hfun : (fun r => mfderiv (eucModel d) (eucModel d) e₀ x
      (mfderiv (eucModel d) (eucModel d) e.symm y (v r))) =
      fun r => fderiv ℝ (e₀ ∘ e.symm) y (v r) :=
    funext fun r => (DFunLike.congr_fun hfd (v r)).symm
  change (extDeriv (chartForm d k e₀ ω) (e₀ x))
      (fun r => mfderiv (eucModel d) (eucModel d) e₀ x
        (mfderiv (eucModel d) (eucModel d) e.symm y (v r))) =
    (extDeriv (chartForm d k e₀ ω) (e₀ x)) (fun r => fderiv ℝ (e₀ ∘ e.symm) y (v r))
  rw [hfun]

/-- Recover `ω x = 0` from `chartForm d k e ω (e x) = 0`. -/
lemma form_eq_zero_of_chartForm {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {e : OpenPartialHomeomorph M (Euc d)} (he : e ∈ atlas (Euc d) M)
    {ω : RawForm d M k} {x : M} (hx : x ∈ e.source) (h0 : chartForm d k e ω (e x) = 0) :
    ω x = 0 := by
  ext v
  have h1 := DFunLike.congr_fun h0 (fun r => mfderiv (eucModel d) (eucModel d) e x (v r))
  change ω (e.symm (e x))
    (fun r => ((mfderiv (eucModel d) (eucModel d) e.symm (e x)).comp
      (mfderiv (eucModel d) (eucModel d) e x)) (v r)) = 0 at h1
  have hlinv : e.symm (e x) = x := e.left_inv hx
  have hid := (chart_mfderiv_comp he hx).2
  have hv_eq : (fun r => ((mfderiv (eucModel d) (eucModel d) e.symm (e x)).comp
      (mfderiv (eucModel d) (eucModel d) e x)) (v r)) = v :=
    funext fun r => DFunLike.congr_fun hid (v r)
  rw [hv_eq] at h1
  have hcongr : ω (e.symm (e x)) (v : Fin k → Euc d) = ω x v :=
    congrArg (fun z : M => (ω z : Euc d [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Euc d)) hlinv
  exact hcongr.symm.trans h1

/-- Smoothness of `extDerivForm d k ω` on an open set `U`. -/
lemma isSmoothFormOn_extDerivForm {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {U : Set M} (hU : IsOpen U) {ω : RawForm d M k} (hω : IsSmoothFormOn d k U ω) :
    IsSmoothFormOn d (k + 1) U (extDerivForm d k ω) := by
  intro e he
  let S : Set (Euc d) := e.symm ⁻¹' U ∩ e.target
  have hS : IsOpen S := isOpen_chart_preimage hU
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (extDeriv (chartForm d k e ω)) S := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (chartForm d k e ω)) S :=
      (hω e he).fderiv_of_isOpen hS (by rfl)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc d) ℝ (n := k)).contDiff.comp_contDiffOn h1
  exact hcd.congr fun y hy => chartForm_extDerivForm hU hω he hy

/-- `d (d ω) = 0` on an open set `U` where `ω` is smooth. -/
lemma extDerivForm_extDerivForm {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {U : Set M} (hU : IsOpen U) {ω : RawForm d M k} (hω : IsSmoothFormOn d k U ω)
    {x : M} (hx : x ∈ U) :
    extDerivForm d (k + 1) (extDerivForm d k ω) x = 0 := by
  let e := chartAt (Euc d) x
  have he : e ∈ atlas (Euc d) M := chart_mem_atlas (Euc d) x
  have hxs : x ∈ e.source := mem_chart_source (Euc d) x
  let S : Set (Euc d) := e.symm ⁻¹' U ∩ e.target
  have hS : IsOpen S := isOpen_chart_preimage hU
  have hyS : e x ∈ S := ⟨by change e.symm (e x) ∈ U; rwa [e.left_inv hxs], e.map_source hxs⟩
  have hev : chartForm d (k + 1) e (extDerivForm d k ω) =ᶠ[nhds (e x)]
      extDeriv (chartForm d k e ω) :=
    Filter.eventually_of_mem (hS.mem_nhds hyS) fun z hz =>
      chartForm_extDerivForm hU hω he hz
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (chartForm d k e ω) (e x) :=
    (hω e he).contDiffAt (hS.mem_nhds hyS)
  have hdd : extDeriv (extDeriv (chartForm d k e ω)) (e x) = 0 :=
    extDeriv_extDeriv_apply hcd (le_smooth_top (by simp))
  dsimp only [extDerivForm]
  change (extDeriv (chartForm d (k + 1) e (extDerivForm d k ω)) (e x)).compContinuousLinearMap _ = 0
  rw [Filter.EventuallyEq.extDeriv_eq hev, hdd]
  ext v; rfl

lemma isSmoothFormOn_zero {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (U : Set M) : IsSmoothFormOn d k U (0 : RawForm d M k) := by
  intro e _
  have h0 : chartForm d k e (0 : RawForm d M k) = 0 := by ext y v; rfl
  rw [h0]; exact contDiffOn_const

lemma isSmoothFormOn_add {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsSmoothFormOn d k U ω₁) (h₂ : IsSmoothFormOn d k U ω₂) :
    IsSmoothFormOn d k U (ω₁ + ω₂) := by
  intro e he
  have heq : chartForm d k e (ω₁ + ω₂) = chartForm d k e ω₁ + chartForm d k e ω₂ := by
    ext y v; rfl
  rw [heq]; exact (h₁ e he).add (h₂ e he)

lemma isSmoothFormOn_smul {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} (c : ℝ) {ω : RawForm d M k}
    (h : IsSmoothFormOn d k U ω) : IsSmoothFormOn d k U (c • ω) := by
  intro e he
  have heq : chartForm d k e (c • ω) = c • chartForm d k e ω := by ext y v; rfl
  rw [heq]; exact contDiffOn_const.smul (h e he)

lemma isSmoothFormOn_mono {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U V : Set M} (hVU : V ⊆ U) {ω : RawForm d M k}
    (h : IsSmoothFormOn d k U ω) : IsSmoothFormOn d k V ω :=
  fun e he => (h e he).mono fun _ hy => ⟨hVU hy.1, hy.2⟩

lemma isSmoothFormOn_congr {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsSmoothFormOn d k U ω₁) (heq : ∀ x ∈ U, ω₁ x = ω₂ x) :
    IsSmoothFormOn d k U ω₂ :=
  fun e he => (h₁ e he).congr fun y hy => by
    dsimp only [chartForm]; rw [heq (e.symm y) hy.1]

lemma extDerivForm_zero {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] : extDerivForm d k (0 : RawForm d M k) = 0 := by
  funext x; dsimp only [extDerivForm]
  have h0 : chartForm d k (chartAt (Euc d) x) (0 : RawForm d M k) = fun _ => 0 := by
    ext y v; rfl
  rw [h0, extDeriv_const_zero]; ext v; rfl

lemma extDerivForm_congr {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} (hU : IsOpen U) {ω₁ ω₂ : RawForm d M k}
    (heq : ∀ x ∈ U, ω₁ x = ω₂ x) {x : M} (hx : x ∈ U) :
    extDerivForm d k ω₁ x = extDerivForm d k ω₂ x := by
  let e := chartAt (Euc d) x
  have hxs : x ∈ e.source := mem_chart_source (Euc d) x
  have hS : IsOpen (e.symm ⁻¹' U ∩ e.target) := by
    simpa [Set.inter_comm] using e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU
  have hev : chartForm d k e ω₁ =ᶠ[nhds (e x)] chartForm d k e ω₂ :=
    Filter.eventually_of_mem
      (hS.mem_nhds ⟨by change e.symm (e x) ∈ U; rwa [e.left_inv hxs], e.map_source hxs⟩)
      fun y hy => by dsimp only [chartForm]; rw [heq (e.symm y) hy.1]
  dsimp only [extDerivForm]
  change (extDeriv (chartForm d k e ω₁) (e x)).compContinuousLinearMap _ =
    (extDeriv (chartForm d k e ω₂) (e x)).compContinuousLinearMap _
  rw [Filter.EventuallyEq.extDeriv_eq hev]

lemma extDerivForm_add {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} (hU : IsOpen U) {ω₁ ω₂ : RawForm d M k}
    (h₁ : IsSmoothFormOn d k U ω₁) (h₂ : IsSmoothFormOn d k U ω₂) {x : M} (hx : x ∈ U) :
    extDerivForm d k (ω₁ + ω₂) x = extDerivForm d k ω₁ x + extDerivForm d k ω₂ x := by
  let e := chartAt (Euc d) x
  have he : e ∈ atlas (Euc d) M := chart_mem_atlas (Euc d) x
  have hxs : x ∈ e.source := mem_chart_source (Euc d) x
  have hS : IsOpen (e.symm ⁻¹' U ∩ e.target) := by
    simpa [Set.inter_comm] using e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU
  have hyS : e x ∈ e.symm ⁻¹' U ∩ e.target :=
    ⟨by change e.symm (e x) ∈ U; rwa [e.left_inv hxs], e.map_source hxs⟩
  have hd₁ : DifferentiableAt ℝ (chartForm d k e ω₁) (e x) :=
    ((h₁ e he).contDiffAt (hS.mem_nhds hyS)).differentiableAt chart_mfderiv_ne_top
  have hd₂ : DifferentiableAt ℝ (chartForm d k e ω₂) (e x) :=
    ((h₂ e he).contDiffAt (hS.mem_nhds hyS)).differentiableAt chart_mfderiv_ne_top
  have hcf : chartForm d k e (ω₁ + ω₂) = chartForm d k e ω₁ + chartForm d k e ω₂ := by
    ext y v; rfl
  dsimp only [extDerivForm]
  change (extDeriv (chartForm d k e (ω₁ + ω₂)) (e x)).compContinuousLinearMap _ = _
  rw [hcf, extDeriv_add hd₁ hd₂]; ext v; rfl

lemma extDerivForm_smul {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (c : ℝ) (ω : RawForm d M k) (x : M) :
    extDerivForm d k (c • ω) x = c • extDerivForm d k ω x := by
  let e := chartAt (Euc d) x
  have hcf : chartForm d k e (c • ω) = c • chartForm d k e ω := by ext y v; rfl
  dsimp only [extDerivForm]
  change (extDeriv (chartForm d k e (c • ω)) (e x)).compContinuousLinearMap _ = _
  rw [hcf, extDeriv_smul]; ext v; rfl

/-- Linear-algebra helper: when `Z ⊆ B`, `SubQuot Z B ≃ₗ[ℝ] PUnit` (trivial module). -/
lemma subQuot_subsingleton {V : Type} [AddCommGroup V] [Module ℝ V] {Z B : Set V}
    (hZB : Z ⊆ B) : Subsingleton (SubQuot Z B) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr ?_)
  rintro ⟨v, hv⟩ _
  exact Submodule.span_mono hZB hv

/-- Linear-algebra helper: when `Z` and `B` are `ℝ`-subspaces and `φ : V →ₗ[ℝ] ℝ` has kernel on
`Z` equal to `Z ∩ B` and admits `e₀ ∈ Z` with `φ e₀ = 1`, `SubQuot Z B ≃ₗ[ℝ] ℝ`. -/
noncomputable def subQuot_equiv_real {V : Type} [AddCommGroup V] [Module ℝ V]
    {Z B : Set V}
    (hZ0 : (0 : V) ∈ Z) (hZa : ∀ u ∈ Z, ∀ v ∈ Z, u + v ∈ Z)
    (hZs : ∀ (c : ℝ), ∀ u ∈ Z, c • u ∈ Z)
    (hB0 : (0 : V) ∈ B) (hBa : ∀ u ∈ B, ∀ v ∈ B, u + v ∈ B)
    (hBs : ∀ (c : ℝ), ∀ u ∈ B, c • u ∈ B)
    (φ : V →ₗ[ℝ] ℝ) (hB_ker : ∀ u ∈ B, u ∈ Z → φ u = 0)
    (hker_B : ∀ u ∈ Z, φ u = 0 → u ∈ B)
    (e₀ : V) (he₀ : e₀ ∈ Z) (hφe₀ : φ e₀ = 1) :
    SubQuot Z B ≃ₗ[ℝ] ℝ := by
  have hspanZ : ∀ v, v ∈ Submodule.span ℝ Z ↔ v ∈ Z := fun v =>
    ⟨fun h => Submodule.span_induction (fun _ hx => hx) hZ0
      (fun u w _ _ hu hw => hZa u hu w hw) (fun c u _ hu => hZs c u hu) h,
     fun h => Submodule.subset_span h⟩
  have hspanB : ∀ v, v ∈ Submodule.span ℝ B ↔ v ∈ B := fun v =>
    ⟨fun h => Submodule.span_induction (fun _ hx => hx) hB0
      (fun u w _ _ hu hw => hBa u hu w hw) (fun c u _ hu => hBs c u hu) h,
     fun h => Submodule.subset_span h⟩
  let φZ : ↥(Submodule.span ℝ Z) →ₗ[ℝ] ℝ := φ.comp (Submodule.span ℝ Z).subtype
  let K : Submodule ℝ ↥(Submodule.span ℝ Z) :=
    (Submodule.span ℝ B).comap (Submodule.span ℝ Z).subtype
  have hK : ∀ x ∈ K, φZ x = 0 := fun x hx =>
    hB_ker x.1 ((hspanB x.1).mp hx) ((hspanZ x.1).mp x.2)
  refine LinearEquiv.ofBijective (Submodule.liftQ K φZ hK) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    rcases Submodule.Quotient.mk_surjective K q with ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero K).mpr
      ((hspanB x.1).mpr (hker_B x.1 ((hspanZ x.1).mp x.2) hq))
  · intro c
    refine ⟨Submodule.Quotient.mk ⟨c • e₀, (hspanZ _).mpr (hZs c e₀ he₀)⟩, ?_⟩
    change φ (c • e₀) = c
    rw [map_smul, hφe₀, smul_eq_mul, mul_one]

/-- Converting a scalar function `h : M → ℝ` to a raw `0`-form. -/
noncomputable def zeroFormOfFn (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (h : M → ℝ) : RawForm d M 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (eucModel d) x) (Fin 0) (h x)

lemma chartForm_zeroForm {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (e : OpenPartialHomeomorph M (Euc d)) (ω : RawForm d M 0) (y : Euc d) :
    chartForm d 0 e ω y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc d) (Fin 0) (ω (e.symm y) 0) := by
  ext v
  change ω (e.symm y) _ = ω (e.symm y) 0
  congr 1; exact Subsingleton.elim _ _

lemma isSmoothFormOn_zeroForm_iff {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] {U : Set M} {ω : RawForm d M 0} :
    IsSmoothFormOn d 0 U ω ↔
      ∀ e ∈ atlas (Euc d) M,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ω (e.symm y) 0) (e.symm ⁻¹' U ∩ e.target) := by
  let ev0 : (Euc d [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Euc d) (Fin 0) (F := ℝ)).symm.toLinearIsometry.toContinuousLinearMap
  let mk0 : ℝ →L[ℝ] (Euc d [⋀^Fin 0]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Euc d) (Fin 0) (F := ℝ)).toLinearIsometry.toContinuousLinearMap
  constructor
  · intro h e he
    have heq : (fun y => ω (e.symm y) 0) = ev0 ∘ chartForm d 0 e ω := by
      funext y; change ω (e.symm y) 0 = ω (e.symm y) _; congr 1; exact Subsingleton.elim _ _
    rw [heq]; exact ev0.contDiff.comp_contDiffOn (h e he)
  · intro h e he
    have heq : chartForm d 0 e ω = fun y => mk0 (ω (e.symm y) 0) :=
      funext (chartForm_zeroForm e ω)
    rw [heq]; exact mk0.contDiff.comp_contDiffOn (h e he)

/-- Exterior derivative of a Euclidean `0`-form is its Fréchet derivative. -/
lemma extDeriv_euc_zeroForm {d : ℕ} (h : Euc d → ℝ) (y : Euc d) (v : Fin 1 → Euc d) :
    extDeriv (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc d) (Fin 0) (h z)) y v =
      fderiv ℝ h y (v 0) := by
  simp [extDeriv_constOfIsEmpty]

/-! ## Section 2: 1D and 2D Poincaré lemmas and compactly supported bump forms -/

/-- `1`-form `a(t) dt` on `Euc 1`. -/
noncomputable def euc1Form1 (a : ℝ) : Euc 1 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Euc 1) ℝ (0 : Fin 1)
    (a • (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ))

noncomputable def alt1_toCLM {d : ℕ} (α : Euc d [⋀^Fin 1]→L[ℝ] ℝ) : Euc d →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun w => α (fun _ => w)
        map_add' := fun w₁ w₂ => by
          have h := α.map_update_add (fun _ => w₁) 0 w₁ w₂
          have hu : ∀ z : Euc d, Function.update (fun _ : Fin 1 => w₁) 0 z = fun _ => z :=
            fun z => funext fun i => by fin_cases i; rfl
          simpa only [hu] using h
        map_smul' := fun c w => by
          have h := α.map_update_smul (fun _ => w) 0 c w
          have hu : ∀ z : Euc d, Function.update (fun _ : Fin 1 => w) 0 z = fun _ => z :=
            fun z => funext fun i => by fin_cases i; rfl
          rw [hu, hu] at h; exact h }
    cont := (map_continuous α).comp (continuous_pi fun _ => continuous_id) }

lemma euc1Form1_eta (α : Euc 1 [⋀^Fin 1]→L[ℝ] ℝ) :
    α = euc1Form1 (α (fun _ => EuclideanSpace.single 0 1)) := by
  ext v
  have hv0 : v 0 = v 0 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    simpa using euc_expand (v 0)
  have hv : v = fun _ => v 0 := funext fun i => by fin_cases i; rfl
  conv_lhs => rw [hv]
  have h1 : alt1_toCLM α (v 0) = v 0 0 * α (fun _ => EuclideanSpace.single 0 1) := by
    conv_lhs => rw [hv0]
    rw [map_smul, smul_eq_mul]; rfl
  change alt1_toCLM α (v 0) = _
  rw [h1]; simp [euc1Form1, mul_comm]

/-- 1D Poincaré lemma on an open interval `(r₁, r₂)` with `r₁ < 0 < r₂`: every `C^∞` function
`a : ℝ → ℝ` on `(r₁, r₂)` has a `C^∞` primitive `F : ℝ → ℝ` on `(r₁, r₂)` with `F 0 = c₀` and
`deriv F t = a t` for all `t ∈ (r₁, r₂)`. -/
lemma poincare_1d_Ioo {r₁ r₂ : ℝ} (hr₁ : r₁ < 0) (hr₂ : 0 < r₂)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ioo r₁ r₂)) (c₀ : ℝ) :
    ∃ F : ℝ → ℝ, F 0 = c₀ ∧ ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo r₁ r₂) ∧
      ∀ t ∈ Ioo r₁ r₂, HasDerivAt F (a t) t := by
  let F : ℝ → ℝ := fun t => c₀ + ∫ s in (0 : ℝ)..t, a s
  have hderiv : ∀ t ∈ Ioo r₁ r₂, HasDerivAt F (a t) t := fun t ht => by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Ioo r₁ r₂ := fun s hs =>
      ⟨lt_of_lt_of_le (lt_min hr₁ ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt hr₂ ht.2)⟩
    have hcont_sub : ContinuousOn a (Set.uIcc 0 t) := ha.continuousOn.mono hsub
    have hint : IntervalIntegrable a volume 0 t := hcont_sub.intervalIntegrable
    have hca : ContinuousAt a t :=
      ha.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hmeas : StronglyMeasurableAtFilter a (nhds t) volume :=
      ha.continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht
    simpa [F] using
      (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hca).hasDerivAt.const_add c₀
  have hcd_nat : ∀ m : ℕ, ContDiffOn ℝ m F (Ioo r₁ r₂) := fun m => by
    induction m with
    | zero =>
      exact contDiffOn_zero.mpr fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    | succ m _ =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
        ⟨fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt,
         fun h => by simp at h,
         (ha.of_le (le_smooth_top (by simp))).congr fun t ht => (hderiv t ht).deriv⟩
  exact ⟨F, by simp [F], contDiffOn_infty.mpr hcd_nat, hderiv⟩

/-- Basis `1`-form `A du + B dv` on `Euc 2`. -/
noncomputable def euc2Form1 (A B : ℝ) : Euc 2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Euc 2) ℝ (0 : Fin 1)
    (A • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) +
     B • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))

lemma euc2Form1_apply (A B : ℝ) (v : Fin 1 → Euc 2) :
    euc2Form1 A B v = A * v 0 0 + B * v 0 1 := by
  simp [euc2Form1]

lemma euc2Form1_eta (α : Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :
    α = euc2Form1 (α (fun _ => EuclideanSpace.single 0 1))
      (α (fun _ => EuclideanSpace.single 1 1)) := by
  ext v
  have hv : v 0 = v 0 0 • EuclideanSpace.single 0 (1 : ℝ) +
      v 0 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    simpa [Fin.sum_univ_two] using euc_expand (v 0)
  have hv' : v = fun _ => v 0 := funext fun i => by fin_cases i; rfl
  conv_lhs => rw [hv']
  have hmap : (alt1_toCLM α) (v 0) =
      v 0 0 * α (fun _ => EuclideanSpace.single 0 1) +
      v 0 1 * α (fun _ => EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  change (alt1_toCLM α) (v 0) = _
  rw [hmap, euc2Form1_apply]; ring

/-- Standard area `2`-form `du ∧ dv` on `Euc 2`. -/
noncomputable def areaForm2 : Euc 2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).smulRight (euc2Form1 0 1))

lemma areaForm2_apply (v : Fin 2 → Euc 2) :
    areaForm2 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [areaForm2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth, euc2Form1_apply]
  ring

lemma euc2Form2_eta (ω : Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) :
    ω = ω ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] • areaForm2 := by
  ext v
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  let e₁ : Euc 2 := EuclideanSpace.single 1 1
  have hv : v = fun r : Fin 2 => ∑ i : Fin 2, v r i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun r => euc_expand (v r)
  conv_lhs => rw [hv]
  change ω.toAlternatingMap.toMultilinearMap
      (fun r : Fin 2 => ∑ i : Fin 2, v r i • EuclideanSpace.single i (1 : ℝ)) = _
  rw [MultilinearMap.map_sum_finset]
  have hterm : ∀ σ : Fin 2 → Fin 2,
      ω.toAlternatingMap.toMultilinearMap
        (fun r : Fin 2 => v r (σ r) • EuclideanSpace.single (σ r) (1 : ℝ)) =
      (∏ r : Fin 2, v r (σ r)) *
        ω (fun r : Fin 2 => EuclideanSpace.single (σ r) (1 : ℝ)) := fun σ => by
    simpa [smul_eq_mul] using
      ω.toAlternatingMap.toMultilinearMap.map_smul_univ (fun r => v r (σ r))
        (fun r => EuclideanSpace.single (σ r) (1 : ℝ))
  simp_rw [hterm]
  have h01ne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  have h00 : ω (fun _ : Fin 2 => e₀) = 0 := ω.map_eq_zero_of_eq _ rfl h01ne
  have h11 : ω (fun _ : Fin 2 => e₁) = 0 := ω.map_eq_zero_of_eq _ rfl h01ne
  have h10 : ω ![e₁, e₀] = - ω ![e₀, e₁] := by
    have hsw := ω.map_swap ![e₀, e₁] h01ne
    have hfe : ![e₀, e₁] ∘ Equiv.swap (0 : Fin 2) 1 = ![e₁, e₀] := by
      ext i; fin_cases i <;> rfl
    rwa [hfe] at hsw
  have h01_fn : (fun r : Fin 2 => EuclideanSpace.single (![0, 1] r) (1 : ℝ)) = ![e₀, e₁] := by
    ext r j; fin_cases r <;> rfl
  have h10_fn : (fun r : Fin 2 => EuclideanSpace.single (![1, 0] r) (1 : ℝ)) = ![e₁, e₀] := by
    ext r j; fin_cases r <;> rfl
  rw [ContinuousAlternatingMap.smul_apply, areaForm2_apply, smul_eq_mul]
  simp only [Fin.prod_univ_two]
  have hc00 : (fun r : Fin 2 => EuclideanSpace.single (if r = 0 then (0 : Fin 2) else 0) (1 : ℝ)) =
      fun _ => e₀ := by ext r j; fin_cases r <;> rfl
  have hc01 : (fun r : Fin 2 => EuclideanSpace.single (if r = 0 then (0 : Fin 2) else 1) (1 : ℝ)) =
      ![e₀, e₁] := by ext r j; fin_cases r <;> rfl
  have hc10 : (fun r : Fin 2 => EuclideanSpace.single (if r = 0 then (1 : Fin 2) else 0) (1 : ℝ)) =
      ![e₁, e₀] := by ext r j; fin_cases r <;> rfl
  have hc11 : (fun r : Fin 2 => EuclideanSpace.single (if r = 0 then (1 : Fin 2) else 1) (1 : ℝ)) =
      fun _ => e₁ := by ext r j; fin_cases r <;> rfl
  have heq_sum :
      ∑ f : Fin 2 → Fin 2,
        v 0 (f 0) * v 1 (f 1) * ω (fun r => EuclideanSpace.single (f r) 1) =
      v 0 0 * v 1 0 * ω (fun _ => e₀) + v 0 0 * v 1 1 * ω ![e₀, e₁] +
      v 0 1 * v 1 0 * ω ![e₁, e₀] + v 0 1 * v 1 1 * ω (fun _ => e₁) := by
    let eFin : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p r => if r = 0 then p.1 else p.2
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun f => by ext r; fin_cases r <;> simp }
    rw [← Equiv.sum_comp eFin, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eFin, Equiv.coe_fn_mk, ↓reduceIte,
      show ¬ ((1 : Fin 2) = 0) from one_ne_zero, hc00, hc01, hc10, hc11]
    ring
  change (∑ f : Fin 2 → Fin 2,
    v 0 (f 0) * v 1 (f 1) * ω (fun r => EuclideanSpace.single (f r) 1)) = _
  rw [heq_sum, h00, h11, h10]; ring

/-- Exterior derivative of `A du + B dv` on `Euc 2` is `(∂₀ B - ∂₁ A) du ∧ dv`. -/
lemma extDeriv_euc2Form1 {A B : Euc 2 → ℝ} {y : Euc 2}
    (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) :
    extDeriv (fun z => euc2Form1 (A z) (B z)) y =
      (fderiv ℝ B y (EuclideanSpace.single 0 1) -
       fderiv ℝ A y (EuclideanSpace.single 1 1)) • areaForm2 := by
  let L0 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 1 0)
  let L1 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 0 1)
  have hdecomp : (fun z => euc2Form1 (A z) (B z)) = fun z => L0 (A z) + L1 (B z) := by
    ext z v; simp [L0, L1, euc2Form1_apply]
  have hfd : fderiv ℝ (fun z => euc2Form1 (A z) (B z)) y =
      L0.comp (fderiv ℝ A y) + L1.comp (fderiv ℝ B y) := by
    rw [hdecomp]
    exact ((L0.hasFDerivAt.comp y hA.hasFDerivAt).add
      (L1.hasFDerivAt.comp y hB.hasFDerivAt)).fderiv
  rw [euc2Form2_eta (extDeriv (fun z => euc2Form1 (A z) (B z)) y)]
  congr 1
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (fun z => euc2Form1 (A z) (B z)) y) _ = _
  rw [hfd]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth,
    L0, L1, euc2Form1_apply]
  ring

/-- Smooth differentiation under a fixed-interval integral `∫ s in (-R)..R, H (x, s)` on `ℝ`. -/
lemma contDiff_parametric_integral (R : ℝ) (hR : 0 < R)
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∫ s in (-R)..R, H (x, s)) ∧
    ∀ x : ℝ, HasDerivAt (fun z => ∫ s in (-R)..R, H (z, s))
      (∫ s in (-R)..R, deriv (fun z => H (z, s)) x) x := by
  have hstep : ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G →
      ∀ x : ℝ, HasDerivAt (fun z => ∫ s in (-R)..R, G (z, s))
        (∫ s in (-R)..R, deriv (fun z => G (z, s)) x) x := fun G hG x => by
    let G' : ℝ × ℝ → ℝ := fun p => deriv (fun z => G (z, p.2)) p.1
    have hG'_cont : Continuous G' := by
      have heq : G' = fun p => fderiv ℝ G p (1, 0) := funext fun p => by
        have hd : HasDerivAt (fun z => G (z, p.2)) (fderiv ℝ G p (1, 0)) p.1 :=
          (hG.differentiable chart_mfderiv_ne_top p).hasFDerivAt.comp_hasDerivAt p.1
            ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        exact hd.deriv
      rw [heq]
      exact ((hG.continuous_fderiv chart_mfderiv_ne_top).clm_apply continuous_const)
    let K : Set (ℝ × ℝ) := Metric.closedBall x 1 ×ˢ Set.uIcc (-R) R
    have hK : IsCompact K := (isCompact_closedBall x 1).prod isCompact_uIcc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG'_cont.continuousOn
    have hF_meas : ∀ᶠ z in nhds x, AEStronglyMeasurable (fun s => G (z, s))
        (volume.restrict (Set.uIoc (-R) R)) :=
      Filter.Eventually.of_forall fun z =>
        (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hF_int : IntervalIntegrable (fun s => G (x, s)) volume (-R) R :=
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-R) R
    have hF'_meas : AEStronglyMeasurable (fun s => G' (x, s))
        (volume.restrict (Set.uIoc (-R) R)) :=
      (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hbound : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-R) R →
        ∀ z ∈ Metric.ball x 1, ‖G' (z, s)‖ ≤ C :=
      Filter.Eventually.of_forall fun s hs z hz =>
        hC (z, s) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hs⟩
    have hdiff : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-R) R →
        ∀ z ∈ Metric.ball x 1, HasDerivAt (fun w => G (w, s)) (G' (z, s)) z :=
      Filter.Eventually.of_forall fun s _ z _ =>
        ((hG.differentiable chart_mfderiv_ne_top (z, s)).comp z
          (differentiableAt_id.prodMk (differentiableAt_const s))).hasDerivAt
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one) hF_meas hF_int hF'_meas hbound
      intervalIntegrable_const hdiff).2
  have hpart_smooth : ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G →
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deriv (fun z => G (z, p.2)) p.1) := fun G hG => by
    have heq : (fun p : ℝ × ℝ => deriv (fun z => G (z, p.2)) p.1) =
        fun p => fderiv ℝ G p (1, 0) := funext fun p =>
      ((hG.differentiable chart_mfderiv_ne_top p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    rw [heq]
    exact (hG.fderiv_right (by simp)).clm_apply contDiff_const
  have hnat : ∀ (m : ℕ) (G : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G →
      ContDiff ℝ m (fun x : ℝ => ∫ s in (-R)..R, G (x, s)) := fun m => by
    induction m with
    | zero =>
      intro G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hstep G hG x).continuousAt)
    | succ m ih =>
      intro G hG
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      refine contDiff_succ_iff_deriv.mpr
        ⟨fun x => (hstep G hG x).differentiableAt, fun h => by simp at h, ?_⟩
      have hd : deriv (fun x : ℝ => ∫ s in (-R)..R, G (x, s)) =
          fun x => ∫ s in (-R)..R, deriv (fun z => G (z, s)) x :=
        funext fun x => (hstep G hG x).deriv
      rw [hd]; exact ih _ (hpart_smooth G hG)
  let _ := hR
  exact ⟨contDiff_infty.mpr fun m => hnat m H hH, hstep H hH⟩

/-- Smooth variable-upper-limit integral `(u, v) ↦ ∫ s in a..v, K (u, s)` is `C^∞` on `ℝ × ℝ`. -/
lemma contDiff_var_upper_integral (a : ℝ) {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ∫ s in a..p.2, K (p.1, s)) ∧
    ∀ u v : ℝ, HasDerivAt (fun w => ∫ s in a..w, K (u, s)) (K (u, v)) v := by
  have hdv : ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G → ∀ u v : ℝ,
      HasDerivAt (fun w => ∫ s in a..w, G (u, s)) (G (u, v)) v := fun G hG u v => by
    have hc : Continuous (fun s => G (u, s)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasStrictDerivAt_right
      (hc.intervalIntegrable a v) (hc.stronglyMeasurableAtFilter volume (nhds v))
      hc.continuousAt).hasDerivAt
  have hdu : ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G → ∀ u v : ℝ,
      HasDerivAt (fun z => ∫ s in a..v, G (z, s))
        (∫ s in a..v, fderiv ℝ G (u, s) (1, 0)) u := fun G hG u v => by
    let G' : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p (1, 0)
    have hG'_cont : Continuous G' :=
      (hG.continuous_fderiv chart_mfderiv_ne_top).clm_apply continuous_const
    obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod (isCompact_uIcc (a := a) (b := v)))
      |>.exists_bound_of_continuousOn hG'_cont.continuousOn
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds u zero_lt_one)
      (Filter.Eventually.of_forall fun z =>
        (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a v)
      ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s hs z hz =>
        hC (z, s) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hs⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ z _ =>
        (hG.differentiable chart_mfderiv_ne_top (z, s)).hasFDerivAt.comp_hasDerivAt z
          ((hasDerivAt_id z).prodMk (hasDerivAt_const z s)))).2
  have hcont : ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G →
      Continuous (fun p : ℝ × ℝ => ∫ s in a..p.2, G (p.1, s)) := fun G hG => by
    rw [continuous_iff_continuousAt]; rintro ⟨u₀, v₀⟩
    rw [Metric.continuousAt_iff]; intro ε hε
    let R : ℝ := |a| + |v₀| + 2
    obtain ⟨M, hM⟩ := ((isCompact_closedBall u₀ 1).prod (isCompact_Icc (a := -R) (b := R)))
      |>.exists_bound_of_continuousOn hG.continuous.continuousOn
    have hM1 : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
    have huc := ((isCompact_closedBall u₀ 1).prod (isCompact_Icc (a := -R) (b := R)))
      |>.uniformContinuousOn_of_continuous hG.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (ε / (2 * (2 * R + 1)))
      (div_pos hε (by positivity))
    refine ⟨min (min 1 δ₁) (ε / (2 * max M 1)),
      lt_min (lt_min zero_lt_one hδ₁) (div_pos hε (mul_pos two_pos hM1)), ?_⟩
    rintro ⟨u, v⟩ huv
    have hu1 : |u - u₀| < 1 := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le huv (le_trans (min_le_left _ _) (min_le_left _ _)))
    have huδ : |u - u₀| < δ₁ := lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le huv (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hv1 : |v - v₀| < 1 := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le huv (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hvM : |v - v₀| < ε / (2 * max M 1) := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le huv (min_le_right _ _))
    have hc1 : Continuous (fun s => G (u, s)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have hc0 : Continuous (fun s => G (u₀, s)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have hsplit : (∫ s in a..v, G (u, s)) - (∫ s in a..v₀, G (u₀, s)) =
        (∫ s in v₀..v, G (u, s)) + ∫ s in a..v₀, (G (u, s) - G (u₀, s)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable a v₀) (hc1.intervalIntegrable v₀ v),
        intervalIntegral.integral_sub (hc1.intervalIntegrable a v₀)
          (hc0.intervalIntegrable a v₀)]
      ring
    rw [Real.dist_eq, hsplit]
    have hb1 : |∫ s in v₀..v, G (u, s)| ≤ max M 1 * |v - v₀| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          show ‖G (u, s)‖ ≤ max M 1 from by
            have hsR : s ∈ Icc (-R) R := by
              rw [abs_lt] at hv1
              rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (constructor <;> simp only [R] <;>
                  cases abs_cases a <;> cases abs_cases v₀ <;> linarith)
            exact le_trans (hM (u, s) ⟨by simpa [Real.dist_eq] using hu1.le, hsR⟩)
              (le_max_left _ _))
    have hb2 : |∫ s in a..v₀, (G (u, s) - G (u₀, s))| ≤
        ε / (2 * (2 * R + 1)) * |v₀ - a| := by
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
          show ‖G (u, s) - G (u₀, s)‖ ≤ ε / (2 * (2 * R + 1)) from by
            have hsR : s ∈ Icc (-R) R := by
              rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                (constructor <;> simp only [R] <;>
                  cases abs_cases a <;> cases abs_cases v₀ <;> linarith)
            simpa only [Real.dist_eq, Real.norm_eq_abs] using le_of_lt
              (hδ₁_spec (u, s) ⟨by simpa [Real.dist_eq] using hu1.le, hsR⟩
                (u₀, s) ⟨Metric.mem_closedBall_self zero_le_one, hsR⟩
                (by simpa [Prod.dist_eq, Real.dist_eq] using huδ)))
    have hv0a : |v₀ - a| < 2 * R + 1 := by
      simp only [R]; cases abs_cases (v₀ - a) <;> cases abs_cases a <;> cases abs_cases v₀ <;>
        linarith
    have hlt1 : max M 1 * |v - v₀| < ε / 2 := by
      have := mul_lt_mul_of_pos_left hvM hM1
      field_simp at this ⊢; linarith
    have hlt2 : ε / (2 * (2 * R + 1)) * |v₀ - a| < ε / 2 := by
      have hRpos : 0 < 2 * R + 1 := by simp only [R]; positivity
      have := mul_lt_mul_of_pos_left hv0a (div_pos hε (mul_pos two_pos hRpos))
      field_simp at this ⊢; linarith
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have hnat : ∀ (m : ℕ) (G : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) G →
      ContDiff ℝ m (fun p : ℝ × ℝ => ∫ s in a..p.2, G (p.1, s)) := fun m => by
    induction m with
    | zero => intro G hG; exact contDiff_zero.mpr (hcont G hG)
    | succ m ih =>
      intro G hG
      let G' : ℝ × ℝ → ℝ := fun p => fderiv ℝ G p (1, 0)
      have hG' : ContDiff ℝ (⊤ : ℕ∞) G' :=
        (hG.fderiv_right (by simp)).clm_apply contDiff_const
      let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
        (∫ s in a..p.2, G' (p.1, s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        G p • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hL_cd : ContDiff ℝ m L :=
        ((ih G' hG').smul contDiff_const).add
          ((hG.of_le (by exact_mod_cast le_top)).smul contDiff_const)
      have hfd : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => ∫ s in a..q.2, G (q.1, s)) (L p) p :=
        fun ⟨u, v⟩ => by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          rw [Asymptotics.isLittleO_iff]; intro c hc
          have h1 := (ih G' hG').continuous.continuousAt (x := (u, v))
          have h2 := hG.continuous.continuousAt (x := (u, v))
          rw [Metric.continuousAt_iff] at h1 h2
          obtain ⟨δ₁, hδ₁, hs₁⟩ := h1 (c / 2) (half_pos hc)
          obtain ⟨δ₂, hδ₂, hs₂⟩ := h2 (c / 2) (half_pos hc)
          refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (lt_min hδ₁ hδ₂)) fun h hh => ?_
          have hh₁ : ‖h‖ < δ₁ := lt_of_lt_of_le (by simpa using hh) (min_le_left _ _)
          have hh₂ : ‖h‖ < δ₂ := lt_of_lt_of_le (by simpa using hh) (min_le_right _ _)
          have hsplit : (∫ s in a..(v + h.2), G (u + h.1, s)) - (∫ s in a..v, G (u, s)) -
              L (u, v) h =
              ((∫ s in a..v, G (u + h.1, s)) - (∫ s in a..v, G (u, s)) -
                h.1 * ∫ s in a..v, G' (u, s)) +
              ((∫ s in v..(v + h.2), G (u + h.1, s)) - h.2 * G (u, v)) := by
            have hc1 : Continuous (fun s => G (u + h.1, s)) :=
              hG.continuous.comp (continuous_const.prodMk continuous_id)
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hc1.intervalIntegrable a v) (hc1.intervalIntegrable v (v + h.2))]
            simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_eq_mul]
            ring
          dsimp only [Prod.fst_add, Prod.snd_add]
          rw [hsplit]
          have hmvt1 : ‖(∫ s in a..v, G (u + h.1, s)) - (∫ s in a..v, G (u, s)) -
              h.1 * ∫ s in a..v, G' (u, s)‖ ≤ (c / 2) * ‖h‖ := by
            let φ : ℝ → ℝ := fun z => (∫ s in a..v, G (z, s)) - z * ∫ s in a..v, G' (u, s)
            have hφd : ∀ z ∈ Set.uIcc u (u + h.1),
                HasDerivAt φ ((∫ s in a..v, G' (z, s)) - ∫ s in a..v, G' (u, s)) z :=
              fun z _ => (hdu G hG z v).sub
                (((hasDerivAt_id z).mul_const (∫ s in a..v, G' (u, s))).congr_deriv (one_mul _))
            have hφb : ∀ z ∈ Set.uIcc u (u + h.1),
                ‖(∫ s in a..v, G' (z, s)) - ∫ s in a..v, G' (u, s)‖ ≤ c / 2 := fun z hz => by
              have hzu : |z - u| ≤ |h.1| := by
                rcases Set.mem_uIcc.mp hz with ⟨l, r⟩ | ⟨l, r⟩ <;>
                  (rw [abs_le]; cases abs_cases h.1 <;> constructor <;> linarith)
              have h1le : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
              have hlt : dist (z, v) (u, v) < δ₁ := by
                have hd : dist (z, v) (u, v) = |z - u| := by
                  simp [Prod.dist_eq, Real.dist_eq]
                rw [hd]; exact lt_of_le_of_lt hzu (lt_of_le_of_lt h1le hh₁)
              exact le_of_lt (by simpa [Real.dist_eq] using hs₁ hlt)
            have hmv : ‖φ (u + h.1) - φ u‖ ≤ (c / 2) * ‖(u + h.1) - u‖ := by
              rcases le_total u (u + h.1) with hle | hle
              · simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun z hz => (hφd z (Set.uIcc_of_le hle ▸ hz)).hasDerivWithinAt)
                  (fun z hz => hφb z (Set.uIcc_of_le hle ▸ hz)) (convex_Icc u (u + h.1))
                  (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
              · rw [norm_sub_rev (φ (u + h.1)), norm_sub_rev (u + h.1)]
                simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                  (fun z hz => (hφd z (Set.uIcc_of_ge hle ▸ hz)).hasDerivWithinAt)
                  (fun z hz => hφb z (Set.uIcc_of_ge hle ▸ hz)) (convex_Icc (u + h.1) u)
                  (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
            have hφeq : φ (u + h.1) - φ u =
                (∫ s in a..v, G (u + h.1, s)) - (∫ s in a..v, G (u, s)) -
                  h.1 * ∫ s in a..v, G' (u, s) := by simp only [φ]; ring
            rw [← hφeq]
            exact le_trans (by simpa using hmv)
              (mul_le_mul_of_nonneg_left (le_max_left |h.1| |h.2|) (by linarith))
          have hmvt2 : ‖(∫ s in v..(v + h.2), G (u + h.1, s)) - h.2 * G (u, v)‖ ≤
              (c / 2) * ‖h‖ := by
            have heq2 : (∫ s in v..(v + h.2), G (u + h.1, s)) - h.2 * G (u, v) =
                ∫ s in v..(v + h.2), (G (u + h.1, s) - G (u, v)) := by
              have hci : Continuous (fun s : ℝ => G (u + h.1, s)) :=
                hG.continuous.comp ((continuous_const (y := u + h.1)).prodMk continuous_id)
              have hsub := intervalIntegral.integral_sub
                (hci.intervalIntegrable v (v + h.2))
                (intervalIntegrable_const (μ := volume) (c := G (u, v)))
              refine (Eq.trans ?_ hsub.symm)
              simp [smul_eq_mul]
            rw [heq2]
            have hintb : ‖∫ s in v..(v + h.2), (G (u + h.1, s) - G (u, v))‖ ≤
                (c / 2) * |v + h.2 - v| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
                have hsv : |s - v| ≤ |h.2| := by
                  rcases Set.mem_uIoc.mp hs with ⟨l, r⟩ | ⟨l, r⟩ <;>
                    (rw [abs_le]; cases abs_cases h.2 <;> constructor <;> linarith)
                have hlt : dist (u + h.1, s) (u, v) < δ₂ := by
                  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
                  exact lt_of_le_of_lt (max_le_max le_rfl hsv) hh₂
                exact le_of_lt (by simpa [Real.dist_eq] using hs₂ hlt)
            rw [add_sub_cancel_left] at hintb
            exact le_trans hintb
              (mul_le_mul_of_nonneg_left (le_max_right |h.1| |h.2|) (by linarith))
          exact le_trans (norm_add_le _ _) (by linarith)
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl]
      refine contDiff_succ_iff_fderiv.mpr
        ⟨fun p => (hfd p).differentiableAt, fun h => by simp at h, ?_⟩
      have hfde : fderiv ℝ (fun q : ℝ × ℝ => ∫ s in a..q.2, G (q.1, s)) = L :=
        funext fun p => (hfd p).fderiv
      rw [hfde]; exact hL_cd
  exact ⟨contDiff_infty.mpr fun m => hnat m K hK, hdv K hK⟩

/-- Global 2D Poincaré lemma on `Euc 2`: every smooth closed `1`-form `ω` on `Euc 2` is the
exterior derivative of a smooth function `F : Euc 2 → ℝ` with `F y₀ = 0`. -/
lemma poincare_2d_univ (ω : Euc 2 → Euc 2 [⋀^Fin 1]→L[ℝ] ℝ)
    (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hclosed : ∀ y : Euc 2, extDeriv ω y = 0) (y₀ : Euc 2) :
  ∃ F : Euc 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ F y₀ = 0 ∧
      ∀ y : Euc 2, fderiv ℝ F y = alt1_toCLM (ω y) := by
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  let e₁ : Euc 2 := EuclideanSpace.single 1 1
  let ev : Euc 2 → (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := fun w =>
    { toLinearMap :=
        { toFun := fun α => α (fun _ => w), map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl }
      cont := continuous_eval_const (fun _ => w) }
  let A : ℝ × ℝ → ℝ := fun p => ev e₀ (ω (euc2 p.1 p.2))
  let B : ℝ × ℝ → ℝ := fun p => ev e₁ (ω (euc2 p.1 p.2))
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := (ev e₀).contDiff.comp (hω.comp contDiff_euc2)
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := (ev e₁).contDiff.comp (hω.comp contDiff_euc2)
  have hcurl : ∀ u v : ℝ, fderiv ℝ B (u, v) (1, 0) = fderiv ℝ A (u, v) (0, 1) := fun u v => by
    let Ae : Euc 2 → ℝ := fun y => ev e₀ (ω y)
    let Be : Euc 2 → ℝ := fun y => ev e₁ (ω y)
    have hAe : DifferentiableAt ℝ Ae (euc2 u v) :=
      ((ev e₀).contDiff.comp hω).differentiable chart_mfderiv_ne_top _
    have hBe : DifferentiableAt ℝ Be (euc2 u v) :=
      ((ev e₁).contDiff.comp hω).differentiable chart_mfderiv_ne_top _
    have heta : ω = fun z => euc2Form1 (Ae z) (Be z) := funext fun z => euc2Form1_eta (ω z)
    have h0 := hclosed (euc2 u v)
    rw [heta, extDeriv_euc2Form1 hAe hBe] at h0
    have hval := DFunLike.congr_fun h0 ![e₀, e₁]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      areaForm2_apply, smul_eq_mul] at hval
    have hdet : (![e₀, e₁] 0 0 * ![e₀, e₁] 1 1 - ![e₀, e₁] 1 0 * ![e₀, e₁] 0 1 : ℝ) = 1 := by
      change e₀ 0 * e₁ 1 - e₁ 0 * e₀ 1 = 1
      rw [euc2_single_00, euc2_single_11, euc2_single_10, euc2_single_01]; norm_num
    rw [hdet, mul_one, sub_eq_zero] at hval
    let emb : ℝ × ℝ →L[ℝ] Euc 2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁
    have hemb : ∀ p : ℝ × ℝ, emb p = euc2 p.1 p.2 := fun p => by
      ext i; fin_cases i
      · change p.1 * e₀ 0 + p.2 * e₁ 0 = p.1
        rw [euc2_single_00, euc2_single_10]; ring
      · change p.1 * e₀ 1 + p.2 * e₁ 1 = p.2
        rw [euc2_single_01, euc2_single_11]; ring
    have hBeq : B = Be ∘ emb := funext fun p => by simp [B, Be, hemb]
    have hAeq : A = Ae ∘ emb := funext fun p => by simp [A, Ae, hemb]
    have hfB : fderiv ℝ B (u, v) (1, 0) = fderiv ℝ Be (euc2 u v) e₀ := by
      have hBe' : DifferentiableAt ℝ Be (emb (u, v)) := by rw [hemb]; exact hBe
      rw [hBeq, (hBe'.hasFDerivAt.comp (u, v) emb.hasFDerivAt).fderiv]
      simp [emb, hemb]
    have hfA : fderiv ℝ A (u, v) (0, 1) = fderiv ℝ Ae (euc2 u v) e₁ := by
      have hAe' : DifferentiableAt ℝ Ae (emb (u, v)) := by rw [hemb]; exact hAe
      rw [hAeq, (hAe'.hasFDerivAt.comp (u, v) emb.hasFDerivAt).fderiv]
      simp [emb, hemb]
    rw [hfB, hfA]; exact hval
  obtain ⟨hI1_cd, hI1_dv⟩ := contDiff_var_upper_integral 0 (K := fun p : ℝ × ℝ => A (p.2, 0))
    (hA.comp (contDiff_snd.prodMk contDiff_const))
  obtain ⟨hI2_cd, hI2_dv⟩ := contDiff_var_upper_integral 0 hB
  let G : ℝ × ℝ → ℝ := fun p => (∫ t in (0 : ℝ)..p.1, A (t, 0)) + ∫ s in (0 : ℝ)..p.2, B (p.1, s)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G :=
    (hI1_cd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_fst)).add hI2_cd
  have hG_du : ∀ u v : ℝ, HasDerivAt (fun z => G (z, v)) (A (u, v)) u := fun u v => by
    have h1 : HasDerivAt (fun z => ∫ t in (0 : ℝ)..z, A (t, 0)) (A (u, 0)) u := hI1_dv 0 u
    let B' : ℝ × ℝ → ℝ := fun p => fderiv ℝ B p (1, 0)
    have hB'_cont : Continuous B' :=
      (hB.continuous_fderiv chart_mfderiv_ne_top).clm_apply continuous_const
    obtain ⟨C, hC⟩ := ((isCompact_closedBall u 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := v))).exists_bound_of_continuousOn
      hB'_cont.continuousOn
    have h2 : HasDerivAt (fun z => ∫ s in (0 : ℝ)..v, B (z, s))
        (∫ s in (0 : ℝ)..v, B' (u, s)) u :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds u zero_lt_one)
        (Filter.Eventually.of_forall fun z =>
          (hB.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hB.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 v)
        ((hB'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s hs z hz =>
          hC (z, s) ⟨Metric.ball_subset_closedBall hz, Set.uIoc_subset_uIcc hs⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s _ z _ =>
          (hB.differentiable chart_mfderiv_ne_top (z, s)).hasFDerivAt.comp_hasDerivAt z
            ((hasDerivAt_id z).prodMk (hasDerivAt_const z s)))).2
    have hftc : (∫ s in (0 : ℝ)..v, B' (u, s)) = A (u, v) - A (u, 0) := by
      have heq : ∀ s, B' (u, s) = fderiv ℝ A (u, s) (0, 1) := fun s => hcurl u s
      simp_rw [heq]
      have hdA : ∀ s ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun s => A (u, s)) (fderiv ℝ A (u, s) (0, 1)) s := fun s _ =>
        (hA.differentiable chart_mfderiv_ne_top (u, s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))
      have hcA : Continuous (fun s => fderiv ℝ A (u, s) (0, 1)) :=
        ((hA.continuous_fderiv chart_mfderiv_ne_top).clm_apply continuous_const).comp
          (continuous_const.prodMk continuous_id)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdA (hcA.intervalIntegrable 0 v)
    exact (h1.add h2).congr_deriv (by rw [hftc]; ring)
  have hG_dv : ∀ u v : ℝ, HasDerivAt (fun w => G (u, w)) (B (u, v)) v := fun u v => by
    simpa [G] using (hI2_dv u v).const_add (∫ t in (0 : ℝ)..u, A (t, 0))
  let F : Euc 2 → ℝ := fun y => G (y 0, y 1) - G (y₀ 0, y₀ 1)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hG_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).sub contDiff_const
  refine ⟨F, hF_cd, sub_self _, fun y => ?_⟩
  ext w
  have hw : w = w 0 • e₀ + w 1 • e₁ := by simpa [Fin.sum_univ_two, e₀, e₁] using euc_expand w
  have hde₀ : fderiv ℝ F y e₀ = A (y 0, y 1) := by
    have hemb : HasDerivAt (fun z : ℝ => euc2 z (y 1)) e₀ (y 0) := by
      have hlin : (fun z : ℝ => euc2 z (y 1)) = fun z => z • e₀ + y 1 • e₁ := by
        ext z i; fin_cases i
        · change z = z * e₀ 0 + y 1 * e₁ 0; rw [euc2_single_00, euc2_single_10]; ring
        · change y 1 = z * e₀ 1 + y 1 * e₁ 1; rw [euc2_single_01, euc2_single_11]; ring
      rw [hlin]; simpa using ((hasDerivAt_id (y 0)).smul_const e₀).add_const (y 1 • e₁)
    have hc := (hF_cd.differentiable chart_mfderiv_ne_top (euc2 (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt
      (y 0) hemb
    rw [euc2_eta y] at hc
    exact hc.unique ((hG_du (y 0) (y 1)).sub_const _)
  have hde₁ : fderiv ℝ F y e₁ = B (y 0, y 1) := by
    have hemb : HasDerivAt (fun w : ℝ => euc2 (y 0) w) e₁ (y 1) := by
      have hlin : (fun w : ℝ => euc2 (y 0) w) = fun w => y 0 • e₀ + w • e₁ := by
        ext w i; fin_cases i
        · change y 0 = y 0 * e₀ 0 + w * e₁ 0; rw [euc2_single_00, euc2_single_10]; ring
        · change w = y 0 * e₀ 1 + w * e₁ 1; rw [euc2_single_01, euc2_single_11]; ring
      rw [hlin]; simpa using ((hasDerivAt_id (y 1)).smul_const e₁).const_add (y 0 • e₀)
    have hc := (hF_cd.differentiable chart_mfderiv_ne_top (euc2 (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt
      (y 1) hemb
    rw [euc2_eta y] at hc
    exact hc.unique ((hG_dv (y 0) (y 1)).sub_const _)
  have hlhs : fderiv ℝ F y w = w 0 * A (y 0, y 1) + w 1 * B (y 0, y 1) := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hde₀, hde₁]
  have hrhs : alt1_toCLM (ω y) w = w 0 * A (y 0, y 1) + w 1 * B (y 0, y 1) := by
    change ω y (fun _ => w) = _
    conv_lhs => rw [euc2Form1_eta (ω y)]
    rw [euc2Form1_apply]
    have hA' : A (y 0, y 1) = ω y (fun _ => e₀) := by change ω (euc2 (y 0) (y 1)) _ = _; rw [euc2_eta]
    have hB' : B (y 0, y 1) = ω y (fun _ => e₁) := by change ω (euc2 (y 0) (y 1)) _ = _; rw [euc2_eta]
    rw [hA', hB']; ring
  exact hlhs.trans hrhs.symm

/-- Normalized `C^∞` 1D bump supported in `(a, b)` with positive integral `1`. -/
lemma exists_smooth_bump_Ioo (a b : ℝ) (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ t, 0 ≤ β t) ∧
      (∀ t, t ≤ a ∨ b ≤ t → β t = 0) ∧ ∫ t in a..b, β t = 1 := by
  let c : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let B : ContDiffBump c := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hcd : ContDiff ℝ (⊤ : ℕ∞) B := B.contDiff
  have hsupp : ∀ t, t ≤ a ∨ b ≤ t → B t = 0 := fun t ht => by
    refine B.zero_of_le_dist ?_
    change R ≤ |t - c|
    dsimp only [c, R]
    rcases ht with h | h
    · have hn : t - (a + b) / 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hn]; linarith
    · have hp : 0 ≤ t - (a + b) / 2 := by linarith
      rw [abs_of_nonneg hp]; linarith
  have hpos_int : 0 < ∫ t in a..b, B t :=
    intervalIntegral.integral_pos hab hcd.continuous.continuousOn
      (fun t _ => B.nonneg' t)
      ⟨c, ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩,
       B.pos_of_mem_ball (Metric.mem_ball_self hR)⟩
  let I : ℝ := ∫ t in a..b, B t
  refine ⟨fun t => I⁻¹ * B t, contDiff_const.mul hcd,
    fun t => mul_nonneg (inv_nonneg.mpr hpos_int.le) (B.nonneg' t),
    fun t ht => by dsimp only; rw [hsupp t ht, mul_zero], ?_⟩
  have hcm : (∫ t in a..b, I⁻¹ * B t) = I⁻¹ * I :=
    intervalIntegral.integral_const_mul I⁻¹ (fun t => B t)
  exact hcm.trans (inv_mul_cancel₀ hpos_int.ne')

/-- Compactly supported 2D Poincaré lemma on `(-R, R)²`: every `C^∞` function `h : ℝ × ℝ → ℝ`
vanishing when `|u| ≥ R` or `|v| ≥ R` with `∫_{-R}^R (∫_{-R}^R h(u, v) dv) du = 0` is of the
form `∂₀ B - ∂₁ A = h` for `C^∞` functions `A, B : Euc 2 → ℝ` vanishing when `|y 0| ≥ R` or
`|y 1| ≥ R`. -/
lemma poincare_2d_compact_supp {R : ℝ} (hR : 0 < R) {h : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hsupp : ∀ u v : ℝ, R ≤ |u| ∨ R ≤ |v| → h (u, v) = 0)
    (hint0 : (∫ u in (-R)..R, ∫ v in (-R)..R, h (u, v)) = 0) :
    ∃ A B : Euc 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) A ∧ ContDiff ℝ (⊤ : ℕ∞) B ∧
      (∀ y : Euc 2, R ≤ |y 0| ∨ R ≤ |y 1| → A y = 0 ∧ B y = 0) ∧
      ∀ y : Euc 2, extDeriv (fun z => euc2Form1 (A z) (B z)) y = h (y 0, y 1) • areaForm2 := by
  obtain ⟨β, hβ_cd, _, hβ_zero, hβ_int⟩ := exists_smooth_bump_Ioo (-R) R (by linarith)
  have hβ_supp : ∀ t : ℝ, R ≤ |t| → β t = 0 := fun t ht =>
    hβ_zero t (by rcases le_abs.mp ht with h | h; exacts [Or.inr h, Or.inl (by linarith)])
  let g₁ : ℝ → ℝ := fun u => ∫ v in (-R)..R, h (u, v)
  have hg₁_cd : ContDiff ℝ (⊤ : ℕ∞) g₁ := (contDiff_parametric_integral R hR hh).1
  have hg₁_supp : ∀ u : ℝ, R ≤ |u| → g₁ u = 0 := fun u hu => by
    dsimp only [g₁]
    exact interval_zero fun v _ => hsupp u v (Or.inl hu)
  obtain ⟨hG_cd, hG_dv⟩ := contDiff_var_upper_integral (-R)
    (K := fun p : ℝ × ℝ => g₁ p.2) (hg₁_cd.comp contDiff_snd)
  let G₁ : ℝ → ℝ := fun u => ∫ t in (-R)..u, g₁ t
  have hG₁_cd : ContDiff ℝ (⊤ : ℕ∞) G₁ :=
    hG_cd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hG₁_deriv : ∀ u : ℝ, HasDerivAt G₁ (g₁ u) u := fun u => hG_dv 0 u
  have hG₁_supp : ∀ u : ℝ, R ≤ |u| → G₁ u = 0 := fun u hu => by
    dsimp only [G₁]
    rcases le_abs.mp hu with hge | hle
    · rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg₁_cd.continuous.intervalIntegrable (-R) R)
          (hg₁_cd.continuous.intervalIntegrable R u), hint0, zero_add]
      refine interval_zero fun t ht => ?_
      rw [Set.uIcc_of_le hge] at ht
      exact hg₁_supp t (le_trans ht.1 (le_abs_self t))
    · refine interval_zero fun t ht => ?_
      have hle' : u ≤ -R := by linarith
      rw [Set.uIcc_of_ge hle'] at ht
      exact hg₁_supp t (le_trans (by linarith [ht.2]) (neg_le_abs t))
  let K : ℝ × ℝ → ℝ := fun p => h p - g₁ p.1 * β p.2
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K :=
    hh.sub ((hg₁_cd.comp contDiff_fst).mul (hβ_cd.comp contDiff_snd))
  obtain ⟨hI_cd, hI_dv⟩ := contDiff_var_upper_integral (-R) hK_cd
  let A : Euc 2 → ℝ := fun y => - ∫ s in (-R)..(y 1), K (y 0, s)
  let B : Euc 2 → ℝ := fun y => β (y 1) * G₁ (y 0)
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A :=
    (hI_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).neg
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) B :=
    (hβ_cd.comp (contDiff_coord 1)).mul (hG₁_cd.comp (contDiff_coord 0))
  refine ⟨A, B, hA_cd, hB_cd, fun y hy => ?_, fun y => ?_⟩
  · constructor
    · dsimp only [A]; rw [neg_eq_zero]
      rcases hy with hu | hv
      · refine interval_zero fun s _ => ?_
        simp [K, hsupp (y 0) s (Or.inl hu), hg₁_supp (y 0) hu]
      · rcases le_abs.mp hv with hge | hle
        · have hcK : Continuous (fun s => K (y 0, s)) :=
            hK_cd.continuous.comp (continuous_const.prodMk continuous_id)
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hcK.intervalIntegrable (-R) R) (hcK.intervalIntegrable R (y 1))]
          have h1 : (∫ s in (-R)..R, K (y 0, s)) = 0 := by
            have hsub : (∫ s in (-R)..R, (h (y 0, s) - g₁ (y 0) * β s)) =
                (∫ s in (-R)..R, h (y 0, s)) - g₁ (y 0) * ∫ s in (-R)..R, β s := by
              have hc1 : Continuous (fun s : ℝ => h (y 0, s)) :=
                hh.continuous.comp ((continuous_const (y := y 0)).prodMk continuous_id)
              have hs1 := intervalIntegral.integral_sub (μ := volume)
                (hc1.intervalIntegrable (-R) R)
                ((hβ_cd.continuous.const_mul (g₁ (y 0))).intervalIntegrable (-R) R)
              have hs2 : (∫ s in (-R)..R, g₁ (y 0) * β s) = g₁ (y 0) * ∫ s in (-R)..R, β s :=
                intervalIntegral.integral_const_mul (g₁ (y 0)) β
              exact hs1.trans (congrArg _ hs2)
            change (∫ s in (-R)..R, (h (y 0, s) - g₁ (y 0) * β s)) = 0
            rw [hsub, hβ_int, mul_one]; exact sub_self _
          have h2 : (∫ s in R..(y 1), K (y 0, s)) = 0 :=
            interval_zero fun s hs => by
              rw [Set.uIcc_of_le hge] at hs
              have hsR : R ≤ |s| := le_trans hs.1 (le_abs_self s)
              simp [K, hsupp (y 0) s (Or.inr hsR), hβ_supp s hsR]
          rw [h1, h2, add_zero]
        · have hle' : y 1 ≤ -R := by linarith
          refine interval_zero fun s hs => ?_
          rw [Set.uIcc_of_ge hle'] at hs
          have hsR : R ≤ |s| := le_trans (by linarith [hs.2]) (neg_le_abs s)
          simp [K, hsupp (y 0) s (Or.inr hsR), hβ_supp s hsR]
    · dsimp only [B]
      rcases hy with hu | hv
      · rw [hG₁_supp (y 0) hu, mul_zero]
      · rw [hβ_supp (y 1) hv, zero_mul]
  · rw [extDeriv_euc2Form1 (hA_cd.differentiable chart_mfderiv_ne_top y)
      (hB_cd.differentiable chart_mfderiv_ne_top y)]
    congr 1
    let e₀ : Euc 2 := EuclideanSpace.single 0 1
    let e₁ : Euc 2 := EuclideanSpace.single 1 1
    have hdB : fderiv ℝ B y e₀ = β (y 1) * g₁ (y 0) := by
      have hemb : HasDerivAt (fun z : ℝ => euc2 z (y 1)) e₀ (y 0) := by
        have hlin : (fun z : ℝ => euc2 z (y 1)) = fun z => z • e₀ + y 1 • e₁ := by
          ext z i; fin_cases i
          · change z = z * e₀ 0 + y 1 * e₁ 0; rw [euc2_single_00, euc2_single_10]; ring
          · change y 1 = z * e₀ 1 + y 1 * e₁ 1; rw [euc2_single_01, euc2_single_11]; ring
        rw [hlin]; simpa using ((hasDerivAt_id (y 0)).smul_const e₀).add_const (y 1 • e₁)
      have hc1 := (hB_cd.differentiable chart_mfderiv_ne_top (euc2 (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt
        (y 0) hemb
      rw [euc2_eta y] at hc1
      have hc2 : HasDerivAt (fun z => B (euc2 z (y 1))) (β (y 1) * g₁ (y 0)) (y 0) :=
        (hG₁_deriv (y 0)).const_mul (β (y 1))
      exact hc1.unique hc2
    have hdA : fderiv ℝ A y e₁ = - K (y 0, y 1) := by
      have hemb : HasDerivAt (fun w : ℝ => euc2 (y 0) w) e₁ (y 1) := by
        have hlin : (fun w : ℝ => euc2 (y 0) w) = fun w => y 0 • e₀ + w • e₁ := by
          ext w i; fin_cases i
          · change y 0 = y 0 * e₀ 0 + w * e₁ 0; rw [euc2_single_00, euc2_single_10]; ring
          · change w = y 0 * e₀ 1 + w * e₁ 1; rw [euc2_single_01, euc2_single_11]; ring
        rw [hlin]; simpa using ((hasDerivAt_id (y 1)).smul_const e₁).const_add (y 0 • e₀)
      have hc1 := (hA_cd.differentiable chart_mfderiv_ne_top (euc2 (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt
        (y 1) hemb
      rw [euc2_eta y] at hc1
      have hc2 : HasDerivAt (fun w => A (euc2 (y 0) w)) (- K (y 0, y 1)) (y 1) :=
        (hI_dv (y 0) (y 1)).neg
      exact hc1.unique hc2
    change fderiv ℝ B y e₀ - fderiv ℝ A y e₁ = h (y 0, y 1)
    rw [hdB, hdA]; dsimp only [K]; ring

/-- Smooth monotone cutoff `ψ : ℝ → ℝ` with `0 ≤ ψ ≤ 1`, `ψ t = 0` for `t ≤ a`, and `ψ t = 1`
for `t ≥ b`. -/
lemma exists_smooth_cutoff (a b : ℝ) (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ t, 0 ≤ ψ t) ∧
      (∀ t, t ≤ a → ψ t = 0) ∧ (∀ t, b ≤ t → ψ t = 1) := by
  obtain ⟨β, hβ_cd, hβ_nn, hβ_zero, hβ_int⟩ := exists_smooth_bump_Ioo a b hab
  obtain ⟨hI_cd, _⟩ := contDiff_var_upper_integral a
    (K := fun p : ℝ × ℝ => β p.2) (hβ_cd.comp contDiff_snd)
  let ψ : ℝ → ℝ := fun t => ∫ s in a..t, β s
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hI_cd.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hψ_lo : ∀ t, t ≤ a → ψ t = 0 := fun t ht =>
    interval_zero fun s hs => by
      rw [Set.uIcc_of_ge ht] at hs; exact hβ_zero s (Or.inl hs.2)
  have hψ_hi : ∀ t, b ≤ t → ψ t = 1 := fun t ht => by
    dsimp only [ψ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hβ_cd.continuous.intervalIntegrable a b) (hβ_cd.continuous.intervalIntegrable b t),
      hβ_int,
      interval_zero fun s hs => by
        rw [Set.uIcc_of_le ht] at hs; exact hβ_zero s (Or.inr hs.1),
      add_zero]
  refine ⟨ψ, hψ_cd, fun t => ?_, hψ_lo, hψ_hi⟩
  rcases le_or_gt t a with hta | hat
  · rw [hψ_lo t hta]
  · exact intervalIntegral.integral_nonneg hat.le fun s _ => hβ_nn s

/-- Compact-interval swelling lemma: if `[-r, r] ⊆ S` with `S` open and `0 ≤ r < R`, there
exists `r' ∈ (r, R)` such that `(-r', r') ⊆ S`. -/
lemma swell_Icc_subset_open {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {S : Set ℝ}
    (hS : IsOpen S) (hsub : Icc (-r) r ⊆ S) :
    ∃ r' : ℝ, r < r' ∧ r' < R ∧ Ioo (-r') r' ⊆ S := by
  have hne : (Icc (-r) r).Nonempty := ⟨0, by linarith, hr⟩
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hS hsub
  let r' : ℝ := min (r + δ) ((r + R) / 2)
  refine ⟨r', lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t ht => hth ?_⟩
  rw [Metric.mem_thickening_iff]
  have hr'δ : r' ≤ r + δ := min_le_left _ _
  by_cases htr : |t| ≤ r
  · exact ⟨t, abs_le.mp htr, by simpa using hδ⟩
  · push Not at htr
    rcases lt_abs.mp htr with hgt | hlt
    · exact ⟨r, ⟨by linarith, le_rfl⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2]⟩
    · exact ⟨-r, ⟨le_rfl, by linarith⟩,
        by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1]⟩

/-! ## Section 3: The circle `M = S¹`, Palais-Smale pair `(f, S¹)`, and `H^*_dR(f⁰, f⁻²)` -/

/-- The unit circle `S¹ = {(x, y) ∈ ℝ² | x² + y² = 1}`. -/
def S1 : Type :=
  {p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 = 1}

instance : TopologicalSpace S1 := by unfold S1; infer_instance
instance : T2Space S1 := by unfold S1; infer_instance
instance : SecondCountableTopology S1 := by unfold S1; infer_instance

instance : CompactSpace S1 := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine (isCompact_closedBall (0 : ℝ × ℝ) 2).of_isClosed_subset hcl fun p hp => ?_
  have hp' : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
  have hx : |p.1| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.2]
  have hy : |p.2| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.1]
  exact max_le hx hy

instance : ParacompactSpace S1 := inferInstance

def s1East : S1 := ⟨(1, 0), by norm_num⟩
def s1West : S1 := ⟨(-1, 0), by norm_num⟩

/-- Stereographic chart from `(-1, 0)` covering `S¹ \ {(-1, 0)}`. -/
noncomputable def s1ChartPos : OpenPartialHomeomorph S1 (Euc 1) where
  toFun p := euc1 (p.1.2 / (1 + p.1.1))
  invFun y := ⟨((1 - y 0 ^ 2) / (1 + y 0 ^ 2), 2 * y 0 / (1 + y 0 ^ 2)),
    by have h : 0 < 1 + y 0 ^ 2 := by positivity
       field_simp; ring⟩
  source := {p : S1 | p.1.1 ≠ -1}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' y _ := by
    change (1 - y 0 ^ 2) / (1 + y 0 ^ 2) ≠ -1
    intro h
    have hp : (1 + y 0 ^ 2) ≠ 0 := by positivity
    field_simp at h; linarith
  left_inv' p hp := by
    have h1 : 1 + p.1.1 ≠ 0 := fun h => hp (by linarith)
    have hp2 : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := p.2
    have hden : 1 + (p.1.2 / (1 + p.1.1)) ^ 2 = 2 / (1 + p.1.1) := by
      field_simp; linarith
    apply Subtype.ext; apply Prod.ext
    · change (1 - (p.1.2 / (1 + p.1.1)) ^ 2) / (1 + (p.1.2 / (1 + p.1.1)) ^ 2) = p.1.1
      rw [hden]; field_simp; linarith
    · change 2 * (p.1.2 / (1 + p.1.1)) / (1 + (p.1.2 / (1 + p.1.1)) ^ 2) = p.1.2
      rw [hden]; field_simp
  right_inv' y _ := by
    have hp : 1 + y 0 ^ 2 ≠ 0 := by positivity
    ext i; fin_cases i
    change (2 * y 0 / (1 + y 0 ^ 2)) / (1 + (1 - y 0 ^ 2) / (1 + y 0 ^ 2)) = y 0
    field_simp; ring
  open_source := isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine contDiff_euc1.continuous.comp_continuousOn ?_
    exact (continuous_snd.comp continuous_subtype_val).continuousOn.div
      (continuous_const.add (continuous_fst.comp continuous_subtype_val)).continuousOn
      fun p hp => fun h => hp (by linarith)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    have hc0 : Continuous (fun y : Euc 1 => y 0) := (contDiff_coord 0).continuous
    have hden : ∀ y : Euc 1, 1 + y 0 ^ 2 ≠ 0 := fun y => by positivity
    exact ((continuous_const.sub (hc0.pow 2)).div (continuous_const.add (hc0.pow 2)) hden).prodMk
      ((continuous_const.mul hc0).div (continuous_const.add (hc0.pow 2)) hden)

/-- Stereographic chart from `(1, 0)` covering `S¹ \ {(1, 0)}`. -/
noncomputable def s1ChartNeg : OpenPartialHomeomorph S1 (Euc 1) where
  toFun p := euc1 (p.1.2 / (1 - p.1.1))
  invFun y := ⟨((y 0 ^ 2 - 1) / (1 + y 0 ^ 2), 2 * y 0 / (1 + y 0 ^ 2)),
    by have h : 0 < 1 + y 0 ^ 2 := by positivity
       field_simp; ring⟩
  source := {p : S1 | p.1.1 ≠ 1}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' y _ := by
    change (y 0 ^ 2 - 1) / (1 + y 0 ^ 2) ≠ 1
    intro h
    have hp : (1 + y 0 ^ 2) ≠ 0 := by positivity
    field_simp at h; linarith
  left_inv' p hp := by
    have h1 : 1 - p.1.1 ≠ 0 := fun h => hp (by linarith)
    have hp2 : p.1.1 ^ 2 + p.1.2 ^ 2 = 1 := p.2
    have hden : 1 + (p.1.2 / (1 - p.1.1)) ^ 2 = 2 / (1 - p.1.1) := by
      field_simp; linarith
    apply Subtype.ext; apply Prod.ext
    · change ((p.1.2 / (1 - p.1.1)) ^ 2 - 1) / (1 + (p.1.2 / (1 - p.1.1)) ^ 2) = p.1.1
      rw [hden]; field_simp; linarith
    · change 2 * (p.1.2 / (1 - p.1.1)) / (1 + (p.1.2 / (1 - p.1.1)) ^ 2) = p.1.2
      rw [hden]; field_simp
  right_inv' y _ := by
    have hp : 1 + y 0 ^ 2 ≠ 0 := by positivity
    ext i; fin_cases i
    change (2 * y 0 / (1 + y 0 ^ 2)) / (1 - (y 0 ^ 2 - 1) / (1 + y 0 ^ 2)) = y 0
    field_simp; ring
  open_source := isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine contDiff_euc1.continuous.comp_continuousOn ?_
    exact (continuous_snd.comp continuous_subtype_val).continuousOn.div
      (continuous_const.sub (continuous_fst.comp continuous_subtype_val)).continuousOn
      fun p hp => fun h => hp (by linarith)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    have hc0 : Continuous (fun y : Euc 1 => y 0) := (contDiff_coord 0).continuous
    have hden : ∀ y : Euc 1, 1 + y 0 ^ 2 ≠ 0 := fun y => by positivity
    exact (((hc0.pow 2).sub continuous_const).div (continuous_const.add (hc0.pow 2)) hden).prodMk
      ((continuous_const.mul hc0).div (continuous_const.add (hc0.pow 2)) hden)

noncomputable instance : ChartedSpace (Euc 1) S1 where
  atlas := {s1ChartPos, s1ChartNeg}
  chartAt p := by classical exact if 0 ≤ p.1.1 then s1ChartPos else s1ChartNeg
  mem_chart_source p := by
    classical
    by_cases h : 0 ≤ p.1.1
    · rw [if_pos h]; change p.1.1 ≠ -1; linarith
    · rw [if_neg h]; change p.1.1 ≠ 1; linarith
  chart_mem_atlas p := by
    classical
    by_cases h : 0 ≤ p.1.1 <;> simp [h]

lemma s1_trans_pos_neg {y : Euc 1} (hy : y 0 ≠ 0) :
    s1ChartNeg (s1ChartPos.symm y) = euc1 (y 0)⁻¹ := by
  have hp : 1 + y 0 ^ 2 ≠ 0 := by positivity
  ext i; fin_cases i
  change (2 * y 0 / (1 + y 0 ^ 2)) / (1 - (1 - y 0 ^ 2) / (1 + y 0 ^ 2)) = (y 0)⁻¹
  field_simp; ring

lemma s1_trans_neg_pos {y : Euc 1} (hy : y 0 ≠ 0) :
    s1ChartPos (s1ChartNeg.symm y) = euc1 (y 0)⁻¹ := by
  have hp : 1 + y 0 ^ 2 ≠ 0 := by positivity
  ext i; fin_cases i
  change (2 * y 0 / (1 + y 0 ^ 2)) / (1 + (y 0 ^ 2 - 1) / (1 + y 0 ^ 2)) = (y 0)⁻¹
  have h1 : 1 + (y 0 ^ 2 - 1) / (1 + y 0 ^ 2) = 2 * y 0 ^ 2 / (1 + y 0 ^ 2) := by
    field_simp; ring
  rw [h1]; field_simp

instance : IsManifold (eucModel 1) (⊤ : ℕ∞) S1 :=
  isManifold_of_atlas_transitions fun e₁ he₁ e₂ he₂ => by
    have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Euc 1 => euc1 (y 0)⁻¹)
        {y : Euc 1 | y 0 ≠ 0} :=
      contDiff_euc1.comp_contDiffOn ((contDiff_coord 0).contDiffOn.inv fun _ hy => hy)
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    · exact contDiffOn_id.congr fun y _ => s1ChartPos.right_inv trivial
    · refine (hinv_cd.mono fun y hy => ?_).congr fun y hy => ?_
      · intro h0; apply hy.1; change (1 - y 0 ^ 2) / (1 + y 0 ^ 2) = 1; simp [h0]
      · refine s1_trans_pos_neg fun h0 => hy.1 ?_
        change (1 - y 0 ^ 2) / (1 + y 0 ^ 2) = 1; simp [h0]
    · refine (hinv_cd.mono fun y hy => ?_).congr fun y hy => ?_
      · intro h0; apply hy.1; change (y 0 ^ 2 - 1) / (1 + y 0 ^ 2) = -1; simp [h0]
      · refine s1_trans_neg_pos fun h0 => hy.1 ?_
        change (y 0 ^ 2 - 1) / (1 + y 0 ^ 2) = -1; simp [h0]
    · exact contDiffOn_id.congr fun y _ => s1ChartNeg.right_inv trivial

/-- Round conformal factor `4 / (1 + t²)²` in stereographic coordinates on `S¹`. -/
noncomputable def s1MetricFactor (t : ℝ) : ℝ :=
  4 / (1 + t ^ 2) ^ 2

/-- Round Riemannian metric `gS1` on `S¹`. -/
noncomputable def gS1_inner (p : S1) :
    TangentSpace (eucModel 1) p →ₗ[ℝ] TangentSpace (eucModel 1) p →ₗ[ℝ] ℝ :=
  let e := chartAt (Euc 1) p
  let L : TangentSpace (eucModel 1) p →ₗ[ℝ] ℝ :=
    ((EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).comp
      (mfderiv (eucModel 1) (eucModel 1) e p)).toLinearMap
  let c : ℝ := s1MetricFactor (e p 0)
  { toFun := fun u =>
      { toFun := fun v => c * L u * L v
        map_add' := fun v₁ v₂ => by rw [map_add]; ring
        map_smul' := fun r v => by rw [map_smul]; simp [smul_eq_mul]; ring }
    map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
      change c * L (u₁ + u₂) * L v = c * L u₁ * L v + c * L u₂ * L v
      rw [map_add]; ring
    map_smul' := fun r u => LinearMap.ext fun v => by
      change c * L (r • u) * L v = r * (c * L u * L v)
      rw [map_smul]; simp [smul_eq_mul]; ring }

lemma gS1_chart_formula {e : OpenPartialHomeomorph S1 (Euc 1)} (he : e ∈ atlas (Euc 1) S1)
    (y : Euc 1) (u v : Euc 1) :
    gS1_inner (e.symm y)
      (mfderiv (eucModel 1) (eucModel 1) e.symm y u)
      (mfderiv (eucModel 1) (eucModel 1) e.symm y v) =
    s1MetricFactor (y 0) * u 0 * v 0 := by
  let p : S1 := e.symm y
  let e₀ := chartAt (Euc 1) p
  have he₀ : e₀ ∈ atlas (Euc 1) S1 := chart_mem_atlas (Euc 1) p
  have hp₀ : p ∈ e₀.source := mem_chart_source (Euc 1) p
  have hys : y ∈ e.target := by rcases he with rfl | rfl <;> trivial
  have hcomp : (mfderiv (eucModel 1) (eucModel 1) e₀ p).comp
      (mfderiv (eucModel 1) (eucModel 1) e.symm y) = fderiv ℝ (e₀ ∘ e.symm) y := by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp y
      ((contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he₀)
        hp₀).mdifferentiableAt chart_mfderiv_ne_top)
      ((contMDiffAt_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)
        hys).mdifferentiableAt chart_mfderiv_ne_top)).symm
  let wu : Euc 1 := mfderiv (eucModel 1) (eucModel 1) e₀ p
    (mfderiv (eucModel 1) (eucModel 1) e.symm y u)
  let wv : Euc 1 := mfderiv (eucModel 1) (eucModel 1) e₀ p
    (mfderiv (eucModel 1) (eucModel 1) e.symm y v)
  have hcu : wu = fderiv ℝ (e₀ ∘ e.symm) y u := DFunLike.congr_fun hcomp u
  have hcv : wv = fderiv ℝ (e₀ ∘ e.symm) y v := DFunLike.congr_fun hcomp v
  change s1MetricFactor (e₀ p 0) * wu 0 * wv 0 = _
  rw [hcu, hcv]
  by_cases hee : e₀ = e
  · have hev : (e₀ ∘ e.symm) =ᶠ[nhds y] id := by
      rw [hee]
      exact Filter.eventually_of_mem (e.open_target.mem_nhds hys) fun z hz => e.right_inv hz
    have hpy : e₀ p = y := by rw [hee]; exact e.right_inv hys
    rw [hev.fderiv_eq, fderiv_id, hpy]; rfl
  · have hy0 : y 0 ≠ 0 := by
      intro h0
      rcases he with rfl | rfl <;> rcases he₀ with h' | h'
      · exact hee h'
      · have hp' : p ∈ s1ChartNeg.source := h' ▸ hp₀
        exact hp' (by change (1 - y 0 ^ 2) / (1 + y 0 ^ 2) = 1; simp [h0])
      · have hp' : p ∈ s1ChartPos.source := h' ▸ hp₀
        exact hp' (by change (y 0 ^ 2 - 1) / (1 + y 0 ^ 2) = -1; simp [h0])
      · exact hee h'
    have hev : (e₀ ∘ e.symm) =ᶠ[nhds y] fun z : Euc 1 => euc1 (z 0)⁻¹ := by
      refine Filter.eventually_of_mem
        ((isOpen_ne.preimage (contDiff_coord 0).continuous).mem_nhds hy0) fun z hz => ?_
      rcases he with rfl | rfl <;> rcases he₀ with h' | h'
      · exact absurd h' hee
      · rw [h']; exact s1_trans_pos_neg hz
      · rw [h']; exact s1_trans_neg_pos hz
      · exact absurd h' hee
    have he₀p : (e₀ p).ofLp 0 = (y 0)⁻¹ := by
      have hself : e₀ p = euc1 (y 0)⁻¹ := hev.self_of_nhds
      rw [hself]; rfl
    have hfd_inv : ∀ w : Euc 1,
        (fderiv ℝ (fun z : Euc 1 => euc1 (z 0)⁻¹) y w).ofLp 0 = -((y 0) ^ 2)⁻¹ * w 0 := fun w => by
      let pr : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hfn : (fun z : Euc 1 => euc1 (z 0)⁻¹) =
          fun z => (pr z)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) := by
        ext z i; fin_cases i
        change (z 0)⁻¹ = (z 0)⁻¹ * (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0
        rw [euc1_single_0, mul_one]
      have h1 : HasFDerivAt (fun z : Euc 1 => euc1 (z 0)⁻¹)
          (((-(y 0 ^ 2)⁻¹) • pr).smulRight (EuclideanSpace.single 0 (1 : ℝ) : Euc 1)) y := by
        rw [hfn]
        exact ((hasDerivAt_inv hy0).hasFDerivAt.comp y pr.hasFDerivAt).smul_const _
          |>.congr_fderiv (by ext z i; fin_cases i; simp [pr, mul_comm])
      rw [h1.fderiv]; simp [pr]
    change s1MetricFactor ((e₀ p).ofLp 0) *
      (fderiv ℝ (e₀ ∘ e.symm) y u).ofLp 0 * (fderiv ℝ (e₀ ∘ e.symm) y v).ofLp 0 = _
    rw [hev.fderiv_eq, hfd_inv u, hfd_inv v, he₀p]
    dsimp only [s1MetricFactor]
    have h1 : 1 + y 0 ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (y 0)⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp; ring

noncomputable def gS1 : RiemannianMetric 1 S1 where
  inner := gS1_inner
  symm p u v := by
    change s1MetricFactor _ * _ * _ = s1MetricFactor _ * _ * _; ring
  pos p u hu := by
    let e := chartAt (Euc 1) p
    have he : e ∈ atlas (Euc 1) S1 := chart_mem_atlas (Euc 1) p
    have hps : p ∈ e.source := mem_chart_source (Euc 1) p
    let wu : Euc 1 := mfderiv (eucModel 1) (eucModel 1) e p u
    have hnz : wu ≠ 0 := fun h0 => hu (by
      have h1 : mfderiv (eucModel 1) (eucModel 1) e.symm (e p) wu = 0 := by
        rw [h0]; exact map_zero _
      have h2 : mfderiv (eucModel 1) (eucModel 1) e.symm (e p) wu = u :=
        DFunLike.congr_fun (chart_mfderiv_comp he hps).2 u
      exact h2.symm.trans h1)
    have hnz0 : wu 0 ≠ 0 := fun h0 =>
      hnz (by ext i; fin_cases i; exact h0)
    have hc : 0 < s1MetricFactor (e p 0) := by dsimp only [s1MetricFactor]; positivity
    change 0 < s1MetricFactor (e p 0) * wu 0 * wu 0
    rw [mul_assoc]; exact mul_pos hc (mul_self_pos.mpr hnz0)
  smooth e he i j := by
    have heq : (fun y : Euc 1 => gS1_inner (e.symm y)
        (mfderiv (eucModel 1) (eucModel 1) e.symm y (EuclideanSpace.single i 1))
        (mfderiv (eucModel 1) (eucModel 1) e.symm y (EuclideanSpace.single j 1))) =
        fun y : Euc 1 => s1MetricFactor (y 0) := by
      ext y; rw [gS1_chart_formula he]; fin_cases i; fin_cases j
      have h1 : (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0 = 1 := euc1_single_0
      change s1MetricFactor (y 0) * (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0 *
        (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0 = s1MetricFactor (y 0)
      rw [h1, mul_one, mul_one]
    rw [heq]; dsimp only [s1MetricFactor]
    exact contDiffOn_const.div
      ((contDiffOn_const.add ((contDiff_coord 0).contDiffOn.pow 2)).pow 2)
      fun y _ => by positivity

/-- The smooth function `f(x, y) = -3 x² + 2 x` on `S¹`. -/
def fS1 (p : S1) : ℝ :=
  -3 * p.1.1 ^ 2 + 2 * p.1.1

lemma fS1_pos_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fS1 ∘ s1ChartPos.symm) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 1 => (1 - y 0 ^ 2) / (1 + y 0 ^ 2)) :=
    (contDiff_const.sub ((contDiff_coord 0).pow 2)).div
      (contDiff_const.add ((contDiff_coord 0).pow 2)) fun y => by positivity
  exact (contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)

lemma fS1_neg_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fS1 ∘ s1ChartNeg.symm) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 1 => (y 0 ^ 2 - 1) / (1 + y 0 ^ 2)) :=
    (((contDiff_coord 0).pow 2).sub contDiff_const).div
      (contDiff_const.add ((contDiff_coord 0).pow 2)) fun y => by positivity
  exact (contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)

lemma fS1_smooth : ContMDiff (eucModel 1) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) fS1 := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨(((continuous_const.mul ((continuous_fst.comp continuous_subtype_val).pow 2)).add
    (continuous_const.mul (continuous_fst.comp continuous_subtype_val)))).continuousAt, ?_⟩
  have hc : chartAt (Euc 1) p ∈ atlas (Euc 1) S1 := chart_mem_atlas (Euc 1) p
  rcases hc with heq | heq
  · exact (fS1_pos_contDiff.contDiffAt.contDiffWithinAt).congr
      (fun y _ => by change fS1 ((chartAt (Euc 1) p).symm y) = _; rw [heq]; rfl)
      (by change fS1 ((chartAt (Euc 1) p).symm _) = _; rw [heq]; rfl)
  · exact (fS1_neg_contDiff.contDiffAt.contDiffWithinAt).congr
      (fun y _ => by change fS1 ((chartAt (Euc 1) p).symm y) = _; rw [heq]; rfl)
      (by change fS1 ((chartAt (Euc 1) p).symm _) = _; rw [heq]; rfl)

lemma fS1_pos_deriv (t : ℝ) :
    HasDerivAt (fun r : ℝ => fS1 (s1ChartPos.symm (euc1 r)))
      (-16 * t * (2 * t ^ 2 - 1) / (1 + t ^ 2) ^ 3) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hx : HasDerivAt (fun r : ℝ => (1 - r ^ 2) / (1 + r ^ 2))
      (-4 * t / (1 + t ^ 2) ^ 2) t := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    refine (h1.div h2 hden).congr_deriv ?_; field_simp; ring
  have hcomp : (fun r : ℝ => fS1 (s1ChartPos.symm (euc1 r))) =
      fun r => -3 * ((1 - r ^ 2) / (1 + r ^ 2)) ^ 2 + 2 * ((1 - r ^ 2) / (1 + r ^ 2)) := rfl
  rw [hcomp]
  refine (((hx.pow 2).const_mul (-3)).add (hx.const_mul 2)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]; field_simp; ring

lemma fS1_neg_deriv (s : ℝ) :
    HasDerivAt (fun r : ℝ => fS1 (s1ChartNeg.symm (euc1 r)))
      (16 * s * (2 - s ^ 2) / (1 + s ^ 2) ^ 3) s := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  have hx : HasDerivAt (fun r : ℝ => (r ^ 2 - 1) / (1 + r ^ 2))
      (4 * s / (1 + s ^ 2) ^ 2) s := by
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).sub_const 1
    have h2 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    refine (h1.div h2 hden).congr_deriv ?_; field_simp; ring
  have hcomp : (fun r : ℝ => fS1 (s1ChartNeg.symm (euc1 r))) =
      fun r => -3 * ((r ^ 2 - 1) / (1 + r ^ 2)) ^ 2 + 2 * ((r ^ 2 - 1) / (1 + r ^ 2)) := rfl
  rw [hcomp]
  refine (((hx.pow 2).const_mul (-3)).add (hx.const_mul 2)).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]; field_simp; ring

/-- Critical-point criterion via any atlas chart on a smooth `d`-manifold. -/
lemma isCriticalPoint_iff_chart {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    {f : M → ℝ} (hf : ContMDiff (eucModel d) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) f)
    {e : OpenPartialHomeomorph M (Euc d)} (he : e ∈ atlas (Euc d) M)
    {x : M} (hx : x ∈ e.source) :
    IsCriticalPoint d f x ↔ fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
  have hne := chart_mfderiv_ne_top
  have hds : MDifferentiableAt (eucModel d) (eucModel d) e.symm (e x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he) (e.map_source hx)).mdifferentiableAt hne
  have hlinv : e.symm (e x) = x := e.left_inv hx
  have hdf : MDifferentiableAt (eucModel d) (modelWithCornersSelf ℝ ℝ) f (e.symm (e x)) := by
    rw [hlinv]; exact (hf x).mdifferentiableAt hne
  have hcomp0 := mfderiv_comp (e x) hdf hds
  rw [mfderiv_eq_fderiv] at hcomp0
  have hval : ∀ y : Euc d, fderiv ℝ (f ∘ e.symm) (e x) y =
      mfderiv (eucModel d) (modelWithCornersSelf ℝ ℝ) f x
        (mfderiv (eucModel d) (eucModel d) e.symm (e x) y) := fun y => by
    have hy := DFunLike.congr_fun hcomp0 y
    let w : Euc d := mfderiv (eucModel d) (eucModel d) e.symm (e x) y
    have hcongr : mfderiv (eucModel d) (modelWithCornersSelf ℝ ℝ) f (e.symm (e x)) w =
        mfderiv (eucModel d) (modelWithCornersSelf ℝ ℝ) f x w :=
      congrArg (fun z : M =>
        (mfderiv (eucModel d) (modelWithCornersSelf ℝ ℝ) f z : Euc d →L[ℝ] ℝ) w) hlinv
    exact hy.trans hcongr
  rw [IsCriticalPoint]
  constructor
  · intro h; ext y; rw [hval y, h]; rfl
  · intro h; ext v
    have hv : mfderiv (eucModel d) (eucModel d) e.symm (e x)
        (mfderiv (eucModel d) (eucModel d) e x v) = v :=
      DFunLike.congr_fun (chart_mfderiv_comp he hx).2 v
    have h0 := hval (mfderiv (eucModel d) (eucModel d) e x v)
    rw [hv, h] at h0; exact h0.symm

lemma hasDerivAt_euc1 (t : ℝ) : HasDerivAt euc1 (EuclideanSpace.single 0 1) t := by
  have hlin : euc1 = fun r : ℝ => r • (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) := by
    ext r i; fin_cases i
    change r = r * (EuclideanSpace.single 0 (1 : ℝ) : Euc 1) 0
    rw [euc1_single_0, mul_one]
  have hd := (hasDerivAt_id t).smul_const (EuclideanSpace.single 0 (1 : ℝ) : Euc 1)
  rw [one_smul] at hd; rwa [hlin]

/-- Explicit characterization of critical points of `fS1` on `S¹`. -/
lemma fS1_isCriticalPoint_iff (p : S1) :
    IsCriticalPoint 1 fS1 p ↔ p.1.1 = 1 ∨ p.1.1 = -1 ∨ p.1.1 = 1 / 3 := by
  by_cases hp : p.1.1 = -1
  · have hps : p ∈ s1ChartNeg.source := by change p.1.1 ≠ 1; linarith
    have hs0 : s1ChartNeg p 0 = 0 := by
      have hy0 : p.1.2 = 0 := by nlinarith [p.2, hp]
      change p.1.2 / (1 - p.1.1) = 0; simp [hy0]
    rw [isCriticalPoint_iff_chart fS1_smooth (Or.inr rfl) hps]
    refine iff_of_true ?_ (Or.inr (Or.inl hp))
    ext w
    have hw : w = w 0 • EuclideanSpace.single 0 (1 : ℝ) := by
      simpa [Fin.sum_univ_one] using euc_expand w
    rw [hw, map_smul, smul_eq_mul, zero_apply]
    have hd : HasDerivAt (fun r : ℝ => (fS1 ∘ s1ChartNeg.symm) (euc1 r))
        (fderiv ℝ (fS1 ∘ s1ChartNeg.symm) (s1ChartNeg p) (EuclideanSpace.single 0 1)) 0 := by
      have hdf := fS1_neg_contDiff.differentiable chart_mfderiv_ne_top (s1ChartNeg p)
      have hpe : euc1 0 = s1ChartNeg p := by rw [← hs0, euc1_eta]
      have hdf' : DifferentiableAt ℝ (fS1 ∘ s1ChartNeg.symm) (euc1 0) := by rwa [hpe]
      have hc := hdf'.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_euc1 0)
      rwa [hpe] at hc
    have h0 := hd.unique (by simpa using fS1_neg_deriv 0)
    rw [h0, mul_zero]
  · have hps : p ∈ s1ChartPos.source := hp
    rw [isCriticalPoint_iff_chart fS1_smooth (Or.inl rfl) hps]
    let t : ℝ := s1ChartPos p 0
    have hxp : p.1.1 = (1 - t ^ 2) / (1 + t ^ 2) := by
      have := congrArg (fun q : S1 => q.1.1) (s1ChartPos.left_inv hps)
      exact this.symm
    have hfd_val : fderiv ℝ (fS1 ∘ s1ChartPos.symm) (s1ChartPos p)
        (EuclideanSpace.single 0 1) = -16 * t * (2 * t ^ 2 - 1) / (1 + t ^ 2) ^ 3 := by
      have hpe : euc1 t = s1ChartPos p := euc1_eta _
      have hdf : DifferentiableAt ℝ (fS1 ∘ s1ChartPos.symm) (euc1 t) :=
        fS1_pos_contDiff.differentiable chart_mfderiv_ne_top (euc1 t)
      have hc := hdf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_euc1 t)
      rw [hpe] at hc
      exact hc.unique (fS1_pos_deriv t)
    have hiff0 : fderiv ℝ (fS1 ∘ s1ChartPos.symm) (s1ChartPos p) = 0 ↔
        -16 * t * (2 * t ^ 2 - 1) / (1 + t ^ 2) ^ 3 = 0 := by
      constructor
      · intro h; rw [← hfd_val, h]; rfl
      · intro h; ext w
        rw [euc_expand w, Fin.sum_univ_one, map_smul, hfd_val, h, smul_zero, zero_apply]
    rw [hiff0]
    have hden : (1 + t ^ 2) ^ 3 ≠ 0 := by positivity
    have hden1 : 1 + t ^ 2 ≠ 0 := by positivity
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · rcases mul_eq_zero.mp h with ht | ht2
        · have ht0 : t = 0 := by linarith
          left; rw [hxp, ht0]; norm_num
        · have ht2' : t ^ 2 = 1 / 2 := by linarith
          right; right; rw [hxp, ht2']; norm_num
      · exact absurd h hden
    · rintro (h1 | hm1 | h13)
      · left; rw [hxp] at h1
        field_simp at h1
        have ht0 : t = 0 := by nlinarith
        simp [ht0]
      · exact absurd hm1 hp
      · left; rw [hxp] at h13
        have : (1 - t ^ 2) * 3 = 1 + t ^ 2 := by field_simp at h13; linarith
        have : 2 * t ^ 2 - 1 = 0 := by linarith
        rw [this, mul_zero]

/-- Formula for `differentialNorm 1 gS1 fS1 p` in any atlas chart `e` containing `p`. -/
lemma fS1_differentialNorm_chart {e : OpenPartialHomeomorph S1 (Euc 1)}
    (he : e ∈ atlas (Euc 1) S1) {p : S1} (hp : p ∈ e.source) :
    differentialNorm 1 gS1 fS1 p =
      (1 + (e p 0) ^ 2) / 2 *
        |fderiv ℝ (fS1 ∘ e.symm) (e p) (EuclideanSpace.single 0 1)| := by
  let t : ℝ := e p 0
  let a : ℝ := |fderiv ℝ (fS1 ∘ e.symm) (e p) (EuclideanSpace.single 0 1)|
  let R : ℝ := (1 + t ^ 2) / 2
  have hR : 0 < R := by dsimp only [R]; positivity
  let S : TangentSpace (eucModel 1) p →L[ℝ] Euc 1 := mfderiv (eucModel 1) (eucModel 1) e p
  let T : Euc 1 →L[ℝ] TangentSpace (eucModel 1) p := mfderiv (eucModel 1) (eucModel 1) e.symm (e p)
  have hST := chart_mfderiv_comp he hp
  have hTS : ∀ v : TangentSpace (eucModel 1) p, v = T (S v) := fun v =>
    (DFunLike.congr_fun hST.2 v).symm
  have hlinv : e.symm (e p) = p := e.left_inv hp
  have hinner : ∀ v : TangentSpace (eucModel 1) p,
      gS1.inner p v v ≤ 1 ↔ |(S v : Euc 1) 0| ≤ R := fun v => by
    have hg : gS1.inner p v v = ((S v : Euc 1) 0 / R) ^ 2 := by
      have hcf := gS1_chart_formula he (e p) (S v) (S v)
      have hlhs : gS1.inner p v v =
          gS1_inner (e.symm (e p))
            (mfderiv (eucModel 1) (eucModel 1) e.symm (e p) (S v))
            (mfderiv (eucModel 1) (eucModel 1) e.symm (e p) (S v)) := by
        let w : Euc 1 := T (S v)
        have h1 : gS1.inner p v v = gS1_inner p w w := by rw [hTS v]; rfl
        have h2 : gS1_inner (e.symm (e p)) w w = gS1_inner p w w :=
          congrArg (fun q : S1 => gS1_inner q (w : Euc 1) (w : Euc 1)) hlinv
        exact h1.trans h2.symm
      rw [hlhs, hcf]; dsimp only [s1MetricFactor, R, t]
      have : 1 + (e p : Euc 1) 0 ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [hg, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hR, div_le_one hR]
  let dfp : TangentSpace (eucModel 1) p →L[ℝ] ℝ :=
    mfderiv (eucModel 1) (modelWithCornersSelf ℝ ℝ) fS1 p
  have hdf : ∀ v : TangentSpace (eucModel 1) p, |dfp v| = |(S v : Euc 1) 0| * a :=
    fun v => by
      have hds : MDifferentiableAt (eucModel 1) (eucModel 1) e.symm (e p) :=
        (contMDiffAt_symm_of_mem_maximalAtlas
          (StructureGroupoid.subset_maximalAtlas _ he) (e.map_source hp)).mdifferentiableAt
          chart_mfderiv_ne_top
      have hdf' : MDifferentiableAt (eucModel 1) (modelWithCornersSelf ℝ ℝ) fS1
          (e.symm (e p)) := by
        rw [hlinv]; exact (fS1_smooth p).mdifferentiableAt chart_mfderiv_ne_top
      have hcomp0 := mfderiv_comp (e p) hdf' hds
      rw [mfderiv_eq_fderiv] at hcomp0
      have hval : fderiv ℝ (fS1 ∘ e.symm) (e p) (S v) = dfp v := by
        have hy := DFunLike.congr_fun hcomp0 (S v)
        let w : Euc 1 := T (S v)
        have hc1 : (mfderiv (eucModel 1) (modelWithCornersSelf ℝ ℝ) fS1 (e.symm (e p)) :
            Euc 1 →L[ℝ] ℝ) w = dfp w :=
          congrArg (fun q : S1 =>
            (mfderiv (eucModel 1) (modelWithCornersSelf ℝ ℝ) fS1 q : Euc 1 →L[ℝ] ℝ) w) hlinv
        have hc2 : dfp w = dfp v := by dsimp only [w]; rw [← hTS v]
        exact (hy.trans hc1).trans hc2
      have hexp : fderiv ℝ (fS1 ∘ e.symm) (e p) (S v) =
          (S v : Euc 1) 0 * fderiv ℝ (fS1 ∘ e.symm) (e p) (EuclideanSpace.single 0 1) := by
        conv_lhs => rw [euc_expand (S v)]
        rw [Fin.sum_univ_one, map_smul, smul_eq_mul]
      rw [← hval, hexp, abs_mul]
  let v₀ : TangentSpace (eucModel 1) p := T (euc1 R)
  have hSv₀ : (S v₀ : Euc 1) 0 = R := by
    have := DFunLike.congr_fun hST.1 (euc1 R)
    change S v₀ = euc1 R at this
    rw [this]; rfl
  let imgSet : Set ℝ :=
    (fun v : TangentSpace (eucModel 1) p => |dfp v|) '' {v | gS1.inner p v v ≤ 1}
  have hmem : R * a ∈ imgSet :=
    ⟨v₀, (hinner v₀).mpr (by rw [hSv₀, abs_of_pos hR]),
     by change |dfp v₀| = R * a; rw [hdf v₀, hSv₀, abs_of_pos hR]⟩
  have hub : ∀ y ∈ imgSet, y ≤ R * a := by
    rintro _ ⟨v, hv, rfl⟩
    change |dfp v| ≤ R * a
    rw [hdf v]; exact mul_le_mul_of_nonneg_right ((hinner v).mp hv) (abs_nonneg _)
  exact le_antisymm (csSup_le ⟨R * a, hmem⟩ hub) (le_csSup ⟨R * a, hub⟩ hmem)

/-- `(fS1, S¹)` satisfies the Palais-Smale condition with respect to `gS1`. -/
lemma fS1_palaisSmale : IsPalaisSmale 1 gS1 fS1 := by
  intro u _ hnorm
  have hseq : IsSeqCompact (Set.univ : Set S1) := isCompact_univ.isSeqCompact
  obtain ⟨p, _, φ, hφ_mono, hφ_lim⟩ := hseq fun i => Set.mem_univ (u i)
  refine ⟨φ, p, hφ_mono, ?_, hφ_lim⟩
  let e := chartAt (Euc 1) p
  have he : e ∈ atlas (Euc 1) S1 := chart_mem_atlas (Euc 1) p
  have hps : p ∈ e.source := mem_chart_source (Euc 1) p
  have hcont_on : ContinuousOn (differentialNorm 1 gS1 fS1) e.source := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fS1 ∘ e.symm) := by
      rcases he with heq | heq
      · rw [heq]
        have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 1 => (1 - y 0 ^ 2) / (1 + y 0 ^ 2)) :=
          (contDiff_const.sub ((contDiff_coord 0).pow 2)).div
            (contDiff_const.add ((contDiff_coord 0).pow 2)) fun y => by positivity
        exact (contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)
      · rw [heq]
        have hx : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 1 => (y 0 ^ 2 - 1) / (1 + y 0 ^ 2)) :=
          (((contDiff_coord 0).pow 2).sub contDiff_const).div
            (contDiff_const.add ((contDiff_coord 0).pow 2)) fun y => by positivity
        exact (contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)
    have hF : Continuous (fun y : Euc 1 =>
        (1 + y 0 ^ 2) / 2 * |fderiv ℝ (fS1 ∘ e.symm) y (EuclideanSpace.single 0 1)|) :=
      (((continuous_const.add ((contDiff_coord 0).continuous.pow 2)).div_const 2)).mul
        (((hcd.continuous_fderiv chart_mfderiv_ne_top).clm_apply continuous_const).abs)
    exact (hF.comp_continuousOn e.continuousOn).congr fun q hq =>
      fS1_differentialNorm_chart he hq
  have hlim1 : Tendsto (fun i => differentialNorm 1 gS1 fS1 (u (φ i))) atTop
      (nhds (differentialNorm 1 gS1 fS1 p)) :=
    (hcont_on.continuousAt (e.open_source.mem_nhds hps)).tendsto.comp hφ_lim
  have hlim0 : Tendsto (fun i => differentialNorm 1 gS1 fS1 (u (φ i))) atTop (nhds 0) :=
    hnorm.comp hφ_mono.tendsto_atTop
  have h0 : differentialNorm 1 gS1 fS1 p = 0 := tendsto_nhds_unique hlim1 hlim0
  rw [fS1_differentialNorm_chart he hps] at h0
  have hpos : (1 + (e p 0) ^ 2) / 2 ≠ 0 := by positivity
  have hfd0 : fderiv ℝ (fS1 ∘ e.symm) (e p) (EuclideanSpace.single 0 1) = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hpos)
  rw [isCriticalPoint_iff_chart fS1_smooth he hps]
  ext w; rw [euc_expand w, Fin.sum_univ_one, map_smul, hfd0, smul_zero,
    zero_apply]

lemma fS1_level_neg2_nonempty : (fS1 ⁻¹' {(-2 : ℝ)}).Nonempty := by
  let xa : ℝ := (1 - Real.sqrt 7) / 3
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_lo : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7, hs7_sq]
  have hs7_hi : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7, hs7_sq]
  have hxa2 : 0 ≤ 1 - xa ^ 2 := by dsimp only [xa]; nlinarith
  refine ⟨⟨(xa, Real.sqrt (1 - xa ^ 2)), by
    change xa ^ 2 + Real.sqrt (1 - xa ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt hxa2]; ring⟩, ?_⟩
  change -3 * xa ^ 2 + 2 * xa = -2
  dsimp only [xa]; nlinarith

lemma fS1_level_neg2_regular : ∀ p ∈ fS1 ⁻¹' {(-2 : ℝ)}, ¬ IsCriticalPoint 1 fS1 p := by
  intro p hp hcrit
  change -3 * p.1.1 ^ 2 + 2 * p.1.1 = -2 at hp
  rcases (fS1_isCriticalPoint_iff p).mp hcrit with h | h | h <;> (rw [h] at hp; norm_num at hp)

lemma fS1_crit_in_strip :
    {p : S1 | p ∈ sublevelSet fS1 0 \ sublevelSet fS1 (-2) ∧ IsCriticalPoint 1 fS1 p} =
      {s1East} := by
  ext p; simp only [Set.mem_ofPred, Set.mem_sdiff, sublevelSet, not_le,
    fS1_isCriticalPoint_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hb, ha⟩, h1 | hm1 | h13⟩
    · apply Subtype.ext; apply Prod.ext
      · exact h1
      · change p.1.2 = 0; nlinarith [p.2, h1]
    · dsimp only [fS1] at ha; rw [hm1] at ha; norm_num at ha
    · dsimp only [fS1] at hb; rw [h13] at hb; norm_num at hb
  · rintro rfl; simp [fS1, s1East]; norm_num

/-- Decompose open neighborhoods of `sublevelSet fS1 0` and `sublevelSet fS1 (-2)` into disjoint
open stereographic arcs. -/
lemma fS1_sublevel_arcs {U V : Set S1} (hU : IsOpen U) (hBU : sublevelSet fS1 0 ⊆ U)
    (hV : IsOpen V) (hAV : sublevelSet fS1 (-2) ⊆ V) :
    ∃ rN rP rA : ℝ,
      1 < rN ∧ rN < 6 / 5 ∧
      1 / Real.sqrt 5 < rP ∧ rP < 7 / 10 ∧
      0 < rA ∧ rA < 1 ∧
      (∀ s ∈ Ioo (-rN) rN, s1ChartNeg.symm (euc1 s) ∈ U) ∧
      (∀ t ∈ Ioo (-rP) rP, s1ChartPos.symm (euc1 t) ∈ U) ∧
      (∀ s ∈ Ioo (-rA) rA, s1ChartNeg.symm (euc1 s) ∈ V) ∧
      sublevelSet fS1 0 ⊆
        (s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN)) ∪
        (s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP)) ∧
      sublevelSet fS1 (-2) ⊆ s1ChartNeg.symm '' (euc1 '' Ioo (-rA) rA) ∧
      Disjoint (s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN))
        (s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP)) := by
  let xa : ℝ := (1 - Real.sqrt 7) / 3
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs7_lo : (5 / 2 : ℝ) < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7, hs7]
  have hs7_hi : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7, hs7]
  have hxa_range : -1 < xa ∧ xa < -1 / 2 := by dsimp only [xa]; constructor <;> linarith
  let sa : ℝ := Real.sqrt ((1 + xa) / (1 - xa))
  have hsa_sq : sa ^ 2 = (1 + xa) / (1 - xa) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  have hsa_lt1 : sa < 1 := by
    have : sa ^ 2 < 1 := by rw [hsa_sq, div_lt_one (by linarith)]; linarith
    nlinarith
  let rb : ℝ := 1 / Real.sqrt 5
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lo : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hs5]
  have hrb_pos : 0 < rb := by dsimp only [rb]; positivity
  have hrb_lt : rb < 7 / 10 := by
    dsimp only [rb]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hSN_open : IsOpen {s : ℝ | s1ChartNeg.symm (euc1 s) ∈ U} :=
    hU.preimage ((s1ChartNeg.continuousOn_invFun.comp_continuous contDiff_euc1.continuous
      fun _ => trivial))
  have hSP_open : IsOpen {t : ℝ | s1ChartPos.symm (euc1 t) ∈ U} :=
    hU.preimage ((s1ChartPos.continuousOn_invFun.comp_continuous contDiff_euc1.continuous
      fun _ => trivial))
  have hSA_open : IsOpen {s : ℝ | s1ChartNeg.symm (euc1 s) ∈ V} :=
    hV.preimage ((s1ChartNeg.continuousOn_invFun.comp_continuous contDiff_euc1.continuous
      fun _ => trivial))
  obtain ⟨rN, hrN1, hrN2, hrN_sub⟩ := swell_Icc_subset_open (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 6 / 5) hSN_open fun s hs => hBU (by
      change -3 * ((s ^ 2 - 1) / (1 + s ^ 2)) ^ 2 + 2 * ((s ^ 2 - 1) / (1 + s ^ 2)) ≤ 0
      have hxle : (s ^ 2 - 1) / (1 + s ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [hs.1, hs.2]) (by positivity)
      nlinarith [sq_nonneg ((s ^ 2 - 1) / (1 + s ^ 2))])
  obtain ⟨rP, hrP1, hrP2, hrP_sub⟩ := swell_Icc_subset_open hrb_pos.le hrb_lt hSP_open
    fun t ht => hBU (by
      change -3 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + 2 * ((1 - t ^ 2) / (1 + t ^ 2)) ≤ 0
      have ht2 : t ^ 2 ≤ 1 / 5 := by
        have h1 : t ^ 2 ≤ rb ^ 2 := by nlinarith [ht.1, ht.2]
        have hrb2 : rb ^ 2 = 1 / 5 := by dsimp only [rb]; rw [one_div, inv_pow, hs5, one_div]
        linarith
      have hxge : 2 / 3 ≤ (1 - t ^ 2) / (1 + t ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      nlinarith)
  obtain ⟨rA, hrA1, hrA2, hrA_sub⟩ := swell_Icc_subset_open hsa_pos.le hsa_lt1 hSA_open
    fun s hs => hAV (by
      change -3 * ((s ^ 2 - 1) / (1 + s ^ 2)) ^ 2 + 2 * ((s ^ 2 - 1) / (1 + s ^ 2)) ≤ -2
      have hs2 : s ^ 2 ≤ (1 + xa) / (1 - xa) := by nlinarith [hs.1, hs.2, hsa_sq]
      have hxle : (s ^ 2 - 1) / (1 + s ^ 2) ≤ xa := by
        rw [div_le_iff₀ (by positivity)]
        rw [le_div_iff₀ (by linarith)] at hs2; nlinarith
      have hxa_eq : -3 * xa ^ 2 + 2 * xa = -2 := by
        dsimp only [xa]
        have : -3 * ((1 - Real.sqrt 7) / 3) ^ 2 + 2 * ((1 - Real.sqrt 7) / 3) =
            (1 - Real.sqrt 7 ^ 2) / 3 := by ring
        rw [this, hs7]; norm_num
      have hsub : -3 * ((s ^ 2 - 1) / (1 + s ^ 2)) ^ 2 + 2 * ((s ^ 2 - 1) / (1 + s ^ 2)) -
          (-3 * xa ^ 2 + 2 * xa) =
          (((s ^ 2 - 1) / (1 + s ^ 2)) - xa) * (-3 * ((s ^ 2 - 1) / (1 + s ^ 2)) - 3 * xa + 2) := by
        ring
      have hnp : (((s ^ 2 - 1) / (1 + s ^ 2)) - xa) *
          (-3 * ((s ^ 2 - 1) / (1 + s ^ 2)) - 3 * xa + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith)
  refine ⟨rN, rP, rA, hrN1, hrN2, hrP1, hrP2, lt_trans hsa_pos hrA1, hrA2,
    hrN_sub, hrP_sub, hrA_sub, ?_, ?_, ?_⟩
  · intro p hp
    change -3 * p.1.1 ^ 2 + 2 * p.1.1 ≤ 0 at hp
    have hor : p.1.1 ≤ 0 ∨ 2 / 3 ≤ p.1.1 := by
      by_contra h; push Not at h; nlinarith
    rcases hor with hle | hge
    · left
      have hps : p ∈ s1ChartNeg.source := by change p.1.1 ≠ 1; linarith
      let s : ℝ := s1ChartNeg p 0
      have hs2 : s ^ 2 ≤ 1 := by
        dsimp only [s]; change (p.1.2 / (1 - p.1.1)) ^ 2 ≤ 1
        have h1p : 0 < (1 - p.1.1) ^ 2 := sq_pos_of_pos (by linarith)
        rw [div_pow, div_le_one h1p]; nlinarith [p.2]
      refine ⟨euc1 s, ⟨s, ⟨by nlinarith, by nlinarith⟩, rfl⟩, ?_⟩
      rw [euc1_eta]; exact s1ChartNeg.left_inv hps
    · right
      have hps : p ∈ s1ChartPos.source := by change p.1.1 ≠ -1; linarith
      let t : ℝ := s1ChartPos p 0
      have ht2 : t ^ 2 ≤ rb ^ 2 := by
        have hrb2 : rb ^ 2 = 1 / 5 := by dsimp only [rb]; rw [one_div, inv_pow, hs5, one_div]
        rw [hrb2]; dsimp only [t]; change (p.1.2 / (1 + p.1.1)) ^ 2 ≤ 1 / 5
        have h1p : 0 < (1 + p.1.1) ^ 2 := sq_pos_of_pos (by linarith)
        rw [div_pow, div_le_div_iff₀ h1p (by norm_num)]; nlinarith [p.2]
      refine ⟨euc1 t, ⟨t, ⟨by nlinarith, by nlinarith⟩, rfl⟩, ?_⟩
      rw [euc1_eta]; exact s1ChartPos.left_inv hps
  · intro p hp
    change -3 * p.1.1 ^ 2 + 2 * p.1.1 ≤ -2 at hp
    have hle : p.1.1 ≤ xa := by
      by_contra hgt; push Not at hgt
      have hhi : p.1.1 ≤ 1 := by nlinarith [p.2, sq_nonneg p.1.2]
      have hpos_r : 1 < (1 + Real.sqrt 7) / 3 := by linarith
      have hfac : 3 * p.1.1 ^ 2 - 2 * p.1.1 - 2 =
          3 * (p.1.1 - xa) * (p.1.1 - (1 + Real.sqrt 7) / 3) := by
        dsimp only [xa]
        have : 3 * (p.1.1 - (1 - Real.sqrt 7) / 3) * (p.1.1 - (1 + Real.sqrt 7) / 3) =
            3 * p.1.1 ^ 2 - 2 * p.1.1 + (1 - Real.sqrt 7 ^ 2) / 3 := by ring
        rw [this, hs7]; ring
      have hneg : 3 * (p.1.1 - xa) * (p.1.1 - (1 + Real.sqrt 7) / 3) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hps : p ∈ s1ChartNeg.source := by change p.1.1 ≠ 1; linarith
    let s : ℝ := s1ChartNeg p 0
    have hs2 : s ^ 2 ≤ sa ^ 2 := by
      rw [hsa_sq]; dsimp only [s]; change (p.1.2 / (1 - p.1.1)) ^ 2 ≤ (1 + xa) / (1 - xa)
      have h1p : 0 < 1 - p.1.1 := by linarith
      have hpy : p.1.2 ^ 2 = (1 - p.1.1) * (1 + p.1.1) := by
        have hp2 := p.2; linear_combination hp2
      rw [div_pow, hpy, sq, mul_div_mul_left _ _ h1p.ne',
        div_le_div_iff₀ h1p (by linarith)]
      linarith
    have hrA_pos : 0 < rA := lt_trans hsa_pos hrA1
    have hs_abs : |s| < rA := by
      have : |s| ≤ sa := by
        rw [← abs_of_pos hsa_pos]; exact sq_le_sq.mp hs2
      linarith
    refine ⟨euc1 s, ⟨s, abs_lt.mp hs_abs, rfl⟩, ?_⟩
    rw [euc1_eta]; exact s1ChartNeg.left_inv hps
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, heq⟩
    have hx1 : (s1ChartNeg.symm (euc1 s)).1.1 < 1 / 3 := by
      change (s ^ 2 - 1) / (1 + s ^ 2) < 1 / 3
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsabs : |s| < 6 / 5 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have : s ^ 2 < (6 / 5) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)])
      linarith
    have hx2 : 1 / 3 < (s1ChartPos.symm (euc1 t)).1.1 := by
      change 1 / 3 < (1 - t ^ 2) / (1 + t ^ 2)
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have htabs : |t| < 7 / 10 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have : t ^ 2 < (7 / 10) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)])
      linarith
    rw [← heq] at hx1; linarith

lemma s1_arc_open (e : OpenPartialHomeomorph S1 (Euc 1)) (he : e.target = Set.univ) (r : ℝ) :
    IsOpen (e.symm '' (euc1 '' Ioo (-r) r)) := by
  have heq : euc1 '' Ioo (-r) r = {y : Euc 1 | y 0 ∈ Ioo (-r) r} := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hy; exact ⟨y 0, hy, euc1_eta y⟩
  have hW : IsOpen (euc1 '' Ioo (-r) r) := by
    rw [heq]; exact isOpen_Ioo.preimage (contDiff_coord 0).continuous
  have himg : e.symm '' (euc1 '' Ioo (-r) r) = e.source ∩ e ⁻¹' (euc1 '' Ioo (-r) r) := by
    ext p; constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt : y ∈ e.target := by rw [he]; trivial
      have hmap : e (e.symm y) = y := e.right_inv hyt
      have hmem : e (e.symm y) ∈ euc1 '' Ioo (-r) r := by rwa [hmap]
      exact ⟨e.map_target hyt, hmem⟩
    · rintro ⟨hps, hpy⟩; exact ⟨e p, hpy, e.left_inv hps⟩
  rw [himg]; exact e.continuousOn.isOpen_inter_preimage e.open_source hW

/-- Constant zero-form along a stereographic open arc when `extDerivForm 1 0 ω = 0`. -/
lemma s1_zeroForm_const_on_arc {e : OpenPartialHomeomorph S1 (Euc 1)}
    (he : e ∈ atlas (Euc 1) S1) {U : Set S1} (hU : IsOpen U)
    {ω : RawForm 1 S1 0} (hω : IsSmoothFormOn 1 0 U ω)
    (hdω : ∀ p ∈ U, extDerivForm 1 0 ω p = 0) {r : ℝ} (hr : 0 < r)
    (harc : ∀ t ∈ Ioo (-r) r, e.symm (euc1 t) ∈ U) :
    ∀ t ∈ Ioo (-r) r, ω (e.symm (euc1 t)) 0 = ω (e.symm (euc1 0)) 0 := by
  have het : e.target = Set.univ := by rcases he with rfl | rfl <;> rfl
  let g : ℝ → ℝ := fun t => ω (e.symm (euc1 t)) 0
  have hderiv0 : ∀ t ∈ Ioo (-r) r, HasDerivAt g 0 t := fun t ht => by
    have hy : euc1 t ∈ e.symm ⁻¹' U ∩ e.target := ⟨harc t ht, by simp [het]⟩
    have hce := chartForm_extDerivForm hU hω he hy
    have h0 : extDeriv (chartForm 1 0 e ω) (euc1 t) (fun _ => EuclideanSpace.single 0 1) = 0 := by
      rw [← hce]; dsimp only [chartForm]; rw [hdω _ (harc t ht)]; rfl
    rw [show chartForm 1 0 e ω = _ from funext (chartForm_zeroForm e ω),
      extDeriv_euc_zeroForm] at h0
    have hS : IsOpen (e.symm ⁻¹' U ∩ e.target) := isOpen_chart_preimage hU
    have hdiff : DifferentiableAt ℝ (fun y : Euc 1 => ω (e.symm y) 0) (euc1 t) :=
      (((isSmoothFormOn_zeroForm_iff.mp hω) e he).contDiffAt (hS.mem_nhds hy)).differentiableAt
        chart_mfderiv_ne_top
    have hc := hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_euc1 t)
    rwa [h0] at hc
  intro t ht
  exact (convex_Ioo (-r) r).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hderiv0 s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hd : fderivWithin ℝ g (Ioo (-r) r) s = fderiv ℝ g s :=
        fderivWithin_of_isOpen isOpen_Ioo hs
      rw [hd, (hderiv0 s hs).hasFDerivAt.fderiv]
      ext; simp)
    ht ⟨by linarith, hr⟩

/-- `H^0_dR(f⁰, f⁻²) ≅ ℝ`. -/
noncomputable def fS1_relH0_equiv :
    RelDeRhamCohomology 1 S1 (sublevelSet fS1 0) (sublevelSet fS1 (-2)) 0 ≃ₗ[ℝ] ℝ := by
  let B := sublevelSet fS1 0
  let A := sublevelSet fS1 (-2)
  let Z := relClosedZero 1 S1 B A
  let E := relExactZero 1 S1 B
  let φ : RawForm 1 S1 0 →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ω s1East 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ind : RawForm 1 S1 0 :=
    zeroFormOfFn 1 (fun p : S1 => by classical exact if (1 / 3 : ℝ) < p.1.1 then 1 else 0)
  have hEastB : s1East ∈ B := by change -3 * (1 : ℝ) ^ 2 + 2 * 1 ≤ 0; norm_num
  have hWestA : s1West ∈ A := by change -3 * (-1 : ℝ) ^ 2 + 2 * (-1) ≤ -2; norm_num
  have hind_Z : ind ∈ Z := by
    let U₁ : Set S1 := {p : S1 | p.1.1 < 1 / 3}
    let U₂ : Set S1 := {p : S1 | 1 / 3 < p.1.1}
    have hU₁ : IsOpen U₁ := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
    have hU₂ : IsOpen U₂ := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
    have hBU : B ⊆ U₁ ∪ U₂ := fun p hp => by
      change -3 * p.1.1 ^ 2 + 2 * p.1.1 ≤ 0 at hp
      by_cases h : p.1.1 < 1 / 3
      · exact Or.inl h
      · right; change 1 / 3 < p.1.1; nlinarith
    have hAU₁ : A ⊆ U₁ := fun p hp => by
      change -3 * p.1.1 ^ 2 + 2 * p.1.1 ≤ -2 at hp
      change p.1.1 < 1 / 3; by_contra h; nlinarith [p.2, sq_nonneg p.1.2]
    have hind_U₁ : ∀ p ∈ U₁, ind p = 0 := fun p hp => by
      have hn : ¬ ((1 / 3 : ℝ) < p.1.1) := not_lt.mpr (le_of_lt hp)
      ext v; change (if (1 / 3 : ℝ) < p.1.1 then (1 : ℝ) else 0) = 0; rw [if_neg hn]
    have hind_U₂ : ∀ p ∈ U₂, ind p = (zeroFormOfFn 1 (fun _ => 1)) p := fun p hp => by
      have hy : (1 / 3 : ℝ) < p.1.1 := hp
      ext v; change (if (1 / 3 : ℝ) < p.1.1 then (1 : ℝ) else 0) = 1; rw [if_pos hy]
    have hsm : IsSmoothFormOn 1 0 (U₁ ∪ U₂) ind := by
      rw [isSmoothFormOn_zeroForm_iff]; intro e _ y hy
      rcases hy.1 with h1 | h2
      · have hO : IsOpen (e.symm ⁻¹' U₁ ∩ e.target) := isOpen_chart_preimage hU₁
        refine (((contDiffOn_const (c := (0 : ℝ)) (s := e.symm ⁻¹' U₁ ∩ e.target)).congr
          fun z hz => by rw [hind_U₁ _ hz.1]; rfl).contDiffAt
          (hO.mem_nhds ⟨h1, hy.2⟩)).contDiffWithinAt
      · have hO : IsOpen (e.symm ⁻¹' U₂ ∩ e.target) := isOpen_chart_preimage hU₂
        refine (((contDiffOn_const (c := (1 : ℝ)) (s := e.symm ⁻¹' U₂ ∩ e.target)).congr
          fun z hz => by
            exact congrArg (fun β => β 0) (hind_U₂ _ hz.1)).contDiffAt
          (hO.mem_nhds ⟨h2, hy.2⟩)).contDiffWithinAt
    have hcl : ∀ p ∈ U₁ ∪ U₂, extDerivForm 1 0 ind p = 0 := fun p hp => by
      rcases hp with h1 | h2
      · rw [extDerivForm_congr hU₁ (fun q hq => hind_U₁ q hq) h1]
        exact congrFun (extDerivForm_zero (d := 1) (k := 0) (M := S1)) p
      · rw [extDerivForm_congr hU₂ (fun q hq => hind_U₂ q hq) h2]
        dsimp only [extDerivForm]
        have hc : chartForm 1 0 (chartAt (Euc 1) p) (zeroFormOfFn 1 fun _ => 1) =
            fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc 1) (Fin 0) 1 := by
          ext z v; rfl
        rw [hc, extDeriv_const_zero]; ext v; rfl
    exact ⟨⟨U₁ ∪ U₂, hU₁.union hU₂, hBU, hsm, hcl⟩, ⟨U₁, hU₁, hAU₁, hind_U₁⟩⟩
  refine subQuot_equiv_real
    ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, isSmoothFormOn_zero _,
      fun _ _ => by rw [extDerivForm_zero]; rfl⟩,
     ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ => rfl⟩⟩
    (fun u ⟨⟨Uu, hUu, hBUu, hsu, hdu⟩, ⟨Vu, hVu, hAVu, hvu⟩⟩
         v ⟨⟨Uv, hUv, hBUv, hsv, hdv⟩, ⟨Vv, hVv, hAVv, hvv⟩⟩ =>
      ⟨⟨Uu ∩ Uv, hUu.inter hUv, Set.subset_inter hBUu hBUv,
        isSmoothFormOn_add (isSmoothFormOn_mono Set.inter_subset_left hsu)
          (isSmoothFormOn_mono Set.inter_subset_right hsv),
        fun x hx => by
          rw [extDerivForm_add (hUu.inter hUv) (isSmoothFormOn_mono Set.inter_subset_left hsu)
            (isSmoothFormOn_mono Set.inter_subset_right hsv) hx, hdu x hx.1, hdv x hx.2, add_zero]⟩,
       ⟨Vu ∩ Vv, hVu.inter hVv, Set.subset_inter hAVu hAVv,
        fun x hx => by simp [hvu x hx.1, hvv x hx.2]⟩⟩)
    (fun c u ⟨⟨Uu, hUu, hBUu, hsu, hdu⟩, ⟨Vu, hVu, hAVu, hvu⟩⟩ =>
      ⟨⟨Uu, hUu, hBUu, isSmoothFormOn_smul c hsu,
        fun x hx => by rw [extDerivForm_smul, hdu x hx, smul_zero]⟩,
       ⟨Vu, hVu, hAVu, fun x hx => by simp [hvu x hx]⟩⟩)
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ => rfl⟩
    (fun u ⟨Uu, hUu, hBUu, hu⟩ v ⟨Uv, hUv, hBUv, hv⟩ =>
      ⟨Uu ∩ Uv, hUu.inter hUv, Set.subset_inter hBUu hBUv,
       fun x hx => by simp [hu x hx.1, hv x hx.2]⟩)
    (fun c u ⟨Uu, hUu, hBUu, hu⟩ =>
      ⟨Uu, hUu, hBUu, fun x hx => by simp [hu x hx]⟩)
    φ
    (fun u ⟨Uu, _, hBUu, hu⟩ _ => by change u s1East 0 = 0; rw [hu s1East (hBUu hEastB)]; rfl)
    (fun u ⟨⟨Uu, hUu, hBUu, hsu, hdu⟩, ⟨Vu, hVu, hAVu, hvu⟩⟩ hφ0 => ?_)
    ind hind_Z
    (by have h13 : (1 / 3 : ℝ) < s1East.1.1 := by change (1 / 3 : ℝ) < 1; norm_num
        change (if (1 / 3 : ℝ) < s1East.1.1 then (1 : ℝ) else 0) = 1
        rw [if_pos h13])
  obtain ⟨rN, rP, _, hrN1, _, hrP1, _, _, _, hNU, hPU, _, hBcov, _, _⟩ :=
    fS1_sublevel_arcs hUu hBUu hVu hAVu
  have hrN0 : 0 < rN := by linarith
  have hrP0 : 0 < rP := lt_trans (by positivity) hrP1
  have hconstN := s1_zeroForm_const_on_arc (Or.inr rfl) hUu hsu hdu hrN0 hNU
  have hconstP := s1_zeroForm_const_on_arc (Or.inl rfl) hUu hsu hdu hrP0 hPU
  have hW0 : s1ChartNeg.symm (euc1 0) = s1West := by
    apply Subtype.ext; apply Prod.ext
    · change ((0 : ℝ) ^ 2 - 1) / (1 + 0 ^ 2) = -1; norm_num
    · change 2 * (0 : ℝ) / (1 + 0 ^ 2) = 0; norm_num
  have hE0 : s1ChartPos.symm (euc1 0) = s1East := by
    apply Subtype.ext; apply Prod.ext
    · change (1 - (0 : ℝ) ^ 2) / (1 + 0 ^ 2) = 1; norm_num
    · change 2 * (0 : ℝ) / (1 + 0 ^ 2) = 0; norm_num
  refine ⟨(s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN)) ∪
    (s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP)),
    (s1_arc_open s1ChartNeg rfl rN).union (s1_arc_open s1ChartPos rfl rP), hBcov, ?_⟩
  rintro _ (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
  · ext v; rw [Subsingleton.elim v 0, hconstN s hs, hW0, hvu s1West (hAVu hWestA)]; rfl
  · ext v; rw [Subsingleton.elim v 0, hconstP t ht, hE0]; exact hφ0

/-- Integrating a smooth `1`-form on a stereographic open arc of `S¹`. -/
lemma s1_integrate_on_arc {e : OpenPartialHomeomorph S1 (Euc 1)}
    (he : e ∈ atlas (Euc 1) S1) {U : Set S1} (_hU : IsOpen U)
    {ω : RawForm 1 S1 1} (hω : IsSmoothFormOn 1 1 U ω) {r : ℝ} (hr : 0 < r)
    (harc : ∀ t ∈ Ioo (-r) r, e.symm (euc1 t) ∈ U) (c₀ : ℝ) :
    ∃ F : ℝ → ℝ, F 0 = c₀ ∧ ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r) r) ∧
      ∀ p ∈ e.symm '' (euc1 '' Ioo (-r) r),
        extDerivForm 1 0 (zeroFormOfFn 1 (fun q => F (e q 0))) p = ω p := by
  have het : e.target = Set.univ := by rcases he with rfl | rfl <;> rfl
  let ev1 : (Euc 1 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun α => α (fun _ => EuclideanSpace.single 0 1)
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      cont := continuous_eval_const _ }
  let a : ℝ → ℝ := fun t => ev1 (chartForm 1 1 e ω (euc1 t))
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Ioo (-r) r) :=
    ev1.contDiff.comp_contDiffOn
      ((hω e he).comp contDiff_euc1.contDiffOn fun t ht => ⟨harc t ht, by simp [het]⟩)
  obtain ⟨F, hF0, hF_cd, hF_deriv⟩ := poincare_1d_Ioo (neg_lt_zero.mpr hr) hr ha c₀
  let α : RawForm 1 S1 0 := zeroFormOfFn 1 (fun q => F (e q 0))
  let W : Set S1 := e.symm '' (euc1 '' Ioo (-r) r)
  have hW : IsOpen W := s1_arc_open e het r
  have hα_sm : IsSmoothFormOn 1 0 W α := by
    rw [isSmoothFormOn_zeroForm_iff]; intro e' he'
    have htr : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Euc 1 => (e (e'.symm y)) 0)
        (e'.symm ⁻¹' W ∩ e'.target) := by
      have hm := chart_transition_contDiffOn he' he
      refine (contDiff_coord 0).comp_contDiffOn (hm.mono fun y hy => ⟨?_, hy.2⟩)
      rcases hy.1 with ⟨z, _, hz⟩
      change e'.symm y ∈ e.source; rw [← hz]
      exact e.map_target (by rw [het]; exact Set.mem_univ z)
    exact hF_cd.comp htr fun y hy => by
      rcases hy.1 with ⟨_, ⟨t, ht, rfl⟩, hz⟩
      rw [← hz, e.right_inv (by simp [het])]; exact ht
  refine ⟨F, hF0, hF_cd, fun p hp => ?_⟩
  rcases hp with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hps : e.symm (euc1 t) ∈ e.source := e.map_target (by simp [het])
  have hdiff : chartForm 1 1 e (extDerivForm 1 0 α - ω) (e (e.symm (euc1 t))) = 0 := by
    rw [e.right_inv (by simp [het])]
    have h1 := chartForm_extDerivForm hW hα_sm he
      ⟨⟨euc1 t, ⟨t, ht, rfl⟩, rfl⟩, by simp [het]⟩
    have hcf : chartForm 1 0 e α = fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc 1) (Fin 0) (F (y 0)) := by
      ext y v
      change F (e (e.symm y) 0) = F (y 0)
      rw [e.right_inv (by simp [het])]
    have hfdF : fderiv ℝ (fun y : Euc 1 => F (y 0)) (euc1 t) =
        (a t) • (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ) := by
      let pr : Euc 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
      have hfd := ((hF_deriv t ht).hasFDerivAt.comp (euc1 t) pr.hasFDerivAt).fderiv
      change fderiv ℝ (F ∘ pr) (euc1 t) = a t • pr
      rw [hfd]; ext w; simp [pr, mul_comm]
    change chartForm 1 1 e (extDerivForm 1 0 α) (euc1 t) - chartForm 1 1 e ω (euc1 t) = 0
    rw [h1, hcf]; ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      extDeriv_euc_zeroForm, hfdF, smul_apply, smul_eq_mul]
    have heta := DFunLike.congr_fun (euc1Form1_eta (chartForm 1 1 e ω (euc1 t))) v
    rw [heta]; simp [euc1Form1, a, ev1]
  exact sub_eq_zero.mp (form_eq_zero_of_chartForm he hps hdiff)

/-- Smoothness of a `0`-form glued on two disjoint stereographic open arcs of `S¹`. -/
lemma s1_glue_zeroForm_smooth {rN rP : ℝ} {FN FP : ℝ → ℝ}
    (hFN : ContDiffOn ℝ (⊤ : ℕ∞) FN (Ioo (-rN) rN))
    (hFP : ContDiffOn ℝ (⊤ : ℕ∞) FP (Ioo (-rP) rP))
    (hdisj : Disjoint (s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN))
      (s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP))) :
    let WN := s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN)
    let WP := s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP)
    let α : RawForm 1 S1 0 := zeroFormOfFn 1 (fun p =>
      by classical exact if p ∈ WN then FN (s1ChartNeg p 0) else FP (s1ChartPos p 0))
    IsSmoothFormOn 1 0 (WN ∪ WP) α ∧
      (∀ p ∈ WN, α p = zeroFormOfFn 1 (fun q => FN (s1ChartNeg q 0)) p) ∧
      (∀ p ∈ WP, α p = zeroFormOfFn 1 (fun q => FP (s1ChartPos q 0)) p) := by
  classical
  intro WN WP α
  have hWN : IsOpen WN := s1_arc_open s1ChartNeg rfl rN
  have hWP : IsOpen WP := s1_arc_open s1ChartPos rfl rP
  have h1 : ∀ p ∈ WN, α p = zeroFormOfFn 1 (fun q => FN (s1ChartNeg q 0)) p := fun p hp => by
    dsimp only [α, zeroFormOfFn]; rw [if_pos hp]
  have h2 : ∀ p ∈ WP, α p = zeroFormOfFn 1 (fun q => FP (s1ChartPos q 0)) p := fun p hp => by
    dsimp only [α, zeroFormOfFn]; rw [if_neg (Set.disjoint_right.mp hdisj hp)]
  have hsm_arc : ∀ (e : OpenPartialHomeomorph S1 (Euc 1)), e ∈ atlas (Euc 1) S1 →
      e.target = Set.univ → ∀ (r : ℝ) (F : ℝ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-r) r) →
      IsSmoothFormOn 1 0 (e.symm '' (euc1 '' Ioo (-r) r))
        (zeroFormOfFn 1 fun q => F (e q 0)) := fun e he het r F hF => by
    rw [isSmoothFormOn_zeroForm_iff]; intro e' he'
    have hm := chart_transition_contDiffOn he' he
    refine hF.comp ((contDiff_coord 0).comp_contDiffOn (hm.mono fun y hy => ⟨?_, hy.2⟩))
      fun y hy => ?_
    · rcases hy.1 with ⟨z, _, hz⟩
      change e'.symm y ∈ e.source; rw [← hz]
      exact e.map_target (by rw [het]; exact Set.mem_univ z)
    · rcases hy.1 with ⟨_, ⟨t, ht, rfl⟩, hz⟩; rw [← hz, e.right_inv (by simp [het])]; exact ht
  have hsN := isSmoothFormOn_congr (hsm_arc s1ChartNeg (Or.inr rfl) rfl rN FN hFN)
    fun p hp => (h1 p hp).symm
  have hsP := isSmoothFormOn_congr (hsm_arc s1ChartPos (Or.inl rfl) rfl rP FP hFP)
    fun p hp => (h2 p hp).symm
  refine ⟨fun e he y hy => ?_, h1, h2⟩
  rcases hy.1 with hN | hP
  · have hS : IsOpen (e.symm ⁻¹' WN ∩ e.target) := by
      simpa [Set.inter_comm] using e.continuousOn_invFun.isOpen_inter_preimage e.open_target hWN
    exact ((hsN e he).contDiffAt (hS.mem_nhds ⟨hN, hy.2⟩)).contDiffWithinAt
  · have hS : IsOpen (e.symm ⁻¹' WP ∩ e.target) := by
      simpa [Set.inter_comm] using e.continuousOn_invFun.isOpen_inter_preimage e.open_target hWP
    exact ((hsP e he).contDiffAt (hS.mem_nhds ⟨hP, hy.2⟩)).contDiffWithinAt

/-- `H^{k+1}_dR(f⁰, f⁻²) = 0` for all `k : ℕ`. -/
lemma fS1_relHsucc_subsingleton (k : ℕ) :
    Subsingleton (RelDeRhamCohomology 1 S1 (sublevelSet fS1 0) (sublevelSet fS1 (-2)) (k + 1)) := by
  refine subQuot_subsingleton ?_
  rcases k with _ | _ | j
  · rintro ⟨ω, θ⟩ ⟨⟨U, hU, hBU, hω, _⟩, ⟨V, hV, hAV, hθ, hωθ⟩⟩
    obtain ⟨rN, rP, rA, hrN1, _, hrP1, _, hrA0, hrA1, hNU, hPU, hAV', hBcov, hAcov, hdisj⟩ :=
      fS1_sublevel_arcs hU hBU hV hAV
    have hrN0 : 0 < rN := by linarith
    have hrP0 : 0 < rP := lt_trans (by positivity) hrP1
    obtain ⟨FN, hFN0, hFN_cd, hFN_d⟩ :=
      s1_integrate_on_arc (Or.inr rfl) hU hω hrN0 hNU (θ (s1ChartNeg.symm (euc1 0)) 0)
    obtain ⟨FP, _, hFP_cd, hFP_d⟩ :=
      s1_integrate_on_arc (Or.inl rfl) hU hω hrP0 hPU 0
    obtain ⟨hα_sm, hαN, hαP⟩ := s1_glue_zeroForm_smooth hFN_cd hFP_cd hdisj
    let WN := s1ChartNeg.symm '' (euc1 '' Ioo (-rN) rN)
    let WP := s1ChartPos.symm '' (euc1 '' Ioo (-rP) rP)
    let WA := s1ChartNeg.symm '' (euc1 '' Ioo (-rA) rA)
    have hWN : IsOpen WN := s1_arc_open s1ChartNeg rfl rN
    have hWP : IsOpen WP := s1_arc_open s1ChartPos rfl rP
    have hWA : IsOpen WA := s1_arc_open s1ChartNeg rfl rA
    have hWA_WN : WA ⊆ WN := by
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨euc1 s, ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, rfl⟩
    let α : RawForm 1 S1 0 := zeroFormOfFn 1 (fun p =>
      by classical exact if p ∈ WN then FN (s1ChartNeg p 0) else FP (s1ChartPos p 0))
    refine ⟨α, WN ∪ WP, WA, hWN.union hWP, hBcov, hα_sm, ?_, hWA, hAcov, ?_⟩
    · rintro p (hp | hp)
      · rw [extDerivForm_congr hWN hαN hp, hFN_d p hp]
      · rw [extDerivForm_congr hWP hαP hp, hFP_d p hp]
    · have hdiff_sm : IsSmoothFormOn 1 0 WA (θ + (-1 : ℝ) • α) :=
        isSmoothFormOn_add (isSmoothFormOn_mono (by rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact hAV' s hs) hθ)
          (isSmoothFormOn_smul (-1) (isSmoothFormOn_mono (hWA_WN.trans Set.subset_union_left) hα_sm))
      have hdiff_cl : ∀ p ∈ WA, extDerivForm 1 0 (θ + (-1 : ℝ) • α) p = 0 := fun p hp => by
        rcases hp with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        have hpA : s1ChartNeg.symm (euc1 s) ∈ WA := ⟨euc1 s, ⟨s, hs, rfl⟩, rfl⟩
        rw [extDerivForm_add hWA
          (isSmoothFormOn_mono (by rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact hAV' t ht) hθ)
          (isSmoothFormOn_smul (-1)
            (isSmoothFormOn_mono (hWA_WN.trans Set.subset_union_left) hα_sm)) hpA,
          extDerivForm_smul, ← hωθ _ (hAV' s hs),
          extDerivForm_congr hWN hαN (hWA_WN hpA), hFN_d _ (hWA_WN hpA)]
        ext v; simp
      have hconst := s1_zeroForm_const_on_arc (Or.inr rfl) hWA hdiff_sm hdiff_cl hrA0
        fun s hs => ⟨euc1 s, ⟨s, hs, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      ext v; rw [Subsingleton.elim v 0]
      have hc := hconst s hs
      have h0A : s1ChartNeg.symm (euc1 0) ∈ WN := ⟨euc1 0, ⟨0, ⟨by linarith, hrN0⟩, rfl⟩, rfl⟩
      have hα0 : α (s1ChartNeg.symm (euc1 0)) 0 = θ (s1ChartNeg.symm (euc1 0)) 0 := by
        have heq := congrArg (fun β => β 0) (hαN _ h0A)
        refine heq.trans ?_
        change FN (s1ChartNeg (s1ChartNeg.symm (euc1 0)) 0) = _
        rw [s1ChartNeg.right_inv trivial]; exact hFN0
      simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hα0] at hc
      linarith
  · rintro ⟨ω, θ⟩ ⟨_, ⟨V, hV, hAV, hθ, _⟩⟩
    obtain ⟨_, _, rA, _, _, _, _, hrA0, _, _, _, hAV', _, hAcov, _⟩ :=
      fS1_sublevel_arcs isOpen_univ (Set.subset_univ _) hV hAV
    obtain ⟨FA, _, hFA_cd, hFA_d⟩ :=
      s1_integrate_on_arc (Or.inr rfl) hV hθ hrA0 hAV' 0
    let WA := s1ChartNeg.symm '' (euc1 '' Ioo (-rA) rA)
    have hWA : IsOpen WA := s1_arc_open s1ChartNeg rfl rA
    let β : RawForm 1 S1 0 := zeroFormOfFn 1 (fun q => -FA (s1ChartNeg q 0))
    have hβ_eq : β = (-1 : ℝ) • zeroFormOfFn 1 (fun q => FA (s1ChartNeg q 0)) := by
      ext q v; change -FA _ = (-1 : ℝ) * FA _; ring
    have hβ_sm : IsSmoothFormOn 1 0 WA β := by
      rw [isSmoothFormOn_zeroForm_iff]; intro e' he'
      have hm := chart_transition_contDiffOn he' (Or.inr rfl : s1ChartNeg ∈ atlas (Euc 1) S1)
      refine hFA_cd.neg.comp ((contDiff_coord 0).comp_contDiffOn (hm.mono fun y hy => ⟨?_, hy.2⟩))
        fun y hy => ?_
      · rcases hy.1 with ⟨_, _, hz⟩
        change e'.symm y ∈ s1ChartNeg.source; rw [← hz]
        exact s1ChartNeg.map_target trivial
      · rcases hy.1 with ⟨_, ⟨s, hs, rfl⟩, hz⟩
        have hzy : e'.symm y = s1ChartNeg.symm (euc1 s) := hz.symm
        rw [hzy, s1ChartNeg.right_inv trivial]; exact hs
    refine ⟨0, β, Set.univ, WA, isOpen_univ, Set.subset_univ _, isSmoothFormOn_zero _,
      fun p _ => by rw [rawForm_eq_zero_of_lt (by omega) ω, extDerivForm_zero],
      hWA, hAcov, hβ_sm, fun p hp => ?_⟩
    rw [hβ_eq, extDerivForm_smul, hFA_d p hp]; ext v; simp
  · rintro ⟨ω, θ⟩ _
    refine ⟨0, 0, Set.univ, Set.univ, isOpen_univ, Set.subset_univ _, isSmoothFormOn_zero _,
      fun p _ => by rw [rawForm_eq_zero_of_lt (by omega) ω, extDerivForm_zero],
      isOpen_univ, Set.subset_univ _, isSmoothFormOn_zero _,
      fun p _ => by rw [rawForm_eq_zero_of_lt (by omega) θ, extDerivForm_zero]; simp⟩

/-! ## Section 4: The real projective plane `N = ℝP²`, `H^*_dR(ℝP²)`, and disproof -/

/-- The unit `2`-sphere `S² ⊆ ℝ³`. -/
def S2 : Type :=
  {x : Fin 3 → ℝ // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

instance : TopologicalSpace S2 := by unfold S2; infer_instance

instance : CompactSpace S2 := by
  refine isCompact_iff_compactSpace.mp ?_
  have hcl : IsClosed {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1} :=
    isClosed_eq ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
      ((continuous_apply 2).pow 2)) continuous_const
  refine (isCompact_closedBall (0 : Fin 3 → ℝ) 2).of_isClosed_subset hcl fun x hx => ?_
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
  have hb : ∀ a : ℝ, a ^ 2 ≤ 1 → |a| ≤ 2 := fun a ha =>
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  intro i; fin_cases i
  · simpa using hb (x 0) (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
  · simpa using hb (x 1) (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)])
  · simpa using hb (x 2) (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])

def s2Setoid : Setoid S2 where
  r x y := x.1 = y.1 ∨ x.1 = -y.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro x y (h | h); exacts [Or.inl h.symm, Or.inr (by rw [h, neg_neg])]
      trans := by
        rintro x y z (h1 | h1) (h2 | h2)
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1.trans h2)
        · exact Or.inr (by rw [h1, h2])
        · exact Or.inl (by rw [h1, h2, neg_neg]) }

/-- The real projective plane `ℝP² = S² / {±1}`. -/
def RP2 : Type :=
  Quotient s2Setoid

instance : TopologicalSpace RP2 := inferInstanceAs (TopologicalSpace (Quotient s2Setoid))

instance : CompactSpace RP2 :=
  Quotient.compactSpace

def rp2Base0 : RP2 := Quotient.mk s2Setoid ⟨![1, 0, 0], by simp⟩
def rp2Base1 : RP2 := Quotient.mk s2Setoid ⟨![0, 1, 0], by simp⟩

instance : Nonempty RP2 := ⟨rp2Base0⟩

/-- Veronese embedding `⟦x⟧ ↦ (x_i x_j)` certifying Hausdorffness and smooth functions on `ℝP²`. -/
def rp2Ver (q : RP2) (i j : Fin 3) : ℝ :=
  Quotient.liftOn q (fun x : S2 => x.1 i * x.1 j) fun x y h => by
    rcases h with h | h
    · simp [h]
    · have hi : x.1 i = -y.1 i := congrFun h i
      have hj : x.1 j = -y.1 j := congrFun h j
      rw [hi, hj]; ring

lemma continuous_rp2Ver (i j : Fin 3) : Continuous (fun q : RP2 => rp2Ver q i j) :=
  continuous_quot_lift _
    (((continuous_apply i).comp continuous_subtype_val).mul
      ((continuous_apply j).comp continuous_subtype_val))

lemma rp2Ver_injective : Function.Injective rp2Ver := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with | h x =>
  induction q₂ using Quotient.inductionOn with | h y =>
  apply Quotient.sound
  have hxy : ∀ i j : Fin 3, x.1 i * x.1 j = y.1 i * y.1 j := fun i j =>
    congrFun (congrFun h i) j
  have hex : ∃ k : Fin 3, x.1 k ≠ 0 := by
    by_contra hall; push Not at hall
    have := x.2; simp [hall 0, hall 1, hall 2] at this
  rcases hex with ⟨k, hxk⟩
  have hk2 : x.1 k ^ 2 = y.1 k ^ 2 := by simpa [sq] using hxy k k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk2 with hk | hk
  · left; ext i
    exact mul_right_cancel₀ hxk (by rw [hxy i k, hk])
  · right; ext i
    exact mul_right_cancel₀ hxk (by rw [hxy i k, hk]; simp)

instance : T2Space RP2 :=
  T2Space.of_injective_continuous rp2Ver_injective
    (continuous_pi fun i => continuous_pi fun j => continuous_rp2Ver i j)

lemma rp2_eq_of_proj {x y : Fin 3 → ℝ} {hx hy} {c : ℝ} (hc : c ≠ 0) (h : x = c • y) :
    Quotient.mk s2Setoid ⟨x, hx⟩ = Quotient.mk s2Setoid ⟨y, hy⟩ := by
  apply Quotient.sound
  have hc2 : c ^ 2 = 1 := by
    have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = c ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
      simp [h]; ring
    rw [hx, hy, mul_one] at h1; exact h1.symm
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · left; simpa using h
  · right; ext i; simpa using congrFun h i

/-- Unit normalization of a nonzero vector with one coordinate equal to `1`. -/
noncomputable def rp2MkHom (i : Fin 3) (y : Euc 2) : RP2 :=
  let r : ℝ := (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹
  let v : Fin 3 → ℝ :=
    match i with
    | 0 => ![r, r * y 0, r * y 1]
    | 1 => ![r * y 0, r, r * y 1]
    | 2 => ![r * y 0, r * y 1, r]
  Quotient.mk s2Setoid ⟨v, by
    have hpos : 0 < 1 + y 0 ^ 2 + y 1 ^ 2 := by positivity
    have hr2 : r ^ 2 = (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ := by
      dsimp only [r]; rw [inv_pow, Real.sq_sqrt hpos.le]
    have hsum : r ^ 2 + (r * y 0) ^ 2 + (r * y 1) ^ 2 = 1 := by
      have : r ^ 2 + (r * y 0) ^ 2 + (r * y 1) ^ 2 = r ^ 2 * (1 + y 0 ^ 2 + y 1 ^ 2) := by ring
      rw [this, hr2, inv_mul_cancel₀ hpos.ne']
    fin_cases i <;> (dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith)⟩

/-- Pair of non-`i` indices in canonical order `(1, 2)`, `(0, 2)`, `(0, 1)`. -/
def rp2Other : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- The three standard homogeneous affine charts `U_0, U_1, U_2 ≅ ℝ²` on `ℝP²`. -/
noncomputable def rp2Chart (i : Fin 3) : OpenPartialHomeomorph RP2 (Euc 2) where
  toFun q := euc2 (rp2Ver q (rp2Other i).1 i / rp2Ver q i i)
    (rp2Ver q (rp2Other i).2 i / rp2Ver q i i)
  invFun y := rp2MkHom i y
  source := {q : RP2 | rp2Ver q i i ≠ 0}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' y _ := by
    have hpos : 0 < (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ := by positivity
    fin_cases i <;> (change _ * _ ≠ 0; dsimp only [rp2MkHom, rp2Ver]; exact mul_ne_zero hpos.ne' hpos.ne')
  left_inv' q hq := by
    induction q using Quotient.inductionOn with | h x =>
    change x.1 i * x.1 i ≠ 0 at hq
    have hxi : x.1 i ≠ 0 := fun h0 => hq (by simp [h0])
    let u₁ : ℝ := x.1 (rp2Other i).1 * x.1 i / (x.1 i * x.1 i)
    let u₂ : ℝ := x.1 (rp2Other i).2 * x.1 i / (x.1 i * x.1 i)
    have hu₁ : u₁ = x.1 (rp2Other i).1 / x.1 i := mul_div_mul_right _ _ hxi
    have hu₂ : u₂ = x.1 (rp2Other i).2 / x.1 i := mul_div_mul_right _ _ hxi
    let r : ℝ := (Real.sqrt (1 + (euc2 u₁ u₂ 0) ^ 2 + (euc2 u₁ u₂ 1) ^ 2))⁻¹
    have hr : r ≠ 0 := by dsimp only [r]; positivity
    refine rp2_eq_of_proj (c := r / x.1 i) (div_ne_zero hr hxi) ?_
    ext j
    have hm1 : r * u₁ = r / x.1 i * x.1 (rp2Other i).1 := by rw [hu₁]; field_simp
    have hm2 : r * u₂ = r / x.1 i * x.1 (rp2Other i).2 := by rw [hu₂]; field_simp
    have hm0 : r = r / x.1 i * x.1 i := by field_simp
    fin_cases i <;> fin_cases j
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm1
    · exact hm0
    · exact hm2
    · exact hm1
    · exact hm2
    · exact hm0
  right_inv' y _ := by
    have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
    have h1 : ∀ a : ℝ, ((Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * a) *
        (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ /
        ((Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹) = a :=
      fun a => by field_simp
    ext k
    fin_cases i <;> fin_cases k <;> exact h1 _
  open_source := isOpen_ne.preimage (continuous_rp2Ver i i)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine contDiff_euc2.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (continuous_rp2Ver _ i).continuousOn.div (continuous_rp2Ver i i).continuousOn
        fun _ h => h
    · exact (continuous_rp2Ver _ i).continuousOn.div (continuous_rp2Ver i i).continuousOn
        fun _ h => h
  continuousOn_invFun := by
    refine Continuous.continuousOn (continuous_quot_mk.comp (Continuous.subtype_mk ?_ _))
    have hc0 : Continuous (fun y : Euc 2 => y 0) := (contDiff_coord 0).continuous
    have hc1 : Continuous (fun y : Euc 2 => y 1) := (contDiff_coord 1).continuous
    have hcr : Continuous (fun y : Euc 2 => (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹) :=
      (((continuous_const.add (hc0.pow 2)).add (hc1.pow 2)).sqrt).inv₀ fun y =>
        (Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + y 0 ^ 2 + y 1 ^ 2 by positivity)).ne'
    refine continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simpa using (by first | exact hcr | exact hcr.mul hc0 | exact hcr.mul hc1)

lemma rp2_cover (q : RP2) : rp2Ver q 0 0 ≠ 0 ∨ rp2Ver q 1 1 ≠ 0 ∨ rp2Ver q 2 2 ≠ 0 := by
  induction q using Quotient.inductionOn with | h x =>
  have hsum : rp2Ver (Quotient.mk s2Setoid x) 0 0 + rp2Ver (Quotient.mk s2Setoid x) 1 1 +
      rp2Ver (Quotient.mk s2Setoid x) 2 2 = 1 := by
    simpa [rp2Ver, sq] using x.2
  by_contra h; push Not at h; linarith

noncomputable instance : ChartedSpace (Euc 2) RP2 where
  atlas := Set.range rp2Chart
  chartAt q := by
    classical
    exact if rp2Ver q 0 0 ≠ 0 then rp2Chart 0
      else if rp2Ver q 1 1 ≠ 0 then rp2Chart 1 else rp2Chart 2
  mem_chart_source q := by
    classical
    by_cases h0 : rp2Ver q 0 0 ≠ 0
    · rw [if_pos h0]; exact h0
    · rw [if_neg h0]
      by_cases h1 : rp2Ver q 1 1 ≠ 0
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1]
        rcases rp2_cover q with hc | hc | hc
        · exact absurd hc h0
        · exact absurd hc h1
        · exact hc
  chart_mem_atlas q := by
    classical
    by_cases h0 : rp2Ver q 0 0 ≠ 0
    · rw [if_pos h0]; exact ⟨0, rfl⟩
    · rw [if_neg h0]
      by_cases h1 : rp2Ver q 1 1 ≠ 0
      · rw [if_pos h1]; exact ⟨1, rfl⟩
      · rw [if_neg h1]; exact ⟨2, rfl⟩

lemma rp2_ratio_inv {r a : ℝ} (hr : r ≠ 0) (ha : a ≠ 0) :
    r * (r * a) / ((r * a) * (r * a)) = a⁻¹ := by field_simp

lemma rp2_ratio_div {r a b : ℝ} (hr : r ≠ 0) (ha : a ≠ 0) :
    (r * b) * (r * a) / ((r * a) * (r * a)) = b / a := by field_simp

lemma rp2_trans_01 {y : Euc 2} (hy : y 0 ≠ 0) :
    rp2Chart 1 ((rp2Chart 0).symm y) = euc2 (y 0)⁻¹ (y 1 / y 0) := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_inv hr hy
  · exact rp2_ratio_div hr hy

lemma rp2_trans_10 {y : Euc 2} (hy : y 0 ≠ 0) :
    rp2Chart 0 ((rp2Chart 1).symm y) = euc2 (y 0)⁻¹ (y 1 / y 0) := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_inv hr hy
  · exact rp2_ratio_div hr hy

lemma rp2_trans_02 {y : Euc 2} (hy : y 1 ≠ 0) :
    rp2Chart 2 ((rp2Chart 0).symm y) = euc2 (y 1)⁻¹ (y 0 / y 1) := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_inv hr hy
  · exact rp2_ratio_div hr hy

lemma rp2_trans_20 {y : Euc 2} (hy : y 0 ≠ 0) :
    rp2Chart 0 ((rp2Chart 2).symm y) = euc2 (y 1 / y 0) (y 0)⁻¹ := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_div hr hy
  · exact rp2_ratio_inv hr hy

lemma rp2_trans_12 {y : Euc 2} (hy : y 1 ≠ 0) :
    rp2Chart 2 ((rp2Chart 1).symm y) = euc2 (y 0 / y 1) (y 1)⁻¹ := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_div hr hy
  · exact rp2_ratio_inv hr hy

lemma rp2_trans_21 {y : Euc 2} (hy : y 1 ≠ 0) :
    rp2Chart 1 ((rp2Chart 2).symm y) = euc2 (y 0 / y 1) (y 1)⁻¹ := by
  have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
  ext k; fin_cases k
  · exact rp2_ratio_div hr hy
  · exact rp2_ratio_inv hr hy

lemma rp2_mem_inter {i j : Fin 3} (y : Euc 2) (h : (rp2Chart i).symm y ∈ (rp2Chart j).source) :
    (i = 0 ∧ j = 1 → y 0 ≠ 0) ∧ (i = 1 ∧ j = 0 → y 0 ≠ 0) ∧
    (i = 0 ∧ j = 2 → y 1 ≠ 0) ∧ (i = 2 ∧ j = 0 → y 0 ≠ 0) ∧
    (i = 1 ∧ j = 2 → y 1 ≠ 0) ∧ (i = 2 ∧ j = 1 → y 1 ≠ 0) := by
  have hmul : ∀ r a : ℝ, (r * a) * (r * a) ≠ 0 → a ≠ 0 := fun r a hn h0 => hn (by simp [h0])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨rfl, rfl⟩ <;> exact hmul _ _ h

instance : IsManifold (eucModel 2) (⊤ : ℕ∞) RP2 :=
  isManifold_of_atlas_transitions <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hc0 : ∀ {s : Set (Euc 2)}, ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Euc 2 => y 0) s :=
      (contDiff_coord 0).contDiffOn
    have hc1 : ∀ {s : Set (Euc 2)}, ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Euc 2 => y 1) s :=
      (contDiff_coord 1).contDiffOn
    fin_cases i <;> fin_cases j
    · exact contDiffOn_id.congr fun y _ => (rp2Chart 0).right_inv trivial
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 0 ≠ 0})
        (hc0.inv fun _ h => h) (hc1.div hc0 fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).1 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_01 ((rp2_mem_inter y hy.1).1 ⟨rfl, rfl⟩)
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 1 ≠ 0})
        (hc1.inv fun _ h => h) (hc0.div hc1 fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).2.2.1 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_02 ((rp2_mem_inter y hy.1).2.2.1 ⟨rfl, rfl⟩)
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 0 ≠ 0})
        (hc0.inv fun _ h => h) (hc1.div hc0 fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).2.1 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_10 ((rp2_mem_inter y hy.1).2.1 ⟨rfl, rfl⟩)
    · exact contDiffOn_id.congr fun y _ => (rp2Chart 1).right_inv trivial
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 1 ≠ 0})
        (hc0.div hc1 fun _ h => h) (hc1.inv fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).2.2.2.2.1 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_12 ((rp2_mem_inter y hy.1).2.2.2.2.1 ⟨rfl, rfl⟩)
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 0 ≠ 0})
        (hc1.div hc0 fun _ h => h) (hc0.inv fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).2.2.2.1 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_20 ((rp2_mem_inter y hy.1).2.2.2.1 ⟨rfl, rfl⟩)
    · exact (contDiffOn_euc2_mk (s := {y : Euc 2 | y 1 ≠ 0})
        (hc0.div hc1 fun _ h => h) (hc1.inv fun _ h => h)).mono
        (fun y hy => (rp2_mem_inter y hy.1).2.2.2.2.2 ⟨rfl, rfl⟩) |>.congr
        fun y hy => rp2_trans_21 ((rp2_mem_inter y hy.1).2.2.2.2.2 ⟨rfl, rfl⟩)
    · exact contDiffOn_id.congr fun y _ => (rp2Chart 2).right_inv trivial

/-- `H^0_dR(ℝP²) ≅ ℝ`. -/
noncomputable def rp2_H0_equiv : DeRhamCohomology 2 RP2 0 ≃ₗ[ℝ] ℝ := by
  let Z := closedForms 2 RP2 0
  let E := exactForms 2 RP2 0
  let φ : RawForm 2 RP2 0 →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ω rp2Base0 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let one0 : RawForm 2 RP2 0 := zeroFormOfFn 2 (fun _ => 1)
  have hone_Z : one0 ∈ Z :=
    ⟨isSmoothFormOn_zeroForm_iff.mpr fun _ _ => contDiffOn_const, funext fun q => by
      dsimp only [extDerivForm]
      have hc : chartForm 2 0 (chartAt (Euc 2) q) one0 =
          fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc 2) (Fin 0) 1 := by
        ext y v; rfl
      rw [hc, extDeriv_const_zero]; ext v; rfl⟩
  refine subQuot_equiv_real
    ⟨isSmoothFormOn_zero _, extDerivForm_zero⟩
    (fun u ⟨hsu, hdu⟩ v ⟨hsv, hdv⟩ =>
      ⟨isSmoothFormOn_add hsu hsv, funext fun q => by
        have h1 : extDerivForm 2 0 u q = 0 := congrFun hdu q
        have h2 : extDerivForm 2 0 v q = 0 := congrFun hdv q
        rw [extDerivForm_add isOpen_univ hsu hsv trivial, h1, h2, add_zero]; rfl⟩)
    (fun c u ⟨hsu, hdu⟩ =>
      ⟨isSmoothFormOn_smul c hsu, funext fun q => by
        have h1 : extDerivForm 2 0 u q = 0 := congrFun hdu q
        rw [extDerivForm_smul, h1, smul_zero]; rfl⟩)
    rfl
    (fun u hu v hv => by
      change u = 0 at hu; change v = 0 at hv; change u + v = 0; rw [hu, hv, add_zero])
    (fun c u hu => by change u = 0 at hu; change c • u = 0; rw [hu, smul_zero])
    φ
    (fun u hu _ => by change u = 0 at hu; rw [hu]; rfl)
    (fun ω ⟨hω, hdω⟩ hφ0 => ?_)
    one0 hone_Z rfl
  change ω = 0
  have hcd_i : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 2 => ω ((rp2Chart i).symm y) 0) :=
    fun i => contDiffOn_univ.mp
      (((isSmoothFormOn_zeroForm_iff.mp hω) (rp2Chart i) ⟨i, rfl⟩).mono fun _ _ => ⟨trivial, trivial⟩)
  have hconst_i : ∀ (i : Fin 3) (y : Euc 2),
      ω ((rp2Chart i).symm y) 0 = ω ((rp2Chart i).symm 0) 0 := fun i y => by
    have hfd0 : ∀ z : Euc 2, fderiv ℝ (fun w : Euc 2 => ω ((rp2Chart i).symm w) 0) z = 0 :=
      fun z => by
        ext v
        have hce := chartForm_extDerivForm isOpen_univ hω ⟨i, rfl⟩
          (y := z) ⟨trivial, trivial⟩
        have h0 : extDeriv (chartForm 2 0 (rp2Chart i) ω) z (fun _ => v) = 0 := by
          rw [← hce]; rw [hdω]; rfl
        rwa [show chartForm 2 0 (rp2Chart i) ω = _ from
          funext (chartForm_zeroForm (rp2Chart i) ω), extDeriv_euc_zeroForm] at h0
    exact is_const_of_fderiv_eq_zero ((hcd_i i).differentiable chart_mfderiv_ne_top) hfd0 y 0
  have hb0 : (rp2Chart 0).symm 0 = rp2Base0 := by
    refine Quotient.sound (Or.inl ?_)
    ext j; fin_cases j <;> simp
  have h0_zero : ∀ y : Euc 2, ω ((rp2Chart 0).symm y) 0 = 0 := fun y => by
    rw [hconst_i 0 y, hb0]; exact hφ0
  have hpt_nz : (Real.sqrt (1 + (euc2 1 0 0) ^ 2 + (euc2 1 0 1) ^ 2))⁻¹ * (1 : ℝ) ≠ 0 := by
    positivity
  have h1_zero : ∀ y : Euc 2, ω ((rp2Chart 1).symm y) 0 = 0 := fun y => by
    have hpt : (rp2Chart 1).symm (euc2 1 0) ∈ (rp2Chart 0).source :=
      mul_ne_zero hpt_nz hpt_nz
    rw [hconst_i 1 y, ← hconst_i 1 (euc2 1 0),
      ← (rp2Chart 0).left_inv hpt, h0_zero]
  have h2_zero : ∀ y : Euc 2, ω ((rp2Chart 2).symm y) 0 = 0 := fun y => by
    have hpt : (rp2Chart 2).symm (euc2 1 0) ∈ (rp2Chart 0).source :=
      mul_ne_zero hpt_nz hpt_nz
    rw [hconst_i 2 y, ← hconst_i 2 (euc2 1 0),
      ← (rp2Chart 0).left_inv hpt, h0_zero]
  funext q; ext v; rw [Subsingleton.elim v 0]
  rcases rp2_cover q with h0 | h1 | h2
  · rw [← (rp2Chart 0).left_inv h0]; exact h0_zero _
  · rw [← (rp2Chart 1).left_inv h1]; exact h1_zero _
  · rw [← (rp2Chart 2).left_inv h2]; exact h2_zero _

/-- Constant difference on connected half-planes of `Euc 2`. -/
lemma const_on_halfplane {g : Euc 2 → ℝ} {S : Set (Euc 2)} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hdiff : DifferentiableOn ℝ g S) (hfd : ∀ y ∈ S, fderiv ℝ g y = 0)
    {y₁ y₂ : Euc 2} (h₁ : y₁ ∈ S) (h₂ : y₂ ∈ S) : g y₁ = g y₂ :=
  hconv.is_const_of_fderivWithin_eq_zero hdiff
    (fun y hy => by rw [fderivWithin_of_isOpen hS hy]; exact hfd y hy) h₁ h₂

/-- `H^1_dR(ℝP²) = 0`. -/
lemma rp2_H1_subsingleton : Subsingleton (DeRhamCohomology 2 RP2 1) := by
  refine subQuot_subsingleton ?_
  rintro ω ⟨hω, hdω⟩
  have hchart : ∀ (i : Fin 3) (y₀ : Euc 2), ∃ F : Euc 2 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F ∧ F y₀ = 0 ∧
      ∀ (y : Euc 2) (w : Euc 2),
        fderiv ℝ F y w = chartForm 2 1 (rp2Chart i) ω y (fun _ => w) := fun i y₀ => by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (chartForm 2 1 (rp2Chart i) ω) :=
      contDiffOn_univ.mp
        ((hω (rp2Chart i) ⟨i, rfl⟩).mono fun _ _ => ⟨trivial, trivial⟩)
    have hcl : ∀ y : Euc 2, extDeriv (chartForm 2 1 (rp2Chart i) ω) y = 0 := fun y => by
      rw [← chartForm_extDerivForm isOpen_univ hω ⟨i, rfl⟩ ⟨trivial, trivial⟩, hdω]
      ext v; rfl
    obtain ⟨F, hF, hF0, hFd⟩ := poincare_2d_univ _ hcd hcl y₀
    exact ⟨F, hF, hF0, fun y w => by rw [hFd y]; rfl⟩
  obtain ⟨F₀, hF₀, hF₀_base, hF₀_d⟩ := hchart 0 (euc2 1 0)
  obtain ⟨F₁, hF₁, hF₁_base, hF₁_d⟩ := hchart 1 (euc2 1 0)
  obtain ⟨F₂₀, hF₂₀, hF₂₀_base, hF₂₀_d⟩ := hchart 2 (euc2 1 1)
  let F₂ : Euc 2 → ℝ := fun y => F₂₀ y + F₀ (euc2 1 1)
  have hF₂ : ContDiff ℝ (⊤ : ℕ∞) F₂ := hF₂₀.add contDiff_const
  have hF₂_d : ∀ y w, fderiv ℝ F₂ y w = chartForm 2 1 (rp2Chart 2) ω y (fun _ => w) :=
    fun y w => by
      change fderiv ℝ (fun z => F₂₀ z + F₀ (euc2 1 1)) y w = _
      rw [fderiv_add_const]; exact hF₂₀_d y w
  have hF₂_11 : F₂ (euc2 1 1) = F₀ (euc2 1 1) := by simp [F₂, hF₂₀_base]
  have hdiff_tr : ∀ (i j : Fin 3) (Fi Fj : Euc 2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) Fi → ContDiff ℝ (⊤ : ℕ∞) Fj →
      (∀ y w, fderiv ℝ Fi y w = chartForm 2 1 (rp2Chart i) ω y (fun _ => w)) →
      (∀ y w, fderiv ℝ Fj y w = chartForm 2 1 (rp2Chart j) ω y (fun _ => w)) →
      ∀ y : Euc 2, (rp2Chart i).symm y ∈ (rp2Chart j).source →
        fderiv ℝ (fun z => Fj (rp2Chart j ((rp2Chart i).symm z)) - Fi z) y = 0 :=
    fun i j Fi Fj hFi hFj hFid hFjd y hy => by
      have hi_at : rp2Chart i ∈ atlas (Euc 2) RP2 := ⟨i, rfl⟩
      have hj_at : rp2Chart j ∈ atlas (Euc 2) RP2 := ⟨j, rfl⟩
      have htr_d : DifferentiableAt ℝ (rp2Chart j ∘ (rp2Chart i).symm) y := by
        have hm := chart_transition_contDiffOn hi_at hj_at
        have hS : IsOpen ((rp2Chart i).symm ⁻¹' (rp2Chart j).source ∩ (rp2Chart i).target) :=
          isOpen_chart_preimage (rp2Chart j).open_source
        exact (hm.contDiffAt (hS.mem_nhds ⟨hy, trivial⟩)).differentiableAt chart_mfderiv_ne_top
      have h1 : HasFDerivAt (fun z => Fj ((rp2Chart j ∘ (rp2Chart i).symm) z))
          ((fderiv ℝ Fj (rp2Chart j ((rp2Chart i).symm y))).comp
            (fderiv ℝ (rp2Chart j ∘ (rp2Chart i).symm) y)) y :=
        (hFj.differentiable chart_mfderiv_ne_top _).hasFDerivAt.comp y htr_d.hasFDerivAt
      have h2 : HasFDerivAt Fi (fderiv ℝ Fi y) y :=
        (hFi.differentiable chart_mfderiv_ne_top y).hasFDerivAt
      have hsub : fderiv ℝ (fun z => Fj (rp2Chart j ((rp2Chart i).symm z)) - Fi z) y =
          (fderiv ℝ Fj (rp2Chart j ((rp2Chart i).symm y))).comp
            (fderiv ℝ (rp2Chart j ∘ (rp2Chart i).symm) y) - fderiv ℝ Fi y :=
        (h1.sub h2).fderiv
      rw [hsub]; ext w
      simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply, hFjd, hFid]
      rw [chartForm_transition hi_at hj_at ω trivial hy]
      exact sub_self _
  have hconv_lin : ∀ (s t a b : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      ((0 < a → 0 < b → 0 < s * a + t * b) ∧ (a < 0 → b < 0 → s * a + t * b < 0)) :=
    fun s t a b hs ht hst => by
      constructor
      · intro ha hb
        rcases eq_or_lt_of_le hs with rfl | hs'
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · nlinarith
      · intro ha hb
        rcases eq_or_lt_of_le hs with rfl | hs'
        · have ht1 : t = 1 := by linarith
          rw [ht1]; linarith
        · nlinarith
  have hopen_u_pos : IsOpen {y : Euc 2 | 0 < y 0} :=
    isOpen_lt continuous_const (contDiff_coord 0).continuous
  have hopen_u_neg : IsOpen {y : Euc 2 | y 0 < 0} :=
    isOpen_lt (contDiff_coord 0).continuous continuous_const
  have hopen_v_pos : IsOpen {y : Euc 2 | 0 < y 1} :=
    isOpen_lt continuous_const (contDiff_coord 1).continuous
  have hopen_v_neg : IsOpen {y : Euc 2 | y 1 < 0} :=
    isOpen_lt (contDiff_coord 1).continuous continuous_const
  have hconv_u_pos : Convex ℝ {y : Euc 2 | 0 < y 0} := fun a ha b hb s t hs ht hst =>
    (hconv_lin s t (a 0) (b 0) hs ht hst).1 ha hb
  have hconv_u_neg : Convex ℝ {y : Euc 2 | y 0 < 0} := fun a ha b hb s t hs ht hst =>
    (hconv_lin s t (a 0) (b 0) hs ht hst).2 ha hb
  have hconv_v_pos : Convex ℝ {y : Euc 2 | 0 < y 1} := fun a ha b hb s t hs ht hst =>
    (hconv_lin s t (a 1) (b 1) hs ht hst).1 ha hb
  have hconv_v_neg : Convex ℝ {y : Euc 2 | y 1 < 0} := fun a ha b hb s t hs ht hst =>
    (hconv_lin s t (a 1) (b 1) hs ht hst).2 ha hb
  have hmem01 : ∀ y : Euc 2, y 0 ≠ 0 → (rp2Chart 0).symm y ∈ (rp2Chart 1).source := fun y hy => by
    have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
    change (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * y 0 * _ ≠ 0
    exact mul_ne_zero (mul_ne_zero hr hy) (mul_ne_zero hr hy)
  have hmem02 : ∀ y : Euc 2, y 1 ≠ 0 → (rp2Chart 0).symm y ∈ (rp2Chart 2).source := fun y hy => by
    have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
    change (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * y 1 * _ ≠ 0
    exact mul_ne_zero (mul_ne_zero hr hy) (mul_ne_zero hr hy)
  have hmem12 : ∀ y : Euc 2, y 1 ≠ 0 → (rp2Chart 1).symm y ∈ (rp2Chart 2).source := fun y hy => by
    have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
    change (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * y 1 * _ ≠ 0
    exact mul_ne_zero (mul_ne_zero hr hy) (mul_ne_zero hr hy)
  have hfd01 := hdiff_tr 0 1 F₀ F₁ hF₀ hF₁ hF₀_d hF₁_d
  have hfd02 := hdiff_tr 0 2 F₀ F₂ hF₀ hF₂ hF₀_d hF₂_d
  have hfd12 := hdiff_tr 1 2 F₁ F₂ hF₁ hF₂ hF₁_d hF₂_d
  have hdo01 : ∀ S : Set (Euc 2), IsOpen S → (∀ y ∈ S, y 0 ≠ 0) →
      DifferentiableOn ℝ (fun z => F₁ (rp2Chart 1 ((rp2Chart 0).symm z)) - F₀ z) S :=
    fun S hS hnz y hy => DifferentiableAt.differentiableWithinAt (by
      have := hfd01 y (hmem01 y (hnz y hy))
      refine ((hF₁.differentiable chart_mfderiv_ne_top _).comp y ?_).sub
        (hF₀.differentiable chart_mfderiv_ne_top y)
      exact (((contDiffOn_euc2_mk (s := S)
        ((contDiff_coord 0).contDiffOn.inv fun z hz => hnz z hz)
        ((contDiff_coord 1).contDiffOn.div (contDiff_coord 0).contDiffOn fun z hz => hnz z hz)).congr
        fun z hz => rp2_trans_01 (hnz z hz)).contDiffAt (hS.mem_nhds hy)).differentiableAt
        chart_mfderiv_ne_top)
  have hdo02 : ∀ S : Set (Euc 2), IsOpen S → (∀ y ∈ S, y 1 ≠ 0) →
      DifferentiableOn ℝ (fun z => F₂ (rp2Chart 2 ((rp2Chart 0).symm z)) - F₀ z) S :=
    fun S hS hnz y hy => DifferentiableAt.differentiableWithinAt (by
      refine ((hF₂.differentiable chart_mfderiv_ne_top _).comp y ?_).sub
        (hF₀.differentiable chart_mfderiv_ne_top y)
      exact (((contDiffOn_euc2_mk (s := S)
        ((contDiff_coord 1).contDiffOn.inv fun z hz => hnz z hz)
        ((contDiff_coord 0).contDiffOn.div (contDiff_coord 1).contDiffOn fun z hz => hnz z hz)).congr
        fun z hz => rp2_trans_02 (hnz z hz)).contDiffAt (hS.mem_nhds hy)).differentiableAt
        chart_mfderiv_ne_top)
  have hdo12 : ∀ S : Set (Euc 2), IsOpen S → (∀ y ∈ S, y 1 ≠ 0) →
      DifferentiableOn ℝ (fun z => F₂ (rp2Chart 2 ((rp2Chart 1).symm z)) - F₁ z) S :=
    fun S hS hnz y hy => DifferentiableAt.differentiableWithinAt (by
      refine ((hF₂.differentiable chart_mfderiv_ne_top _).comp y ?_).sub
        (hF₁.differentiable chart_mfderiv_ne_top y)
      exact (((contDiffOn_euc2_mk (s := S)
        ((contDiff_coord 0).contDiffOn.div (contDiff_coord 1).contDiffOn fun z hz => hnz z hz)
        ((contDiff_coord 1).contDiffOn.inv fun z hz => hnz z hz)).congr
        fun z hz => rp2_trans_12 (hnz z hz)).contDiffAt (hS.mem_nhds hy)).differentiableAt
        chart_mfderiv_ne_top)
  have h1pos : (0 : ℝ) < 1 := zero_lt_one
  have hm1neg : (-1 : ℝ) < 0 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 0 := by norm_num
  -- `F₁ ∘ τ₀₁ = F₀` on `{u > 0}`
  have h01_pos : ∀ y : Euc 2, 0 < y 0 → F₁ (rp2Chart 1 ((rp2Chart 0).symm y)) = F₀ y :=
    fun y hy => sub_eq_zero.mp <|
      (const_on_halfplane hopen_u_pos hconv_u_pos (hdo01 _ hopen_u_pos fun _ h => h.ne')
        (fun z hz => hfd01 z (hmem01 z hz.ne')) hy (show 0 < euc2 1 0 0 from h1pos)).trans
      (by rw [rp2_trans_01 (show euc2 1 0 0 ≠ 0 from one_ne_zero)]
          simp [euc2_zero, euc2_one, hF₁_base, hF₀_base])
  -- `F₂ ∘ τ₀₂ = F₀` on `{v > 0}`
  have h02_pos : ∀ y : Euc 2, 0 < y 1 → F₂ (rp2Chart 2 ((rp2Chart 0).symm y)) = F₀ y :=
    fun y hy => sub_eq_zero.mp <|
      (const_on_halfplane hopen_v_pos hconv_v_pos (hdo02 _ hopen_v_pos fun _ h => h.ne')
        (fun z hz => hfd02 z (hmem02 z hz.ne')) hy (show 0 < euc2 1 1 1 from h1pos)).trans
      (by rw [rp2_trans_02 (show euc2 1 1 1 ≠ 0 from one_ne_zero)]
          simp [euc2_zero, euc2_one, hF₂_11])
  -- `F₂ ∘ τ₁₂ = F₁` on `{v > 0}` (agrees at `(1, 1)`)
  have hF₁_11 : F₁ (euc2 1 1) = F₀ (euc2 1 1) := by
    have := h01_pos (euc2 1 1) h1pos
    rw [rp2_trans_01 (show euc2 1 1 0 ≠ 0 from one_ne_zero)] at this
    simpa [euc2_zero, euc2_one] using this
  have h12_pos : ∀ y : Euc 2, 0 < y 1 → F₂ (rp2Chart 2 ((rp2Chart 1).symm y)) = F₁ y :=
    fun y hy => sub_eq_zero.mp <|
      (const_on_halfplane hopen_v_pos hconv_v_pos (hdo12 _ hopen_v_pos fun _ h => h.ne')
        (fun z hz => hfd12 z (hmem12 z hz.ne')) hy (show 0 < euc2 1 1 1 from h1pos)).trans
      (by rw [rp2_trans_12 (show euc2 1 1 1 ≠ 0 from one_ne_zero)]
          simp [euc2_zero, euc2_one, hF₂_11, hF₁_11])
  -- Period constants `c, d, e` on `{u < 0}`, `{v < 0}`, `{v < 0}` satisfy `c = d = e` and `2c = 0`!
  let c : ℝ := F₁ (rp2Chart 1 ((rp2Chart 0).symm (euc2 (-1) 1))) - F₀ (euc2 (-1) 1)
  have h01_neg : ∀ y : Euc 2, y 0 < 0 → F₁ (rp2Chart 1 ((rp2Chart 0).symm y)) - F₀ y = c :=
    fun y hy => const_on_halfplane hopen_u_neg hconv_u_neg (hdo01 _ hopen_u_neg fun _ h => h.ne)
      (fun z hz => hfd01 z (hmem01 z hz.ne)) hy hm1neg
  let d0 : ℝ := F₂ (rp2Chart 2 ((rp2Chart 0).symm (euc2 1 (-1)))) - F₀ (euc2 1 (-1))
  have h02_neg : ∀ y : Euc 2, y 1 < 0 → F₂ (rp2Chart 2 ((rp2Chart 0).symm y)) - F₀ y = d0 :=
    fun y hy => const_on_halfplane hopen_v_neg hconv_v_neg (hdo02 _ hopen_v_neg fun _ h => h.ne)
      (fun z hz => hfd02 z (hmem02 z hz.ne)) hy hm1neg
  let e0 : ℝ := F₂ (rp2Chart 2 ((rp2Chart 1).symm (euc2 1 (-1)))) - F₁ (euc2 1 (-1))
  have h12_neg : ∀ y : Euc 2, y 1 < 0 → F₂ (rp2Chart 2 ((rp2Chart 1).symm y)) - F₁ y = e0 :=
    fun y hy => const_on_halfplane hopen_v_neg hconv_v_neg (hdo12 _ hopen_v_neg fun _ h => h.ne)
      (fun z hz => hfd12 z (hmem12 z hz.ne)) hy hm1neg
  have heuc_norm : ∀ a b a' b' : ℝ, a = a' → b = b' → euc2 a b = euc2 a' b' := by
    rintro _ _ _ _ rfl rfl; rfl
  have hdc : d0 = c := by
    have e1 := h02_neg (euc2 (-1) (-1)) hm1neg
    rw [rp2_trans_02 (show euc2 (-1) (-1) 1 ≠ 0 from hm1ne),
      heuc_norm _ _ (-1) 1 (by simp [euc2_one]) (by simp [euc2_zero, euc2_one])] at e1
    have e2 := h12_pos (euc2 (-1) 1) h1pos
    rw [rp2_trans_12 (show euc2 (-1) 1 1 ≠ 0 from one_ne_zero),
      heuc_norm _ _ (-1) 1 (by simp [euc2_zero, euc2_one]) (by simp [euc2_one])] at e2
    have e3 := h01_neg (euc2 (-1) (-1)) hm1neg
    rw [rp2_trans_01 (show euc2 (-1) (-1) 0 ≠ 0 from hm1ne),
      heuc_norm _ _ (-1) 1 (by simp [euc2_zero]) (by simp [euc2_zero, euc2_one])] at e3
    linarith
  have hed : e0 = d0 := by
    have e1 : F₂ (euc2 (-1) (-1)) - F₀ (euc2 1 (-1)) = d0 := by
      have := h02_neg (euc2 1 (-1)) hm1neg
      rwa [rp2_trans_02 (show euc2 1 (-1) 1 ≠ 0 from hm1ne),
        heuc_norm _ _ (-1) (-1) (by simp [euc2_one]) (by simp [euc2_zero, euc2_one])] at this
    have e2 : F₂ (euc2 (-1) (-1)) - F₁ (euc2 1 (-1)) = e0 := by
      have := h12_neg (euc2 1 (-1)) hm1neg
      rwa [rp2_trans_12 (show euc2 1 (-1) 1 ≠ 0 from hm1ne),
        heuc_norm _ _ (-1) (-1) (by simp [euc2_zero, euc2_one]) (by simp [euc2_one])] at this
    have e3 : F₁ (euc2 1 (-1)) = F₀ (euc2 1 (-1)) := by
      have := h01_pos (euc2 1 (-1)) h1pos
      rwa [rp2_trans_01 (show euc2 1 (-1) 0 ≠ 0 from one_ne_zero),
        heuc_norm _ _ 1 (-1) (by simp [euc2_zero]) (by simp [euc2_zero, euc2_one])] at this
    linarith
  have hc0 : c = 0 := by
    have e1 : F₂ (euc2 1 (-1)) = F₀ (euc2 (-1) 1) := by
      have := h02_pos (euc2 (-1) 1) h1pos
      rwa [rp2_trans_02 (show euc2 (-1) 1 1 ≠ 0 from one_ne_zero),
        heuc_norm _ _ 1 (-1) (by simp [euc2_one]) (by simp [euc2_zero, euc2_one])] at this
    have e2 : F₁ (euc2 (-1) (-1)) - F₀ (euc2 (-1) 1) = c := by
      have := h01_neg (euc2 (-1) 1) hm1neg
      rwa [rp2_trans_01 (show euc2 (-1) 1 0 ≠ 0 from hm1ne),
        heuc_norm _ _ (-1) (-1) (by simp [euc2_zero]) (by simp [euc2_zero, euc2_one])] at this
    have e3 : F₂ (euc2 1 (-1)) - F₁ (euc2 (-1) (-1)) = e0 := by
      have := h12_neg (euc2 (-1) (-1)) hm1neg
      rwa [rp2_trans_12 (show euc2 (-1) (-1) 1 ≠ 0 from hm1ne),
        heuc_norm _ _ 1 (-1) (by simp [euc2_zero, euc2_one]) (by simp [euc2_one])] at this
    linarith
  have h01_all : ∀ q : RP2, q ∈ (rp2Chart 0).source → q ∈ (rp2Chart 1).source →
      F₁ (rp2Chart 1 q) = F₀ (rp2Chart 0 q) := fun q h0 h1 => by
    have hy : rp2Chart 0 q 0 ≠ 0 :=
      (rp2_mem_inter (rp2Chart 0 q) (by rwa [(rp2Chart 0).left_inv h0])).1 ⟨rfl, rfl⟩
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have := h01_neg (rp2Chart 0 q) hlt
      rw [(rp2Chart 0).left_inv h0, hc0] at this; linarith
    · have := h01_pos (rp2Chart 0 q) hgt
      rwa [(rp2Chart 0).left_inv h0] at this
  have h02_all : ∀ q : RP2, q ∈ (rp2Chart 0).source → q ∈ (rp2Chart 2).source →
      F₂ (rp2Chart 2 q) = F₀ (rp2Chart 0 q) := fun q h0 h2 => by
    have hy : rp2Chart 0 q 1 ≠ 0 :=
      (rp2_mem_inter (rp2Chart 0 q) (by rwa [(rp2Chart 0).left_inv h0])).2.2.1 ⟨rfl, rfl⟩
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have := h02_neg (rp2Chart 0 q) hlt
      rw [(rp2Chart 0).left_inv h0, hdc, hc0] at this; linarith
    · have := h02_pos (rp2Chart 0 q) hgt
      rwa [(rp2Chart 0).left_inv h0] at this
  have h12_all : ∀ q : RP2, q ∈ (rp2Chart 1).source → q ∈ (rp2Chart 2).source →
      F₂ (rp2Chart 2 q) = F₁ (rp2Chart 1 q) := fun q h1 h2 => by
    have hy : rp2Chart 1 q 1 ≠ 0 :=
      (rp2_mem_inter (rp2Chart 1 q) (by rwa [(rp2Chart 1).left_inv h1])).2.2.2.2.1 ⟨rfl, rfl⟩
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have := h12_neg (rp2Chart 1 q) hlt
      rw [(rp2Chart 1).left_inv h1, hed, hdc, hc0] at this; linarith
    · have := h12_pos (rp2Chart 1 q) hgt
      rwa [(rp2Chart 1).left_inv h1] at this
  let Fglob : RP2 → ℝ := fun q => by
    classical
    exact if rp2Ver q 0 0 ≠ 0 then F₀ (rp2Chart 0 q)
      else if rp2Ver q 1 1 ≠ 0 then F₁ (rp2Chart 1 q) else F₂ (rp2Chart 2 q)
  have hFglob_0 : ∀ y : Euc 2, Fglob ((rp2Chart 0).symm y) = F₀ y := fun y => by
    classical
    have hqi : rp2Ver ((rp2Chart 0).symm y) 0 0 ≠ 0 := (rp2Chart 0).map_target trivial
    dsimp only [Fglob]; rw [if_pos hqi, (rp2Chart 0).right_inv trivial]
  have hFglob_1 : ∀ y : Euc 2, Fglob ((rp2Chart 1).symm y) = F₁ y := fun y => by
    classical
    have hqi : rp2Ver ((rp2Chart 1).symm y) 1 1 ≠ 0 := (rp2Chart 1).map_target trivial
    have hinv : rp2Chart 1 ((rp2Chart 1).symm y) = y := (rp2Chart 1).right_inv trivial
    dsimp only [Fglob]
    by_cases h0 : rp2Ver ((rp2Chart 1).symm y) 0 0 ≠ 0
    · rw [if_pos h0, ← h01_all _ h0 hqi, hinv]
    · rw [if_neg h0, if_pos hqi, hinv]
  have hFglob_2 : ∀ y : Euc 2, Fglob ((rp2Chart 2).symm y) = F₂ y := fun y => by
    classical
    have hqi : rp2Ver ((rp2Chart 2).symm y) 2 2 ≠ 0 := (rp2Chart 2).map_target trivial
    have hinv : rp2Chart 2 ((rp2Chart 2).symm y) = y := (rp2Chart 2).right_inv trivial
    dsimp only [Fglob]
    by_cases h0 : rp2Ver ((rp2Chart 2).symm y) 0 0 ≠ 0
    · rw [if_pos h0, ← h02_all _ h0 hqi, hinv]
    · rw [if_neg h0]
      by_cases h1 : rp2Ver ((rp2Chart 2).symm y) 1 1 ≠ 0
      · rw [if_pos h1, ← h12_all _ h1 hqi, hinv]
      · rw [if_neg h1, hinv]
  have hFglob_i : ∀ (i : Fin 3) (y : Euc 2),
      Fglob ((rp2Chart i).symm y) = (![F₀, F₁, F₂] i) y := fun i => by
    fin_cases i; exacts [hFglob_0, hFglob_1, hFglob_2]
  let η : RawForm 2 RP2 0 := zeroFormOfFn 2 Fglob
  have hη_sm : IsSmoothFormOn 2 0 Set.univ η := by
    rw [isSmoothFormOn_zeroForm_iff]; rintro _ ⟨i, rfl⟩
    have heq : (fun y : Euc 2 => η ((rp2Chart i).symm y) 0) = ![F₀, F₁, F₂] i :=
      funext fun y => hFglob_i i y
    rw [heq]; fin_cases i; exacts [hF₀.contDiffOn, hF₁.contDiffOn, hF₂.contDiffOn]
  refine ⟨η, hη_sm, funext fun q => ?_⟩
  let e := chartAt (Euc 2) q
  have he : e ∈ atlas (Euc 2) RP2 := chart_mem_atlas (Euc 2) q
  have hqs : q ∈ e.source := mem_chart_source (Euc 2) q
  rcases he with ⟨i, hi⟩
  have hi_at : rp2Chart i ∈ atlas (Euc 2) RP2 := ⟨i, rfl⟩
  have hqsi : q ∈ (rp2Chart i).source := by rwa [hi]
  refine eq_comm.mp (sub_eq_zero.mp
    (form_eq_zero_of_chartForm hi_at (ω := extDerivForm 2 0 η - ω) hqsi ?_))
  change chartForm 2 1 (rp2Chart i) (extDerivForm 2 0 η) (rp2Chart i q) -
    chartForm 2 1 (rp2Chart i) ω (rp2Chart i q) = 0
  rw [chartForm_extDerivForm isOpen_univ hη_sm hi_at ⟨trivial, trivial⟩]
  have hcf : chartForm 2 0 (rp2Chart i) η = fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Euc 2) (Fin 0) ((![F₀, F₁, F₂] i) y) := by
    ext y v; exact hFglob_i i y
  rw [hcf]; ext v
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    extDeriv_euc_zeroForm, sub_eq_zero]
  have hveq : v = fun _ => v 0 := funext fun r => by fin_cases r; rfl
  conv_rhs => rw [hveq]
  fin_cases i
  · exact hF₀_d _ _
  · exact hF₁_d _ _
  · exact hF₂_d _ _

/-- Pushforward of a compactly supported `k`-form from `rp2Chart i` to all of `RP2`. -/
noncomputable def rp2Push {k : ℕ} (i : Fin 3) (α : Euc 2 → Euc 2 [⋀^Fin k]→L[ℝ] ℝ) :
    RawForm 2 RP2 k :=
  fun q => by
    classical
    exact if q ∈ (rp2Chart i).source then
      (α (rp2Chart i q)).compContinuousLinearMap
        (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) q)
    else 0

lemma rp2Push_smooth {k : ℕ} (i : Fin 3) {R : ℝ} (hR : 0 < R)
    {α : Euc 2 → Euc 2 [⋀^Fin k]→L[ℝ] ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hsupp : ∀ y : Euc 2, R ≤ |y 0| ∨ R ≤ |y 1| → α y = 0) :
    IsSmoothFormOn 2 k Set.univ (rp2Push i α) ∧
      chartForm 2 k (rp2Chart i) (rp2Push i α) = α := by
  classical
  have hi_at : rp2Chart i ∈ atlas (Euc 2) RP2 := ⟨i, rfl⟩
  have hcf_self : chartForm 2 k (rp2Chart i) (rp2Push i α) = α := by
    ext y v; dsimp only [chartForm, rp2Push]
    have hmem : (rp2Chart i).symm y ∈ (rp2Chart i).source := (rp2Chart i).map_target trivial
    rw [if_pos hmem]
    have hcomp := (chart_mfderiv_comp hi_at hmem).1
    have hrinv : rp2Chart i ((rp2Chart i).symm y) = y := (rp2Chart i).right_inv trivial
    have hv_eq : (fun r => mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) ((rp2Chart i).symm y)
        (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i).symm y (v r))) = v :=
      funext fun r => by
        have h1 := DFunLike.congr_fun hcomp (v r)
        change mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) ((rp2Chart i).symm y)
          (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i).symm
            (rp2Chart i ((rp2Chart i).symm y)) (v r)) = v r at h1
        rwa [hrinv] at h1
    change α (rp2Chart i ((rp2Chart i).symm y))
      (fun r => mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) ((rp2Chart i).symm y)
        (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i).symm y (v r))) = α y v
    rw [hv_eq, hrinv]
  let K : Set RP2 := (rp2Chart i).symm '' {y : Euc 2 | |y 0| ≤ R ∧ |y 1| ≤ R}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact {y : Euc 2 | |y 0| ≤ R ∧ |y 1| ≤ R} := by
      refine (isCompact_closedBall (0 : Euc 2) (2 * R)).of_isClosed_subset
        ((isClosed_le (contDiff_coord 0).continuous.abs continuous_const).inter
          (isClosed_le (contDiff_coord 1).continuous.abs continuous_const)) fun y hy => ?_
      have hy0 : |y 0| ≤ R := hy.1
      have hy1 : |y 1| ≤ R := hy.2
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      calc Real.sqrt (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)
          ≤ Real.sqrt (R ^ 2 + R ^ 2) :=
            Real.sqrt_le_sqrt (add_le_add
              (by simpa using sq_le_sq.mpr (by rwa [abs_of_pos hR]))
              (by simpa using sq_le_sq.mpr (by rwa [abs_of_pos hR])))
        _ ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * R := Real.sqrt_sq (by linarith)
    exact hbox.image_of_continuousOn ((rp2Chart i).continuousOn_invFun.mono (Set.subset_univ _))
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hzero_out : ∀ q : RP2, q ∉ K → rp2Push i α q = 0 := fun q hq => by
    dsimp only [rp2Push]
    split_ifs with hqs
    · have hout : R ≤ |rp2Chart i q 0| ∨ R ≤ |rp2Chart i q 1| := by
        by_contra h; push Not at h
        exact hq ⟨rp2Chart i q, ⟨h.1.le, h.2.le⟩, (rp2Chart i).left_inv hqs⟩
      rw [hsupp _ hout]; ext v; rfl
    · rfl
  have hcomp_all : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Euc 2 [⋀^Fin m]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
        p.1.compContinuousLinearMap p.2) := fun m => by
    let e₀ : Euc 2 := EuclideanSpace.single 0 1
    let e₁ : Euc 2 := EuclideanSpace.single 1 1
    let appE : Euc 2 → (Euc 2 →L[ℝ] Euc 2) →L[ℝ] Euc 2 :=
      fun w => ContinuousLinearMap.apply ℝ (Euc 2) w
    match m with
    | 0 =>
      let ev0 : (Euc 2 [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Euc 2) (Fin 0) (F := ℝ)).symm.toLinearIsometry.toContinuousLinearMap
      let mk0 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 0]→L[ℝ] ℝ) :=
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Euc 2) (Fin 0) (F := ℝ)).toLinearIsometry.toContinuousLinearMap
      have heq : (fun p : (Euc 2 [⋀^Fin 0]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
          p.1.compContinuousLinearMap p.2) = fun p => mk0 (ev0 p.1) := by
        ext p v; change p.1 _ = p.1 0; congr 1; exact Subsingleton.elim _ _
      rw [heq]; exact mk0.contDiff.comp (ev0.contDiff.comp contDiff_fst)
    | 1 =>
      let L0 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 1 0)
      let L1 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 0 1)
      let ev1 : Euc 2 → (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ := fun w =>
        { toLinearMap :=
            { toFun := fun β => β (fun _ => w), map_add' := fun _ _ => rfl,
              map_smul' := fun _ _ => rfl }
          cont := continuous_eval_const _ }
      have hc : ∀ w : Euc 2, ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
            p.1 (fun _ => p.2 w)) := fun w => by
        have hw : (fun p : (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
            p.1 (fun _ => p.2 w)) = fun p =>
            ((appE w p.2) 0) * ev1 e₀ p.1 + ((appE w p.2) 1) * ev1 e₁ p.1 := by
          funext p
          have := DFunLike.congr_fun (euc2Form1_eta p.1) (fun _ => p.2 w)
          rw [this, euc2Form1_apply]; dsimp [appE, ev1]; ring
        rw [hw]
        exact (((contDiff_coord 0).comp ((appE w).contDiff.comp contDiff_snd)).mul
            ((ev1 e₀).contDiff.comp contDiff_fst)).add
          (((contDiff_coord 1).comp ((appE w).contDiff.comp contDiff_snd)).mul
            ((ev1 e₁).contDiff.comp contDiff_fst))
      have heq : (fun p : (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
          p.1.compContinuousLinearMap p.2) = fun p =>
          L0 (p.1 (fun _ => p.2 e₀)) + L1 (p.1 (fun _ => p.2 e₁)) := by
        funext p
        have := euc2Form1_eta (p.1.compContinuousLinearMap p.2)
        ext v; rw [this]; simp [L0, L1, euc2Form1_apply]; rfl
      rw [heq]; exact (L0.contDiff.comp (hc e₀)).add (L1.contDiff.comp (hc e₁))
    | 2 =>
      let ev2 : (Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        { toLinearMap :=
            { toFun := fun β => β ![e₀, e₁], map_add' := fun _ _ => rfl,
              map_smul' := fun _ _ => rfl }
          cont := continuous_eval_const _ }
      let L2 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight areaForm2
      have hcij : ∀ (w : Euc 2) (r : Fin 2), ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) => (p.2 w) r) :=
        fun w r => (contDiff_coord r).comp ((appE w).contDiff.comp contDiff_snd)
      have heq : (fun p : (Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
          p.1.compContinuousLinearMap p.2) = fun p =>
          L2 (ev2 p.1 * ((p.2 e₀) 0 * (p.2 e₁) 1 - (p.2 e₁) 0 * (p.2 e₀) 1)) := by
        funext p
        rw [euc2Form2_eta (p.1.compContinuousLinearMap p.2)]
        have hval : (p.1.compContinuousLinearMap p.2) ![e₀, e₁] =
            p.1 ![e₀, e₁] * ((p.2 e₀) 0 * (p.2 e₁) 1 - (p.2 e₁) 0 * (p.2 e₀) 1) := by
          have h1 := DFunLike.congr_fun (euc2Form2_eta p.1) (p.2 ∘ ![e₀, e₁])
          refine h1.trans ?_
          change p.1 ![e₀, e₁] * areaForm2 (p.2 ∘ ![e₀, e₁]) = _
          rw [areaForm2_apply]; rfl
        rw [hval]; rfl
      rw [heq]
      exact L2.contDiff.comp ((ev2.contDiff.comp contDiff_fst).mul
        (((hcij e₀ 0).mul (hcij e₁ 1)).sub ((hcij e₁ 0).mul (hcij e₀ 1))))
    | n + 3 =>
      have heq : (fun p : (Euc 2 [⋀^Fin (n + 3)]→L[ℝ] ℝ) × (Euc 2 →L[ℝ] Euc 2) =>
          p.1.compContinuousLinearMap p.2) = fun _ => 0 :=
        funext fun p => euc_alt_eq_zero_of_lt (by omega) _
      rw [heq]; exact contDiff_const
  refine ⟨?_, hcf_self⟩
  rintro _ ⟨j, rfl⟩ y _
  have hj_at : rp2Chart j ∈ atlas (Euc 2) RP2 := ⟨j, rfl⟩
  by_cases hmem : (rp2Chart j).symm y ∈ (rp2Chart i).source
  · let S : Set (Euc 2) := (rp2Chart j).symm ⁻¹' (rp2Chart i).source
    have hS : IsOpen S := (rp2Chart i).open_source.preimage
      ((rp2Chart j).continuousOn_invFun.comp_continuous continuous_id fun _ => trivial)
    have htr : ContDiffOn ℝ (⊤ : ℕ∞) (rp2Chart i ∘ (rp2Chart j).symm) S :=
      (chart_transition_contDiffOn hj_at hi_at).mono fun _ hz => ⟨hz, trivial⟩
    have hpull_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => (α ((rp2Chart i ∘ (rp2Chart j).symm) z)).compContinuousLinearMap
          (fderiv ℝ (rp2Chart i ∘ (rp2Chart j).symm) z)) S :=
      (hcomp_all k).comp_contDiffOn
        ((hα.comp_contDiffOn htr).prodMk (htr.fderiv_of_isOpen hS (by rfl)))
    have hcongr : ∀ z ∈ S, chartForm 2 k (rp2Chart j) (rp2Push i α) z =
        (α ((rp2Chart i ∘ (rp2Chart j).symm) z)).compContinuousLinearMap
          (fderiv ℝ (rp2Chart i ∘ (rp2Chart j).symm) z) := fun z hz => by
      rw [chartForm_transition hj_at hi_at (rp2Push i α) trivial hz, hcf_self]; rfl
    exact ((hpull_cd.congr hcongr).contDiffAt (hS.mem_nhds hmem)).contDiffWithinAt
  · have hnotK : (rp2Chart j).symm y ∉ K := fun ⟨z, _, hz⟩ =>
      hmem (hz ▸ (rp2Chart i).map_target trivial)
    let S : Set (Euc 2) := (rp2Chart j).symm ⁻¹' Kᶜ
    have hS : IsOpen S := hK_closed.isOpen_compl.preimage
      ((rp2Chart j).continuousOn_invFun.comp_continuous continuous_id fun _ => trivial)
    refine ((contDiffOn_const (c := (0 : Euc 2 [⋀^Fin k]→L[ℝ] ℝ)) (s := S)).congr
      fun z hz => ?_).contDiffAt (hS.mem_nhds hnotK) |>.contDiffWithinAt
    dsimp only [chartForm]; rw [hzero_out _ hz]; ext v; rfl

/-- Pushforward of `h(u, v) du ∧ dv` supported in `(-R, R)²` on `rp2Chart i` is exact whenever
`∫_{-R}^R ∫_{-R}^R h(u, v) dv du = 0`. -/
lemma rp2Push2_exact_of_integral_zero (i : Fin 3) {R : ℝ} (hR : 0 < R)
    {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hsupp : ∀ u v : ℝ, R ≤ |u| ∨ R ≤ |v| → h (u, v) = 0)
    (hint0 : (∫ u in (-R)..R, ∫ v in (-R)..R, h (u, v)) = 0) :
    rp2Push i (fun y => h (y 0, y 1) • areaForm2) ∈ exactForms 2 RP2 2 := by
  obtain ⟨A, B, hA, hB, hAB_supp, hAB_d⟩ := poincare_2d_compact_supp hR hh hsupp hint0
  let α : Euc 2 → Euc 2 [⋀^Fin 1]→L[ℝ] ℝ := fun y => euc2Form1 (A y) (B y)
  have hα_cd : ContDiff ℝ (⊤ : ℕ∞) α := by
    let L0 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 1 0)
    let L1 : ℝ →L[ℝ] (Euc 2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (euc2Form1 0 1)
    have heq : α = fun y => L0 (A y) + L1 (B y) := by ext y v; simp [α, L0, L1, euc2Form1_apply]
    rw [heq]; exact (L0.contDiff.comp hA).add (L1.contDiff.comp hB)
  have hα_supp : ∀ y : Euc 2, R ≤ |y 0| ∨ R ≤ |y 1| → α y = 0 := fun y hy => by
    obtain ⟨hA0, hB0⟩ := hAB_supp y hy; ext v; simp [α, euc2Form1_apply, hA0, hB0]
  obtain ⟨hη_sm, hη_cf⟩ := rp2Push_smooth i hR hα_cd hα_supp
  refine ⟨rp2Push i α, hη_sm, funext fun q => ?_⟩
  classical
  by_cases hqs : q ∈ (rp2Chart i).source
  · have hi_at : rp2Chart i ∈ atlas (Euc 2) RP2 := ⟨i, rfl⟩
    let δ : RawForm 2 RP2 2 := extDerivForm 2 1 (rp2Push i α) -
      rp2Push i fun y => h (y 0, y 1) • areaForm2
    have hδ0 : δ q = 0 := form_eq_zero_of_chartForm hi_at (ω := δ) hqs (by
      change chartForm 2 2 (rp2Chart i) (extDerivForm 2 1 (rp2Push i α)) (rp2Chart i q) -
        chartForm 2 2 (rp2Chart i) (rp2Push i fun y => h (y 0, y 1) • areaForm2) (rp2Chart i q) = 0
      obtain ⟨_, hω_cf⟩ := rp2Push_smooth i hR
        (α := fun y : Euc 2 => h (y 0, y 1) • areaForm2)
        ((hh.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hsupp (y 0) (y 1) hy])
      rw [chartForm_extDerivForm isOpen_univ hη_sm hi_at ⟨trivial, trivial⟩,
        hη_cf, hω_cf, hAB_d, sub_self])
    exact (sub_eq_zero.mp hδ0).symm
  · let K : Set RP2 := (rp2Chart i).symm '' {y : Euc 2 | |y 0| ≤ R ∧ |y 1| ≤ R}
    have hbox : IsCompact {y : Euc 2 | |y 0| ≤ R ∧ |y 1| ≤ R} := by
      refine (isCompact_closedBall (0 : Euc 2) (2 * R)).of_isClosed_subset
        ((isClosed_le (contDiff_coord 0).continuous.abs continuous_const).inter
          (isClosed_le (contDiff_coord 1).continuous.abs continuous_const)) fun y hy => ?_
      have hy0 : |y 0| ≤ R := hy.1
      have hy1 : |y 1| ≤ R := hy.2
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      calc Real.sqrt (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)
          ≤ Real.sqrt ((2 * R) ^ 2) := Real.sqrt_le_sqrt (by
            have h0 : y 0 ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
            have h1 : y 1 ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hR])
            simp only [Real.norm_eq_abs, sq_abs]; nlinarith)
        _ = 2 * R := Real.sqrt_sq (by linarith)
    have hKc_open : IsOpen Kᶜ :=
      (hbox.image_of_continuousOn ((rp2Chart i).continuousOn_invFun.mono (Set.subset_univ _))).isClosed.isOpen_compl
    have hqKc : q ∈ Kᶜ := fun ⟨z, _, hz⟩ => hqs (hz ▸ (rp2Chart i).map_target trivial)
    have hzero_Kc : ∀ p ∈ Kᶜ, rp2Push i α p = 0 := fun p hp => by
      dsimp only [rp2Push]; split_ifs with hps
      · rw [hα_supp _ (by
          by_contra h; push Not at h
          exact hp ⟨rp2Chart i p, ⟨h.1.le, h.2.le⟩, (rp2Chart i).left_inv hps⟩)]; ext v; rfl
      · rfl
    rw [extDerivForm_congr hKc_open hzero_Kc hqKc]
    have hz0 : extDerivForm 2 1 (fun _ : RP2 => (0 : _)) q = 0 :=
      congrFun (extDerivForm_zero (d := 2) (k := 1) (M := RP2)) q
    rw [hz0]; dsimp only [rp2Push]; rw [if_neg hqs]

lemma exactForms2_add {ω₁ ω₂ : RawForm 2 RP2 2}
    (h₁ : ω₁ ∈ exactForms 2 RP2 2) (h₂ : ω₂ ∈ exactForms 2 RP2 2) :
    ω₁ + ω₂ ∈ exactForms 2 RP2 2 := by
  rcases h₁ with ⟨η₁, hs₁, rfl⟩; rcases h₂ with ⟨η₂, hs₂, rfl⟩
  exact ⟨η₁ + η₂, isSmoothFormOn_add hs₁ hs₂,
    funext fun q => (extDerivForm_add isOpen_univ hs₁ hs₂ trivial).symm⟩

lemma exactForms2_smul (c : ℝ) {ω : RawForm 2 RP2 2} (h : ω ∈ exactForms 2 RP2 2) :
    c • ω ∈ exactForms 2 RP2 2 := by
  rcases h with ⟨η, hs, rfl⟩
  exact ⟨c • η, isSmoothFormOn_smul c hs, funext fun q => (extDerivForm_smul c η q).symm⟩

lemma exactForms2_sub {ω₁ ω₂ : RawForm 2 RP2 2}
    (h₁ : ω₁ ∈ exactForms 2 RP2 2) (h₂ : ω₂ ∈ exactForms 2 RP2 2) :
    ω₁ - ω₂ ∈ exactForms 2 RP2 2 := by
  rw [sub_eq_add_neg, show -ω₂ = (-1 : ℝ) • ω₂ by ext; simp]
  exact exactForms2_add h₁ (exactForms2_smul (-1) h₂)

/-- Jacobian determinant of `(u, v) ↦ (1/u, v/u)` on `{u ≠ 0}` is `-1/u³`. -/
lemma fderiv_tau01_area {y : Euc 2} (hy : y 0 ≠ 0) :
    areaForm2.compContinuousLinearMap
      (fderiv ℝ (fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0)) y) =
    (-(1 / y 0 ^ 3)) • areaForm2 := by
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  let e₁ : Euc 2 := EuclideanSpace.single 1 1
  let p₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let em0 : ℝ →L[ℝ] Euc 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let em1 : ℝ →L[ℝ] Euc 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
  have hfn : (fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0)) =
      fun z => em0 (p₀ z)⁻¹ + em1 (p₁ z * (p₀ z)⁻¹) := by
    ext z i; fin_cases i
    · change (z 0)⁻¹ = (z 0)⁻¹ * e₀ 0 + z 1 * (z 0)⁻¹ * e₁ 0
      rw [euc2_single_00, euc2_single_10]; ring
    · change z 1 / z 0 = (z 0)⁻¹ * e₀ 1 + z 1 * (z 0)⁻¹ * e₁ 1
      rw [euc2_single_01, euc2_single_11, div_eq_mul_inv]; ring
  have hinv : HasFDerivAt (fun z : Euc 2 => (p₀ z)⁻¹) ((-(y 0 ^ 2)⁻¹) • p₀) y := by
    refine (((hasDerivAt_inv hy).hasFDerivAt).comp y p₀.hasFDerivAt).congr_fderiv ?_
    ext z; simp [mul_comm]
  have hdiv : HasFDerivAt (fun z : Euc 2 => p₁ z * (p₀ z)⁻¹)
      ((y 0)⁻¹ • p₁ + (y 1 * (-(y 0 ^ 2)⁻¹)) • p₀) y := by
    refine (p₁.hasFDerivAt.mul hinv).congr_fderiv ?_
    ext z; change y 1 * (-(y 0 ^ 2)⁻¹ * z 0) + (y 0)⁻¹ * z 1 =
      (y 0)⁻¹ * z 1 + y 1 * -(y 0 ^ 2)⁻¹ * z 0; ring
  let L := (em0.comp ((-(y 0 ^ 2)⁻¹) • p₀)) +
    (em1.comp ((y 0)⁻¹ • p₁ + (y 1 * (-(y 0 ^ 2)⁻¹)) • p₀))
  have htot : HasFDerivAt (fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0)) L y := by
    rw [hfn]; exact (em0.hasFDerivAt.comp y hinv).add (em1.hasFDerivAt.comp y hdiv)
  rw [euc2Form2_eta (areaForm2.compContinuousLinearMap _)]
  refine congrArg (· • areaForm2) ?_
  have hfd : fderiv ℝ (fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0)) y = L := htot.fderiv
  change areaForm2 (fderiv ℝ (fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0)) y ∘ ![e₀, e₁]) = _
  rw [hfd, areaForm2_apply]
  have hL00 : (L e₀) 0 = -(y 0 ^ 2)⁻¹ := by
    change (-(y 0 ^ 2)⁻¹ * e₀ 0) * e₀ 0 +
      ((y 0)⁻¹ * e₀ 1 + y 1 * -(y 0 ^ 2)⁻¹ * e₀ 0) * e₁ 0 = _
    rw [euc2_single_00, euc2_single_01, euc2_single_10]; ring
  have hL01 : (L e₀) 1 = y 1 * -(y 0 ^ 2)⁻¹ := by
    change (-(y 0 ^ 2)⁻¹ * e₀ 0) * e₀ 1 +
      ((y 0)⁻¹ * e₀ 1 + y 1 * -(y 0 ^ 2)⁻¹ * e₀ 0) * e₁ 1 = _
    rw [euc2_single_00, euc2_single_01, euc2_single_11]; ring
  have hL10 : (L e₁) 0 = 0 := by
    change (-(y 0 ^ 2)⁻¹ * e₁ 0) * e₀ 0 +
      ((y 0)⁻¹ * e₁ 1 + y 1 * -(y 0 ^ 2)⁻¹ * e₁ 0) * e₁ 0 = _
    rw [euc2_single_00, euc2_single_10, euc2_single_11]; ring
  have hL11 : (L e₁) 1 = (y 0)⁻¹ := by
    change (-(y 0 ^ 2)⁻¹ * e₁ 0) * e₀ 1 +
      ((y 0)⁻¹ * e₁ 1 + y 1 * -(y 0 ^ 2)⁻¹ * e₁ 0) * e₁ 1 = _
    rw [euc2_single_01, euc2_single_10, euc2_single_11]; ring
  change (L e₀) 0 * (L e₁) 1 - (L e₁) 0 * (L e₀) 1 = -(1 / y 0 ^ 3)
  rw [hL00, hL01, hL10, hL11]; field_simp; ring

/-- Jacobian determinant of `(u, v) ↦ (u/v, 1/v)` on `{v ≠ 0}` is `-1/v³`. -/
lemma fderiv_tau12_area {y : Euc 2} (hy : y 1 ≠ 0) :
    areaForm2.compContinuousLinearMap
      (fderiv ℝ (fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹) y) =
    (-(1 / y 1 ^ 3)) • areaForm2 := by
  let e₀ : Euc 2 := EuclideanSpace.single 0 1
  let e₁ : Euc 2 := EuclideanSpace.single 1 1
  let p₀ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let em0 : ℝ →L[ℝ] Euc 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let em1 : ℝ →L[ℝ] Euc 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight e₁
  have hfn : (fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹) =
      fun z => em0 (p₀ z * (p₁ z)⁻¹) + em1 (p₁ z)⁻¹ := by
    ext z i; fin_cases i
    · change z 0 / z 1 = z 0 * (z 1)⁻¹ * e₀ 0 + (z 1)⁻¹ * e₁ 0
      rw [euc2_single_00, euc2_single_10, div_eq_mul_inv]; ring
    · change (z 1)⁻¹ = z 0 * (z 1)⁻¹ * e₀ 1 + (z 1)⁻¹ * e₁ 1
      rw [euc2_single_01, euc2_single_11]; ring
  have hinv : HasFDerivAt (fun z : Euc 2 => (p₁ z)⁻¹) ((-(y 1 ^ 2)⁻¹) • p₁) y := by
    refine (((hasDerivAt_inv hy).hasFDerivAt).comp y p₁.hasFDerivAt).congr_fderiv ?_
    ext z; simp [mul_comm]
  have hdiv : HasFDerivAt (fun z : Euc 2 => p₀ z * (p₁ z)⁻¹)
      ((y 1)⁻¹ • p₀ + (y 0 * (-(y 1 ^ 2)⁻¹)) • p₁) y := by
    refine (p₀.hasFDerivAt.mul hinv).congr_fderiv ?_
    ext z; change y 0 * (-(y 1 ^ 2)⁻¹ * z 1) + (y 1)⁻¹ * z 0 =
      (y 1)⁻¹ * z 0 + y 0 * -(y 1 ^ 2)⁻¹ * z 1; ring
  let L := (em0.comp ((y 1)⁻¹ • p₀ + (y 0 * (-(y 1 ^ 2)⁻¹)) • p₁)) +
    (em1.comp ((-(y 1 ^ 2)⁻¹) • p₁))
  have htot : HasFDerivAt (fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹) L y := by
    rw [hfn]; exact (em0.hasFDerivAt.comp y hdiv).add (em1.hasFDerivAt.comp y hinv)
  rw [euc2Form2_eta (areaForm2.compContinuousLinearMap _)]
  refine congrArg (· • areaForm2) ?_
  have hfd : fderiv ℝ (fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹) y = L := htot.fderiv
  change areaForm2 (fderiv ℝ (fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹) y ∘ ![e₀, e₁]) = _
  rw [hfd, areaForm2_apply]
  have hL00 : (L e₀) 0 = (y 1)⁻¹ := by
    change ((y 1)⁻¹ * e₀ 0 + y 0 * -(y 1 ^ 2)⁻¹ * e₀ 1) * e₀ 0 +
      (-(y 1 ^ 2)⁻¹ * e₀ 1) * e₁ 0 = _
    rw [euc2_single_00, euc2_single_01, euc2_single_10]; ring
  have hL01 : (L e₀) 1 = 0 := by
    change ((y 1)⁻¹ * e₀ 0 + y 0 * -(y 1 ^ 2)⁻¹ * e₀ 1) * e₀ 1 +
      (-(y 1 ^ 2)⁻¹ * e₀ 1) * e₁ 1 = _
    rw [euc2_single_00, euc2_single_01, euc2_single_11]; ring
  have hL10 : (L e₁) 0 = y 0 * -(y 1 ^ 2)⁻¹ := by
    change ((y 1)⁻¹ * e₁ 0 + y 0 * -(y 1 ^ 2)⁻¹ * e₁ 1) * e₀ 0 +
      (-(y 1 ^ 2)⁻¹ * e₁ 1) * e₁ 0 = _
    rw [euc2_single_00, euc2_single_10, euc2_single_11]; ring
  have hL11 : (L e₁) 1 = -(y 1 ^ 2)⁻¹ := by
    change ((y 1)⁻¹ * e₁ 0 + y 0 * -(y 1 ^ 2)⁻¹ * e₁ 1) * e₀ 1 +
      (-(y 1 ^ 2)⁻¹ * e₁ 1) * e₁ 1 = _
    rw [euc2_single_01, euc2_single_10, euc2_single_11]; ring
  change (L e₀) 0 * (L e₁) 1 - (L e₁) 0 * (L e₀) 1 = -(1 / y 1 ^ 3)
  rw [hL00, hL01, hL10, hL11]; field_simp; ring

/-- 1D inversion integral identity: for `β ∈ C^∞(ℝ)` supported in `(1/2, 2)` with `∫_{-5}^5 β = 1`,
`∫ u in (1/2)..2, β (u⁻¹) / u² = 1`. -/
lemma integral_inv_sq_bump {β : ℝ → ℝ} (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    (hint : (∫ t in (1 / 2 : ℝ)..2, β t) = 1) :
    (∫ u in (1 / 2 : ℝ)..2, β u⁻¹ / u ^ 2) = 1 := by
  let F : ℝ → ℝ := fun t => ∫ s in (1 / 2 : ℝ)..t, β s
  have hFd : ∀ t : ℝ, HasDerivAt F (β t) t := fun t =>
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hβ.continuous.intervalIntegrable _ _)
      (hβ.continuous.stronglyMeasurableAtFilter volume (nhds t))
      hβ.continuous.continuousAt).hasDerivAt
  have hcomp : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun u => -F u⁻¹) (β u⁻¹ / u ^ 2) u := fun u hu => by
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    refine (((hFd u⁻¹).comp u (hasDerivAt_inv hu0)).neg).congr_deriv ?_
    change -(β u⁻¹ * -(u ^ 2)⁻¹) = β u⁻¹ / u ^ 2; ring
  have hcont : ContinuousOn (fun u : ℝ => β u⁻¹ / u ^ 2) (Set.uIcc (1 / 2 : ℝ) 2) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine ((hβ.continuous.comp_continuousOn (continuousOn_inv₀.mono fun u hu => ?_)).div
      (continuousOn_pow 2) fun u hu => pow_ne_zero 2 (by linarith [hu.1]))
    exact show u ≠ 0 by linarith [hu.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hcont.intervalIntegrable]
  have h1 : ((2 : ℝ)⁻¹ : ℝ) = 1 / 2 := by norm_num
  have h2 : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
  change -F (2 : ℝ)⁻¹ - -F (1 / 2 : ℝ)⁻¹ = 1
  rw [h1, h2]
  have hF0 : F (1 / 2) = 0 := intervalIntegral.integral_same
  rw [hF0, neg_zero, zero_sub, neg_neg]; exact hint

/-- Exactness of unit-integral bump `2`-forms on all three affine charts of `ℝP²`: orientation
reversal along `τ₀₁(u, v) = (1/u, v/u)` and `τ₁₂(u, v) = (u/v, 1/v)` forces exactness. -/
lemma rp2_exists_exact_unit_bump :
    ∃ bP : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) bP ∧
      (∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → bP (u, v) = 0) ∧
      (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, bP (u, v)) = 1 ∧
      ∀ i : Fin 3, rp2Push i (fun y => bP (y 0, y 1) • areaForm2) ∈ exactForms 2 RP2 2 := by
  obtain ⟨β, hβ_cd, _, hβ_zero, hβ_int⟩ := exists_smooth_bump_Ioo (1 / 2) 2 (by norm_num)
  have hβ_int_wide : ∀ a b : ℝ, a ≤ 1 / 2 → 2 ≤ b → (∫ t in a..b, β t) = 1 :=
    fun a b ha hb => by
      have hI1 : (∫ t in a..(1 / 2), β t) = 0 :=
        interval_zero fun s hs => hβ_zero s (Or.inl (by rw [Set.uIcc_of_le ha] at hs; exact hs.2))
      have hI2 : (∫ t in (2 : ℝ)..b, β t) = 0 :=
        interval_zero fun s hs => hβ_zero s (Or.inr (by rw [Set.uIcc_of_le hb] at hs; exact hs.1))
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hβ_cd.continuous.intervalIntegrable a (1 / 2))
          (hβ_cd.continuous.intervalIntegrable (1 / 2) b),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hβ_cd.continuous.intervalIntegrable (1 / 2) 2)
          (hβ_cd.continuous.intervalIntegrable 2 b),
        hI1, hI2, hβ_int]; ring
  let bP : ℝ × ℝ → ℝ := fun p => β p.1 * β p.2
  let bM : ℝ × ℝ → ℝ := fun p => β (-p.1) * β p.2
  have hbP_cd : ContDiff ℝ (⊤ : ℕ∞) bP :=
    (hβ_cd.comp contDiff_fst).mul (hβ_cd.comp contDiff_snd)
  have hbM_cd : ContDiff ℝ (⊤ : ℕ∞) bM :=
    (hβ_cd.comp contDiff_fst.neg).mul (hβ_cd.comp contDiff_snd)
  have hbP_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → bP (u, v) = 0 := fun u v h => by
    dsimp only [bP]
    rcases h with hu | hv
    · rw [hβ_zero u (by rcases le_abs.mp hu with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)]), zero_mul]
    · rw [hβ_zero v (by rcases le_abs.mp hv with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)]), mul_zero]
  have hbM_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → bM (u, v) = 0 := fun u v h => by
    dsimp only [bM]
    rcases h with hu | hv
    · rw [hβ_zero (-u) (by rcases le_abs.mp hu with h | h; exacts [Or.inl (by linarith), Or.inr (by linarith)]), zero_mul]
    · rw [hβ_zero v (by rcases le_abs.mp hv with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)]), mul_zero]
  have hbP_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, bP (u, v)) = 1 := by
    simp only [bP, intervalIntegral.integral_const_mul,
      hβ_int_wide (-5) 5 (by norm_num) (by norm_num), mul_one]
  have hbM_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, bM (u, v)) = 1 := by
    have hneg : (∫ u in (-5 : ℝ)..5, β (-u)) = 1 := by
      rw [intervalIntegral.integral_comp_neg]; simpa using hβ_int_wide (-5) 5 (by norm_num) (by norm_num)
    simp only [bM, intervalIntegral.integral_const_mul,
      hβ_int_wide (-5) 5 (by norm_num) (by norm_num), mul_one, hneg]
  -- Transformed bump `hP(u, v) = -(1/u³) bP(1/u, v/u)` (for `u > 0`, `0` for `u ≤ 0`)
  let hP : ℝ × ℝ → ℝ := fun p => if 0 < p.1 then -(1 / p.1 ^ 3) * bP (p.1⁻¹, p.2 / p.1) else 0
  have hhP_zero_u : ∀ p : ℝ × ℝ, p.1 ≤ 1 / 2 ∨ 2 ≤ p.1 → hP p = 0 := fun ⟨u, v⟩ hu => by
    dsimp only [hP]; split_ifs with hpos
    · have : β u⁻¹ = 0 := hβ_zero u⁻¹ (by
        rcases hu with h | h
        · right; rw [le_inv_comm₀ (by norm_num) hpos]; simpa using h
        · left; rw [inv_le_comm₀ hpos (by norm_num)]; simpa using h)
      simp [bP, this]
    · rfl
  have hhP_cd : ContDiff ℝ (⊤ : ℕ∞) hP := by
    rw [contDiff_iff_contDiffAt]; rintro ⟨u, v⟩
    by_cases hu : 1 / 4 < u
    · have hS : IsOpen {p : ℝ × ℝ | 1 / 4 < p.1} := isOpen_lt continuous_const continuous_fst
      have hcd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => -(1 / p.1 ^ 3) * bP (p.1⁻¹, p.2 / p.1))
          {p : ℝ × ℝ | 1 / 4 < p.1} :=
        ((contDiffOn_const.div (contDiffOn_fst.pow 3) fun p hp => by
          have : (1 / 4 : ℝ) < p.1 := hp; positivity).neg).mul
          (hbP_cd.comp_contDiffOn ((contDiffOn_fst.inv fun p hp => by
            have : (1 / 4 : ℝ) < p.1 := hp; linarith).prodMk
            (contDiffOn_snd.div contDiffOn_fst fun p hp => by
              have : (1 / 4 : ℝ) < p.1 := hp; linarith)))
      exact (hcd.congr fun p hp => by
        have : (0 : ℝ) < p.1 := by change 1 / 4 < p.1 at hp; linarith
        simp [hP, this]).contDiffAt (hS.mem_nhds hu)
    · have hS : IsOpen {p : ℝ × ℝ | p.1 < 1 / 2} := isOpen_lt continuous_fst continuous_const
      exact ((contDiffOn_const (c := (0 : ℝ)) (s := {p : ℝ × ℝ | p.1 < 1 / 2})).congr
        fun p hp => hhP_zero_u p (Or.inl (le_of_lt hp))).contDiffAt
        (hS.mem_nhds (show u < 1 / 2 by linarith))
  have hhP_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → hP (u, v) = 0 := fun u v h => by
    rcases h with hu | hv
    · exact hhP_zero_u (u, v) (by rcases le_abs.mp hu with h | h; exacts [Or.inr (by linarith), Or.inl (by linarith)])
    · by_cases hu2 : u ≤ 1 / 2 ∨ 2 ≤ u
      · exact hhP_zero_u (u, v) hu2
      · push Not at hu2
        dsimp only [hP]; rw [if_pos (by linarith)]
        have : β (v / u) = 0 := hβ_zero (v / u) (by
          rcases le_abs.mp hv with h | h
          · right; rw [le_div_iff₀ (by linarith)]; linarith
          · left; rw [div_le_iff₀ (by linarith)]; linarith)
        simp [bP, this]
  have hhP_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hP (u, v)) = -1 := by
    have hinner : ∀ u : ℝ, (∫ v in (-5 : ℝ)..5, hP (u, v)) =
        if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0 := fun u => by
      by_cases hu : 1 / 2 < u ∧ u < 2
      · rw [if_pos hu]
        have hu0 : 0 < u := by linarith
        have heq : (fun v : ℝ => hP (u, v)) = fun v => -(β u⁻¹ / u ^ 3) * β (v / u) := by
          ext v; simp [hP, hu0, bP]; ring
        simp_rw [heq, intervalIntegral.integral_const_mul]
        have hsc : (∫ v in (-5 : ℝ)..5, β (v / u)) = u := by
          simp_rw [div_eq_inv_mul]
          rw [intervalIntegral.integral_comp_mul_left (fun t => β t) (show u⁻¹ ≠ 0 by positivity)]
          simp only [inv_inv]
          rw [hβ_int_wide (u⁻¹ * -5) (u⁻¹ * 5)
            (by rw [inv_mul_le_iff₀ hu0]; linarith)
            (by rw [le_inv_mul_iff₀ hu0]; linarith), smul_eq_mul, mul_one]
        rw [hsc]; field_simp
      · rw [if_neg hu]
        refine interval_zero fun v _ =>
          hhP_zero_u (u, v) (by by_cases h1 : u ≤ 1 / 2; exacts [Or.inl h1, Or.inr (by push Not at hu; linarith [hu (lt_of_not_ge h1)])])
    simp_rw [hinner]
    have hsplit : (∫ u in (-5 : ℝ)..5, if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) =
        ∫ u in (1 / 2 : ℝ)..2, -(β u⁻¹ / u ^ 2) := by
      have hf_eq : ∀ u : ℝ, (if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) =
          if 0 < u then -(β u⁻¹ / u ^ 2) else 0 := fun u => by
        by_cases hu : 1 / 2 < u ∧ u < 2
        · rw [if_pos hu, if_pos (by linarith)]
        · rw [if_neg hu]; split_ifs with h0
          · have : β u⁻¹ = 0 := hβ_zero u⁻¹ (by
              by_cases h1 : u ≤ 1 / 2
              · right; rw [le_inv_comm₀ (by norm_num) h0]; linarith
              · left; rw [inv_le_comm₀ h0 (by norm_num)]; push Not at hu; linarith [hu (lt_of_not_ge h1)])
            simp [this]
          · rfl
      have hcont : Continuous (fun u : ℝ => if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) := by
        have : (fun u : ℝ => if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) =
            fun u => ∫ v in (-5 : ℝ)..5, hP (u, v) := funext fun u => (hinner u).symm
        rw [this]; exact (contDiff_parametric_integral 5 (by norm_num) hhP_cd).1.continuous
      have hJ1 : (∫ u in (-5 : ℝ)..(1 / 2),
          if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) = 0 :=
        interval_zero fun u hu => by
          rw [Set.uIcc_of_le (by norm_num)] at hu; rw [if_neg]; intro h; linarith [h.1, hu.2]
      have hJ2 : (∫ u in (2 : ℝ)..5,
          if 1 / 2 < u ∧ u < 2 then -(β u⁻¹ / u ^ 2) else 0) = 0 :=
        interval_zero fun u hu => by
          rw [Set.uIcc_of_le (by norm_num)] at hu; rw [if_neg]; intro h; linarith [h.2, hu.1]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-5) (1 / 2)) (hcont.intervalIntegrable (1 / 2) 5),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (1 / 2) 2) (hcont.intervalIntegrable 2 5),
        hJ1, hJ2, zero_add, add_zero]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
      rw [Set.uIoc_of_le (by norm_num)] at hu
      by_cases hu2 : u = 2
      · subst hu2; rw [if_neg (by norm_num), hβ_zero (2 : ℝ)⁻¹ (Or.inl (by norm_num))]; simp
      · rw [if_pos ⟨hu.1, lt_of_le_of_ne hu.2 hu2⟩]
    rw [hsplit, intervalIntegral.integral_neg, integral_inv_sq_bump hβ_cd hβ_int]
  -- `rp2Push 0 bP = rp2Push 1 hP`
  have hpush_01_P : rp2Push 0 (fun y => bP (y 0, y 1) • areaForm2) =
      rp2Push 1 (fun y => hP (y 0, y 1) • areaForm2) := by
    funext q; classical
    by_cases hq1 : q ∈ (rp2Chart 1).source
    · have h1_at : rp2Chart 1 ∈ atlas (Euc 2) RP2 := ⟨1, rfl⟩
      refine sub_eq_zero.mp (form_eq_zero_of_chartForm h1_at
        (ω := rp2Push 0 (fun y => bP (y 0, y 1) • areaForm2) -
          rp2Push 1 (fun y => hP (y 0, y 1) • areaForm2)) hq1 ?_)
      obtain ⟨_, hcf1⟩ := rp2Push_smooth 1 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => hP (y 0, y 1) • areaForm2)
        ((hhP_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hhP_supp (y 0) (y 1) hy])
      obtain ⟨_, hcf0⟩ := rp2Push_smooth 0 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => bP (y 0, y 1) • areaForm2)
        ((hbP_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hbP_supp (y 0) (y 1) hy])
      let y := rp2Chart 1 q
      change chartForm 2 2 (rp2Chart 1) (rp2Push 0 _) y -
        chartForm 2 2 (rp2Chart 1) (rp2Push 1 _) y = 0
      rw [hcf1]
      by_cases hq0 : q ∈ (rp2Chart 0).source
      · have h0_at : rp2Chart 0 ∈ atlas (Euc 2) RP2 := ⟨0, rfl⟩
        have hmem10 : (rp2Chart 1).symm y ∈ (rp2Chart 0).source := by
          rwa [(rp2Chart 1).left_inv hq1]
        have hy0 : y 0 ≠ 0 := (rp2_mem_inter y hmem10).2.1 ⟨rfl, rfl⟩
        rw [chartForm_transition h1_at h0_at _ trivial hmem10, hcf0, rp2_trans_10 hy0]
        have hev : (rp2Chart 0 ∘ (rp2Chart 1).symm) =ᶠ[nhds y]
            fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0) :=
          Filter.eventually_of_mem
            ((isOpen_ne.preimage (contDiff_coord 0).continuous).mem_nhds hy0)
            fun z hz => rp2_trans_10 hz
        rw [hev.fderiv_eq, smul_compCLM,
          fderiv_tau01_area hy0, smul_smul, euc2_zero, euc2_one]
        by_cases hpos : 0 < y 0
        · simp [hP, hpos, mul_comm]
        · have hb0 : bP ((y 0)⁻¹, y 1 / y 0) = 0 := by
            simp [bP, hβ_zero (y 0)⁻¹ (Or.inl (le_trans (inv_nonpos.mpr (le_of_not_gt hpos)) (by norm_num)))]
          simp [hP, hpos, hb0]
      · have hy0 : y 0 = 0 := by
          by_contra hnz; apply hq0
          rw [← (rp2Chart 1).left_inv hq1]
          have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * y 0 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        dsimp only [chartForm, rp2Push]
        rw [(rp2Chart 1).left_inv hq1, if_neg hq0, hhP_zero_u (y 0, y 1) (Or.inl (by linarith))]
        ext v; simp only [ContinuousAlternatingMap.sub_apply, zero_smul,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply]; exact sub_zero 0
    · dsimp only [rp2Push]; rw [if_neg hq1]; split_ifs with hq0
      · have hy0 : rp2Chart 0 q 0 = 0 := by
          by_contra hnz; apply hq1; rw [← (rp2Chart 0).left_inv hq0]
          have hr : (Real.sqrt (1 + rp2Chart 0 q 0 ^ 2 + rp2Chart 0 q 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change _ * rp2Chart 0 q 0 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        have : bP (rp2Chart 0 q 0, rp2Chart 0 q 1) = 0 := by
          simp [bP, hy0, hβ_zero 0 (Or.inl (by norm_num))]
        rw [this, zero_smul]; ext v; rfl
      · rfl
  -- Transformed negative bump `hM(u, v) = hP(-u, -v)` has integral `+1` and `rp2Push 0 bM = rp2Push 1 hM`!
  let hM : ℝ × ℝ → ℝ := fun p => -hP (-p.1, -p.2)
  have hhM_cd : ContDiff ℝ (⊤ : ℕ∞) hM :=
    (hhP_cd.comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg
  have hhM_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → hM (u, v) = 0 := fun u v h => by
    dsimp only [hM]; rw [neg_eq_zero]; refine hhP_supp (-u) (-v) ?_
    simpa [abs_neg] using h
  have hhM_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hM (u, v)) = 1 := by
    have hin : ∀ u : ℝ, (∫ v in (-5 : ℝ)..5, hM (u, v)) = -∫ v in (-5 : ℝ)..5, hP (-u, v) :=
      fun u => by
        have h1 : (∫ v in (-5 : ℝ)..5, -hP (-u, -v)) = -∫ v in (-5 : ℝ)..5, hP (-u, -v) :=
          intervalIntegral.integral_neg
        have h2 : (∫ v in (-5 : ℝ)..5, hP (-u, -v)) = ∫ v in (-5 : ℝ)..5, hP (-u, v) := by
          simpa only [neg_neg] using
            (intervalIntegral.integral_comp_neg (a := -5) (b := 5) (fun v => hP (-u, v)))
        exact h1.trans (congrArg Neg.neg h2)
    simp_rw [hin]; rw [intervalIntegral.integral_neg]
    have hout : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hP (-u, v)) =
        ∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hP (u, v) := by
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -5) (b := 5)
          (fun u => ∫ v in (-5 : ℝ)..5, hP (u, v)))
    rw [hout, hhP_int, neg_neg]
  have hpush_01_M : rp2Push 0 (fun y => bM (y 0, y 1) • areaForm2) =
      rp2Push 1 (fun y => hM (y 0, y 1) • areaForm2) := by
    funext q
    classical
    by_cases hq1 : q ∈ (rp2Chart 1).source
    · have h1_at : rp2Chart 1 ∈ atlas (Euc 2) RP2 := ⟨1, rfl⟩
      refine sub_eq_zero.mp (form_eq_zero_of_chartForm h1_at
        (ω := rp2Push 0 (fun y => bM (y 0, y 1) • areaForm2) -
          rp2Push 1 (fun y => hM (y 0, y 1) • areaForm2)) hq1 ?_)
      obtain ⟨_, hcf1⟩ := rp2Push_smooth 1 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => hM (y 0, y 1) • areaForm2)
        ((hhM_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hhM_supp (y 0) (y 1) hy])
      obtain ⟨_, hcf0⟩ := rp2Push_smooth 0 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => bM (y 0, y 1) • areaForm2)
        ((hbM_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hbM_supp (y 0) (y 1) hy])
      let y := rp2Chart 1 q
      change chartForm 2 2 (rp2Chart 1) (rp2Push 0 _) y -
        chartForm 2 2 (rp2Chart 1) (rp2Push 1 _) y = 0
      rw [hcf1]
      by_cases hq0 : q ∈ (rp2Chart 0).source
      · have h0_at : rp2Chart 0 ∈ atlas (Euc 2) RP2 := ⟨0, rfl⟩
        have hmem10 : (rp2Chart 1).symm y ∈ (rp2Chart 0).source := by
          rwa [(rp2Chart 1).left_inv hq1]
        have hy0 : y 0 ≠ 0 := (rp2_mem_inter y hmem10).2.1 ⟨rfl, rfl⟩
        rw [chartForm_transition h1_at h0_at _ trivial hmem10, hcf0, rp2_trans_10 hy0]
        have hev : (rp2Chart 0 ∘ (rp2Chart 1).symm) =ᶠ[nhds y]
            fun z : Euc 2 => euc2 (z 0)⁻¹ (z 1 / z 0) :=
          Filter.eventually_of_mem
            ((isOpen_ne.preimage (contDiff_coord 0).continuous).mem_nhds hy0)
            fun z hz => rp2_trans_10 hz
        rw [hev.fderiv_eq, smul_compCLM,
          fderiv_tau01_area hy0, smul_smul, euc2_zero, euc2_one]
        by_cases hneg : 0 < -y 0
        · have heq : bM ((y 0)⁻¹, y 1 / y 0) * -(1 / y 0 ^ 3) = hM (y 0, y 1) := by
            simp only [hM, hP, hneg, ↓reduceIte, bM, bP]
            have h1 : (-y 0)⁻¹ = -(y 0)⁻¹ := by rw [inv_neg]
            have h2 : -y 1 / -y 0 = y 1 / y 0 := neg_div_neg_eq _ _
            rw [h1, h2]; field_simp
          rw [heq, sub_self]
        · have hb0 : bM ((y 0)⁻¹, y 1 / y 0) = 0 := by
            have hypos : 0 ≤ y 0 := by linarith
            simp [bM, hβ_zero (-(y 0)⁻¹) (Or.inl (by
              have : -(y 0)⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr hypos); linarith))]
          have hm0 : hM (y 0, y 1) = 0 := by dsimp only [hM, hP]; rw [if_neg hneg, neg_zero]
          dsimp only; rw [hb0, hm0, zero_mul, sub_self]
      · have hy0 : y 0 = 0 := by
          by_contra hnz; apply hq0; rw [← (rp2Chart 1).left_inv hq1]
          have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change _ * y 0 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        have hm0 : hM (y 0, y 1) = 0 := by simp [hM, hP, hy0]
        dsimp only [chartForm, rp2Push]
        rw [(rp2Chart 1).left_inv hq1, if_neg hq0, hm0, zero_smul]; ext v; exact sub_zero 0
    · dsimp only [rp2Push]; rw [if_neg hq1]; split_ifs with hq0
      · have hy0 : rp2Chart 0 q 0 = 0 := by
          by_contra hnz; apply hq1; rw [← (rp2Chart 0).left_inv hq0]
          have hr : (Real.sqrt (1 + rp2Chart 0 q 0 ^ 2 + rp2Chart 0 q 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change _ * rp2Chart 0 q 0 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        have : bM (rp2Chart 0 q 0, rp2Chart 0 q 1) = 0 := by
          simp [bM, hy0, hβ_zero 0 (Or.inl (by norm_num))]
        rw [this, zero_smul]; ext v; rfl
      · rfl
  -- Combine: `rp2Push 0 bP + rp2Push 1 bP`, `rp2Push 0 bM - rp2Push 1 bP`, `rp2Push 0 bP - rp2Push 0 bM` all exact!
  let Ω0P := rp2Push 0 (fun y => bP (y 0, y 1) • areaForm2)
  let Ω0M := rp2Push 0 (fun y => bM (y 0, y 1) • areaForm2)
  let Ω1P := rp2Push 1 (fun y => bP (y 0, y 1) • areaForm2)
  let Ω2P := rp2Push 2 (fun y => bP (y 0, y 1) • areaForm2)
  have hpush_lin : ∀ (i : Fin 3) (f₁ f₂ : ℝ × ℝ → ℝ) (c : ℝ),
      rp2Push i (fun y => f₁ (y 0, y 1) • areaForm2) +
        c • rp2Push i (fun y => f₂ (y 0, y 1) • areaForm2) =
      rp2Push i (fun y => (f₁ (y 0, y 1) + c * f₂ (y 0, y 1)) • areaForm2) := by
    intro i f₁ f₂ c; funext q
    classical
    dsimp only [Pi.add_apply, Pi.smul_apply, rp2Push]
    split_ifs
    · ext v
      change (f₁ _ * areaForm2 _) + c * (f₂ _ * areaForm2 _) =
        (f₁ _ + c * f₂ _) * areaForm2 _
      ring
    · ext v; simp
  have hint_lin : ∀ (f₁ f₂ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f₁ → ContDiff ℝ (⊤ : ℕ∞) f₂ →
      ∀ c : ℝ, (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, (f₁ (u, v) + c * f₂ (u, v))) =
        (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, f₁ (u, v)) +
        c * (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, f₂ (u, v)) := fun f₁ f₂ h₁ h₂ c => by
    have hin : ∀ u : ℝ, (∫ v in (-5 : ℝ)..5, (f₁ (u, v) + c * f₂ (u, v))) =
        (∫ v in (-5 : ℝ)..5, f₁ (u, v)) + c * (∫ v in (-5 : ℝ)..5, f₂ (u, v)) := fun u => by
      have hc1 : Continuous (fun v : ℝ => f₁ (u, v)) :=
        h₁.continuous.comp ((continuous_const (y := u)).prodMk continuous_id)
      have hc2 : Continuous (fun v : ℝ => c * f₂ (u, v)) :=
        (h₂.continuous.comp ((continuous_const (y := u)).prodMk continuous_id)).const_mul c
      have ha := intervalIntegral.integral_add (μ := volume)
        (hc1.intervalIntegrable (-5) 5) (hc2.intervalIntegrable (-5) 5)
      have hm : (∫ v in (-5 : ℝ)..5, c * f₂ (u, v)) = c * ∫ v in (-5 : ℝ)..5, f₂ (u, v) :=
        intervalIntegral.integral_const_mul c (fun v => f₂ (u, v))
      exact ha.trans (congrArg _ hm)
    simp_rw [hin]
    have ha := intervalIntegral.integral_add (μ := volume)
      ((contDiff_parametric_integral 5 (by norm_num) h₁).1.continuous.intervalIntegrable (-5) 5)
      (((contDiff_parametric_integral 5 (by norm_num) h₂).1.continuous.const_mul c).intervalIntegrable (-5) 5)
    have hm : (∫ u in (-5 : ℝ)..5, c * ∫ v in (-5 : ℝ)..5, f₂ (u, v)) =
        c * ∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, f₂ (u, v) :=
      intervalIntegral.integral_const_mul c (fun u => ∫ v in (-5 : ℝ)..5, f₂ (u, v))
    exact ha.trans (congrArg _ hm)
  have hex1 : Ω0P + Ω1P ∈ exactForms 2 RP2 2 := by
    have : Ω0P + Ω1P = rp2Push 1 (fun y => (hP (y 0, y 1) + 1 * bP (y 0, y 1)) • areaForm2) := by
      dsimp only [Ω0P, Ω1P]; rw [hpush_01_P, ← hpush_lin, one_smul]
    rw [this]; refine rp2Push2_exact_of_integral_zero 1 (by norm_num)
      (h := fun p => hP p + 1 * bP p)
      (hhP_cd.add (contDiff_const.mul hbP_cd))
      (fun u v h => by rw [hhP_supp u v h, hbP_supp u v h]; ring)
      ((hint_lin hP bP hhP_cd hbP_cd 1).trans (by rw [hhP_int, hbP_int]; ring))
  have hex2 : Ω0M - Ω1P ∈ exactForms 2 RP2 2 := by
    have : Ω0M - Ω1P = rp2Push 1 (fun y => (hM (y 0, y 1) + (-1) * bP (y 0, y 1)) • areaForm2) := by
      dsimp only [Ω0M, Ω1P]; rw [hpush_01_M, ← hpush_lin]; ext q v; simp [sub_eq_add_neg]
    rw [this]; exact rp2Push2_exact_of_integral_zero 1 (by norm_num)
      (h := fun p => hM p + (-1) * bP p)
      (hhM_cd.add (contDiff_const.mul hbP_cd))
      (fun u v h => by rw [hhM_supp u v h, hbP_supp u v h]; ring)
      ((hint_lin hM bP hhM_cd hbP_cd (-1)).trans (by rw [hhM_int, hbP_int]; ring))
  have hex3 : Ω0P - Ω0M ∈ exactForms 2 RP2 2 := by
    have : Ω0P - Ω0M = rp2Push 0 (fun y => (bP (y 0, y 1) + (-1) * bM (y 0, y 1)) • areaForm2) := by
      dsimp only [Ω0P, Ω0M]; rw [← hpush_lin]; ext q v; simp [sub_eq_add_neg]
    rw [this]; exact rp2Push2_exact_of_integral_zero 0 (by norm_num)
      (h := fun p => bP p + (-1) * bM p)
      (hbP_cd.add (contDiff_const.mul hbM_cd))
      (fun u v h => by rw [hbP_supp u v h, hbM_supp u v h]; ring)
      ((hint_lin bP bM hbP_cd hbM_cd (-1)).trans (by rw [hbP_int, hbM_int]; ring))
  have hex_Ω0P : Ω0P ∈ exactForms 2 RP2 2 := by
    have hid : Ω0P = (1 / 2 : ℝ) • ((Ω0P + Ω1P) + (Ω0M - Ω1P) + (Ω0P - Ω0M)) := by
      ext q v; simp; ring
    rw [hid]; exact exactForms2_smul (1 / 2) (exactForms2_add (exactForms2_add hex1 hex2) hex3)
  have hex_Ω1P : Ω1P ∈ exactForms 2 RP2 2 := by
    have hid : Ω1P = (Ω0P + Ω1P) - Ω0P := by ext q v; simp
    rw [hid]; exact exactForms2_sub hex1 hex_Ω0P
  -- Also `Ω2P` is exact via `rp2Push 2 bP = rp2Push 1 (fun p => hP (p.2, p.1))`!
  let hP2 : ℝ × ℝ → ℝ := fun p => hP (p.2, p.1)
  have hhP2_cd : ContDiff ℝ (⊤ : ℕ∞) hP2 := hhP_cd.comp (contDiff_snd.prodMk contDiff_fst)
  have hhP2_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → hP2 (u, v) = 0 :=
    fun u v h => hhP_supp v u h.symm
  have hhP2_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hP2 (u, v)) = -1 := by
    have hle5 : (-5 : ℝ) ≤ 5 := by norm_num
    let μ5 : Measure ℝ := volume.restrict (Ioc (-5 : ℝ) 5)
    have hint2 : Integrable (Function.uncurry fun u v : ℝ => hP (v, u)) (μ5.prod μ5) := by
      have hi : Integrable hP2 (volume.restrict (Ioc (-5 : ℝ) 5 ×ˢ Ioc (-5 : ℝ) 5)) :=
        (hhP2_cd.continuous.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hmp : μ5.prod μ5 = volume.restrict (Ioc (-5 : ℝ) 5 ×ˢ Ioc (-5 : ℝ) 5) :=
        Measure.prod_restrict (Ioc (-5 : ℝ) 5) (Ioc (-5 : ℝ) 5)
      have hfe : (Function.uncurry fun u v : ℝ => hP (v, u)) = hP2 := funext fun ⟨_, _⟩ => rfl
      rw [hmp, hfe]; exact hi
    have hfub : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hP2 (u, v)) =
        ∫ v in (-5 : ℝ)..5, ∫ u in (-5 : ℝ)..5, hP (v, u) := by
      simp only [hP2, intervalIntegral.integral_of_le hle5]
      exact integral_integral_swap hint2
    exact hfub.trans hhP_int
  have hpush_21 : Ω2P = rp2Push 1 (fun y => hP2 (y 0, y 1) • areaForm2) := by
    funext q
    classical
    by_cases hq1 : q ∈ (rp2Chart 1).source
    · have h1_at : rp2Chart 1 ∈ atlas (Euc 2) RP2 := ⟨1, rfl⟩
      refine sub_eq_zero.mp (form_eq_zero_of_chartForm h1_at
        (ω := Ω2P - rp2Push 1 (fun y => hP2 (y 0, y 1) • areaForm2)) hq1 ?_)
      obtain ⟨_, hcf1⟩ := rp2Push_smooth 1 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => hP2 (y 0, y 1) • areaForm2)
        ((hhP2_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hhP2_supp (y 0) (y 1) hy])
      obtain ⟨_, hcf2⟩ := rp2Push_smooth 2 (by norm_num : (0 : ℝ) < 5)
        (α := fun y : Euc 2 => bP (y 0, y 1) • areaForm2)
        ((hbP_cd.comp ((contDiff_coord 0).prodMk (contDiff_coord 1))).smul contDiff_const)
        (fun y hy => by simp [hbP_supp (y 0) (y 1) hy])
      let y := rp2Chart 1 q
      change chartForm 2 2 (rp2Chart 1) Ω2P y -
        chartForm 2 2 (rp2Chart 1) (rp2Push 1 _) y = 0
      rw [hcf1]
      by_cases hq2 : q ∈ (rp2Chart 2).source
      · have h2_at : rp2Chart 2 ∈ atlas (Euc 2) RP2 := ⟨2, rfl⟩
        have hmem12 : (rp2Chart 1).symm y ∈ (rp2Chart 2).source := by
          rwa [(rp2Chart 1).left_inv hq1]
        have hy1 : y 1 ≠ 0 := (rp2_mem_inter y hmem12).2.2.2.2.1 ⟨rfl, rfl⟩
        rw [chartForm_transition h1_at h2_at _ trivial hmem12, hcf2, rp2_trans_12 hy1]
        have hev : (rp2Chart 2 ∘ (rp2Chart 1).symm) =ᶠ[nhds y]
            fun z : Euc 2 => euc2 (z 0 / z 1) (z 1)⁻¹ :=
          Filter.eventually_of_mem
            ((isOpen_ne.preimage (contDiff_coord 1).continuous).mem_nhds hy1)
            fun z hz => rp2_trans_12 hz
        rw [hev.fderiv_eq, smul_compCLM,
          fderiv_tau12_area hy1, smul_smul, euc2_zero, euc2_one]
        by_cases hpos : 0 < y 1
        · simp [hP2, hP, hpos, bP, mul_comm]
        · have hb0 : bP (y 0 / y 1, (y 1)⁻¹) = 0 := by
            simp [bP, hβ_zero (y 1)⁻¹ (Or.inl (le_trans (inv_nonpos.mpr (le_of_not_gt hpos)) (by norm_num)))]
          simp [hP2, hP, hpos, hb0]
      · have hy1 : y 1 = 0 := by
          by_contra hnz; apply hq2; rw [← (rp2Chart 1).left_inv hq1]
          have hr : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change _ * y 1 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        have hp20 : hP2 (y 0, y 1) = 0 := by simp [hP2, hP, hy1]
        dsimp only [chartForm, Ω2P, rp2Push]
        rw [(rp2Chart 1).left_inv hq1, if_neg hq2, hp20, zero_smul]; ext v; exact sub_zero 0
    · dsimp only [Ω2P, rp2Push]; rw [if_neg hq1]; split_ifs with hq2
      · have hy1 : rp2Chart 2 q 1 = 0 := by
          by_contra hnz; apply hq1; rw [← (rp2Chart 2).left_inv hq2]
          have hr : (Real.sqrt (1 + rp2Chart 2 q 0 ^ 2 + rp2Chart 2 q 1 ^ 2))⁻¹ ≠ 0 := by positivity
          change _ * rp2Chart 2 q 1 * _ ≠ 0
          exact mul_ne_zero (mul_ne_zero hr hnz) (mul_ne_zero hr hnz)
        have : bP (rp2Chart 2 q 0, rp2Chart 2 q 1) = 0 := by
          simp [bP, hy1, hβ_zero 0 (Or.inl (by norm_num))]
        rw [this, zero_smul]; ext v; rfl
      · rfl
  have hex_Ω2P : Ω2P ∈ exactForms 2 RP2 2 := by
    have hex21 : Ω2P + Ω1P ∈ exactForms 2 RP2 2 := by
      have : Ω2P + Ω1P = rp2Push 1 (fun y => (hP2 (y 0, y 1) + 1 * bP (y 0, y 1)) • areaForm2) := by
        dsimp only [Ω1P]; rw [hpush_21, ← hpush_lin, one_smul]
      rw [this]; exact rp2Push2_exact_of_integral_zero 1 (by norm_num)
        (h := fun p => hP2 p + 1 * bP p)
        (hhP2_cd.add (contDiff_const.mul hbP_cd))
        (fun u v h => by rw [hhP2_supp u v h, hbP_supp u v h]; ring)
        ((hint_lin hP2 bP hhP2_cd hbP_cd 1).trans (by rw [hhP2_int, hbP_int]; ring))
    have hid : Ω2P = (Ω2P + Ω1P) - Ω1P := by ext q v; simp
    rw [hid]; exact exactForms2_sub hex21 hex_Ω1P
  exact ⟨bP, hbP_cd, hbP_supp, hbP_int,
    fun i => by fin_cases i; exacts [hex_Ω0P, hex_Ω1P, hex_Ω2P]⟩

/-- `H^2_dR(ℝP²) = 0`: decompose any smooth `2`-form via a smooth partition of unity across the
three affine charts and subtract exact multiples of the unit bump `2`-form. -/
lemma rp2_H2_subsingleton : Subsingleton (DeRhamCohomology 2 RP2 2) := by
  refine subQuot_subsingleton ?_
  rintro ω ⟨hω, _⟩
  obtain ⟨bP, hbP_cd, hbP_supp, hbP_int, hex_all⟩ := rp2_exists_exact_unit_bump
  have hpush_lin : ∀ (i : Fin 3) (f₁ f₂ : ℝ × ℝ → ℝ) (c : ℝ),
      rp2Push i (fun y => f₁ (y 0, y 1) • areaForm2) +
        c • rp2Push i (fun y => f₂ (y 0, y 1) • areaForm2) =
      rp2Push i (fun y => (f₁ (y 0, y 1) + c * f₂ (y 0, y 1)) • areaForm2) := by
    intro i f₁ f₂ c; funext q
    classical
    dsimp only [Pi.add_apply, Pi.smul_apply, rp2Push]
    split_ifs
    · ext v
      change (f₁ _ * areaForm2 _) + c * (f₂ _ * areaForm2 _) =
        (f₁ _ + c * f₂ _) * areaForm2 _
      ring
    · ext v; simp
  -- Decompose any `ω ∈ Ω²(ℝP²)` via a smooth partition of unity `χ_0 + χ_1 + χ_2 = 1`!
  obtain ⟨ψ, hψ_cd, hψ_nn, hψ_lo, hψ_hi⟩ := exists_smooth_cutoff (1 / 5) (1 / 4) (by norm_num)
  let Sψ : RP2 → ℝ := fun q => ψ (rp2Ver q 0 0) + ψ (rp2Ver q 1 1) + ψ (rp2Ver q 2 2)
  have hSψ_pos : ∀ q : RP2, 1 ≤ Sψ q := fun q => by
    induction q using Quotient.inductionOn with | h x =>
    have hsum : rp2Ver (Quotient.mk s2Setoid x) 0 0 + rp2Ver (Quotient.mk s2Setoid x) 1 1 +
        rp2Ver (Quotient.mk s2Setoid x) 2 2 = 1 := by simpa [rp2Ver, sq] using x.2
    have h0 := hψ_nn (rp2Ver (Quotient.mk s2Setoid x) 0 0)
    have h1 := hψ_nn (rp2Ver (Quotient.mk s2Setoid x) 1 1)
    have h2 := hψ_nn (rp2Ver (Quotient.mk s2Setoid x) 2 2)
    dsimp only [Sψ]
    by_cases c0 : 1 / 4 ≤ rp2Ver (Quotient.mk s2Setoid x) 0 0
    · linarith [hψ_hi _ c0]
    · by_cases c1 : 1 / 4 ≤ rp2Ver (Quotient.mk s2Setoid x) 1 1
      · linarith [hψ_hi _ c1]
      · have c2 : 1 / 4 ≤ rp2Ver (Quotient.mk s2Setoid x) 2 2 := by linarith
        linarith [hψ_hi _ c2]
  let χ : Fin 3 → RP2 → ℝ := fun i q => ψ (rp2Ver q i i) / Sψ q
  have hχ_ver_cd : ∀ i k : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun y : Euc 2 => rp2Ver ((rp2Chart i).symm y) k k) := fun i k => by
    have hc0 := contDiff_coord (d := 2) 0
    have hc1 := contDiff_coord (d := 2) 1
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 2 => (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹) :=
      ((contDiff_const.add (hc0.pow 2)).add (hc1.pow 2)).inv fun y => by positivity
    have heq : (fun y : Euc 2 => rp2Ver ((rp2Chart i).symm y) k k) =
        fun y : Euc 2 => (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ *
          (if k = i then 1 else if k = (rp2Other i).1 then y 0 ^ 2 else y 1 ^ 2) := by
      ext y
      have hpos : 0 < 1 + y 0 ^ 2 + y 1 ^ 2 := by positivity
      have hr2 : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ *
          (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ = (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ := by
        rw [← sq, inv_pow, Real.sq_sqrt hpos.le]
      have hm : ∀ a : ℝ, ((Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * a) *
          ((Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ * a) =
          (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ * a ^ 2 := fun a => by
        rw [← hr2]; ring
      have h1 : (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ *
          (Real.sqrt (1 + y 0 ^ 2 + y 1 ^ 2))⁻¹ =
          (1 + y 0 ^ 2 + y 1 ^ 2)⁻¹ * 1 := by rw [hr2, mul_one]
      fin_cases i <;> fin_cases k
      · exact h1
      · exact hm (y 0)
      · exact hm (y 1)
      · exact hm (y 0)
      · exact h1
      · exact hm (y 1)
      · exact hm (y 0)
      · exact hm (y 1)
      · exact h1
    rw [heq]; refine hd.mul ?_
    split_ifs; exacts [contDiff_const, hc0.pow 2, hc1.pow 2]
  have hχ_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc 2 => χ i ((rp2Chart i).symm y)) :=
    fun i => (hψ_cd.comp (hχ_ver_cd i i)).div
      (((hψ_cd.comp (hχ_ver_cd i 0)).add (hψ_cd.comp (hχ_ver_cd i 1))).add
        (hψ_cd.comp (hχ_ver_cd i 2)))
      fun y => ne_of_gt (lt_of_lt_of_le zero_lt_one (hSψ_pos _))
  have hpiece_exact : ∀ i : Fin 3, (fun q => χ i q • ω q) ∈ exactForms 2 RP2 2 := fun i => by
    let ev2 : (Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun α => α ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        cont := continuous_eval_const _ }
    let hi : ℝ × ℝ → ℝ := fun p =>
      χ i ((rp2Chart i).symm (euc2 p.1 p.2)) *
        ev2 (chartForm 2 2 (rp2Chart i) ω (euc2 p.1 p.2))
    have hi_at : rp2Chart i ∈ atlas (Euc 2) RP2 := ⟨i, rfl⟩
    have hωi_cd : ContDiff ℝ (⊤ : ℕ∞) (chartForm 2 2 (rp2Chart i) ω) :=
      contDiffOn_univ.mp ((hω (rp2Chart i) hi_at).mono fun _ _ => ⟨trivial, trivial⟩)
    have hhi_cd : ContDiff ℝ (⊤ : ℕ∞) hi :=
      ((hχ_cd i).comp contDiff_euc2).mul (ev2.contDiff.comp (hωi_cd.comp contDiff_euc2))
    have hhi_supp : ∀ u v : ℝ, (5 : ℝ) ≤ |u| ∨ (5 : ℝ) ≤ |v| → hi (u, v) = 0 := fun u v h => by
      have hsq : 25 ≤ u ^ 2 + v ^ 2 := by
        rcases h with hu | hv
        · have h1 : (5 : ℝ) ^ 2 ≤ u ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)])
          linarith [sq_nonneg v]
        · have h1 : (5 : ℝ) ^ 2 ≤ v ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num)])
          linarith [sq_nonneg u]
      have hver : rp2Ver ((rp2Chart i).symm (euc2 u v)) i i ≤ 1 / 5 := by
        have hv1 : rp2Ver ((rp2Chart i).symm (euc2 u v)) i i = (1 + u ^ 2 + v ^ 2)⁻¹ := by
          have hpos : 0 < 1 + (euc2 u v 0) ^ 2 + (euc2 u v 1) ^ 2 := by positivity
          have hr2 : (Real.sqrt (1 + (euc2 u v 0) ^ 2 + (euc2 u v 1) ^ 2))⁻¹ *
              (Real.sqrt (1 + (euc2 u v 0) ^ 2 + (euc2 u v 1) ^ 2))⁻¹ =
              (1 + u ^ 2 + v ^ 2)⁻¹ := by
            rw [← sq, inv_pow, Real.sq_sqrt hpos.le, euc2_zero, euc2_one]
          fin_cases i <;> exact hr2
        rw [hv1, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      dsimp only [hi, χ]; rw [hψ_lo _ hver, zero_div, zero_mul]
    have hpiece_eq : (fun q : RP2 => χ i q • ω q) =
        rp2Push i (fun y => hi (y 0, y 1) • areaForm2) := by
      funext q
      classical
      by_cases hqs : q ∈ (rp2Chart i).source
      · dsimp only [rp2Push]; rw [if_pos hqs]
        have heta := euc2Form2_eta (chartForm 2 2 (rp2Chart i) ω (rp2Chart i q))
        have hhi_val : hi (rp2Chart i q 0, rp2Chart i q 1) =
            χ i q * (chartForm 2 2 (rp2Chart i) ω (rp2Chart i q))
              ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
          dsimp only [hi]; rw [euc2_eta, (rp2Chart i).left_inv hqs]; rfl
        rw [hhi_val, mul_smul, ← heta]
        ext v
        have hid := (chart_mfderiv_comp hi_at hqs).2
        have hv : (fun r => mfderiv (eucModel 2) (eucModel 2) (rp2Chart i).symm (rp2Chart i q)
            (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) q (v r))) = v :=
          funext fun r => DFunLike.congr_fun hid (v r)
        have hlinv : (rp2Chart i).symm (rp2Chart i q) = q := (rp2Chart i).left_inv hqs
        change χ i q * (ω q : Euc 2 [⋀^Fin 2]→L[ℝ] ℝ) v =
            χ i q * (ω ((rp2Chart i).symm (rp2Chart i q)) : Euc 2 [⋀^Fin 2]→L[ℝ] ℝ)
              (fun r => mfderiv (eucModel 2) (eucModel 2) (rp2Chart i).symm (rp2Chart i q)
                (mfderiv (eucModel 2) (eucModel 2) (rp2Chart i) q (v r)))
        rw [hv, hlinv]
      · have h0 : rp2Ver q i i = 0 := Classical.not_not.mp hqs
        dsimp only [rp2Push, χ]; rw [if_neg hqs, h0, hψ_lo 0 (by norm_num), zero_div, zero_smul]
    let ci : ℝ := ∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5, hi (u, v)
    have hrem_int : (∫ u in (-5 : ℝ)..5, ∫ v in (-5 : ℝ)..5,
        (hi (u, v) + (-ci) * bP (u, v))) = 0 := by
      have hin : ∀ u : ℝ, (∫ v in (-5 : ℝ)..5, (hi (u, v) + (-ci) * bP (u, v))) =
          (∫ v in (-5 : ℝ)..5, hi (u, v)) + (-ci) * (∫ v in (-5 : ℝ)..5, bP (u, v)) := fun u => by
        have hc1 : Continuous (fun v : ℝ => hi (u, v)) :=
          hhi_cd.continuous.comp ((continuous_const (y := u)).prodMk continuous_id)
        have hc2 : Continuous (fun v : ℝ => (-ci) * bP (u, v)) :=
          (hbP_cd.continuous.comp ((continuous_const (y := u)).prodMk continuous_id)).const_mul (-ci)
        exact (intervalIntegral.integral_add (μ := volume)
          (hc1.intervalIntegrable (-5) 5) (hc2.intervalIntegrable (-5) 5)).trans
          (congrArg _ (intervalIntegral.integral_const_mul (-ci) (fun v => bP (u, v))))
      simp_rw [hin]
      have ha := intervalIntegral.integral_add (μ := volume)
        ((contDiff_parametric_integral 5 (by norm_num) hhi_cd).1.continuous.intervalIntegrable (-5) 5)
        (((contDiff_parametric_integral 5 (by norm_num) hbP_cd).1.continuous.const_mul (-ci)).intervalIntegrable (-5) 5)
      have hm := intervalIntegral.integral_const_mul
        (a := -5) (b := 5) (μ := volume) (-ci) (fun u => ∫ v in (-5 : ℝ)..5, bP (u, v))
      rw [ha, hm, hbP_int]; dsimp only [ci]; ring
    have hrem : rp2Push i (fun y => (hi (y 0, y 1) + (-ci) * bP (y 0, y 1)) • areaForm2) ∈
        exactForms 2 RP2 2 :=
      rp2Push2_exact_of_integral_zero i (by norm_num)
        (h := fun p => hi p + (-ci) * bP p)
        (hhi_cd.add (contDiff_const.mul hbP_cd))
        (fun u v h => by rw [hhi_supp u v h, hbP_supp u v h]; ring)
        hrem_int
    rw [← hpush_lin] at hrem
    rw [hpiece_eq]
    have hid : rp2Push i (fun y => hi (y 0, y 1) • areaForm2) =
        (rp2Push i (fun y => hi (y 0, y 1) • areaForm2) +
          (-ci) • rp2Push i (fun y => bP (y 0, y 1) • areaForm2)) +
        ci • rp2Push i (fun y => bP (y 0, y 1) • areaForm2) := by
      ext q v; simp
    rw [hid]; exact exactForms2_add hrem (exactForms2_smul ci (hex_all i))
  have hsum_ω : ω = (fun q => χ 0 q • ω q) + (fun q => χ 1 q • ω q) + (fun q => χ 2 q • ω q) := by
    funext q
    have h1 : χ 0 q + χ 1 q + χ 2 q = 1 := by
      dsimp only [χ]
      have hne : Sψ q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hSψ_pos q))
      rw [← add_div, ← add_div]; exact div_self hne
    ext v; simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    calc ω q v = (χ 0 q + χ 1 q + χ 2 q) * ω q v := by rw [h1, one_mul]
      _ = _ := by ring
  rw [hsum_ω]
  exact exactForms2_add (exactForms2_add (hpiece_exact 0) (hpiece_exact 1)) (hpiece_exact 2)

/-- `H^{k+3}_dR(ℝP²) = 0` for all `k : ℕ` by dimension. -/
lemma rp2_Hge3_subsingleton (k : ℕ) : Subsingleton (DeRhamCohomology 2 RP2 (k + 3)) :=
  subQuot_subsingleton fun ω _ =>
    ⟨0, isSmoothFormOn_zero _, by rw [rawForm_eq_zero_of_lt (by omega) ω, extDerivForm_zero]⟩

/-- Every smooth function `g : ℝP² → ℝ` has at least two distinct critical points. -/
lemma rp2_two_critical_points (g : RP2 → ℝ)
    (hg : ContMDiff (eucModel 2) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) g) :
    ¬ ({q : RP2 | IsCriticalPoint 2 g q}.encard ≤ 1) := by
  have hex : ∃ q₁ q₂ : RP2, q₁ ≠ q₂ ∧ IsCriticalPoint 2 g q₁ ∧ IsCriticalPoint 2 g q₂ := by
    by_cases hconst : ∀ q : RP2, g q = g rp2Base0
    · have hne01 : rp2Base0 ≠ rp2Base1 := fun h => by
        have h1 : (1 : ℝ) * 1 = 0 * 0 := congrFun (congrFun (congrArg rp2Ver h) 0) 0
        norm_num at h1
      have hall : ∀ q : RP2, IsCriticalPoint 2 g q := fun q => by
        have heq : g = fun _ => g rp2Base0 := funext hconst
        rw [IsCriticalPoint, heq, mfderiv_const]
      exact ⟨rp2Base0, rp2Base1, hne01, hall rp2Base0, hall rp2Base1⟩
    · push Not at hconst
      rcases hconst with ⟨q₀, hq₀⟩
      obtain ⟨qmin, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨rp2Base0, trivial⟩
        hg.continuous.continuousOn
      obtain ⟨qmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨rp2Base0, trivial⟩
        hg.continuous.continuousOn
      have hne : qmin ≠ qmax := fun heq => by
        have hminmax : g qmax = g qmin := heq ▸ rfl
        have hle1 : g q₀ ≤ g rp2Base0 :=
          le_trans (hmax (Set.mem_univ q₀)) (hminmax.le.trans (hmin (Set.mem_univ rp2Base0)))
        have hle2 : g rp2Base0 ≤ g q₀ :=
          le_trans (hmax (Set.mem_univ rp2Base0)) (hminmax.le.trans (hmin (Set.mem_univ q₀)))
        exact hq₀ (le_antisymm hle1 hle2)
      have hcrit_min : IsCriticalPoint 2 g qmin := by
        let e := chartAt (Euc 2) qmin
        have he : e ∈ atlas (Euc 2) RP2 := chart_mem_atlas (Euc 2) qmin
        have hqs : qmin ∈ e.source := mem_chart_source (Euc 2) qmin
        rw [isCriticalPoint_iff_chart hg he hqs]
        have hlmin : IsLocalMin (g ∘ e.symm) (e qmin) :=
          Filter.Eventually.of_forall fun y => by
            simpa [Function.comp_apply, e.left_inv hqs] using hmin (Set.mem_univ (e.symm y))
        exact hlmin.fderiv_eq_zero
      have hcrit_max : IsCriticalPoint 2 g qmax := by
        let e := chartAt (Euc 2) qmax
        have he : e ∈ atlas (Euc 2) RP2 := chart_mem_atlas (Euc 2) qmax
        have hqs : qmax ∈ e.source := mem_chart_source (Euc 2) qmax
        rw [isCriticalPoint_iff_chart hg he hqs]
        have hlmax : IsLocalMax (g ∘ e.symm) (e qmax) :=
          Filter.Eventually.of_forall fun y => by
            simpa [Function.comp_apply, e.left_inv hqs] using hmax (Set.mem_univ (e.symm y))
        exact hlmax.fderiv_eq_zero
      exact ⟨qmin, qmax, hne, hcrit_min, hcrit_max⟩
  rcases hex with ⟨q₁, q₂, hne, h₁, h₂⟩
  intro hle
  have h2le : (2 : ℕ∞) ≤ {q : RP2 | IsCriticalPoint 2 g q}.encard := by
    have hsub : ({q₁, q₂} : Set RP2) ⊆ {q : RP2 | IsCriticalPoint 2 g q} := by
      intro q hq; rcases hq with rfl | rfl; exacts [h₁, h₂]
    have hcard : ({q₁, q₂} : Set RP2).encard = 2 := Set.encard_pair hne
    rw [← hcard]; exact Set.encard_le_encard hsub
  exact absurd (le_trans h2le hle) (by norm_num)

lemma linearEquiv_of_subsingleton {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Subsingleton V] [Subsingleton W] :
    Nonempty (V ≃ₗ[ℝ] W) :=
  ⟨{ toFun := fun _ => 0
     invFun := fun _ => 0
     map_add' := fun _ _ => Subsingleton.elim _ _
     map_smul' := fun _ _ => Subsingleton.elim _ _
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _ }⟩

/-- Complete counterexample: `(M, f, a, b, N) = (S¹, -3x² + 2x, -2, 0, ℝP²)`. -/
theorem counterexample :
    ¬ (∀ (m n : ℕ)
        (M : Type) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
        [ChartedSpace (Euc m) M] [IsManifold (eucModel m) (⊤ : ℕ∞) M]
        (gM : RiemannianMetric m M) (f : M → ℝ),
        ContMDiff (eucModel m) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) f →
        IsPalaisSmale m gM f →
        ∀ a b : ℝ, a < b →
        (f ⁻¹' {a}).Nonempty →
        (∀ x ∈ f ⁻¹' {a}, ¬ IsCriticalPoint m f x) →
        ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
          [ChartedSpace (Euc n) N] [IsManifold (eucModel n) (⊤ : ℕ∞) N],
        (∀ k : ℕ, Nonempty (DeRhamCohomology n N k ≃ₗ[ℝ]
          RelDeRhamCohomology m M (sublevelSet f b) (sublevelSet f a) k)) →
        ∃ g : N → ℝ,
          ContMDiff (eucModel n) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) g ∧
          {y : N | IsCriticalPoint n g y}.encard ≤
            {x : M | x ∈ sublevelSet f b \ sublevelSet f a ∧
              IsCriticalPoint m f x}.encard) := by
  intro hmain
  have hiso : ∀ k : ℕ, Nonempty (DeRhamCohomology 2 RP2 k ≃ₗ[ℝ]
      RelDeRhamCohomology 1 S1 (sublevelSet fS1 0) (sublevelSet fS1 (-2)) k) := fun k => by
    rcases k with _ | _ | _ | j
    · exact ⟨rp2_H0_equiv.trans fS1_relH0_equiv.symm⟩
    · have _ := rp2_H1_subsingleton
      have _ := fS1_relHsucc_subsingleton 0
      exact linearEquiv_of_subsingleton
    · have _ := rp2_H2_subsingleton
      have _ := fS1_relHsucc_subsingleton 1
      exact linearEquiv_of_subsingleton
    · have _ := rp2_Hge3_subsingleton j
      have _ := fS1_relHsucc_subsingleton (j + 2)
      exact linearEquiv_of_subsingleton
  obtain ⟨g, hg_sm, hg_le⟩ := hmain 1 2 S1 gS1 fS1 fS1_smooth fS1_palaisSmale
    (-2) 0 (by norm_num) fS1_level_neg2_nonempty fS1_level_neg2_regular RP2 hiso
  rw [fS1_crit_in_strip, Set.encard_singleton] at hg_le
  exact rp2_two_critical_points g hg_sm hg_le

end MO258503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258503.main) :=
  MO258503.counterexample
