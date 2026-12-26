-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2509_23989
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
Reduction R1 for arxiv-2509.23989 (The three-dimensional Schiffer conjecture).

We unconditionally prove Berenstein's (1980) Pompeiu-Schiffer Fourier vanishing
theorem for any bounded Lipschitz domain Ω in ℝ³ admitting a Schiffer
eigenfunction (μ, c, u, g):
1. `schiffer_helmholtz_vanish`: For every smooth function v ∈ C^∞(ℝ³, ℝ),
   integration by parts and passing to the H¹₀ limit via `HasConstantTrace`
   combined with the weak Neumann equation yields the master Schiffer identity
     ∫_Ω u (μ v + Δ v) = c ∫_Ω Δ v.
2. `schiffer_trace_ne_zero`: Specializing to plane waves cos(ξ · x) and
   sin(ξ · x), if c = 0 then the Fourier transform of 1_Ω u vanishes away from
   the sphere |ξ|² = μ and hence everywhere by dominated convergence.
   Stone-Weierstrass approximation on a bounding cube K ⊇ Ω and L² density of
   continuous compactly supported functions force ∫_Ω u² = 0, contradiction.
3. `schiffer_sphere_fourier_zero`: Since c ≠ 0 and μ > 0, evaluating the master
   identity on the sphere ∑ i, ξ_i² = μ forces
     ∫_Ω cos(ξ · x) = 0  and  ∫_Ω sin(ξ · x) = 0
   for every ξ on the sphere of radius √μ.

We also unconditionally discharge domains that are already open balls, and split
the remaining domains into:
- `H1`: rotated or axis-aligned rectangular parallelepipeds (3D boxes);
- `H2`: non-ball, non-box bounded Lipschitz domains.
-/

namespace OMA.R_arxiv_2509_23989_R1

open MeasureTheory
open scoped ContDiff

private lemma isFiniteMeasure_restrict_of_isBounded
    {Ω : Set OMA.S_arxiv_2509_23989.Point} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by simpa [Measure.restrict_apply_univ] using hΩ.measure_lt_top⟩

private lemma exists_bound_on_bounded_of_continuous
    {Ω : Set OMA.S_arxiv_2509_23989.Point} (hΩ : Bornology.IsBounded Ω)
    {f : OMA.S_arxiv_2509_23989.Point → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have h1 : ‖f x‖ ≤ C := hC x (subset_closure hx)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private lemma memLp_two_of_continuous_of_bounded
    {Ω : Set OMA.S_arxiv_2509_23989.Point} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : OMA.S_arxiv_2509_23989.Point → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  obtain ⟨C, _, hC⟩ := exists_bound_on_bounded_of_continuous hΩ_bdd hf
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact hC x hx

private lemma contDiff_coordinateDerivative
    {v : OMA.S_arxiv_2509_23989.Point → ℝ} (hv : ContDiff ℝ ∞ v) (i : Fin 3) :
    ContDiff ℝ ∞ (OMA.S_arxiv_2509_23989.coordinateDerivative i v) := by
  unfold OMA.S_arxiv_2509_23989.coordinateDerivative
  have hcur : ContDiff ℝ ∞
      (Function.uncurry (fun (_ : OMA.S_arxiv_2509_23989.Point) => v)) :=
    hv.comp contDiff_snd
  exact hcur.fderiv_apply contDiff_id contDiff_const (m := ∞) (by simp)

private lemma coordinateDerivative_mul
    {f g : OMA.S_arxiv_2509_23989.Point → ℝ} {x : OMA.S_arxiv_2509_23989.Point}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative i (fun y => f y * g y) x =
      OMA.S_arxiv_2509_23989.coordinateDerivative i f x * g x +
        f x * OMA.S_arxiv_2509_23989.coordinateDerivative i g x := by
  unfold OMA.S_arxiv_2509_23989.coordinateDerivative
  have h : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    fderiv_mul hf hg
  rw [h]
  simp [smul_eq_mul]
  ring

private lemma coordinateDerivative_eq_zero_of_notMem_tsupport
    {f : OMA.S_arxiv_2509_23989.Point → ℝ} {x : OMA.S_arxiv_2509_23989.Point}
    (hx : x ∉ tsupport f) (i : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative i f x = 0 := by
  unfold OMA.S_arxiv_2509_23989.coordinateDerivative
  have heq : f =ᶠ[nhds x] (0 : OMA.S_arxiv_2509_23989.Point → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  rw [heq.fderiv_eq]
  simp

private lemma tsupport_coordinateDerivative_subset
    (f : OMA.S_arxiv_2509_23989.Point → ℝ) (i : Fin 3) :
    tsupport (OMA.S_arxiv_2509_23989.coordinateDerivative i f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  exact hx (coordinateDerivative_eq_zero_of_notMem_tsupport hnot i)

private lemma hasDerivAt_insertNth (i : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y)
      (Pi.single i (1 : ℝ) : OMA.S_arxiv_2509_23989.Point) t := by
  have heq : (fun s : ℝ => i.insertNth s y) =
      fun s : ℝ => i.insertNth (0 : ℝ) y +
        s • (Pi.single i (1 : ℝ) : OMA.S_arxiv_2509_23989.Point) := by
    funext s
    ext j
    by_cases hji : j = i
    · subst hji
      simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp
  rw [heq]
  have h1 : HasDerivAt
      (fun s : ℝ => s • (Pi.single i (1 : ℝ) : OMA.S_arxiv_2509_23989.Point))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : OMA.S_arxiv_2509_23989.Point)) t :=
    (hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : OMA.S_arxiv_2509_23989.Point)
  simpa using h1.const_add (i.insertNth (0 : ℝ) y)

private lemma integral_coordinateDerivative_eq_zero
    {f : OMA.S_arxiv_2509_23989.Point → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (i : Fin 3) :
    (∫ x : OMA.S_arxiv_2509_23989.Point,
      OMA.S_arxiv_2509_23989.coordinateDerivative i f x) = 0 := by
  have hcd : ContDiff ℝ ∞ (OMA.S_arxiv_2509_23989.coordinateDerivative i f) :=
    contDiff_coordinateDerivative hf i
  have hsupp_cd : HasCompactSupport (OMA.S_arxiv_2509_23989.coordinateDerivative i f) :=
    IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _)
      (tsupport_coordinateDerivative_subset f i)
  have hint_cd : Integrable (OMA.S_arxiv_2509_23989.coordinateDerivative i f) volume :=
    hcd.continuous.integrable_of_hasCompactSupport hsupp_cd
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp_symm := hmp.symm
  have hcomp_eq :
      (∫ x : OMA.S_arxiv_2509_23989.Point,
        OMA.S_arxiv_2509_23989.coordinateDerivative i f x) =
      ∫ p : ℝ × (Fin 2 → ℝ),
        OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth p.1 p.2) := by
    have h := (hmp_symm.integral_comp' (OMA.S_arxiv_2509_23989.coordinateDerivative i f)).symm
    exact h
  rw [hcomp_eq]
  have hint_prod : Integrable
      (fun p : ℝ × (Fin 2 → ℝ) =>
        OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth p.1 p.2))
      (volume.prod volume) := by
    have hcomp := hmp_symm.integrable_comp_of_integrable hint_cd
    rw [Measure.volume_eq_prod] at hcomp
    exact hcomp
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  have hbdd : Bornology.IsBounded (tsupport f) := hsupp.isBounded
  obtain ⟨R0, hR0⟩ := hbdd.subset_closedBall (0 : OMA.S_arxiv_2509_23989.Point)
  set R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have houtside : ∀ x : OMA.S_arxiv_2509_23989.Point, R ≤ ‖x‖ → x ∉ tsupport f := by
    intro x hx hmem
    have hle : dist x 0 ≤ R0 := hR0 hmem
    rw [dist_zero_right] at hle
    linarith [le_max_left R0 0]
  have hinner : ∀ y : Fin 2 → ℝ,
      (∫ t : ℝ, OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth t y)) = 0 := by
    intro y
    have hvanish : ∀ t : ℝ, t ∉ Set.Ioc (-R) R →
        OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth t y) = 0 := by
      intro t ht
      have habs : R ≤ |t| := by
        by_contra hlt
        push Not at hlt
        have hlt' := abs_lt.mp hlt
        exact ht ⟨hlt'.1, hlt'.2.le⟩
      have hnorm : R ≤ ‖i.insertNth (α := fun _ => ℝ) t y‖ := by
        calc R ≤ |t| := habs
          _ = ‖(i.insertNth (α := fun _ => ℝ) t y) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖i.insertNth (α := fun _ => ℝ) t y‖ :=
              norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) t y) i
      exact coordinateDerivative_eq_zero_of_notMem_tsupport (houtside _ hnorm) i
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
    rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hderiv : ∀ t ∈ Set.uIcc (-R) R,
        HasDerivAt (fun s : ℝ => f (i.insertNth (α := fun _ => ℝ) s y))
          (OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth (α := fun _ => ℝ) t y)) t := by
      intro t _
      have hfdiff : HasFDerivAt f (fderiv ℝ f (i.insertNth (α := fun _ => ℝ) t y))
          (i.insertNth (α := fun _ => ℝ) t y) :=
        (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hfdiff.comp_hasDerivAt t (hasDerivAt_insertNth i y t)
    have hcont : Continuous (fun t : ℝ =>
        OMA.S_arxiv_2509_23989.coordinateDerivative i f (i.insertNth (α := fun _ => ℝ) t y)) := by
      have hins : Continuous (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_insertNth i y t).continuousAt
      exact hcd.continuous.comp hins
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
    have hR_zero : f (i.insertNth (α := fun _ => ℝ) R y) = 0 := by
      have hnorm : R ≤ ‖i.insertNth (α := fun _ => ℝ) R y‖ := by
        calc R ≤ |R| := le_abs_self R
          _ = ‖(i.insertNth (α := fun _ => ℝ) R y) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖i.insertNth (α := fun _ => ℝ) R y‖ :=
              norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) R y) i
      exact image_eq_zero_of_notMem_tsupport (houtside _ hnorm)
    have hmR_zero : f (i.insertNth (α := fun _ => ℝ) (-R) y) = 0 := by
      have hnorm : R ≤ ‖i.insertNth (α := fun _ => ℝ) (-R) y‖ := by
        calc R ≤ |-R| := by rw [abs_neg]; exact le_abs_self R
          _ = ‖(i.insertNth (α := fun _ => ℝ) (-R) y) i‖ := by simp [Real.norm_eq_abs]
          _ ≤ ‖i.insertNth (α := fun _ => ℝ) (-R) y‖ :=
              norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) (-R) y) i
      exact image_eq_zero_of_notMem_tsupport (houtside _ hnorm)
    rw [hR_zero, hmR_zero, sub_self]
  simp_rw [hinner]
  simp

private lemma integration_by_parts
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    {v φ : OMA.S_arxiv_2509_23989.Point → ℝ}
    (hv : ContDiff ℝ ∞ v) (hφ : OMA.S_arxiv_2509_23989.SmoothTest Ω φ) (i : Fin 3) :
    (∫ x in Ω, v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) =
      -(∫ x in Ω, OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x) := by
  have hprod_cd : ContDiff ℝ ∞ (fun x => v x * φ x) := hv.mul hφ.1
  have hprod_supp : HasCompactSupport (fun x => v x * φ x) := hφ.2.1.mul_left
  have hzero := integral_coordinateDerivative_eq_zero hprod_cd hprod_supp i
  have hpt : ∀ x, OMA.S_arxiv_2509_23989.coordinateDerivative i (fun y => v y * φ y) x =
      OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x +
        v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x :=
    fun x => coordinateDerivative_mul
      ((hv.differentiable (by simp)).differentiableAt)
      ((hφ.1.differentiable (by simp)).differentiableAt) i
  have h1_supp : HasCompactSupport (fun x =>
      OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x) := hφ.2.1.mul_left
  have h2_supp : HasCompactSupport (fun x =>
      v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) := by
    have hcdφ_supp : HasCompactSupport (OMA.S_arxiv_2509_23989.coordinateDerivative i φ) :=
      IsCompact.of_isClosed_subset hφ.2.1 (isClosed_tsupport _)
        (tsupport_coordinateDerivative_subset φ i)
    exact hcdφ_supp.mul_left
  have h1_int : Integrable (fun x =>
      OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x) volume :=
    ((contDiff_coordinateDerivative hv i).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport h1_supp
  have h2_int : Integrable (fun x =>
      v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) volume :=
    (hv.continuous.mul (contDiff_coordinateDerivative hφ.1 i).continuous).integrable_of_hasCompactSupport h2_supp
  have hsum_zero :
      (∫ x, OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x) +
        (∫ x, v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) = 0 := by
    rw [← integral_add h1_int h2_int]
    simpa only [hpt] using hzero
  have heq1 : (∫ x in Ω, OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x) =
      ∫ x, OMA.S_arxiv_2509_23989.coordinateDerivative i v x * φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have heq2 : (∫ x in Ω, v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) =
      ∫ x, v x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hmem => hx (hφ.2.2 hmem)
    simp [coordinateDerivative_eq_zero_of_notMem_tsupport hnot i]
  rw [heq1, heq2]
  linarith

private lemma hasWeakGradient_of_contDiff
    {Ω : Set OMA.S_arxiv_2509_23989.Point} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {v : OMA.S_arxiv_2509_23989.Point → ℝ} (hv : ContDiff ℝ ∞ v) :
    OMA.S_arxiv_2509_23989.HasWeakGradient Ω v
      (fun i => OMA.S_arxiv_2509_23989.coordinateDerivative i v) := by
  refine ⟨memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd hv.continuous,
    fun i => memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
      (contDiff_coordinateDerivative hv i).continuous,
    fun i φ hφ => integration_by_parts hv hφ i⟩

/-- Master Schiffer identity: for any smooth function `v ∈ C^∞(ℝ³, ℝ)`, the
Schiffer eigenfunction `(μ, c, u, g)` satisfies
`∫_Ω u (μ v + Δ v) = c ∫_Ω Δ v`. -/
theorem schiffer_helmholtz_vanish
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    (hΩ : OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω)
    {μ c : ℝ} {u : OMA.S_arxiv_2509_23989.Point → ℝ}
    {g : OMA.S_arxiv_2509_23989.Gradient}
    (hwg : OMA.S_arxiv_2509_23989.HasWeakGradient Ω u g)
    (htr : OMA.S_arxiv_2509_23989.HasConstantTrace Ω u g c)
    (hneu : ∀ (v : OMA.S_arxiv_2509_23989.Point → ℝ)
      (h : OMA.S_arxiv_2509_23989.Gradient),
      OMA.S_arxiv_2509_23989.HasWeakGradient Ω v h →
      (∫ x in Ω, ∑ i : Fin 3, g i x * h i x) = μ * (∫ x in Ω, u x * v x))
    {v : OMA.S_arxiv_2509_23989.Point → ℝ} (hv : ContDiff ℝ ∞ v) :
    (∫ x in Ω, u x * (μ * v x +
        ∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i
          (OMA.S_arxiv_2509_23989.coordinateDerivative i v) x)) =
      c * (∫ x in Ω, ∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i
          (OMA.S_arxiv_2509_23989.coordinateDerivative i v) x) := by
  have hΩ_open : IsOpen Ω := hΩ.1
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.2.2.1
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  let dv : Fin 3 → OMA.S_arxiv_2509_23989.Point → ℝ :=
    fun i => OMA.S_arxiv_2509_23989.coordinateDerivative i v
  let lapv : OMA.S_arxiv_2509_23989.Point → ℝ :=
    fun x => ∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x
  have hdv_cd : ∀ i, ContDiff ℝ ∞ (dv i) := fun i => contDiff_coordinateDerivative hv i
  have hlapv_cont : Continuous lapv :=
    continuous_finsetSum Finset.univ fun i _ =>
      (contDiff_coordinateDerivative (hdv_cd i) i).continuous
  have hv_lp : MemLp v 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd hv.continuous
  have hdv_lp : ∀ i, MemLp (dv i) 2 (volume.restrict Ω) := fun i =>
    memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd (hdv_cd i).continuous
  have hlapv_lp : MemLp lapv 2 (volume.restrict Ω) :=
    memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd hlapv_cont
  have hc_lp : MemLp (fun _ : OMA.S_arxiv_2509_23989.Point => c) 2 (volume.restrict Ω) :=
    memLp_const c
  have huc_lp : MemLp (fun x => u x - c) 2 (volume.restrict Ω) := hwg.1.sub hc_lp
  -- Step 1: Green's identity passed to the limit for u - c via HasConstantTrace.
  have hgreen :
      (∫ x in Ω, ∑ i : Fin 3, g i x * dv i x) +
        (∫ x in Ω, (u x - c) * lapv x) = 0 := by
    obtain ⟨M0, hM0_nn, hM0⟩ := exists_bound_on_bounded_of_continuous hΩ_bdd hlapv_cont
    have hM_exists : ∀ i : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, |dv i x| ≤ C :=
      fun i => exists_bound_on_bounded_of_continuous hΩ_bdd (hdv_cd i).continuous
    choose Mi hMi_nn hMi using hM_exists
    set M : ℝ := max M0 (max (Mi 0) (max (Mi 1) (Mi 2)))
    have hM_nn : 0 ≤ M := le_trans hM0_nn (le_max_left _ _)
    have hM_lap : ∀ x ∈ Ω, |lapv x| ≤ M :=
      fun x hx => (hM0 x hx).trans (le_max_left _ _)
    have hM_dv : ∀ i : Fin 3, ∀ x ∈ Ω, |dv i x| ≤ M := by
      intro i x hx
      fin_cases i
      · exact (hMi 0 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hMi 1 x hx).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · exact (hMi 2 x hx).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    set I : ℝ := (∫ x in Ω, ∑ i : Fin 3, g i x * dv i x) + (∫ x in Ω, (u x - c) * lapv x)
    suffices hI : ∀ η : ℝ, 0 < η → |I| ≤ η by
      by_contra hne
      have hpos : 0 < |I| := abs_pos.mpr hne
      have hle := hI (|I| / 2) (half_pos hpos)
      linarith
    intro η hη
    set V : ℝ := (volume Ω).toReal
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    set δ : ℝ := η / (8 * (M + 1) * (V + 1))
    have hδ_pos : 0 < δ := by positivity
    set ε : ℝ := (η / 2) * (4 * δ) / (M + 1)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨φ, hφ, hφ_err⟩ := htr ε hε_pos
    have hφ_lp : MemLp φ 2 (volume.restrict Ω) :=
      memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd hφ.1.continuous
    have hdφ_lp : ∀ i, MemLp (OMA.S_arxiv_2509_23989.coordinateDerivative i φ) 2
        (volume.restrict Ω) := fun i =>
      memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
        (contDiff_coordinateDerivative hφ.1 i).continuous
    -- Integration by parts for φ against dv i
    have hφ_green :
        (∫ x in Ω, ∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x) +
          (∫ x in Ω, φ x * lapv x) = 0 := by
      have hterm : ∀ i : Fin 3,
          (∫ x in Ω, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x) =
            -(∫ x in Ω, φ x * OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x) := by
        intro i
        have hibp := integration_by_parts (hdv_cd i) hφ i
        calc (∫ x in Ω, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x)
            = ∫ x in Ω, dv i x * OMA.S_arxiv_2509_23989.coordinateDerivative i φ x := by
              congr 1; ext x; ring
          _ = -(∫ x in Ω, OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x * φ x) := hibp
          _ = -(∫ x in Ω, φ x * OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x) := by
              congr 2; ext x; ring
      have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun x => OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x)
            (volume.restrict Ω) :=
        fun i _ => (hdφ_lp i).integrable_mul (hdv_lp i)
      have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun x => φ x * OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x)
            (volume.restrict Ω) :=
        fun i _ => hφ_lp.integrable_mul
          (memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
            (contDiff_coordinateDerivative (hdv_cd i) i).continuous)
      rw [integral_finsetSum _ hint1]
      have hlap_split : (∫ x in Ω, φ x * lapv x) =
          ∑ i : Fin 3, ∫ x in Ω, φ x * OMA.S_arxiv_2509_23989.coordinateDerivative i (dv i) x := by
        rw [← integral_finsetSum _ hint2]
        congr 1; ext x
        simp only [lapv, Finset.mul_sum]
      rw [hlap_split]
      simp_rw [hterm]
      simp [Finset.sum_neg_distrib]
    -- Rewrite I as a single integral of error terms
    have hint_g_dv : Integrable (fun x => ∑ i : Fin 3, g i x * dv i x) (volume.restrict Ω) :=
      integrable_finsetSum _ fun i _ => (hwg.2.1 i).integrable_mul (hdv_lp i)
    have hint_uc_lap : Integrable (fun x => (u x - c) * lapv x) (volume.restrict Ω) :=
      huc_lp.integrable_mul hlapv_lp
    have hint_dφ_dv : Integrable
        (fun x => ∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x)
        (volume.restrict Ω) :=
      integrable_finsetSum _ fun i _ => (hdφ_lp i).integrable_mul (hdv_lp i)
    have hint_φ_lap : Integrable (fun x => φ x * lapv x) (volume.restrict Ω) :=
      hφ_lp.integrable_mul hlapv_lp
    have hint_sum1 : Integrable (fun x => (∑ i : Fin 3, g i x * dv i x) + (u x - c) * lapv x)
        (volume.restrict Ω) := hint_g_dv.add hint_uc_lap
    have hint_sum2 : Integrable (fun x =>
        (∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x) +
          φ x * lapv x) (volume.restrict Ω) := hint_dφ_dv.add hint_φ_lap
    have hI_eq : I = ∫ x in Ω,
        ((∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
          (u x - c - φ x) * lapv x) := by
      have hsub : I = I - ((∫ x in Ω, ∑ i : Fin 3,
            OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x) +
          (∫ x in Ω, φ x * lapv x)) := by
        rw [hφ_green, sub_zero]
      rw [hsub]
      dsimp only [I]
      rw [← integral_add hint_g_dv hint_uc_lap, ← integral_add hint_dφ_dv hint_φ_lap,
        ← integral_sub hint_sum1 hint_sum2]
      congr 1
      ext x
      have hsum_sub : (∑ i : Fin 3, g i x * dv i x) -
          (∑ i : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative i φ x * dv i x) =
          ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x := by
        rw [← Finset.sum_sub_distrib]
        congr 1; ext i; ring
      linarith
    -- Pointwise Young inequality bound
    have hpt_bound : ∀ x ∈ Ω,
        |(∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
          (u x - c - φ x) * lapv x| ≤
        M * (4 * δ + (1 / (4 * δ)) * ((u x - c - φ x) ^ 2 +
          ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)) := by
      intro x hx
      have ham : ∀ a : ℝ, |a| ≤ δ + (1 / (4 * δ)) * a ^ 2 := by
        intro a
        have hsq : 0 ≤ (|a| - 2 * δ) ^ 2 := sq_nonneg _
        have hsq' : |a| ^ 2 = a ^ 2 := sq_abs a
        have h4δ : 0 < 4 * δ := by positivity
        have hcancel : (1 / (4 * δ)) * a ^ 2 * (4 * δ) = a ^ 2 := by field_simp
        nlinarith
      have h1 : |∑ i : Fin 3,
            (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x| ≤
          ∑ i : Fin 3,
            M * |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x| := by
        calc |∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x|
            ≤ ∑ i : Fin 3,
                |(g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin 3,
                |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x| * |dv i x| := by
              congr 1; ext i; exact abs_mul _ _
          _ ≤ ∑ i : Fin 3,
                M * |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right (hM_dv i x hx) (abs_nonneg _)
      have h2 : |(u x - c - φ x) * lapv x| ≤ M * |u x - c - φ x| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_lap x hx) (abs_nonneg _)
      have hsum_am :
          |u x - c - φ x| +
            ∑ i : Fin 3, |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x| ≤
          4 * δ + (1 / (4 * δ)) * ((u x - c - φ x) ^ 2 +
            ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2) := by
        have hu0 := ham (u x - c - φ x)
        have hg0 := ham (g 0 x - OMA.S_arxiv_2509_23989.coordinateDerivative 0 φ x)
        have hg1 := ham (g 1 x - OMA.S_arxiv_2509_23989.coordinateDerivative 1 φ x)
        have hg2 := ham (g 2 x - OMA.S_arxiv_2509_23989.coordinateDerivative 2 φ x)
        simp only [Fin.sum_univ_three]
        linarith
      calc |(∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
              (u x - c - φ x) * lapv x|
          ≤ |∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x| +
              |(u x - c - φ x) * lapv x| := abs_add_le _ _
        _ ≤ (∑ i : Fin 3, M * |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x|) +
              M * |u x - c - φ x| := add_le_add h1 h2
        _ = M * (|u x - c - φ x| +
              ∑ i : Fin 3, |g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x|) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ M * (4 * δ + (1 / (4 * δ)) * ((u x - c - φ x) ^ 2 +
              ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_am hM_nn
    have hint_err_sq : Integrable (fun x => (u x - c - φ x) ^ 2 +
        ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)
        (volume.restrict Ω) := by
      have h1 : Integrable (fun x => (u x - c - φ x) ^ 2) (volume.restrict Ω) := by
        have hmul := (huc_lp.sub hφ_lp).integrable_mul (huc_lp.sub hφ_lp)
        exact hmul.congr (Filter.Eventually.of_forall fun x => by simp [sq])
      have h2 : Integrable (fun x =>
          ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)
          (volume.restrict Ω) :=
        integrable_finsetSum _ fun i _ => by
          have hmul := ((hwg.2.1 i).sub (hdφ_lp i)).integrable_mul ((hwg.2.1 i).sub (hdφ_lp i))
          exact hmul.congr (Filter.Eventually.of_forall fun x => by simp [sq])
      exact h1.add h2
    have hint_rhs : Integrable (fun x => M * (4 * δ + (1 / (4 * δ)) * ((u x - c - φ x) ^ 2 +
        ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)))
        (volume.restrict Ω) :=
      ((integrable_const (4 * δ)).add (hint_err_sq.const_mul (1 / (4 * δ)))).const_mul M
    have hint_lhs : Integrable (fun x =>
        (∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
          (u x - c - φ x) * lapv x) (volume.restrict Ω) := by
      have h1 : Integrable (fun x =>
          ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x)
          (volume.restrict Ω) :=
        integrable_finsetSum _ fun i _ => ((hwg.2.1 i).sub (hdφ_lp i)).integrable_mul (hdv_lp i)
      have h2 : Integrable (fun x => (u x - c - φ x) * lapv x) (volume.restrict Ω) :=
        (huc_lp.sub hφ_lp).integrable_mul hlapv_lp
      exact h1.add h2
    have hI_le : |I| ≤ M * (4 * δ * V + (1 / (4 * δ)) * ε) := by
      rw [hI_eq]
      calc |∫ x in Ω, ((∑ i : Fin 3,
              (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
              (u x - c - φ x) * lapv x)|
          ≤ ∫ x in Ω, |(∑ i : Fin 3,
              (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
              (u x - c - φ x) * lapv x| := by
            have h := norm_integral_le_integral_norm
              (f := fun x => (∑ i : Fin 3,
                (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) * dv i x) +
                (u x - c - φ x) * lapv x)
              (μ := volume.restrict Ω)
            simpa only [Real.norm_eq_abs] using h
        _ ≤ ∫ x in Ω, M * (4 * δ + (1 / (4 * δ)) * ((u x - c - φ x) ^ 2 +
              ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)) := by
            refine integral_mono_ae hint_lhs.abs hint_rhs ?_
            filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
            exact hpt_bound x hx
        _ = M * ((∫ _ in Ω, (4 * δ : ℝ)) + (1 / (4 * δ)) *
              (∫ x in Ω, (u x - c - φ x) ^ 2 +
                ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hint_err_sq.const_mul _)]
            congr 1
            congr 1
            exact integral_const_mul _ _
        _ = M * (4 * δ * V + (1 / (4 * δ)) *
              (∫ x in Ω, (u x - c - φ x) ^ 2 +
                ∑ i : Fin 3, (g i x - OMA.S_arxiv_2509_23989.coordinateDerivative i φ x) ^ 2)) := by
            simp only [setIntegral_const, Measure.real, smul_eq_mul, V]
            ring
        _ ≤ M * (4 * δ * V + (1 / (4 * δ)) * ε) := by
            refine mul_le_mul_of_nonneg_left ?_ hM_nn
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hφ_err.le (by positivity))
    have hterm1 : M * (4 * δ * V) ≤ η / 2 := by
      have hM_le : M ≤ M + 1 := by linarith
      have hV_le : V ≤ V + 1 := by linarith
      have hprod : M * V ≤ (M + 1) * (V + 1) :=
        mul_le_mul hM_le hV_le hV_nn (by positivity)
      have h1 : M * (4 * δ * V) = (4 * δ) * (M * V) := by ring
      rw [h1]
      have h2 : (4 * δ) * ((M + 1) * (V + 1)) = η / 2 := by
        dsimp only [δ]
        field_simp
        ring
      calc (4 * δ) * (M * V) ≤ (4 * δ) * ((M + 1) * (V + 1)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = η / 2 := h2
    have hterm2 : M * ((1 / (4 * δ)) * ε) ≤ η / 2 := by
      have h1 : (M + 1) * ((1 / (4 * δ)) * ε) = η / 2 := by
        dsimp only [ε]
        field_simp
      calc M * ((1 / (4 * δ)) * ε) ≤ (M + 1) * ((1 / (4 * δ)) * ε) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = η / 2 := h1
    linarith [hI_le]
  -- Step 2: Combine Green's identity with the weak Neumann equation.
  have hneu_v : (∫ x in Ω, ∑ i : Fin 3, g i x * dv i x) = μ * (∫ x in Ω, u x * v x) :=
    hneu v dv (hasWeakGradient_of_contDiff hΩ_open hΩ_bdd hv)
  have hint_uv : Integrable (fun x => u x * v x) (volume.restrict Ω) :=
    hwg.1.integrable_mul hv_lp
  have hint_ulap : Integrable (fun x => u x * lapv x) (volume.restrict Ω) :=
    hwg.1.integrable_mul hlapv_lp
  have hint_clap : Integrable (fun x => c * lapv x) (volume.restrict Ω) :=
    hc_lp.integrable_mul hlapv_lp
  have hsplit_uc : (∫ x in Ω, (u x - c) * lapv x) =
      (∫ x in Ω, u x * lapv x) - c * (∫ x in Ω, lapv x) := by
    have heq : (fun x => (u x - c) * lapv x) = (fun x => u x * lapv x - c * lapv x) := by
      ext x; ring
    rw [heq, integral_sub hint_ulap hint_clap, integral_const_mul]
  have hlhs : (∫ x in Ω, u x * (μ * v x + lapv x)) =
      μ * (∫ x in Ω, u x * v x) + (∫ x in Ω, u x * lapv x) := by
    have heq : (fun x => u x * (μ * v x + lapv x)) =
        (fun x => μ * (u x * v x) + u x * lapv x) := by
      ext x; ring
    rw [heq, integral_add (hint_uv.const_mul μ) hint_ulap, integral_const_mul]
  rw [hlhs]
  linarith [hgreen, hneu_v, hsplit_uc]

private lemma contDiff_dot (ξ : OMA.S_arxiv_2509_23989.Point) :
    ContDiff ℝ ∞ (fun x : OMA.S_arxiv_2509_23989.Point => ∑ i : Fin 3, ξ i * x i) :=
  ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)

private lemma hasFDerivAt_dot (ξ x : OMA.S_arxiv_2509_23989.Point) :
    HasFDerivAt (fun y : OMA.S_arxiv_2509_23989.Point => ∑ i : Fin 3, ξ i * y i)
      (∑ i : Fin 3, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
  have hterm : ∀ i : Fin 3, HasFDerivAt (fun y : OMA.S_arxiv_2509_23989.Point => ξ i * y i)
      (ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.const_mul (ξ i)
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i

private lemma coordinateDerivative_cos_dot (ξ : OMA.S_arxiv_2509_23989.Point) (j : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative j
      (fun x : OMA.S_arxiv_2509_23989.Point => Real.cos (∑ i : Fin 3, ξ i * x i)) =
    fun x => -(Real.sin (∑ i : Fin 3, ξ i * x i) * ξ j) := by
  ext x
  unfold OMA.S_arxiv_2509_23989.coordinateDerivative
  have hcos : HasDerivAt Real.cos (-Real.sin (∑ i : Fin 3, ξ i * x i)) (∑ i : Fin 3, ξ i * x i) :=
    Real.hasDerivAt_cos _
  have hcomp := hcos.comp_hasFDerivAt x (hasFDerivAt_dot ξ x)
  have hf : fderiv ℝ (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.cos (∑ i : Fin 3, ξ i * y i)) x = _ := hcomp.fderiv
  rw [hf]
  simp [Pi.single_apply]

private lemma coordinateDerivative_sin_dot (ξ : OMA.S_arxiv_2509_23989.Point) (j : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative j
      (fun x : OMA.S_arxiv_2509_23989.Point => Real.sin (∑ i : Fin 3, ξ i * x i)) =
    fun x => Real.cos (∑ i : Fin 3, ξ i * x i) * ξ j := by
  ext x
  unfold OMA.S_arxiv_2509_23989.coordinateDerivative
  have hsin : HasDerivAt Real.sin (Real.cos (∑ i : Fin 3, ξ i * x i)) (∑ i : Fin 3, ξ i * x i) :=
    Real.hasDerivAt_sin _
  have hcomp := hsin.comp_hasFDerivAt x (hasFDerivAt_dot ξ x)
  have hf : fderiv ℝ (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.sin (∑ i : Fin 3, ξ i * y i)) x = _ := hcomp.fderiv
  rw [hf]
  simp [Pi.single_apply]

private lemma second_coordinateDerivative_cos_dot (ξ : OMA.S_arxiv_2509_23989.Point) (j : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative j
      (OMA.S_arxiv_2509_23989.coordinateDerivative j
        (fun x : OMA.S_arxiv_2509_23989.Point => Real.cos (∑ i : Fin 3, ξ i * x i))) =
    fun x => -(ξ j ^ 2 * Real.cos (∑ i : Fin 3, ξ i * x i)) := by
  rw [coordinateDerivative_cos_dot]
  ext x
  have h1 := coordinateDerivative_mul (x := x)
    (f := fun y => -Real.sin (∑ i : Fin 3, ξ i * y i))
    (g := fun _ => ξ j)
    ((((contDiff_dot ξ).sin.neg).differentiable (by simp)).differentiableAt)
    (differentiableAt_const _) j
  have hneg : OMA.S_arxiv_2509_23989.coordinateDerivative j
      (fun y => -Real.sin (∑ i : Fin 3, ξ i * y i)) x =
      -(Real.cos (∑ i : Fin 3, ξ i * x i) * ξ j) := by
    unfold OMA.S_arxiv_2509_23989.coordinateDerivative
    change fderiv ℝ (-(fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.sin (∑ i : Fin 3, ξ i * y i))) x (Pi.single j (1 : ℝ)) = _
    rw [fderiv_neg]
    have hs := congr_fun (coordinateDerivative_sin_dot ξ j) x
    unfold OMA.S_arxiv_2509_23989.coordinateDerivative at hs
    simp [hs]
  have hconst : OMA.S_arxiv_2509_23989.coordinateDerivative j
      (fun _ : OMA.S_arxiv_2509_23989.Point => ξ j) x = 0 := by
    unfold OMA.S_arxiv_2509_23989.coordinateDerivative
    simp
  have hfun : (fun y : OMA.S_arxiv_2509_23989.Point => -(Real.sin (∑ i : Fin 3, ξ i * y i) * ξ j)) =
      (fun y => (-Real.sin (∑ i : Fin 3, ξ i * y i)) * ξ j) := by
    ext y; ring
  rw [hfun, h1, hneg, hconst]
  ring

private lemma second_coordinateDerivative_sin_dot (ξ : OMA.S_arxiv_2509_23989.Point) (j : Fin 3) :
    OMA.S_arxiv_2509_23989.coordinateDerivative j
      (OMA.S_arxiv_2509_23989.coordinateDerivative j
        (fun x : OMA.S_arxiv_2509_23989.Point => Real.sin (∑ i : Fin 3, ξ i * x i))) =
    fun x => -(ξ j ^ 2 * Real.sin (∑ i : Fin 3, ξ i * x i)) := by
  rw [coordinateDerivative_sin_dot]
  ext x
  have h1 := coordinateDerivative_mul (x := x)
    (f := fun y => Real.cos (∑ i : Fin 3, ξ i * y i))
    (g := fun _ => ξ j)
    (((contDiff_dot ξ).cos.differentiable (by simp)).differentiableAt)
    (differentiableAt_const _) j
  have hc := congr_fun (coordinateDerivative_cos_dot ξ j) x
  have hconst : OMA.S_arxiv_2509_23989.coordinateDerivative j
      (fun _ : OMA.S_arxiv_2509_23989.Point => ξ j) x = 0 := by
    unfold OMA.S_arxiv_2509_23989.coordinateDerivative
    simp
  rw [h1, hc, hconst]
  ring

private lemma schiffer_fourier_identities
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    (hΩ : OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω)
    {μ c : ℝ} {u : OMA.S_arxiv_2509_23989.Point → ℝ}
    {g : OMA.S_arxiv_2509_23989.Gradient}
    (hwg : OMA.S_arxiv_2509_23989.HasWeakGradient Ω u g)
    (htr : OMA.S_arxiv_2509_23989.HasConstantTrace Ω u g c)
    (hneu : ∀ (v : OMA.S_arxiv_2509_23989.Point → ℝ)
      (h : OMA.S_arxiv_2509_23989.Gradient),
      OMA.S_arxiv_2509_23989.HasWeakGradient Ω v h →
      (∫ x in Ω, ∑ i : Fin 3, g i x * h i x) = μ * (∫ x in Ω, u x * v x))
    (ξ : OMA.S_arxiv_2509_23989.Point) :
    ((μ - ∑ i : Fin 3, ξ i ^ 2) *
        (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i)) =
      -c * (∑ i : Fin 3, ξ i ^ 2) *
        (∫ x in Ω, Real.cos (∑ i : Fin 3, ξ i * x i))) ∧
    ((μ - ∑ i : Fin 3, ξ i ^ 2) *
        (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i)) =
      -c * (∑ i : Fin 3, ξ i ^ 2) *
        (∫ x in Ω, Real.sin (∑ i : Fin 3, ξ i * x i))) := by
  constructor
  · have hm := schiffer_helmholtz_vanish hΩ hwg htr hneu (contDiff_dot ξ).cos
    have hlap : ∀ x : OMA.S_arxiv_2509_23989.Point,
        (∑ j : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative j
          (OMA.S_arxiv_2509_23989.coordinateDerivative j
            (fun y => Real.cos (∑ i : Fin 3, ξ i * y i))) x) =
        -(∑ j : Fin 3, ξ j ^ 2) * Real.cos (∑ i : Fin 3, ξ i * x i) := by
      intro x
      simp_rw [second_coordinateDerivative_cos_dot]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    simp_rw [hlap] at hm
    have hlhs : (fun x => u x * (μ * Real.cos (∑ i : Fin 3, ξ i * x i) +
        -(∑ j : Fin 3, ξ j ^ 2) * Real.cos (∑ i : Fin 3, ξ i * x i))) =
        fun x => (μ - ∑ j : Fin 3, ξ j ^ 2) * (u x * Real.cos (∑ i : Fin 3, ξ i * x i)) := by
      ext x; ring
    rw [hlhs, integral_const_mul, integral_const_mul] at hm
    linarith
  · have hm := schiffer_helmholtz_vanish hΩ hwg htr hneu (contDiff_dot ξ).sin
    have hlap : ∀ x : OMA.S_arxiv_2509_23989.Point,
        (∑ j : Fin 3, OMA.S_arxiv_2509_23989.coordinateDerivative j
          (OMA.S_arxiv_2509_23989.coordinateDerivative j
            (fun y => Real.sin (∑ i : Fin 3, ξ i * y i))) x) =
        -(∑ j : Fin 3, ξ j ^ 2) * Real.sin (∑ i : Fin 3, ξ i * x i) := by
      intro x
      simp_rw [second_coordinateDerivative_sin_dot]
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    simp_rw [hlap] at hm
    have hlhs : (fun x => u x * (μ * Real.sin (∑ i : Fin 3, ξ i * x i) +
        -(∑ j : Fin 3, ξ j ^ 2) * Real.sin (∑ i : Fin 3, ξ i * x i))) =
        fun x => (μ - ∑ j : Fin 3, ξ j ^ 2) * (u x * Real.sin (∑ i : Fin 3, ξ i * x i)) := by
      ext x; ring
    rw [hlhs, integral_const_mul, integral_const_mul] at hm
    linarith

private lemma integral_sq_eq_zero_of_fourier_zero
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : OMA.S_arxiv_2509_23989.Point → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hfourier : ∀ ξ : OMA.S_arxiv_2509_23989.Point,
      (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i)) = 0 ∧
      (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i)) = 0) :
    (∫ x in Ω, (u x) ^ 2) = 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hu_int : Integrable u (volume.restrict Ω) := hu.integrable one_le_two
  -- Enclose Ω inside a compact cube K = [-M, M]^3 with M > 0
  obtain ⟨R0, hR0⟩ := hΩ_bdd.subset_closedBall (0 : OMA.S_arxiv_2509_23989.Point)
  set M : ℝ := max R0 0 + 1
  have hM_pos : 0 < M := by positivity
  let K : Set OMA.S_arxiv_2509_23989.Point := Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-M) M
  have hΩ_sub_K : Ω ⊆ K := by
    intro x hx i _
    have hle : dist x 0 ≤ R0 := hR0 hx
    rw [dist_zero_right] at hle
    have hi : |x i| ≤ M := by
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := norm_le_pi_norm x i
        _ ≤ R0 := hle
        _ ≤ M := by linarith [le_max_left R0 0]
    exact abs_le.mp hi
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (isCompact_univ_pi fun _ => isCompact_Icc)
  -- Continuous retraction clamp : Point → K equal to identity on K
  let clamp : OMA.S_arxiv_2509_23989.Point → K := fun x =>
    ⟨fun i => max (-M) (min M (x i)), fun i _ =>
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk
      (continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))) _
  have hclamp_eq : ∀ x (hx : x ∈ K), clamp x = ⟨x, hx⟩ := by
    intro x hx
    ext i
    have hi := hx i (Set.mem_univ i)
    simp [clamp, min_eq_right hi.2, max_eq_right hi.1]
  -- Build the trigonometric subalgebra A on C(K, ℝ) as the linear span of cos/sin waves
  let cosMap : OMA.S_arxiv_2509_23989.Point → C(K, ℝ) := fun ξ =>
    ⟨fun x => Real.cos (∑ i : Fin 3, ξ i * x.1 i),
      (contDiff_dot ξ).cos.continuous.comp continuous_subtype_val⟩
  let sinMap : OMA.S_arxiv_2509_23989.Point → C(K, ℝ) := fun ξ =>
    ⟨fun x => Real.sin (∑ i : Fin 3, ξ i * x.1 i),
      (contDiff_dot ξ).sin.continuous.comp continuous_subtype_val⟩
  let G : Set C(K, ℝ) := Set.range cosMap ∪ Set.range sinMap
  let P : Submodule ℝ C(K, ℝ) := Submodule.span ℝ G
  have hcos_mem : ∀ ξ, cosMap ξ ∈ P :=
    fun ξ => Submodule.subset_span (Or.inl ⟨ξ, rfl⟩)
  have hsin_mem : ∀ ξ, sinMap ξ ∈ P :=
    fun ξ => Submodule.subset_span (Or.inr ⟨ξ, rfl⟩)
  have hone_mem : (1 : C(K, ℝ)) ∈ P := by
    have h1 : (1 : C(K, ℝ)) = cosMap 0 := by
      ext x; simp [cosMap]
    rw [h1]
    exact hcos_mem 0
  have hmul_gen : ∀ f ∈ G, ∀ g ∈ G, f * g ∈ P := by
    intro f hf g hg
    rcases hf with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩ <;> rcases hg with ⟨η, rfl⟩ | ⟨η, rfl⟩
    · have heq : cosMap ξ * cosMap η =
          (1 / 2 : ℝ) • cosMap (ξ + η) + (1 / 2 : ℝ) • cosMap (ξ - η) := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul, cosMap, ContinuousMap.coe_mk, Pi.add_apply, Pi.sub_apply]
        have hsum_add : (∑ i : Fin 3, (ξ i + η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) + (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
        have hsum_sub : (∑ i : Fin 3, (ξ i - η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) - (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
        rw [hsum_add, hsum_sub, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact P.add_mem (P.smul_mem _ (hcos_mem _)) (P.smul_mem _ (hcos_mem _))
    · have heq : cosMap ξ * sinMap η =
          (1 / 2 : ℝ) • sinMap (ξ + η) + (-1 / 2 : ℝ) • sinMap (ξ - η) := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul, cosMap, sinMap, ContinuousMap.coe_mk, Pi.add_apply, Pi.sub_apply]
        have hsum_add : (∑ i : Fin 3, (ξ i + η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) + (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
        have hsum_sub : (∑ i : Fin 3, (ξ i - η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) - (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
        rw [hsum_add, hsum_sub, Real.sin_add, Real.sin_sub]
        ring
      rw [heq]
      exact P.add_mem (P.smul_mem _ (hsin_mem _)) (P.smul_mem _ (hsin_mem _))
    · have heq : sinMap ξ * cosMap η =
          (1 / 2 : ℝ) • sinMap (ξ + η) + (1 / 2 : ℝ) • sinMap (ξ - η) := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul, cosMap, sinMap, ContinuousMap.coe_mk, Pi.add_apply, Pi.sub_apply]
        have hsum_add : (∑ i : Fin 3, (ξ i + η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) + (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
        have hsum_sub : (∑ i : Fin 3, (ξ i - η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) - (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
        rw [hsum_add, hsum_sub, Real.sin_add, Real.sin_sub]
        ring
      rw [heq]
      exact P.add_mem (P.smul_mem _ (hsin_mem _)) (P.smul_mem _ (hsin_mem _))
    · have heq : sinMap ξ * sinMap η =
          (1 / 2 : ℝ) • cosMap (ξ - η) + (-1 / 2 : ℝ) • cosMap (ξ + η) := by
        ext x
        simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
          smul_eq_mul, cosMap, sinMap, ContinuousMap.coe_mk, Pi.add_apply, Pi.sub_apply]
        have hsum_add : (∑ i : Fin 3, (ξ i + η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) + (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
        have hsum_sub : (∑ i : Fin 3, (ξ i - η i) * x.1 i) =
            (∑ i : Fin 3, ξ i * x.1 i) - (∑ i : Fin 3, η i * x.1 i) := by
          rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
        rw [hsum_add, hsum_sub, Real.cos_add, Real.cos_sub]
        ring
      rw [heq]
      exact P.add_mem (P.smul_mem _ (hcos_mem _)) (P.smul_mem _ (hcos_mem _))
  have hmul_mem : ∀ f ∈ P, ∀ g ∈ P, f * g ∈ P := by
    intro f hf
    refine Submodule.span_induction
      (p := fun f _ => ∀ g ∈ P, f * g ∈ P) ?_ ?_ ?_ ?_ hf
    · intro f0 hf0 g hg
      refine Submodule.span_induction (p := fun g _ => f0 * g ∈ P)
        (fun g0 hg0 => hmul_gen f0 hf0 g0 hg0)
        (by simp)
        (fun g1 g2 _ _ h1 h2 => by rw [mul_add]; exact P.add_mem h1 h2)
        (fun r g1 _ h1 => by rw [mul_smul_comm]; exact P.smul_mem r h1) hg
    · intro g _; simp
    · intro f1 f2 _ _ h1 h2 g hg
      rw [add_mul]
      exact P.add_mem (h1 g hg) (h2 g hg)
    · intro r f1 _ h1 g hg
      rw [smul_mul_assoc]
      exact P.smul_mem r (h1 g hg)
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := P
      mul_mem' := fun {a b} ha hb => hmul_mem a ha b hb
      one_mem' := hone_mem
      add_mem' := fun {a b} ha hb => P.add_mem ha hb
      zero_mem' := P.zero_mem
      algebraMap_mem' := fun r => by
        have h1 : algebraMap ℝ C(K, ℝ) r = r • (1 : C(K, ℝ)) := by
          rw [Algebra.algebraMap_eq_smul_one]
        rw [h1]
        exact P.smul_mem r hone_mem }
  -- A separates points of K via sin(π/(2M) x_i)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
      by_contra hall
      push Not at hall
      exact hval (funext hall)
    let ξ : OMA.S_arxiv_2509_23989.Point := Pi.single i (Real.pi / (2 * M))
    refine ⟨sinMap ξ, ⟨sinMap ξ, hsin_mem ξ, rfl⟩, ?_⟩
    have hx_dot : (∑ j : Fin 3, ξ j * x.1 j) = Real.pi / (2 * M) * x.1 i := by
      simp [ξ, Pi.single_apply]
    have hy_dot : (∑ j : Fin 3, ξ j * y.1 j) = Real.pi / (2 * M) * y.1 i := by
      simp [ξ, Pi.single_apply]
    have hx_mem : Real.pi / (2 * M) * x.1 i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hxK := x.2 i (Set.mem_univ i)
      have hpos : 0 ≤ Real.pi / (2 * M) := by positivity
      constructor
      · calc -(Real.pi / 2) = Real.pi / (2 * M) * (-M) := by field_simp
          _ ≤ Real.pi / (2 * M) * x.1 i := mul_le_mul_of_nonneg_left hxK.1 hpos
      · calc Real.pi / (2 * M) * x.1 i ≤ Real.pi / (2 * M) * M :=
              mul_le_mul_of_nonneg_left hxK.2 hpos
          _ = Real.pi / 2 := by field_simp
    have hy_mem : Real.pi / (2 * M) * y.1 i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hyK := y.2 i (Set.mem_univ i)
      have hpos : 0 ≤ Real.pi / (2 * M) := by positivity
      constructor
      · calc -(Real.pi / 2) = Real.pi / (2 * M) * (-M) := by field_simp
          _ ≤ Real.pi / (2 * M) * y.1 i := mul_le_mul_of_nonneg_left hyK.1 hpos
      · calc Real.pi / (2 * M) * y.1 i ≤ Real.pi / (2 * M) * M :=
              mul_le_mul_of_nonneg_left hyK.2 hpos
          _ = Real.pi / 2 := by field_simp
    have harg_ne : Real.pi / (2 * M) * x.1 i ≠ Real.pi / (2 * M) * y.1 i := by
      have hc_ne : Real.pi / (2 * M) ≠ 0 := by positivity
      exact fun h => hi (mul_left_cancel₀ hc_ne h)
    have hsin_ne : Real.sin (Real.pi / (2 * M) * x.1 i) ≠
        Real.sin (Real.pi / (2 * M) * y.1 i) :=
      Real.strictMonoOn_sin.injOn.ne hx_mem hy_mem harg_ne
    simpa [sinMap, hx_dot, hy_dot] using hsin_ne
  -- Integral of u against every element of A composed with clamp vanishes
  have hA_zero : ∀ f ∈ A, (∫ x in Ω, u x * f (clamp x)) = 0 := by
    intro f hf
    have hP : f ∈ P := hf
    refine Submodule.span_induction
      (p := fun f _ => (∫ x in Ω, u x * f (clamp x)) = 0)
      ?_ ?_ ?_ ?_ hP
    · intro g hg
      rcases hg with ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩
      · have hcongr : (∫ x in Ω, u x * cosMap ξ (clamp x)) =
            ∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i) := by
          refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx => ?_
          rw [hclamp_eq x (hΩ_sub_K hx)]
          rfl
        rw [hcongr]
        exact (hfourier ξ).1
      · have hcongr : (∫ x in Ω, u x * sinMap ξ (clamp x)) =
            ∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i) := by
          refine setIntegral_congr_fun hΩ_open.measurableSet fun x hx => ?_
          rw [hclamp_eq x (hΩ_sub_K hx)]
          rfl
        rw [hcongr]
        exact (hfourier ξ).2
    · simp
    · intro f1 f2 _ _ h1 h2
      have hf1_int : Integrable (fun x => u x * f1 (clamp x)) (volume.restrict Ω) :=
        hu.integrable_mul (memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
          (f1.continuous.comp hclamp_cont))
      have hf2_int : Integrable (fun x => u x * f2 (clamp x)) (volume.restrict Ω) :=
        hu.integrable_mul (memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
          (f2.continuous.comp hclamp_cont))
      have hadd : (fun x => u x * (f1 + f2) (clamp x)) =
          fun x => u x * f1 (clamp x) + u x * f2 (clamp x) := by
        ext x
        simp [mul_add]
      rw [hadd, integral_add hf1_int hf2_int, h1, h2, add_zero]
    · intro r f1 _ h1
      have hsmul : (fun x => u x * (r • f1) (clamp x)) =
          fun x => r * (u x * f1 (clamp x)) := by
        ext x
        simp [mul_left_comm]
      rw [hsmul, integral_const_mul, h1, mul_zero]
  -- By Stone-Weierstrass, ∫_Ω u * ψ = 0 for every continuous ψ : Point → ℝ
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hcont_zero : ∀ ψ : OMA.S_arxiv_2509_23989.Point → ℝ, Continuous ψ →
      (∫ x in Ω, u x * ψ x) = 0 := by
    intro ψ hψ
    let ψK : C(K, ℝ) := ⟨fun x => ψ x.1, hψ.comp continuous_subtype_val⟩
    have hmem_clos : ψK ∈ closure (A : Set C(K, ℝ)) := by
      have : ψK ∈ A.topologicalClosure := by rw [hdense]; trivial
      exact this
    suffices hle : ∀ δ : ℝ, 0 < δ → |∫ x in Ω, u x * ψ x| ≤ δ * (∫ x in Ω, |u x|) by
      by_contra hne
      have hpos : 0 < |∫ x in Ω, u x * ψ x| := abs_pos.mpr hne
      have hnonneg : 0 ≤ ∫ x in Ω, |u x| := integral_nonneg fun _ => abs_nonneg _
      have h1 := hle (|∫ x in Ω, u x * ψ x| / (2 * ((∫ x in Ω, |u x|) + 1))) (by positivity)
      have h2 : |∫ x in Ω, u x * ψ x| / (2 * ((∫ x in Ω, |u x|) + 1)) * (∫ x in Ω, |u x|) ≤
          |∫ x in Ω, u x * ψ x| / 2 := by
        have hden : 0 < (∫ x in Ω, |u x|) + 1 := by linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    intro δ hδ
    obtain ⟨f, hfA, hdist⟩ := Metric.mem_closure_iff.mp hmem_clos δ hδ
    have hψ_int : Integrable (fun x => u x * ψ x) (volume.restrict Ω) :=
      hu.integrable_mul (memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd hψ)
    have hf_int : Integrable (fun x => u x * f (clamp x)) (volume.restrict Ω) :=
      hu.integrable_mul (memLp_two_of_continuous_of_bounded hΩ_open hΩ_bdd
        (f.continuous.comp hclamp_cont))
    have hsub_eq : (∫ x in Ω, u x * ψ x) =
        ∫ x in Ω, u x * (ψ x - f (clamp x)) := by
      have hdiff : (fun x => u x * (ψ x - f (clamp x))) =
          fun x => u x * ψ x - u x * f (clamp x) := by
        ext x; ring
      rw [hdiff, integral_sub hψ_int hf_int, hA_zero f hfA, sub_zero]
    have hdiff_int : Integrable (fun x => u x * (ψ x - f (clamp x))) (volume.restrict Ω) :=
      (hψ_int.sub hf_int).congr (Filter.Eventually.of_forall fun x => by simp [mul_sub])
    rw [hsub_eq]
    calc |∫ x in Ω, u x * (ψ x - f (clamp x))|
        ≤ ∫ x in Ω, |u x * (ψ x - f (clamp x))| := by
          have h := norm_integral_le_integral_norm
            (f := fun x => u x * (ψ x - f (clamp x))) (μ := volume.restrict Ω)
          simpa only [Real.norm_eq_abs] using h
      _ ≤ ∫ x in Ω, δ * |u x| := by
          refine integral_mono_ae hdiff_int.abs (hu_int.abs.const_mul δ) ?_
          filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
          rw [hclamp_eq x (hΩ_sub_K hx), abs_mul, mul_comm]
          have hle1 : |ψ x - f ⟨x, hΩ_sub_K hx⟩| ≤ ‖ψK - f‖ := by
            simpa [ψK, Real.norm_eq_abs] using
              ContinuousMap.norm_coe_le_norm (ψK - f) ⟨x, hΩ_sub_K hx⟩
          have hle2 : ‖ψK - f‖ < δ := by rwa [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hle1.trans hle2.le) (abs_nonneg _)
      _ = δ * ∫ x in Ω, |u x| := integral_const_mul _ _
  -- Approximate u in L²(Ω) by continuous functions ψ and use u² ≤ (u - ψ)² + 2 u ψ
  have hnonneg : 0 ≤ ∫ x in Ω, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  suffices hle_eps : ∀ ε : ℝ, 0 < ε → (∫ x in Ω, (u x) ^ 2) ≤ ε ^ 2 by
    by_contra hne
    have hpos : 0 < ∫ x in Ω, (u x) ^ 2 := lt_of_le_of_ne hnonneg (Ne.symm hne)
    set ε : ℝ := Real.sqrt ((∫ x in Ω, (u x) ^ 2) / 2)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (half_pos hpos)
    have hε_sq : ε ^ 2 = (∫ x in Ω, (u x) ^ 2) / 2 := Real.sq_sqrt (half_pos hpos).le
    have hle := hle_eps ε hε_pos
    linarith
  intro ε hε
  obtain ⟨ψ, _, hnorm, hψ_cont, hψ_lp⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le (by simp : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hε).ne'
  have hsub_sq_int : Integrable (fun x => (u x - ψ x) ^ 2) (volume.restrict Ω) :=
    ((hu.sub hψ_lp).integrable_mul (hu.sub hψ_lp)).congr
      (Filter.Eventually.of_forall fun x => by simp [sq])
  have hu_sq_int : Integrable (fun x => (u x) ^ 2) (volume.restrict Ω) :=
    (hu.integrable_mul hu).congr (Filter.Eventually.of_forall fun x => by simp [sq])
  have huψ_int : Integrable (fun x => u x * ψ x) (volume.restrict Ω) :=
    hu.integrable_mul hψ_lp
  have hsub_sq_le : (∫ x in Ω, (u x - ψ x) ^ 2) ≤ ε ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp : (2 : ENNReal) ≠ 0)
      (by simp : (2 : ENNReal) ≠ ⊤)] at hnorm
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at hnorm
    have hpow : (∫⁻ x in Ω, ‖(u - ψ) x‖ₑ ^ (2 : ℝ)) ≤ (ENNReal.ofReal ε) ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow hnorm (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul] at h1
      simpa using h1
    have hlint_eq : (∫⁻ x in Ω, ENNReal.ofReal ((u x - ψ x) ^ 2)) =
        ∫⁻ x in Ω, ‖(u - ψ) x‖ₑ ^ (2 : ℝ) := by
      refine lintegral_congr fun x => ?_
      simp only [Pi.sub_apply, Real.enorm_eq_ofReal_abs]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hint_eq := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x - ψ x))
      hsub_sq_int.aestronglyMeasurable
    rw [hint_eq, hlint_eq]
    have hrhs : ((ENNReal.ofReal ε) ^ (2 : ℝ)).toReal = ε ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow hε.le, ENNReal.toReal_ofReal (sq_nonneg ε)]
    rw [← hrhs]
    exact ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      ENNReal.ofReal_ne_top).ne hpow
  calc (∫ x in Ω, (u x) ^ 2)
      ≤ ∫ x in Ω, ((u x - ψ x) ^ 2 + 2 * (u x * ψ x)) := by
        refine integral_mono hu_sq_int (hsub_sq_int.add (huψ_int.const_mul 2)) fun x => ?_
        nlinarith [sq_nonneg (ψ x)]
    _ = (∫ x in Ω, (u x - ψ x) ^ 2) + 2 * (∫ x in Ω, u x * ψ x) := by
        rw [integral_add hsub_sq_int (huψ_int.const_mul 2), integral_const_mul]
    _ = ∫ x in Ω, (u x - ψ x) ^ 2 := by rw [hcont_zero ψ hψ_cont, mul_zero, add_zero]
    _ ≤ ε ^ 2 := hsub_sq_le

/-- The constant boundary trace `c` of any Schiffer eigenfunction on a bounded
Lipschitz domain is nonzero. -/
theorem schiffer_trace_ne_zero
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    (hΩ : OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω)
    {μ c : ℝ} {u : OMA.S_arxiv_2509_23989.Point → ℝ}
    {g : OMA.S_arxiv_2509_23989.Gradient}
    (hμ : 0 < μ)
    (hwg : OMA.S_arxiv_2509_23989.HasWeakGradient Ω u g)
    (hu_pos : 0 < ∫ x in Ω, (u x) ^ 2)
    (htr : OMA.S_arxiv_2509_23989.HasConstantTrace Ω u g c)
    (hneu : ∀ (v : OMA.S_arxiv_2509_23989.Point → ℝ)
      (h : OMA.S_arxiv_2509_23989.Gradient),
      OMA.S_arxiv_2509_23989.HasWeakGradient Ω v h →
      (∫ x in Ω, ∑ i : Fin 3, g i x * h i x) = μ * (∫ x in Ω, u x * v x)) :
    c ≠ 0 := by
  intro hc
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_of_isBounded hΩ.2.2.1
  have hu_int : Integrable u (volume.restrict Ω) := hwg.1.integrable one_le_two
  have haway : ∀ ξ : OMA.S_arxiv_2509_23989.Point, (∑ i : Fin 3, ξ i ^ 2) ≠ μ →
      (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i)) = 0 ∧
      (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i)) = 0 := by
    intro ξ hne
    have hid := schiffer_fourier_identities hΩ hwg htr hneu ξ
    rw [hc] at hid
    simp only [neg_zero, zero_mul] at hid
    have hfac : μ - ∑ i : Fin 3, ξ i ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact ⟨(mul_eq_zero.mp hid.1).resolve_left hfac, (mul_eq_zero.mp hid.2).resolve_left hfac⟩
  have hall : ∀ ξ : OMA.S_arxiv_2509_23989.Point,
      (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i)) = 0 ∧
      (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i)) = 0 := by
    intro ξ
    by_cases hne : (∑ i : Fin 3, ξ i ^ 2) ≠ μ
    · exact haway ξ hne
    · push Not at hne
      let t : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
      have ht_lim : Filter.Tendsto t Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        simpa [t] using hadd
      have htn_ne : ∀ n : ℕ, (∑ i : Fin 3, (t n * ξ i) ^ 2) ≠ μ := by
        intro n
        have hgt : 1 < t n := by
          dsimp only [t]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        have hsum : (∑ i : Fin 3, (t n * ξ i) ^ 2) = (t n) ^ 2 * (∑ i : Fin 3, ξ i ^ 2) := by
          rw [Finset.mul_sum]
          congr 1; ext i; ring
        rw [hsum, hne]
        have hsq : 1 < (t n) ^ 2 := by nlinarith
        nlinarith
      constructor
      · have hzero_seq : ∀ n : ℕ,
            (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, (t n * ξ i) * x i)) = 0 :=
          fun n => (haway (fun i => t n * ξ i) (htn_ne n)).1
        have htend : Filter.Tendsto
            (fun n : ℕ => ∫ x in Ω, u x * Real.cos (∑ i : Fin 3, (t n * ξ i) * x i))
            Filter.atTop (nhds (∫ x in Ω, u x * Real.cos (∑ i : Fin 3, ξ i * x i))) := by
          refine tendsto_integral_of_dominated_convergence (fun x => |u x|) ?_ hu_int.abs ?_ ?_
          · intro n
            exact hu_int.aestronglyMeasurable.mul
              ((contDiff_dot (fun i => t n * ξ i)).cos.continuous.aestronglyMeasurable)
          · intro n
            refine Filter.Eventually.of_forall fun x => ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          · refine Filter.Eventually.of_forall fun x => ?_
            have hdot : Filter.Tendsto (fun n : ℕ => ∑ i : Fin 3, (t n * ξ i) * x i)
                Filter.atTop (nhds (∑ i : Fin 3, ξ i * x i)) := by
              have heq : (fun n : ℕ => ∑ i : Fin 3, (t n * ξ i) * x i) =
                  fun n => t n * (∑ i : Fin 3, ξ i * x i) := by
                ext n; rw [Finset.mul_sum]; congr 1; ext i; ring
              rw [heq]
              simpa using ht_lim.mul_const (∑ i : Fin 3, ξ i * x i)
            exact tendsto_const_nhds.mul (Real.continuous_cos.continuousAt.tendsto.comp hdot)
        simp_rw [hzero_seq] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      · have hzero_seq : ∀ n : ℕ,
            (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, (t n * ξ i) * x i)) = 0 :=
          fun n => (haway (fun i => t n * ξ i) (htn_ne n)).2
        have htend : Filter.Tendsto
            (fun n : ℕ => ∫ x in Ω, u x * Real.sin (∑ i : Fin 3, (t n * ξ i) * x i))
            Filter.atTop (nhds (∫ x in Ω, u x * Real.sin (∑ i : Fin 3, ξ i * x i))) := by
          refine tendsto_integral_of_dominated_convergence (fun x => |u x|) ?_ hu_int.abs ?_ ?_
          · intro n
            exact hu_int.aestronglyMeasurable.mul
              ((contDiff_dot (fun i => t n * ξ i)).sin.continuous.aestronglyMeasurable)
          · intro n
            refine Filter.Eventually.of_forall fun x => ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
          · refine Filter.Eventually.of_forall fun x => ?_
            have hdot : Filter.Tendsto (fun n : ℕ => ∑ i : Fin 3, (t n * ξ i) * x i)
                Filter.atTop (nhds (∑ i : Fin 3, ξ i * x i)) := by
              have heq : (fun n : ℕ => ∑ i : Fin 3, (t n * ξ i) * x i) =
                  fun n => t n * (∑ i : Fin 3, ξ i * x i) := by
                ext n; rw [Finset.mul_sum]; congr 1; ext i; ring
              rw [heq]
              simpa using ht_lim.mul_const (∑ i : Fin 3, ξ i * x i)
            exact tendsto_const_nhds.mul (Real.continuous_sin.continuousAt.tendsto.comp hdot)
        simp_rw [hzero_seq] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
  have hzero := integral_sq_eq_zero_of_fourier_zero hΩ.1 hΩ.2.2.1 hwg.1 hall
  linarith

/-- Berenstein's (1980) spherical Fourier vanishing theorem: if a bounded
Lipschitz domain `Ω ⊆ ℝ³` admits a Schiffer eigenfunction, then there exists
`μ > 0` such that the Fourier transform of `1_Ω` vanishes identically on the
sphere `∑ i, ξ i ^ 2 = μ`. -/
theorem schiffer_sphere_fourier_zero
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    (hΩ : OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω)
    (hsch : OMA.S_arxiv_2509_23989.HasSchifferEigenfunction Ω) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ ξ : OMA.S_arxiv_2509_23989.Point, (∑ i : Fin 3, ξ i ^ 2) = μ →
        (∫ x in Ω, Real.cos (∑ i : Fin 3, ξ i * x i)) = 0 ∧
        (∫ x in Ω, Real.sin (∑ i : Fin 3, ξ i * x i)) = 0 := by
  rcases hsch with ⟨μ, c, u, g, hμ, hwg, hu_pos, htr, hneu⟩
  have hc_ne : c ≠ 0 := schiffer_trace_ne_zero hΩ hμ hwg hu_pos htr hneu
  refine ⟨μ, hμ, fun ξ hξ => ?_⟩
  have hid := schiffer_fourier_identities hΩ hwg htr hneu ξ
  simp only [hξ, sub_self, zero_mul] at hid
  have hfac : -c * μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc_ne) hμ.ne'
  exact ⟨(mul_eq_zero.mp hid.1.symm).resolve_left hfac,
    (mul_eq_zero.mp hid.2.symm).resolve_left hfac⟩

def H1 : Prop :=
  ∀ Ω : Set OMA.S_arxiv_2509_23989.Point,
    OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω →
    OMA.S_arxiv_2509_23989.HasSchifferEigenfunction Ω →
    (∃ (x₀ : OMA.S_arxiv_2509_23989.Point) (A : Matrix (Fin 3) (Fin 3) ℝ) (L : Fin 3 → ℝ),
      A.transpose * A = 1 ∧ (∀ i, 0 < L i) ∧
      Ω = (fun y => x₀ + A.mulVec y) '' Set.pi Set.univ (fun i => Set.Ioo (-(L i)) (L i))) →
    ∃ (a : OMA.S_arxiv_2509_23989.Point) (r : ℝ), 0 < r ∧
      Ω = {x | (∑ i : Fin 3, (x i - a i) ^ 2) < r ^ 2}

def H2 : Prop :=
  ∀ Ω : Set OMA.S_arxiv_2509_23989.Point,
    OMA.S_arxiv_2509_23989.BoundedLipschitzDomain Ω →
    OMA.S_arxiv_2509_23989.HasSchifferEigenfunction Ω →
    (¬ ∃ (a : OMA.S_arxiv_2509_23989.Point) (r : ℝ), 0 < r ∧
      Ω = {x | (∑ i : Fin 3, (x i - a i) ^ 2) < r ^ 2}) →
    (¬ ∃ (x₀ : OMA.S_arxiv_2509_23989.Point) (A : Matrix (Fin 3) (Fin 3) ℝ) (L : Fin 3 → ℝ),
      A.transpose * A = 1 ∧ (∀ i, 0 < L i) ∧
      Ω = (fun y => x₀ + A.mulVec y) '' Set.pi Set.univ (fun i => Set.Ioo (-(L i)) (L i))) →
    ∃ (a : OMA.S_arxiv_2509_23989.Point) (r : ℝ), 0 < r ∧
      Ω = {x | (∑ i : Fin 3, (x i - a i) ^ 2) < r ^ 2}

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2509_23989.main := by
  intro h1 h2 Ω hΩ hsch
  by_cases hball : ∃ (a : OMA.S_arxiv_2509_23989.Point) (r : ℝ), 0 < r ∧
      Ω = {x | (∑ i : Fin 3, (x i - a i) ^ 2) < r ^ 2}
  · exact hball
  · by_cases hbox : ∃ (x₀ : OMA.S_arxiv_2509_23989.Point) (A : Matrix (Fin 3) (Fin 3) ℝ)
        (L : Fin 3 → ℝ), A.transpose * A = 1 ∧ (∀ i, 0 < L i) ∧
        Ω = (fun y => x₀ + A.mulVec y) '' Set.pi Set.univ (fun i => Set.Ioo (-(L i)) (L i))
    · exact h1 Ω hΩ hsch hbox
    · exact h2 Ω hΩ hsch hball hbox

end OMA.R_arxiv_2509_23989_R1
