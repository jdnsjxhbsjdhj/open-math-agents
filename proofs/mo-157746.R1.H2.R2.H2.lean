import OMAReductions.R_mo_157746_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_157746 Filter Topology MeasureTheory
open scoped BigOperators NNReal

namespace OMA.P_mo_157746_R1_H2_R2_H2

private noncomputable def lhsVal {L : ℝ} (ψ : Plane → Plane) (p : State L × State L) : ℝ :=
  ∫ x, ∑ i : Fin 2, (p.1 x i - p.2 x i) * ψ x i ∂cell L

private noncomputable def rhsSpatial {L : ℝ} (ν : ℝ) (ψ : Plane → Plane)
    (p : State L × State L) : ℝ :=
  ∫ x, ∑ i : Fin 2,
    (ν * p.1 x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) +
      (∑ j : Fin 2, p.1 x i * p.1 x j * coordDeriv j (fun y ↦ ψ y i) x) +
      p.2 x i * ψ x i) ∂cell L

private lemma isFiniteMeasure_cell (L : ℝ) : IsFiniteMeasure (cell L) := by
  refine ⟨?_⟩
  unfold cell
  rw [Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top

private lemma ae_norm_le_of_continuous {L : ℝ} {c : Plane → ℝ} (hc : Continuous c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂cell L, ‖c x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : Plane) (fun _ ↦ L))
      hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  unfold cell
  filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with x hx
  exact (hC x hx).trans (le_max_left _ _)

private lemma contDiff_coordDeriv {g : Plane → ℝ} (hg : ContDiff ℝ ⊤ g) (j : Fin 2) :
    ContDiff ℝ ⊤ (coordDeriv j g) := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp hfd

private lemma norm_eq_integral_rpow {L : ℝ} (v : State L) :
    (∫ x, ‖v x‖ ^ (2 : ℝ) ∂cell L) ^ (1 / (2 : ℝ)) = ‖v‖ := by
  rw [Lp.norm_def,
    (Lp.memLp v).eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact (ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)).symm

private lemma integral_norm_mul_norm_le {L : ℝ} (v w : State L) :
    ∫ x, ‖v x‖ * ‖w x‖ ∂cell L ≤ ‖v‖ * ‖w‖ := by
  have hv : MemLp (fun x => v x) (ENNReal.ofReal 2) (cell L) := by
    simpa using Lp.memLp v
  have hw : MemLp (fun x => w x) (ENNReal.ofReal 2) (cell L) := by
    simpa using Lp.memLp w
  have hle := integral_mul_norm_le_Lp_mul_Lq (μ := cell L) Real.HolderConjugate.two_two hv hw
  rwa [norm_eq_integral_rpow v, norm_eq_integral_rpow w] at hle

private lemma integral_norm_le {L : ℝ} (v : State L) :
    ∫ x, ‖v x‖ ∂cell L ≤ ‖v‖ * ((cell L).real Set.univ) ^ (1 / (2 : ℝ)) := by
  have : IsFiniteMeasure (cell L) := isFiniteMeasure_cell L
  have hv : MemLp (fun x => ‖v x‖) (ENNReal.ofReal 2) (cell L) := by
    simpa using (Lp.memLp v).norm
  have h1 : MemLp (fun _ : Plane => (1 : ℝ)) (ENNReal.ofReal 2) (cell L) :=
    memLp_const (1 : ℝ)
  have hle := integral_mul_norm_le_Lp_mul_Lq (μ := cell L) Real.HolderConjugate.two_two hv h1
  have hleft : ∫ x, ‖‖v x‖‖ * ‖(1 : ℝ)‖ ∂cell L = ∫ x, ‖v x‖ ∂cell L := by
    congr 1; ext x; simp
  have hrv : (∫ x, ‖‖v x‖‖ ^ (2 : ℝ) ∂cell L) ^ (1 / (2 : ℝ)) = ‖v‖ := by
    simpa using norm_eq_integral_rpow v
  have hr1 : (∫ _ : Plane, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂cell L) ^ (1 / (2 : ℝ)) =
      ((cell L).real Set.univ) ^ (1 / (2 : ℝ)) := by
    simp
  rw [hleft, hrv, hr1] at hle
  exact hle

private lemma memLp_coord {L : ℝ} (v : State L) (i : Fin 2) :
    MemLp (fun x => v x i) 2 (cell L) := by
  refine (Lp.memLp v).norm.mono' ?_ ?_
  · exact (continuous_apply i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  · exact Eventually.of_forall fun x => norm_le_pi_norm (v x) i

private lemma memLp_coord_mul {L : ℝ} (v : State L) (i : Fin 2) {c : Plane → ℝ}
    (hc : Continuous c) : MemLp (fun x => v x i * c x) 2 (cell L) := by
  obtain ⟨C, _, hC⟩ := ae_norm_le_of_continuous (L := L) hc
  refine ((Lp.memLp v).norm.const_mul C).mono' ?_ ?_
  · exact ((continuous_apply i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul
      hc.aestronglyMeasurable
  · filter_upwards [hC] with x hx
    rw [norm_mul]
    calc ‖v x i‖ * ‖c x‖ ≤ ‖v x‖ * C :=
          mul_le_mul (norm_le_pi_norm (v x) i) hx (norm_nonneg _) (norm_nonneg _)
      _ = C * ‖v x‖ := mul_comm _ _

private lemma integrable_coord_mul {L : ℝ} (v : State L) (i : Fin 2) {c : Plane → ℝ}
    (hc : Continuous c) : Integrable (fun x => v x i * c x) (cell L) := by
  have : IsFiniteMeasure (cell L) := isFiniteMeasure_cell L
  exact (memLp_coord_mul v i hc).integrable one_le_two

private lemma integrable_coord_mul_coord_mul {L : ℝ} (v w : State L) (i j : Fin 2)
    {c : Plane → ℝ} (hc : Continuous c) :
    Integrable (fun x => v x i * w x j * c x) (cell L) := by
  have h : (fun x => v x i * w x j * c x) = (fun x => (v x i * c x) * w x j) := by
    ext x; ring
  rw [h]
  exact (memLp_coord_mul v i hc).integrable_mul (memLp_coord w j)

private lemma linear_functional_bound {L : ℝ} (i : Fin 2) {c : Plane → ℝ} (hc : Continuous c) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ v w : State L,
        ‖(∫ x, v x i * c x ∂cell L) - (∫ x, w x i * c x ∂cell L)‖ ≤ K * ‖v - w‖) ∧
      (∀ v : State L, ‖∫ x, v x i * c x ∂cell L‖ ≤ K * ‖v‖) := by
  obtain ⟨C, hC0, hC⟩ := ae_norm_le_of_continuous (L := L) hc
  let M : ℝ := ((cell L).real Set.univ) ^ (1 / (2 : ℝ))
  have hM0 : 0 ≤ M := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨C * M, mul_nonneg hC0 hM0, ?_, ?_⟩
  · intro v w
    rw [← integral_sub (integrable_coord_mul v i hc) (integrable_coord_mul w i hc)]
    have h1 : ‖∫ x, (v x i * c x - w x i * c x) ∂cell L‖ ≤
        ∫ x, ‖v x i * c x - w x i * c x‖ ∂cell L := norm_integral_le_integral_norm _
    have h2 : ∫ x, ‖v x i * c x - w x i * c x‖ ∂cell L ≤ ∫ x, C * ‖(v - w) x‖ ∂cell L := by
      refine integral_mono_ae ?_ ?_ ?_
      · exact ((integrable_coord_mul v i hc).sub (integrable_coord_mul w i hc)).norm
      · have : IsFiniteMeasure (cell L) := isFiniteMeasure_cell L
        exact ((Lp.memLp (v - w)).norm.integrable one_le_two).const_mul C
      · filter_upwards [hC, Lp.coeFn_sub v w] with x hcx hsub
        have hsubi : v x i - w x i = (v - w) x i := by
          rw [hsub, Pi.sub_apply, Pi.sub_apply]
        rw [← sub_mul, hsubi, norm_mul]
        calc ‖(v - w) x i‖ * ‖c x‖ ≤ ‖(v - w) x‖ * C :=
              mul_le_mul (norm_le_pi_norm _ i) hcx (norm_nonneg _) (norm_nonneg _)
          _ = C * ‖(v - w) x‖ := mul_comm _ _
    calc ‖∫ x, (v x i * c x - w x i * c x) ∂cell L‖
        ≤ ∫ x, C * ‖(v - w) x‖ ∂cell L := h1.trans h2
      _ = C * ∫ x, ‖(v - w) x‖ ∂cell L := integral_const_mul C _
      _ ≤ C * (‖v - w‖ * M) := mul_le_mul_of_nonneg_left (integral_norm_le (v - w)) hC0
      _ = C * M * ‖v - w‖ := by ring
  · intro v
    have h1 : ‖∫ x, v x i * c x ∂cell L‖ ≤ ∫ x, ‖v x i * c x‖ ∂cell L :=
      norm_integral_le_integral_norm _
    have h2 : ∫ x, ‖v x i * c x‖ ∂cell L ≤ ∫ x, C * ‖v x‖ ∂cell L := by
      refine integral_mono_ae (integrable_coord_mul v i hc).norm ?_ ?_
      · have : IsFiniteMeasure (cell L) := isFiniteMeasure_cell L
        exact ((Lp.memLp v).norm.integrable one_le_two).const_mul C
      · filter_upwards [hC] with x hcx
        rw [norm_mul]
        calc ‖v x i‖ * ‖c x‖ ≤ ‖v x‖ * C :=
              mul_le_mul (norm_le_pi_norm _ i) hcx (norm_nonneg _) (norm_nonneg _)
          _ = C * ‖v x‖ := mul_comm _ _
    calc ‖∫ x, v x i * c x ∂cell L‖
        ≤ ∫ x, C * ‖v x‖ ∂cell L := h1.trans h2
      _ = C * ∫ x, ‖v x‖ ∂cell L := integral_const_mul C _
      _ ≤ C * (‖v‖ * M) := mul_le_mul_of_nonneg_left (integral_norm_le v) hC0
      _ = C * M * ‖v‖ := by ring

private lemma continuous_linear_functional {L : ℝ} (i : Fin 2) {c : Plane → ℝ}
    (hc : Continuous c) : Continuous (fun v : State L => ∫ x, v x i * c x ∂cell L) := by
  obtain ⟨K, hK0, hlip, _⟩ := linear_functional_bound (L := L) i hc
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / (K + 1), div_pos hε (by linarith), fun w hw => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw
  calc ‖(∫ x, w x i * c x ∂cell L) - (∫ x, v x i * c x ∂cell L)‖
      ≤ K * ‖w - v‖ := hlip w v
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hw.le hK0
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma quadratic_functional_bound {L : ℝ} (i j : Fin 2) {c : Plane → ℝ}
    (hc : Continuous c) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ v : State L, ‖∫ x, v x i * v x j * c x ∂cell L‖ ≤ C * ‖v‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := ae_norm_le_of_continuous (L := L) hc
  refine ⟨C, hC0, fun v => ?_⟩
  have h1 : ‖∫ x, v x i * v x j * c x ∂cell L‖ ≤ ∫ x, ‖v x i * v x j * c x‖ ∂cell L :=
    norm_integral_le_integral_norm _
  have hint : Integrable (fun x => ‖v x‖ * ‖v x‖) (cell L) :=
    (Lp.memLp v).norm.integrable_mul (Lp.memLp v).norm
  have h2 : ∫ x, ‖v x i * v x j * c x‖ ∂cell L ≤ ∫ x, C * (‖v x‖ * ‖v x‖) ∂cell L := by
    refine integral_mono_ae (integrable_coord_mul_coord_mul v v i j hc).norm
      (hint.const_mul C) ?_
    filter_upwards [hC] with x hcx
    rw [norm_mul, norm_mul]
    calc ‖v x i‖ * ‖v x j‖ * ‖c x‖
        ≤ (‖v x‖ * ‖v x‖) * C :=
          mul_le_mul
            (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j)
              (norm_nonneg _) (norm_nonneg _))
            hcx (norm_nonneg _) (by positivity)
      _ = C * (‖v x‖ * ‖v x‖) := mul_comm _ _
  calc ‖∫ x, v x i * v x j * c x ∂cell L‖
      ≤ ∫ x, C * (‖v x‖ * ‖v x‖) ∂cell L := h1.trans h2
    _ = C * ∫ x, ‖v x‖ * ‖v x‖ ∂cell L := integral_const_mul C _
    _ ≤ C * (‖v‖ * ‖v‖) := mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le v v) hC0
    _ = C * ‖v‖ ^ 2 := by ring

private lemma continuous_quadratic_functional {L : ℝ} (i j : Fin 2) {c : Plane → ℝ}
    (hc : Continuous c) : Continuous (fun v : State L => ∫ x, v x i * v x j * c x ∂cell L) := by
  obtain ⟨C, hC0, hC⟩ := ae_norm_le_of_continuous (L := L) hc
  have hlip : ∀ v w : State L,
      ‖(∫ x, v x i * v x j * c x ∂cell L) - (∫ x, w x i * w x j * c x ∂cell L)‖ ≤
        C * (‖v‖ + ‖w‖) * ‖v - w‖ := by
    intro v w
    rw [← integral_sub (integrable_coord_mul_coord_mul v v i j hc)
      (integrable_coord_mul_coord_mul w w i j hc)]
    have h1 : ‖∫ x, (v x i * v x j * c x - w x i * w x j * c x) ∂cell L‖ ≤
        ∫ x, ‖v x i * v x j * c x - w x i * w x j * c x‖ ∂cell L :=
      norm_integral_le_integral_norm _
    have hint1 : Integrable (fun x => ‖(v - w) x‖ * ‖v x‖) (cell L) :=
      (Lp.memLp (v - w)).norm.integrable_mul (Lp.memLp v).norm
    have hint2 : Integrable (fun x => ‖w x‖ * ‖(v - w) x‖) (cell L) :=
      (Lp.memLp w).norm.integrable_mul (Lp.memLp (v - w)).norm
    have h2 : ∫ x, ‖v x i * v x j * c x - w x i * w x j * c x‖ ∂cell L ≤
        ∫ x, C * (‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖) ∂cell L := by
      refine integral_mono_ae ?_ (hint1.add hint2 |>.const_mul C) ?_
      · exact ((integrable_coord_mul_coord_mul v v i j hc).sub
          (integrable_coord_mul_coord_mul w w i j hc)).norm
      · filter_upwards [hC, Lp.coeFn_sub v w] with x hcx hsub
        have hsubi : v x i - w x i = (v - w) x i := by rw [hsub, Pi.sub_apply, Pi.sub_apply]
        have hsubj : v x j - w x j = (v - w) x j := by rw [hsub, Pi.sub_apply, Pi.sub_apply]
        have halg : v x i * v x j * c x - w x i * w x j * c x =
            ((v - w) x i * v x j + w x i * (v - w) x j) * c x := by
          rw [← hsubi, ← hsubj]; ring
        rw [halg, norm_mul]
        have htri : ‖(v - w) x i * v x j + w x i * (v - w) x j‖ ≤
            ‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖ := by
          calc ‖(v - w) x i * v x j + w x i * (v - w) x j‖
              ≤ ‖(v - w) x i * v x j‖ + ‖w x i * (v - w) x j‖ := norm_add_le _ _
            _ = ‖(v - w) x i‖ * ‖v x j‖ + ‖w x i‖ * ‖(v - w) x j‖ := by rw [norm_mul, norm_mul]
            _ ≤ ‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖ :=
                add_le_add
                  (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j) (norm_nonneg _) (norm_nonneg _))
                  (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j) (norm_nonneg _) (norm_nonneg _))
        calc ‖(v - w) x i * v x j + w x i * (v - w) x j‖ * ‖c x‖
            ≤ (‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖) * C :=
              mul_le_mul htri hcx (norm_nonneg _) (by positivity)
          _ = C * (‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖) := mul_comm _ _
    calc ‖∫ x, (v x i * v x j * c x - w x i * w x j * c x) ∂cell L‖
        ≤ ∫ x, C * (‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖) ∂cell L := h1.trans h2
      _ = C * ((∫ x, ‖(v - w) x‖ * ‖v x‖ ∂cell L) + (∫ x, ‖w x‖ * ‖(v - w) x‖ ∂cell L)) := by
          rw [integral_const_mul, integral_add hint1 hint2]
      _ ≤ C * (‖v - w‖ * ‖v‖ + ‖w‖ * ‖v - w‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (integral_norm_mul_norm_le (v - w) v) (integral_norm_mul_norm_le w (v - w))) hC0
      _ = C * (‖v‖ + ‖w‖) * ‖v - w‖ := by ring
  rw [Metric.continuous_iff]
  intro v ε hε
  let M : ℝ := C * (2 * ‖v‖ + 1) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun w hw => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw
  have hw1 : ‖w - v‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : ‖w - v‖ < ε / M := lt_of_lt_of_le hw (min_le_right _ _)
  have hwnorm : ‖w‖ ≤ ‖v‖ + 1 := (norm_le_norm_sub_add w v).trans (by linarith)
  calc ‖(∫ x, w x i * w x j * c x ∂cell L) - (∫ x, v x i * v x j * c x ∂cell L)‖
      ≤ C * (‖w‖ + ‖v‖) * ‖w - v‖ := hlip w v
    _ ≤ C * (2 * ‖v‖ + 1) * ‖w - v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0) (norm_nonneg _)
    _ ≤ M * ‖w - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hw2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

private lemma rhs_spatial_split {L : ℝ} (ν : ℝ) (ψ : Plane → Plane) (hψ : IsTestField L ψ)
    (v f : State L) :
    rhsSpatial ν ψ (v, f) =
    ∑ i : Fin 2,
      (ν * (∫ x, v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) ∂cell L) +
        (∑ j : Fin 2, ∫ x, v x i * v x j * coordDeriv j (fun y ↦ ψ y i) x ∂cell L) +
        (∫ x, f x i * ψ x i ∂cell L)) := by
  unfold rhsSpatial
  dsimp only
  have hψ_cont : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : Plane => ψ y i) := fun i =>
    (contDiff_apply ℝ ℝ i).comp hψ.1
  have hd_cont : ∀ i j : Fin 2, Continuous (coordDeriv j (fun y => ψ y i)) := fun i j =>
    (contDiff_coordDeriv (hψ_cont i) j).continuous
  have hdd_cont : ∀ i : Fin 2,
      Continuous (fun x => ∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y => ψ y i)) x) :=
    fun i => continuous_finsetSum _ fun j _ =>
      (contDiff_coordDeriv (contDiff_coordDeriv (hψ_cont i) j) j).continuous
  have h1_int : ∀ i : Fin 2, Integrable (fun x =>
      ν * v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x)) (cell L) := by
    intro i
    have heq : (fun x =>
        ν * v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x)) =
        (fun x => ν * (v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x))) := by
      ext x; ring
    rw [heq]
    exact (integrable_coord_mul v i (hdd_cont i)).const_mul ν
  have h2_int : ∀ i : Fin 2, Integrable (fun x =>
      ∑ j : Fin 2, v x i * v x j * coordDeriv j (fun y ↦ ψ y i) x) (cell L) := fun i =>
    integrable_finsetSum _ fun j _ => integrable_coord_mul_coord_mul v v i j (hd_cont i j)
  have h3_int : ∀ i : Fin 2, Integrable (fun x => f x i * ψ x i) (cell L) := fun i =>
    integrable_coord_mul f i (hψ_cont i).continuous
  have h12_int : ∀ i : Fin 2, Integrable (fun x =>
      ν * v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) +
      (∑ j : Fin 2, v x i * v x j * coordDeriv j (fun y ↦ ψ y i) x)) (cell L) := fun i =>
    (h1_int i).add (h2_int i)
  have h123_int : ∀ i : Fin 2, Integrable (fun x =>
      ν * v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) +
      (∑ j : Fin 2, v x i * v x j * coordDeriv j (fun y ↦ ψ y i) x) +
      f x i * ψ x i) (cell L) := fun i =>
    (h12_int i).add (h3_int i)
  rw [integral_finsetSum _ fun i _ => h123_int i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (h12_int i) (h3_int i), integral_add (h1_int i) (h2_int i)]
  have h1' : (∫ x, ν * v x i *
      (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) ∂cell L) =
      ν * ∫ x, v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) ∂cell L := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [h1', integral_finsetSum _ fun j _ => integrable_coord_mul_coord_mul v v i j (hd_cont i j)]

private lemma continuous_rhs_spatial {L : ℝ} (ν : ℝ) (ψ : Plane → Plane) (hψ : IsTestField L ψ) :
    Continuous (rhsSpatial (L := L) ν ψ) := by
  have heq : rhsSpatial (L := L) ν ψ =
      fun p : State L × State L =>
        ∑ i : Fin 2,
          (ν * (∫ x, p.1 x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) ∂cell L) +
            (∑ j : Fin 2, ∫ x, p.1 x i * p.1 x j * coordDeriv j (fun y ↦ ψ y i) x ∂cell L) +
            (∫ x, p.2 x i * ψ x i ∂cell L)) := by
    ext ⟨v, f⟩
    exact rhs_spatial_split ν ψ hψ v f
  rw [heq]
  have hψ_cont : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : Plane => ψ y i) := fun i =>
    (contDiff_apply ℝ ℝ i).comp hψ.1
  have hd_cont : ∀ i j : Fin 2, Continuous (coordDeriv j (fun y => ψ y i)) := fun i j =>
    (contDiff_coordDeriv (hψ_cont i) j).continuous
  have hdd_cont : ∀ i : Fin 2,
      Continuous (fun x => ∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y => ψ y i)) x) :=
    fun i => continuous_finsetSum _ fun j _ =>
      (contDiff_coordDeriv (contDiff_coordDeriv (hψ_cont i) j) j).continuous
  refine continuous_finsetSum _ fun i _ => ?_
  refine ((continuous_const.mul ((continuous_linear_functional i (hdd_cont i)).comp continuous_fst)).add
    (continuous_finsetSum _ fun j _ =>
      (continuous_quadratic_functional i j (hd_cont i j)).comp continuous_fst)).add
    ((continuous_linear_functional i (hψ_cont i).continuous).comp continuous_snd)

private lemma rhs_spatial_bound {L : ℝ} (ν : ℝ) (ψ : Plane → Plane) (hψ : IsTestField L ψ)
    (M Mf : ℝ) (hM : 0 ≤ M) (hMf : 0 ≤ Mf) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v f : State L, ‖v‖ ≤ M → ‖f‖ ≤ Mf → ‖rhsSpatial ν ψ (v, f)‖ ≤ B := by
  have hψ_cont : ∀ i : Fin 2, ContDiff ℝ ⊤ (fun y : Plane => ψ y i) := fun i =>
    (contDiff_apply ℝ ℝ i).comp hψ.1
  have hd_cont : ∀ i j : Fin 2, Continuous (coordDeriv j (fun y => ψ y i)) := fun i j =>
    (contDiff_coordDeriv (hψ_cont i) j).continuous
  have hdd_cont : ∀ i : Fin 2,
      Continuous (fun x => ∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y => ψ y i)) x) :=
    fun i => continuous_finsetSum _ fun j _ =>
      (contDiff_coordDeriv (contDiff_coordDeriv (hψ_cont i) j) j).continuous
  have hlin1 : ∀ i : Fin 2, ∃ K ≥ 0, ∀ v : State L,
      ‖∫ x, v x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) ∂cell L‖ ≤ K * ‖v‖ :=
    fun i => by
      obtain ⟨K, hK0, _, hb⟩ := linear_functional_bound (L := L) i (hdd_cont i)
      exact ⟨K, hK0, hb⟩
  have hlin2 : ∀ i : Fin 2, ∃ K ≥ 0, ∀ f : State L,
      ‖∫ x, f x i * ψ x i ∂cell L‖ ≤ K * ‖f‖ :=
    fun i => by
      obtain ⟨K, hK0, _, hb⟩ := linear_functional_bound (L := L) i (hψ_cont i).continuous
      exact ⟨K, hK0, hb⟩
  have hquad : ∀ i j : Fin 2, ∃ C ≥ 0, ∀ v : State L,
      ‖∫ x, v x i * v x j * coordDeriv j (fun y ↦ ψ y i) x ∂cell L‖ ≤ C * ‖v‖ ^ 2 :=
    fun i j => quadratic_functional_bound (L := L) i j (hd_cont i j)
  choose K1 hK1_0 hK1 using hlin1
  choose K2 hK2_0 hK2 using hlin2
  choose Cq hCq_0 hCq using hquad
  refine ⟨∑ i : Fin 2, (|ν| * (K1 i * M) + (∑ j : Fin 2, Cq i j * M ^ 2) + K2 i * Mf), ?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ => add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (abs_nonneg ν) (mul_nonneg (hK1_0 i) hM)
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hCq_0 i j) (sq_nonneg M)
    · exact mul_nonneg (hK2_0 i) hMf
  · intro v f hv hf
    rw [rhs_spatial_split ν ψ hψ v f]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hK1 i v).trans (mul_le_mul_of_nonneg_left hv (hK1_0 i))) (abs_nonneg ν)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (hCq i j v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (hCq_0 i j))
    · exact (hK2 i f).trans (mul_le_mul_of_nonneg_left hf (hK2_0 i))

private lemma lhsVal_eq_sub {L : ℝ} (ψ : Plane → Plane) (hψ : IsTestField L ψ) (v w : State L) :
    lhsVal ψ (v, w) =
      ∑ i : Fin 2, ((∫ x, v x i * ψ x i ∂cell L) - (∫ x, w x i * ψ x i ∂cell L)) := by
  unfold lhsVal
  dsimp only
  have hψ_cont : ∀ i : Fin 2, Continuous (fun y : Plane => ψ y i) := fun i =>
    ((contDiff_apply ℝ ℝ i).comp hψ.1).continuous
  have hint : ∀ i : Fin 2, Integrable (fun x => (v x i - w x i) * ψ x i) (cell L) := fun i => by
    have : (fun x => (v x i - w x i) * ψ x i) = (fun x => v x i * ψ x i - w x i * ψ x i) := by
      ext x; ring
    rw [this]
    exact (integrable_coord_mul v i (hψ_cont i)).sub (integrable_coord_mul w i (hψ_cont i))
  rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun x => (v x i - w x i) * ψ x i) = (fun x => v x i * ψ x i - w x i * ψ x i) := by
    ext x; ring
  rw [this, integral_sub (integrable_coord_mul v i (hψ_cont i)) (integrable_coord_mul w i (hψ_cont i))]

private lemma continuous_lhs {L : ℝ} (ψ : Plane → Plane) (hψ : IsTestField L ψ) :
    Continuous (lhsVal (L := L) ψ) := by
  have hψ_cont : ∀ i : Fin 2, Continuous (fun y : Plane => ψ y i) := fun i =>
    ((contDiff_apply ℝ ℝ i).comp hψ.1).continuous
  have heq : lhsVal (L := L) ψ =
      fun p : State L × State L =>
        ∑ i : Fin 2, ((∫ x, p.1 x i * ψ x i ∂cell L) - (∫ x, p.2 x i * ψ x i ∂cell L)) := by
    ext ⟨v, w⟩
    exact lhsVal_eq_sub ψ hψ v w
  rw [heq]
  refine continuous_finsetSum _ fun i _ =>
    ((continuous_linear_functional i (hψ_cont i)).comp continuous_fst).sub
      ((continuous_linear_functional i (hψ_cont i)).comp continuous_snd)

private lemma isTestField_sub {L : ℝ} {ψ₁ ψ₂ : Plane → Plane}
    (h₁ : IsTestField L ψ₁) (h₂ : IsTestField L ψ₂) : IsTestField L (ψ₁ - ψ₂) := by
  refine ⟨h₁.1.sub h₂.1, ?_, ?_, ?_⟩
  · intro x j
    simp [Pi.sub_apply, h₁.2.1 x j, h₂.2.1 x j]
  · intro x
    have hcd : ∀ j : Fin 2,
        coordDeriv j (fun y => (ψ₁ - ψ₂) y j) x =
          coordDeriv j (fun y => ψ₁ y j) x - coordDeriv j (fun y => ψ₂ y j) x := by
      intro j
      unfold coordDeriv
      have hd1 : DifferentiableAt ℝ (fun y => ψ₁ y j) x :=
        ((contDiff_apply ℝ ℝ j).comp h₁.1).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (fun y => ψ₂ y j) x :=
        ((contDiff_apply ℝ ℝ j).comp h₂.1).differentiable (by simp) x
      have heq : (fun y => (ψ₁ - ψ₂) y j) = (fun y => ψ₁ y j) - (fun y => ψ₂ y j) := rfl
      rw [heq, fderiv_sub hd1 hd2, ContinuousLinearMap.coe_sub', Pi.sub_apply]
    simp_rw [hcd]
    rw [Finset.sum_sub_distrib, h₁.2.2.1 x, h₂.2.2.1 x, sub_self]
  · have hi1 : Integrable ψ₁ (cell L) :=
      h₁.1.continuous.continuousOn.integrableOn_compact isCompact_Icc
    have hi2 : Integrable ψ₂ (cell L) :=
      h₂.1.continuous.continuousOn.integrableOn_compact isCompact_Icc
    change ∫ x, (ψ₁ x - ψ₂ x) ∂cell L = 0
    rw [integral_sub hi1 hi2, h₁.2.2.2, h₂.2.2.2, sub_self]

private lemma solenoidal_sub {L : ℝ} {v w : State L}
    (hv : v ∈ Solenoidal L) (hw : w ∈ Solenoidal L) : v - w ∈ Solenoidal L := by
  let T : Set (State L) :=
    {z | ∃ ψ : Plane → Plane, IsTestField L ψ ∧ ∃ h : MemLp ψ 2 (cell L), z = h.toLp ψ}
  have hsub_T : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ T := by
    rintro a ⟨ψ₁, hψ₁, hm₁, rfl⟩ b ⟨ψ₂, hψ₂, hm₂, rfl⟩
    refine ⟨ψ₁ - ψ₂, isTestField_sub hψ₁ hψ₂, hm₁.sub hm₂, ?_⟩
    exact (hm₁.toLp_sub hm₂).symm
  have hvw : (v, w) ∈ closure (T ×ˢ T) := by
    rw [closure_prod_eq]
    exact ⟨hv, hw⟩
  have hmem : (fun p : State L × State L => p.1 - p.2) (v, w) ∈
      closure ((fun p : State L × State L => p.1 - p.2) '' (T ×ˢ T)) :=
    image_closure_subset_closure_image continuous_sub ⟨(v, w), hvw, rfl⟩
  have hsub_img : (fun p : State L × State L => p.1 - p.2) '' (T ×ˢ T) ⊆ T := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact hsub_T a ha b hb
  exact closure_mono hsub_img hmem

private lemma continuous_inner_state {L : ℝ} (z : State L) :
    Continuous (fun w : State L => ∫ x, ∑ i : Fin 2, z x i * w x i ∂cell L) := by
  have hint : ∀ w : State L, ∀ i : Fin 2, Integrable (fun x => z x i * w x i) (cell L) :=
    fun w i => (memLp_coord z i).integrable_mul (memLp_coord w i)
  have hlip : ∀ w₁ w₂ : State L,
      ‖(∫ x, ∑ i : Fin 2, z x i * w₁ x i ∂cell L) -
        (∫ x, ∑ i : Fin 2, z x i * w₂ x i ∂cell L)‖ ≤ 2 * ‖z‖ * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    rw [integral_finsetSum _ fun i _ => hint w₁ i, integral_finsetSum _ fun i _ => hint w₂ i,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin 2,
        ‖(∫ x, z x i * w₁ x i ∂cell L) - (∫ x, z x i * w₂ x i ∂cell L)‖ ≤ ‖z‖ * ‖w₁ - w₂‖ := by
      intro i
      rw [← integral_sub (hint w₁ i) (hint w₂ i)]
      have h1 : ‖∫ x, (z x i * w₁ x i - z x i * w₂ x i) ∂cell L‖ ≤
          ∫ x, ‖z x i * w₁ x i - z x i * w₂ x i‖ ∂cell L := norm_integral_le_integral_norm _
      have h2 : ∫ x, ‖z x i * w₁ x i - z x i * w₂ x i‖ ∂cell L ≤
          ∫ x, ‖z x‖ * ‖(w₁ - w₂) x‖ ∂cell L := by
        refine integral_mono_ae ((hint w₁ i).sub (hint w₂ i)).norm
          ((Lp.memLp z).norm.integrable_mul (Lp.memLp (w₁ - w₂)).norm) ?_
        filter_upwards [Lp.coeFn_sub w₁ w₂] with x hsub
        have hsubi : w₁ x i - w₂ x i = (w₁ - w₂) x i := by rw [hsub, Pi.sub_apply, Pi.sub_apply]
        rw [← mul_sub, hsubi, norm_mul]
        exact mul_le_mul (norm_le_pi_norm (z x) i) (norm_le_pi_norm ((w₁ - w₂) x) i)
          (norm_nonneg _) (norm_nonneg _)
      exact (h1.trans h2).trans (integral_norm_mul_norm_le z (w₁ - w₂))
    calc ∑ i : Fin 2, ‖(∫ x, z x i * w₁ x i ∂cell L) - (∫ x, z x i * w₂ x i ∂cell L)‖
        ≤ ∑ _i : Fin 2, (‖z‖ * ‖w₁ - w₂‖) := Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * ‖z‖ * ‖w₁ - w₂‖ := by simp; ring
  rw [Metric.continuous_iff]
  intro w ε hε
  let K : ℝ := 2 * ‖z‖ + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun w' hw' => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw'
  calc ‖(∫ x, ∑ i : Fin 2, z x i * w' x i ∂cell L) -
        (∫ x, ∑ i : Fin 2, z x i * w x i ∂cell L)‖
      ≤ 2 * ‖z‖ * ‖w' - w‖ := hlip w' w
    _ ≤ K * ‖w' - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hw' hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma solenoidal_eq_zero_of_orthogonal {L : ℝ} {z : State L} (hz : z ∈ Solenoidal L)
    (horth : ∀ ψ : Plane → Plane, IsTestField L ψ → ∫ x, ∑ i : Fin 2, z x i * ψ x i ∂cell L = 0) :
    z = 0 := by
  let g : State L → ℝ := fun w => ∫ x, ∑ i : Fin 2, z x i * w x i ∂cell L
  have hg_cont : Continuous g := continuous_inner_state z
  have hT_zero : {w : State L | ∃ ψ : Plane → Plane, IsTestField L ψ ∧
      ∃ h : MemLp ψ 2 (cell L), w = h.toLp ψ} ⊆ {w : State L | g w = 0} := by
    rintro w ⟨ψ, hψ, hm, rfl⟩
    change ∫ x, ∑ i : Fin 2, z x i * (hm.toLp ψ) x i ∂cell L = 0
    have hae : (fun x => ∑ i : Fin 2, z x i * (hm.toLp ψ) x i) =ᵐ[cell L]
        (fun x => ∑ i : Fin 2, z x i * ψ x i) := by
      filter_upwards [hm.coeFn_toLp] with x hx
      simp [hx]
    rw [integral_congr_ae hae]
    exact horth ψ hψ
  have hgz : g z = 0 :=
    closure_minimal hT_zero (isClosed_eq hg_cont continuous_const) hz
  have hnonneg : 0 ≤ᵐ[cell L] fun x => ∑ i : Fin 2, z x i * z x i :=
    Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (z x i)
  have hint : Integrable (fun x => ∑ i : Fin 2, z x i * z x i) (cell L) :=
    integrable_finsetSum _ fun i _ => (memLp_coord z i).integrable_mul (memLp_coord z i)
  have hzero_ae : (fun x => ∑ i : Fin 2, z x i * z x i) =ᵐ[cell L] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hgz
  apply Lp.ext
  filter_upwards [hzero_ae, Lp.coeFn_zero Plane 2 (cell L)] with x hx hz0
  rw [hz0]
  ext i
  simp only [Pi.zero_apply]
  have hsum0 : z x 0 * z x 0 + z x 1 * z x 1 = 0 := by
    simpa [Fin.sum_univ_two] using hx
  fin_cases i
  · change z x 0 = 0; nlinarith
  · change z x 1 = 0; nlinarith

private lemma compact_weak_to_strong {L : ℝ} {K : Set (State L)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset ({ψ : Plane → Plane // IsTestField L ψ} × ℕ)) (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ v ∈ K ∩ Solenoidal L, ∀ w ∈ K ∩ Solenoidal L,
        (∀ p ∈ I, ‖lhsVal p.1.1 (v, w)‖ < δ₀) → dist v w < ε := by
  let K' : Set (State L) := K ∩ Solenoidal L
  have hK' : IsCompact K' := hK.inter_right isClosed_closure
  let D : Set (State L × State L) := (K' ×ˢ K') ∩ {p | ε ≤ dist p.1 p.2}
  have hD : IsCompact D := (hK'.prod hK').inter_right (isClosed_le continuous_const continuous_dist)
  let U : {ψ : Plane → Plane // IsTestField L ψ} × ℕ → Set (State L × State L) :=
    fun p => {q | (1 : ℝ) / ((p.2 : ℝ) + 1) < ‖lhsVal p.1.1 q‖}
  have hU_open : ∀ p, IsOpen (U p) := fun p =>
    isOpen_lt continuous_const (continuous_lhs p.1.1 p.1.2).norm
  have hcover : D ⊆ ⋃ p, U p := by
    rintro ⟨v, w⟩ ⟨⟨hv, hw⟩, hdist⟩
    change ε ≤ dist v w at hdist
    have hne : v - w ≠ 0 := by
      intro h0
      have hvw : v = w := sub_eq_zero.mp h0
      rw [hvw, dist_self] at hdist
      linarith
    have hvw_sol : v - w ∈ Solenoidal L := solenoidal_sub hv.2 hw.2
    have hex : ∃ ψ : Plane → Plane, IsTestField L ψ ∧ lhsVal ψ (v, w) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      refine solenoidal_eq_zero_of_orthogonal hvw_sol fun ψ hψ => ?_
      have h0 : lhsVal ψ (v, w) = 0 := hall ψ hψ
      have hae : (fun x => ∑ i : Fin 2, (v - w) x i * ψ x i) =ᵐ[cell L]
          (fun x => ∑ i : Fin 2, (v x i - w x i) * ψ x i) := by
        filter_upwards [Lp.coeFn_sub v w] with x hx
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hx, Pi.sub_apply, Pi.sub_apply]
      rw [integral_congr_ae hae]
      exact h0
    obtain ⟨ψ, hψ, hne0⟩ := hex
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hne0)
    exact Set.mem_iUnion.mpr ⟨(⟨ψ, hψ⟩, k), hk⟩
  obtain ⟨I, hI⟩ := hD.elim_finite_subcover U hU_open hcover
  let N : ℕ := I.sup Prod.snd
  let δ₀ : ℝ := (1 : ℝ) / ((N : ℝ) + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨I, δ₀, hδ₀, fun v hv w hw hsmall => ?_⟩
  by_contra hge
  push Not at hge
  have hmemD : (v, w) ∈ D := ⟨⟨hv, hw⟩, hge⟩
  have hmemU := hI hmemD
  simp only [Set.mem_iUnion] at hmemU
  obtain ⟨p, hpI, hlt⟩ := hmemU
  change (1 : ℝ) / ((p.2 : ℝ) + 1) < ‖lhsVal p.1.1 (v, w)‖ at hlt
  have hp_le : p.2 ≤ N := Finset.le_sup (f := Prod.snd) hpI
  have hδ_le : δ₀ ≤ (1 : ℝ) / ((p.2 : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.add_le_add_right hp_le 1
  have hlt' := hsmall p hpI
  linarith

end OMA.P_mo_157746_R1_H2_R2_H2

open OMA.P_mo_157746_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_157746_R1_H2_R2.H2 := by
  intro L ν _ _ f f₀ u hf hsol ⟨K, hK_comp, huK⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.isBounded.subset_closedBall (0 : State L)
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hu_norm : ∀ j t, ‖u j t‖ ≤ M := fun j t => by
    have hmem : u j t ∈ Metric.closedBall (0 : State L) M₀ := hM₀ (huK j t)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  have hf_bdd : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ j, ‖(f j).1‖ ≤ Mf := by
    have hf_tend : Tendsto (fun j => (f j).1) atTop (𝓝 f₀.1) :=
      continuous_subtype_val.continuousAt.tendsto.comp hf
    have hf_ev : ∀ᶠ j in atTop, ‖(f j).1‖ ≤ ‖f₀.1‖ + 1 :=
      (hf_tend.norm.eventually (gt_mem_nhds (lt_add_one ‖f₀.1‖))).mono fun _ hj => hj.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp hf_ev
    refine ⟨(‖f₀.1‖ + 1) + ∑ j ∈ Finset.range N, ‖(f j).1‖, by positivity, fun j => ?_⟩
    by_cases hj : N ≤ j
    · have h1 := hN j hj
      have h2 : 0 ≤ ∑ i ∈ Finset.range N, ‖(f i).1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    · push Not at hj
      have h1 : ‖(f j).1‖ ≤ ∑ i ∈ Finset.range N, ‖(f i).1‖ :=
        Finset.single_le_sum (f := fun i => ‖(f i).1‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.mpr hj)
      have h2 : 0 ≤ ‖f₀.1‖ + 1 := by positivity
      linarith
  obtain ⟨Mf, hMf0, hf_norm⟩ := hf_bdd
  have hweak_lip : ∀ (ψ : Plane → Plane) (hψ : IsTestField L ψ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j (s t : ℝ≥0), ‖lhsVal ψ (u j t, u j s)‖ ≤ B * dist t s := by
    intro ψ hψ
    obtain ⟨B, hB0, hB⟩ := rhs_spatial_bound (L := L) ν ψ hψ M Mf hM0 hMf0
    refine ⟨B, hB0, fun j s t => ?_⟩
    have ht_eq := (hsol j).2 t ψ hψ
    have hs_eq := (hsol j).2 s ψ hψ
    have hlhs_diff : lhsVal ψ (u j t, u j s) =
        lhsVal ψ (u j t, u j 0) - lhsVal ψ (u j s, u j 0) := by
      rw [lhsVal_eq_sub ψ hψ (u j t) (u j s), lhsVal_eq_sub ψ hψ (u j t) (u j 0),
        lhsVal_eq_sub ψ hψ (u j s) (u j 0), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    let g : ℝ → ℝ := fun τ => rhsSpatial ν ψ (u j τ.toNNReal, (f j).1)
    have hg_cont : Continuous g :=
      (continuous_rhs_spatial ν ψ hψ).comp
        (((u j).continuous.comp continuous_real_toNNReal).prodMk continuous_const)
    have hsub_int : (∫ τ in (0 : ℝ)..(t : ℝ), g τ) - (∫ τ in (0 : ℝ)..(s : ℝ), g τ) =
        ∫ τ in (s : ℝ)..(t : ℝ), g τ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0 : ℝ))
        (b := (s : ℝ)) (c := (t : ℝ))
        (hg_cont.intervalIntegrable (μ := volume) 0 (s : ℝ))
        (hg_cont.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
      linarith
    have hval_eq : lhsVal ψ (u j t, u j s) = ∫ τ in (s : ℝ)..(t : ℝ), g τ := by
      rw [hlhs_diff]
      change lhsVal ψ (u j t, u j 0) - lhsVal ψ (u j s, u j 0) = _
      have ht' : lhsVal ψ (u j t, u j 0) = ∫ τ in (0 : ℝ)..(t : ℝ), g τ := ht_eq
      have hs' : lhsVal ψ (u j s, u j 0) = ∫ τ in (0 : ℝ)..(s : ℝ), g τ := hs_eq
      rw [ht', hs', hsub_int]
    rw [hval_eq]
    have hbound : ‖∫ τ in (s : ℝ)..(t : ℝ), g τ‖ ≤ B * |(t : ℝ) - (s : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ =>
        hB (u j τ.toNNReal) (f j).1 (hu_norm j τ.toNNReal) (hf_norm j)
    simpa [NNReal.dist_eq, abs_sub_comm] using hbound
  intro t₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨I, δ₀, hδ₀, hsep⟩ := compact_weak_to_strong hK_comp hε
  choose B hB0 hBlip using fun p : {ψ : Plane → Plane // IsTestField L ψ} => hweak_lip p.1 p.2
  let Bsum : ℝ := ∑ p ∈ I, B p.1
  have hBsum0 : 0 ≤ Bsum := Finset.sum_nonneg fun p _ => hB0 p.1
  refine ⟨δ₀ / (Bsum + 1), div_pos hδ₀ (by linarith), fun t ht j => ?_⟩
  have hv : u j t₀ ∈ K ∩ Solenoidal L := ⟨huK j t₀, (hsol j).1 t₀⟩
  have hw : u j t ∈ K ∩ Solenoidal L := ⟨huK j t, (hsol j).1 t⟩
  refine hsep (u j t₀) hv (u j t) hw fun p hpI => ?_
  have hBp_le : B p.1 ≤ Bsum :=
    Finset.single_le_sum (fun q _ => hB0 q.1) hpI
  have hdt : dist t₀ t < δ₀ / (Bsum + 1) := by rwa [dist_comm]
  calc ‖lhsVal p.1.1 (u j t₀, u j t)‖
      ≤ B p.1 * dist t₀ t := by
        simpa [dist_comm] using hBlip p.1 j t t₀
    _ ≤ Bsum * dist t₀ t := mul_le_mul_of_nonneg_right hBp_le dist_nonneg
    _ ≤ Bsum * (δ₀ / (Bsum + 1)) := mul_le_mul_of_nonneg_left hdt.le hBsum0
    _ < (Bsum + 1) * (δ₀ / (Bsum + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hδ₀ (by linarith))
    _ = δ₀ := mul_div_cancel₀ δ₀ (by linarith)
