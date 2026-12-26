import OMAReductions.R_mo_157746_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_157746 Filter Topology MeasureTheory
open scoped BigOperators NNReal

namespace OMA.P_mo_157746_R1_H1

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
      (∀ v w : State L,
        ‖(∫ x, v x i * v x j * c x ∂cell L) - (∫ x, w x i * w x j * c x ∂cell L)‖ ≤
          C * (‖v‖ + ‖w‖) * ‖v - w‖) ∧
      (∀ v : State L, ‖∫ x, v x i * v x j * c x ∂cell L‖ ≤ C * ‖v‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := ae_norm_le_of_continuous (L := L) hc
  refine ⟨C, hC0, ?_, ?_⟩
  · intro v w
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
      refine integral_mono_ae ?_ ?_ ?_
      · exact ((integrable_coord_mul_coord_mul v v i j hc).sub
          (integrable_coord_mul_coord_mul w w i j hc)).norm
      · exact (hint1.add hint2).const_mul C
      · filter_upwards [hC, Lp.coeFn_sub v w] with x hcx hsub
        have hsubi : v x i - w x i = (v - w) x i := by
          rw [hsub, Pi.sub_apply, Pi.sub_apply]
        have hsubj : v x j - w x j = (v - w) x j := by
          rw [hsub, Pi.sub_apply, Pi.sub_apply]
        have halg : v x i * v x j * c x - w x i * w x j * c x =
            ((v - w) x i * v x j + w x i * (v - w) x j) * c x := by
          rw [← hsubi, ← hsubj]; ring
        rw [halg, norm_mul]
        have htri : ‖(v - w) x i * v x j + w x i * (v - w) x j‖ ≤
            ‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖ := by
          calc ‖(v - w) x i * v x j + w x i * (v - w) x j‖
              ≤ ‖(v - w) x i * v x j‖ + ‖w x i * (v - w) x j‖ := norm_add_le _ _
            _ = ‖(v - w) x i‖ * ‖v x j‖ + ‖w x i‖ * ‖(v - w) x j‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ ‖(v - w) x‖ * ‖v x‖ + ‖w x‖ * ‖(v - w) x‖ :=
                add_le_add
                  (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j)
                    (norm_nonneg _) (norm_nonneg _))
                  (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j)
                    (norm_nonneg _) (norm_nonneg _))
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
            (add_le_add (integral_norm_mul_norm_le (v - w) v)
              (integral_norm_mul_norm_le w (v - w))) hC0
      _ = C * (‖v‖ + ‖w‖) * ‖v - w‖ := by ring
  · intro v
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
  obtain ⟨C, hC0, hlip, _⟩ := quadratic_functional_bound (L := L) i j hc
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
    _ ≤ C * (2 * ‖v‖ + 1) * ‖w - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) hC0
    _ ≤ M * ‖w - v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith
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
    (M Mf : ℝ) :
    ∃ B : ℝ, ∀ v f : State L, ‖v‖ ≤ M → ‖f‖ ≤ Mf → ‖rhsSpatial ν ψ (v, f)‖ ≤ B := by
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
    fun i j => by
      obtain ⟨C, hC0, _, hb⟩ := quadratic_functional_bound (L := L) i j (hd_cont i j)
      exact ⟨C, hC0, hb⟩
  choose K1 hK1_0 hK1 using hlin1
  choose K2 hK2_0 hK2 using hlin2
  choose Cq hCq_0 hCq using hquad
  refine ⟨∑ i : Fin 2, (|ν| * (K1 i * M) + (∑ j : Fin 2, Cq i j * M ^ 2) + K2 i * Mf), ?_⟩
  intro v f hv hf
  rw [rhs_spatial_split ν ψ hψ v f]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hK1 i v).trans (mul_le_mul_of_nonneg_left hv (hK1_0 i))) (abs_nonneg ν)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (hCq i j v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (hCq_0 i j))
  · exact (hK2 i f).trans (mul_le_mul_of_nonneg_left hf (hK2_0 i))

private lemma continuous_lhs {L : ℝ} (ψ : Plane → Plane) (hψ : IsTestField L ψ) :
    Continuous (lhsVal (L := L) ψ) := by
  have hψ_cont : ∀ i : Fin 2, Continuous (fun y : Plane => ψ y i) := fun i =>
    ((contDiff_apply ℝ ℝ i).comp hψ.1).continuous
  have heq : lhsVal (L := L) ψ =
      fun p : State L × State L =>
        ∑ i : Fin 2, ((∫ x, p.1 x i * ψ x i ∂cell L) - (∫ x, p.2 x i * ψ x i ∂cell L)) := by
    ext ⟨v, w⟩
    unfold lhsVal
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
  rw [heq]
  refine continuous_finsetSum _ fun i _ =>
    ((continuous_linear_functional i (hψ_cont i)).comp continuous_fst).sub
      ((continuous_linear_functional i (hψ_cont i)).comp continuous_snd)

end OMA.P_mo_157746_R1_H1

open OMA.P_mo_157746_R1_H1

theorem OMA.solution : OMA.R_mo_157746_R1.H1 := by
  intro L ν _ _ f f₀ u u₀ hf hu hsol
  constructor
  · intro t
    have hut : Tendsto (fun j => u j t) atTop (𝓝 (u₀ t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hu
    exact isClosed_closure.mem_of_tendsto hut (Eventually.of_forall fun j => (hsol j).1 t)
  · intro t ψ hψ
    have hlhs_tend : Tendsto (fun j => lhsVal ψ (u j t, u j 0))
        atTop (𝓝 (lhsVal ψ (u₀ t, u₀ 0))) := by
      have hpair : Tendsto (fun j => (u j t, u j 0)) atTop (𝓝 (u₀ t, u₀ 0)) :=
        ((continuous_eval_const t).continuousAt.tendsto.comp hu).prodMk_nhds
          ((continuous_eval_const 0).continuousAt.tendsto.comp hu)
      exact (continuous_lhs ψ hψ).continuousAt.tendsto.comp hpair
    have hΦ_cont : Continuous (rhsSpatial (L := L) ν ψ) := continuous_rhs_spatial ν ψ hψ
    have hrhs_tend : Tendsto
        (fun j => ∫ s in (0 : ℝ)..(t : ℝ), rhsSpatial ν ψ (u j s.toNNReal, f j))
        atTop (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), rhsSpatial ν ψ (u₀ s.toNNReal, f₀))) := by
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      have hu_unif : TendstoUniformlyOn (fun j s => u j s) u₀ atTop (Set.Icc (0 : ℝ≥0) t) :=
        ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hu (Set.Icc 0 t) isCompact_Icc
      have hu_ev : ∀ᶠ j in atTop, ∀ s ∈ Set.Icc (0 : ℝ≥0) t, dist (u₀ s) (u j s) < 1 :=
        Metric.tendstoUniformlyOn_iff.mp hu_unif 1 one_pos
      obtain ⟨M₀, hM₀⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) t) u₀.continuous.continuousOn
      let M : ℝ := max M₀ 0 + 1
      let Mf : ℝ := ‖f₀‖ + 1
      obtain ⟨B, hB⟩ := rhs_spatial_bound (L := L) ν ψ hψ M Mf
      have hf_ev : ∀ᶠ j in atTop, ‖f j‖ ≤ Mf := by
        have hlt : ‖f₀‖ < Mf := lt_add_one ‖f₀‖
        exact (hf.norm.eventually (gt_mem_nhds hlt)).mono fun j hj => hj.le
      have hbound_ev : ∀ᶠ j in atTop, ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)),
          ‖rhsSpatial ν ψ (u j s.toNNReal, f j)‖ ≤ B := by
        filter_upwards [hu_ev, hf_ev] with j hju hjf
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_mem : s.toNNReal ∈ Set.Icc (0 : ℝ≥0) t := by
          constructor
          · exact zero_le
          · rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
            exact hs.2
        have huv_norm : ‖u j s.toNNReal‖ ≤ M := by
          have hd : ‖u j s.toNNReal - u₀ s.toNNReal‖ < 1 := by
            rw [← dist_eq_norm, dist_comm]
            exact hju s.toNNReal hs_mem
          have h0 : ‖u₀ s.toNNReal‖ ≤ max M₀ 0 := (hM₀ s.toNNReal hs_mem).trans (le_max_left _ _)
          have := norm_le_norm_sub_add (u j s.toNNReal) (u₀ s.toNNReal)
          linarith
        exact hB (u j s.toNNReal) (f j) huv_norm hjf
      have hmeas : ∀ᶠ j in atTop, AEStronglyMeasurable (fun s : ℝ => rhsSpatial ν ψ (u j s.toNNReal, f j))
          (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
        Eventually.of_forall fun j =>
          (hΦ_cont.comp (((u j).continuous.comp continuous_real_toNNReal).prodMk continuous_const)).aestronglyMeasurable
      have hB_int : Integrable (fun _ : ℝ => B) (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
        integrable_const B
      have hlim : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)),
          Tendsto (fun j => rhsSpatial ν ψ (u j s.toNNReal, f j)) atTop
            (𝓝 (rhsSpatial ν ψ (u₀ s.toNNReal, f₀))) :=
        Eventually.of_forall fun s =>
          hΦ_cont.continuousAt.tendsto.comp
            (((continuous_eval_const s.toNNReal).continuousAt.tendsto.comp hu).prodMk_nhds hf)
      exact tendsto_integral_filter_of_dominated_convergence (fun _ => B) hmeas hbound_ev hB_int hlim
    have hrhs_eq : (fun j => lhsVal ψ (u j t, u j 0)) =
        (fun j => ∫ s in (0 : ℝ)..(t : ℝ), rhsSpatial ν ψ (u j s.toNNReal, f j)) := by
      ext j
      exact (hsol j).2 t ψ hψ
    rw [hrhs_eq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
