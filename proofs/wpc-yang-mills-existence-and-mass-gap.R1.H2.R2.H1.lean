import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2

-- Credit: @JingyuanZhao

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

/-- Trace characterization of the Frobenius norm, adapted from the public Wilson lattice development. -/
theorem wpc_frob_sq (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ) :
    ‖A‖ ^ 2 = (A * star A).trace.re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  swap
  · simp_rw [Real.rpow_two]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp_rw [Real.rpow_two, Matrix.trace, Complex.re_sum, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem wpc_unitary_frob {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (h : A * star A = 1) :
    ‖A‖ = Real.sqrt (r : ℝ) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), wpc_frob_sq, h,
    Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  rw [Real.sq_sqrt]; positivity

theorem wpc_compact_unitaryRepresentation (n : ℕ) : CompactSpace (UnitaryRepresentation n) := by
  refine isCompact_iff_compactSpace.mp ?_
  letI : ProperSpace (Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := FiniteDimensional.proper ℝ _
  exact (isCompact_closedBall 0 (Real.sqrt ((n+1 : ℕ) : ℝ))).of_isClosed_subset
    isClosed_unitary fun A h ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_eq (wpc_unitary_frob (Matrix.mem_unitaryGroup_iff.mp h))

instance wpc_gaugeImageCompactSpace (g : GaugeGroup) : CompactSpace g.image := by
  letI := wpc_compact_unitaryRepresentation g.n
  exact isCompact_iff_compactSpace.mp g.imageClosed.isCompact

def wpc_gaugeAllElements (g : GaugeGroup) : TopologicalSpace.PositiveCompacts g.image :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The normalized Haar measure on the compact gauge image. -/
def wpc_gaugeHaar (g : GaugeGroup) : Measure g.image :=
  Measure.haarMeasure (wpc_gaugeAllElements g)

instance wpc_gaugeHaar_isHaar (g : GaugeGroup) : (wpc_gaugeHaar g).IsHaarMeasure := by
  unfold wpc_gaugeHaar
  infer_instance

instance wpc_gaugeHaar_isProbability (g : GaugeGroup) : IsProbabilityMeasure (wpc_gaugeHaar g) where
  measure_univ := by
    unfold wpc_gaugeHaar wpc_gaugeAllElements
    exact Measure.haarMeasure_self

/-- A constant-insertion Wilson family on the normalized Haar measure. -/
def wpc_constantWilsonFamily (g : GaugeGroup) : WilsonFamily g where
  period := fun p => ⟨p + 2, by omega⟩
  denominator := fun N => ⟨N + 2, by omega⟩
  periodStrict := by
    intro a b hab
    simp
    omega
  denominatorStrict := by
    intro a b hab
    simp
    omega
  beta := fun N _p => Real.log (((N + 2 : ℕ) : ℝ))
  haar := wpc_gaugeHaar g
  probability := inferInstance
  invariantHaar := inferInstance
  Token := Unit
  insertion := fun _N _p _v _x _U => 1

theorem wpc_constantWilsonRegularity (g : GaugeGroup) :
    WilsonRegularity (wpc_constantWilsonFamily g) := by
  constructor
  · refine ⟨1, one_pos, fun ε hε => ?_⟩
    apply Filter.Eventually.of_forall
    intro N p
    have hpos : 0 < (((N + 2 : ℕ) : ℝ)) := by positivity
    have hgt : 1 < (((N + 2 : ℕ) : ℝ)) := by
      have hnat : 1 < N + 2 := by omega
      exact_mod_cast hnat
    have hlog : Real.log (((N + 2 : ℕ) : ℝ)) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one hpos (ne_of_gt hgt)
    dsimp [wpc_constantWilsonFamily, WilsonFamily.mesh]
    rw [inv_inv, div_self hlog]
    simpa using hε
  · intro N p v x
    exact continuous_const
  · intro N p v x t U
    rfl
  · intro v
    refine ⟨∅, ?_⟩
    intro N p x sites U V hUV
    rfl

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H1 := by
  intro g _hn _hsimple
  exact ⟨wpc_constantWilsonFamily g, wpc_constantWilsonRegularity g⟩

end
