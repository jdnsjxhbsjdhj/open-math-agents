import OMAStatements.S_mo_315580
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace OMA.S_mo_315580

open Filter MeasureTheory Topology
open scoped ENNReal

/-! ### 1. Basic properties of `unitBallVol`, `unitSphereArea`, and `torusWodzickiResidue` -/

private theorem unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  unfold unitBallVol
  refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) ?_
  exact Real.Gamma_pos_of_pos (by positivity)

private theorem unitSphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitSphereArea n := by
  unfold unitSphereArea
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  exact mul_pos hn' (unitBallVol_pos n)

private theorem torusWodzickiResidue_pos {n : ℕ} (hn : 1 ≤ n) : 0 < torusWodzickiResidue n := by
  unfold torusWodzickiResidue
  exact mul_pos (pow_pos (by positivity) n) (unitSphereArea_pos hn)

private theorem inv_two_pi_mul_wres (n : ℕ) :
    1 / (2 * Real.pi) ^ n * torusWodzickiResidue n = unitSphereArea n := by
  unfold torusWodzickiResidue
  have hpi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  field_simp [hpi]

private theorem inv_n_two_pi_mul_wres {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n = unitSphereArea n / (n : ℝ) := by
  unfold torusWodzickiResidue
  have hpi : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  field_simp [hpi, hn']

/-! ### 2. Exterior radial integral on `EuclideanSpace ℝ (Fin n)` via layer-cake formula -/

private theorem volume_ball_fin {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal r ^ n * ENNReal.ofReal (unitBallVol n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [unitBallVol, Fintype.card_fin] using
    (EuclideanSpace.volume_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := r))

private theorem lintegral_exterior_norm_rpow {n : ℕ} (hn : 1 ≤ n) {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (if R ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) =
      ENNReal.ofReal (unitSphereArea n / t * R ^ (-t)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnt : 0 < (n : ℝ) + t := by linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x =>
    if R ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun x => by
    dsimp only [f]
    split_ifs with h
    · exact Real.rpow_nonneg (norm_nonneg x) _
    · exact le_rfl
  have hf_meas : Measurable f := by
    refine Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable) ?_ measurable_const
    exact continuous_norm.measurable.pow_const _
  rw [lintegral_eq_lintegral_meas_lt volume hf_nn hf_meas.aemeasurable]
  let U : ℝ := R ^ (-((n : ℝ) + t))
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hR _
  have hmeas_eq : ∀ u : ℝ, 0 < u →
      volume { x : EuclideanSpace ℝ (Fin n) | u < f x } =
        if u < U then
          ENNReal.ofReal (unitBallVol n * (u ^ (-(n : ℝ) / ((n : ℝ) + t)) - R ^ n))
        else 0 := by
    intro u hu
    split_ifs with huU
    · let rad : ℝ := u ^ (-(1 : ℝ) / ((n : ℝ) + t))
      have hrad_pos : 0 < rad := Real.rpow_pos_of_pos hu _
      have hR_lt_rad : R < rad := by
        have h1 : R ^ ((n : ℝ) + t) < u⁻¹ := by
          have h2 : u < (R ^ ((n : ℝ) + t))⁻¹ := by
            simpa [U, Real.rpow_neg (le_of_lt hR)] using huU
          exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hR _) hu).mpr h2
        have h3 := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hR _)) h1 (inv_pos.mpr hnt)
        rw [← Real.rpow_mul (le_of_lt hR), mul_inv_cancel₀ (ne_of_gt hnt), Real.rpow_one] at h3
        simpa [rad, Real.inv_rpow (le_of_lt hu), Real.rpow_neg (le_of_lt hu), one_div, neg_div] using h3
      have hset : { x : EuclideanSpace ℝ (Fin n) | u < f x } =
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rad \
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, f]
        constructor
        · intro hx
          split_ifs at hx with hRx
          · refine ⟨?_, hRx⟩
            have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hRx
            have h1 : ‖x‖ ^ ((n : ℝ) + t) < u⁻¹ := by
              rw [Real.rpow_neg (le_of_lt hx_pos)] at hx
              exact (lt_inv_comm₀ (Real.rpow_pos_of_pos hx_pos _) hu).mpr hx
            have h2 := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hx_pos _)) h1 (inv_pos.mpr hnt)
            rw [← Real.rpow_mul (le_of_lt hx_pos), mul_inv_cancel₀ (ne_of_gt hnt), Real.rpow_one] at h2
            simpa [rad, Real.inv_rpow (le_of_lt hu), Real.rpow_neg (le_of_lt hu), one_div, neg_div] using h2
          · exact absurd hx (not_lt_of_ge (le_of_lt hu))
        · rintro ⟨hxrad, hRx⟩
          rw [if_pos hRx]
          have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hRx
          have h1 := Real.rpow_lt_rpow (le_of_lt hx_pos) hxrad hnt
          have hrad_pow : rad ^ ((n : ℝ) + t) = u⁻¹ := by
            dsimp only [rad]
            rw [← Real.rpow_mul (le_of_lt hu)]
            have hexp : -(1 : ℝ) / ((n : ℝ) + t) * ((n : ℝ) + t) = -1 := by
              field_simp [ne_of_gt hnt]
            rw [hexp, Real.rpow_neg_one]
          rw [hrad_pow] at h1
          rw [Real.rpow_neg (le_of_lt hx_pos)]
          exact (lt_inv_comm₀ hu (Real.rpow_pos_of_pos hx_pos _)).mpr h1
      rw [hset, measure_sdiff (Metric.ball_subset_ball (le_of_lt hR_lt_rad))
        measurableSet_ball.nullMeasurableSet]
      · rw [volume_ball_fin hn rad, volume_ball_fin hn R]
        rw [← ENNReal.ofReal_pow (le_of_lt hrad_pos), ← ENNReal.ofReal_pow (le_of_lt hR)]
        rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hrad_pos) n),
          ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR) n)]
        rw [← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (le_of_lt hR) n) (le_of_lt (unitBallVol_pos n)))]
        congr 1
        have hrad_n : rad ^ n = u ^ (-(n : ℝ) / ((n : ℝ) + t)) := by
          dsimp only [rad]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu)]
          congr 1
          ring
        rw [hrad_n]
        ring
      · rw [volume_ball_fin hn R]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    · have hempty : { x : EuclideanSpace ℝ (Fin n) | u < f x } = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
        split_ifs with hRx
        · have hmono : ‖x‖ ^ (-((n : ℝ) + t)) ≤ R ^ (-((n : ℝ) + t)) := by
            rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hR hRx)), Real.rpow_neg (le_of_lt hR)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hR _) (Real.rpow_le_rpow (le_of_lt hR) hRx (le_of_lt hnt))
          exact le_trans hmono (not_lt.mp huU)
        · exact le_of_lt hu
      rw [hempty, measure_empty]
  have hlint_split :
      ∫⁻ u in Set.Ioi (0 : ℝ), volume { x : EuclideanSpace ℝ (Fin n) | u < f x } =
        ∫⁻ u in Set.Ioc (0 : ℝ) U,
          ENNReal.ofReal (unitBallVol n * (u ^ (-(n : ℝ) / ((n : ℝ) + t)) - R ^ n)) := by
    have h1 : ∀ u ∈ Set.Ioi (0 : ℝ),
        volume { x : EuclideanSpace ℝ (Fin n) | u < f x } =
          Set.indicator (Set.Iio U)
            (fun u => ENNReal.ofReal (unitBallVol n * (u ^ (-(n : ℝ) / ((n : ℝ) + t)) - R ^ n))) u := by
      intro u hu
      rw [hmeas_eq u hu, Set.indicator]
      rfl
    rw [setLIntegral_congr_fun measurableSet_Ioi h1,
      lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hI : Set.Iio U ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) U := by
      ext u; simp [and_comm]
    rw [hI, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlint_split]
  let p : ℝ := -(n : ℝ) / ((n : ℝ) + t)
  have hp_gt : -1 < p := by
    dsimp only [p]
    rw [lt_div_iff₀ hnt]
    linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hp1_eq : p + 1 = t / ((n : ℝ) + t) := by
    dsimp only [p]
    field_simp [ne_of_gt hnt]
    ring
  have hsub_nn : ∀ u ∈ Set.Ioc (0 : ℝ) U,
      0 ≤ unitBallVol n * (u ^ p - R ^ n) := by
    intro u ⟨hu0, huU⟩
    refine mul_nonneg (le_of_lt (unitBallVol_pos n)) (sub_nonneg.mpr ?_)
    have h1 : U ^ p ≤ u ^ p := by
      have hp_neg : p < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hn0) hnt
      exact Real.rpow_le_rpow_of_nonpos hu0 huU (le_of_lt hp_neg)
    have hUp : U ^ p = R ^ n := by
      dsimp only [U, p]
      rw [← Real.rpow_mul (le_of_lt hR)]
      have hexp : -((n : ℝ) + t) * (-(n : ℝ) / ((n : ℝ) + t)) = (n : ℝ) := by
        field_simp [ne_of_gt hnt]
      rw [hexp, Real.rpow_natCast]
    exact hUp ▸ h1
  have hint_rpow : IntervalIntegrable (fun u : ℝ => u ^ p) volume 0 U :=
    intervalIntegral.intervalIntegrable_rpow' hp_gt
  have hint_full : IntervalIntegrable (fun u : ℝ => unitBallVol n * (u ^ p - R ^ n)) volume 0 U :=
    (hint_rpow.sub intervalIntegrable_const).const_mul _
  have hint_on : IntegrableOn (fun u : ℝ => unitBallVol n * (u ^ p - R ^ n)) (Set.Ioc 0 U) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hU_pos)).mp hint_full
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hsub_nn))]
  rw [← intervalIntegral.integral_of_le (le_of_lt hU_pos)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_rpow intervalIntegrable_const,
    integral_rpow (Or.inl hp_gt), intervalIntegral.integral_const, smul_eq_mul]
  rw [Real.zero_rpow (ne_of_gt hp1_pos), sub_zero, sub_zero]
  have hUp1 : U ^ (p + 1) = R ^ (-t) := by
    dsimp only [U]
    rw [hp1_eq, ← Real.rpow_mul (le_of_lt hR)]
    congr 1
    field_simp [ne_of_gt hnt]
  have hURn : U * R ^ n = R ^ (-t) := by
    dsimp only [U]
    rw [← Real.rpow_natCast R n, ← Real.rpow_add hR]
    congr 1
    ring
  rw [hUp1, hURn, hp1_eq]
  congr 1
  unfold unitSphereArea
  field_simp [ne_of_gt ht, ne_of_gt hnt]
  ring

/-! ### 3. Unit-cube lattice comparison on `ℤ^n \ {0}` -/

private def latPoint {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (k i : ℝ))

private def latCube {n : ℕ} (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | ∀ i : Fin n, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1 }

private theorem norm_latPoint_sq {n : ℕ} (k : Fin n → ℤ) :
    ‖latPoint k‖ ^ 2 = euclidNormSq k := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold euclidNormSq latPoint
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

private theorem euclidNormSq_rpow_eq {n : ℕ} (k : Fin n → ℤ) (α : ℝ) :
    (euclidNormSq k) ^ (α / 2) = ‖latPoint k‖ ^ α := by
  rw [← norm_latPoint_sq k, ← Real.rpow_natCast ‖latPoint k‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

private theorem norm_sub_latPoint_le {n : ℕ} (k : Fin n → ℤ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ latCube k) : ‖x - latPoint k‖ ≤ Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖(x - latPoint k) i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (0 : ℝ) ≤ x i - (k i : ℝ) := sub_nonneg.mpr (hx i).1
        have h2 : x i - (k i : ℝ) ≤ 1 := by linarith [(hx i).2]
        have h3 : ‖(x - latPoint k) i‖ = x i - (k i : ℝ) := by
          change ‖x i - (k i : ℝ)‖ = _
          rw [Real.norm_of_nonneg h1]
        rw [h3]
        nlinarith
    _ = (n : ℝ) := by simp

private theorem measurableSet_latCube {n : ℕ} (k : Fin n → ℤ) :
    MeasurableSet (latCube k) := by
  have hEq : latCube k =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
    ext x; simp [latCube, Set.mem_Ico]
  rw [hEq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private theorem pairwise_disjoint_latCube (n : ℕ) :
    Pairwise (Function.onFun Disjoint (latCube (n := n))) := by
  intro k₁ k₂ hne
  change Disjoint (latCube k₁) (latCube k₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
  have hle1 : k₁ i ≤ k₂ i := by
    have : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
    omega
  have hle2 : k₂ i ≤ k₁ i := by
    have : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
    omega
  exact le_antisymm hle1 hle2

private theorem iUnion_latCube (n : ℕ) :
    (⋃ k : Fin n → ℤ, latCube k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨fun i => ⌊x i⌋, fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩⟩

private theorem volume_latCube {n : ℕ} (k : Fin n → ℤ) :
    volume (latCube k) = 1 := by
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹' (latCube k) =
      Set.univ.pi fun i => Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
    ext x; simp [latCube, Set.mem_Ico]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage (measurableSet_latCube k).nullMeasurableSet, hpre,
    Real.volume_pi_Ico]
  simp

private theorem finite_latPoint_norm_lt (n : ℕ) (R : ℝ) :
    { k : Fin n → ℤ | ‖latPoint k‖ < R }.Finite := by
  let B : ℤ := ⌈max R 0⌉ + 1
  have hsub : { k : Fin n → ℤ | ‖latPoint k‖ < R } ⊆
      { f : Fin n → ℤ | ∀ i : Fin n, f i ∈ Set.Icc (-B) B } := by
    intro k hk i
    have hki : |(k i : ℝ)| ≤ ‖latPoint k‖ := by
      simpa [latPoint] using (PiLp.norm_apply_le (latPoint k) i)
    have hlt : |(k i : ℝ)| < max R 0 := lt_of_le_of_lt hki (lt_of_lt_of_le hk (le_max_left R 0))
    have hleB : |(k i : ℝ)| ≤ (B : ℝ) := by
      have hceil : max R 0 ≤ (⌈max R 0⌉ : ℝ) := Int.le_ceil _
      dsimp only [B]
      push_cast
      linarith
    have h1 : -(B : ℝ) ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ (B : ℝ) := abs_le.mp hleB
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact (Set.Finite.pi' fun _ => Set.finite_Icc (-B) B).subset hsub

private theorem tendsto_torusLaplacianZeta {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ => t * torusLaplacianZeta n t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (unitSphereArea n)) := by
  have hA_pos : 0 < unitSphereArea n := unitSphereArea_pos hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hcont_pow : Continuous (fun ε : ℝ => (1 + ε) ^ n) := by fun_prop
  have hcont_sub : Continuous (fun ε : ℝ => (1 - ε) ^ n) := by fun_prop
  have hlim_up : Tendsto (fun ε : ℝ => (1 + ε) ^ n * unitSphereArea n) (nhds 0) (nhds (unitSphereArea n)) := by
    simpa using (hcont_pow.tendsto 0).mul_const (unitSphereArea n)
  have hlim_lo : Tendsto (fun ε : ℝ => (1 - ε) ^ n * unitSphereArea n) (nhds 0) (nhds (unitSphereArea n)) := by
    simpa using (hcont_sub.tendsto 0).mul_const (unitSphereArea n)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.tendsto_nhds.mp hlim_up (δ / 2) (half_pos hδ) |>
    (fun h => Metric.eventually_nhds_iff.mp h)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.tendsto_nhds.mp hlim_lo (δ / 2) (half_pos hδ) |>
    (fun h => Metric.eventually_nhds_iff.mp h)
  let ε : ℝ := min (1 / 2) (min (ε₁ / 2) (ε₂ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hε₁_pos) (half_pos hε₂_pos))
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_up : (1 + ε) ^ n * unitSphereArea n < unitSphereArea n + δ / 2 := by
    have hlt : dist ε 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hε₁_pos)
    have hd := hε₁ hlt
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hε_lo : unitSphereArea n - δ / 2 < (1 - ε) ^ n * unitSphereArea n := by
    have hlt : dist ε 0 < ε₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (half_lt_self hε₂_pos)
    have hd := hε₂ hlt
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  let R₀ : ℝ := Real.sqrt (n : ℝ) / ε + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_gt_sqrt : Real.sqrt (n : ℝ) / ε < R₀ := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  let Rlo : ℝ := (1 - ε) * R₀
  let Rhi : ℝ := R₀ + Real.sqrt (n : ℝ)
  have hRlo_pos : 0 < Rlo := mul_pos h1mε_pos hR₀_pos
  have hRhi_pos : 0 < Rhi := by positivity
  -- Finite head set `Sfin = { k ≠ 0 | ‖latPoint k‖ < R₀ }`
  have hSfin_finite : { k : { k : Fin n → ℤ // k ≠ 0 } | ‖latPoint k.val‖ < R₀ }.Finite := by
    have h1 := finite_latPoint_norm_lt n R₀
    exact h1.preimage (Subtype.val_injective.injOn)
  let Sfin : Finset { k : Fin n → ℤ // k ≠ 0 } := hSfin_finite.toFinset
  have hmem_Sfin : ∀ k : { k : Fin n → ℤ // k ≠ 0 }, k ∈ Sfin ↔ ‖latPoint k.val‖ < R₀ := by
    intro k; simp [Sfin]
  -- Bounds on each tail term `k ∉ Sfin` via `latCube k`
  have htail_cube_up : ∀ (t : ℝ), 0 < t → ∀ (k : Fin n → ℤ), R₀ ≤ ‖latPoint k‖ →
      ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) ≤
        ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
          ∫⁻ x in latCube k,
            ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
    intro t ht k hk
    have hnt : 0 < (n : ℝ) + t := by linarith
    have hk_pos : 0 < ‖latPoint k‖ := lt_of_lt_of_le hR₀_pos hk
    have hpt : ∀ x ∈ latCube k,
        ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) ≤
          ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
            ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
      intro x hx
      have hdiff := norm_sub_latPoint_le k hx
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ε * ‖latPoint k‖ := by
        have h1 : Real.sqrt (n : ℝ) / ε ≤ ‖latPoint k‖ := le_of_lt (lt_of_lt_of_le hR₀_gt_sqrt hk)
        linarith [(div_le_iff₀ hε_pos).mp h1]
      have hx_lo : (1 - ε) * ‖latPoint k‖ ≤ ‖x‖ := by
        have htri : ‖latPoint k‖ - ‖x - latPoint k‖ ≤ ‖x‖ := by
          have := norm_sub_norm_le (latPoint k) x
          rw [norm_sub_rev] at this
          linarith
        linarith
      have hx_hi : ‖x‖ ≤ (1 + ε) * ‖latPoint k‖ := by
        have htri : ‖x‖ ≤ ‖latPoint k‖ + ‖x - latPoint k‖ := by
          simpa using norm_add_le (latPoint k) (x - latPoint k)
        linarith
      have hx_Rlo : Rlo ≤ ‖x‖ := le_trans (mul_le_mul_of_nonneg_left hk (le_of_lt h1mε_pos)) hx_lo
      rw [if_pos hx_Rlo, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1pε_pos) _)]
      apply ENNReal.ofReal_le_ofReal
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hRlo_pos hx_Rlo
      have h1 : ((1 + ε) * ‖latPoint k‖) ^ (-((n : ℝ) + t)) ≤ ‖x‖ ^ (-((n : ℝ) + t)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hx_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_le_rpow (le_of_lt hx_pos) hx_hi (le_of_lt hnt))
      rw [Real.mul_rpow (le_of_lt h1pε_pos) (le_of_lt hk_pos)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt h1pε_pos) ((n : ℝ) + t))
      have hcancel : (1 + ε) ^ ((n : ℝ) + t) * (1 + ε) ^ (-((n : ℝ) + t)) = 1 := by
        rw [← Real.rpow_add h1pε_pos, add_neg_cancel, Real.rpow_zero]
      linarith [show (1 + ε) ^ ((n : ℝ) + t) * ((1 + ε) ^ (-((n : ℝ) + t)) * ‖latPoint k‖ ^ (-((n : ℝ) + t))) =
        ‖latPoint k‖ ^ (-((n : ℝ) + t)) by rw [← mul_assoc, hcancel, one_mul]]
    calc ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t)))
        = ∫⁻ _x in latCube k, ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) := by
          rw [setLIntegral_const, volume_latCube k, mul_one]
      _ ≤ ∫⁻ x in latCube k,
            ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
              ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) :=
          setLIntegral_mono_ae' (measurableSet_latCube k) (Filter.Eventually.of_forall hpt)
      _ = ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
            ∫⁻ x in latCube k,
              ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have htail_cube_lo : ∀ (t : ℝ), 0 < t → ∀ (k : Fin n → ℤ),
      ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
          ∫⁻ x in latCube k,
            ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) ≤
        if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0 := by
    intro t ht k
    have hnt : 0 < (n : ℝ) + t := by linarith
    by_cases hk : R₀ ≤ ‖latPoint k‖
    · rw [if_pos hk]
      have hk_pos : 0 < ‖latPoint k‖ := lt_of_lt_of_le hR₀_pos hk
      have hpt : ∀ x ∈ latCube k,
          ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
              ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) ≤
            ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) := by
        intro x hx
        split_ifs with hxRhi
        · have hdiff := norm_sub_latPoint_le k hx
          have hsqrt_le : Real.sqrt (n : ℝ) ≤ ε * ‖latPoint k‖ := by
            linarith [(div_le_iff₀ hε_pos).mp (le_of_lt (lt_of_lt_of_le hR₀_gt_sqrt hk))]
          have hx_lo : (1 - ε) * ‖latPoint k‖ ≤ ‖x‖ := by
            have htri : ‖latPoint k‖ - ‖x - latPoint k‖ ≤ ‖x‖ := by
              have := norm_sub_norm_le (latPoint k) x
              rw [norm_sub_rev] at this
              linarith
            linarith
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1mε_pos) _)]
          apply ENNReal.ofReal_le_ofReal
          have h1 : ‖x‖ ^ (-((n : ℝ) + t)) ≤ ((1 - ε) * ‖latPoint k‖) ^ (-((n : ℝ) + t)) := by
            have hpos : 0 < (1 - ε) * ‖latPoint k‖ := mul_pos h1mε_pos hk_pos
            rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hpos hx_lo)), Real.rpow_neg (le_of_lt hpos)]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow (le_of_lt hpos) hx_lo (le_of_lt hnt))
          rw [Real.mul_rpow (le_of_lt h1mε_pos) (le_of_lt hk_pos)] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt h1mε_pos) ((n : ℝ) + t))
          have hcancel : (1 - ε) ^ ((n : ℝ) + t) * (1 - ε) ^ (-((n : ℝ) + t)) = 1 := by
            rw [← Real.rpow_add h1mε_pos, add_neg_cancel, Real.rpow_zero]
          linarith [show (1 - ε) ^ ((n : ℝ) + t) * ((1 - ε) ^ (-((n : ℝ) + t)) * ‖latPoint k‖ ^ (-((n : ℝ) + t))) =
            ‖latPoint k‖ ^ (-((n : ℝ) + t)) by rw [← mul_assoc, hcancel, one_mul]]
        · simp
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ x in latCube k,
              ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
                ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0)
          ≤ ∫⁻ _x in latCube k, ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) :=
            setLIntegral_mono_ae' (measurableSet_latCube k) (Filter.Eventually.of_forall hpt)
        _ = ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) := by
            rw [setLIntegral_const, volume_latCube k, mul_one]
    · rw [if_neg hk]
      have hzero : ∀ x ∈ latCube k,
          ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) = 0 := by
        intro x hx
        have hdiff := norm_sub_latPoint_le k hx
        have hx_lt : ‖x‖ < Rhi := by
          have htri : ‖x‖ ≤ ‖latPoint k‖ + ‖x - latPoint k‖ := by
            simpa using norm_add_le (latPoint k) (x - latPoint k)
          linarith [not_le.mp hk]
        rw [if_neg (not_le.mpr hx_lt), ENNReal.ofReal_zero]
      have hlin0 : ∫⁻ x in latCube k,
          ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) = 0 := by
        rw [setLIntegral_congr_fun (measurableSet_latCube k) hzero, lintegral_zero]
      rw [hlin0, mul_zero]
  -- Global upper and lower bounds for `torusLaplacianZeta n t` when `t > 0`
  have hzeta_bounds : ∀ t : ℝ, 0 < t →
      (1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rhi ^ (-t)) ≤ torusLaplacianZeta n t ∧
      torusLaplacianZeta n t ≤
        (Sfin.card : ℝ) + (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rlo ^ (-t)) := by
    intro t ht
    have hnt : 0 < (n : ℝ) + t := by linarith
    -- ENNReal tail sum upper bound
    have htail_up_enn :
        ∑' k : Fin n → ℤ,
          (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) ≤
        ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rlo ^ (-t))) := by
      calc ∑' k : Fin n → ℤ,
              (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0)
          ≤ ∑' k : Fin n → ℤ,
              ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
                ∫⁻ x in latCube k,
                  ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            split_ifs with hk
            · exact htail_cube_up t ht k hk
            · exact bot_le
        _ = ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
              ∑' k : Fin n → ℤ,
                ∫⁻ x in latCube k,
                  ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            rw [ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t)) *
              ∫⁻ x : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (if Rlo ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            rw [← lintegral_iUnion (fun k => measurableSet_latCube k) (pairwise_disjoint_latCube n),
              iUnion_latCube n, Measure.restrict_univ]
        _ = ENNReal.ofReal ((1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rlo ^ (-t))) := by
            rw [lintegral_exterior_norm_rpow hn hRlo_pos ht,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1pε_pos) _)]
    -- ENNReal tail sum lower bound
    have htail_lo_enn :
        ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rhi ^ (-t))) ≤
        ∑' k : Fin n → ℤ,
          (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) := by
      calc ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rhi ^ (-t)))
          = ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
              ∫⁻ x : EuclideanSpace ℝ (Fin n),
                ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            rw [lintegral_exterior_norm_rpow hn hRhi_pos ht,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1mε_pos) _)]
        _ = ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
              ∑' k : Fin n → ℤ,
                ∫⁻ x in latCube k,
                  ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            rw [← lintegral_iUnion (fun k => measurableSet_latCube k) (pairwise_disjoint_latCube n),
              iUnion_latCube n, Measure.restrict_univ]
        _ = ∑' k : Fin n → ℤ,
              ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t)) *
                ∫⁻ x in latCube k,
                  ENNReal.ofReal (if Rhi ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0) := by
            rw [ENNReal.tsum_mul_left]
        _ ≤ ∑' k : Fin n → ℤ,
              (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) :=
            ENNReal.tsum_le_tsum fun k => htail_cube_lo t ht k
    -- Relate full `ℤ^n \ {0}` sum to finite head `Sfin` + tail
    let term : { k : Fin n → ℤ // k ≠ 0 } → ℝ :=
      fun k => (euclidNormSq k.val) ^ (-((n : ℝ) + t) / 2)
    have hterm_eq : ∀ k : { k : Fin n → ℤ // k ≠ 0 },
        term k = ‖latPoint k.val‖ ^ (-((n : ℝ) + t)) := fun k =>
      euclidNormSq_rpow_eq k.val (-((n : ℝ) + t))
    have hterm_nn : ∀ k : { k : Fin n → ℤ // k ≠ 0 }, 0 ≤ term k := fun k => by
      rw [hterm_eq k]; exact Real.rpow_nonneg (norm_nonneg _) _
    have hterm_le_one : ∀ k : { k : Fin n → ℤ // k ≠ 0 }, term k ≤ 1 := by
      intro k
      rw [hterm_eq k]
      have hge1 : (1 : ℝ) ≤ ‖latPoint k.val‖ := by
        have hsq := norm_latPoint_sq k.val
        have hpos_int : (1 : ℝ) ≤ euclidNormSq k.val := by
          have hex : ∃ i : Fin n, k.val i ≠ 0 := by
            by_contra hall; push Not at hall; exact k.property (funext hall)
          obtain ⟨i, hi⟩ := hex
          have h1 : (1 : ℝ) ≤ (k.val i : ℝ) ^ 2 := by
            have : (1 : ℤ) ≤ (k.val i) ^ 2 := by have hpos : (0 : ℤ) < (k.val i) ^ 2 := sq_pos_of_ne_zero hi; omega
            exact_mod_cast this
          unfold euclidNormSq
          exact le_trans h1 (Finset.single_le_sum (f := fun j : Fin n => (k.val j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
        nlinarith [norm_nonneg (latPoint k.val)]
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge1 (le_of_lt hnt))
    have hfull_enn_up :
        ∑' k : { k : Fin n → ℤ // k ≠ 0 }, ENNReal.ofReal (term k) ≤
          ENNReal.ofReal ((Sfin.card : ℝ) +
            (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rlo ^ (-t))) := by
      have hsplit : ∑' k : { k : Fin n → ℤ // k ≠ 0 }, ENNReal.ofReal (term k) =
          (∑ k ∈ Sfin, ENNReal.ofReal (term k)) +
            ∑' k : { k : Fin n → ℤ // k ≠ 0 },
              if k ∈ Sfin then 0 else ENNReal.ofReal (term k) := by
        have h1 : ∀ k : { k : Fin n → ℤ // k ≠ 0 },
            ENNReal.ofReal (term k) =
              (if k ∈ Sfin then ENNReal.ofReal (term k) else 0) +
              (if k ∈ Sfin then 0 else ENNReal.ofReal (term k)) := by
          intro k; split_ifs <;> simp
        rw [tsum_congr h1, ENNReal.tsum_add,
          tsum_eq_sum (s := Sfin) (fun k hk => if_neg hk)]
        congr 1
        exact Finset.sum_congr rfl fun k hk => if_pos hk
      rw [hsplit]
      have hhead : ∑ k ∈ Sfin, ENNReal.ofReal (term k) ≤ ENNReal.ofReal (Sfin.card : ℝ) := by
        calc ∑ k ∈ Sfin, ENNReal.ofReal (term k)
            ≤ ∑ _k ∈ Sfin, ENNReal.ofReal 1 :=
              Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal (hterm_le_one k)
          _ = ENNReal.ofReal (Sfin.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_natCast]
      have htail_sub :
          (∑' k : { k : Fin n → ℤ // k ≠ 0 }, if k ∈ Sfin then 0 else ENNReal.ofReal (term k)) ≤
          ∑' k : Fin n → ℤ,
            (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) := by
        have hcomp := ENNReal.tsum_comp_le_tsum_of_injective (f := (Subtype.val : { k : Fin n → ℤ // k ≠ 0 } → Fin n → ℤ))
          Subtype.val_injective
          (fun k : Fin n → ℤ =>
            if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0)
        refine le_trans ?_ hcomp
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases hk : k ∈ Sfin
        · rw [if_pos hk]; exact bot_le
        · rw [if_neg hk]
          have hge : R₀ ≤ ‖latPoint k.val‖ := not_lt.mp ((not_iff_not.mpr (hmem_Sfin k)).mp hk)
          rw [if_pos hge, hterm_eq k]
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)]
      exact add_le_add hhead (le_trans htail_sub htail_up_enn)
    have hfull_enn_lo :
        ENNReal.ofReal ((1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rhi ^ (-t))) ≤
          ∑' k : { k : Fin n → ℤ // k ≠ 0 }, ENNReal.ofReal (term k) := by
      refine le_trans htail_lo_enn ?_
      have h0 : ¬ R₀ ≤ ‖latPoint (0 : Fin n → ℤ)‖ := by
        have hzero : latPoint (0 : Fin n → ℤ) = 0 := by
          ext i; simp [latPoint]
        rw [hzero, norm_zero]
        exact not_le.mpr hR₀_pos
      have hbi : ∑' k : Fin n → ℤ,
          (if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) =
        ∑' k : { k : Fin n → ℤ // k ≠ 0 },
          (if R₀ ≤ ‖latPoint k.val‖ then ENNReal.ofReal (‖latPoint k.val‖ ^ (-((n : ℝ) + t))) else 0) := by
        symm
        change (∑' k : ↑({ k : Fin n → ℤ | k ≠ 0 }),
          (if R₀ ≤ ‖latPoint k.val‖ then ENNReal.ofReal (‖latPoint k.val‖ ^ (-((n : ℝ) + t))) else 0)) = _
        refine tsum_subtype_eq_of_support_subset
          (s := { k : Fin n → ℤ | k ≠ 0 })
          (f := fun k : Fin n → ℤ =>
            if R₀ ≤ ‖latPoint k‖ then ENNReal.ofReal (‖latPoint k‖ ^ (-((n : ℝ) + t))) else 0) ?_
        intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        intro hk0
        rw [hk0, if_neg h0] at hk
        exact hk rfl
      rw [hbi]
      refine ENNReal.tsum_le_tsum fun k => ?_
      split_ifs
      · rw [hterm_eq k]
      · exact bot_le
    have hsum_ne_top : (∑' k : { k : Fin n → ℤ // k ≠ 0 }, ENNReal.ofReal (term k)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfull_enn_up
    have hsummable : Summable term := by
      refine Summable.of_nonneg_of_le hterm_nn (fun _ => le_rfl) ?_
      exact ENNReal.summable_toReal hsum_ne_top |> fun h =>
        h.congr fun k => ENNReal.toReal_ofReal (hterm_nn k)
    have hofReal_tsum :
        ENNReal.ofReal (torusLaplacianZeta n t) =
          ∑' k : { k : Fin n → ℤ // k ≠ 0 }, ENNReal.ofReal (term k) := by
      exact ENNReal.ofReal_tsum_of_nonneg hterm_nn hsummable
    constructor
    · rw [← hofReal_tsum] at hfull_enn_lo
      exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hterm_nn)).mp hfull_enn_lo
    · rw [← hofReal_tsum] at hfull_enn_up
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfull_enn_up
  -- Take `t → 0^+` on the upper and lower envelopes
  have hup_lim : Tendsto
      (fun t : ℝ => t * (Sfin.card : ℝ) + (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rlo ^ (-t)))
      (nhds 0) (nhds ((1 + ε) ^ n * unitSphereArea n)) := by
    have h1 : Tendsto (fun t : ℝ => t * (Sfin.card : ℝ)) (nhds 0) (nhds 0) := by
      simpa using (continuous_id.tendsto 0).mul_const (Sfin.card : ℝ)
    have h2 : Tendsto (fun t : ℝ => (1 + ε) ^ ((n : ℝ) + t)) (nhds 0) (nhds ((1 + ε) ^ n)) := by
      have hc : Continuous (fun t : ℝ => (1 + ε) ^ ((n : ℝ) + t)) :=
        continuous_const.rpow (continuous_const.add continuous_id) (fun _ => Or.inl (ne_of_gt h1pε_pos))
      simpa [Real.rpow_natCast] using hc.tendsto 0
    have h3 : Tendsto (fun t : ℝ => unitSphereArea n * Rlo ^ (-t)) (nhds 0) (nhds (unitSphereArea n)) := by
      have hc : Continuous (fun t : ℝ => unitSphereArea n * Rlo ^ (-t)) :=
        continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl (ne_of_gt hRlo_pos)))
      simpa using hc.tendsto 0
    simpa using h1.add (h2.mul h3)
  have hlo_lim : Tendsto
      (fun t : ℝ => (1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rhi ^ (-t)))
      (nhds 0) (nhds ((1 - ε) ^ n * unitSphereArea n)) := by
    have h2 : Tendsto (fun t : ℝ => (1 - ε) ^ ((n : ℝ) + t)) (nhds 0) (nhds ((1 - ε) ^ n)) := by
      have hc : Continuous (fun t : ℝ => (1 - ε) ^ ((n : ℝ) + t)) :=
        continuous_const.rpow (continuous_const.add continuous_id) (fun _ => Or.inl (ne_of_gt h1mε_pos))
      simpa [Real.rpow_natCast] using hc.tendsto 0
    have h3 : Tendsto (fun t : ℝ => unitSphereArea n * Rhi ^ (-t)) (nhds 0) (nhds (unitSphereArea n)) := by
      have hc : Continuous (fun t : ℝ => unitSphereArea n * Rhi ^ (-t)) :=
        continuous_const.mul (continuous_const.rpow continuous_neg (fun _ => Or.inl (ne_of_gt hRhi_pos)))
      simpa using hc.tendsto 0
    simpa using h2.mul h3
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hup_lim (δ / 2) (half_pos hδ))
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hlo_lim (δ / 2) (half_pos hδ))
  refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, fun t ht_mem ht_dist => ?_⟩
  have ht_pos : 0 < t := ht_mem
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  obtain ⟨hlo, hhi⟩ := hzeta_bounds t ht_pos
  have hlo' : (1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rhi ^ (-t)) ≤ t * torusLaplacianZeta n t := by
    have h := mul_le_mul_of_nonneg_left hlo (le_of_lt ht_pos)
    have heq : t * ((1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rhi ^ (-t))) =
        (1 - ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rhi ^ (-t)) := by field_simp [ht_ne]
    linarith
  have hhi' : t * torusLaplacianZeta n t ≤
      t * (Sfin.card : ℝ) + (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rlo ^ (-t)) := by
    have h := mul_le_mul_of_nonneg_left hhi (le_of_lt ht_pos)
    have heq : t * ((Sfin.card : ℝ) + (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n / t * Rlo ^ (-t))) =
        t * (Sfin.card : ℝ) + (1 + ε) ^ ((n : ℝ) + t) * (unitSphereArea n * Rlo ^ (-t)) := by
      field_simp [ht_ne]
    linarith
  have hup_err := abs_lt.mp (by simpa [Real.dist_eq] using hd₁ (lt_of_lt_of_le ht_dist (min_le_left _ _)))
  have hlo_err := abs_lt.mp (by simpa [Real.dist_eq] using hd₂ (lt_of_lt_of_le ht_dist (min_le_right _ _)))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem tendsto_torusPowerZeta {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun s : ℝ => (s - 1) * torusPowerZeta n s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (unitSphereArea n / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmap : Tendsto (fun s : ℝ => (n : ℝ) * (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun s : ℝ => (n : ℝ) * (s - 1)) := by fun_prop
      simpa using hc.tendsto 1 |> fun h => h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hn0 (sub_pos.mpr hs)
  have hcomp := ((tendsto_torusLaplacianZeta hn).comp hmap).div_const (n : ℝ)
  refine hcomp.congr fun s => ?_
  dsimp only [Function.comp_apply]
  have hzeta_eq : torusPowerZeta n s = torusLaplacianZeta n ((n : ℝ) * (s - 1)) := by
    unfold torusPowerZeta torusLaplacianZeta
    refine tsum_congr fun k => ?_
    congr 1
    ring
  rw [hzeta_eq]
  field_simp [ne_of_gt hn0]

/-! ### 4. Connes Tauberian / Dixmier trace and spectral zeta residue -/

private theorem harmonic_lower_bound (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep : Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hN1)]
      have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 2) hN1)
      have heq : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by
        field_simp [ne_of_gt hN1]; ring
      linarith
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private theorem harmonic_upper_bound {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ]
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hstep : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) := by
      have h1 : (0 : ℝ) < (N : ℝ) / ((N : ℝ) + 1) := div_pos hN0 (by positivity)
      have hlog := Real.log_le_sub_one_of_pos h1
      rw [Real.log_div (ne_of_gt hN0) (by positivity)] at hlog
      have heq : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
        field_simp [ne_of_gt (by positivity : (0 : ℝ) < (N : ℝ) + 1)]; ring
      linarith
    push_cast
    linarith

private theorem tendsto_dixmierAvg {μ : ℕ → ℝ} {L : ℝ}
    (hpos : ∀ j : ℕ, 0 < μ j) (hL : 0 ≤ L)
    (hasymp : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) atTop (nhds L)) :
    Tendsto (dixmierAvg μ) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hasymp (ε / 2) (half_pos hε)
  let C : ℝ := ∑ j ∈ Finset.range J, (|μ j| + (L + ε / 2) / ((j : ℝ) + 1))
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun N : ℕ => (C + (L + ε / 2)) / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlog_div (ε / 2) (half_pos hε)
  refine ⟨max (max J 2) N₁, fun N hN => ?_⟩
  have hJN : J ≤ N := le_trans (le_trans (le_max_left J 2) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right J 2) (le_max_left _ _)) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by omega) hN2))
  have hsum_split : ∑ j ∈ Finset.range N, μ j =
      (∑ j ∈ Finset.range J, μ j) + ∑ j ∈ Finset.Ico J N, μ j := by
    rw [← Finset.sum_range_add_sum_Ico _ hJN]
  have hharm_split : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) =
      (∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1)) +
      ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ hJN]
  have htail_up : ∑ j ∈ Finset.Ico J N, μ j ≤
      (L + ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hJ j hjJ)).2
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ hj1]
    linarith
  have htail_lo : (L - ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.Ico J N, μ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hJ j hjJ)).1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_iff₀ hj1]
    linarith
  have hC_ge : ∑ j ∈ Finset.range J, μ j ≤ C := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : μ j ≤ |μ j| := le_abs_self _
    have h2 : (0 : ℝ) ≤ (L + ε / 2) / ((j : ℝ) + 1) := by positivity
    linarith
  have hC_ge_harm : (L + ε / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ≤ C := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_one_div]
    linarith [abs_nonneg (μ j)]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
  have herr_small : (C + (L + ε / 2)) / Real.log (N : ℝ) < ε / 2 := by
    have hd := hN₁ N hNN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hlog_pos))] at hd
    exact hd
  have hup_sum : ∑ j ∈ Finset.range N, μ j ≤
      C + (L + ε / 2) * (1 + Real.log (N : ℝ)) := by
    have h1 : ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) ≤
        ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
      have := Finset.sum_nonneg (s := Finset.range J) (f := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) (fun _ _ => by positivity)
      linarith
    have h2 := harmonic_upper_bound (Nat.le_trans (by omega : 1 ≤ 2) hN2)
    have h3 : (L + ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) ≤
        (L + ε / 2) * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) (by linarith)
    linarith
  have hlo_sum : (L - ε / 2) * Real.log (N : ℝ) - C ≤ ∑ j ∈ Finset.range N, μ j := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, μ j := Finset.sum_nonneg fun j _ => le_of_lt (hpos j)
    by_cases hLε : 0 ≤ L - ε / 2
    · have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hharm_lo := le_trans hlog_le (harmonic_lower_bound N)
      have hhead_le : (L - ε / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ≤ C := by
        have h1 : (L - ε / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) ≤
            (L + ε / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ => by positivity)
        exact le_trans h1 hC_ge_harm
      have h1 : (L - ε / 2) * Real.log (N : ℝ) ≤
          (L - ε / 2) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hharm_lo hLε
      have hdist : (L - ε / 2) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) =
          (L - ε / 2) * ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1) +
          (L - ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [hharm_split, mul_add]
      linarith
    · have hneg : (L - ε / 2) * Real.log (N : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hLε)) (le_of_lt hlog_pos)
      have hfull_nn : 0 ≤ ∑ j ∈ Finset.range N, μ j := Finset.sum_nonneg fun j _ => le_of_lt (hpos j)
      linarith
  rw [Real.dist_eq, abs_lt]
  unfold dixmierAvg
  constructor
  · have hdiv := div_le_div_of_nonneg_right hlo_sum (le_of_lt hlog_pos)
    have heq : ((L - ε / 2) * Real.log (N : ℝ) - C) / Real.log (N : ℝ) =
        L - ε / 2 - C / Real.log (N : ℝ) := by
      field_simp [ne_of_gt hlog_pos]
    have hCdiv : C / Real.log (N : ℝ) ≤ (C + (L + ε / 2)) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog_pos)
    linarith
  · have hdiv := div_le_div_of_nonneg_right hup_sum (le_of_lt hlog_pos)
    have heq : (C + (L + ε / 2) * (1 + Real.log (N : ℝ))) / Real.log (N : ℝ) =
        L + ε / 2 + (C + (L + ε / 2)) / Real.log (N : ℝ) := by
      field_simp [ne_of_gt hlog_pos]; ring
    linarith

private theorem tsum_nat_succ_rpow_eq (s : ℝ) (hs : 1 < s) :
    (∑' j : ℕ, ((j : ℝ) + 1) ^ (-s)) = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    (Real.summable_one_div_nat_rpow.mpr hs)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Real.zero_rpow hs0, div_zero, zero_add]
  refine tsum_congr fun j => ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem tendsto_specZeta {μ : ℕ → ℝ} {L : ℝ}
    (hpos : ∀ j : ℕ, 0 < μ j) (hL : 0 ≤ L)
    (hasymp : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) atTop (nhds L)) :
    Tendsto (fun s : ℝ => (s - 1) * specZeta μ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hasymp (ε / 2) (half_pos hε)
  let M : ℝ := L + ε / 2
  let m : ℝ := max (L - ε / 2) 0
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hm_nn : 0 ≤ m := le_max_right _ _
  have hm_ge : L - ε / 2 ≤ m := le_max_left _ _
  have hbounds : ∀ s : ℝ, 1 < s →
      m ^ s * ((∑' n : ℕ, 1 / (n : ℝ) ^ s) - ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)) ≤
        specZeta μ s ∧
      specZeta μ s ≤
        (∑ j ∈ Finset.range J, (μ j) ^ s) + M ^ s * (∑' n : ℕ, 1 / (n : ℝ) ^ s) := by
    intro s hs
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have hs_nn : 0 ≤ s := le_of_lt hs_pos
    have hbase_sum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
      have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := Real.summable_one_div_nat_rpow.mpr hs
      exact (summable_nat_add_iff 1).mpr h1 |>.congr fun j => by
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]
    have htail_le : ∀ j : ℕ, J ≤ j → (μ j) ^ s ≤ M ^ s * ((j : ℝ) + 1) ^ (-s) := by
      intro j hj
      have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hJ j hj)).2
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hμ_le : μ j ≤ M * ((j : ℝ) + 1)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hj1]; dsimp only [M]; linarith
      calc (μ j) ^ s ≤ (M * ((j : ℝ) + 1)⁻¹) ^ s :=
            Real.rpow_le_rpow (le_of_lt (hpos j)) hμ_le hs_nn
        _ = M ^ s * ((j : ℝ) + 1) ^ (-s) := by
            rw [Real.mul_rpow (le_of_lt hM_pos) (inv_nonneg.mpr (le_of_lt hj1)),
              Real.inv_rpow (le_of_lt hj1), Real.rpow_neg (le_of_lt hj1)]
    have htail_ge : ∀ j : ℕ, J ≤ j → m ^ s * ((j : ℝ) + 1) ^ (-s) ≤ (μ j) ^ s := by
      intro j hj
      have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hJ j hj)).1
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hμ_ge : m * ((j : ℝ) + 1)⁻¹ ≤ μ j := by
        rw [← div_eq_mul_inv, div_le_iff₀ hj1]
        by_cases h : 0 ≤ L - ε / 2
        · have hm_eq : m = L - ε / 2 := max_eq_left h
          rw [hm_eq]; linarith
        · have hm_eq : m = 0 := max_eq_right (le_of_lt (not_le.mp h))
          rw [hm_eq]; exact mul_nonneg (le_of_lt (hpos j)) (le_of_lt hj1)
      calc m ^ s * ((j : ℝ) + 1) ^ (-s)
          = (m * ((j : ℝ) + 1)⁻¹) ^ s := by
            rw [Real.mul_rpow hm_nn (inv_nonneg.mpr (le_of_lt hj1)),
              Real.inv_rpow (le_of_lt hj1), Real.rpow_neg (le_of_lt hj1)]
        _ ≤ (μ j) ^ s :=
            Real.rpow_le_rpow (mul_nonneg hm_nn (inv_nonneg.mpr (le_of_lt hj1))) hμ_ge hs_nn
    have hμ_sum : Summable (fun j : ℕ => (μ j) ^ s) := by
      rw [← summable_nat_add_iff J]
      refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (le_of_lt (hpos _)) s) ?_
        (((summable_nat_add_iff J).mpr hbase_sum).mul_left (M ^ s))
      intro j
      exact htail_le (j + J) (Nat.le_add_left J j)
    have hsplit_μ : specZeta μ s =
        (∑ j ∈ Finset.range J, (μ j) ^ s) + ∑' j : ℕ, (μ (j + J)) ^ s := by
      unfold specZeta
      exact (hμ_sum.sum_add_tsum_nat_add J).symm
    have hsplit_base : (∑' n : ℕ, 1 / (n : ℝ) ^ s) =
        (∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)) + ∑' j : ℕ, (((j + J : ℕ) : ℝ) + 1) ^ (-s) := by
      rw [← tsum_nat_succ_rpow_eq s hs]
      exact (hbase_sum.sum_add_tsum_nat_add J).symm
    have htail_sum_le : (∑' j : ℕ, (μ (j + J)) ^ s) ≤
        M ^ s * ∑' j : ℕ, (((j + J : ℕ) : ℝ) + 1) ^ (-s) := by
      rw [← tsum_mul_left]
      exact ((summable_nat_add_iff J).mpr hμ_sum).tsum_le_tsum
        (fun j => htail_le (j + J) (Nat.le_add_left J j))
        (((summable_nat_add_iff J).mpr hbase_sum).mul_left (M ^ s))
    have htail_sum_ge : m ^ s * ∑' j : ℕ, (((j + J : ℕ) : ℝ) + 1) ^ (-s) ≤
        ∑' j : ℕ, (μ (j + J)) ^ s := by
      rw [← tsum_mul_left]
      exact (((summable_nat_add_iff J).mpr hbase_sum).mul_left (m ^ s)).tsum_le_tsum
        (fun j => htail_ge (j + J) (Nat.le_add_left J j))
        ((summable_nat_add_iff J).mpr hμ_sum)
    have hhead_nn : 0 ≤ ∑ j ∈ Finset.range J, (μ j) ^ s :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (le_of_lt (hpos j)) s
    have hbase_head_nn : 0 ≤ ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (by positivity) _
    constructor
    · rw [hsplit_μ, hsplit_base]
      have hsub : ((∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)) +
          ∑' j : ℕ, (((j + J : ℕ) : ℝ) + 1) ^ (-s)) -
          ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s) =
          ∑' j : ℕ, (((j + J : ℕ) : ℝ) + 1) ^ (-s) := by ring
      rw [hsub]
      linarith
    · rw [hsplit_μ, hsplit_base]
      have hmul_nn : 0 ≤ M ^ s * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s) :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hM_pos) s) hbase_head_nn
      linarith
  have hzeta_lim : Tendsto (fun s : ℝ => (s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    tendsto_sub_mul_tsum_nat_rpow
  have hup_lim : Tendsto
      (fun s : ℝ => (s - 1) * (∑ j ∈ Finset.range J, (μ j) ^ s) +
        M ^ s * ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds M) := by
    have hhead_cont : Continuous (fun s : ℝ => (s - 1) * ∑ j ∈ Finset.range J, (μ j) ^ s) := by
      refine (continuous_id.sub continuous_const).mul ?_
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt (hpos j)))
    have h1 : Tendsto (fun s : ℝ => (s - 1) * ∑ j ∈ Finset.range J, (μ j) ^ s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa using (hhead_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hM_cont : Continuous (fun s : ℝ => M ^ s) :=
      continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hM_pos))
    have h2 : Tendsto (fun s : ℝ => M ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds M) := by
      simpa using (hM_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using h1.add (h2.mul hzeta_lim)
  have hlo_lim : Tendsto
      (fun s : ℝ => m ^ s * ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s -
        (s - 1) * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds m) := by
    have hhead_cont : Continuous (fun s : ℝ => (s - 1) * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)) := by
      refine (continuous_id.sub continuous_const).mul ?_
      exact continuous_finsetSum _ fun j _ =>
        continuous_const.rpow continuous_neg (fun _ => Or.inl (by positivity))
    have h1 : Tendsto (fun s : ℝ => (s - 1) * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa using (hhead_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hm_lim : Tendsto (fun s : ℝ => m ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds m) := by
      by_cases hm0 : m = 0
      · rw [hm0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hs))).symm
      · have hcont : Continuous (fun s : ℝ => m ^ s) :=
          continuous_const.rpow continuous_id (fun _ => Or.inl hm0)
        simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using hm_lim.mul (hzeta_lim.sub h1)
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hup_lim (ε / 2) (half_pos hε)
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlo_lim (ε / 2) (half_pos hε)
  refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, fun s hs_mem hs_dist => ?_⟩
  have hs1 : 1 < s := hs_mem
  have hs_sub : 0 < s - 1 := sub_pos.mpr hs1
  obtain ⟨hlo, hhi⟩ := hbounds s hs1
  have hlo' : m ^ s * ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s -
      (s - 1) * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-s)) ≤ (s - 1) * specZeta μ s := by
    have h := mul_le_mul_of_nonneg_left hlo (le_of_lt hs_sub)
    linarith
  have hhi' : (s - 1) * specZeta μ s ≤
      (s - 1) * (∑ j ∈ Finset.range J, (μ j) ^ s) +
        M ^ s * ((s - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ s) := by
    have h := mul_le_mul_of_nonneg_left hhi (le_of_lt hs_sub)
    linarith
  have hup_err := abs_lt.mp (by have h := hd₁ hs_mem (lt_of_lt_of_le hs_dist (min_le_left _ _)); rwa [Real.dist_eq] at h)
  have hlo_err := abs_lt.mp (by have h := hd₂ hs_mem (lt_of_lt_of_le hs_dist (min_le_right _ _)); rwa [Real.dist_eq] at h)
  have hM_eq : M = L + ε / 2 := rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 5. Trace properties of `P ↦ Res_{s=1} Tr(P^s)` and low-dimensional calibrations -/

private theorem specZeta_comp_equiv (μ : ℕ → ℝ) (σ : ℕ ≃ ℕ) (s : ℝ) :
    specZeta (μ ∘ σ) s = specZeta μ s :=
  σ.tsum_eq (fun j => (μ j) ^ s)

private theorem tendsto_specZeta_const_mul {μ : ℕ → ℝ} {c L : ℝ}
    (hnn : ∀ j : ℕ, 0 ≤ μ j) (hc : 0 < c)
    (hlim : Tendsto (fun s : ℝ => (s - 1) * specZeta μ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds L)) :
    Tendsto (fun s : ℝ => (s - 1) * specZeta (fun j => c * μ j) s)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (c * L)) := by
  have hc_cont : Continuous (fun s : ℝ => c ^ s) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl (ne_of_gt hc))
  have hc_lim : Tendsto (fun s : ℝ => c ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds c) := by
    simpa using (hc_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine (hc_lim.mul hlim).congr fun s => ?_
  unfold specZeta
  have heq : (∑' j : ℕ, (c * μ j) ^ s) = c ^ s * ∑' j : ℕ, (μ j) ^ s := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    exact Real.mul_rpow (le_of_lt hc) (hnn j)
  rw [heq]
  ring

private theorem calibrations_dim1_dim2 :
    torusWodzickiResidue 1 = 4 * Real.pi ∧
    1 / ((1 : ℝ) * (2 * Real.pi) ^ 1) * torusWodzickiResidue 1 = 2 ∧
    1 / (2 * Real.pi) ^ 1 * torusWodzickiResidue 1 = 2 ∧
    torusWodzickiResidue 2 = 8 * Real.pi ^ 3 ∧
    1 / ((2 : ℝ) * (2 * Real.pi) ^ 2) * torusWodzickiResidue 2 = Real.pi ∧
    1 / (2 * Real.pi) ^ 2 * torusWodzickiResidue 2 = 2 * Real.pi := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hG1 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hB1 : unitBallVol 1 = 2 := by
    unfold unitBallVol
    rw [pow_one, Nat.cast_one, hG1]
    have hsq : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hsq]
  have hA1 : unitSphereArea 1 = 2 := by
    unfold unitSphereArea; rw [Nat.cast_one, one_mul, hB1]
  have hW1 : torusWodzickiResidue 1 = 4 * Real.pi := by
    unfold torusWodzickiResidue; rw [pow_one, hA1]; ring
  have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    norm_num [Real.Gamma_two]
  have hB2 : unitBallVol 2 = Real.pi := by
    unfold unitBallVol
    rw [Nat.cast_ofNat, hG2, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hA2 : unitSphereArea 2 = 2 * Real.pi := by
    unfold unitSphereArea; rw [Nat.cast_ofNat, hB2]
  have hW2 : torusWodzickiResidue 2 = 8 * Real.pi ^ 3 := by
    unfold torusWodzickiResidue; rw [hA2]; ring
  refine ⟨hW1, ?_, ?_, hW2, ?_, ?_⟩
  · rw [hW1]; field_simp [hpi]; ring
  · rw [hW1]; field_simp [hpi]; ring
  · rw [hW2]; field_simp [hpi]; ring
  · rw [hW2]; field_simp [hpi]; ring

end OMA.S_mo_315580

theorem OMA.solution : type_of% @OMA.S_mo_315580.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, OMA.S_mo_315580.calibrations_dim1_dim2⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hW_pos := OMA.S_mo_315580.torusWodzickiResidue_pos hn
    have hA_pos := OMA.S_mo_315580.unitSphereArea_pos hn
    refine ⟨?_, ?_, ?_, hW_pos, ?_⟩
    · rw [OMA.S_mo_315580.inv_n_two_pi_mul_wres hn]
      exact OMA.S_mo_315580.tendsto_torusPowerZeta hn
    · rw [OMA.S_mo_315580.inv_two_pi_mul_wres n]
      exact OMA.S_mo_315580.tendsto_torusLaplacianZeta hn
    · rw [OMA.S_mo_315580.inv_two_pi_mul_wres n, OMA.S_mo_315580.inv_n_two_pi_mul_wres hn]
      field_simp [hn_ne]
    · rw [OMA.S_mo_315580.inv_two_pi_mul_wres n, OMA.S_mo_315580.inv_n_two_pi_mul_wres hn]
      constructor
      · intro heq
        have h1 : (n : ℝ) * OMA.S_mo_315580.unitSphereArea n = OMA.S_mo_315580.unitSphereArea n := by
          have := (eq_div_iff hn_ne).mp heq
          linarith
        have h2 : (n : ℝ) = 1 := by
          have := mul_right_cancel₀ (ne_of_gt hA_pos) (h1.trans (one_mul _).symm)
          exact this
        exact_mod_cast h2
      · intro h1
        subst h1
        simp
  · intro μ L hpos hL hasymp
    exact ⟨OMA.S_mo_315580.tendsto_dixmierAvg hpos hL hasymp,
      OMA.S_mo_315580.tendsto_specZeta hpos hL hasymp⟩
  · exact OMA.S_mo_315580.specZeta_comp_equiv
  · intro μ c L hnn hc hlim
    exact OMA.S_mo_315580.tendsto_specZeta_const_mul hnn hc hlim
  · intro μ ν L₁ L₂ hμ hν hL₁ hL₂ hasymp₁ hasymp₂
    have hpos : ∀ j : ℕ, 0 < μ j + ν j := fun j => add_pos (hμ j) (hν j)
    have hL : 0 ≤ L₁ + L₂ := add_nonneg hL₁ hL₂
    have hasymp : Filter.Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (μ j + ν j))
        Filter.atTop (nhds (L₁ + L₂)) :=
      (hasymp₁.add hasymp₂).congr fun j => by ring
    exact ⟨OMA.S_mo_315580.tendsto_dixmierAvg hpos hL hasymp,
      OMA.S_mo_315580.tendsto_specZeta hpos hL hasymp⟩
