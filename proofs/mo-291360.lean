import OMAStatements.S_mo_291360
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace OMA.Proof_mo_291360

open scoped ContDiff

open Set Filter MeasureTheory
open scoped Topology

/-! ### Part A: Smooth Euclidean Sard's theorem (Milnor–Pontryagin induction) -/

/-- The set of surjective continuous linear maps between finite-dimensional real normed spaces
is open in operator norm. -/
lemma isOpen_surjective_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Function.Surjective L} := by
  rw [Metric.isOpen_iff]
  intro L₀ hL₀
  have hsurj : Function.Surjective (L₀ : E →ₗ[ℝ] F) := hL₀
  obtain ⟨Rlin, hRlin⟩ : ∃ R : F →ₗ[ℝ] E, (L₀ : E →ₗ[ℝ] F).comp R = LinearMap.id :=
    Module.projective_lifting_property (L₀ : E →ₗ[ℝ] F) LinearMap.id hsurj
  let R : F →L[ℝ] E := Rlin.toContinuousLinearMap
  have hLR : ∀ y : F, L₀ (R y) = y := fun y =>
    LinearMap.congr_fun hRlin y
  refine ⟨(‖R‖ + 1)⁻¹, inv_pos.mpr (by linarith [norm_nonneg R]), ?_⟩
  intro L hL
  have hdist : ‖L - L₀‖ < (‖R‖ + 1)⁻¹ := by rwa [Metric.mem_ball, dist_eq_norm] at hL
  let T : F →L[ℝ] F := L.comp R
  have hT_inj : Function.Injective T := by
    intro y₁ y₂ hy
    by_contra hne
    have hpos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hid : y₁ - y₂ = -((L - L₀) (R (y₁ - y₂))) := by
      have h0 : L (R (y₁ - y₂)) = 0 := by
        change T (y₁ - y₂) = 0; rw [map_sub, hy, sub_self]
      rw [show (L - L₀) (R (y₁ - y₂)) = L (R (y₁ - y₂)) - L₀ (R (y₁ - y₂)) from rfl,
        h0, hLR, zero_sub, neg_neg]
    have hle : ‖y₁ - y₂‖ ≤ ‖L - L₀‖ * ‖R‖ * ‖y₁ - y₂‖ := by
      calc ‖y₁ - y₂‖ = ‖(L - L₀) (R (y₁ - y₂))‖ := by conv_lhs => rw [hid]; rw [norm_neg]
        _ ≤ ‖L - L₀‖ * ‖R (y₁ - y₂)‖ := (L - L₀).le_opNorm _
        _ ≤ ‖L - L₀‖ * (‖R‖ * ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
        _ = ‖L - L₀‖ * ‖R‖ * ‖y₁ - y₂‖ := by ring
    have hlt1 : ‖L - L₀‖ * ‖R‖ < 1 := by
      have hRp : 0 < ‖R‖ + 1 := by linarith [norm_nonneg R]
      have h1 : ‖L - L₀‖ * (‖R‖ + 1) < 1 := by
        calc ‖L - L₀‖ * (‖R‖ + 1) < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) :=
              mul_lt_mul_of_pos_right hdist hRp
          _ = 1 := inv_mul_cancel₀ hRp.ne'
      nlinarith [norm_nonneg (L - L₀)]
    nlinarith [mul_lt_mul_of_pos_right hlt1 hpos]
  have hT_surj : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp hT_inj
  intro y
  obtain ⟨z, hz⟩ := hT_surj y
  exact ⟨R z, hz⟩

/-- Lindelöf localization for measure-zero images in a second-countable space. -/
lemma measure_image_eq_zero_of_locally {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] (μ : Measure Y) (F : X → Y) (S : Set X)
    (hloc : ∀ x ∈ S, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ μ (F '' (S ∩ V)) = 0) :
    μ (F '' S) = 0 := by
  choose V hVo hxV hV0 using fun x : S => hloc x.1 x.2
  obtain ⟨t, htc, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V (fun x => hVo x)
  have hsub : S ⊆ ⋃ x ∈ t, S ∩ V x := by
    intro a ha
    have hmem : a ∈ ⋃ x : S, V x := mem_iUnion.mpr ⟨⟨a, ha⟩, hxV ⟨a, ha⟩⟩
    rw [← hcov] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨x, hxt, hax⟩
    exact mem_iUnion₂.mpr ⟨x, hxt, ha, hax⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_iUnion₂]
  exact measure_biUnion_null_iff htc |>.mpr (fun x _ => hV0 x)

/-- Iterated mean-value Taylor estimate at a point where derivatives `1..r` vanish. -/
lemma norm_sub_le_pow_of_iteratedFDeriv_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {r : ℕ} {x₀ : E} {R C : ℝ} (hC : 0 ≤ C)
    (hball : Metric.closedBall x₀ R ⊆ U)
    (hbound : ∀ z ∈ Metric.closedBall x₀ R, ‖iteratedFDeriv ℝ (r + 1) f z‖ ≤ C)
    {x y : E} (hx : x ∈ Metric.closedBall x₀ R) (hy : y ∈ Metric.closedBall x₀ R)
    (hzero : ∀ j : ℕ, 1 ≤ j → j ≤ r → iteratedFDeriv ℝ j f x = 0) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (r + 1) := by
  have hstep : ∀ s : ℕ, 1 ≤ s → s ≤ r + 1 →
      ∀ z ∈ Metric.closedBall x₀ R,
        ‖iteratedFDeriv ℝ (r + 1 - s) f z - iteratedFDeriv ℝ (r + 1 - s) f x‖ ≤
          C * ‖z - x‖ ^ s := by
    intro s hs1 hsr
    induction s with
    | zero => omega
    | succ t iht =>
      intro z hz
      let m : ℕ := r - t
      have hm_eq : r + 1 - (t + 1) = m := by omega
      rw [hm_eq]
      let S : Set E := Metric.closedBall x₀ R ∩ Metric.closedBall x ‖z - x‖
      have hSconv : Convex ℝ S := (convex_closedBall x₀ R).inter (convex_closedBall x ‖z - x‖)
      have hxS : x ∈ S := ⟨hx, Metric.mem_closedBall_self (norm_nonneg _)⟩
      have hzS : z ∈ S := ⟨hz, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
      have hfd : ∀ w ∈ S, HasFDerivWithinAt (iteratedFDeriv ℝ m f)
          (fderiv ℝ (iteratedFDeriv ℝ m f) w) S w := fun w hw =>
        (((hf.contDiffAt (hU.mem_nhds (hball hw.1))).iteratedFDeriv_right
          (m := ∞) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + m ≤ ⊤))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt
      have hfder_norm : ∀ w ∈ S, ‖fderiv ℝ (iteratedFDeriv ℝ m f) w‖ ≤ C * ‖z - x‖ ^ t := by
        intro w hw
        rw [norm_fderiv_iteratedFDeriv]
        by_cases ht0 : t = 0
        · subst ht0
          have hm1 : m + 1 = r + 1 := by omega
          rw [hm1, pow_zero, mul_one]
          exact hbound w hw.1
        · have hm1 : 1 ≤ m + 1 ∧ m + 1 ≤ r := ⟨by omega, by omega⟩
          have hzx : iteratedFDeriv ℝ (m + 1) f x = 0 := hzero (m + 1) hm1.1 hm1.2
          have hih := iht (by omega) (by omega) w hw.1
          have hrm : r + 1 - t = m + 1 := by omega
          rw [hrm, hzx, sub_zero] at hih
          have hwx : ‖w - x‖ ≤ ‖z - x‖ := by
            have := hw.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
          exact hih.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hwx t) hC)
      have hmvt := hSconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hfder_norm hxS hzS
      calc ‖iteratedFDeriv ℝ m f z - iteratedFDeriv ℝ m f x‖
          ≤ C * ‖z - x‖ ^ t * ‖z - x‖ := hmvt
        _ = C * ‖z - x‖ ^ (t + 1) := by ring
  have h := hstep (r + 1) (by omega) le_rfl y hy
  rw [Nat.sub_self] at h
  calc ‖f y - f x‖
      = ‖(iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x) Fin.elim0‖ := by
        simp [iteratedFDeriv_zero_apply]
    _ ≤ ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x‖ *
        ∏ i : Fin 0, ‖(Fin.elim0 : Fin 0 → E) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 f x‖ := by simp
    _ ≤ C * ‖y - x‖ ^ (r + 1) := h

/-- Volume of a closed sup-norm ball (cube) in `Fin m → ℝ`. -/
lemma volume_pi_closedBall {m : ℕ} (y : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall y R) = ENNReal.ofReal ((2 * R) ^ m) := by
  rw [closedBall_pi _ hR, volume_pi_pi]
  simp only [Real.closedBall_eq_Icc, Real.volume_Icc,
    show ∀ i : Fin m, y i + R - (y i - R) = 2 * R from fun i => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]

/-- Part 1 of Sard: the `K`-flat critical set (where derivatives `1..K` all vanish) has
measure-zero image in `Fin m → ℝ` for every `m ≥ 1`. -/
lemma sard_flat_part {K m : ℕ} (hm : 1 ≤ m)
    {U : Set (Fin K → ℝ)} {F : (Fin K → ℝ) → (Fin m → ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    let flat := {x ∈ U | ∀ j : ℕ, 1 ≤ j → j ≤ K → iteratedFDeriv ℝ j F x = 0}
    volume (F '' flat) = 0 := by
  intro flat
  refine measure_image_eq_zero_of_locally volume F flat ?_
  intro x₀ hx₀
  obtain ⟨R₀, hR₀, hsub₀⟩ := Metric.isOpen_iff.mp hU x₀ hx₀.1
  let r : ℝ := R₀ / 2
  have hr : 0 < r := half_pos hR₀
  have hQsub : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hsub₀
  have hQcomp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hcont_ifd : ContinuousOn (fun z => ‖iteratedFDeriv ℝ (K + 1) F z‖)
      (Metric.closedBall x₀ r) := by
    intro z hz
    exact (((hF.contDiffAt (hU.mem_nhds (hQsub hz))).iteratedFDeriv_right
      (m := ∞)
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (K + 1) ≤ ⊤))).continuousAt.norm).continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hQcomp.exists_bound_of_continuousOn hcont_ifd
  let C : ℝ := max 0 C₀
  have hC : 0 ≤ C := le_max_left _ _
  have hCb : ∀ z ∈ Metric.closedBall x₀ r, ‖iteratedFDeriv ℝ (K + 1) F z‖ ≤ C := fun z hz =>
    (Real.le_norm_self _).trans ((hC₀ z hz).trans (le_max_right 0 C₀))
  refine ⟨Metric.ball x₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  let A : ℝ := (2 * C * (2 * r) ^ (K + 1)) ^ m
  have hA : 0 ≤ A := by positivity
  have hbound_N : ∀ N : ℕ, 1 ≤ N →
      volume (F '' (flat ∩ Metric.ball x₀ r)) ≤ ENNReal.ofReal (A / (N : ℝ)) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let δ : ℝ := r / (N : ℝ)
    have hδ : 0 < δ := div_pos hr hNpos
    let center : (Fin K → Fin N) → (Fin K → ℝ) := fun α i =>
      (x₀ i - r) + (2 * ((α i : ℕ) : ℝ) + 1) * δ
    let cube : (Fin K → Fin N) → Set (Fin K → ℝ) := fun α => Metric.closedBall (center α) δ
    have hcube_sub : ∀ α : Fin K → Fin N, cube α ⊆ Metric.closedBall x₀ r := by
      intro α z hz
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
      intro i
      have hzi : |z i - center α i| ≤ δ := by
        have := (pi_norm_le_iff_of_nonneg hδ.le).mp
          (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz) i
        simpa [Real.norm_eq_abs] using this
      have hα0 : (0 : ℝ) ≤ ((α i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hα1 : ((α i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (α i).isLt
      have hNr : (N : ℝ) * δ = r := mul_div_cancel₀ r hNpos.ne'
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; rw [abs_le] at hzi
      dsimp only [center] at hzi
      constructor <;> nlinarith
    have hcov : Metric.ball x₀ r ⊆ ⋃ α : Fin K → Fin N, cube α := by
      intro z hz
      have hzb : ∀ i : Fin K, x₀ i - r < z i ∧ z i < x₀ i + r := by
        intro i
        have hi : |z i - x₀ i| < r := by
          have := (norm_le_pi_norm (z - x₀) i).trans_lt
            (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
          simpa [Real.norm_eq_abs] using this
        exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
      let α : Fin K → Fin N := fun i =>
        ⟨Nat.floor ((z i - (x₀ i - r)) / (2 * δ)), by
          have hnn : 0 ≤ (z i - (x₀ i - r)) / (2 * δ) :=
            div_nonneg (by linarith [(hzb i).1]) (by positivity)
          rw [Nat.floor_lt hnn, div_lt_iff₀ (by positivity)]
          have hNr : (N : ℝ) * (2 * δ) = 2 * r := by
            dsimp [δ]; field_simp [hNpos.ne']
          linarith [(hzb i).2]⟩
      refine mem_iUnion.mpr ⟨α, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le]
      intro i
      have hnn : 0 ≤ (z i - (x₀ i - r)) / (2 * δ) :=
        div_nonneg (by linarith [(hzb i).1]) (by positivity)
      have hfl1 := Nat.floor_le hnn
      have hfl2 := (Nat.lt_floor_add_one ((z i - (x₀ i - r)) / (2 * δ))).le
      rw [le_div_iff₀ (by positivity)] at hfl1
      rw [div_le_iff₀ (by positivity)] at hfl2
      change |z i - ((x₀ i - r) +
        (2 * ((Nat.floor ((z i - (x₀ i - r)) / (2 * δ)) : ℕ) : ℝ) + 1) * δ)| ≤ δ
      rw [abs_le]
      constructor <;> linarith
    let R_N : ℝ := C * (2 * δ) ^ (K + 1)
    have hRN : 0 ≤ R_N := by positivity
    have hcube_vol : ∀ α : Fin K → Fin N,
        volume (F '' (flat ∩ cube α)) ≤ ENNReal.ofReal ((2 * R_N) ^ m) := by
      intro α
      by_cases hne : (flat ∩ cube α).Nonempty
      · obtain ⟨x, hxfl, hxc⟩ := hne
        have himg : F '' (flat ∩ cube α) ⊆ Metric.closedBall (F x) R_N := by
          rintro _ ⟨y, ⟨_, hyc⟩, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hdist : ‖y - x‖ ≤ 2 * δ := by
            calc ‖y - x‖ = dist y x := (dist_eq_norm y x).symm
              _ ≤ dist y (center α) + dist (center α) x := dist_triangle _ _ _
              _ ≤ δ + δ := add_le_add hyc (by rwa [dist_comm])
              _ = 2 * δ := by ring
          calc ‖F y - F x‖
              ≤ C * ‖y - x‖ ^ (K + 1) :=
                norm_sub_le_pow_of_iteratedFDeriv_zero hU hF hC hQsub hCb
                  (hcube_sub α hxc) (hcube_sub α hyc) hxfl.2
            _ ≤ C * (2 * δ) ^ (K + 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hdist (K + 1)) hC
        exact (measure_mono himg).trans_eq (volume_pi_closedBall (F x) hRN)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, measure_empty]
        exact bot_le
    have hsub_all : F '' (flat ∩ Metric.ball x₀ r) ⊆ ⋃ α : Fin K → Fin N, F '' (flat ∩ cube α) := by
      rintro _ ⟨z, ⟨hzf, hzb⟩, rfl⟩
      rcases mem_iUnion.mp (hcov hzb) with ⟨α, hzα⟩
      exact mem_iUnion.mpr ⟨α, ⟨z, ⟨hzf, hzα⟩, rfl⟩⟩
    calc volume (F '' (flat ∩ Metric.ball x₀ r))
        ≤ ∑ α : Fin K → Fin N, volume (F '' (flat ∩ cube α)) :=
          (measure_mono hsub_all).trans (measure_iUnion_fintype_le (μ := volume) _)
      _ ≤ ∑ _α : Fin K → Fin N, ENNReal.ofReal ((2 * R_N) ^ m) :=
          Finset.sum_le_sum (fun α _ => hcube_vol α)
      _ = ENNReal.ofReal (((N : ℝ) ^ K) * (2 * R_N) ^ m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg N),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (A / (N : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : (2 * R_N) ^ m = A / ((N : ℝ) ^ (m * (K + 1))) := by
            dsimp only [R_N, δ, A]
            have h1 : 2 * (C * (2 * (r / (N : ℝ))) ^ (K + 1)) =
                (2 * C * (2 * r) ^ (K + 1)) / ((N : ℝ) ^ (K + 1)) := by
              rw [← mul_div_assoc, div_pow, mul_div_assoc', mul_div_assoc', ← mul_assoc]
            rw [h1, div_pow, ← pow_mul, mul_comm (K + 1) m]
          rw [hrew, mul_div_assoc']
          rw [div_le_div_iff₀ (pow_pos hNpos _) hNpos]
          have hexp : K + 1 ≤ m * (K + 1) := le_mul_of_one_le_left (Nat.zero_le _) hm
          have hpow : (N : ℝ) ^ (K + 1) ≤ (N : ℝ) ^ (m * (K + 1)) :=
            pow_le_pow_right₀ (by exact_mod_cast hN) hexp
          rw [show (N : ℝ) ^ K * A * (N : ℝ) = A * (N : ℝ) ^ (K + 1) by ring]
          exact mul_le_mul_of_nonneg_left hpow hA
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (A / (N : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => A / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at h2
  exact le_antisymm (ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hbound_N⟩)) bot_le

/-- Coordinate diffeomorphism straightening a single scalar function `w` with nonzero `a`-th
directional derivative along `a` at `x₀`. -/
lemma exists_coord_straightening {k : ℕ} {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    {w : (Fin (k + 1) → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w U)
    {x₀ : Fin (k + 1) → ℝ} (hx₀ : x₀ ∈ U) {a : Fin (k + 1)}
    (ha : fderiv ℝ w x₀ (Pi.single a 1) ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (ℝ × (Fin k → ℝ)))
      (V : Set (Fin (k + 1) → ℝ)) (W : Set (ℝ × (Fin k → ℝ))),
      IsOpen V ∧ IsOpen W ∧ x₀ ∈ V ∧ V ⊆ U ∧ V ⊆ e.source ∧ W ⊆ e.target ∧
      BijOn e V W ∧ (∀ x ∈ V, e x = (w x, a.removeNth x)) ∧
      ContDiffOn ℝ ∞ e.symm W ∧
      ∀ p ∈ W, HasFDerivAt e (fderiv ℝ e (e.symm p)) (e.symm p) ∧
        Function.Bijective (fderiv ℝ e (e.symm p)) := by
  let proj : (Fin (k + 1) → ℝ) →L[ℝ] (Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := a.removeNth
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let H : (Fin (k + 1) → ℝ) → ℝ × (Fin k → ℝ) := fun x => (w x, proj x)
  have hHcd : ContDiffAt ℝ ∞ H x₀ :=
    (hw.contDiffAt (hU.mem_nhds hx₀)).prodMk proj.contDiff.contDiffAt
  have hwd : HasFDerivAt w (fderiv ℝ w x₀) x₀ :=
    ((hw.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
  let L : (Fin (k + 1) → ℝ) →L[ℝ] ℝ × (Fin k → ℝ) := (fderiv ℝ w x₀).prod proj
  have hHd : HasFDerivAt H L x₀ := hwd.prodMk proj.hasFDerivAt
  have hLinj : Function.Injective L := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    let u := u₁ - u₂
    have hLu : L u = 0 := by change L u₁ - L u₂ = 0 |> fun _ => _; rw [map_sub, hu, sub_self]
    have hrem : a.removeNth u = 0 := congr_arg Prod.snd hLu
    have hsingle : u = u a • Pi.single a (1 : ℝ) := by
      ext i
      by_cases hia : i = a
      · subst hia; simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hia
        have hj := congr_fun hrem j
        simp only [Fin.removeNth, Pi.zero_apply] at hj
        simp [hj, Fin.succAbove_ne a j]
    have hw0 : fderiv ℝ w x₀ u = 0 := congr_arg Prod.fst hLu
    conv_lhs at hw0 => rw [hsingle]
    rw [map_smul, smul_eq_mul] at hw0
    have hua : u a = 0 := (mul_eq_zero.mp hw0).resolve_right ha
    change u = 0
    rw [hsingle, hua, zero_smul]
  have hfr : Module.finrank ℝ (Fin (k + 1) → ℝ) = Module.finrank ℝ (ℝ × (Fin k → ℝ)) := by
    simp [add_comm]
  have hLbij : Function.Bijective (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin k → ℝ)) :=
    ⟨hLinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hLinj⟩
  let Leq : (Fin (k + 1) → ℝ) ≃L[ℝ] ℝ × (Fin k → ℝ) :=
    (LinearEquiv.ofBijective
      (L : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin k → ℝ)) hLbij).toContinuousLinearEquiv
  have hHd' : HasFDerivAt H (Leq : (Fin (k + 1) → ℝ) →L[ℝ] ℝ × (Fin k → ℝ)) x₀ := hHd
  let e := hHcd.toOpenPartialHomeomorph H hHd' (by simp)
  have hH_on : ContDiffOn ℝ ∞ H U := hw.prodMk proj.contDiff.contDiffOn
  let Ureg : Set (Fin (k + 1) → ℝ) := {z ∈ U | Function.Surjective (fderiv ℝ H z)}
  have hUreg_open : IsOpen Ureg := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hzS⟩
    have hcont : ContinuousAt (fderiv ℝ H) z :=
      ((hH_on.contDiffAt (hU.mem_nhds hzU)).fderiv_right (m := ∞) (by simp)).continuousAt
    have hev : ∀ᶠ q in nhds z, q ∈ U ∧ Function.Surjective (fderiv ℝ H q) :=
      Filter.inter_mem (hU.mem_nhds hzU)
        (hcont.preimage_mem_nhds (isOpen_surjective_clm.mem_nhds hzS))
    exact Metric.eventually_nhds_iff.mp hev
  have hxUreg : x₀ ∈ Ureg := ⟨hx₀, by rw [hHd.fderiv]; exact hLbij.2⟩
  let V : Set (Fin (k + 1) → ℝ) := e.source ∩ Ureg
  have hVo : IsOpen V := e.open_source.inter hUreg_open
  have hxV : x₀ ∈ V := ⟨hHcd.mem_toOpenPartialHomeomorph_source hHd' (by simp), hxUreg⟩
  let W : Set (ℝ × (Fin k → ℝ)) := e.target ∩ e.symm ⁻¹' Ureg
  have hWo : IsOpen W := e.continuousOn_invFun.isOpen_inter_preimage e.open_target hUreg_open
  have hbij : BijOn e V W := by
    refine ⟨fun x hx => ⟨e.map_source hx.1,
        by change e.symm (e x) ∈ Ureg; rw [e.left_inv hx.1]; exact hx.2⟩,
      fun x₁ hx₁ x₂ hx₂ heq => e.injOn hx₁.1 hx₂.1 heq, ?_⟩
    intro p hp
    exact ⟨e.symm p, ⟨e.map_target hp.1, hp.2⟩, e.right_inv hp.1⟩
  have hbij_at : ∀ z ∈ Ureg, Function.Bijective (fderiv ℝ H z) := fun z ⟨_, hzS⟩ =>
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hzS, hzS⟩
  have hVU : V ⊆ U := fun _ hx => hx.2.1
  refine ⟨e, V, W, hVo, hWo, hxV, hVU, inter_subset_left, inter_subset_left,
    hbij, fun _ _ => rfl, ?_, ?_⟩
  · intro p hp
    let z := e.symm p
    have hzUreg : z ∈ Ureg := hp.2
    let Meq : (Fin (k + 1) → ℝ) ≃L[ℝ] ℝ × (Fin k → ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ H z : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin k → ℝ))
        (hbij_at z hzUreg)).toContinuousLinearEquiv
    have hcdz : ContDiffAt ℝ ∞ e z := hH_on.contDiffAt (hU.mem_nhds hzUreg.1)
    have hfdz : HasFDerivAt e (Meq : (Fin (k + 1) → ℝ) →L[ℝ] ℝ × (Fin k → ℝ)) z :=
      (hcdz.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hp.1 hfdz hcdz).contDiffWithinAt
  · intro p hp
    have hzUreg : e.symm p ∈ Ureg := hp.2
    have hcdz : ContDiffAt ℝ ∞ e (e.symm p) := hH_on.contDiffAt (hU.mem_nhds hzUreg.1)
    exact ⟨(hcdz.differentiableAt (by simp)).hasFDerivAt, hbij_at (e.symm p) hzUreg⟩

/-- Smooth Euclidean Sard's theorem: for any `C^∞` map `F : U → ℝᵐ` on an open set
`U ⊆ ℝᵏ` with `m ≥ 1`, the set of critical values has Lebesgue measure zero. -/
theorem sard_smooth :
    ∀ (k m : ℕ), 1 ≤ m →
    ∀ (U : Set (Fin k → ℝ)) (F : (Fin k → ℝ) → (Fin m → ℝ)),
      IsOpen U → ContDiffOn ℝ ∞ F U →
      volume (F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}) = 0
  | 0, m, hm, U, F, _, _ => by
      have hsub : F '' {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)} ⊆ {F 0} := by
        rintro _ ⟨x, _, rfl⟩
        rw [Subsingleton.elim x 0]; rfl
      refine measure_mono_null hsub ?_
      have h0 : Fin m := ⟨0, by omega⟩
      have heq : ({F 0} : Set (Fin m → ℝ)) = Set.univ.pi (fun i => {F 0 i}) := by
        ext y; simp [funext_iff]
      rw [heq, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ h0) (by simp)
  | k + 1, m, hm, U, F, hU, hF => by
      let K : ℕ := k + 1
      let crit : Set (Fin K → ℝ) := {x ∈ U | ¬ Function.Surjective (fderiv ℝ F x)}
      let flat : ℕ → Set (Fin K → ℝ) := fun j =>
        {x ∈ U | ∀ l : ℕ, 1 ≤ l → l ≤ j → iteratedFDeriv ℝ l F x = 0}
      -- Part 1: `flat K`
      have hpart1 : volume (F '' flat K) = 0 := sard_flat_part hm hU hF
      -- Part 2: `flat j \ flat (j + 1)` for `1 ≤ j ≤ k`
      have hpart2 : ∀ j : ℕ, 1 ≤ j → j ≤ k → volume (F '' (flat j \ flat (j + 1))) = 0 := by
        intro j hj1 hjk
        refine measure_image_eq_zero_of_locally volume F (flat j \ flat (j + 1)) ?_
        intro x₀ ⟨hx₀j, hx₀nj⟩
        have hne : iteratedFDeriv ℝ (j + 1) F x₀ ≠ 0 := by
          intro h0; apply hx₀nj
          refine ⟨hx₀j.1, fun l hl1 hlj => ?_⟩
          by_cases hlt : l ≤ j
          · exact hx₀j.2 l hl1 hlt
          · have : l = j + 1 := by omega
            rwa [this]
        have hfder_ne : fderiv ℝ (iteratedFDeriv ℝ j F) x₀ ≠ 0 := by
          intro h0; apply hne
          ext v
          rw [iteratedFDeriv_succ_apply_left, h0]
          simp
        obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hfder_ne
        have ha_ex : ∃ a : Fin K, fderiv ℝ (iteratedFDeriv ℝ j F) x₀ (Pi.single a 1) ≠ 0 := by
          by_contra hall
          have hsum : u = ∑ a : Fin K, u a • Pi.single a (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          rw [hsum, map_sum] at hu
          apply hu
          refine Finset.sum_eq_zero (fun a _ => ?_)
          rw [map_smul]
          have ha0 : fderiv ℝ (iteratedFDeriv ℝ j F) x₀ (Pi.single a 1) = 0 :=
            Classical.not_not.mp (fun h => hall ⟨a, h⟩)
          rw [ha0, smul_zero]
        obtain ⟨a, ha⟩ := ha_ex
        obtain ⟨v, hv⟩ : ∃ v : Fin j → Fin K → ℝ,
            fderiv ℝ (iteratedFDeriv ℝ j F) x₀ (Pi.single a 1) v ≠ 0 := by
          by_contra hall
          exact ha (ContinuousMultilinearMap.ext (fun v =>
            Classical.not_not.mp (fun h => hall ⟨v, h⟩)))
        obtain ⟨b, hb⟩ : ∃ b : Fin m,
            fderiv ℝ (iteratedFDeriv ℝ j F) x₀ (Pi.single a 1) v b ≠ 0 := by
          by_contra hall
          exact hv (funext (fun b => Classical.not_not.mp (fun h => hall ⟨b, h⟩)))
        let evCLM : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin K → ℝ) (Fin m → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj b).comp (ContinuousMultilinearMap.apply ℝ
            (fun _ : Fin j => Fin K → ℝ) (Fin m → ℝ) v)
        let w : (Fin K → ℝ) → ℝ := fun x => evCLM (iteratedFDeriv ℝ j F x)
        have hw_cd : ContDiffOn ℝ ∞ w U := fun x hx =>
          (evCLM.contDiff.contDiffAt.comp x
            ((hF.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (m := ∞)
              (by exact_mod_cast (le_top : (⊤ : ℕ∞) + j ≤ ⊤)))).contDiffWithinAt
        have hw_da : fderiv ℝ w x₀ (Pi.single a 1) ≠ 0 := by
          have hd : HasFDerivAt w (evCLM.comp (fderiv ℝ (iteratedFDeriv ℝ j F) x₀)) x₀ :=
            evCLM.hasFDerivAt.comp x₀
              (((hF.contDiffAt (hU.mem_nhds hx₀j.1)).iteratedFDeriv_right (m := ∞)
                (by exact_mod_cast (le_top : (⊤ : ℕ∞) + j ≤ ⊤))).differentiableAt
                (by simp)).hasFDerivAt
          rw [hd.fderiv]; exact hb
        obtain ⟨e, V, W, hVo, hWo, hxV, hVU, hVe, _, hbij, he_eq, hsymm_cd, _⟩ :=
          exists_coord_straightening hU hw_cd hx₀j.1 hw_da
        let V' : Set (Fin k → ℝ) := {z | ((0 : ℝ), z) ∈ W}
        have hV'o : IsOpen V' := hWo.preimage (Continuous.prodMk_right 0)
        let g : (Fin k → ℝ) → (Fin m → ℝ) := fun z => F (e.symm (0, z))
        have hsymm_maps : MapsTo (fun z : Fin k → ℝ => e.symm (0, z)) V' U := fun z hz => by
          rcases hbij.2.2 hz with ⟨x, hxV', hex⟩
          have hxeq : e.symm (0, z) = x := by rw [← hex, e.left_inv (hVe hxV')]
          dsimp only
          rw [hxeq]; exact hVU hxV'
        have hg_cd : ContDiffOn ℝ ∞ g V' :=
          hF.comp (hsymm_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h))
            hsymm_maps
        refine ⟨V, hVo, hxV, ?_⟩
        have himg : F '' ((flat j \ flat (j + 1)) ∩ V) ⊆
            g '' {z ∈ V' | ¬ Function.Surjective (fderiv ℝ g z)} := by
          rintro _ ⟨x, ⟨⟨hxj, _⟩, hxmV⟩, rfl⟩
          have hwx : w x = 0 := by simp [w, hxj.2 j hj1 le_rfl]
          let z : Fin k → ℝ := a.removeNth x
          have h0z : ((0 : ℝ), z) ∈ W := by
            have := hbij.1 hxmV; rwa [he_eq x hxmV, hwx] at this
          have hsym_x : e.symm (0, z) = x := by
            have hx_eq : e x = (0, z) := by rw [he_eq x hxmV, hwx]
            rw [← hx_eq, e.left_inv (hVe hxmV)]
          refine ⟨z, ⟨h0z, ?_⟩, by simp [g, hsym_x]⟩
          have hFx0 : fderiv ℝ F x = 0 := by
            have h1 := hxj.2 1 le_rfl hj1
            ext u i
            have := congr_arg (fun M => M (fun _ => u) i) h1
            simpa [iteratedFDeriv_one_apply] using this
          have hgz0 : fderiv ℝ g z = 0 := by
            have hds : DifferentiableAt ℝ (fun q : Fin k → ℝ => e.symm (0, q)) z :=
              ((hsymm_cd.contDiffAt (hWo.mem_nhds h0z)).comp z
                (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
            have hdF : DifferentiableAt ℝ F (e.symm (0, z)) :=
              (hF.contDiffAt (hU.mem_nhds (by rw [hsym_x]; exact hxj.1))).differentiableAt
                (by simp)
            have hdc : HasFDerivAt g ((fderiv ℝ F (e.symm (0, z))).comp
                (fderiv ℝ (fun q : Fin k → ℝ => e.symm (0, q)) z)) z :=
              hdF.hasFDerivAt.comp z hds.hasFDerivAt
            rw [hdc.fderiv, hsym_x, hFx0, ContinuousLinearMap.zero_comp]
          rw [hgz0]
          intro hsurj
          obtain ⟨q, hq⟩ := hsurj (fun _ => 1)
          have := congr_fun hq ⟨0, by omega⟩
          simp at this
        exact measure_mono_null himg (sard_smooth k m hm V' g hV'o hg_cd)
      -- Part 3: `crit \ flat 1`
      have hpart3 : volume (F '' (crit \ flat 1)) = 0 := by
        refine measure_image_eq_zero_of_locally volume F (crit \ flat 1) ?_
        intro x₀ ⟨hx₀c, hx₀n1⟩
        have hdf_ne : fderiv ℝ F x₀ ≠ 0 := by
          intro h0; apply hx₀n1
          refine ⟨hx₀c.1, fun l hl1 hl1' => ?_⟩
          have : l = 1 := by omega
          subst this
          ext v i; simp [iteratedFDeriv_one_apply, h0]
        by_cases hm1 : m = 1
        · exfalso; apply hx₀c.2
          subst hm1
          obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hdf_ne
          have hu0 : fderiv ℝ F x₀ u 0 ≠ 0 := by
            intro hz; apply hu; ext i
            rw [Subsingleton.elim i 0]; exact hz
          intro y
          refine ⟨(y 0 / fderiv ℝ F x₀ u 0) • u, ?_⟩
          ext i
          rw [Subsingleton.elim i 0]
          simp [div_mul_cancel₀ _ hu0]
        · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
          have hm' : 1 ≤ m' := by omega
          have hab : ∃ (a : Fin K) (b : Fin (m' + 1)),
              fderiv ℝ (fun x => F x b) x₀ (Pi.single a 1) ≠ 0 := by
            obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hdf_ne
            have ha_ex : ∃ a : Fin K, fderiv ℝ F x₀ (Pi.single a 1) ≠ 0 := by
              by_contra hall
              have hsum : u = ∑ a : Fin K, u a • Pi.single a (1 : ℝ) := by
                ext i; simp [Finset.sum_apply, Pi.single_apply]
              rw [hsum, map_sum] at hu
              exact hu (Finset.sum_eq_zero (fun a _ => by
                rw [map_smul, Classical.not_not.mp (fun h => hall ⟨a, h⟩), smul_zero]))
            obtain ⟨a, ha⟩ := ha_ex
            obtain ⟨b, hb⟩ : ∃ b : Fin (m' + 1), fderiv ℝ F x₀ (Pi.single a 1) b ≠ 0 := by
              by_contra hall
              exact ha (funext (fun b => Classical.not_not.mp (fun h => hall ⟨b, h⟩)))
            refine ⟨a, b, ?_⟩
            let projB : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
            have hd : HasFDerivAt (fun x => F x b) (projB.comp (fderiv ℝ F x₀)) x₀ :=
              projB.hasFDerivAt.comp x₀
                ((hF.contDiffAt (hU.mem_nhds hx₀c.1)).differentiableAt (by simp)).hasFDerivAt
            rw [hd.fderiv]; exact hb
          obtain ⟨a, b, hab⟩ := hab
          let projB : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj b
          have hFb_cd : ContDiffOn ℝ ∞ (fun x => F x b) U :=
            projB.contDiff.comp_contDiffOn hF
          obtain ⟨e, V, W, hVo, hWo, hxV, hVU, hVe, hWe, hbij, he_eq, hsymm_cd, hder_bij⟩ :=
            exists_coord_straightening hU hFb_cd hx₀c.1 hab
          refine ⟨V, hVo, hxV, ?_⟩
          have hsymm_V : ∀ p ∈ W, e.symm p ∈ V := fun p hp => by
            rcases hbij.2.2 hp with ⟨x, hxmV, rfl⟩
            rwa [e.left_inv (hVe hxmV)]
          let splitB := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) b
          have hmp : MeasurePreserving splitB volume volume :=
            volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) b
          let G : ℝ × (Fin k → ℝ) → Fin m' → ℝ := fun p => b.removeNth (F (e.symm p))
          let remCLM : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin m' → ℝ) :=
            LinearMap.toContinuousLinearMap
              { toFun := b.removeNth, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hG_cd : ContDiffOn ℝ ∞ G W :=
            remCLM.contDiff.comp_contDiffOn
              (hF.comp hsymm_cd (fun p hp => hVU (hsymm_V p hp)))
          have hsplit_eq : ∀ p ∈ W, splitB (F (e.symm p)) = (p.1, G p) := by
            intro p hp
            have hxp : e (e.symm p) = p := e.right_inv (hWe hp)
            have hFb : F (e.symm p) b = p.1 := by
              rw [he_eq _ (hsymm_V p hp)] at hxp
              exact congr_arg Prod.fst hxp
            exact Prod.ext hFb rfl
          have hslice_crit : ∀ (t : ℝ) (z : Fin k → ℝ), (t, z) ∈ W →
              ¬ Function.Surjective (fderiv ℝ F (e.symm (t, z))) →
              ¬ Function.Surjective (fderiv ℝ (fun q => G (t, q)) z) := by
            intro t z htz hns hGsurj
            apply hns
            let x := e.symm (t, z)
            have hxmV : x ∈ V := hsymm_V (t, z) htz
            obtain ⟨hed, hebij⟩ := hder_bij (t, z) htz
            have hsym_d : HasFDerivAt e.symm (fderiv ℝ e.symm (t, z)) (t, z) :=
              ((hsymm_cd.contDiffAt (hWo.mem_nhds htz)).differentiableAt (by simp)).hasFDerivAt
            have hF_d : HasFDerivAt F (fderiv ℝ F x) x :=
              ((hF.contDiffAt (hU.mem_nhds (hVU hxmV))).differentiableAt (by simp)).hasFDerivAt
            have hGd : HasFDerivAt G (fderiv ℝ G (t, z)) (t, z) :=
              ((hG_cd.contDiffAt (hWo.mem_nhds htz)).differentiableAt (by simp)).hasFDerivAt
            have hGq : HasFDerivAt (fun q => G (t, q))
                ((fderiv ℝ G (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ))) z :=
              hGd.comp z (hasFDerivAt_prodMk_right t z)
            rw [hGq.fderiv] at hGsurj
            let splitCLM : (Fin (m' + 1) → ℝ) →L[ℝ] ℝ × (Fin m' → ℝ) :=
              projB.prod remCLM
            have hpair_d : HasFDerivAt (fun p => splitCLM (F (e.symm p)))
                ((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).prod (fderiv ℝ G (t, z))) (t, z) :=
              (((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).hasFDerivAt.prodMk
                hGd).congr_of_eventuallyEq
                (eventually_of_mem (hWo.mem_nhds htz)
                  (fun p hp => show splitCLM (F (e.symm p)) = (p.1, G p) from hsplit_eq p hp)))
            have hpair_d2 : HasFDerivAt (fun p => splitCLM (F (e.symm p)))
                (splitCLM.comp ((fderiv ℝ F x).comp (fderiv ℝ e.symm (t, z)))) (t, z) :=
              splitCLM.hasFDerivAt.comp (t, z) (hF_d.comp (t, z) hsym_d)
            have hpair_eq := hpair_d2.unique hpair_d
            intro y
            let dt : ℝ := y b
            let dy : Fin m' → ℝ := b.removeNth y - fderiv ℝ G (t, z) (dt, 0)
            obtain ⟨dz, hdz⟩ := hGsurj dy
            have happ := congr_arg (fun T => T (dt, dz)) hpair_eq
            have hrhs : ((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).prod (fderiv ℝ G (t, z)))
                (dt, dz) = splitCLM y := by
              refine Prod.ext rfl ?_
              have hsplit_arg : (dt, dz) = (dt, (0 : Fin k → ℝ)) + ((0 : ℝ), dz) := by simp
              change fderiv ℝ G (t, z) (dt, dz) = b.removeNth y
              rw [hsplit_arg, map_add]
              have hdz' : fderiv ℝ G (t, z) (0, dz) = dy := hdz
              rw [hdz']; simp [dy]
            rw [hrhs] at happ
            have hsplit_inj : Function.Injective splitCLM := splitB.injective
            exact ⟨fderiv ℝ e.symm (t, z) (dt, dz), hsplit_inj happ⟩
          -- Exhaust `W` by countably many compact sets
          let Kset : ℕ → Set (ℝ × (Fin k → ℝ)) := fun n =>
            if W = univ then Metric.closedBall 0 (n : ℝ)
            else Metric.closedBall 0 (n : ℝ) ∩ {p | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist p Wᶜ}
          have hK_sub : ∀ n, Kset n ⊆ W := by
            intro n p hp
            dsimp only [Kset] at hp
            by_cases hWu : W = univ
            · rw [hWu]; exact mem_univ p
            · rw [if_neg hWu] at hp
              have hpos : 0 < Metric.infDist p Wᶜ :=
                lt_of_lt_of_le (inv_pos.mpr (by positivity)) hp.2
              have hne : Wᶜ.Nonempty := nonempty_compl.mpr hWu
              exact not_not.mp ((hWo.isClosed_compl.notMem_iff_infDist_pos hne).mpr hpos)
          have hK_comp : ∀ n, IsCompact (Kset n) := by
            intro n; dsimp only [Kset]
            by_cases hWu : W = univ
            · rw [if_pos hWu]; exact isCompact_closedBall 0 _
            · rw [if_neg hWu]
              exact (isCompact_closedBall 0 _).inter_right
                (isClosed_le continuous_const (Metric.continuous_infDist_pt Wᶜ))
          have hW_cov : W ⊆ ⋃ n : ℕ, Kset n := by
            intro p hp
            by_cases hWu : W = univ
            · obtain ⟨n, hn⟩ := exists_nat_ge ‖p‖
              refine mem_iUnion.mpr ⟨n, ?_⟩
              simp only [Kset, if_pos hWu, Metric.mem_closedBall, dist_zero_right, hn]
            · have hne : Wᶜ.Nonempty := nonempty_compl.mpr hWu
              have hdpos : 0 < Metric.infDist p Wᶜ :=
                (hWo.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h hp)
              obtain ⟨n, hn⟩ := exists_nat_ge (max ‖p‖ (Metric.infDist p Wᶜ)⁻¹)
              refine mem_iUnion.mpr ⟨n, ?_⟩
              dsimp only [Kset]
              rw [if_neg hWu]
              simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
              refine ⟨(le_max_left _ _).trans hn, ?_⟩
              change ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist p Wᶜ
              rw [inv_le_comm₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hdpos]
              exact ((le_max_right _ _).trans hn).trans (by linarith)
          let Aset : ℕ → Set (ℝ × (Fin m' → ℝ)) := fun n =>
            (fun p => splitB (F (e.symm p))) ''
              {p ∈ Kset n | ¬ Function.Surjective (fderiv ℝ F (e.symm p))}
          have hA_null : ∀ n : ℕ, volume (Aset n) = 0 := by
            intro n
            have hS_comp : IsCompact
                {p ∈ Kset n | ¬ Function.Surjective (fderiv ℝ F (e.symm p))} := by
              have hcont_fd : ContinuousOn (fun p => fderiv ℝ F (e.symm p)) (Kset n) := by
                intro p hp
                have hW := hK_sub n hp
                exact (((hF.contDiffAt (hU.mem_nhds (hVU (hsymm_V p hW)))).fderiv_right
                  (m := ∞) (by simp)).continuousAt.comp_continuousWithinAt
                  ((hsymm_cd.continuousOn p hW).mono (hK_sub n)))
              obtain ⟨Ccl, hCcl, heqC⟩ := continuousOn_iff_isClosed.mp hcont_fd
                {L | ¬ Function.Surjective L} isOpen_surjective_clm.isClosed_compl
              have hset : {p ∈ Kset n | ¬ Function.Surjective (fderiv ℝ F (e.symm p))} =
                  Kset n ∩ Ccl := by
                ext p
                have hpiff := Set.ext_iff.mp heqC p
                simp only [mem_inter_iff, mem_preimage] at hpiff ⊢
                exact ⟨fun ⟨h1, h2⟩ => (hpiff.mp ⟨h2, h1⟩).symm,
                  fun ⟨h1, h2⟩ => (hpiff.mpr ⟨h2, h1⟩).symm⟩
              rw [hset]
              exact (hK_comp n).inter_right hCcl
            have hsplit_cont : Continuous splitB :=
              (continuous_apply b).prodMk
                (continuous_pi (fun j => continuous_apply (b.succAbove j)))
            have hA_comp : IsCompact (Aset n) :=
              hS_comp.image_of_continuousOn
                (hsplit_cont.comp_continuousOn
                  ((hF.continuousOn.comp hsymm_cd.continuousOn
                    (fun p hp => hVU (hsymm_V p hp))).mono
                    (fun p hp => hK_sub n hp.1)))
            have hA_meas : MeasurableSet (Aset n) := hA_comp.isClosed.measurableSet
            change (volume.prod volume) (Aset n) = 0
            rw [Measure.prod_apply hA_meas]
            refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_meas) |>.mpr
              (Eventually.of_forall (fun t => ?_))
            let Vt : Set (Fin k → ℝ) := {z | (t, z) ∈ W}
            have hVto : IsOpen Vt := hWo.preimage (Continuous.prodMk_right t)
            let gt : (Fin k → ℝ) → (Fin m' → ℝ) := fun z => G (t, z)
            have hgt_cd : ContDiffOn ℝ ∞ gt Vt :=
              hG_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
            have hsec : Prod.mk t ⁻¹' Aset n ⊆
                gt '' {z ∈ Vt | ¬ Function.Surjective (fderiv ℝ gt z)} := by
              rintro y ⟨⟨t', z⟩, ⟨hpK, hpns⟩, heq⟩
              have hpW : (t', z) ∈ W := hK_sub n hpK
              dsimp only at heq; rw [hsplit_eq (t', z) hpW] at heq
              have htt' : t' = t := congr_arg Prod.fst heq
              have hy : G (t', z) = y := congr_arg Prod.snd heq
              subst htt'
              exact ⟨z, ⟨hpW, hslice_crit t' z hpW hpns⟩, hy⟩
            exact measure_mono_null hsec (sard_smooth k m' hm' Vt gt hVto hgt_cd)
          have hsub_union : splitB '' (F '' ((crit \ flat 1) ∩ V)) ⊆ ⋃ n : ℕ, Aset n := by
            rintro _ ⟨_, ⟨x, ⟨⟨hxc, _⟩, hxmV⟩, rfl⟩, rfl⟩
            have hexW : e x ∈ W := hbij.1 hxmV
            rcases mem_iUnion.mp (hW_cov hexW) with ⟨n, hxn⟩
            have hsym_x : e.symm (e x) = x := e.left_inv (hVe hxmV)
            exact mem_iUnion.mpr ⟨n, ⟨e x, ⟨hxn, by rw [hsym_x]; exact hxc.2⟩,
              by dsimp only; rw [hsym_x]⟩⟩
          have hpre_sub : F '' ((crit \ flat 1) ∩ V) ⊆ splitB ⁻¹' (⋃ n : ℕ, Aset n) := by
            intro y hy; exact hsub_union ⟨y, hy, rfl⟩
          exact measure_mono_null hpre_sub (hmp.preimage_null (measure_iUnion_null hA_null))
      -- Combine Parts 1, 2, 3
      have hdecomp : crit ⊆ (crit \ flat 1) ∪
          (⋃ j ∈ Finset.Icc 1 k, (flat j \ flat (j + 1))) ∪ flat K := by
        intro x hx
        by_cases h1 : x ∈ flat 1
        · by_cases hK : x ∈ flat K
          · exact Or.inr hK
          · left; right
            have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ x ∈ flat j ∧ x ∉ flat (j + 1) := by
              have haux : ∀ n : ℕ, 1 ≤ n → n ≤ K → x ∉ flat n →
                  ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ x ∈ flat j ∧ x ∉ flat (j + 1) := by
                intro n hn1 hnK hnot
                induction n with
                | zero => omega
                | succ q ihq =>
                  by_cases hq0 : q = 0
                  · subst hq0; exact False.elim (hnot h1)
                  · by_cases hq : x ∈ flat q
                    · exact ⟨q, by omega, by omega, hq, hnot⟩
                    · obtain ⟨j, hj1, hjq, hxj, hxnj⟩ := ihq (by omega) (by omega) hq
                      exact ⟨j, hj1, by omega, hxj, hxnj⟩
              obtain ⟨j, hj1, hjK, hxj, hxnj⟩ := haux K (by omega) le_rfl hK
              exact ⟨j, hj1, by omega, hxj, hxnj⟩
            obtain ⟨j, hj1, hjk, hxj, hxnj⟩ := hex
            exact mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩, hxj, hxnj⟩
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
      refine measure_mono_null (image_mono hdecomp) ?_
      rw [image_union, image_union, image_iUnion₂]
      refine measure_union_null (measure_union_null hpart3 ?_) hpart1
      exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
        (fun j hj => hpart2 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)

/-- Regular value existence in any open ball around `0 ∈ EuclideanSpace ℝ (Fin m)` for any
finite family of `C^∞` maps (valid for all `m ≥ 0`, including `m = 0`). -/
theorem exists_regular_value_in_ball {ι : Type*} [Finite ι] {k m : ℕ}
    (U : ι → Set (Fin k → ℝ)) (F : ι → (Fin k → ℝ) → EuclideanSpace ℝ (Fin m))
    (hU : ∀ i, IsOpen (U i)) (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U i))
    {η : ℝ} (hη : 0 < η) :
    ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) η,
      ∀ (i : ι), ∀ x ∈ U i, F i x = v → Function.Surjective (fderiv ℝ (F i) x) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, Metric.mem_ball_self hη, fun _ _ _ _ y => ⟨0, Subsingleton.elim _ y⟩⟩
  · have hm : 1 ≤ m := by omega
    have : Countable ι := Finite.to_countable
    let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
    let G : ι → (Fin k → ℝ) → (Fin m → ℝ) := fun i => e ∘ F i
    have hG : ∀ i, ContDiffOn ℝ ∞ (G i) (U i) := fun i => e.contDiff.comp_contDiffOn (hF i)
    let bad : Set (Fin m → ℝ) :=
      ⋃ i : ι, G i '' {x ∈ U i | ¬ Function.Surjective (fderiv ℝ (G i) x)}
    have hbad : volume bad = 0 :=
      measure_iUnion_null (fun i => sard_smooth k m hm (U i) (G i) (hU i) (hG i))
    let r : ℝ := η / (2 * (‖e.symm.toContinuousLinearMap‖ + 1))
    have hr : 0 < r := div_pos hη (by linarith [norm_nonneg e.symm.toContinuousLinearMap])
    have hpos : 0 < volume (Metric.closedBall (0 : Fin m → ℝ) r) := by
      rw [volume_pi_closedBall 0 hr.le]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hne : (Metric.closedBall (0 : Fin m → ℝ) r \ bad).Nonempty := by
      by_contra hem
      have hsub : Metric.closedBall (0 : Fin m → ℝ) r ⊆ bad :=
        Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hem)
      exact hpos.ne' (measure_mono_null hsub hbad)
    obtain ⟨w, hwb, hwnb⟩ := hne
    have hw_le : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hwb
    have hv_ball : e.symm w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) η := by
      rw [Metric.mem_ball, dist_zero_right]
      let B : ℝ := ‖e.symm.toContinuousLinearMap‖
      have hB : 0 ≤ B := norm_nonneg _
      calc ‖e.symm w‖ ≤ B * ‖w‖ := e.symm.toContinuousLinearMap.le_opNorm w
        _ ≤ B * r := mul_le_mul_of_nonneg_left hw_le hB
        _ ≤ (B + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
        _ = η / 2 := by
            dsimp only [r, B]
            have hne' : B + 1 ≠ 0 := by linarith
            change (B + 1) * (η / (2 * (B + 1))) = η / 2
            field_simp [hne']
        _ < η := half_lt_self hη
    refine ⟨e.symm w, hv_ball, fun i x hx hFx => ?_⟩
    have hdF : HasFDerivAt (F i) (fderiv ℝ (F i) x) x :=
      (((hF i).contDiffAt ((hU i).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hdG : HasFDerivAt (G i) (e.toContinuousLinearMap.comp (fderiv ℝ (F i) x)) x :=
      e.hasFDerivAt.comp x hdF
    have hGsurj : Function.Surjective (fderiv ℝ (G i) x) := by
      by_contra hns
      have hGx : G i x = w := by simp [G, hFx]
      exact hwnb (mem_iUnion.mpr ⟨i, ⟨x, ⟨hx, hns⟩, hGx⟩⟩)
    rw [hdG.fderiv] at hGsurj
    intro y
    obtain ⟨u, hu⟩ := hGsurj (e y)
    exact ⟨u, e.injective hu⟩

open Set Filter OMA.S_mo_291360
open scoped Topology Manifold

abbrev Em (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

-- Assumed from Part A (Sard291360.lean), concatenated in final file:
/-! ### Part B1: Smooth diffeomorphisms, embedded submanifolds, and slice parametrizations -/

lemma isSmoothDiffeo_id (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] : IsSmoothDiffeo m (id : M → M) :=
  ⟨id, fun _ => rfl, fun _ => rfl, contMDiff_id, contMDiff_id⟩

lemma isSmoothDiffeo_comp {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] {f₁ f₂ : M → M}
    (h₁ : IsSmoothDiffeo m f₁) (h₂ : IsSmoothDiffeo m f₂) :
    IsSmoothDiffeo m (f₁ ∘ f₂) := by
  rcases h₁ with ⟨g₁, hL₁, hR₁, hf₁, hg₁⟩
  rcases h₂ with ⟨g₂, hL₂, hR₂, hf₂, hg₂⟩
  exact ⟨g₂ ∘ g₁, fun x => by dsimp only [Function.comp_apply]; rw [hL₁, hL₂],
    fun x => by dsimp only [Function.comp_apply]; rw [hR₂, hR₁],
    hf₁.comp hf₂, hg₂.comp hg₁⟩

lemma diffeo_image_submanifold {m n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] {S : Set M} (hS : IsEmbeddedSmoothSubmanifold m n S)
    {f : M → M} (hf : IsSmoothDiffeo m f) :
    IsEmbeddedSmoothSubmanifold m n (f '' S) := by
  rcases hf with ⟨g, hL, hR, hfs, hgs⟩
  refine ⟨hS.1, ?_⟩
  rintro _ ⟨p, hpS, rfl⟩
  obtain ⟨U, V, φ, ψ, hU, hV, hpU, hφ, hψ, hLi, hRi, hφs, hψs, hφ0, himg⟩ := hS.2 p hpS
  refine ⟨g ⁻¹' U, V, φ ∘ g, f ∘ ψ, hU.preimage hgs.continuous, hV,
    by change g (f p) ∈ U; rwa [hL p],
    fun q hq => hφ hq, fun z hz => by change g (f (ψ z)) ∈ U; rw [hL]; exact hψ hz,
    fun q hq => by simp [Function.comp, hLi hq, hR q],
    fun z hz => by simp [Function.comp, hL (ψ z), hRi hz],
    hφs.comp hgs.contMDiffOn (fun _ h => h),
    hfs.comp_contMDiffOn hψs,
    by simp [Function.comp, hL p, hφ0], ?_⟩
  rw [← himg]
  ext z
  constructor
  · rintro ⟨q, ⟨hqU, p', hp'S, rfl⟩, rfl⟩
    exact ⟨p', ⟨by simpa [hL p'] using hqU, hp'S⟩, by simp [Function.comp, hL p']⟩
  · rintro ⟨p', ⟨hp'U, hp'S⟩, rfl⟩
    exact ⟨f p', ⟨by change g (f p') ∈ U; rwa [hL p'], p', hp'S, rfl⟩,
      by simp [Function.comp, hL p']⟩

noncomputable def sliceEmbed (m n : ℕ) : (Fin n → ℝ) →L[ℝ] Em m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (WithLp.equiv 2 (Fin m → ℝ)).symm
        (fun i => if h : (i : ℕ) < n then a ⟨(i : ℕ), h⟩ else 0)
      map_add' := fun a b => by ext i; by_cases h : (i : ℕ) < n <;> simp [h]
      map_smul' := fun c a => by ext i; by_cases h : (i : ℕ) < n <;> simp [h] }

noncomputable def sliceProj {m n : ℕ} (hnm : n ≤ m) : Em m →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z j => z ⟨(j : ℕ), lt_of_lt_of_le j.isLt hnm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma sliceProj_sliceEmbed {m n : ℕ} (hnm : n ≤ m) (a : Fin n → ℝ) :
    sliceProj hnm (sliceEmbed m n a) = a := by
  ext j
  change (if h : (j : ℕ) < n then a ⟨(j : ℕ), h⟩ else 0) = a j
  rw [dif_pos j.isLt]

lemma sliceEmbed_sliceProj {m n : ℕ} (hnm : n ≤ m) {z : Em m}
    (hz : ∀ i : Fin m, n ≤ (i : ℕ) → z i = 0) :
    sliceEmbed m n (sliceProj hnm z) = z := by
  ext i
  change (if h : (i : ℕ) < n then z ⟨(i : ℕ), lt_of_lt_of_le h hnm⟩ else 0) = z i
  by_cases h : (i : ℕ) < n
  · simp [h]
  · rw [dif_neg h, hz i (Nat.le_of_not_lt h)]

lemma sliceEmbed_high {m n : ℕ} (a : Fin n → ℝ) {i : Fin m} (hi : n ≤ (i : ℕ)) :
    sliceEmbed m n a i = 0 := by
  change (if h : (i : ℕ) < n then a ⟨(i : ℕ), h⟩ else 0) = 0
  rw [dif_neg (not_lt_of_ge hi)]

/-- A local smooth slice parametrization of an embedded smooth `n`-submanifold `S ⊆ M`. -/
structure LocalSlice (m n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] (S : Set M) where
  dom : Set (Fin n → ℝ)
  nbhd : Set M
  param : (Fin n → ℝ) → M
  inv : M → (Fin n → ℝ)
  isOpen_dom : IsOpen dom
  isOpen_nbhd : IsOpen nbhd
  contMDiff_param : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (𝓡 m) ∞ param dom
  continuousOn_inv : ContinuousOn inv nbhd
  maps_param : MapsTo param dom (nbhd ∩ S)
  maps_inv : MapsTo inv (nbhd ∩ S) dom
  left_inv : ∀ x ∈ nbhd ∩ S, param (inv x) = x
  tangent_eq : ∀ a ∈ dom,
    submanifoldTangent m S (param a) = Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a)

lemma exists_localSlice {m n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] [IsManifold (𝓡 m) ∞ M]
    {S : Set M} (hS : IsEmbeddedSmoothSubmanifold m n S)
    {p : M} (hp : p ∈ S) {M₀ : Set M} (hM₀ : IsOpen M₀) (hpM₀ : p ∈ M₀) :
    ∃ sl : LocalSlice m n S, (0 : Fin n → ℝ) ∈ sl.dom ∧ sl.param 0 = p ∧
      sl.inv p = 0 ∧ p ∈ sl.nbhd ∧ sl.nbhd ⊆ M₀ := by
  have hnm : n ≤ m := hS.1
  obtain ⟨U, V, φ, ψ, hU, hV, hpU, hφ, hψ, hLi, hRi, hφs, hψs, hφ0, himg⟩ := hS.2 p hp
  let U' : Set M := U ∩ M₀
  have hU'o : IsOpen U' := hU.inter hM₀
  have hpU' : p ∈ U' := ⟨hpU, hpM₀⟩
  let V' : Set (Em m) := V ∩ ψ ⁻¹' M₀
  have hV'o : IsOpen V' := hψs.continuousOn.isOpen_inter_preimage hV hM₀
  have h0V' : (0 : Em m) ∈ V' := ⟨hφ0 ▸ hφ hpU, by
    change ψ 0 ∈ M₀; rw [← hφ0, hLi hpU]; exact hpM₀⟩
  let dom : Set (Fin n → ℝ) := sliceEmbed m n ⁻¹' V'
  have hdom : IsOpen dom := hV'o.preimage (sliceEmbed m n).continuous
  have h0dom : (0 : Fin n → ℝ) ∈ dom := by change sliceEmbed m n 0 ∈ V'; rwa [map_zero]
  let param : (Fin n → ℝ) → M := ψ ∘ sliceEmbed m n
  let inv : M → (Fin n → ℝ) := sliceProj hnm ∘ φ
  have hparam_cd : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (𝓡 m) ∞ param dom :=
    hψs.comp (sliceEmbed m n).contDiff.contMDiff.contMDiffOn (fun _ ha => ha.1)
  have hinv_cont : ContinuousOn inv U' :=
    (sliceProj hnm).continuous.comp_continuousOn (hφs.continuousOn.mono inter_subset_left)
  have hmaps_p : MapsTo param dom (U' ∩ S) := by
    intro a ha
    have hslice : sliceEmbed m n a ∈ V ∩ {z : Em m | ∀ i : Fin m, n ≤ (i : ℕ) → z i = 0} :=
      ⟨ha.1, fun i hi => sliceEmbed_high a hi⟩
    rw [← himg] at hslice
    rcases hslice with ⟨x, ⟨hxU, hxS⟩, hφx⟩
    have hpa : param a = x := by change ψ (sliceEmbed m n a) = x; rw [← hφx, hLi hxU]
    refine ⟨⟨hψ ha.1, ha.2⟩, hpa ▸ hxS⟩
  have hmaps_i : MapsTo inv (U' ∩ S) dom := by
    intro x ⟨⟨hxU, hxM₀⟩, hxS⟩
    have hφm : φ x ∈ V ∩ {z : Em m | ∀ i : Fin m, n ≤ (i : ℕ) → z i = 0} :=
      himg ▸ ⟨x, ⟨hxU, hxS⟩, rfl⟩
    change sliceEmbed m n (sliceProj hnm (φ x)) ∈ V'
    rw [sliceEmbed_sliceProj hnm hφm.2]
    exact ⟨hφm.1, by change ψ (φ x) ∈ M₀; rwa [hLi hxU]⟩
  have hlinv : ∀ x ∈ U' ∩ S, param (inv x) = x := by
    intro x ⟨⟨hxU, _⟩, hxS⟩
    have hφm : φ x ∈ V ∩ {z : Em m | ∀ i : Fin m, n ≤ (i : ℕ) → z i = 0} :=
      himg ▸ ⟨x, ⟨hxU, hxS⟩, rfl⟩
    change ψ (sliceEmbed m n (sliceProj hnm (φ x))) = x
    rw [sliceEmbed_sliceProj hnm hφm.2, hLi hxU]
  have htang : ∀ a ∈ dom,
      submanifoldTangent m S (param a) =
        Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a) := by
    intro a ha
    have hpa_md : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a :=
      (hparam_cd.contMDiffAt (hdom.mem_nhds ha)).mdifferentiableAt (by simp)
    ext v
    constructor
    · rintro ⟨c, hc0, hcS, hcd, rfl⟩
      have hpaU : param a ∈ U := (hmaps_p ha).1.1
      have hzaV : sliceEmbed m n a ∈ V := ha.1
      have hφpa : φ (param a) = sliceEmbed m n a := hRi hzaV
      have hφ_md : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Em m) φ (param a) :=
        (hφs.contMDiffAt (hU.mem_nhds hpaU)).mdifferentiableAt (by simp)
      have hψ_md : MDifferentiableAt 𝓘(ℝ, Em m) (𝓡 m) ψ (sliceEmbed m n a) :=
        (hψs.contMDiffAt (hV.mem_nhds hzaV)).mdifferentiableAt (by simp)
      let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      have hφ_c0 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Em m) φ (c 0) := by rwa [hc0]
      let w : Em m := mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1)
      have hw_high : ∀ i : Fin m, n ≤ (i : ℕ) → w i = 0 := by
        intro i hi
        have hcomp_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Em m) (φ ∘ c) 0 := hφ_c0.comp 0 hcd
        have hcomp_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Em m) (φ ∘ c) 0 e1 = w :=
          congr_arg (fun T => T e1) (mfderiv_comp (0 : ℝ) hφ_c0 hcd)
        have hfd : HasFDerivAt (φ ∘ c) (fderiv ℝ (φ ∘ c) 0) 0 :=
          hcomp_md.differentiableAt.hasFDerivAt
        have hci_d : HasDerivAt (fun t : ℝ => (φ (c t)) i) ((fderiv ℝ (φ ∘ c) 0 1) i) 0 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (0 : ℝ) hfd).hasDerivAt
        have hcU : ∀ᶠ t in nhds (0 : ℝ), c t ∈ U :=
          hcd.continuousAt.preimage_mem_nhds (by rw [hc0]; exact hU.mem_nhds hpaU)
        have hci_zero : (fun t : ℝ => (φ (c t)) i) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hcU, hcS] with t htU htS
          have hm : φ (c t) ∈ V ∩ {z : Em m | ∀ j : Fin m, n ≤ (j : ℕ) → z j = 0} :=
            himg ▸ ⟨c t, ⟨htU, htS⟩, rfl⟩
          exact hm.2 i hi
        have h0i : (fderiv ℝ (φ ∘ c) 0 1) i = 0 :=
          hci_d.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hci_zero)
        rw [← hcomp_eq, mfderiv_eq_fderiv]; exact h0i
      refine ⟨sliceProj hnm w, ?_⟩
      have hse : sliceEmbed m n (sliceProj hnm w) = w := sliceEmbed_sliceProj hnm hw_high
      have hse_cd : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Em m) ∞ (sliceEmbed m n) :=
        (sliceEmbed m n).contDiff.contMDiff
      have hp_comp : mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a =
          (mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (sliceEmbed m n a)).comp
            (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Em m) (sliceEmbed m n) a) :=
        mfderiv_comp a hψ_md (hse_cd.mdifferentiableAt (by simp))
      have hse_mf : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Em m) (sliceEmbed m n) a = sliceEmbed m n := by
        rw [mfderiv_eq_fderiv, (sliceEmbed m n).fderiv]
      have happ_p : mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a (sliceProj hnm w) =
          mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (sliceEmbed m n a) w := by
        rw [hp_comp, hse_mf]; exact congr_arg _ hse
      have hψφ : (mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (c 0))).comp
          (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (c 0)) =
          ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) (c 0)) := by
        rw [← mfderiv_comp (c 0) (by rwa [hc0, hφpa]) hφ_c0]
        have hev : ψ ∘ φ =ᶠ[nhds (c 0)] id :=
          eventually_of_mem (hU.mem_nhds (by rwa [hc0])) (fun x hx => hLi hx)
        rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id]
      have happ : mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (c 0)) w =
          mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1 :=
        congr_arg (fun T => T (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1)) hψφ
      rw [← happ]
      have hleft : mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (param a)) w =
          mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a (sliceProj hnm w) := by
        rw [happ_p, hφpa]
      exact (fun (q' : M) (hq' : c 0 = q')
        (hl : mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ q') w =
          mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param a (sliceProj hnm w)) => by
        subst hq'; exact hl.symm) (param a) hc0 hleft
    · rintro ⟨u, rfl⟩
      let u' : Fin n → ℝ := u
      let line : ℝ → Fin n → ℝ := fun t => a + t • u'
      have hline_d : HasDerivAt line u' 0 := by
        simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const u').const_add a
      have hline_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) line 0 :=
        hline_d.differentiableAt.mdifferentiableAt
      have hline0 : line 0 = a := by simp [line]
      let c : ℝ → M := param ∘ line
      refine ⟨c, by simp [c, hline0], ?_, ?_, ?_⟩
      · filter_upwards [hline_d.continuousAt.preimage_mem_nhds
          (by rw [hline0]; exact hdom.mem_nhds ha)] with t ht
        exact (hmaps_p ht).2
      · exact (show MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param (line 0) by
          rwa [hline0]).comp 0 hline_md
      · let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
        have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) (0 : ℝ)
          (show MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param (line 0) by rwa [hline0]) hline_md
        have happ : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1 =
            mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param (line 0)
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) line 0 e1) :=
          congr_arg (fun T => T e1) hc
        have hlu : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℝ) line 0 e1 = u' := by
          rw [mfderiv_eq_fderiv]
          change fderiv ℝ line 0 (1 : ℝ) = u'
          rw [hline_d.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
        rw [happ, hlu]
        exact (fun (b : Fin n → ℝ) (hb : line 0 = b) =>
          show mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param (line 0) u' =
            mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) param b u' by
          subst hb; rfl) a hline0
  refine ⟨⟨dom, U', param, inv, hdom, hU'o, hparam_cd, hinv_cont, hmaps_p, hmaps_i,
    hlinv, htang⟩, h0dom, ?_, ?_, hpU', inter_subset_right⟩
  · change ψ (sliceEmbed m n 0) = p; rw [map_zero, ← hφ0, hLi hpU]
  · change sliceProj hnm (φ p) = 0; rw [hφ0, map_zero]

lemma submanifoldTangent_diffeo_image {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] {S : Set M} {g g' : M → M}
    (hL : Function.LeftInverse g' g) (hR : Function.RightInverse g' g)
    (hg : ContMDiff (𝓡 m) (𝓡 m) ∞ g) (hg' : ContMDiff (𝓡 m) (𝓡 m) ∞ g') (p : M) :
    submanifoldTangent m (g '' S) (g p) =
      (mfderiv (𝓡 m) (𝓡 m) g p) '' submanifoldTangent m S p := by
  ext w
  constructor
  · rintro ⟨c, hc0, hcS, hcd, rfl⟩
    let c' : ℝ → M := g' ∘ c
    have hc'0 : c' 0 = p := by simp [c', hc0, hL p]
    have hc'S : ∀ᶠ t in nhds (0 : ℝ), c' t ∈ S := by
      filter_upwards [hcS] with t ⟨x, hxS, hgx⟩
      change g' (c t) ∈ S; rw [← hgx, hL x]; exact hxS
    have hc'd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 m) c' 0 :=
      (hg'.mdifferentiableAt (by simp)).comp 0 hcd
    let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have hgc : g ∘ c' = c := funext (fun t => hR (c t))
    have hcomp := mfderiv_comp (0 : ℝ)
      (show MDifferentiableAt (𝓡 m) (𝓡 m) g (c' 0) from hg.mdifferentiableAt (by simp)) hc'd
    rw [hgc] at hcomp
    have happ : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1 =
        mfderiv (𝓡 m) (𝓡 m) g (c' 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c' 0 e1) :=
      congr_arg (fun T => T e1) hcomp
    have hmem : mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1 ∈
        (mfderiv (𝓡 m) (𝓡 m) g (c' 0)) '' submanifoldTangent m S (c' 0) :=
      ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c' 0 e1, ⟨c', rfl, hc'S, hc'd, rfl⟩, happ.symm⟩
    exact (fun (q' : M) (hq' : c' 0 = q') =>
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 m) c 0 e1 ∈
        (mfderiv (𝓡 m) (𝓡 m) g q') '' submanifoldTangent m S q' by
      subst hq'; exact hmem) p hc'0
  · rintro ⟨v, ⟨c, hc0, hcS, hcd, rfl⟩, rfl⟩
    let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    subst hc0
    refine ⟨g ∘ c, rfl, ?_, (hg.mdifferentiableAt (by simp)).comp 0 hcd, ?_⟩
    · filter_upwards [hcS] with t ht using ⟨c t, ht, rfl⟩
    · have hcomp := mfderiv_comp (0 : ℝ)
        (show MDifferentiableAt (𝓡 m) (𝓡 m) g (c 0) from hg.mdifferentiableAt (by simp)) hcd
      exact congr_arg (fun T => T e1) hcomp

/-- Criterion for transversality at `q` in a local smooth chart `(U, V, φ, ψ)` via two
smooth maps `α, β : (Fin n → ℝ) → M` whose differentials span `T_q N₁` and `T_q N₂`. -/
lemma transverseAt_iff_chart_surj {m n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] {N₁ N₂ : Set M} {q : M}
    {U : Set M} {V : Set (Em m)} {φ : M → Em m} {ψ : Em m → M}
    (hU : IsOpen U) (hV : IsOpen V) (hqU : q ∈ U) (hφq : φ q ∈ V)
    (hLi : LeftInvOn ψ φ U) (hRi : RightInvOn ψ φ V)
    (hφs : ContMDiffOn (𝓡 m) 𝓘(ℝ, Em m) ∞ φ U)
    (hψs : ContMDiffOn 𝓘(ℝ, Em m) (𝓡 m) ∞ ψ V)
    {α β : (Fin n → ℝ) → M} {a b : Fin n → ℝ}
    (hαq : α a = q) (hβq : β b = q)
    (hαd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a)
    (hβd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b)
    (hT₁ : submanifoldTangent m N₁ q = hαq ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a))
    (hT₂ : submanifoldTangent m N₂ q = hβq ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b)) :
    (∀ v : TangentSpace (𝓡 m) q,
      ∃ v₁ ∈ submanifoldTangent m N₁ q, ∃ v₂ ∈ submanifoldTangent m N₂ q, v₁ + v₂ = v) ↔
    Function.Surjective (fun w : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (φ ∘ α) a w.1 + fderiv ℝ (φ ∘ β) b w.2) := by
  subst hαq
  have hφd : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Em m) φ (α a) :=
    (hφs.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (α a)) :=
    (hψs.contMDiffAt (hV.mem_nhds hφq)).mdifferentiableAt (by simp)
  have hψφ : (mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (α a))).comp
      (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) (α a)) := by
    rw [← mfderiv_comp (α a) hψd hφd]
    have hev : ψ ∘ φ =ᶠ[nhds (α a)] id :=
      eventually_of_mem (hU.mem_nhds hqU) (fun x hx => hLi hx)
    rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id]
  have hφ_inj : Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a)) := by
    intro x₁ x₂ hx
    have h1 : mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (α a)) (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) x₁) = x₁ :=
      congr_arg (fun T => T x₁) hψφ
    have h2 : mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (α a)) (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) x₂) = x₂ :=
      congr_arg (fun T => T x₂) hψφ
    rw [← h1, ← h2, hx]
  have hφ_surj : Function.Surjective (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a)) := by
    intro z
    have hψφa : ψ (φ (α a)) = α a := hLi hqU
    have hcomp := mfderiv_comp (φ (α a))
      (show MDifferentiableAt (𝓡 m) 𝓘(ℝ, Em m) φ (ψ (φ (α a))) by rwa [hψφa]) hψd
    have hev : φ ∘ ψ =ᶠ[nhds (φ (α a))] id :=
      eventually_of_mem (hV.mem_nhds hφq) (fun w hw => hRi hw)
    rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id] at hcomp
    have happ : mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (ψ (φ (α a)))
        (mfderiv 𝓘(ℝ, Em m) (𝓡 m) ψ (φ (α a)) z) = z :=
      (congr_arg (fun T => T z) hcomp).symm
    have hex : ∃ v : TangentSpace (𝓡 m) (ψ (φ (α a))),
        mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (ψ (φ (α a))) v = z := ⟨_, happ⟩
    rwa [hψφa] at hex
  have hfa : ∀ u₁ : Fin n → ℝ, fderiv ℝ (φ ∘ α) a u₁ =
      mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a u₁) := by
    intro u₁
    have h1 : fderiv ℝ (φ ∘ α) a =
        (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a)).comp (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp a hφd hαd]
    rw [h1]; rfl
  have hmemT₂ : ∀ v₂ : TangentSpace (𝓡 m) (α a),
      v₂ ∈ submanifoldTangent m N₂ (α a) ↔
        ∃ u₂ : Fin n → ℝ, mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v₂ = fderiv ℝ (φ ∘ β) b u₂ := by
    have hgen : ∀ (q' : M) (hq' : β b = q')
        (hφd' : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Em m) φ q')
        (hinj' : Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ q'))
        (hT₂' : submanifoldTangent m N₂ q' =
          hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b))
        (v₂ : TangentSpace (𝓡 m) q'),
        v₂ ∈ submanifoldTangent m N₂ q' ↔
          ∃ u₂ : Fin n → ℝ, mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ q' v₂ = fderiv ℝ (φ ∘ β) b u₂ := by
      intro q' hq' hφd' hinj' hT₂' v₂
      subst hq'
      have hfb' : fderiv ℝ (φ ∘ β) b =
          (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (β b)).comp (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b) := by
        rw [← mfderiv_eq_fderiv, mfderiv_comp b hφd' hβd]
      rw [hT₂', hfb']
      exact ⟨fun ⟨u₂, hu₂⟩ => ⟨u₂, by rw [← hu₂]; rfl⟩,
        fun ⟨u₂, hu₂⟩ => ⟨u₂, hinj' hu₂.symm⟩⟩
    exact hgen (α a) hβq hφd hφ_inj hT₂
  constructor
  · intro htr z
    obtain ⟨vz, hvz⟩ := hφ_surj z
    obtain ⟨v₁, hv₁, v₂, hv₂, hsum⟩ := htr vz
    rw [hT₁] at hv₁
    rcases hv₁ with ⟨u₁, rfl⟩
    rcases (hmemT₂ v₂).mp hv₂ with ⟨u₂, hu₂⟩
    refine ⟨(u₁, u₂), ?_⟩
    have h12 : fderiv ℝ (φ ∘ α) a u₁ + fderiv ℝ (φ ∘ β) b u₂ =
        mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a u₁) +
          mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v₂ := congrArg₂ (· + ·) (hfa u₁) hu₂.symm
    have hadd : mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a u₁ + v₂) =
        mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a u₁) +
          mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v₂ := map_add _ _ _
    dsimp only
    rw [h12, ← hadd, hsum, hvz]
  · intro hsurj v
    obtain ⟨⟨u₁, u₂⟩, hu⟩ := hsurj (mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v)
    dsimp only at hu
    let v₁ : TangentSpace (𝓡 m) (α a) := mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α a u₁
    have hv₁ : v₁ ∈ submanifoldTangent m N₁ (α a) := by rw [hT₁]; exact ⟨u₁, rfl⟩
    obtain ⟨v₂, hv₂_eq⟩ := hφ_surj (fderiv ℝ (φ ∘ β) b u₂)
    have hv₂ : v₂ ∈ submanifoldTangent m N₂ (α a) := (hmemT₂ v₂).mpr ⟨u₂, hv₂_eq⟩
    refine ⟨v₁, hv₁, v₂, hv₂, hφ_inj ?_⟩
    have hadd : mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) (v₁ + v₂) =
        mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v₁ + mfderiv (𝓡 m) 𝓘(ℝ, Em m) φ (α a) v₂ :=
      map_add _ _ _
    rw [hadd, ← hfa u₁, hv₂_eq]; exact hu

/-! ### Part B2: Euclidean compactly supported bump diffeomorphism family -/

noncomputable def stdBump (m : ℕ) : ContDiffBump (0 : Em m) where
  rIn := 3 / 2
  rOut := 5 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma stdBump_contDiff (m : ℕ) : ContDiff ℝ ∞ (stdBump m : Em m → ℝ) :=
  (stdBump m).contDiff

lemma stdBump_one {m : ℕ} {z : Em m} (hz : ‖z‖ ≤ 3 / 2) : stdBump m z = 1 :=
  (stdBump m).one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, dist_zero_right, stdBump] using hz)

lemma stdBump_zero {m : ℕ} {z : Em m} (hz : 5 / 2 ≤ ‖z‖) : stdBump m z = 0 :=
  (stdBump m).zero_of_le_dist (by simpa [dist_zero_right, stdBump] using hz)

lemma stdBump_bounds (m : ℕ) (z : Em m) : 0 ≤ stdBump m z ∧ stdBump m z ≤ 1 :=
  ⟨(stdBump m).nonneg, (stdBump m).le_one⟩

lemma exists_stdBump_deriv_bound (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Em m, ‖fderiv ℝ (stdBump m : Em m → ℝ) z‖ ≤ L := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : Em m) 3).exists_bound_of_continuousOn
    ((stdBump_contDiff m).fderiv_right (m := ∞) (by simp)).continuous.continuousOn
  refine ⟨max 0 L₀, le_max_left _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 3
  · exact (hL₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans
      (le_max_right 0 L₀)
  · have hgt : (5 / 2 : ℝ) < ‖z‖ := by linarith
    have hev : (stdBump m : Em m → ℝ) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (5 / 2 : ℝ))) continuous_norm).mem_nhds
        hgt] with w hw
      exact stdBump_zero (le_of_lt hw)
    have hd : HasFDerivAt (stdBump m : Em m → ℝ) (0 : Em m →L[ℝ] ℝ) z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hev
    rw [hd.fderiv, norm_zero]
    exact le_max_left _ _

noncomputable def bumpLip (m : ℕ) : ℝ := (exists_stdBump_deriv_bound m).choose

lemma bumpLip_nonneg (m : ℕ) : 0 ≤ bumpLip m := (exists_stdBump_deriv_bound m).choose_spec.1

lemma norm_fderiv_stdBump_le (m : ℕ) (z : Em m) :
    ‖fderiv ℝ (stdBump m : Em m → ℝ) z‖ ≤ bumpLip m :=
  (exists_stdBump_deriv_bound m).choose_spec.2 z

lemma stdBump_lipschitz (m : ℕ) (z₁ z₂ : Em m) :
    ‖stdBump m z₁ - stdBump m z₂‖ ≤ bumpLip m * ‖z₁ - z₂‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (stdBump_contDiff m).differentiable (by simp) z)
    (fun z _ => norm_fderiv_stdBump_le m z) (mem_univ z₂) (mem_univ z₁)

noncomputable def deltaBump (m : ℕ) : ℝ := min (1 / 8) ((2 * (bumpLip m + 1))⁻¹)

lemma deltaBump_pos (m : ℕ) : 0 < deltaBump m :=
  lt_min (by norm_num) (inv_pos.mpr (by linarith [bumpLip_nonneg m]))

lemma bumpLip_mul_lt_half {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) :
    bumpLip m * ‖v‖ ≤ 1 / 2 := by
  have hv2 : ‖v‖ < (2 * (bumpLip m + 1))⁻¹ := hv.trans_le (min_le_right _ _)
  have hpos : 0 < 2 * (bumpLip m + 1) := by linarith [bumpLip_nonneg m]
  have hmul : ‖v‖ * (2 * (bumpLip m + 1)) < 1 := by
    calc ‖v‖ * (2 * (bumpLip m + 1)) < (2 * (bumpLip m + 1))⁻¹ * (2 * (bumpLip m + 1)) :=
          mul_lt_mul_of_pos_right hv2 hpos
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  nlinarith [norm_nonneg v, bumpLip_nonneg m]

noncomputable def hBump {m : ℕ} (v z : Em m) : Em m := z + stdBump m z • v

lemma contDiff_hBump_uncurry (m : ℕ) :
    ContDiff ℝ ∞ (fun p : Em m × Em m => hBump p.1 p.2) :=
  contDiff_snd.add (((stdBump_contDiff m).comp contDiff_snd).smul contDiff_fst)

lemma contDiff_hBump {m : ℕ} (v : Em m) : ContDiff ℝ ∞ (hBump v) :=
  contDiff_id.add ((stdBump_contDiff m).smul contDiff_const)

lemma hBump_zero_param {m : ℕ} (z : Em m) : hBump (0 : Em m) z = z := by simp [hBump]

lemma hBump_eq_self_of_ge {m : ℕ} (v : Em m) {z : Em m} (hz : 5 / 2 ≤ ‖z‖) :
    hBump v z = z := by simp [hBump, stdBump_zero hz]

lemma hBump_eq_add_of_le {m : ℕ} (v : Em m) {z : Em m} (hz : ‖z‖ ≤ 3 / 2) :
    hBump v z = z + v := by simp [hBump, stdBump_one hz]

lemma hBump_norm_lt_three_iff {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) (z : Em m) :
    ‖hBump v z‖ < 3 ↔ ‖z‖ < 3 := by
  have hv8 : ‖v‖ < 1 / 8 := hv.trans_le (min_le_left _ _)
  by_cases hz : (5 / 2 : ℝ) ≤ ‖z‖
  · rw [hBump_eq_self_of_ge v hz]
  · have hlt : ‖z‖ < 5 / 2 := lt_of_not_ge hz
    have hb := stdBump_bounds m z
    have hnorm : ‖hBump v z‖ < 3 := by
      calc ‖hBump v z‖ ≤ ‖z‖ + ‖stdBump m z • v‖ := norm_add_le _ _
        _ = ‖z‖ + stdBump m z * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hb.1]
        _ ≤ ‖z‖ + 1 * ‖v‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hb.2 (norm_nonneg v))
        _ < 3 := by linarith
    exact ⟨fun _ => by linarith, fun _ => hnorm⟩

lemma hBump_bijective {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) :
    Function.Bijective (hBump v) := by
  have hhalf : bumpLip m * ‖v‖ ≤ 1 / 2 := bumpLip_mul_lt_half hv
  have hdiff_le : ∀ z₁ z₂ : Em m,
      ‖stdBump m z₁ • v - stdBump m z₂ • v‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [← sub_smul, norm_smul]
    calc ‖stdBump m z₁ - stdBump m z₂‖ * ‖v‖
        ≤ (bumpLip m * ‖z₁ - z₂‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (stdBump_lipschitz m z₁ z₂) (norm_nonneg v)
      _ = (bumpLip m * ‖v‖) * ‖z₁ - z₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  constructor
  · intro z₁ z₂ heq
    have hsub : z₁ - z₂ = -(stdBump m z₁ • v - stdBump m z₂ • v) := by
      have : z₁ + stdBump m z₁ • v = z₂ + stdBump m z₂ • v := heq
      calc z₁ - z₂ = (z₁ + stdBump m z₁ • v) - (z₂ + stdBump m z₂ • v) -
            (stdBump m z₁ • v - stdBump m z₂ • v) := by abel
        _ = -(stdBump m z₁ • v - stdBump m z₂ • v) := by rw [this, sub_self, zero_sub]
    have hle : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖stdBump m z₁ • v - stdBump m z₂ • v‖ := by
            conv_lhs => rw [hsub]; rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := hdiff_le z₁ z₂
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z₁ - z₂)]))
  · intro w
    let T : Em m → Em m := fun z => w - stdBump m z • v
    have hcon : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun z₁ z₂ => ?_)⟩
      simp only [T, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      rw [show (w - stdBump m z₁ • v) - (w - stdBump m z₂ • v) =
        -(stdBump m z₁ • v - stdBump m z₂ • v) by abel, norm_neg]
      exact hdiff_le z₁ z₂
    obtain ⟨z, hz, -, -⟩ := hcon.exists_fixedPoint (0 : Em m) (edist_ne_top _ _)
    refine ⟨z, ?_⟩
    have hTz : w - stdBump m z • v = z := hz
    dsimp only [hBump]
    calc z + stdBump m z • v = (w - stdBump m z • v) + stdBump m z • v := by rw [hTz]
      _ = w := sub_add_cancel _ _

lemma hBump_fderiv_bijective {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) (z : Em m) :
    Function.Bijective (fderiv ℝ (hBump v) z) := by
  have hhalf : bumpLip m * ‖v‖ ≤ 1 / 2 := bumpLip_mul_lt_half hv
  have hdχ : HasFDerivAt (stdBump m : Em m → ℝ) (fderiv ℝ (stdBump m : Em m → ℝ) z) z :=
    ((stdBump_contDiff m).differentiable (by simp) z).hasFDerivAt
  have hd : HasFDerivAt (hBump v)
      (ContinuousLinearMap.id ℝ (Em m) + (fderiv ℝ (stdBump m : Em m → ℝ) z).smulRight v) z :=
    (hasFDerivAt_id z).add (hdχ.smul_const v)
  have hinj : Function.Injective (fderiv ℝ (hBump v) z) := by
    rw [hd.fderiv]
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    let u := u₁ - u₂
    have h0 : u + (fderiv ℝ (stdBump m : Em m → ℝ) z u) • v = 0 := by
      have : (ContinuousLinearMap.id ℝ (Em m) +
          (fderiv ℝ (stdBump m : Em m → ℝ) z).smulRight v) u = 0 := by
        rw [map_sub, hu, sub_self]
      simpa using this
    have hu_eq : u = -((fderiv ℝ (stdBump m : Em m → ℝ) z u) • v) :=
      eq_neg_of_add_eq_zero_left h0
    have hle : ‖u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
      calc ‖u‖ = ‖fderiv ℝ (stdBump m : Em m → ℝ) z u‖ * ‖v‖ := by
            conv_lhs => rw [hu_eq]; rw [norm_neg, norm_smul]
        _ ≤ (‖fderiv ℝ (stdBump m : Em m → ℝ) z‖ * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (stdBump m : Em m → ℝ) z).le_opNorm u)
              (norm_nonneg v)
        _ ≤ (bumpLip m * ‖u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_fderiv_stdBump_le m z) (norm_nonneg u))
              (norm_nonneg v)
        _ = (bumpLip m * ‖v‖) * ‖u‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u‖ := mul_le_mul_of_nonneg_right hhalf (norm_nonneg u)
    exact norm_eq_zero.mp (by linarith [norm_nonneg u])
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

noncomputable def hBumpInv {m : ℕ} (v w : Em m) : Em m :=
  if hv : ‖v‖ < deltaBump m then Function.surjInv (hBump_bijective hv).2 w else w

lemma hBump_left_inv {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) :
    Function.LeftInverse (hBumpInv v) (hBump v) := fun z => by
  simp only [hBumpInv, dif_pos hv]
  exact (hBump_bijective hv).1 (Function.surjInv_eq (hBump_bijective hv).2 (hBump v z))

lemma hBump_right_inv {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) :
    Function.RightInverse (hBumpInv v) (hBump v) := fun w => by
  simp only [hBumpInv, dif_pos hv]
  exact Function.surjInv_eq (hBump_bijective hv).2 w

lemma contDiff_hBumpInv {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m) :
    ContDiff ℝ ∞ (hBumpInv v) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  let z : Em m := hBumpInv v w
  have hzw : hBump v z = w := hBump_right_inv hv w
  let Leq : Em m ≃L[ℝ] Em m :=
    (LinearEquiv.ofBijective (fderiv ℝ (hBump v) z : Em m →ₗ[ℝ] Em m)
      (hBump_fderiv_bijective hv z)).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ ∞ (hBump v) z := (contDiff_hBump v).contDiffAt
  have hfd : HasFDerivAt (hBump v) (Leq : Em m →L[ℝ] Em m) z :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  have hloc : ContDiffAt ℝ ∞ (hcd.localInverse hfd (by simp)) (hBump v z) :=
    hcd.to_localInverse hfd (by simp)
  have hev : hcd.localInverse hfd (by simp) =ᶠ[nhds (hBump v z)] hBumpInv v := by
    filter_upwards [(hcd.hasStrictFDerivAt' hfd (by simp)).eventually_right_inverse] with y hy
    exact (hBump_bijective hv).1 (hy.trans (hBump_right_inv hv y).symm)
  rw [← hzw]
  exact hloc.congr_of_eventuallyEq hev.symm

lemma hBumpInv_eq_self_of_ge {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m)
    {w : Em m} (hw : 5 / 2 ≤ ‖w‖) : hBumpInv v w = w := by
  have := hBump_left_inv hv w
  rwa [hBump_eq_self_of_ge v hw] at this

lemma hBumpInv_norm_lt_three {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m)
    {w : Em m} (hw : ‖w‖ < 3) : ‖hBumpInv v w‖ < 3 := by
  rw [← hBump_norm_lt_three_iff hv, hBump_right_inv hv]; exact hw

lemma hBumpInv_eq_sub_of_le {m : ℕ} {v : Em m} (hv : ‖v‖ < deltaBump m)
    {w : Em m} (hw : ‖w‖ ≤ 5 / 4) : hBumpInv v w = w - v := by
  have hv8 : ‖v‖ < 1 / 8 := hv.trans_le (min_le_left _ _)
  have hle : ‖w - v‖ ≤ 3 / 2 := by
    calc ‖w - v‖ ≤ ‖w‖ + ‖v‖ := norm_sub_le w v
      _ ≤ 3 / 2 := by linarith
  have := hBump_left_inv hv (w - v)
  rwa [hBump_eq_add_of_le v hle, sub_add_cancel] at this

/-! ### Part B3: Fixed-point-free local ball charts and ambient bump isotopies on `M` -/

/-- A local smooth chart `φ : U ≃ ball 0 3 ⊆ ℝᵐ` on `M` with `Disjoint U (f '' U)`. -/
structure DisjointBallChart (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] (f : M → M) where
  U : Set M
  φ : M → Em m
  ψ : Em m → M
  isOpen_U : IsOpen U
  bij : BijOn φ U (Metric.ball (0 : Em m) 3)
  left_inv : LeftInvOn ψ φ U
  right_inv : RightInvOn ψ φ (Metric.ball (0 : Em m) 3)
  maps_ψ : MapsTo ψ (Metric.ball (0 : Em m) 3) U
  smooth_φ : ContMDiffOn (𝓡 m) 𝓘(ℝ, Em m) ∞ φ U
  smooth_ψ : ContMDiffOn 𝓘(ℝ, Em m) (𝓡 m) ∞ ψ (Metric.ball (0 : Em m) 3)
  disjoint_f : Disjoint U (f '' U)

lemma exists_disjointBallChart {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Em m) M] [IsManifold (𝓡 m) ∞ M]
    {f : M → M} (hf_cont : Continuous f) (hfix : ∀ x : M, f x ≠ x) (p : M) :
    ∃ ch : DisjointBallChart m f, p ∈ ch.ψ '' Metric.ball (0 : Em m) 1 := by
  obtain ⟨A, B, hAo, hBo, hpA, hfpB, hAB⟩ := t2_separation (hfix p).symm
  let U₀ : Set M := A ∩ f ⁻¹' B
  have hU₀o : IsOpen U₀ := hAo.inter (hBo.preimage hf_cont)
  have hpU₀ : p ∈ U₀ := ⟨hpA, hfpB⟩
  have hdisj₀ : Disjoint U₀ (f '' U₀) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.mp hAB hx.1 hy.2
  let e := chartAt (Em m) p
  have hpe : p ∈ e.source := mem_chart_source (Em m) p
  let T : Set (Em m) := e.target ∩ e.symm ⁻¹' U₀
  have hTo : IsOpen T := e.continuousOn_invFun.isOpen_inter_preimage e.open_target hU₀o
  have hepT : e p ∈ T := ⟨e.map_source hpe, by change e.symm (e p) ∈ U₀; rwa [e.left_inv hpe]⟩
  obtain ⟨R, hR, hballT⟩ := Metric.isOpen_iff.mp hTo (e p) hepT
  let ρ : ℝ := R / 3
  have hρ : 0 < ρ := by positivity
  let φ : M → Em m := fun x => ρ⁻¹ • (e x - e p)
  let ψ : Em m → M := fun z => e.symm (e p + ρ • z)
  have hψ_mem : ∀ z ∈ Metric.ball (0 : Em m) 3, e p + ρ • z ∈ T := by
    intro z hz
    refine hballT ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have hz3 : ‖z‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hlt3 : ρ * ‖z‖ < ρ * 3 := mul_lt_mul_of_pos_left hz3 hρ
    exact hlt3.trans_eq (by dsimp only [ρ]; ring)
  let U : Set M := e.source ∩ φ ⁻¹' Metric.ball (0 : Em m) 3
  have hφ_cont : ContinuousOn φ e.source :=
    (continuousOn_const (c := ρ⁻¹)).smul (e.continuousOn.sub (continuousOn_const (c := e p)))
  have hUo : IsOpen U := hφ_cont.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hmaps_ψ : MapsTo ψ (Metric.ball (0 : Em m) 3) U := by
    intro z hz
    have hT := hψ_mem z hz
    have hsrc : ψ z ∈ e.source := e.map_target hT.1
    refine ⟨hsrc, ?_⟩
    change ρ⁻¹ • (e (e.symm (e p + ρ • z)) - e p) ∈ Metric.ball (0 : Em m) 3
    rw [e.right_inv hT.1, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
    exact hz
  have hrinv : RightInvOn ψ φ (Metric.ball (0 : Em m) 3) := by
    intro z hz
    dsimp only [φ, ψ]
    rw [e.right_inv (hψ_mem z hz).1, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
  have hlinv : LeftInvOn ψ φ U := by
    intro x hx
    dsimp only [φ, ψ]
    rw [smul_inv_smul₀ hρ.ne', add_sub_cancel, e.left_inv hx.1]
  have hbij : BijOn φ U (Metric.ball (0 : Em m) 3) :=
    ⟨fun _ hx => hx.2, hlinv.injOn, fun z hz => ⟨ψ z, hmaps_ψ hz, hrinv hz⟩⟩
  have hUsub : U ⊆ U₀ := by
    intro x hx
    rw [← hlinv hx]
    exact (hψ_mem (φ x) hx.2).2
  have hdisj : Disjoint U (f '' U) := hdisj₀.mono hUsub (image_mono hUsub)
  have haff1 : ContDiff ℝ ∞ (fun z : Em m => ρ⁻¹ • (z - e p)) :=
    (contDiff_const (c := ρ⁻¹)).smul (contDiff_id.sub (contDiff_const (c := e p)))
  have haff2 : ContDiff ℝ ∞ (fun z : Em m => e p + ρ • z) :=
    (contDiff_const (c := e p)).add ((contDiff_const (c := ρ)).smul contDiff_id)
  have hsm_φ : ContMDiffOn (𝓡 m) 𝓘(ℝ, Em m) ∞ φ U :=
    haff1.contMDiff.comp_contMDiffOn ((contMDiffOn_chart (x := p)).mono inter_subset_left)
  have hsm_ψ : ContMDiffOn 𝓘(ℝ, Em m) (𝓡 m) ∞ ψ (Metric.ball (0 : Em m) 3) :=
    (contMDiffOn_chart_symm (x := p)).comp haff2.contMDiff.contMDiffOn
      (fun z hz => (hψ_mem z hz).1)
  refine ⟨⟨U, φ, ψ, hUo, hbij, hlinv, hrinv, hmaps_ψ, hsm_φ, hsm_ψ, hdisj⟩, ?_⟩
  refine ⟨0, Metric.mem_ball_self one_pos, ?_⟩
  dsimp only [ψ]; rw [smul_zero, add_zero, e.left_inv hpe]

section ChartOps

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Em m) M] [IsManifold (𝓡 m) ∞ M] {f : M → M}

noncomputable def DisjointBallChart.core (ch : DisjointBallChart m f) : Set M :=
  ch.ψ '' Metric.closedBall (0 : Em m) 1

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.isCompact_image_closedBall (ch : DisjointBallChart m f)
    {R : ℝ} (hR : R < 3) : IsCompact (ch.ψ '' Metric.closedBall (0 : Em m) R) :=
  (isCompact_closedBall (0 : Em m) R).image_of_continuousOn
    (ch.smooth_ψ.continuousOn.mono (Metric.closedBall_subset_ball hR))

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.isCompact_core (ch : DisjointBallChart m f) : IsCompact ch.core :=
  ch.isCompact_image_closedBall (by norm_num)

noncomputable def DisjointBallChart.perturb (ch : DisjointBallChart m f) (v : Em m) (x : M) : M :=
  open scoped Classical in
  if x ∈ ch.U then ch.ψ (hBump v (ch.φ x)) else x

noncomputable def DisjointBallChart.perturbInv (ch : DisjointBallChart m f)
    (v : Em m) (x : M) : M :=
  open scoped Classical in
  if x ∈ ch.U then ch.ψ (hBumpInv v (ch.φ x)) else x

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_zero (ch : DisjointBallChart m f) (x : M) :
    ch.perturb 0 x = x := by
  dsimp only [perturb]
  split_ifs with hx
  · rw [hBump_zero_param, ch.left_inv hx]
  · rfl

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_of_notMem (ch : DisjointBallChart m f) (v : Em m)
    {x : M} (hx : x ∉ ch.U) : ch.perturb v x = x := if_neg hx

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_of_mem (ch : DisjointBallChart m f) (v : Em m)
    {x : M} (hx : x ∈ ch.U) : ch.perturb v x = ch.ψ (hBump v (ch.φ x)) := if_pos hx

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturbInv_of_notMem (ch : DisjointBallChart m f) (v : Em m)
    {x : M} (hx : x ∉ ch.U) : ch.perturbInv v x = x := if_neg hx

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturbInv_of_mem (ch : DisjointBallChart m f) (v : Em m)
    {x : M} (hx : x ∈ ch.U) : ch.perturbInv v x = ch.ψ (hBumpInv v (ch.φ x)) := if_pos hx

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_mem_U_iff (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) (x : M) : ch.perturb v x ∈ ch.U ↔ x ∈ ch.U := by
  by_cases hx : x ∈ ch.U
  · rw [ch.perturb_of_mem v hx]
    have h3 : ‖hBump v (ch.φ x)‖ < 3 :=
      (hBump_norm_lt_three_iff hv _).mpr
        (by simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hx)
    exact ⟨fun _ => hx, fun _ => ch.maps_ψ (by simpa [Metric.mem_ball, dist_zero_right] using h3)⟩
  · rw [ch.perturb_of_notMem v hx]

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_eq_self_outside_supp (ch : DisjointBallChart m f) (v : Em m)
    {x : M} (hx : x ∉ ch.ψ '' Metric.closedBall (0 : Em m) (5 / 2)) :
    ch.perturb v x = x := by
  by_cases hxU : x ∈ ch.U
  · rw [ch.perturb_of_mem v hxU]
    have hge : (5 / 2 : ℝ) ≤ ‖ch.φ x‖ := by
      by_contra hlt
      exact hx ⟨ch.φ x,
        by simpa [Metric.mem_closedBall, dist_zero_right] using (lt_of_not_ge hlt).le,
        ch.left_inv hxU⟩
    rw [hBump_eq_self_of_ge v hge, ch.left_inv hxU]
  · exact ch.perturb_of_notMem v hxU

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_left_inv (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) : Function.LeftInverse (ch.perturbInv v) (ch.perturb v) := by
  intro x
  by_cases hx : x ∈ ch.U
  · have hgxU : ch.perturb v x ∈ ch.U := (ch.perturb_mem_U_iff hv x).mpr hx
    have h3 : hBump v (ch.φ x) ∈ Metric.ball (0 : Em m) 3 := by
      rw [Metric.mem_ball, dist_zero_right, hBump_norm_lt_three_iff hv]
      simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hx
    simp only [perturbInv, if_pos hgxU]
    rw [ch.perturb_of_mem v hx, ch.right_inv h3, hBump_left_inv hv, ch.left_inv hx]
  · have hgxU : ch.perturb v x ∉ ch.U := fun h => hx ((ch.perturb_mem_U_iff hv x).mp h)
    simp only [perturbInv, if_neg hgxU, ch.perturb_of_notMem v hx]

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.perturb_right_inv (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) : Function.RightInverse (ch.perturbInv v) (ch.perturb v) := by
  intro x
  by_cases hx : x ∈ ch.U
  · have hφx : ‖ch.φ x‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hx
    have h3 : hBumpInv v (ch.φ x) ∈ Metric.ball (0 : Em m) 3 := by
      simpa [Metric.mem_ball, dist_zero_right] using hBumpInv_norm_lt_three hv hφx
    have hinvU : ch.perturbInv v x ∈ ch.U := by
      simp only [perturbInv, if_pos hx]; exact ch.maps_ψ h3
    rw [ch.perturb_of_mem v hinvU]
    simp only [perturbInv, if_pos hx]
    rw [ch.right_inv h3, hBump_right_inv hv, ch.left_inv hx]
  · have hinv : ch.perturbInv v x = x := by simp [perturbInv, hx]
    rw [hinv, ch.perturb_of_notMem v hx]

omit [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.contMDiffOn_perturb_joint (ch : DisjointBallChart m f) :
    ContMDiffOn (𝓘(ℝ, Em m).prod (𝓡 m)) (𝓡 m) ∞
      (fun p : Em m × M => ch.perturb p.1 p.2)
      (Metric.ball (0 : Em m) (deltaBump m) ×ˢ univ) := by
  intro ⟨v, x⟩ ⟨hv, _⟩
  let supp : Set M := ch.ψ '' Metric.closedBall (0 : Em m) (5 / 2)
  have hsupp_closed : IsClosed supp := (ch.isCompact_image_closedBall (by norm_num)).isClosed
  by_cases hxU : x ∈ ch.U
  · have hopen : IsOpen (Metric.ball (0 : Em m) (deltaBump m) ×ˢ ch.U) :=
      Metric.isOpen_ball.prod ch.isOpen_U
    have hmem : (v, x) ∈ Metric.ball (0 : Em m) (deltaBump m) ×ˢ ch.U := ⟨hv, hxU⟩
    let loc : Em m × M → M := fun p => ch.ψ (hBump p.1 (ch.φ p.2))
    have hpair : ContMDiffOn (𝓘(ℝ, Em m).prod (𝓡 m)) 𝓘(ℝ, Em m × Em m) ∞
        (fun p : Em m × M => (p.1, ch.φ p.2))
        (Metric.ball (0 : Em m) (deltaBump m) ×ˢ ch.U) :=
      contMDiff_fst.contMDiffOn.prodMk_space
        (ch.smooth_φ.comp contMDiff_snd.contMDiffOn (fun _ hp => hp.2))
    have hh : ContMDiffOn (𝓘(ℝ, Em m).prod (𝓡 m)) 𝓘(ℝ, Em m) ∞
        (fun p : Em m × M => hBump p.1 (ch.φ p.2))
        (Metric.ball (0 : Em m) (deltaBump m) ×ˢ ch.U) :=
      (contDiff_hBump_uncurry m).contMDiff.comp_contMDiffOn hpair
    have hloc_cd : ContMDiffOn (𝓘(ℝ, Em m).prod (𝓡 m)) (𝓡 m) ∞ loc
        (Metric.ball (0 : Em m) (deltaBump m) ×ˢ ch.U) :=
      ch.smooth_ψ.comp hh (fun p hp => by
        change hBump p.1 (ch.φ p.2) ∈ Metric.ball (0 : Em m) 3
        rw [Metric.mem_ball, dist_zero_right,
          hBump_norm_lt_three_iff (by simpa [Metric.mem_ball, dist_zero_right] using hp.1)]
        simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hp.2)
    have hev : (fun p : Em m × M => ch.perturb p.1 p.2) =ᶠ[nhds (v, x)] loc := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact ch.perturb_of_mem p.1 hp.2
    exact ((hloc_cd.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · have hxs : x ∉ supp := fun ⟨z, hz, hzx⟩ =>
      hxU (hzx ▸ ch.maps_ψ (Metric.closedBall_subset_ball (by norm_num) hz))
    have hopen : IsOpen ((univ : Set (Em m)) ×ˢ suppᶜ) := isOpen_univ.prod hsupp_closed.isOpen_compl
    have hev : (fun p : Em m × M => ch.perturb p.1 p.2) =ᶠ[nhds (v, x)] Prod.snd := by
      filter_upwards [hopen.mem_nhds ⟨mem_univ v, hxs⟩] with p hp
      exact ch.perturb_eq_self_outside_supp p.1 hp.2
    exact (contMDiffAt_snd.congr_of_eventuallyEq hev).contMDiffWithinAt

omit [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.contMDiff_perturbInv (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) : ContMDiff (𝓡 m) (𝓡 m) ∞ (ch.perturbInv v) := by
  have hh_md : ContMDiff 𝓘(ℝ, Em m) 𝓘(ℝ, Em m) ∞ (hBumpInv v) :=
    (contDiff_hBumpInv hv).contMDiff
  let supp : Set M := ch.ψ '' Metric.closedBall (0 : Em m) (5 / 2)
  have hsupp_closed : IsClosed supp := (ch.isCompact_image_closedBall (by norm_num)).isClosed
  intro x
  by_cases hxU : x ∈ ch.U
  · have hmap : MapsTo (hBumpInv v ∘ ch.φ) ch.U (Metric.ball (0 : Em m) 3) := fun y hy => by
      have hy3 : ‖ch.φ y‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hy
      have hh3 : ‖hBumpInv v (ch.φ y)‖ < 3 := hBumpInv_norm_lt_three hv hy3
      simpa [Metric.mem_ball, dist_zero_right] using hh3
    have hloc_cd : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (fun y => ch.ψ (hBumpInv v (ch.φ y))) ch.U :=
      ch.smooth_ψ.comp (hh_md.comp_contMDiffOn ch.smooth_φ) hmap
    have hev : ch.perturbInv v =ᶠ[nhds x] fun y => ch.ψ (hBumpInv v (ch.φ y)) :=
      eventually_of_mem (ch.isOpen_U.mem_nhds hxU) (fun y hy => ch.perturbInv_of_mem v hy)
    exact (hloc_cd.contMDiffAt (ch.isOpen_U.mem_nhds hxU)).congr_of_eventuallyEq hev
  · have hxs : x ∉ supp := fun ⟨z, hz, hzx⟩ =>
      hxU (hzx ▸ ch.maps_ψ (Metric.closedBall_subset_ball (by norm_num) hz))
    have hev : ch.perturbInv v =ᶠ[nhds x] id := by
      filter_upwards [hsupp_closed.isOpen_compl.mem_nhds hxs] with y hy
      by_cases hyU : y ∈ ch.U
      · rw [ch.perturbInv_of_mem v hyU, id_eq]
        have hge : (5 / 2 : ℝ) ≤ ‖ch.φ y‖ := by
          by_contra hlt
          have hle : ‖ch.φ y‖ ≤ 5 / 2 := (lt_of_not_ge hlt).le
          exact hy ⟨ch.φ y, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
            ch.left_inv hyU⟩
        rw [hBumpInv_eq_self_of_ge hv hge, ch.left_inv hyU]
      · exact ch.perturbInv_of_notMem v hyU
    exact contMDiffAt_id.congr_of_eventuallyEq hev

omit [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.contMDiff_perturb (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) : ContMDiff (𝓡 m) (𝓡 m) ∞ (ch.perturb v) := by
  have hh_md : ContMDiff 𝓘(ℝ, Em m) 𝓘(ℝ, Em m) ∞ (hBump v) :=
    (contDiff_hBump v).contMDiff
  let supp : Set M := ch.ψ '' Metric.closedBall (0 : Em m) (5 / 2)
  have hsupp_closed : IsClosed supp := (ch.isCompact_image_closedBall (by norm_num)).isClosed
  intro x
  by_cases hxU : x ∈ ch.U
  · have hmap : MapsTo (hBump v ∘ ch.φ) ch.U (Metric.ball (0 : Em m) 3) := fun y hy => by
      have hy3 : ‖ch.φ y‖ < 3 := by simpa [Metric.mem_ball, dist_zero_right] using ch.bij.1 hy
      have hh3 : ‖hBump v (ch.φ y)‖ < 3 := (hBump_norm_lt_three_iff hv _).mpr hy3
      simpa [Metric.mem_ball, dist_zero_right] using hh3
    have hloc_cd : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (fun y => ch.ψ (hBump v (ch.φ y))) ch.U :=
      ch.smooth_ψ.comp (hh_md.comp_contMDiffOn ch.smooth_φ) hmap
    have hev : ch.perturb v =ᶠ[nhds x] fun y => ch.ψ (hBump v (ch.φ y)) :=
      eventually_of_mem (ch.isOpen_U.mem_nhds hxU) (fun y hy => ch.perturb_of_mem v hy)
    exact (hloc_cd.contMDiffAt (ch.isOpen_U.mem_nhds hxU)).congr_of_eventuallyEq hev
  · have hxs : x ∉ supp := fun ⟨z, hz, hzx⟩ =>
      hxU (hzx ▸ ch.maps_ψ (Metric.closedBall_subset_ball (by norm_num) hz))
    have hev : ch.perturb v =ᶠ[nhds x] id :=
      eventually_of_mem (hsupp_closed.isOpen_compl.mem_nhds hxs)
        (fun y hy => ch.perturb_eq_self_outside_supp v hy)
    exact contMDiffAt_id.congr_of_eventuallyEq hev

omit [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.isSmoothDiffeo_perturb (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) : IsSmoothDiffeo m (ch.perturb v) :=
  ⟨ch.perturbInv v, ch.perturb_left_inv hv, ch.perturb_right_inv hv,
    ch.contMDiff_perturb hv, ch.contMDiff_perturbInv hv⟩

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
/-- Because `Disjoint ch.U (f '' ch.U)`, applying `ch.perturb v` does NOT change `f '' S`
anywhere inside `ch.U`! -/
lemma DisjointBallChart.inter_image_f_perturb (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) (S : Set M) :
    ch.U ∩ f '' (ch.perturb v '' S) = ch.U ∩ f '' S := by
  ext q
  constructor
  · rintro ⟨hqU, _, ⟨x, hxS, rfl⟩, rfl⟩
    have hxnotU : x ∉ ch.U := fun hxU =>
      Set.disjoint_left.mp ch.disjoint_f hqU
        ⟨ch.perturb v x, (ch.perturb_mem_U_iff hv x).mpr hxU, rfl⟩
    rw [ch.perturb_of_notMem v hxnotU] at hqU ⊢
    exact ⟨hqU, x, hxS, rfl⟩
  · rintro ⟨hqU, x, hxS, rfl⟩
    have hxnotU : x ∉ ch.U := fun hxU =>
      Set.disjoint_left.mp ch.disjoint_f hqU ⟨x, hxU, rfl⟩
    exact ⟨hqU, ch.perturb v x, ⟨x, hxS, rfl⟩, by rw [ch.perturb_of_notMem v hxnotU]⟩

omit [T2Space M] [IsManifold (𝓡 m) ∞ M] in
lemma DisjointBallChart.tangent_image_f_perturb (ch : DisjointBallChart m f) {v : Em m}
    (hv : ‖v‖ < deltaBump m) (S : Set M) {q : M} (hqU : q ∈ ch.U) :
    submanifoldTangent m (f '' (ch.perturb v '' S)) q = submanifoldTangent m (f '' S) q := by
  have heq : ∀ y ∈ ch.U, y ∈ f '' (ch.perturb v '' S) ↔ y ∈ f '' S := fun y hy => by
    have := Set.ext_iff.mp (ch.inter_image_f_perturb hv S) y
    simp only [mem_inter_iff] at this
    exact ⟨fun h => (this.mp ⟨hy, h⟩).2, fun h => (this.mpr ⟨hy, h⟩).2⟩
  ext w
  constructor
  · rintro ⟨c, hc0, hcS, hcd, rfl⟩
    have hcU := hcd.continuousAt.preimage_mem_nhds (by rw [hc0]; exact ch.isOpen_U.mem_nhds hqU)
    exact ⟨c, hc0, by filter_upwards [hcU, hcS] with t htU htS using (heq (c t) htU).mp htS,
      hcd, rfl⟩
  · rintro ⟨c, hc0, hcS, hcd, rfl⟩
    have hcU := hcd.continuousAt.preimage_mem_nhds (by rw [hc0]; exact ch.isOpen_U.mem_nhds hqU)
    exact ⟨c, hc0, by filter_upwards [hcU, hcS] with t htU htS using (heq (c t) htU).mpr htS,
      hcd, rfl⟩

/-- Smooth time-profile `t ↦ sin(π t / 2) • v` mapping `0 ↦ 0`, `1 ↦ v`, with norm `≤ ‖v‖`
for all `t ∈ ℝ`. -/
noncomputable def timeScale (t : ℝ) : ℝ := Real.sin (Real.pi / 2 * t)

lemma timeScale_zero : timeScale 0 = 0 := by simp [timeScale]
lemma timeScale_one : timeScale 1 = 1 := by simp [timeScale]
lemma abs_timeScale_le_one (t : ℝ) : |timeScale t| ≤ 1 := Real.abs_sin_le_one _
lemma contDiff_timeScale : ContDiff ℝ ∞ timeScale :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

noncomputable def DisjointBallChart.isotopy (ch : DisjointBallChart m f)
    (v : Em m) (t : ℝ) (x : M) : M :=
  ch.perturb (timeScale t • v) x

lemma DisjointBallChart.norm_timeScale_lt {v : Em m} (hv : ‖v‖ < deltaBump m) (t : ℝ) :
    ‖timeScale t • v‖ < deltaBump m := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |timeScale t| * ‖v‖ ≤ 1 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_timeScale_le_one t) (norm_nonneg v)
    _ = ‖v‖ := one_mul _
    _ < deltaBump m := hv

/-! ### Part B4: Local Sard step establishing transversality on `ch.core` -/

def AreTransverseOn (m : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Em m) M] (N₁ N₂ C : Set M) : Prop :=
  ∀ p ∈ C, p ∈ N₁ ∩ N₂ → ∀ v : TangentSpace (𝓡 m) p,
    ∃ v₁ ∈ submanifoldTangent m N₁ p, ∃ v₂ ∈ submanifoldTangent m N₂ p, v₁ + v₂ = v

lemma finite_slice_cover {n : ℕ} {S K : Set M}
    (hS : IsEmbeddedSmoothSubmanifold m n S) (hSc : IsCompact S)
    (hKc : IsCompact K) {M₀ : Set M} (hM₀ : IsOpen M₀) (hKM₀ : K ⊆ M₀) :
    ∃ (k : ℕ) (sl : Fin k → LocalSlice m n S),
      (∀ i, (sl i).nbhd ⊆ M₀) ∧
      S ∩ K ⊆ ⋃ i : Fin k, (sl i).nbhd := by
  have hSK : IsCompact (S ∩ K) := hSc.inter_right hKc.isClosed
  choose sl _ _ _ hpnb hsub using fun p : ↥(S ∩ K) =>
    exists_localSlice hS p.2.1 hM₀ (hKM₀ p.2.2)
  have hcov : S ∩ K ⊆ ⋃ p : ↥(S ∩ K), (sl p).nbhd := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hpnb ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hSK.elim_finite_subcover (fun p => (sl p).nbhd)
    (fun p => (sl p).isOpen_nbhd) hcov
  let e : Fin t.card ≃ ↥t := t.equivFin.symm
  refine ⟨t.card, fun i => sl (e i).1, fun i => hsub (e i).1, ?_⟩
  intro x hx
  rcases mem_iUnion₂.mp (ht hx) with ⟨p, hpt, hxp⟩
  exact mem_iUnion.mpr ⟨e.symm ⟨p, hpt⟩, by simpa using hxp⟩

lemma DisjointBallChart.exists_sard_param (ch : DisjointBallChart m f)
    {n : ℕ} {S : Set M} (hSc : IsCompact S) (hS : IsEmbeddedSmoothSubmanifold m n S)
    (hf : IsSmoothDiffeo m f) {η : ℝ} (hη : 0 < η) :
    ∃ v : Em m, ‖v‖ < min η (deltaBump m) ∧
      AreTransverseOn m (ch.perturb v '' S) (f '' (ch.perturb v '' S)) ch.core := by
  have hη' : 0 < min η (deltaBump m) := lt_min hη (deltaBump_pos m)
  let K₁ : Set M := ch.ψ '' Metric.closedBall (0 : Em m) (5 / 4)
  have hK₁c : IsCompact K₁ := ch.isCompact_image_closedBall (by norm_num)
  have hK₁U : K₁ ⊆ ch.U := fun _ ⟨z, hz, hzx⟩ =>
    hzx ▸ ch.maps_ψ (Metric.closedBall_subset_ball (by norm_num) hz)
  let Sf : Set M := f '' S
  have hSfc : IsCompact Sf := by
    rcases hf with ⟨_, _, _, hfs, _⟩; exact hSc.image hfs.continuous
  have hSf : IsEmbeddedSmoothSubmanifold m n Sf := diffeo_image_submanifold hS hf
  obtain ⟨k₁, sl₁, hsl₁U, hcov₁⟩ := finite_slice_cover hS hSc hK₁c ch.isOpen_U hK₁U
  obtain ⟨k₂, sl₂, hsl₂U, hcov₂⟩ := finite_slice_cover hSf hSfc hK₁c ch.isOpen_U hK₁U
  -- Pack `(Fin n → ℝ) × (Fin n → ℝ)` as `Fin (n + n) → ℝ`
  let fstProj : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w j => w (Fin.castAdd n j), map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
  let sndProj : (Fin (n + n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w j => w (Fin.natAdd n j), map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
  let domP : Fin k₁ × Fin k₂ → Set (Fin (n + n) → ℝ) := fun ij =>
    fstProj ⁻¹' (sl₁ ij.1).dom ∩ sndProj ⁻¹' (sl₂ ij.2).dom
  let mapP : Fin k₁ × Fin k₂ → (Fin (n + n) → ℝ) → Em m := fun ij w =>
    ch.φ ((sl₂ ij.2).param (sndProj w)) - ch.φ ((sl₁ ij.1).param (fstProj w))
  have hdomP : ∀ ij, IsOpen (domP ij) := fun ij =>
    ((sl₁ ij.1).isOpen_dom.preimage fstProj.continuous).inter
      ((sl₂ ij.2).isOpen_dom.preimage sndProj.continuous)
  have hmapP : ∀ ij, ContDiffOn ℝ ∞ (mapP ij) (domP ij) := by
    intro ij
    have h1 : ContDiffOn ℝ ∞ (fun a => ch.φ ((sl₁ ij.1).param a)) (sl₁ ij.1).dom :=
      (ch.smooth_φ.comp (sl₁ ij.1).contMDiff_param
        (fun a ha => hsl₁U ij.1 ((sl₁ ij.1).maps_param ha).1)).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun b => ch.φ ((sl₂ ij.2).param b)) (sl₂ ij.2).dom :=
      (ch.smooth_φ.comp (sl₂ ij.2).contMDiff_param
        (fun b hb => hsl₂U ij.2 ((sl₂ ij.2).maps_param hb).1)).contDiffOn
    exact (h2.comp sndProj.contDiff.contDiffOn (fun _ hw => hw.2)).sub
      (h1.comp fstProj.contDiff.contDiffOn (fun _ hw => hw.1))
  obtain ⟨v, hvb, hreg⟩ := exists_regular_value_in_ball domP mapP hdomP hmapP hη'
  have hvlt : ‖v‖ < min η (deltaBump m) := by simpa [Metric.mem_ball, dist_zero_right] using hvb
  have hvd : ‖v‖ < deltaBump m := hvlt.trans_le (min_le_right _ _)
  have hv8 : ‖v‖ < 1 / 8 := hvd.trans_le (min_le_left _ _)
  refine ⟨v, hvlt, ?_⟩
  intro q hqC ⟨hq₁, hq₂⟩
  rcases hqC with ⟨y, hy1, rfl⟩
  have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy1
  have hy3 : y ∈ Metric.ball (0 : Em m) 3 :=
    Metric.closedBall_subset_ball (by norm_num) hy1
  have hqU : ch.ψ y ∈ ch.U := ch.maps_ψ hy3
  have hφq : ch.φ (ch.ψ y) = y := ch.right_inv hy3
  -- Identify `x ∈ S ∩ K₁` with `ch.perturb v x = ch.ψ y` and `ch.φ x = y - v`
  rcases hq₁ with ⟨x, hxS, hgx⟩
  have hxU : x ∈ ch.U := (ch.perturb_mem_U_iff hvd x).mp (hgx ▸ hqU)
  have hφx : ch.φ x = y - v := by
    have hinv : ch.perturbInv v (ch.ψ y) = x := by rw [← hgx, ch.perturb_left_inv hvd]
    have hyle : ‖y‖ ≤ 5 / 4 := by linarith
    rw [ch.perturbInv_of_mem v hqU, hφq, hBumpInv_eq_sub_of_le hvd hyle] at hinv
    have hynv3 : y - v ∈ Metric.ball (0 : Em m) 3 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
        _ < 3 := by linarith
    rw [← hinv, ch.right_inv hynv3]
  have hynv : ‖y - v‖ ≤ 5 / 4 := by
    calc ‖y - v‖ ≤ ‖y‖ + ‖v‖ := norm_sub_le y v
      _ ≤ 5 / 4 := by linarith
  have hxK₁ : x ∈ K₁ := ⟨y - v,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hynv,
    by rw [← hφx, ch.left_inv hxU]⟩
  -- Also `ch.ψ y ∈ Sf ∩ K₁`
  have hqSf : ch.ψ y ∈ Sf :=
    ((Set.ext_iff.mp (ch.inter_image_f_perturb hvd S) (ch.ψ y)).mp ⟨hqU, hq₂⟩).2
  have hqK₁ : ch.ψ y ∈ K₁ := ⟨y,
    by simpa [Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖y‖ ≤ 5 / 4), rfl⟩
  -- Pick slices `i` around `x` and `j` around `ch.ψ y`
  rcases mem_iUnion.mp (hcov₁ ⟨hxS, hxK₁⟩) with ⟨i, hxi⟩
  rcases mem_iUnion.mp (hcov₂ ⟨hqSf, hqK₁⟩) with ⟨j, hqj⟩
  let a : Fin n → ℝ := (sl₁ i).inv x
  let b : Fin n → ℝ := (sl₂ j).inv (ch.ψ y)
  have ha : a ∈ (sl₁ i).dom := (sl₁ i).maps_inv ⟨hxi, hxS⟩
  have hb : b ∈ (sl₂ j).dom := (sl₂ j).maps_inv ⟨hqj, hqSf⟩
  have hαa : (sl₁ i).param a = x := (sl₁ i).left_inv x ⟨hxi, hxS⟩
  have hβb : (sl₂ j).param b = ch.ψ y := (sl₂ j).left_inv (ch.ψ y) ⟨hqj, hqSf⟩
  let w : Fin (n + n) → ℝ := Fin.append a b
  have hwf : fstProj w = a := funext (fun l => Fin.append_left a b l)
  have hws : sndProj w = b := funext (fun l => Fin.append_right a b l)
  have hw_dom : w ∈ domP (i, j) := ⟨by show fstProj w ∈ (sl₁ i).dom; rwa [hwf],
    by show sndProj w ∈ (sl₂ j).dom; rwa [hws]⟩
  have hw_val : mapP (i, j) w = v := by
    simp only [mapP, hwf, hws, hαa, hβb, hφq, hφx]; abel
  have hsurj_P : Function.Surjective (fderiv ℝ (mapP (i, j)) w) :=
    hreg (i, j) w hw_dom hw_val
  -- Relate `fderiv (mapP (i, j)) w` to `fderiv (ch.φ ∘ ch.perturb v ∘ α) a + fderiv (ch.φ ∘ β) b`
  let α' : (Fin n → ℝ) → M := ch.perturb v ∘ (sl₁ i).param
  let β : (Fin n → ℝ) → M := (sl₂ j).param
  rcases ch.isSmoothDiffeo_perturb hvd with ⟨g', hLg, hRg, hgs, hg's⟩
  have hα'a : α' a = ch.ψ y := by simp [α', hαa, hgx]
  have hαd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) (sl₁ i).param a :=
    ((sl₁ i).contMDiff_param.contMDiffAt ((sl₁ i).isOpen_dom.mem_nhds ha)).mdifferentiableAt
      (by simp)
  have hα'd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a :=
    (hgs.mdifferentiableAt (by simp)).comp a hαd
  have hβd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b :=
    ((sl₂ j).contMDiff_param.contMDiffAt ((sl₂ j).isOpen_dom.mem_nhds hb)).mdifferentiableAt
      (by simp)
  have hfa_eq : fderiv ℝ (ch.φ ∘ α') a = fderiv ℝ (ch.φ ∘ (sl₁ i).param) a := by
    have hev : ch.φ ∘ α' =ᶠ[nhds a] fun a' => ch.φ ((sl₁ i).param a') + v := by
      have hnorm_lt : ‖ch.φ ((sl₁ i).param a)‖ < 3 / 2 := by
        rw [hαa, hφx]; linarith
      have hcont_φa : ContinuousAt (fun a' => ch.φ ((sl₁ i).param a')) a :=
        (ch.smooth_φ.continuousOn.continuousAt
          (ch.isOpen_U.mem_nhds (by rw [hαa]; exact hxU))).comp hαd.continuousAt
      have hev1 := hcont_φa.preimage_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hnorm_lt)
      have hev2 := (sl₁ i).isOpen_dom.mem_nhds ha
      filter_upwards [hev1, hev2] with a' ha'1 ha'2
      have hpU : (sl₁ i).param a' ∈ ch.U := hsl₁U i ((sl₁ i).maps_param ha'2).1
      have hlt' : ‖ch.φ ((sl₁ i).param a')‖ < 3 / 2 := ha'1
      have h3' : ch.φ ((sl₁ i).param a') + v ∈ Metric.ball (0 : Em m) 3 := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖ch.φ ((sl₁ i).param a') + v‖ ≤ ‖ch.φ ((sl₁ i).param a')‖ + ‖v‖ := norm_add_le _ _
          _ < 3 := by linarith
      simp only [Function.comp_apply, α', ch.perturb_of_mem v hpU,
        hBump_eq_add_of_le v hlt'.le, ch.right_inv h3']
    have hd1 : HasFDerivAt (ch.φ ∘ (sl₁ i).param) (fderiv ℝ (ch.φ ∘ (sl₁ i).param) a) a :=
      (((ch.smooth_φ.contMDiffAt (ch.isOpen_U.mem_nhds (by rw [hαa]; exact hxU))).mdifferentiableAt
        (by simp)).comp a hαd).differentiableAt.hasFDerivAt
    exact ((hd1.add_const v).congr_of_eventuallyEq hev).fderiv
  have hsurj_sum : Function.Surjective (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (ch.φ ∘ α') a u.1 + fderiv ℝ (ch.φ ∘ β) b u.2) := by
    have hd1 : HasFDerivAt (ch.φ ∘ (sl₁ i).param) (fderiv ℝ (ch.φ ∘ (sl₁ i).param) a) a :=
      (((ch.smooth_φ.contMDiffAt (ch.isOpen_U.mem_nhds (by rw [hαa]; exact hxU))).mdifferentiableAt
        (by simp)).comp a hαd).differentiableAt.hasFDerivAt
    have hd2 : HasFDerivAt (ch.φ ∘ β) (fderiv ℝ (ch.φ ∘ β) b) b :=
      (((ch.smooth_φ.contMDiffAt
        (ch.isOpen_U.mem_nhds (by dsimp only [β]; rw [hβb]; exact hqU))).mdifferentiableAt
        (by simp)).comp b hβd).differentiableAt.hasFDerivAt
    have hdP : HasFDerivAt (mapP (i, j))
        ((fderiv ℝ (ch.φ ∘ β) b).comp sndProj -
          (fderiv ℝ (ch.φ ∘ (sl₁ i).param) a).comp fstProj) w :=
      ((show HasFDerivAt (ch.φ ∘ β) _ (sndProj w) by rwa [hws]).comp w sndProj.hasFDerivAt).sub
        ((show HasFDerivAt (ch.φ ∘ (sl₁ i).param) _ (fstProj w) by rwa [hwf]).comp w
          fstProj.hasFDerivAt)
    rw [hdP.fderiv] at hsurj_P
    intro z
    obtain ⟨dw, hdw⟩ := hsurj_P z
    refine ⟨(-fstProj dw, sndProj dw), ?_⟩
    dsimp only
    rw [hfa_eq, map_neg]
    calc -fderiv ℝ (ch.φ ∘ (sl₁ i).param) a (fstProj dw) + fderiv ℝ (ch.φ ∘ β) b (sndProj dw)
        = fderiv ℝ (ch.φ ∘ β) b (sndProj dw) - fderiv ℝ (ch.φ ∘ (sl₁ i).param) a (fstProj dw) := by
          abel
      _ = z := hdw
  have hT₁ : submanifoldTangent m (ch.perturb v '' S) (ch.ψ y) =
      hα'a ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) := by
    have hT₁_raw : submanifoldTangent m (ch.perturb v '' S) (α' a) =
        Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) := by
      change submanifoldTangent m (ch.perturb v '' S) (ch.perturb v ((sl₁ i).param a)) = _
      rw [submanifoldTangent_diffeo_image hLg hRg hgs hg's ((sl₁ i).param a),
        (sl₁ i).tangent_eq a ha, ← Set.range_comp]
      congr 1; ext u
      rw [Function.comp_apply]
      exact (congr_arg (fun T => T u)
        (mfderiv_comp a (hgs.mdifferentiableAt (by simp)) hαd)).symm
    exact (fun (q' : M) (hq' : α' a = q') =>
      show submanifoldTangent m (ch.perturb v '' S) q' =
        hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) by
        subst hq'; exact hT₁_raw) (ch.ψ y) hα'a
  have hT₂ : submanifoldTangent m (f '' (ch.perturb v '' S)) (ch.ψ y) =
      hβb ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b) := by
    rw [ch.tangent_image_f_perturb hvd S hqU]
    have hT₂_raw : submanifoldTangent m Sf (β b) =
        Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b) := (sl₂ j).tangent_eq b hb
    exact (fun (q' : M) (hq' : β b = q') =>
      show submanifoldTangent m Sf q' =
        hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β b) by
        subst hq'; exact hT₂_raw) (ch.ψ y) hβb
  exact (transverseAt_iff_chart_surj ch.isOpen_U Metric.isOpen_ball hqU (by rw [hφq]; exact hy3)
    ch.left_inv ch.right_inv ch.smooth_φ ch.smooth_ψ hα'a hβb hα'd hβd hT₁ hT₂).mpr hsurj_sum

/-! ### Part B5: Openness of transversality on any compact subset `C ⊆ M` -/

lemma DisjointBallChart.open_transverseOn (ch : DisjointBallChart m f)
    {n : ℕ} {S C : Set M} (hSc : IsCompact S) (hS : IsEmbeddedSmoothSubmanifold m n S)
    (hCc : IsCompact C) (hf : IsSmoothDiffeo m f)
    (htr : AreTransverseOn m S (f '' S) C) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ v : Em m, ‖v‖ < η₁ →
      AreTransverseOn m (ch.perturb v '' S) (f '' (ch.perturb v '' S)) C := by
  by_cases hSe : S = ∅
  · subst hSe
    refine ⟨1, one_pos, fun _ _ p _ hp => ?_⟩
    simp at hp
  rcases hf with ⟨fInv, hLf, hRf, hfs, hfInvs⟩
  let Bδ : Set (Em m) := Metric.ball (0 : Em m) (deltaBump m)
  have hg_cont : ContinuousOn (fun p : Em m × M => ch.perturb p.1 p.2) (Bδ ×ˢ univ) :=
    ch.contMDiffOn_perturb_joint.continuousOn
  -- Local stability around each pair `(x, y) ∈ S ×ˢ S`
  have hloc : ∀ xy : S × S, ∃ (O₁ O₂ : Set M) (δ : ℝ),
      IsOpen O₁ ∧ IsOpen O₂ ∧ xy.1.1 ∈ O₁ ∧ xy.2.1 ∈ O₂ ∧ 0 < δ ∧ δ ≤ deltaBump m ∧
      ∀ v : Em m, ‖v‖ < δ → ∀ x' ∈ O₁ ∩ S, ∀ y' ∈ O₂ ∩ S,
        ch.perturb v x' ∈ C → ch.perturb v x' = f (ch.perturb v y') →
        ∀ w : TangentSpace (𝓡 m) (ch.perturb v x'),
          ∃ v₁ ∈ submanifoldTangent m (ch.perturb v '' S) (ch.perturb v x'),
          ∃ v₂ ∈ submanifoldTangent m (f '' (ch.perturb v '' S)) (ch.perturb v x'),
            v₁ + v₂ = w := by
    intro ⟨⟨x, hxS⟩, ⟨y, hyS⟩⟩
    have h0B : (0 : Em m) ∈ Bδ := Metric.mem_ball_self (deltaBump_pos m)
    have hgx_cont : ContinuousAt (fun p : Em m × M => ch.perturb p.1 p.2) (0, x) :=
      hg_cont.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨h0B, mem_univ x⟩)
    have hgy_cont : ContinuousAt (fun p : Em m × M => f (ch.perturb p.1 p.2)) (0, y) :=
      hfs.continuous.continuousAt.comp
        (hg_cont.continuousAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨h0B, mem_univ y⟩))
    by_cases hxC : x ∉ C
    · have hev := hgx_cont.preimage_mem_nhds
        (hCc.isClosed.isOpen_compl.mem_nhds (by rwa [ch.perturb_zero]))
      rcases mem_nhds_prod_iff.mp hev with ⟨U₁, hU₁, O₁, hO₁, hsub⟩
      rcases Metric.mem_nhds_iff.mp hU₁ with ⟨δ₀, hδ₀, hbδ⟩
      obtain ⟨O₁', hO₁'sub, hO₁'o, hxO₁'⟩ := mem_nhds_iff.mp hO₁
      let δ := min δ₀ (deltaBump m)
      refine ⟨O₁', univ, δ, hO₁'o, isOpen_univ, hxO₁', mem_univ y,
        lt_min hδ₀ (deltaBump_pos m), min_le_right _ _, ?_⟩
      intro v hv x' hx' _ _ hC'
      have hvb : v ∈ U₁ := hbδ
        (by simpa [Metric.mem_ball, dist_zero_right] using (hv.trans_le (min_le_left _ _)))
      have hnotin : ch.perturb v x' ∉ C := hsub (a := (v, x')) ⟨hvb, hO₁'sub hx'.1⟩
      exact False.elim (hnotin hC')
    · have hxCm : x ∈ C := Classical.not_not.mp hxC
      by_cases hxfy : x ≠ f y
      · obtain ⟨A, B, hAo, hBo, hxA, hfyB, hAB⟩ := t2_separation hxfy
        have hev1 := hgx_cont.preimage_mem_nhds (hAo.mem_nhds (by rwa [ch.perturb_zero]))
        have hev2 := hgy_cont.preimage_mem_nhds (hBo.mem_nhds (by rwa [ch.perturb_zero]))
        rcases mem_nhds_prod_iff.mp hev1 with ⟨U₁, hU₁, O₁, hO₁, hsub₁⟩
        rcases mem_nhds_prod_iff.mp hev2 with ⟨U₂, hU₂, O₂, hO₂, hsub₂⟩
        rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂) with ⟨δ₀, hδ₀, hbδ⟩
        obtain ⟨O₁', hO₁'s, hO₁'o, hxO₁'⟩ := mem_nhds_iff.mp hO₁
        obtain ⟨O₂', hO₂'s, hO₂'o, hyO₂'⟩ := mem_nhds_iff.mp hO₂
        let δ := min δ₀ (deltaBump m)
        refine ⟨O₁', O₂', δ, hO₁'o, hO₂'o, hxO₁', hyO₂',
          lt_min hδ₀ (deltaBump_pos m), min_le_right _ _, ?_⟩
        intro v hv x' hx' y' hy' _ heq
        have hvU := hbδ
          (by simpa [Metric.mem_ball, dist_zero_right] using (hv.trans_le (min_le_left _ _)))
        have hA' : ch.perturb v x' ∈ A := hsub₁ (a := (v, x')) ⟨hvU.1, hO₁'s hx'.1⟩
        have hB' : f (ch.perturb v y') ∈ B := hsub₂ (a := (v, y')) ⟨hvU.2, hO₂'s hy'.1⟩
        exact False.elim (Set.disjoint_left.mp hAB hA' (heq ▸ hB'))
      · have heq0 : x = f y := Classical.not_not.mp hxfy
        obtain ⟨slx, h0x, hpx, hix, hxOx, _⟩ := exists_localSlice hS hxS isOpen_univ (mem_univ x)
        obtain ⟨sly, h0y, hpy, hiy, hyOy, _⟩ := exists_localSlice hS hyS isOpen_univ (mem_univ y)
        let e := chartAt (Em m) x
        have hxe : x ∈ e.source := mem_chart_source (Em m) x
        -- Joint smooth chart maps `F₁ (v, a)` and `F₂ (v, b)`
        let Ω₁ : Set (Em m × (Fin n → ℝ)) :=
          {p | p.1 ∈ Bδ ∧ p.2 ∈ slx.dom ∧ ch.perturb p.1 (slx.param p.2) ∈ e.source}
        let Ω₂ : Set (Em m × (Fin n → ℝ)) :=
          {p | p.1 ∈ Bδ ∧ p.2 ∈ sly.dom ∧ f (ch.perturb p.1 (sly.param p.2)) ∈ e.source}
        have hΩ₁_nhds : Ω₁ ∈ nhds ((0 : Em m), (0 : Fin n → ℝ)) := by
          have hslx_c : ContinuousAt slx.param (0 : Fin n → ℝ) :=
            slx.contMDiff_param.continuousOn.continuousAt (slx.isOpen_dom.mem_nhds h0x)
          have hpair_c : ContinuousAt (fun p : Em m × (Fin n → ℝ) => (p.1, slx.param p.2))
              ((0 : Em m), (0 : Fin n → ℝ)) :=
            continuousAt_fst.prodMk (hslx_c.comp (x := ((0 : Em m), (0 : Fin n → ℝ)))
              continuousAt_snd)
          have hc1 : ContinuousAt (fun p : Em m × (Fin n → ℝ) =>
              ch.perturb p.1 (slx.param p.2)) ((0 : Em m), (0 : Fin n → ℝ)) :=
            ContinuousAt.comp (g := fun q : Em m × M => ch.perturb q.1 q.2)
              (by dsimp only; rwa [hpx]) hpair_c
          filter_upwards [(Metric.isOpen_ball.prod slx.isOpen_dom).mem_nhds ⟨h0B, h0x⟩,
            hc1.preimage_mem_nhds (e.open_source.mem_nhds
              (by dsimp only; rw [hpx, ch.perturb_zero]; exact hxe))] with p hp1 hp2
          exact ⟨hp1.1, hp1.2, hp2⟩
        have hΩ₂_nhds : Ω₂ ∈ nhds ((0 : Em m), (0 : Fin n → ℝ)) := by
          have hgy0 : ContinuousAt (fun q : Em m × M => ch.perturb q.1 q.2) (0, y) :=
            hg_cont.continuousAt
              ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨h0B, mem_univ y⟩)
          have hsly_c : ContinuousAt sly.param (0 : Fin n → ℝ) :=
            sly.contMDiff_param.continuousOn.continuousAt (sly.isOpen_dom.mem_nhds h0y)
          have hpair_c : ContinuousAt (fun p : Em m × (Fin n → ℝ) => (p.1, sly.param p.2))
              ((0 : Em m), (0 : Fin n → ℝ)) :=
            continuousAt_fst.prodMk (hsly_c.comp (x := ((0 : Em m), (0 : Fin n → ℝ)))
              continuousAt_snd)
          have hc2 : ContinuousAt (fun p : Em m × (Fin n → ℝ) =>
              f (ch.perturb p.1 (sly.param p.2))) ((0 : Em m), (0 : Fin n → ℝ)) :=
            hfs.continuous.continuousAt.comp
              (ContinuousAt.comp (g := fun q : Em m × M => ch.perturb q.1 q.2)
                (by dsimp only; rwa [hpy]) hpair_c)
          filter_upwards [(Metric.isOpen_ball.prod sly.isOpen_dom).mem_nhds ⟨h0B, h0y⟩,
            hc2.preimage_mem_nhds (e.open_source.mem_nhds
              (by dsimp only; rw [hpy, ch.perturb_zero, ← heq0]; exact hxe))] with p hp1 hp2
          exact ⟨hp1.1, hp1.2, hp2⟩
        let F₁ : Em m × (Fin n → ℝ) → Em m := fun p => e (ch.perturb p.1 (slx.param p.2))
        let F₂ : Em m × (Fin n → ℝ) → Em m := fun p => e (f (ch.perturb p.1 (sly.param p.2)))
        have hfst_sp : ContMDiff 𝓘(ℝ, Em m × (Fin n → ℝ)) 𝓘(ℝ, Em m) ∞
            (Prod.fst : Em m × (Fin n → ℝ) → Em m) := contDiff_fst.contMDiff
        have hsnd_sp : ContMDiff 𝓘(ℝ, Em m × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
            (Prod.snd : Em m × (Fin n → ℝ) → Fin n → ℝ) := contDiff_snd.contMDiff
        have hF₁_cd : ∀ p ∈ Ω₁, ContDiffAt ℝ ∞ F₁ p := by
          intro p ⟨hpB, hpd, hpe⟩
          have hp2 : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓡 m) ∞
              (fun q : Em m × (Fin n → ℝ) => slx.param q.2) p :=
            (slx.contMDiff_param.contMDiffAt (slx.isOpen_dom.mem_nhds hpd)).comp p
              hsnd_sp.contMDiffAt
          have hpair : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓘(ℝ, Em m).prod (𝓡 m)) ∞
              (fun q : Em m × (Fin n → ℝ) => (q.1, slx.param q.2)) p :=
            hfst_sp.contMDiffAt.prodMk hp2
          have hgj : ContMDiffAt (𝓘(ℝ, Em m).prod (𝓡 m)) (𝓡 m) ∞
              (fun q : Em m × M => ch.perturb q.1 q.2) (p.1, slx.param p.2) :=
            ch.contMDiffOn_perturb_joint.contMDiffAt
              ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hpB, mem_univ _⟩)
          have hpert : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓡 m) ∞
              (fun q : Em m × (Fin n → ℝ) => ch.perturb q.1 (slx.param q.2)) p :=
            hgj.comp p hpair
          have hch_at : ContMDiffAt (𝓡 m) 𝓘(ℝ, Em m) ∞ e (ch.perturb p.1 (slx.param p.2)) :=
            (contMDiffOn_chart (x := x)).contMDiffAt (e.open_source.mem_nhds hpe)
          exact (hch_at.comp p hpert).contDiffAt
        have hF₂_cd : ∀ p ∈ Ω₂, ContDiffAt ℝ ∞ F₂ p := by
          intro p ⟨hpB, hpd, hpe⟩
          have hp2 : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓡 m) ∞
              (fun q : Em m × (Fin n → ℝ) => sly.param q.2) p :=
            (sly.contMDiff_param.contMDiffAt (sly.isOpen_dom.mem_nhds hpd)).comp p
              hsnd_sp.contMDiffAt
          have hpair : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓘(ℝ, Em m).prod (𝓡 m)) ∞
              (fun q : Em m × (Fin n → ℝ) => (q.1, sly.param q.2)) p :=
            hfst_sp.contMDiffAt.prodMk hp2
          have hgj : ContMDiffAt (𝓘(ℝ, Em m).prod (𝓡 m)) (𝓡 m) ∞
              (fun q : Em m × M => ch.perturb q.1 q.2) (p.1, sly.param p.2) :=
            ch.contMDiffOn_perturb_joint.contMDiffAt
              ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hpB, mem_univ _⟩)
          have hpert : ContMDiffAt 𝓘(ℝ, Em m × (Fin n → ℝ)) (𝓡 m) ∞
              (fun q : Em m × (Fin n → ℝ) => f (ch.perturb q.1 (sly.param q.2))) p :=
            hfs.contMDiffAt.comp p (hgj.comp p hpair)
          have hch_at : ContMDiffAt (𝓡 m) 𝓘(ℝ, Em m) ∞ e
              (f (ch.perturb p.1 (sly.param p.2))) :=
            (contMDiffOn_chart (x := x)).contMDiffAt (e.open_source.mem_nhds hpe)
          exact (hch_at.comp p hpert).contDiffAt
        let inrCLM : (Fin n → ℝ) →L[ℝ] Em m × (Fin n → ℝ) :=
          ContinuousLinearMap.inr ℝ (Em m) (Fin n → ℝ)
        let Lfn : Em m × (Fin n → ℝ) × (Fin n → ℝ) → ((Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] Em m) :=
          fun q => ((fderiv ℝ F₁ (q.1, q.2.1)).comp inrCLM).coprod
            ((fderiv ℝ F₂ (q.1, q.2.2)).comp inrCLM)
        have hL_part : ∀ v a b, (v, a) ∈ Ω₁ → (v, b) ∈ Ω₂ →
            ∀ u : (Fin n → ℝ) × (Fin n → ℝ),
              Lfn (v, a, b) u =
                fderiv ℝ (fun a' => F₁ (v, a')) a u.1 +
                fderiv ℝ (fun b' => F₂ (v, b')) b u.2 := by
          intro v a b h1 h2 u
          have hd1 : HasFDerivAt (fun a' => F₁ (v, a'))
              ((fderiv ℝ F₁ (v, a)).comp inrCLM) a :=
            ((hF₁_cd (v, a) h1).differentiableAt (by simp)).hasFDerivAt.comp a
              (hasFDerivAt_prodMk_right v a)
          have hd2 : HasFDerivAt (fun b' => F₂ (v, b'))
              ((fderiv ℝ F₂ (v, b)).comp inrCLM) b :=
            ((hF₂_cd (v, b) h2).differentiableAt (by simp)).hasFDerivAt.comp b
              (hasFDerivAt_prodMk_right v b)
          simp only [Lfn, ContinuousLinearMap.coprod_apply, hd1.fderiv, hd2.fderiv]
        have h0Ω₁ : ((0 : Em m), (0 : Fin n → ℝ)) ∈ Ω₁ := mem_of_mem_nhds hΩ₁_nhds
        have h0Ω₂ : ((0 : Em m), (0 : Fin n → ℝ)) ∈ Ω₂ := mem_of_mem_nhds hΩ₂_nhds
        -- Surjectivity of `Lfn (0, 0, 0)` from `htr x hxCm`
        have hL0_surj : Function.Surjective (Lfn (0, 0, 0)) := by
          have htr0 := htr x hxCm ⟨hxS, y, hyS, heq0.symm⟩
          have hαd0 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) slx.param 0 :=
            (slx.contMDiff_param.contMDiffAt (slx.isOpen_dom.mem_nhds h0x)).mdifferentiableAt
              (by simp)
          have hβd0 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) (f ∘ sly.param) 0 :=
            (hfs.mdifferentiableAt (by simp)).comp 0
              ((sly.contMDiff_param.contMDiffAt (sly.isOpen_dom.mem_nhds h0y)).mdifferentiableAt
                (by simp))
          have hT₁0 : submanifoldTangent m S x =
              hpx ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) slx.param 0) := by
            have := slx.tangent_eq 0 h0x
            revert hpx; intro hpx; cases hpx; exact this
          have hβ0 : (f ∘ sly.param) 0 = x := by simp [hpy, heq0]
          have hT₂0 : submanifoldTangent m (f '' S) x =
              hβ0 ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) (f ∘ sly.param) 0) := by
            have hraw : submanifoldTangent m (f '' S) ((f ∘ sly.param) 0) =
                Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) (f ∘ sly.param) 0) := by
              change submanifoldTangent m (f '' S) (f (sly.param 0)) = _
              rw [submanifoldTangent_diffeo_image hLf hRf hfs hfInvs (sly.param 0),
                sly.tangent_eq 0 h0y, ← Set.range_comp]
              congr 1; ext u
              rw [Function.comp_apply]
              exact (congr_arg (fun T => T u)
                (mfderiv_comp (0 : Fin n → ℝ) (hfs.mdifferentiableAt (by simp))
                  ((sly.contMDiff_param.contMDiffAt
                    (sly.isOpen_dom.mem_nhds h0y)).mdifferentiableAt (by simp)))).symm
            exact (fun (q' : M) (hq' : (f ∘ sly.param) 0 = q') =>
              show submanifoldTangent m (f '' S) q' =
                hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) (f ∘ sly.param) 0) by
              subst hq'; exact hraw) x hβ0
          have hsurj0 := (transverseAt_iff_chart_surj e.open_source e.open_target hxe
            (e.map_source hxe) (fun z hz => e.left_inv hz) (fun z hz => e.right_inv hz)
            (contMDiffOn_chart (x := x)) (contMDiffOn_chart_symm (x := x))
            hpx hβ0 hαd0 hβd0 hT₁0 hT₂0).mp htr0
          have hfn_eq : (Lfn (0, 0, 0) : (Fin n → ℝ) × (Fin n → ℝ) → Em m) =
              fun u => fderiv ℝ (e ∘ slx.param) 0 u.1 +
                fderiv ℝ (e ∘ (f ∘ sly.param)) 0 u.2 := by
            funext u
            rw [hL_part 0 0 0 h0Ω₁ h0Ω₂ u]
            have he1 : (fun a' => F₁ (0, a')) = e ∘ slx.param := by
              funext a'; simp [F₁, ch.perturb_zero]
            have he2 : (fun b' => F₂ (0, b')) = e ∘ (f ∘ sly.param) := by
              funext b'; simp [F₂, ch.perturb_zero]
            rw [he1, he2]
          rwa [hfn_eq]
        -- Continuity of `Lfn` at `(0, 0, 0)`
        have hL_cont : ContinuousAt Lfn (0, 0, 0) := by
          have hpr1 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) => (q.1, q.2.1))
              (0, 0, 0) := continuousAt_fst.prodMk continuousAt_snd.fst
          have hpr2 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) => (q.1, q.2.2))
              (0, 0, 0) := continuousAt_fst.prodMk continuousAt_snd.snd
          have hc1 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) =>
              (fderiv ℝ F₁ (q.1, q.2.1)).comp inrCLM) (0, 0, 0) := by
            have hf1 : ContinuousAt (fderiv ℝ F₁) (0, 0) :=
              ((hF₁_cd (0, 0) h0Ω₁).fderiv_right (m := ∞)
                (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).continuousAt
            let compR := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Em m × (Fin n → ℝ))
              (Em m)).flip inrCLM
            exact compR.continuous.continuousAt.comp
              (ContinuousAt.comp (x := ((0 : Em m), (0 : Fin n → ℝ), (0 : Fin n → ℝ))) hf1 hpr1)
          have hc2 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) =>
              (fderiv ℝ F₂ (q.1, q.2.2)).comp inrCLM) (0, 0, 0) := by
            have hf2 : ContinuousAt (fderiv ℝ F₂) (0, 0) :=
              ((hF₂_cd (0, 0) h0Ω₂).fderiv_right (m := ∞)
                (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))).continuousAt
            let compR := (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Em m × (Fin n → ℝ))
              (Em m)).flip inrCLM
            exact compR.continuous.continuousAt.comp
              (ContinuousAt.comp (x := ((0 : Em m), (0 : Fin n → ℝ), (0 : Fin n → ℝ))) hf2 hpr2)
          have heqL : Lfn = fun q =>
              ((fderiv ℝ F₁ (q.1, q.2.1)).comp inrCLM).comp
                (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)) +
              ((fderiv ℝ F₂ (q.1, q.2.2)).comp inrCLM).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
            funext q
            refine ContinuousLinearMap.ext (fun ⟨u₁, u₂⟩ => ?_)
            exact ContinuousLinearMap.coprod_apply _ _ (u₁, u₂)
          rw [heqL]
          let cfst := (ContinuousLinearMap.compL ℝ ((Fin n → ℝ) × (Fin n → ℝ))
            (Fin n → ℝ) (Em m)).flip (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
          let csnd := (ContinuousLinearMap.compL ℝ ((Fin n → ℝ) × (Fin n → ℝ))
            (Fin n → ℝ) (Em m)).flip (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
          exact (cfst.continuous.continuousAt.comp hc1).add
            (csnd.continuous.continuousAt.comp hc2)
        have hev_all : ∀ᶠ q : Em m × (Fin n → ℝ) × (Fin n → ℝ) in nhds (0, 0, 0),
            (q.1, q.2.1) ∈ Ω₁ ∧ (q.1, q.2.2) ∈ Ω₂ ∧ Function.Surjective (Lfn q) := by
          have hpr1 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) => (q.1, q.2.1))
              (0, 0, 0) := continuousAt_fst.prodMk continuousAt_snd.fst
          have hpr2 : ContinuousAt (fun q : Em m × (Fin n → ℝ) × (Fin n → ℝ) => (q.1, q.2.2))
              (0, 0, 0) := continuousAt_fst.prodMk continuousAt_snd.snd
          have he1 := hpr1.preimage_mem_nhds hΩ₁_nhds
          have he2 := hpr2.preimage_mem_nhds hΩ₂_nhds
          have he3 := hL_cont.preimage_mem_nhds (isOpen_surjective_clm.mem_nhds hL0_surj)
          filter_upwards [he1, he2, he3] with q h1 h2 h3 using ⟨h1, h2, h3⟩
        rcases mem_nhds_prod_iff.mp hev_all with ⟨Uv, hUv, Uab, hUab, hsub_all⟩
        rcases mem_nhds_prod_iff.mp hUab with ⟨Ua, hUa, Ub, hUb, hsub_ab⟩
        rcases Metric.mem_nhds_iff.mp hUv with ⟨δ₀, hδ₀, hbδ⟩
        let O₁ : Set M := {x' ∈ slx.nbhd | slx.inv x' ∈ interior Ua}
        let O₂ : Set M := {y' ∈ sly.nbhd | sly.inv y' ∈ interior Ub}
        have hO₁o : IsOpen O₁ := slx.continuousOn_inv.isOpen_inter_preimage
          slx.isOpen_nbhd isOpen_interior
        have hO₂o : IsOpen O₂ := sly.continuousOn_inv.isOpen_inter_preimage
          sly.isOpen_nbhd isOpen_interior
        have hxO₁ : x ∈ O₁ := ⟨hxOx, by rw [hix]; exact mem_interior_iff_mem_nhds.mpr hUa⟩
        have hyO₂ : y ∈ O₂ := ⟨hyOy, by rw [hiy]; exact mem_interior_iff_mem_nhds.mpr hUb⟩
        let δ := min δ₀ (deltaBump m)
        refine ⟨O₁, O₂, δ, hO₁o, hO₂o, hxO₁, hyO₂,
          lt_min hδ₀ (deltaBump_pos m), min_le_right _ _, ?_⟩
        intro v hv x' hx' y' hy' _ heq'
        have hvd : ‖v‖ < deltaBump m := hv.trans_le (min_le_right _ _)
        let a := slx.inv x'
        let b := sly.inv y'
        have hvUv : v ∈ Uv := hbδ
          (by simpa [Metric.mem_ball, dist_zero_right] using (hv.trans_le (min_le_left _ _)))
        have hpack := hsub_all (a := (v, (a, b)))
          ⟨hvUv, hsub_ab (a := (a, b)) ⟨interior_subset hx'.1.2, interior_subset hy'.1.2⟩⟩
        rcases hpack with ⟨hva₁, hvb₂, hsurj_v⟩
        have hax' : slx.param a = x' := slx.left_inv x' ⟨hx'.1.1, hx'.2⟩
        have hby' : sly.param b = y' := sly.left_inv y' ⟨hy'.1.1, hy'.2⟩
        rcases ch.isSmoothDiffeo_perturb hvd with ⟨gInv, hLg, hRg, hgs, hgInvs⟩
        let α' : (Fin n → ℝ) → M := ch.perturb v ∘ slx.param
        let β' : (Fin n → ℝ) → M := f ∘ ch.perturb v ∘ sly.param
        have hα'q : α' a = ch.perturb v x' := by simp [α', hax']
        have hβ'q : β' b = ch.perturb v x' := by simp [β', hby', heq']
        have hqsrc : ch.perturb v x' ∈ e.source := by
          have := hva₁.2.2; rwa [hax'] at this
        have hαd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) slx.param a :=
          (slx.contMDiff_param.contMDiffAt (slx.isOpen_dom.mem_nhds hva₁.2.1)).mdifferentiableAt
            (by simp)
        have hβd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) sly.param b :=
          (sly.contMDiff_param.contMDiffAt (sly.isOpen_dom.mem_nhds hvb₂.2.1)).mdifferentiableAt
            (by simp)
        have hα'd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a :=
          (hgs.mdifferentiableAt (by simp)).comp a hαd
        have hβ'd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β' b :=
          ((hfs.comp hgs).mdifferentiableAt (by simp)).comp b hβd
        have hT₁ : submanifoldTangent m (ch.perturb v '' S) (ch.perturb v x') =
            hα'q ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) := by
          have hraw : submanifoldTangent m (ch.perturb v '' S) (α' a) =
              Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) := by
            change submanifoldTangent m (ch.perturb v '' S) (ch.perturb v (slx.param a)) = _
            rw [submanifoldTangent_diffeo_image hLg hRg hgs hgInvs (slx.param a),
              slx.tangent_eq a hva₁.2.1, ← Set.range_comp]
            congr 1; ext u
            rw [Function.comp_apply]
            exact (congr_arg (fun T => T u)
              (mfderiv_comp a (hgs.mdifferentiableAt (by simp)) hαd)).symm
          exact (fun (q' : M) (hq' : α' a = q') =>
            show submanifoldTangent m (ch.perturb v '' S) q' =
              hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) α' a) by
            subst hq'; exact hraw) (ch.perturb v x') hα'q
        have hT₂ : submanifoldTangent m (f '' (ch.perturb v '' S)) (ch.perturb v x') =
            hβ'q ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β' b) := by
          have hraw : submanifoldTangent m (f '' (ch.perturb v '' S)) (β' b) =
              Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β' b) := by
            have himg_comp : f '' (ch.perturb v '' S) = (f ∘ ch.perturb v) '' S :=
              (Set.image_comp f (ch.perturb v) S).symm
            rw [himg_comp]
            change submanifoldTangent m ((f ∘ ch.perturb v) '' S)
              ((f ∘ ch.perturb v) (sly.param b)) = _
            rw [submanifoldTangent_diffeo_image (g' := gInv ∘ fInv)
                (fun z => by dsimp only [Function.comp_apply]; rw [hLf, hLg])
                (fun z => by dsimp only [Function.comp_apply]; rw [hRg, hRf])
                (hfs.comp hgs) (hgInvs.comp hfInvs) (sly.param b),
              sly.tangent_eq b hvb₂.2.1, ← Set.range_comp]
            congr 1; ext u
            rw [Function.comp_apply]
            exact (congr_arg (fun T => T u)
              (mfderiv_comp b ((hfs.comp hgs).mdifferentiableAt (by simp)) hβd)).symm
          exact (fun (q' : M) (hq' : β' b = q') =>
            show submanifoldTangent m (f '' (ch.perturb v '' S)) q' =
              hq' ▸ Set.range (mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 m) β' b) by
            subst hq'; exact hraw) (ch.perturb v x') hβ'q
        have hsurj_chart : Function.Surjective (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
            fderiv ℝ (e ∘ α') a u.1 + fderiv ℝ (e ∘ β') b u.2) := by
          have hfn : (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
              fderiv ℝ (e ∘ α') a u.1 + fderiv ℝ (e ∘ β') b u.2) = Lfn (v, a, b) := by
            funext u; rw [hL_part v a b hva₁ hvb₂ u]; rfl
          rwa [hfn]
        exact (transverseAt_iff_chart_surj e.open_source e.open_target hqsrc
          (e.map_source hqsrc) (fun z hz => e.left_inv hz) (fun z hz => e.right_inv hz)
          (contMDiffOn_chart (x := x)) (contMDiffOn_chart_symm (x := x))
          hα'q hβ'q hα'd hβ'd hT₁ hT₂).mpr hsurj_chart
  choose O₁ O₂ δ hO₁o hO₂o hxO₁ hyO₂ hδpos hδle hprop using hloc
  have hSS : IsCompact (S ×ˢ S) := hSc.prod hSc
  have hcov : S ×ˢ S ⊆ ⋃ xy : S × S, O₁ xy ×ˢ O₂ xy := fun ⟨x, y⟩ ⟨hx, hy⟩ =>
    mem_iUnion.mpr ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxO₁ _, hyO₂ _⟩
  obtain ⟨t, ht⟩ := hSS.elim_finite_subcover (fun xy => O₁ xy ×ˢ O₂ xy)
    (fun xy => (hO₁o xy).prod (hO₂o xy)) hcov
  have hη_ex : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ xy ∈ t, η₁ ≤ δ xy := by
    by_cases hte : t.Nonempty
    · refine ⟨t.inf' hte δ, (Finset.lt_inf'_iff hte).mpr (fun xy _ => hδpos xy),
        fun xy hxy => Finset.inf'_le δ hxy⟩
    · exact ⟨1, one_pos, fun xy hxy => False.elim (hte ⟨xy, hxy⟩)⟩
  obtain ⟨η₁, hη₁, hη₁le⟩ := hη_ex
  refine ⟨η₁, hη₁, fun v hv q hqC ⟨⟨x', hx'S, hgx'⟩, ⟨_, ⟨y', hy'S, rfl⟩, hfy'⟩⟩ => ?_⟩
  rcases mem_iUnion₂.mp (ht (a := (x', y')) ⟨hx'S, hy'S⟩) with ⟨xy, hxyt, hx'O, hy'O⟩
  have hvδ : ‖v‖ < δ xy := hv.trans_le (hη₁le xy hxyt)
  rw [← hgx'] at hqC hfy' ⊢
  exact hprop xy v hvδ x' ⟨hx'O, hx'S⟩ y' ⟨hy'O, hy'S⟩ hqC hfy'.symm

/-! ### Part B6: Preservation of `IsCrSmallSmoothIsotopy` under tiny bump composition -/

/-- Partial `iteratedFDeriv` in the second variable varies continuously for a jointly `C^∞` map. -/
lemma continuousOn_partial_iteratedFDeriv {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (P × E)} (hΩ : IsOpen Ω) {H : P × E → F} (hH : ContDiffOn ℝ ∞ H Ω) (k : ℕ) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ k (fun z => H (q.1, z)) q.2) Ω := by
  let inr : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  have hslice : ∀ (j : ℕ) (p : P) (z₀ : E), (p, z₀) ∈ Ω →
      iteratedFDeriv ℝ j (fun z => H (p, z)) z₀ =
        (iteratedFDeriv ℝ j H (p, z₀)).compContinuousLinearMap (fun _ => inr) := by
    intro j
    induction j with
    | zero =>
      intro p z₀ _; ext _; rfl
    | succ j ih =>
      intro p z₀ hpz
      have hev_mem : ∀ᶠ z' in nhds z₀, (p, z') ∈ Ω :=
        (Continuous.prodMk_right p).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hpz)
      have hev : iteratedFDeriv ℝ j (fun z => H (p, z)) =ᶠ[nhds z₀]
          fun z' => (iteratedFDeriv ℝ j H (p, z')).compContinuousLinearMap (fun _ => inr) :=
        hev_mem.mono (fun z' hz' => ih p z' hz')
      let pullL : ContinuousMultilinearMap ℝ (fun _ : Fin j => P × E) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F :=
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inr)
      have hdH : HasFDerivAt (iteratedFDeriv ℝ j H) (fderiv ℝ (iteratedFDeriv ℝ j H) (p, z₀))
          (p, z₀) :=
        (((hH.contDiffAt (hΩ.mem_nhds hpz)).iteratedFDeriv_right (m := ∞)
          (by exact_mod_cast (le_top : (⊤ : ℕ∞) + j ≤ ⊤))).differentiableAt (by simp)).hasFDerivAt
      have hd_rhs : HasFDerivAt (fun z' => pullL (iteratedFDeriv ℝ j H (p, z')))
          (pullL.comp ((fderiv ℝ (iteratedFDeriv ℝ j H) (p, z₀)).comp inr)) z₀ :=
        pullL.hasFDerivAt.comp z₀ (hdH.comp z₀ (hasFDerivAt_prodMk_right p z₀))
      have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ j (fun z => H (p, z))) z₀ =
          pullL.comp ((fderiv ℝ (iteratedFDeriv ℝ j H) (p, z₀)).comp inr) :=
        (hd_rhs.congr_of_eventuallyEq hev).fderiv
      ext v
      rw [iteratedFDeriv_succ_apply_left, hfd_eq,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_succ_apply_left]
      rfl
  have heq : EqOn (fun q : P × E => iteratedFDeriv ℝ k (fun z => H (q.1, z)) q.2)
      (fun q : P × E => (iteratedFDeriv ℝ k H q).compContinuousLinearMap (fun _ => inr)) Ω :=
    fun ⟨p, z⟩ hq => hslice k p z hq
  refine ContinuousOn.congr ?_ heq
  have hpull : Continuous
      (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k => P × E) F =>
        M.compContinuousLinearMap (fun _ => inr)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inr)).continuous
  intro q hq
  exact hpull.continuousAt.comp_continuousWithinAt
    (((hH.contDiffAt (hΩ.mem_nhds hq)).iteratedFDeriv_right
      (m := ∞) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))).continuousAt.continuousWithinAt)

/-- Compactness tube lemma around `0 ∈ Em m`: an open set containing `{0} × K` with `K` compact
contains `ball 0 η × K` for some `η > 0`. -/
lemma exists_ball_prod_subset {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {Ω : Set (Em m × X)} (hΩ : IsOpen Ω) (hsub : ∀ x ∈ K, ((0 : Em m), x) ∈ Ω) :
    ∃ η : ℝ, 0 < η ∧ ∀ v : Em m, ‖v‖ < η → ∀ x ∈ K, (v, x) ∈ Ω := by
  by_cases hKe : K = ∅
  · subst hKe; exact ⟨1, one_pos, fun _ _ _ hx => False.elim hx⟩
  have hloc : ∀ x : K, ∃ (δ : ℝ) (O : Set X),
      0 < δ ∧ IsOpen O ∧ x.1 ∈ O ∧ Metric.ball (0 : Em m) δ ×ˢ O ⊆ Ω := by
    intro ⟨x, hx⟩
    rcases mem_nhds_prod_iff.mp (hΩ.mem_nhds (hsub x hx)) with ⟨U₁, hU₁, U₂, hU₂, hs⟩
    rcases Metric.mem_nhds_iff.mp hU₁ with ⟨δ, hδ, hb⟩
    obtain ⟨O, hOs, hOo, hxO⟩ := mem_nhds_iff.mp hU₂
    exact ⟨δ, O, hδ, hOo, hxO, fun ⟨v, y⟩ ⟨hv, hy⟩ => hs ⟨hb hv, hOs hy⟩⟩
  choose δ O hδ hOo hxO hsubO using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hOo
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  by_cases hte : t.Nonempty
  · refine ⟨t.inf' hte δ, (Finset.lt_inf'_iff hte).mpr (fun x _ => hδ x), ?_⟩
    intro v hv x hx
    rcases mem_iUnion₂.mp (ht hx) with ⟨p, hpt, hxp⟩
    have hvb : v ∈ Metric.ball (0 : Em m) (δ p) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hv.trans_le (Finset.inf'_le δ hpt)
    exact hsubO p ⟨hvb, hxp⟩
  · exact ⟨1, one_pos, fun _ _ x hx => by
      rcases mem_iUnion₂.mp (ht hx) with ⟨p, hpt, _⟩
      exact False.elim (hte ⟨p, hpt⟩)⟩

lemma DisjointBallChart.preserve_isotopy [CompactSpace M] (ch : DisjointBallChart m f)
    {W : Set (M × M)} (hWo : IsOpen W)
    {r s : ℕ} {ε : ℝ} {c : Fin s → M} {K : Fin s → Set M}
    (hK : ∀ i : Fin s, IsCompact (K i) ∧ K i ⊆ (chartAt (Em m) (c i)).source)
    {Φ : ℝ → M → M} (hΦ : IsCrSmallSmoothIsotopy m W r s ε c K Φ) :
    ∃ η₂ : ℝ, 0 < η₂ ∧ η₂ ≤ deltaBump m ∧
      ∀ v : Em m, ‖v‖ < η₂ →
        IsCrSmallSmoothIsotopy m W r s ε c K (fun t x => ch.isotopy v t (Φ t x)) := by
  rcases hΦ with ⟨hΦs, hΦd, hΦ0, hΦW, hΦCr⟩
  let Bδ : Set (Em m) := Metric.ball (0 : Em m) (deltaBump m)
  let Ψ : Em m → ℝ → M → M := fun v t x => ch.isotopy v t (Φ t x)
  have hΨ_joint : ContMDiffOn (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (𝓡 m) ∞
      (fun q : Em m × ℝ × M => Ψ q.1 q.2.1 q.2.2) (Bδ ×ˢ univ) := by
    have hsc : ContMDiff (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) 𝓘(ℝ, Em m) ∞
        (fun q : Em m × ℝ × M => timeScale q.2.1 • q.1) := by
      have hsm : ContMDiff 𝓘(ℝ, ℝ × Em m) 𝓘(ℝ, Em m) ∞
          (fun p : ℝ × Em m => p.1 • p.2) := contDiff_smul.contMDiff
      exact hsm.comp
        ((contDiff_timeScale.contMDiff.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
          contMDiff_fst)
    have hph : ContMDiff (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (𝓡 m) ∞
        (fun q : Em m × ℝ × M => Φ q.2.1 q.2.2) :=
      hΦs.comp contMDiff_snd
    exact ch.contMDiffOn_perturb_joint.comp (hsc.prodMk hph).contMDiffOn
      (fun q hq => ⟨by
        simpa [Metric.mem_ball, dist_zero_right] using
          DisjointBallChart.norm_timeScale_lt
            (by simpa [Bδ, Metric.mem_ball, dist_zero_right] using hq.1) q.2.1,
        mem_univ _⟩)
  have hΨ0 : ∀ t x, Ψ 0 t x = Φ t x := fun t x => by
    simp [Ψ, DisjointBallChart.isotopy, ch.perturb_zero]
  -- 1. C^0 tolerance `W` on compact `[0, 1] × M`
  let ΩW : Set (Em m × ℝ × M) :=
    (Bδ ×ˢ (univ : Set (ℝ × M))) ∩ (fun q : Em m × ℝ × M => (q.2.2, Ψ q.1 q.2.1 q.2.2)) ⁻¹' W
  have hΩWo : IsOpen ΩW :=
    (continuousOn_snd.snd.prodMk hΨ_joint.continuousOn).isOpen_inter_preimage
      (Metric.isOpen_ball.prod isOpen_univ) hWo
  obtain ⟨ηW, hηW, hηW_ok⟩ := exists_ball_prod_subset
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod (isCompact_univ : IsCompact (univ : Set M)))
    hΩWo
    (fun tx htx => ⟨⟨Metric.mem_ball_self (deltaBump_pos m), mem_univ _⟩,
      by show (tx.2, Ψ 0 tx.1 tx.2) ∈ W; rw [hΨ0]; exact hΦW tx.1 htx.1 tx.2⟩)
  -- 2. For each `i : Fin s`, source inclusion + C^r tolerance on compact `[0, 1] × e_i(K i)`
  have hchart_gen : ∀ (Ψ' : Em m → ℝ → M → M),
      ContMDiffOn (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (𝓡 m) ∞
        (fun q : Em m × ℝ × M => Ψ' q.1 q.2.1 q.2.2) (Bδ ×ˢ univ) →
      (∀ t x, Ψ' 0 t x = Φ t x) →
      ∀ i : Fin s, ∃ ηi : ℝ, 0 < ηi ∧
        ∀ v : Em m, ‖v‖ < ηi → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K i,
          Ψ' v t x ∈ (chartAt (Em m) (c i)).source ∧
          ∀ k ≤ r,
            ‖iteratedFDeriv ℝ k
                ((chartAt (Em m) (c i)) ∘ Ψ' v t ∘ (chartAt (Em m) (c i)).symm)
                (chartAt (Em m) (c i) x) -
              iteratedFDeriv ℝ k id (chartAt (Em m) (c i) x)‖ < ε := by
    intro Ψ' hΨ'_joint hΨ'0 i
    let e := chartAt (Em m) (c i)
    let Ki_e : Set (Em m) := e '' K i
    have hKie_comp : IsCompact Ki_e :=
      (hK i).1.image_of_continuousOn (e.continuousOn.mono (hK i).2)
    let Ωi : Set ((Em m × ℝ) × Em m) :=
      {q | q.1.1 ∈ Bδ ∧ q.2 ∈ e.target ∧ Ψ' q.1.1 q.1.2 (e.symm q.2) ∈ e.source}
    have hΩio : IsOpen Ωi := by
      let Udom : Set ((Em m × ℝ) × Em m) := (Bδ ×ˢ (univ : Set ℝ)) ×ˢ e.target
      have hUdom : IsOpen Udom :=
        (Metric.isOpen_ball.prod (isOpen_univ : IsOpen (univ : Set ℝ))).prod e.open_target
      have harg_c : ContinuousOn
          (fun q : (Em m × ℝ) × Em m => (q.1.1, q.1.2, e.symm q.2)) Udom := by
        have h1 : ContinuousOn (fun q : (Em m × ℝ) × Em m => q.1.1) Udom :=
          (continuous_fst.comp continuous_fst).continuousOn
        have h2 : ContinuousOn (fun q : (Em m × ℝ) × Em m => q.1.2) Udom :=
          (continuous_snd.comp continuous_fst).continuousOn
        have h3 : ContinuousOn (fun q : (Em m × ℝ) × Em m => e.symm q.2) Udom :=
          e.continuousOn_invFun.comp continuousOn_snd (fun _ hq => hq.2)
        exact h1.prodMk (h2.prodMk h3)
      have hc : ContinuousOn (fun q : (Em m × ℝ) × Em m => Ψ' q.1.1 q.1.2 (e.symm q.2)) Udom :=
        hΨ'_joint.continuousOn.comp harg_c (fun _ hq => ⟨hq.1.1, trivial⟩)
      have hres : IsOpen (Udom ∩ (fun q : (Em m × ℝ) × Em m => Ψ' q.1.1 q.1.2 (e.symm q.2)) ⁻¹'
          e.source) := hc.isOpen_inter_preimage hUdom e.open_source
      have heq : Ωi = Udom ∩ (fun q : (Em m × ℝ) × Em m => Ψ' q.1.1 q.1.2 (e.symm q.2)) ⁻¹'
          e.source := Set.ext (fun _ =>
        ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨h1, trivial⟩, h2⟩, h3⟩,
          fun ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      rwa [heq]
    let Hi : (Em m × ℝ) × Em m → Em m := fun q => e (Ψ' q.1.1 q.1.2 (e.symm q.2))
    have hpr11 : ContMDiff 𝓘(ℝ, (Em m × ℝ) × Em m) 𝓘(ℝ, Em m) ∞
        (fun p : (Em m × ℝ) × Em m => p.1.1) := (contDiff_fst.comp contDiff_fst).contMDiff
    have hpr12 : ContMDiff 𝓘(ℝ, (Em m × ℝ) × Em m) 𝓘(ℝ, ℝ) ∞
        (fun p : (Em m × ℝ) × Em m => p.1.2) := (contDiff_snd.comp contDiff_fst).contMDiff
    have hpr2 : ContMDiff 𝓘(ℝ, (Em m × ℝ) × Em m) 𝓘(ℝ, Em m) ∞
        (fun p : (Em m × ℝ) × Em m => p.2) := contDiff_snd.contMDiff
    have hHi_cd : ContDiffOn ℝ ∞ Hi Ωi := by
      intro q hq
      have hsym_at : ContMDiffAt 𝓘(ℝ, Em m) (𝓡 m) ∞ e.symm q.2 :=
        (contMDiffOn_chart_symm (x := c i)).contMDiffAt (e.open_target.mem_nhds hq.2.1)
      have harg : ContMDiffAt 𝓘(ℝ, (Em m × ℝ) × Em m) (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) ∞
          (fun p : (Em m × ℝ) × Em m => (p.1.1, p.1.2, e.symm p.2)) q :=
        hpr11.contMDiffAt.prodMk
          (hpr12.contMDiffAt.prodMk (hsym_at.comp q hpr2.contMDiffAt))
      have hΨ_at : ContMDiffAt (𝓘(ℝ, Em m).prod (𝓘(ℝ, ℝ).prod (𝓡 m))) (𝓡 m) ∞
          (fun p : Em m × ℝ × M => Ψ' p.1 p.2.1 p.2.2) (q.1.1, q.1.2, e.symm q.2) :=
        hΨ'_joint.contMDiffAt
          ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ _⟩)
      have hψq : ContMDiffAt 𝓘(ℝ, (Em m × ℝ) × Em m) (𝓡 m) ∞
          (fun p : (Em m × ℝ) × Em m => Ψ' p.1.1 p.1.2 (e.symm p.2)) q :=
        hΨ_at.comp q harg
      have he_at : ContMDiffAt (𝓡 m) 𝓘(ℝ, Em m) ∞ e (Ψ' q.1.1 q.1.2 (e.symm q.2)) :=
        (contMDiffOn_chart (x := c i)).contMDiffAt (e.open_source.mem_nhds hq.2.2)
      exact ((he_at.comp q hψq).contDiffAt).contDiffWithinAt
    let Ωi_good : Set (Em m × ℝ × Em m) :=
      {q | ((q.1, q.2.1), q.2.2) ∈ Ωi ∧ ∀ k ∈ Finset.range (r + 1),
        ‖iteratedFDeriv ℝ k (fun z => Hi ((q.1, q.2.1), z)) q.2.2 -
          iteratedFDeriv ℝ k id q.2.2‖ < ε}
    have hΩig_open : IsOpen Ωi_good := by
      let reassoc : Em m × ℝ × Em m → (Em m × ℝ) × Em m := fun q => ((q.1, q.2.1), q.2.2)
      have hrc : Continuous reassoc :=
        (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
      have hbase : IsOpen (reassoc ⁻¹' Ωi) := hΩio.preimage hrc
      have hper_k : ∀ k : ℕ, IsOpen {q ∈ reassoc ⁻¹' Ωi |
          ‖iteratedFDeriv ℝ k (fun z => Hi ((q.1, q.2.1), z)) q.2.2 -
            iteratedFDeriv ℝ k id q.2.2‖ < ε} := by
        intro k
        have hck : ContinuousOn (fun q : Em m × ℝ × Em m =>
            ‖iteratedFDeriv ℝ k (fun z => Hi ((q.1, q.2.1), z)) q.2.2 -
              iteratedFDeriv ℝ k id q.2.2‖) (reassoc ⁻¹' Ωi) :=
          (((continuousOn_partial_iteratedFDeriv hΩio hHi_cd k).comp hrc.continuousOn
            (fun _ h => h)).sub
            ((contDiff_id.iteratedFDeriv_right (m := ∞) le_top).continuous.comp
              continuous_snd.snd).continuousOn).norm
        exact hck.isOpen_inter_preimage hbase
          (isOpen_lt continuous_id (continuous_const (y := ε)))
      have heq : Ωi_good = reassoc ⁻¹' Ωi ∩
          ⋂ k ∈ Finset.range (r + 1), {q ∈ reassoc ⁻¹' Ωi |
            ‖iteratedFDeriv ℝ k (fun z => Hi ((q.1, q.2.1), z)) q.2.2 -
              iteratedFDeriv ℝ k id q.2.2‖ < ε} := by
        ext q
        refine ⟨fun ⟨h1, h2⟩ => ⟨h1, mem_iInter₂.mpr (fun k hk => ⟨h1, h2 k hk⟩)⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun k hk => (mem_iInter₂.mp h2 k hk).2⟩⟩
      rw [heq]
      exact hbase.inter ((Finset.finite_toSet _).isOpen_biInter (fun k _ => hper_k k))
    obtain ⟨ηi, hηi, hηi_ok⟩ := exists_ball_prod_subset
      ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod hKie_comp) hΩig_open
      (by
        rintro ⟨t, z⟩ ⟨ht, x, hxK, rfl⟩
        have hcr := hΦCr i t ht x hxK
        refine ⟨⟨Metric.mem_ball_self (deltaBump_pos m), e.map_source ((hK i).2 hxK), ?_⟩, ?_⟩
        · dsimp only; rw [hΨ'0, e.left_inv ((hK i).2 hxK)]; exact hcr.1
        · intro k hk
          have hfn : (fun w => Hi ((0, t), w)) = e ∘ Φ t ∘ e.symm := by
            funext w; simp [Hi, hΨ'0]
          rw [hfn]
          exact hcr.2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    refine ⟨ηi, hηi, fun v hv t ht x hxK => ?_⟩
    have hg := hηi_ok v hv (t, e x) ⟨ht, x, hxK, rfl⟩
    refine ⟨by have := hg.1.2.2; dsimp only at this; rwa [e.left_inv ((hK i).2 hxK)] at this,
      fun k hkr => hg.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkr))⟩
  choose ηc hηc hηc_prop using hchart_gen Ψ hΨ_joint hΨ0
  have hmin_c : ∃ ηC : ℝ, 0 < ηC ∧ ∀ i : Fin s, ηC ≤ ηc i := by
    by_cases hse : (Finset.univ : Finset (Fin s)).Nonempty
    · exact ⟨Finset.univ.inf' hse ηc,
        (Finset.lt_inf'_iff hse).mpr (fun i _ => hηc i),
        fun i => Finset.inf'_le ηc (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => False.elim (hse ⟨i, Finset.mem_univ i⟩)⟩
  obtain ⟨ηC, hηC, hηCle⟩ := hmin_c
  let η₂ : ℝ := min (deltaBump m) (min ηW ηC)
  have hη₂ : 0 < η₂ := lt_min (deltaBump_pos m) (lt_min hηW hηC)
  refine ⟨η₂, hη₂, min_le_left _ _, fun v hv => ?_⟩
  have hvd : ‖v‖ < deltaBump m := hv.trans_le (min_le_left _ _)
  have hvW : ‖v‖ < ηW := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvC : ‖v‖ < ηC := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hvB : v ∈ Bδ := by rwa [Metric.mem_ball, dist_zero_right]
    have hsc_v : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, Em m) ∞
        (fun tx : ℝ × M => timeScale tx.1 • v) :=
      ((contDiff_timeScale.smul (contDiff_const (c := v))).contMDiff).comp contMDiff_fst
    exact ch.contMDiffOn_perturb_joint.comp_contMDiff (hsc_v.prodMk hΦs)
      (fun tx => ⟨by
        simpa [Bδ, Metric.mem_ball, dist_zero_right] using
          DisjointBallChart.norm_timeScale_lt hvd tx.1,
        mem_univ _⟩)
  · intro t
    exact isSmoothDiffeo_comp
      (ch.isSmoothDiffeo_perturb (DisjointBallChart.norm_timeScale_lt hvd t)) (hΦd t)
  · intro x
    simp [DisjointBallChart.isotopy, timeScale_zero, ch.perturb_zero, hΦ0 x]
  · intro t ht x
    exact (hηW_ok v hvW (t, x) ⟨ht, mem_univ x⟩).2
  · intro i t ht x hxK
    exact hηc_prop i v (hvC.trans_le (hηCle i)) t ht x hxK

end ChartOps

/-! ### Part B7: Global finite induction over a finite cover of `M` -/

theorem exists_transverse_isotopy_of_no_fixed_points
    (m n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Em m) M] [IsManifold (𝓡 m) ∞ M]
    (N : Set M) (hNc : IsCompact N) (hN : IsEmbeddedSmoothSubmanifold m n N)
    (f : M → M) (hf : IsSmoothDiffeo m f) (hfix : ∀ x : M, f x ≠ x)
    (W : Set (M × M)) (hWo : IsOpen W) (hWdiag : ∀ x : M, (x, x) ∈ W)
    (r s : ℕ) (ε : ℝ) (hε : 0 < ε) (c : Fin s → M) (K : Fin s → Set M)
    (hK : ∀ i : Fin s, IsCompact (K i) ∧ K i ⊆ (chartAt (Em m) (c i)).source) :
    ∃ Φ : ℝ → M → M,
      IsCrSmallSmoothIsotopy m W r s ε c K Φ ∧
      IsCompact (Φ 1 '' N) ∧
      IsEmbeddedSmoothSubmanifold m n (Φ 1 '' N) ∧
      AreTransverse m (Φ 1 '' N) (f '' (Φ 1 '' N)) := by
  have hf_cont : Continuous f := by rcases hf with ⟨_, _, _, hfs, _⟩; exact hfs.continuous
  choose ch hch using exists_disjointBallChart (m := m) hf_cont hfix
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (ch p).ψ '' Metric.ball (0 : Em m) 1)
    (fun p : M => by
      have heq : (ch p).ψ '' Metric.ball (0 : Em m) 1 =
          (ch p).U ∩ (ch p).φ ⁻¹' Metric.ball (0 : Em m) 1 := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩
          have hz3 : z ∈ Metric.ball (0 : Em m) 3 :=
            Metric.ball_subset_ball (by norm_num) hz
          exact ⟨(ch p).maps_ψ hz3,
            by change (ch p).φ ((ch p).ψ z) ∈ Metric.ball (0 : Em m) 1; rwa [(ch p).right_inv hz3]⟩
        · rintro ⟨hxU, hx1⟩
          exact ⟨(ch p).φ x, hx1, (ch p).left_inv hxU⟩
      rw [heq]
      exact (ch p).smooth_φ.continuousOn.isOpen_inter_preimage (ch p).isOpen_U Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, hch x⟩)
  -- Base case: identity isotopy
  have hid_iso : IsCrSmallSmoothIsotopy m W r s ε c K (fun _ x => x) := by
    refine ⟨contMDiff_snd, fun _ => isSmoothDiffeo_id m, fun _ => rfl,
      fun _ _ x => hWdiag x, ?_⟩
    intro i _ _ x hxK
    let e := chartAt (Em m) (c i)
    have hxs : x ∈ e.source := (hK i).2 hxK
    refine ⟨hxs, fun k _ => ?_⟩
    have hev : (e ∘ (fun y : M => y) ∘ e.symm) =ᶠ[nhds (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxs)] with z hz
      exact e.right_inv hz
    rw [Filter.EventuallyEq.iteratedFDeriv ℝ hev k |>.self_of_nhds, sub_self, norm_zero]
    exact hε
  -- Finite induction over the list of charts covering `M`
  have hind : ∀ L : List M,
      ∃ Φ : ℝ → M → M,
        IsCrSmallSmoothIsotopy m W r s ε c K Φ ∧
        AreTransverseOn m (Φ 1 '' N) (f '' (Φ 1 '' N)) (⋃ p ∈ L, (ch p).core) := by
    intro L
    induction L with
    | nil =>
      refine ⟨fun _ x => x, hid_iso, fun q hq => by simp at hq⟩
    | cons p ps ih =>
      obtain ⟨Φ, hΦ, htr⟩ := ih
      let S : Set M := Φ 1 '' N
      have hΦ1_diffeo : IsSmoothDiffeo m (Φ 1) := hΦ.2.1 1
      have hΦ1_cont : Continuous (Φ 1) := by
        rcases hΦ1_diffeo with ⟨_, _, _, hs1, _⟩; exact hs1.continuous
      have hSc : IsCompact S := hNc.image hΦ1_cont
      have hS : IsEmbeddedSmoothSubmanifold m n S := diffeo_image_submanifold hN hΦ1_diffeo
      let Cprev : Set M := ⋃ q ∈ ps, (ch q).core
      have hCprev : IsCompact Cprev := by
        classical
        have hc : IsCompact (⋃ q ∈ ps.toFinset, (ch q).core) :=
          ps.toFinset.finite_toSet.isCompact_biUnion (fun q _ => (ch q).isCompact_core)
        simpa only [List.mem_toFinset] using hc
      obtain ⟨η₁, hη₁, hopen_prev⟩ := (ch p).open_transverseOn hSc hS hCprev hf htr
      obtain ⟨η₂, hη₂, _, hpres⟩ := (ch p).preserve_isotopy hWo hK hΦ
      obtain ⟨v, hvlt, hcore_p⟩ := (ch p).exists_sard_param hSc hS hf (lt_min hη₁ hη₂)
      have hv_min : ‖v‖ < min η₁ η₂ := hvlt.trans_le (min_le_left _ _)
      have hv₁ : ‖v‖ < η₁ := hv_min.trans_le (min_le_left _ _)
      have hv₂ : ‖v‖ < η₂ := hv_min.trans_le (min_le_right _ _)
      let Φ' : ℝ → M → M := fun τ x => (ch p).isotopy v τ (Φ τ x)
      have hΦ'1 : Φ' 1 '' N = (ch p).perturb v '' S := by
        have hfn : Φ' 1 = (ch p).perturb v ∘ Φ 1 := by
          funext x; simp [Φ', DisjointBallChart.isotopy, timeScale_one]
        rw [hfn, Set.image_comp]
      refine ⟨Φ', hpres v hv₂, ?_⟩
      rw [hΦ'1]
      intro q hq hqint
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left] at hq
      rcases hq with hqp | hqps
      · exact hcore_p q hqp hqint
      · exact hopen_prev v hv₁ q hqps hqint
  obtain ⟨Φ, hΦ, htr⟩ := hind t.toList
  have hΦ1_diffeo : IsSmoothDiffeo m (Φ 1) := hΦ.2.1 1
  have hΦ1_cont : Continuous (Φ 1) := by
    rcases hΦ1_diffeo with ⟨_, _, _, hs1, _⟩; exact hs1.continuous
  refine ⟨Φ, hΦ, hNc.image hΦ1_cont, diffeo_image_submanifold hN hΦ1_diffeo, ?_⟩
  intro q hqint
  have hqcov : q ∈ ⋃ p ∈ t.toList, (ch p).core := by
    rcases mem_iUnion₂.mp (ht (mem_univ q)) with ⟨p, hpt, z, hz, rfl⟩
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_toList.mpr hpt, z, Metric.ball_subset_closedBall hz, rfl⟩
  exact htr q hqcov hqint

end OMA.Proof_mo_291360

theorem OMA.solution : type_of% @OMA.S_mo_291360.main := by
  intro m n M _ _ _ _ _ N hNc hN f hf hper W hWo hWd r s ε hε c K hK
  exact OMA.Proof_mo_291360.exists_transverse_isotopy_of_no_fixed_points
    m n M N hNc hN f hf (hper 1 le_rfl) W hWo hWd r s ε hε c K hK
