import OMAReductions.R_mo_265431_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H4_R1_H3_R1_H2

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal Pointwise

private lemma rotateAbout_self (c : ℂ) (θ : ℝ) : rotateAbout c θ c = c := by
  simp [rotateAbout]

private lemma rotateAbout_neg_rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout c (-θ) (rotateAbout c θ z) = z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul, add_sub_cancel]

private lemma rotateAbout_add (c : ℂ) (θ₁ θ₂ : ℝ) (z : ℂ) :
    rotateAbout c θ₁ (rotateAbout c θ₂ z) = rotateAbout c (θ₁ + θ₂) z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h : ((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I = (θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]

private lemma rotateAbout_isometry (c : ℂ) (θ : ℝ) : Isometry (rotateAbout c θ) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  simp only [rotateAbout]
  have hsub : c + Complex.exp ((θ : ℂ) * Complex.I) * (x - c) -
      (c + Complex.exp ((θ : ℂ) * Complex.I) * (y - c)) =
      Complex.exp ((θ : ℂ) * Complex.I) * (x - y) := by ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def rotateAboutHomeomorph (c : ℂ) (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotateAbout c θ
  invFun := rotateAbout c (-θ)
  left_inv z := rotateAbout_neg_rotateAbout c θ z
  right_inv z := by
    have h := rotateAbout_neg_rotateAbout c (-θ) z
    simpa only [neg_neg] using h
  continuous_toFun := by unfold rotateAbout; fun_prop
  continuous_invFun := by unfold rotateAbout; fun_prop

private lemma rotateAbout_convex (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ (rotateAbout c θ '' S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  refine ⟨a • x₀ + b • y₀, hS hx₀ hy₀ ha hb hab, ?_⟩
  simp only [rotateAbout, Complex.real_smul]
  have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  linear_combination (c - Complex.exp ((θ : ℂ) * Complex.I) * c) * h1.symm

private lemma rotateAbout_compact (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (rotateAbout c θ '' S) :=
  hS.image (rotateAboutHomeomorph c θ).continuous

private lemma rotateAbout_mem_interior (c : ℂ) (θ : ℝ) {S : Set ℂ} (hc : c ∈ interior S) :
    c ∈ interior (rotateAbout c θ '' S) := by
  have hEq : rotateAbout c θ '' S = (rotateAboutHomeomorph c θ) '' S := rfl
  rw [hEq, ← (rotateAboutHomeomorph c θ).image_interior]
  exact ⟨c, hc, rotateAbout_self c θ⟩

private lemma centroid_eq_average {S : Set ℂ} :
    centroid S = ⨍ z, z ∂(volume.restrict S) := by
  simp only [centroid, MeasureTheory.average, Measure.restrict_apply_univ]
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_inv]

private lemma centroid_mem_interior {S : Set ℂ} (hK : IsCompact S) (hC : Convex ℝ S)
    (hI : (interior S).Nonempty) : centroid S ∈ interior S := by
  obtain ⟨x₀, hx₀⟩ := hI
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hcb_sub_int : Metric.closedBall x₀ (ε / 2) ⊆ interior S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcb_sub_S : Metric.closedBall x₀ (ε / 2) ⊆ S := hcb_sub_int.trans interior_subset
  let μ : Measure ℂ := volume.restrict S
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  have hμt_ne : μ (Metric.closedBall x₀ (ε / 2)) ≠ 0 := by
    have hpos : 0 < volume (Metric.ball x₀ (ε / 2)) :=
      Metric.measure_ball_pos volume x₀ (by linarith)
    have hle : volume (Metric.ball x₀ (ε / 2)) ≤ μ (Metric.closedBall x₀ (ε / 2)) := by
      rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_sub_S]
      exact measure_mono Metric.ball_subset_closedBall
    exact ne_of_gt (lt_of_lt_of_le hpos hle)
  have hfs : ∀ᵐ z ∂μ, z ∈ S := ae_restrict_mem hK.isClosed.measurableSet
  have hfi : Integrable (fun z : ℂ => z) μ :=
    continuous_id.continuousOn.integrableOn_compact hK
  have ht_mem : (⨍ z in Metric.closedBall x₀ (ε / 2), z ∂μ) ∈ interior S := by
    apply hcb_sub_int
    have : NeZero (μ.restrict (Metric.closedBall x₀ (ε / 2))) :=
      ⟨by simpa [Measure.restrict_eq_zero] using hμt_ne⟩
    exact Convex.average_mem (μ := μ.restrict (Metric.closedBall x₀ (ε / 2)))
      (convex_closedBall x₀ (ε / 2)) Metric.isClosed_closedBall
      (ae_restrict_mem measurableSet_closedBall) hfi.restrict
  rw [centroid_eq_average]
  exact Convex.average_mem_interior_of_set hC hμt_ne hfs hfi ht_mem

private lemma region_invariants {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n) ∧ Convex ℝ (region R θ n) ∧
      (interior (region R θ n)).Nonempty := by
  intro n
  induction n with
  | zero => exact ⟨hK, hC, hI⟩
  | succ n ih =>
    obtain ⟨hKn, hCn, hIn⟩ := ih
    have hvol_pos : 0 < volume (region R θ n) := by
      obtain ⟨x, hx⟩ := hIn
      exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
        (measure_mono interior_subset)
    have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
    have hstep : region R θ (n + 1) =
        region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
      simp [region, hvol_pos, hvol_lt]
    rw [hstep]
    refine ⟨hKn.inter_right (rotateAbout_compact _ _ hKn).isClosed,
      hCn.inter (rotateAbout_convex _ _ hCn), ?_⟩
    have hc : centroid (region R θ n) ∈ interior (region R θ n) :=
      centroid_mem_interior hKn hCn hIn
    rw [interior_inter]
    exact ⟨centroid (region R θ n), hc, rotateAbout_mem_interior _ _ hc⟩

private lemma region_succ_eq {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (n : ℕ) :
    region R θ (n + 1) =
      region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
  obtain ⟨hKn, _, hIn⟩ := region_invariants hK hC hI θ n
  have hvol_pos : 0 < volume (region R θ n) := by
    obtain ⟨x, hx⟩ := hIn
    exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
      (measure_mono interior_subset)
  have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
  simp [region, hvol_pos, hvol_lt]

private noncomputable def mulUnitEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := star u * z
  map_add' x y := mul_add u x y
  map_smul' r x := by simp [Complex.real_smul]; ring
  left_inv z := by
    change star u * (u * z) = z
    have h : star u * u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    rw [← mul_assoc, h, one_mul]
  right_inv z := by
    change u * (star u * z) = z
    have h : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    rw [← mul_assoc, h, one_mul]
  norm_map' z := by simp [hu]

private lemma volume_mul_unit (u : ℂ) (hu : ‖u‖ = 1) (S : Set ℂ) :
    volume ((fun z => u * z) '' S) = volume S := by
  have hEq : (fun z => u * z) '' S = (mulUnitEquiv u hu).symm ⁻¹' S := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      show (mulUnitEquiv u hu).symm (mulUnitEquiv u hu w) ∈ S
      rwa [(mulUnitEquiv u hu).symm_apply_apply]
    · intro hz; exact ⟨(mulUnitEquiv u hu).symm z, hz, (mulUnitEquiv u hu).apply_symm_apply z⟩
  rw [hEq, (mulUnitEquiv u hu).symm.measurePreserving.measure_preimage_emb
    (mulUnitEquiv u hu).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]

private lemma integral_mul_unit (u : ℂ) (hu : ‖u‖ = 1) {S : Set ℂ} (_hS : MeasurableSet S) :
    ∫ z in (fun z => u * z) '' S, z ∂volume = u * ∫ z in S, z ∂volume := by
  have hmp := (mulUnitEquiv u hu).measurePreserving
  have hemb := (mulUnitEquiv u hu).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  change ∫ z in (mulUnitEquiv u hu) '' S, z ∂volume = u * ∫ z in S, z ∂volume
  rw [hmp.setIntegral_image_emb hemb (fun z : ℂ => z) S]
  simpa [mulUnitEquiv] using integral_const_mul u (fun z : ℂ => z) (μ := volume.restrict S)

private lemma centroid_mul_unit (u : ℂ) (hu : ‖u‖ = 1) {S : Set ℂ} (hS : MeasurableSet S) :
    centroid ((fun z => u * z) '' S) = u * centroid S := by
  simp only [centroid, volume_mul_unit u hu S, integral_mul_unit u hu hS, Complex.real_smul]
  ring

private lemma volume_smul_pos {r : ℝ} (hr : 0 < r) (S : Set ℂ) :
    volume ((fun z : ℂ => r • z) '' S) = ENNReal.ofReal (r ^ 2) * volume S := by
  have hEq : (fun z : ℂ => r • z) '' S = r • S := rfl
  rw [hEq, Measure.addHaar_smul_of_nonneg volume (le_of_lt hr) S, Complex.finrank_real_complex]

private lemma norm_exp_I_sub_le (θ α : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ ≤ |θ - α| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let t : ℝ := θ - α
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rwa [show 2 * (t / 2) = t by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (t / 2) ^ 2 * hsc
  have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    have h2 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
      rw [hsq]; simp [mul_pow, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * |Real.sin (t / 2)|)).mp h2
  rw [hle]
  have habs := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

private lemma regular_gon_inradius {K : Set ℂ} (hK : IsCompact K) (hC : Convex ℝ K)
    (h0 : (0 : ℂ) ∈ K) {m : ℕ} (hm : 2 ≤ m)
    (hinv : ∀ z ∈ K, rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ m) z ∈ K) :
    let R := sSup (norm '' K)
    Metric.closedBall (0 : ℂ) (R * Real.cos (Real.pi / (2 : ℝ) ^ m)) ⊆ K ∧
      K ⊆ Metric.closedBall (0 : ℂ) R := by
  intro R
  have hK_ne : K.Nonempty := ⟨0, h0⟩
  have hnorm_cpt : IsCompact (norm '' K) := hK.image continuous_norm
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hnorm_cpt.sSup_mem (hK_ne.image _)
  have hR_eq : R = ‖z₀‖ := hz₀_eq.symm
  have houter : K ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_csSup hnorm_cpt.bddAbove ⟨z, hz, rfl⟩
  refine ⟨?_, houter⟩
  let φ : ℝ := 2 * Real.pi / (2 : ℝ) ^ m
  have h2m_ge : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : (4 : ℕ) ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast h
  have hφ_pos : 0 < φ := by positivity
  have hφ_le : φ ≤ Real.pi / 2 := by
    dsimp [φ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hinv_nat : ∀ (n : ℕ) (z : ℂ), z ∈ K → rotateAbout 0 ((n : ℝ) * φ) z ∈ K := by
    intro n
    induction n with
    | zero => intro z hz; simpa [rotateAbout] using hz
    | succ n ih =>
      intro z hz
      have h1 : rotateAbout 0 (((n + 1 : ℕ) : ℝ) * φ) z =
          rotateAbout 0 φ (rotateAbout 0 ((n : ℝ) * φ) z) := by
        rw [rotateAbout_add]; congr 1; push_cast; ring
      rw [h1]
      exact hinv _ (ih z hz)
  have hinv_int : ∀ (k : ℤ) (z : ℂ), z ∈ K → rotateAbout 0 ((k : ℝ) * φ) z ∈ K := by
    intro k z hz
    let N : ℕ := 2 ^ m
    have hN_pos : 0 < (N : ℤ) := by positivity
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_eq : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hN_pos))
    have hdiv : k = (k / (N : ℤ)) * (N : ℤ) + (r : ℤ) := by
      rw [hr_eq, mul_comm]; exact (Int.mul_ediv_add_emod k (N : ℤ)).symm
    have hrot_eq : rotateAbout 0 ((k : ℝ) * φ) z = rotateAbout 0 ((r : ℝ) * φ) z := by
      simp only [rotateAbout, zero_add, sub_zero]
      congr 1
      have h1 : (((k : ℝ) * φ : ℝ) : ℂ) * Complex.I =
          (((r : ℝ) * φ : ℝ) : ℂ) * Complex.I + ((k / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkR : (k : ℝ) = ((k / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        have hNφ : (N : ℝ) * φ = 2 * Real.pi := by
          dsimp [N, φ]; push_cast; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
        have hmulR : (k : ℝ) * φ = (r : ℝ) * φ + ((k / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hkR]; linear_combination ((k / (N : ℤ) : ℤ) : ℝ) * hNφ
        push_cast [hmulR]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrot_eq]
    exact hinv_nat r z hz
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  by_cases hw0 : w = 0
  · rwa [hw0]
  · have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcos_pos : 0 < Real.cos (Real.pi / (2 : ℝ) ^ m) :=
      Real.cos_pos_of_mem_Ioo ⟨by
          have h1 : Real.pi / (2 : ℝ) ^ m = φ / 2 := by dsimp [φ]; ring
          linarith [hφ_pos, hφ_le, Real.pi_pos],
        by have h1 : Real.pi / (2 : ℝ) ^ m = φ / 2 := by dsimp [φ]; ring
           linarith [hφ_le, Real.pi_pos]⟩
    have hR_pos : 0 < R := by
      by_contra hle
      have h1 : R * Real.cos (Real.pi / (2 : ℝ) ^ m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hcos_pos)
      linarith
    have hz₀_ne : z₀ ≠ 0 := by rw [← norm_pos_iff, ← hR_eq]; exact hR_pos
    let γ : ℝ := Complex.arg (w / z₀)
    let k : ℤ := ⌊γ / φ⌋
    let β : ℝ := γ - (k : ℝ) * φ
    have hβ_nonneg : 0 ≤ β := by
      dsimp [β, k]; have := (le_div_iff₀ hφ_pos).mp (Int.floor_le (γ / φ)); linarith
    have hβ_lt : β < φ := by
      dsimp [β, k]; have := (div_lt_iff₀ hφ_pos).mp (Int.lt_floor_add_one (γ / φ)); linarith
    let v₁ : ℂ := rotateAbout 0 ((k : ℝ) * φ) z₀
    let v₂ : ℂ := rotateAbout 0 (((k + 1 : ℤ) : ℝ) * φ) z₀
    have hv₁ : v₁ ∈ K := hinv_int k z₀ hz₀_mem
    have hv₂ : v₂ ∈ K := hinv_int (k + 1) z₀ hz₀_mem
    have hs1 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ_nonneg (by linarith)
    have hs2 : 0 < Real.sin (φ - β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hden_pos : 0 < Real.sin β + Real.sin (φ - β) := by linarith
    let t : ℝ := Real.sin β / (Real.sin β + Real.sin (φ - β))
    have ht0 : 0 ≤ t := div_nonneg hs1 (le_of_lt hden_pos)
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    let p : ℂ := (1 - t) • v₁ + t • v₂
    have hp_mem : p ∈ K := hC hv₁ hv₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    let c_ratio : ℝ := Real.sin φ / (Real.sin β + Real.sin (φ - β))
    have hcos_half : Real.cos (φ / 2) ≤ c_ratio := by
      dsimp [c_ratio]
      rw [le_div_iff₀ hden_pos]
      have hsum : Real.sin β + Real.sin (φ - β) = 2 * Real.sin (φ / 2) * Real.cos (β - φ / 2) := by
        have := Real.sin_add_sin β (φ - β)
        rw [show (β + (φ - β)) / 2 = φ / 2 by ring,
          show (β - (φ - β)) / 2 = β - φ / 2 by ring] at this
        exact this
      have hsinφ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at this
      rw [hsum, hsinφ]
      have hsin_hpos : 0 < Real.sin (φ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_hpos : 0 < Real.cos (φ / 2) := by
        rw [show φ / 2 = Real.pi / (2 : ℝ) ^ m by dsimp [φ]; ring]; exact hcos_pos
      have hcos_le1 : Real.cos (β - φ / 2) ≤ 1 := Real.cos_le_one _
      have hprod_le : 2 * Real.sin (φ / 2) * Real.cos (β - φ / 2) ≤ 2 * Real.sin (φ / 2) := by
        nlinarith
      nlinarith
    have hφ2_eq : φ / 2 = Real.pi / (2 : ℝ) ^ m := by dsimp [φ]; ring
    have hc_pos : 0 < c_ratio := lt_of_lt_of_le (by rw [← hφ2_eq] at hcos_pos; exact hcos_pos) hcos_half
    have hp_eq : p = (c_ratio * R / ‖w‖) • w := by
      have hpolar : Complex.exp ((γ : ℂ) * Complex.I) * z₀ = (R / ‖w‖ : ℂ) * w := by
        have h := Complex.norm_mul_exp_arg_mul_I (w / z₀)
        have hnorm_div : ‖w / z₀‖ = ‖w‖ / R := by rw [norm_div, hR_eq]
        rw [hnorm_div] at h
        have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
        have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm_pos)
        dsimp [γ]
        have h1 : ((‖w‖ / R : ℝ) : ℂ) * Complex.exp ((Complex.arg (w / z₀) : ℂ) * Complex.I) = w / z₀ := h
        push_cast at h1
        have h2 := congr_arg (fun x : ℂ => (R : ℂ) / (‖w‖ : ℂ) * x * z₀) h1
        field_simp [hR_ne, hw_ne, hz₀_ne] at h2 ⊢
        linear_combination h2
      have hv_comb : (1 - t : ℂ) + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
          (c_ratio : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, Complex.exp_mul_I, Complex.cos_ofReal_re,
            Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Complex.mul_im, zero_add, zero_mul, sub_zero]
          dsimp [t, c_ratio]
          have hadd := Real.sin_add (φ - β) β
          rw [show φ - β + β = φ by ring] at hadd
          have hcos_sub := Real.cos_sub φ β
          have hsin_sub := Real.sin_sub φ β
          have hsc := Real.sin_sq_add_cos_sq β
          field_simp [ne_of_gt hden_pos]
          nlinarith
        · simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
            Complex.mul_im, Complex.ofReal_re, Complex.exp_mul_I, Complex.cos_ofReal_re,
            Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Complex.cos_ofReal_im, Complex.mul_re, zero_add,
            zero_mul, sub_zero]
          dsimp [t, c_ratio]
          field_simp [ne_of_gt hden_pos]
      have hv₁_eq : v₁ = Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) * z₀ := by
        dsimp [v₁, rotateAbout]; ring
      have hv₂_eq : v₂ = Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((φ : ℂ) * Complex.I) * z₀ := by
        simp only [v₂, rotateAbout, zero_add, sub_zero]
        rw [← Complex.exp_add]; congr 2; push_cast; ring
      dsimp [p]
      rw [hv₁_eq, hv₂_eq]
      have hfactor : ((1 - t : ℝ) : ℂ) * (Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) * z₀) +
          (t : ℂ) * (Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ : ℂ) * Complex.I) * z₀) =
          (((1 - t : ℂ) + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀ := by
        push_cast; ring
      rw [hfactor, hv_comb]
      have hexp_sum : Complex.exp ((β : ℂ) * Complex.I) *
          Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((γ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [β]; push_cast; ring
      calc ((c_ratio : ℂ) * Complex.exp ((β : ℂ) * Complex.I) *
            Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀
          = (c_ratio : ℂ) * ((Complex.exp ((β : ℂ) * Complex.I) *
              Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀) := by ring
        _ = (c_ratio : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) * z₀) := by rw [hexp_sum]
        _ = (c_ratio : ℂ) * ((R / ‖w‖ : ℂ) * w) := by rw [hpolar]
        _ = ((c_ratio * R / ‖w‖ : ℝ) : ℂ) * w := by push_cast; ring
    let lam : ℝ := c_ratio * R / ‖w‖
    have hlam_ge1 : 1 ≤ lam := by
      dsimp [lam]
      rw [one_le_div hwnorm_pos]
      calc ‖w‖ ≤ R * Real.cos (Real.pi / (2 : ℝ) ^ m) := hw
        _ = R * Real.cos (φ / 2) := by rw [hφ2_eq]
        _ ≤ R * c_ratio := mul_le_mul_of_nonneg_left hcos_half (le_of_lt hR_pos)
        _ = c_ratio * R := mul_comm _ _
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge1
    have hw_combo : (1 - lam⁻¹) • (0 : ℂ) + lam⁻¹ • p = w := by
      rw [smul_zero, zero_add, hp_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_smul]
    rw [← hw_combo]
    exact hC h0 hp_mem (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam_ge1))
      (inv_nonneg.mpr (le_of_lt hlam_pos)) (by ring)

private def Close (η : ℝ) (A B : Set ℂ) : Prop :=
  (∀ z ∈ B, (1 - η) • z ∈ A) ∧ (∀ z ∈ A, (1 - η) • z ∈ B)

private lemma close_mono {η₁ η₂ : ℝ} (h12 : η₁ ≤ η₂) (hη₂ : η₂ ≤ 1)
    {A B : Set ℂ} (hA : Convex ℝ A) (hB : Convex ℝ B) (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B)
    (h : Close η₁ A B) : Close η₂ A B := by
  have h01 : 0 ≤ 1 - η₂ := sub_nonneg.mpr hη₂
  have hscale : ∀ {S : Set ℂ}, Convex ℝ S → (0 : ℂ) ∈ S → ∀ z : ℂ,
      (1 - η₁) • z ∈ S → (1 - η₂) • z ∈ S := by
    intro S hS h0S z hz
    by_cases hη₂1 : η₂ = 1
    · simpa [hη₂1] using h0S
    · have h1pos : 0 < 1 - η₁ := by linarith [lt_of_le_of_ne hη₂ hη₂1]
      let t : ℝ := (1 - η₂) / (1 - η₁)
      have ht0 : 0 ≤ t := div_nonneg h01 (le_of_lt h1pos)
      have ht1 : t ≤ 1 := (div_le_one h1pos).mpr (by linarith)
      have hcomb := hS h0S hz (a := 1 - t) (b := t) (sub_nonneg.mpr ht1) ht0 (by ring)
      rw [smul_zero, zero_add, smul_smul] at hcomb
      have heq : t * (1 - η₁) = 1 - η₂ := div_mul_cancel₀ _ (ne_of_gt h1pos)
      rwa [heq] at hcomb
  exact ⟨fun z hz => hscale hA h0A z (h.1 z hz), fun z hz => hscale hB h0B z (h.2 z hz)⟩

private lemma close_inter {η₁ η₂ : ℝ} (hη₁ : η₁ ≤ 1) (hη₂ : η₂ ≤ 1)
    {A₁ A₂ B₁ B₂ : Set ℂ} (hA₁ : Convex ℝ A₁) (hA₂ : Convex ℝ A₂)
    (hB₁ : Convex ℝ B₁) (hB₂ : Convex ℝ B₂)
    (h0A₁ : (0 : ℂ) ∈ A₁) (h0A₂ : (0 : ℂ) ∈ A₂) (h0B₁ : (0 : ℂ) ∈ B₁) (h0B₂ : (0 : ℂ) ∈ B₂)
    (h1 : Close η₁ A₁ B₁) (h2 : Close η₂ A₂ B₂) :
    Close (max η₁ η₂) (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  have h1' := close_mono (le_max_left η₁ η₂) (max_le hη₁ hη₂) hA₁ hB₁ h0A₁ h0B₁ h1
  have h2' := close_mono (le_max_right η₁ η₂) (max_le hη₁ hη₂) hA₂ hB₂ h0A₂ h0B₂ h2
  exact ⟨fun z hz => ⟨h1'.1 z hz.1, h2'.1 z hz.2⟩, fun z hz => ⟨h1'.2 z hz.1, h2'.2 z hz.2⟩⟩

private lemma centroid_norm_of_close {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    {A B : Set ℂ} (hKA : IsCompact A) (hCA : Convex ℝ A) (hKB : IsCompact B) (hCB : Convex ℝ B)
    (hB_in : Metric.closedBall (0 : ℂ) 1 ⊆ B) (hB_out : B ⊆ Metric.closedBall (0 : ℂ) 12)
    (hcentB : centroid B = 0) (hcl : Close η A B) :
    ‖centroid A‖ ≤ 21000 * η := by
  have h0B : (0 : ℂ) ∈ B := hB_in (Metric.mem_closedBall_self (by norm_num))
  have hA_in : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : (1 - η)⁻¹ • z ∈ B := hB_in <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have := hcl.1 _ h1
    rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
  have h0A : (0 : ℂ) ∈ A := hA_in (Metric.mem_closedBall_self (by norm_num))
  have hA_out : A ⊆ Metric.closedBall (0 : ℂ) 16 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB_out (hcl.2 z hz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith
  have hB_vol_pos : 0 < volume B :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 one_pos)
      (measure_mono (Metric.ball_subset_closedBall.trans hB_in))
  have hintB0 : ∫ z in B, z ∂volume = 0 := by
    have hv : (volume B).toReal ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos (ne_of_gt hB_vol_pos) (ne_of_lt hKB.measure_lt_top))
    have := hcentB; unfold centroid at this
    exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero hv)
  have hvol_sdiff : ∀ {S T : Set ℂ} {R : ℝ}, 0 < R → IsCompact S → Convex ℝ S → (0 : ℂ) ∈ S →
      S ⊆ Metric.closedBall (0 : ℂ) R → (∀ z ∈ S, (1 - η) • z ∈ T) →
      (volume (S \ T)).toReal ≤ 2 * η * R ^ 2 * Real.pi := by
    intro S T R hR hKS hCS h0S hS_out hsub
    have hsub_S : (fun z : ℂ => (1 - η) • z) '' S ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      have := hCS h0S hz (a := η) (b := 1 - η) hη0 (by linarith) (by ring)
      simpa using this
    have hsub_T : (fun z : ℂ => (1 - η) • z) '' S ⊆ T := by
      rintro _ ⟨z, hz, rfl⟩; exact hsub z hz
    have hdiff_sub : S \ T ⊆ S \ ((fun z : ℂ => (1 - η) • z) '' S) :=
      Set.diff_subset_diff_right hsub_T
    have hmeas_smul : MeasurableSet ((fun z : ℂ => (1 - η) • z) '' S) :=
      (hKS.image (continuous_const_smul (1 - η))).isClosed.measurableSet
    have hvol_diff : volume (S \ T) ≤ volume S - volume ((fun z : ℂ => (1 - η) • z) '' S) := by
      calc volume (S \ T) ≤ volume (S \ ((fun z : ℂ => (1 - η) • z) '' S)) := measure_mono hdiff_sub
        _ = volume S - volume ((fun z : ℂ => (1 - η) • z) '' S) :=
          measure_diff hsub_S hmeas_smul.nullMeasurableSet
            (ne_of_lt (lt_of_le_of_lt (measure_mono hsub_S) hKS.measure_lt_top))
    rw [volume_smul_pos (by linarith : 0 < 1 - η) S] at hvol_diff
    have htr := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt tsub_le_self hKS.measure_lt_top)) hvol_diff
    rw [ENNReal.toReal_sub_of_le (by
      calc ENNReal.ofReal ((1 - η) ^ 2) * volume S ≤ 1 * volume S := by
            gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = volume S := one_mul _) (ne_of_lt hKS.measure_lt_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at htr
    have hvol_S_le : (volume S).toReal ≤ R ^ 2 * Real.pi := by
      have hm := ENNReal.toReal_mono (ne_of_lt ((isCompact_closedBall (0 : ℂ) R).measure_lt_top (μ := volume)))
        (measure_mono hS_out)
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (le_of_lt hR), ENNReal.coe_toReal, NNReal.coe_real_pi] at hm
      exact hm
    have h1 : (volume S).toReal - (1 - η) ^ 2 * (volume S).toReal =
        (2 * η - η ^ 2) * (volume S).toReal := by ring
    rw [h1] at htr
    nlinarith [sq_nonneg η, ENNReal.toReal_nonneg (a := volume S)]
  have hAB : (volume (A \ B)).toReal ≤ 2 * η * 16 ^ 2 * Real.pi :=
    hvol_sdiff (by norm_num) hKA hCA h0A hA_out hcl.2
  have hBA : (volume (B \ A)).toReal ≤ 2 * η * 12 ^ 2 * Real.pi :=
    hvol_sdiff (by norm_num) hKB hCB h0B hB_out hcl.1
  have hsplitA : ∫ z in A, z ∂volume = (∫ z in A ∩ B, z ∂volume) + (∫ z in A \ B, z ∂volume) := by
    have hU : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
    conv_lhs => rw [hU]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hKA.isClosed.measurableSet.diff hKB.isClosed.measurableSet)
      ((continuous_id.continuousOn.integrableOn_compact hKA).mono_set Set.inter_subset_left)
      ((continuous_id.continuousOn.integrableOn_compact hKA).mono_set Set.sdiff_subset)
  have hsplitB : ∫ z in B, z ∂volume = (∫ z in A ∩ B, z ∂volume) + (∫ z in B \ A, z ∂volume) := by
    have hU : B = (A ∩ B) ∪ (B \ A) := by
      rw [Set.inter_comm]; exact (Set.inter_union_sdiff B A).symm
    conv_lhs => rw [hU]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
      (hKB.isClosed.measurableSet.diff hKA.isClosed.measurableSet)
      ((continuous_id.continuousOn.integrableOn_compact hKB).mono_set Set.inter_subset_right)
      ((continuous_id.continuousOn.integrableOn_compact hKB).mono_set Set.sdiff_subset)
  have hintA_eq : ∫ z in A, z ∂volume = (∫ z in A \ B, z ∂volume) - (∫ z in B \ A, z ∂volume) := by
    rw [hintB0] at hsplitB
    rw [hsplitA]
    linear_combination -hsplitB
  have hnorm_AB : ‖∫ z in A \ B, z ∂volume‖ ≤ 16 * (volume (A \ B)).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := A \ B)
      (f := fun z : ℂ => z) (C := 16)
      (lt_of_le_of_lt (measure_mono Set.diff_subset) hKA.measure_lt_top)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hA_out hz.1)
    simpa [Measure.real, mul_comm] using h1
  have hnorm_BA : ‖∫ z in B \ A, z ∂volume‖ ≤ 12 * (volume (B \ A)).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B \ A)
      (f := fun z : ℂ => z) (C := 12)
      (lt_of_le_of_lt (measure_mono Set.diff_subset) hKB.measure_lt_top)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hB_out hz.1)
    simpa [Measure.real, mul_comm] using h1
  have hnorm_intA : ‖∫ z in A, z ∂volume‖ ≤ 11648 * Real.pi * η := by
    rw [hintA_eq]
    calc ‖(∫ z in A \ B, z ∂volume) - (∫ z in B \ A, z ∂volume)‖
        ≤ ‖∫ z in A \ B, z ∂volume‖ + ‖∫ z in B \ A, z ∂volume‖ := norm_sub_le _ _
      _ ≤ 16 * (volume (A \ B)).toReal + 12 * (volume (B \ A)).toReal := add_le_add hnorm_AB hnorm_BA
      _ ≤ 16 * (2 * η * 16 ^ 2 * Real.pi) + 12 * (2 * η * 12 ^ 2 * Real.pi) := by linarith
      _ = 11648 * Real.pi * η := by ring
  have hvolA_ge : (9 / 16 : ℝ) * Real.pi ≤ (volume A).toReal := by
    have hm := ENNReal.toReal_mono (ne_of_lt (hKA.measure_lt_top (μ := volume))) (measure_mono (μ := volume) hA_in)
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi] at hm
    norm_num at hm
    linarith
  have hvolA_pos : 0 < (volume A).toReal := lt_of_lt_of_le (by positivity) hvolA_ge
  unfold centroid
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvolA_pos)),
    inv_mul_le_iff₀ hvolA_pos]
  nlinarith [Real.pi_pos]

private lemma close_rotate_step {η δ : ℝ} (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hsmall : 100000 * (η + δ) ≤ 1 / 4)
    {A B : Set ℂ} (hKA : IsCompact A) (hCA : Convex ℝ A) (hKB : IsCompact B) (hCB : Convex ℝ B)
    (hB_in : Metric.closedBall (0 : ℂ) 1 ⊆ B) (hB_out : B ⊆ Metric.closedBall (0 : ℂ) 12)
    (hcentB : centroid B = 0) (hcl : Close η A B) {θ α : ℝ} (hθα : |θ - α| ≤ δ) :
    Close (100000 * (η + δ))
      (A ∩ rotateAbout (centroid A) θ '' A)
      (B ∩ rotateAbout 0 α '' B) := by
  have hη : η ≤ 1 / 4 := by linarith
  have hcA_norm : ‖centroid A‖ ≤ 21000 * η :=
    centroid_norm_of_close hη0 hη hKA hCA hKB hCB hB_in hB_out hcentB hcl
  have hcA_le : ‖centroid A‖ ≤ 1 / 4 := by linarith
  have hA_in : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : (1 - η)⁻¹ • z ∈ B := hB_in <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have := hcl.1 _ h1
    rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
  have hA_out : A ⊆ Metric.closedBall (0 : ℂ) 16 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB_out (hcl.2 z hz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith
  let A' := rotateAbout (centroid A) θ '' A
  let B' := rotateAbout 0 α '' B
  have hA'_in : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ A' := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨rotateAbout (centroid A) (-θ) z, hA_in ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hd := (rotateAbout_isometry (centroid A) (-θ)).dist_eq z (centroid A)
      rw [rotateAbout_self, dist_eq_norm, dist_eq_norm] at hd
      calc ‖rotateAbout (centroid A) (-θ) z‖
          ≤ ‖rotateAbout (centroid A) (-θ) z - centroid A‖ + ‖centroid A‖ := norm_le_norm_sub_add _ _
        _ = ‖z - centroid A‖ + ‖centroid A‖ := by rw [hd]
        _ ≤ (‖z‖ + ‖centroid A‖) + ‖centroid A‖ := by linarith [norm_sub_le z (centroid A)]
        _ ≤ 1 / 2 + 2 * ‖centroid A‖ := by linarith
        _ ≤ 3 / 4 := by linarith
    · have h := rotateAbout_neg_rotateAbout (centroid A) (-θ) z
      simpa only [neg_neg] using h
  have hB'_in : Metric.closedBall (0 : ℂ) 1 ⊆ B' := by
    intro z hz
    refine ⟨rotateAbout 0 (-α) z, hB_in ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      have hd := (rotateAbout_isometry 0 (-α)).dist_eq z 0
      rw [rotateAbout_self] at hd
      exact hd.trans_le hz
    · have h := rotateAbout_neg_rotateAbout 0 (-α) z
      simpa only [neg_neg] using h
  let E : ℝ := 42000 * η + 16 * δ
  have hE0 : 0 ≤ E := by dsimp [E]; linarith
  have h2E_lt : 2 * E ≤ 1 / 2 := by dsimp [E]; linarith
  have hη'_eq : η + 2 * E ≤ 100000 * (η + δ) := by dsimp [E]; linarith
  have hcl' : Close (η + 2 * E) A' B' := by
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ ≤ 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_out hz
      let u : ℂ := rotateAbout (centroid A) θ ((1 - η) • z)
      have hu_mem : u ∈ A' := ⟨(1 - η) • z, hcl.1 z hz, rfl⟩
      let w : ℂ := rotateAbout 0 α z
      have hdiff : ‖(1 - η) • w - u‖ ≤ E := by
        have hEq : (1 - η) • w - u =
            (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z) +
            (Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A := by
          simp only [w, u, rotateAbout, Complex.real_smul]; ring
        rw [hEq]
        calc ‖(Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z) +
              (Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A‖
            ≤ ‖(Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z)‖ +
              ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A‖ := norm_add_le _ _
          _ = ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(1 - η) • z‖ +
              ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖centroid A‖ := by rw [norm_mul, norm_mul]
          _ ≤ |α - θ| * ((1 - η) * ‖z‖) + 2 * ‖centroid A‖ := by
              have h1 := norm_exp_I_sub_le α θ
              have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
                calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
                    ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
              have h3 : ‖(1 - η) • z‖ = (1 - η) * ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              rw [h3]
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (mul_nonneg (show 0 ≤ 1 - η by linarith) (norm_nonneg z)))
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg (centroid A)))
          _ ≤ δ * 12 + 2 * (21000 * η) := by
              have h6 : |α - θ| ≤ δ := by rwa [abs_sub_comm]
              have h7 : (1 - η) * ‖z‖ ≤ 12 := by nlinarith [norm_nonneg z]
              have h8 : |α - θ| * ((1 - η) * ‖z‖) ≤ δ * 12 :=
                mul_le_mul h6 h7 (by nlinarith [norm_nonneg z]) hδ0
              linarith
          _ ≤ E := by dsimp [E]; linarith
      have hA'_conv : Convex ℝ A' := rotateAbout_convex _ _ hCA
      have h0A' : (0 : ℂ) ∈ A' := hA'_in (Metric.mem_closedBall_self (by norm_num))
      by_cases hE_zero : E = 0
      · have hEq0 : (1 - η) • w = u := sub_eq_zero.mp (norm_le_zero_iff.mp (hE_zero ▸ hdiff))
        have hEq1 : (1 - (η + 2 * E)) • w = u := by rw [hE_zero]; simpa using hEq0
        change (1 - (η + 2 * E)) • w ∈ A'
        rwa [hEq1]
      · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
        let s : ℝ := 1 - 2 * E
        let v : ℂ := ((1 - 2 * E) / (2 * E)) • ((1 - η) • w - u)
        have hv_mem : v ∈ A' := hA'_in <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have h1 : (1 - 2 * E) / (2 * E) * ‖(1 - η) • w - u‖ ≤ (1 - 2 * E) / (2 * E) * E :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (by linarith))
          have h2 : (1 - 2 * E) / (2 * E) * E = (1 - 2 * E) / 2 := by
            field_simp [ne_of_gt hE_pos]
          linarith
        have hcomb := hA'_conv hu_mem hv_mem (a := s) (b := 2 * E) (by linarith) (by linarith) (by dsimp [s]; ring)
        have hcomb_eq : s • u + (2 * E) • v = (s * (1 - η)) • w := by
          dsimp [s, v]
          have hcancel : (2 * E) * ((1 - 2 * E) / (2 * E)) = 1 - 2 * E := by
            rw [mul_comm, div_mul_cancel₀ _ (by linarith)]
          rw [← mul_assoc, ← Complex.ofReal_mul, hcancel]
          push_cast
          ring
        rw [hcomb_eq] at hcomb
        have hle_scale : 1 - (η + 2 * E) ≤ s * (1 - η) := by dsimp [s]; nlinarith
        have hpos_scale : 0 < s * (1 - η) := by dsimp [s]; nlinarith
        let r_t : ℝ := (1 - (η + 2 * E)) / (s * (1 - η))
        have hrt0 : 0 ≤ r_t := div_nonneg (by linarith) (le_of_lt hpos_scale)
        have hrt1 : r_t ≤ 1 := (div_le_one hpos_scale).mpr hle_scale
        have hfinal := hA'_conv h0A' hcomb (a := 1 - r_t) (b := r_t) (sub_nonneg.mpr hrt1) hrt0 (by ring)
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hpos_scale)] at hfinal
        exact hfinal
    · rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ ≤ 16 := by simpa [Metric.mem_closedBall, dist_zero_right] using hA_out hz
      let u : ℂ := rotateAbout 0 α ((1 - η) • z)
      have hu_mem : u ∈ B' := ⟨(1 - η) • z, hcl.2 z hz, rfl⟩
      let w : ℂ := rotateAbout (centroid A) θ z
      have hdiff : ‖(1 - η) • w - u‖ ≤ E := by
        have hEq : (1 - η) • w - u =
            (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z) +
            (1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A) := by
          simp only [w, u, rotateAbout, Complex.real_smul]; ring
        rw [hEq]
        calc ‖(Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z) +
              (1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A)‖
            ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z)‖ +
              ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A)‖ := norm_add_le _ _
          _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ * ‖(1 - η) • z‖ +
              ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(1 - η) • centroid A‖ := by rw [norm_mul, norm_mul]
          _ ≤ |θ - α| * ((1 - η) * ‖z‖) + 2 * ((1 - η) * ‖centroid A‖) := by
              have h1 := norm_exp_I_sub_le θ α
              have h2 : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
                calc ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖
                    ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
                  _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
              have h3 : ‖(1 - η) • z‖ = (1 - η) * ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              have h4 : ‖(1 - η) • centroid A‖ = (1 - η) * ‖centroid A‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              rw [h3, h4]
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (norm_nonneg z)))
                (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith) (norm_nonneg (centroid A))))
          _ ≤ δ * 16 + 2 * (21000 * η) := by
              have h7 : (1 - η) * ‖z‖ ≤ 16 := by nlinarith [norm_nonneg z]
              have h8 : |θ - α| * ((1 - η) * ‖z‖) ≤ δ * 16 :=
                mul_le_mul hθα h7 (by nlinarith [norm_nonneg z]) hδ0
              have h9 : (1 - η) * ‖centroid A‖ ≤ 21000 * η := by nlinarith [norm_nonneg (centroid A)]
              linarith
          _ = E := by dsimp [E]; ring
      have hB'_conv : Convex ℝ B' := rotateAbout_convex _ _ hCB
      have h0B' : (0 : ℂ) ∈ B' := hB'_in (Metric.mem_closedBall_self (by norm_num))
      by_cases hE_zero : E = 0
      · have hEq0 : (1 - η) • w = u := sub_eq_zero.mp (norm_le_zero_iff.mp (hE_zero ▸ hdiff))
        have hEq1 : (1 - (η + 2 * E)) • w = u := by rw [hE_zero]; simpa using hEq0
        change (1 - (η + 2 * E)) • w ∈ B'
        rwa [hEq1]
      · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
        let s : ℝ := 1 - 2 * E
        let v : ℂ := ((1 - 2 * E) / (2 * E)) • ((1 - η) • w - u)
        have hv_mem : v ∈ B' := hB'_in <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have h1 : (1 - 2 * E) / (2 * E) * ‖(1 - η) • w - u‖ ≤ (1 - 2 * E) / (2 * E) * E :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (by linarith))
          have h2 : (1 - 2 * E) / (2 * E) * E = (1 - 2 * E) / 2 := by
            field_simp [ne_of_gt hE_pos]
          linarith
        have hcomb := hB'_conv hu_mem hv_mem (a := s) (b := 2 * E) (by linarith) (by linarith) (by dsimp [s]; ring)
        have hcomb_eq : s • u + (2 * E) • v = (s * (1 - η)) • w := by
          dsimp [s, v]
          have hcancel : (2 * E) * ((1 - 2 * E) / (2 * E)) = 1 - 2 * E := by
            rw [mul_comm, div_mul_cancel₀ _ (by linarith)]
          rw [← mul_assoc, ← Complex.ofReal_mul, hcancel]
          push_cast
          ring
        rw [hcomb_eq] at hcomb
        have hle_scale : 1 - (η + 2 * E) ≤ s * (1 - η) := by dsimp [s]; nlinarith
        have hpos_scale : 0 < s * (1 - η) := by dsimp [s]; nlinarith
        let r_t : ℝ := (1 - (η + 2 * E)) / (s * (1 - η))
        have hrt0 : 0 ≤ r_t := div_nonneg (by linarith) (le_of_lt hpos_scale)
        have hrt1 : r_t ≤ 1 := (div_le_one hpos_scale).mpr hle_scale
        have hfinal := hB'_conv h0B' hcomb (a := 1 - r_t) (b := r_t) (sub_nonneg.mpr hrt1) hrt0 (by ring)
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hpos_scale)] at hfinal
        exact hfinal
  have hcl_inter := close_inter (by linarith) (by linarith) hCA (rotateAbout_convex _ _ hCA)
    hCB (rotateAbout_convex _ _ hCB) (hA_in (Metric.mem_closedBall_self (by norm_num)))
    (hA'_in (Metric.mem_closedBall_self (by norm_num)))
    (hB_in (Metric.mem_closedBall_self (by norm_num)))
    (hB'_in (Metric.mem_closedBall_self (by norm_num))) hcl hcl'
  have hmax_le : max η (η + 2 * E) ≤ 100000 * (η + δ) := max_le (by linarith) hη'_eq
  exact close_mono hmax_le (by linarith) (hCA.inter (rotateAbout_convex _ _ hCA))
    (hCB.inter (rotateAbout_convex _ _ hCB))
    ⟨hA_in (Metric.mem_closedBall_self (by norm_num)), hA'_in (Metric.mem_closedBall_self (by norm_num))⟩
    ⟨hB_in (Metric.mem_closedBall_self (by norm_num)), hB'_in (Metric.mem_closedBall_self (by norm_num))⟩
    hcl_inter

private noncomputable def idealSeq (K₀ : Set ℂ) : ℕ → Set ℂ
  | 0 => K₀
  | j + 1 => idealSeq K₀ j ∩ rotateAbout 0 (Real.pi / (2 : ℝ) ^ j) '' idealSeq K₀ j

private lemma idealSeq_props {K₀ : Set ℂ} (hK : IsCompact K₀) (hC : Convex ℝ K₀)
    (hcent : centroid K₀ = 0) (hIn : Metric.closedBall (0 : ℂ) 1 ⊆ K₀)
    (hOut : K₀ ⊆ Metric.closedBall (0 : ℂ) 12) (j : ℕ) :
    IsCompact (idealSeq K₀ j) ∧ Convex ℝ (idealSeq K₀ j) ∧
      Metric.closedBall (0 : ℂ) 1 ⊆ idealSeq K₀ j ∧
      idealSeq K₀ j ⊆ Metric.closedBall (0 : ℂ) 12 ∧
      centroid (idealSeq K₀ j) = 0 ∧
      (1 ≤ j → ∀ z ∈ idealSeq K₀ j, rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ j) z ∈ idealSeq K₀ j) := by
  induction j with
  | zero =>
    exact ⟨hK, hC, hIn, hOut, hcent, fun h => by omega⟩
  | succ j ih =>
    obtain ⟨hKj, hCj, hInj, hOutj, _, hinvj⟩ := ih
    let α : ℝ := Real.pi / (2 : ℝ) ^ j
    have hK' : IsCompact (idealSeq K₀ (j + 1)) :=
      hKj.inter_right (rotateAbout_compact 0 α hKj).isClosed
    have hC' : Convex ℝ (idealSeq K₀ (j + 1)) :=
      hCj.inter (rotateAbout_convex 0 α hCj)
    have hIn' : Metric.closedBall (0 : ℂ) 1 ⊆ idealSeq K₀ (j + 1) := by
      intro z hz
      refine ⟨hInj hz, rotateAbout 0 (-α) z, hInj ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hz ⊢
        have hd := (rotateAbout_isometry 0 (-α)).dist_eq z 0
        rw [rotateAbout_self] at hd
        exact hd.trans_le hz
      · have h := rotateAbout_neg_rotateAbout 0 (-α) z
        simpa only [neg_neg] using h
    have hOut' : idealSeq K₀ (j + 1) ⊆ Metric.closedBall (0 : ℂ) 12 :=
      Set.inter_subset_left.trans hOutj
    have hinv' : ∀ z ∈ idealSeq K₀ (j + 1),
        rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ (j + 1)) z ∈ idealSeq K₀ (j + 1) := by
      have hα_eq : 2 * Real.pi / (2 : ℝ) ^ (j + 1) = α := by
        dsimp [α]; rw [pow_succ]; ring
      rw [hα_eq]
      intro z hz
      refine ⟨?_, z, hz.1, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hz.2
      rw [← hwz, rotateAbout_add]
      have h2α : α + α = 2 * Real.pi / (2 : ℝ) ^ j := by dsimp [α]; ring
      rw [h2α]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [pow_zero, div_one, rotateAbout, zero_add, sub_zero,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, one_mul]
        exact hw
      · exact hinvj (Nat.one_le_iff_ne_zero.mpr hj0) w hw
    have hneg_inv : ∀ z ∈ idealSeq K₀ (j + 1), (-1 : ℂ) * z ∈ idealSeq K₀ (j + 1) := by
      have hiter : ∀ (n : ℕ) (z : ℂ), z ∈ idealSeq K₀ (j + 1) →
          rotateAbout 0 ((n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z ∈ idealSeq K₀ (j + 1) := by
        intro n
        induction n with
        | zero => intro z hz; simpa [rotateAbout] using hz
        | succ n ihn =>
          intro z hz
          have h1 : rotateAbout 0 (((n + 1 : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z =
              rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ (j + 1))
                (rotateAbout 0 ((n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z) := by
            rw [rotateAbout_add]; congr 1; push_cast; ring
          rw [h1]; exact hinv' _ (ihn z hz)
      intro z hz
      have hpi := hiter (2 ^ j) z hz
      have hpi_eq : ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1)) = Real.pi := by
        push_cast; rw [pow_succ]; field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity]
      rw [hpi_eq] at hpi
      simpa [rotateAbout, Complex.exp_pi_mul_I] using hpi
    have hcent' : centroid (idealSeq K₀ (j + 1)) = 0 := by
      have hEq : (fun z : ℂ => (-1 : ℂ) * z) '' idealSeq K₀ (j + 1) = idealSeq K₀ (j + 1) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hneg_inv w hw
        · intro hz; refine ⟨(-1 : ℂ) * z, hneg_inv z hz, by ring⟩
      have hc := centroid_mul_unit (-1 : ℂ) (by simp) hK'.isClosed.measurableSet
      rw [hEq] at hc
      have h2 : centroid (idealSeq K₀ (j + 1)) = -centroid (idealSeq K₀ (j + 1)) := by
        simpa using hc
      have h3 : (2 : ℂ) * centroid (idealSeq K₀ (j + 1)) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    exact ⟨hK', hC', hIn', hOut', hcent', fun _ => hinv'⟩

theorem main : OMA.R_mo_265431_R1_H4_R1_H3_R1.H2 := by
  intro η hη_pos
  let ε' : ℝ := min η 1
  have hε'_pos : 0 < ε' := lt_min hη_pos one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ η := min_le_left _ _
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (100 / ε')
  let m : ℕ := max 2 m₀
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hm_ge1 : 1 ≤ m := by omega
  have hcos_ge : 1 - ε' / 10 ≤ Real.cos (Real.pi / (2 : ℝ) ^ m) := by
    have h1 : 1 - (Real.pi / (2 : ℝ) ^ m) ^ 2 / 2 ≤ Real.cos (Real.pi / (2 : ℝ) ^ m) :=
      Real.one_sub_sq_div_two_le_cos
    have h2m_ge : (100 / ε') ≤ (2 : ℝ) ^ m := by
      have hm_gt : (100 / ε') < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 2 m₀)
      have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      linarith
    have hpi_le : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have hsq_le : (Real.pi / (2 : ℝ) ^ m) ^ 2 / 2 ≤ ε' / 10 := by
      have hdiv : Real.pi / (2 : ℝ) ^ m ≤ 4 / (100 / ε') := by
        calc Real.pi / (2 : ℝ) ^ m ≤ 4 / (2 : ℝ) ^ m := by gcongr
          _ ≤ 4 / (100 / ε') := by gcongr
      have hdiv' : 4 / (100 / ε') = ε' / 25 := by field_simp [ne_of_gt hε'_pos]; ring
      rw [hdiv'] at hdiv
      have hsq : (Real.pi / (2 : ℝ) ^ m) ^ 2 ≤ (ε' / 25) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      nlinarith
    linarith
  let δ : ℝ := min (Real.pi / (4 : ℝ) ^ (m + 1)) (ε' / (1000000 * (100001 : ℝ) ^ m))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let box_i : Fin m → Set ℝ := fun i =>
    Set.Icc (Real.pi / (2 : ℝ) ^ i.1 - δ) (Real.pi / (2 : ℝ) ^ i.1 + δ)
  let G : Set (Fin m → ℝ) := Set.univ.pi box_i
  have hG_meas : MeasurableSet G := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hG_pos : 0 < Measure.pi (fun _ : Fin m => angleLaw) G := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    refine ne_of_gt ?_
    dsimp [box_i]
    have hδ_lt_α : δ < Real.pi / (2 : ℝ) ^ i.1 := by
      calc δ ≤ Real.pi / (4 : ℝ) ^ (m + 1) := min_le_left _ _
        _ < Real.pi / (2 : ℝ) ^ i.1 := by
            apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
            calc (2 : ℝ) ^ i.1 ≤ (2 : ℝ) ^ m :=
                  pow_le_pow_right₀ (by norm_num) (le_of_lt i.isLt)
              _ < (4 : ℝ) ^ (m + 1) := by
                  have : (4 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                    rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
                  rw [this]; nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
    have hα_le_pi : Real.pi / (2 : ℝ) ^ i.1 ≤ Real.pi :=
      div_le_self (le_of_lt Real.pi_pos) (one_le_pow₀ (by norm_num))
    have hsub : Set.Icc (Real.pi / (2 : ℝ) ^ i.1 - δ) (Real.pi / (2 : ℝ) ^ i.1 + δ) ⊆
        Set.Ico 0 (2 * Real.pi) := fun x hx =>
      ⟨by linarith [hx.1, hδ_lt_α], by linarith [hx.2, hα_le_pi, hδ_lt_α]⟩
    rw [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by positivity)) (by linarith))
  refine ⟨m, G, hm_ge1, hG_meas, hG_pos, ?_⟩
  intro S hKS hCS hS_in hS_out2 hS_cent θ hθG
  have hS_out : S ⊆ Metric.closedBall (0 : ℂ) 12 :=
    hS_out2.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hS_I : (interior S).Nonempty :=
    ⟨0, interior_mono hS_in (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos))⟩
  have hclose_ind : ∀ j : ℕ, j ≤ m →
      Close (((100001 : ℝ) ^ j - 1) * δ) (region S θ j) (idealSeq S j) := by
    intro j
    induction j with
    | zero =>
      intro _; simp [Close, region, idealSeq]
    | succ j ih =>
      intro hjm
      have hcl_j := ih (Nat.le_of_succ_le hjm)
      obtain ⟨hPj_K, hPj_C, _⟩ := region_invariants hKS hCS hS_I θ j
      obtain ⟨hIj_K, hIj_C, hIj_in, hIj_out, hIj_cent, _⟩ :=
        idealSeq_props hKS hCS hS_cent hS_in hS_out j
      have hη_nonneg : 0 ≤ ((100001 : ℝ) ^ j - 1) * δ :=
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (le_of_lt hδ_pos)
      have hsmall : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) ≤ 1 / 4 := by
        have h1 : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) =
            100000 * (100001 : ℝ) ^ j * δ := by ring
        rw [h1]
        have hpow : (100001 : ℝ) ^ j ≤ (100001 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hjm)
        have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
        have hprod : 100000 * (100001 : ℝ) ^ j * δ ≤
            100000 * (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
          gcongr
        have hsimp : 100000 * (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 10 := by
          field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]; ring
        linarith
      have hθj_close : |θ j - Real.pi / (2 : ℝ) ^ j| ≤ δ := by
        have hlt : j < m := Nat.lt_of_succ_le hjm
        have hmem := hθG ⟨j, hlt⟩ (Set.mem_univ _)
        dsimp [box_i] at hmem
        exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hstep := close_rotate_step hη_nonneg (le_of_lt hδ_pos) hsmall
        hPj_K hPj_C hIj_K hIj_C hIj_in hIj_out hIj_cent hcl_j hθj_close
      rw [← region_succ_eq hKS hCS hS_I θ j] at hstep
      have hle_next : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) ≤ ((100001 : ℝ) ^ (j + 1) - 1) * δ := by
        rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ (100001 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
      obtain ⟨_, hPj1_C, _⟩ := region_invariants hKS hCS hS_I θ (j + 1)
      obtain ⟨_, hIj1_C, hIj1_in, _, _, _⟩ :=
        idealSeq_props hKS hCS hS_cent hS_in hS_out (j + 1)
      have h0Pj1 : (0 : ℂ) ∈ region S θ (j + 1) := by
        have := hstep.1 0 (hIj1_in (Metric.mem_closedBall_self (by norm_num)))
        simpa using this
      have h0Ij1 : (0 : ℂ) ∈ idealSeq S (j + 1) :=
        hIj1_in (Metric.mem_closedBall_self (by norm_num))
      have hbound_next : ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤ 1 := by
        have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
        have hpow : (100001 : ℝ) ^ (j + 1) ≤ (100001 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hjm
        have h1 : ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤
            (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
          have : (100001 : ℝ) ^ (j + 1) - 1 ≤ (100001 : ℝ) ^ m := by linarith
          calc ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤ (100001 : ℝ) ^ m * δ :=
                mul_le_mul_of_nonneg_right this (le_of_lt hδ_pos)
            _ ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) :=
                mul_le_mul_of_nonneg_left hδ_le (by positivity)
        have h2 : (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 1000000 := by
          field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]
        linarith
      exact close_mono hle_next hbound_next hPj1_C hIj1_C h0Pj1 h0Ij1 hstep
  let P_m := region S θ m
  let I_m := idealSeq S m
  let η_m : ℝ := ((100001 : ℝ) ^ m - 1) * δ
  have hcl_m : Close η_m P_m I_m := hclose_ind m (le_refl m)
  have hηm_nonneg : 0 ≤ η_m :=
    mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (le_of_lt hδ_pos)
  have hηm_le : η_m ≤ ε' / 1000000 := by
    have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
    have h1 : η_m ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
      dsimp [η_m]
      calc ((100001 : ℝ) ^ m - 1) * δ ≤ (100001 : ℝ) ^ m * δ :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
        _ ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
    have h2 : (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 1000000 := by
      field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]
    linarith
  obtain ⟨hPm_K, hPm_C, _⟩ := region_invariants hKS hCS hS_I θ m
  obtain ⟨hIm_K, hIm_C, hIm_in, hIm_out, hIm_cent, hIm_inv⟩ :=
    idealSeq_props hKS hCS hS_cent hS_in hS_out m
  have hcPm_norm : ‖centroid P_m‖ ≤ 21000 * η_m :=
    centroid_norm_of_close hηm_nonneg (by linarith) hPm_K hPm_C hIm_K hIm_C hIm_in hIm_out hIm_cent hcl_m
  have hgon := regular_gon_inradius hIm_K hIm_C (hIm_in (Metric.mem_closedBall_self (by norm_num)))
    hm_ge2 (hIm_inv (by omega))
  let R_m : ℝ := sSup (norm '' I_m)
  have hRm_ge1 : 1 ≤ R_m := by
    have hcpt : IsCompact (norm '' I_m) := hIm_K.image continuous_norm
    have h1 : (1 : ℂ) ∈ I_m := hIm_in (by simp [Metric.mem_closedBall])
    simpa using le_csSup hcpt.bddAbove ⟨(1 : ℂ), h1, by simp⟩
  let r_f : ℝ := (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) - ‖centroid P_m‖
  let R_f : ℝ := R_m / (1 - η_m) + ‖centroid P_m‖
  have hrf_pos : 0 < r_f := by
    have h1 : (1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ 1 - 0.11 * ε' := by nlinarith
    have h2 : ‖centroid P_m‖ ≤ 0.03 * ε' * R_m := by nlinarith
    dsimp [r_f]; nlinarith
  have hRf_le : R_f ≤ r_f * (1 + η) := by
    have h1 : R_m / (1 - η_m) ≤ R_m * (1 + 2 * η_m) := by
      rw [div_le_iff₀ (by linarith)]
      have hfac : 1 ≤ (1 + 2 * η_m) * (1 - η_m) := by nlinarith
      have heq : R_m * (1 + 2 * η_m) * (1 - η_m) = R_m * ((1 + 2 * η_m) * (1 - η_m)) := by ring
      rw [heq]; nlinarith
    have h2 : (1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ 1 - 0.11 * ε' := by nlinarith
    have h3 : ‖centroid P_m‖ ≤ 0.03 * ε' * R_m := by nlinarith
    have h4 : (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ (1 - 0.11 * ε') * R_m := by
      have : (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) =
          ((1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m)) * R_m := by ring
      rw [this]; nlinarith
    have h5 : R_f ≤ (1 + ε') * r_f := by dsimp [r_f, R_f]; nlinarith
    nlinarith
  refine ⟨r_f, hrf_pos, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ (1 - η_m) * (R_m * Real.cos (Real.pi / (2 : ℝ) ^ m)) := by
      have := norm_le_norm_sub_add z (centroid P_m)
      dsimp [r_f] at hz; linarith
    have h1 : (1 - η_m)⁻¹ • z ∈ I_m := hgon.1 <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; exact hzn
    have := hcl_m.1 _ h1
    rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖(1 - η_m) • z‖ ≤ R_m := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hgon.2 (hcl_m.2 z hz)
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    have hzn : ‖z‖ ≤ R_m / (1 - η_m) := (le_div_iff₀' (by linarith)).mpr h1
    calc ‖z - centroid P_m‖ ≤ ‖z‖ + ‖centroid P_m‖ := norm_sub_le _ _
      _ ≤ R_f := by dsimp [R_f]; linarith
      _ ≤ r_f * (1 + η) := hRf_le

end OMA.P_mo_265431_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R1_H3_R1.H2 := OMA.P_mo_265431_R1_H4_R1_H3_R1_H2.main
