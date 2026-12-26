import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

abbrev S := Space 3
abbrev D := Direction 3
abbrev P := D × S

def tb (r : ℝ) (p : P) : Set S :=
  {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}

def prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ) : Set S :=
  (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

def NC (δ η : ℝ) (T : Finset P) (V : Set S) : Prop :=
  MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
  (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) (q.1 : S) ∨ δ ≤ dist p.2 q.2) ∧
  (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
  (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
    (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
    (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
  (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))

def SP (δ η : ℝ) (T : Finset P) (V : Set S) : Prop :=
  ∃ n : S → D, Measurable n ∧
    ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤
      ∫⁻ x in V, ∑ p ∈ T,
        if |⟪(p.1 : S), (n x : S)⟫| ≤ δ ^ (1 - η) then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0

lemma measurableSet_tb (r : ℝ) (p : P) : MeasurableSet (tb r p) := by
  have heq : tb r p = (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : S))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : S) r) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : S) r)
  have hcont : Continuous (fun q : ℝ × S => p.2 + q.1 • (p.1 : S) + q.2) := by fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

lemma volume_box_Icc {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [hpre]
  have hmeas_box : MeasurableSet box :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc)
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

lemma volume_prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume (prism U x₀ a b c) = ENNReal.ofReal (a * b * c) := by
  unfold prism
  have himg : (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
      (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    rw [Set.image_image]
  rw [himg]
  have hadd : volume ((fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c})) =
      volume (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    have hpre : (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) =
        (fun y : S => y + (-x₀)) ⁻¹' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [add_assoc] using hw
      · intro hy; exact ⟨y + (-x₀), hy, by abel⟩
    rw [hpre, measure_preimage_add_right]
  rw [hadd]
  have hmeas : MeasurableSet {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} := by
    have hpre : {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
        ((fun z : S => z 0) ⁻¹' Icc 0 a) ∩ ((fun z : S => z 1) ⁻¹' Icc 0 b) ∩
        ((fun z : S => z 2) ⁻¹' Icc 0 c) := by ext z; simp [and_assoc]
    rw [hpre]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 2).continuous.measurable)
  rw [U.image_eq_preimage_symm, U.symm.measurePreserving.measure_preimage hmeas.nullMeasurableSet]
  simpa using volume_box_Icc ha hb hc

lemma exists_isometry_e0 (u : D) :
    ∃ U : S ≃ₗᵢ[ℝ] S, U (EuclideanSpace.single 0 1) = (u : S) := by
  let e0 : S := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hu : ‖(u : S)‖ = 1 := by simp
  by_cases h : (u : S) = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ S, h.symm⟩
  · let w : S := (u : S) - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : S →ₗ[ℝ] S :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w : S →ₗ[ℝ] ℝ)).smulRight w
    have hf_apply : ∀ x : S, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
      intro x; simp [f, mul_div_assoc, div_mul_eq_mul_div]
    have hf_norm : ∀ x : S, ‖f x‖ = ‖x‖ := by
      intro x; rw [hf_apply]
      have hsq : ‖x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_sq]; ring
      nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w), norm_nonneg x]
    have hf_invol : ∀ x : S, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by field_simp [hw_sq]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let U : S ≃ₗᵢ[ℝ] S :=
      { toLinearEquiv := LinearEquiv.ofLinear f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
        norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hinner : 2 * ⟪w, e0⟫ = -(‖w‖ ^ 2) := by
      have hnorm_w : ‖w‖ ^ 2 = ‖(u : S)‖ ^ 2 - 2 * ⟪(u : S), e0⟫ + ‖e0‖ ^ 2 := by
        dsimp [w]; rw [norm_sub_sq_real]
      have hinner_w : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - ‖e0‖ ^ 2 := by
        dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [hu, he0] at hnorm_w; rw [he0] at hinner_w; linarith
    have hdiv : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by rw [hinner, neg_div, div_self hw_sq]
    rw [hdiv, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

lemma tb_subset_prism {r : ℝ} (hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 ![-r, -r, -r]
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
    rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
    refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]; constructor <;> linarith [ht.1, ht.2]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]; constructor <;> linarith
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]; constructor <;> linarith
  · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by apply ENNReal.ofReal_le_ofReal; nlinarith

lemma volume_tb_inter_cube_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : P) (x₀ : S) :
    volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤
      ENNReal.ofReal (8 * s * r ^ 2) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let xc : S := x₀ + WithLp.toLp 2 (fun _ => s / 2)
  let zc0 : ℝ := (U.symm (xc - p.2)) 0
  let shift : S := WithLp.toLp 2 ![zc0 - s, -r, -r]
  have hsub : tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} ⊆
      prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r) := by
    rintro x ⟨⟨t, _ht, hdist⟩, hcube⟩
    let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
    have hnorm : ‖d‖ ≤ r := by
      have heq : U d = x - (p.2 + t • (p.1 : S)) := by
        dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
      rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
    have hxc : ‖x - xc‖ ≤ s := by
      have hsq : ‖x - xc‖ ^ 2 ≤ s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hc : ∀ i : Fin 3, (x - xc) i ^ 2 ≤ (s / 2) ^ 2 := by
          intro i; have hi := hcube i
          have hsub_i : (x - xc) i = x i - (x₀ i + s / 2) := by simp [xc]
          rw [hsub_i]; nlinarith [hi.1, hi.2]
        nlinarith [hc 0, hc 1, hc 2]
      nlinarith [norm_nonneg (x - xc)]
    have h0_diff : |(U.symm (x - p.2)) 0 - zc0| ≤ s := by
      have heq : (U.symm (x - p.2)) 0 - zc0 = (U.symm (x - xc)) 0 := by
        dsimp [zc0]; rw [← PiLp.sub_apply, ← map_sub]
        exact congrArg (fun v : S => v 0) (congrArg U.symm (by abel))
      rw [heq]
      calc |(U.symm (x - xc)) 0| ≤ ‖U.symm (x - xc)‖ := PiLp.norm_apply_le (U.symm (x - xc)) 0
        _ = ‖x - xc‖ := U.symm.norm_map _
        _ ≤ s := hxc
    let z : S := U.symm (x - p.2) - shift
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp h0_diff
        have hz0 : z 0 = (U.symm (x - p.2)) 0 - (zc0 - s) := by simp [z, shift]
        rw [mem_Icc, hz0]; constructor <;> linarith
      · have h1 := abs_le.mp ((PiLp.norm_apply_le d 1).trans hnorm)
        have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
        have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
        rw [mem_Icc, hz1]; constructor <;> linarith
      · have h2 := abs_le.mp ((PiLp.norm_apply_le d 2).trans hnorm)
        have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
        have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
        rw [mem_Icc, hz2]; constructor <;> linarith
    · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel
  calc volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)})
      ≤ volume (prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((2 * s) * (2 * r) * (2 * r)) :=
        volume_prism U _ (by linarith) (by linarith) (by linarith)
    _ = ENNReal.ofReal (8 * s * r ^ 2) := by congr 1; ring

lemma tb_subset_tb_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (p q : P)
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    (‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - q.2‖ ≤ 3 * r₂) ∨
    (‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂) := by
  have hp0 : p.2 ∈ tb r₁ p := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [hr₁]⟩
  have hp1 : p.2 + (p.1 : S) ∈ tb r₁ p := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [hr₁]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := hsub hp0
  obtain ⟨t₁, ht₁, hd₁⟩ := hsub hp1
  rw [dist_eq_norm] at hd₀ hd₁
  have hp_norm : ‖(p.1 : S)‖ = 1 := by simp
  have hq_norm : ‖(q.1 : S)‖ = 1 := by simp
  have hdiff : ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ ≤ 2 * r₂ := by
    have heq : (p.1 : S) - (t₁ - t₀) • (q.1 : S) =
        (p.2 + (p.1 : S) - (q.2 + t₁ • (q.1 : S))) - (p.2 - (q.2 + t₀ • (q.1 : S))) := by module
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  have habs_lb : 1 - 2 * r₂ ≤ |t₁ - t₀| := by
    have h1 : ‖(p.1 : S)‖ - ‖(t₁ - t₀) • (q.1 : S)‖ ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ :=
      norm_sub_norm_le _ _
    rw [hp_norm, norm_smul, Real.norm_eq_abs, hq_norm, mul_one] at h1; linarith
  by_cases hle : t₀ ≤ t₁
  · left
    have hdt : 1 - 2 * r₂ ≤ t₁ - t₀ := by rwa [abs_of_nonneg (by linarith)] at habs_lb
    have ht₀_le : t₀ ≤ 2 * r₂ := by linarith [ht₁.2]
    have hdir : ‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ := by
      have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S)‖
          ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ + ‖(t₁ - t₀ - 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ 2 * r₂ + |t₁ - t₀ - 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 4 * r₂ := by
            have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
            linarith
    have hbase : ‖p.2 - q.2‖ ≤ 3 * r₂ := by
      have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by module
      rw [heq]
      calc ‖(p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S)‖
          ≤ ‖p.2 - (q.2 + t₀ • (q.1 : S))‖ + ‖t₀ • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ r₂ + |t₀| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ = r₂ + t₀ := by rw [abs_of_nonneg ht₀.1, mul_one]
        _ ≤ 3 * r₂ := by linarith
    exact ⟨hdir, hbase⟩
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = -(t₁ - t₀) := abs_of_neg (by linarith)
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    have hdir : ‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ := by
      have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S)‖
          ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ + ‖(t₁ - t₀ + 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ 2 * r₂ + |t₁ - t₀ + 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 4 * r₂ := by
            have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
            linarith
    have hbase : ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂ := by
      have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      calc ‖(p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S)‖
          ≤ ‖p.2 - (q.2 + t₀ • (q.1 : S))‖ + ‖(t₀ - 1) • (q.1 : S)‖ := norm_add_le _ _
        _ ≤ r₂ + |t₀ - 1| * 1 := by rw [norm_smul, Real.norm_eq_abs, hq_norm]; linarith
        _ ≤ 3 * r₂ := by
            have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
            linarith
    exact ⟨hdir, hbase⟩

lemma measurableSet_cube_Ico (x₀ : S) (s : ℝ) :
    MeasurableSet {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} := by
  have hpre : {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} =
      ⋂ i : Fin 3, (fun x : S => x i) ⁻¹' Ico (x₀ i) (x₀ i + s) := by
    ext x; simp
  rw [hpre]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

lemma volume_cube_Ico (x₀ : S) {s : ℝ} (hs : 0 ≤ s) :
    volume {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} = ENNReal.ofReal (s ^ 3) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun i => Ico (x₀ i) (x₀ i + s))
  have hpre : {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z; simp [box]
  rw [hpre]
  have hmeas_box : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul (mul_nonneg hs hs)]
  congr 1; ring

lemma cube_hits_tb_subset {ρ : ℝ} (hρ : 0 < ρ) (q : P) (x₀ : S)
    (h : ∃ y, y ∈ tb (ρ / 4) q ∧ ∀ i : Fin 3, y i ∈ Ico (x₀ i) (x₀ i + ρ / 10)) :
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + ρ / 10)} ⊆ tb ρ q := by
  rcases h with ⟨y, ⟨t, ht, hdy⟩, hy⟩
  intro x hx
  refine ⟨t, ht, ?_⟩
  have hxy : dist x y ≤ ρ / 5 := by
    rw [dist_eq_norm]
    have hsq : ‖x - y‖ ^ 2 ≤ (ρ / 5) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hc : ∀ i : Fin 3, (x - y) i ^ 2 ≤ (ρ / 10) ^ 2 := by
        intro i; have hxi := hx i; have hyi := hy i
        have hsub : (x - y) i = x i - y i := rfl
        rw [hsub]; nlinarith [hxi.1, hxi.2, hyi.1, hyi.2]
      nlinarith [hc 0, hc 1, hc 2]
    nlinarith [norm_nonneg (x - y)]
  exact (dist_triangle x y (q.2 + t • (q.1 : S))).trans (by linarith)

lemma tube_angle_close {δ ρ : ℝ} (hδ : 0 ≤ δ) {p q : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) (u : D) (hang : |⟪(p.1 : S), (u : S)⟫| ≤ ρ) :
    |⟪(q.1 : S), (u : S)⟫| ≤ 2 * ρ := by
  have hu : ‖(u : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hδ p q hsub with ⟨hd, _⟩ | ⟨hd, _⟩
  · have hcs : |⟪(q.1 : S) - (p.1 : S), (u : S)⟫| ≤ ρ := by
      calc |⟪(q.1 : S) - (p.1 : S), (u : S)⟫|
          ≤ ‖(q.1 : S) - (p.1 : S)‖ * ‖(u : S)‖ := abs_real_inner_le_norm _ _
        _ = ‖(p.1 : S) - (q.1 : S)‖ := by rw [hu, mul_one, norm_sub_rev]
        _ ≤ 4 * (ρ / 4) := hd
        _ = ρ := by ring
    have heq : ⟪(q.1 : S), (u : S)⟫ = ⟪(p.1 : S), (u : S)⟫ + ⟪(q.1 : S) - (p.1 : S), (u : S)⟫ := by
      rw [inner_sub_left]; ring
    rw [heq]; exact (abs_add_le _ _).trans (by linarith)
  · have hcs : |⟪(q.1 : S) + (p.1 : S), (u : S)⟫| ≤ ρ := by
      calc |⟪(q.1 : S) + (p.1 : S), (u : S)⟫|
          ≤ ‖(q.1 : S) + (p.1 : S)‖ * ‖(u : S)‖ := abs_real_inner_le_norm _ _
        _ = ‖(p.1 : S) + (q.1 : S)‖ := by rw [hu, mul_one, add_comm]
        _ ≤ 4 * (ρ / 4) := hd
        _ = ρ := by ring
    have heq : ⟪(q.1 : S), (u : S)⟫ = ⟪(q.1 : S) + (p.1 : S), (u : S)⟫ - ⟪(p.1 : S), (u : S)⟫ := by
      rw [inner_add_left]; ring
    rw [heq]; exact (abs_sub _ _).trans (by linarith)

lemma exists_argmax_on_set {α : Type*} (s : Set α) (hs : s.Nonempty) (f : α → ℕ) (B : ℕ)
    (hb : ∀ x ∈ s, f x ≤ B) : ∃ x₀ ∈ s, ∀ x ∈ s, f x ≤ f x₀ := by
  classical
  let vals : Finset ℕ := (Finset.range (B + 1)).filter (fun k => ∃ x ∈ s, f x = k)
  have hne : vals.Nonempty := by
    rcases hs with ⟨x, hx⟩
    exact ⟨f x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx)), x, hx, rfl⟩⟩
  let m := vals.max' hne
  have hm_mem : m ∈ vals := Finset.max'_mem vals hne
  obtain ⟨x₀, hx₀, hfx₀⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  rw [hfx₀]
  exact Finset.le_max' vals (f x)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx)), x, hx, rfl⟩)

lemma nc_card_lb {δ η : ℝ} {T : Finset P} {V : Set S}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hnc : NC δ η T V) :
    (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := by
  rcases hnc.2.1 with ⟨p₀, hp₀⟩
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hδpos p₀
  have hw := hnc.2.2.2.2.2.1 U x₀ (1 + 2 * δ) (2 * δ) (2 * δ)
    (by linarith) (by linarith) (by linarith) {p₀} (Finset.singleton_subset_iff.mpr hp₀)
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hsub)
  rw [Finset.card_singleton, Nat.cast_one] at hw
  have hvol : (1 + 2 * δ) * (2 * δ) * (2 * δ) ≤ 8 * δ ^ 2 := by nlinarith
  have h1 : (1 : ℝ) ≤ δ ^ (-η) * (8 * δ ^ 2) * (T.card : ℝ) := by
    refine hw.trans ?_
    have hnn : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδpos.le _
    have hmul : δ ^ (-η) * ((1 + 2 * δ) * (2 * δ) * (2 * δ)) ≤ δ ^ (-η) * (8 * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hvol hnn
    exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
  rw [hinv] at h1
  have hp1 : 0 < δ ^ η := Real.rpow_pos_of_pos hδpos _
  have hp2 : 0 < δ ^ 2 := sq_pos_of_pos hδpos
  rw [div_le_iff₀ hp2]
  have hmul := mul_le_mul_of_nonneg_left h1 hp1.le
  have hcancel : δ ^ η * ((δ ^ η)⁻¹ * (8 * δ ^ 2) * (T.card : ℝ)) = 8 * ((T.card : ℝ) * δ ^ 2) := by
    field_simp [hp1.ne'] <;> ring
  rw [mul_one, hcancel] at hmul
  linarith

lemma thr_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  refine ⟨δ₀, lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _), ?_⟩
  intro δ hδpos hδle
  have hle : δ ≤ (1 / (K + 1)) ^ (1 / α) := hδle.trans (min_le_right _ _)
  have hpow : δ ^ α ≤ 1 / (K + 1) := by
    calc δ ^ α ≤ ((1 / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδpos.le hle hα.le
      _ = (1 / (K + 1)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (1 / (K + 1)) ^ (1 : ℝ) := by congr 1; field_simp [hα.ne']
      _ = 1 / (K + 1) := Real.rpow_one _
  calc K * δ ^ α ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hpow hK.le
    _ = K / (K + 1) := by ring
    _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)

lemma log_inv_le_rpow {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) :
    Real.log (1 / δ) ≤ (1 / β) * δ ^ (-β) := by
  have h1 : Real.log ((1 / δ) ^ β) ≤ (1 / δ) ^ β - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
  rw [Real.log_rpow (by positivity)] at h1
  have h2 : (1 / δ) ^ β = δ ^ (-β) := by
    rw [one_div, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
  rw [h2] at h1
  have h3 : β * Real.log (1 / δ) ≤ δ ^ (-β) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / β by positivity)
  have hcancel : 1 / β * (β * Real.log (1 / δ)) = Real.log (1 / δ) := by field_simp [hβ.ne']
  rw [hcancel] at h4
  exact h4

lemma exists_ge_of_sum_ge_ennreal {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ≥0∞)
    {c : ℝ} (hc : 0 ≤ c) (hsum : ENNReal.ofReal ((s.card : ℝ) * c) ≤ ∑ a ∈ s, f a) :
    ∃ a ∈ s, ENNReal.ofReal c ≤ f a := by
  by_contra hall; push Not at hall
  have hlt : ∀ a ∈ s, (f a).toReal < c := by
    intro a ha
    have hfin : f a ≠ ⊤ := ne_top_of_lt (hall a ha)
    have hlt' := hall a ha
    rw [← ENNReal.ofReal_toReal hfin] at hlt'
    have hc_pos : 0 < c := by
      by_contra hnot; push Not at hnot
      have hc0 : c = 0 := le_antisymm hnot hc
      rw [hc0, ENNReal.ofReal_zero] at hlt'
      exact not_lt_of_ge bot_le hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hlt'
  have hsum_real : ∑ a ∈ s, (f a).toReal < (s.card : ℝ) * c := by
    calc ∑ a ∈ s, (f a).toReal < ∑ _a ∈ s, c := Finset.sum_lt_sum_of_nonempty hs hlt
      _ = (s.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_eq : ∑ a ∈ s, f a = ENNReal.ofReal (∑ a ∈ s, (f a).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun a ha => (ENNReal.ofReal_toReal (ne_top_of_lt (hall a ha))).symm
  rw [hsum_eq] at hsum
  have hle := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg)).mp hsum
  linarith

lemma setLIntegral_zero_of_forall {s : Set S} (hs : MeasurableSet s) {f : S → ℝ≥0∞}
    (h : ∀ x ∈ s, f x = 0) : ∫⁻ x in s, f x = 0 := by
  rw [setLIntegral_congr_fun hs (g := fun _ => 0) (fun x hx => h x hx)]
  simp

set_option maxHeartbeats 4000000 in
/-- Step 1 of H3: dyadic pigeonholing on plany multiplicity `m_q(x) ∈ [2^j, 2^(j+1))`. -/
lemma dyadic_pigeonhole_K
    {δ ρ mass₀ : ℝ} {J : ℕ} (hδ : 0 ≤ δ) (hJ : 1 ≤ J) (hmass₀ : 0 ≤ mass₀)
    {T Q : Finset P} {V : Set S} {n : S → D} {Tof : P → Finset P}
    (hV : MeasurableSet V) (hn : Measurable n)
    (hTof_sub : ∀ q ∈ Q, Tof q ⊆ T)
    (hTof_in : ∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ / 4) q)
    (hJ_gt : T.card < 2 ^ J)
    (hmass : ENNReal.ofReal mass₀ ≤
      ∑ q ∈ Q, ∫⁻ x in V, ∑ p ∈ Tof q,
        if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) :
    ∃ (j : ℕ) (Sq : P → Set S),
      j < J ∧
      (∀ q ∈ Q, MeasurableSet (Sq q)) ∧
      (∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q) ∧
      (∀ q ∈ Q, ∀ x ∈ Sq q, |⟪(q.1 : S), (n x : S)⟫| ≤ 2 * ρ) ∧
      (∀ q ∈ Q, ∀ A, MeasurableSet A →
        ENNReal.ofReal ((2 : ℝ) ^ j) * volume (Sq q ∩ A) ≤
          ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ A))) ∧
      ENNReal.ofReal (mass₀ / (J : ℝ)) ≤
        ∑ q ∈ Q, ENNReal.ofReal (2 * (2 : ℝ) ^ j) * volume (Sq q) := by
  classical
  let mq (q : P) (x : S) : ℕ :=
    ((Tof q).filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ)).card
  have hterm_meas : ∀ p : P, Measurable (fun x : S =>
      if x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (1 : ℕ) else 0) := by
    intro p
    have hcond : MeasurableSet {x : S | x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ} := by
      have hcont : Continuous (fun d : D => |⟪(p.1 : S), (d : S)⟫|) :=
        (continuous_const.inner continuous_subtype_val).abs
      exact (measurableSet_tb δ p).inter (measurableSet_Iic.preimage (hcont.measurable.comp hn))
    exact Measurable.ite hcond measurable_const measurable_const
  have hmq_meas : ∀ q : P, Measurable (mq q) := by
    intro q
    have heq : mq q = fun x => ∑ p ∈ Tof q,
        if x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (1 : ℕ) else 0 := by
      funext x; simp only [mq, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum (Tof q) (fun p _ => hterm_meas p)
  have hmq_eq : ∀ q x,
      (∑ p ∈ Tof q, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
        (mq q x : ℝ≥0∞) := by
    intro q x
    simp only [mq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : x ∈ tb δ p <;> by_cases h2 : |⟪(p.1 : S), (n x : S)⟫| ≤ ρ <;>
      simp [Set.indicator, h1, h2]
  let Sj (j : ℕ) (q : P) : Set S := {x ∈ V | 2 ^ j ≤ mq q x ∧ mq q x < 2 ^ (j + 1)}
  have hSj_meas : ∀ j q, MeasurableSet (Sj j q) := by
    intro j q
    have heq : Sj j q = V ∩ (mq q ⁻¹' Set.Ico (2 ^ j) (2 ^ (j + 1))) := by
      exact Set.ext fun x => Iff.rfl
    rw [heq]
    exact hV.inter ((MeasurableSet.of_discrete).preimage (hmq_meas q))
  have hSj_disj : ∀ q, Set.PairwiseDisjoint (Finset.range J : Set ℕ) (fun j => Sj j q) := by
    intro q i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    have hi1 : 2 ^ i ≤ mq q x ∧ mq q x < 2 ^ (i + 1) := hi.2
    have hj1 : 2 ^ j ≤ mq q x ∧ mq q x < 2 ^ (j + 1) := hj.2
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne hij
    rcases hlt with h | h
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      omega
  have hmq_sum : ∀ q ∈ Q,
      (∫⁻ x in V, (mq q x : ℝ≥0∞)) = ∑ j ∈ Finset.range J, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    intro q hq
    let U : Set S := ⋃ j ∈ Finset.range J, Sj j q
    have hU_sub : U ⊆ V := by
      rintro x hx; simp only [U, Set.mem_iUnion] at hx; rcases hx with ⟨_, _, hx'⟩; exact hx'.1
    have hU_eq : ∫⁻ x in V, (mq q x : ℝ≥0∞) = ∫⁻ x in U, (mq q x : ℝ≥0∞) := by
      have hzero : ∀ x ∈ V \ U, (mq q x : ℝ≥0∞) = 0 := by
        rintro x ⟨hxV, hxnot⟩
        have hm0 : mq q x = 0 := by
          by_contra hne
          have hpos : 0 < mq q x := Nat.pos_of_ne_zero hne
          have hltJ : mq q x < 2 ^ J :=
            lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (Finset.card_le_card (hTof_sub q hq))) hJ_gt
          let k := Nat.log 2 (mq q x)
          have hk_lt : k < J := (Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr hltJ
          have hk_ge : 2 ^ k ≤ mq q x := Nat.pow_log_le_self 2 hne
          have hk_ub : mq q x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (mq q x)
          exact hxnot (Set.mem_biUnion (Finset.mem_range.mpr hk_lt) ⟨hxV, hk_ge, hk_ub⟩)
        simp [hm0]
      have hsplit : V = U ∪ (V \ U) := (Set.union_diff_cancel hU_sub).symm
      rw [hsplit, lintegral_union (hV.diff (Finset.measurableSet_biUnion _ fun j _ => hSj_meas j q))
        disjoint_sdiff_self_right]
      have hz : ∫⁻ x in V \ U, (mq q x : ℝ≥0∞) = 0 := by
        exact setLIntegral_zero_of_forall
          (hV.diff (Finset.measurableSet_biUnion _ fun j _ => hSj_meas j q)) hzero
      rw [hz, add_zero]
    rw [hU_eq, lintegral_biUnion_finset (hSj_disj q) (fun j _ => hSj_meas j q)]
  have hsum_swap : ENNReal.ofReal mass₀ ≤
      ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    calc ENNReal.ofReal mass₀
        ≤ ∑ q ∈ Q, ∫⁻ x in V, (mq q x : ℝ≥0∞) := by
            refine hmass.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
            exact lintegral_congr fun x => hmq_eq q x
      _ = ∑ q ∈ Q, ∑ j ∈ Finset.range J, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) :=
            Finset.sum_congr rfl hmq_sum
      _ = ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := Finset.sum_comm
  have hJp : (0 : ℝ) < (J : ℝ) := by positivity
  have hsum_card : ENNReal.ofReal (((Finset.range J).card : ℝ) * (mass₀ / (J : ℝ))) ≤
      ∑ j ∈ Finset.range J, ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞) := by
    rw [Finset.card_range, mul_div_cancel₀ _ hJp.ne']
    exact hsum_swap
  obtain ⟨j, hj_mem, hj_win⟩ := exists_ge_of_sum_ge_ennreal (Finset.range J)
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun j => ∑ q ∈ Q, ∫⁻ x in Sj j q, (mq q x : ℝ≥0∞))
    (by positivity) hsum_card
  refine ⟨j, Sj j, Finset.mem_range.mp hj_mem, fun q _ => hSj_meas j q, ?_, ?_, ?_, ?_⟩
  · intro q hq x hx
    refine ⟨hx.1, ?_⟩
    have hpos : 0 < mq q x := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hx.2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp' := Finset.mem_filter.mp hp
    exact hTof_in q hq p hp'.1 hp'.2.1
  · intro q hq x hx
    have hpos : 0 < mq q x := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hx.2.1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have hp' := Finset.mem_filter.mp hp
    exact tube_angle_close hδ (hTof_in q hq p hp'.1) (n x) hp'.2.2
  · intro q _ A hA
    have hmeas_SA : MeasurableSet (Sj j q ∩ A) := (hSj_meas j q).inter hA
    have h1 : ENNReal.ofReal ((2 : ℝ) ^ j) * volume (Sj j q ∩ A) ≤
        ∫⁻ x in Sj j q ∩ A, (mq q x : ℝ≥0∞) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hmeas_SA fun x hx => ?_
      have hcast : ENNReal.ofReal ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      rw [hcast]
      exact_mod_cast hx.1.2.1
    refine h1.trans ?_
    have h2 : ∫⁻ x in Sj j q ∩ A, (mq q x : ℝ≥0∞) ≤
        ∫⁻ x in Sj j q ∩ A, ∑ p ∈ Tof q, (tb δ p).indicator (1 : S → ℝ≥0∞) x := by
      refine lintegral_mono fun x => ?_
      rw [← hmq_eq q x]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs
      · exact le_rfl
      · exact bot_le
    refine h2.trans ?_
    rw [lintegral_finsetSum (Tof q) (f := fun p x => (tb δ p).indicator (1 : S → ℝ≥0∞) x)
      (fun p _ => measurable_const.indicator (measurableSet_tb δ p))]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [lintegral_indicator_one (measurableSet_tb δ p), Measure.restrict_apply (measurableSet_tb δ p)]
  · refine hj_win.trans (Finset.sum_le_sum fun q _ => ?_)
    rw [← setLIntegral_const]
    refine setLIntegral_mono' (hSj_meas j q) fun x hx => ?_
    have hcast : ENNReal.ofReal (2 * (2 : ℝ) ^ j) = ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
    rw [hcast]
    exact_mod_cast hx.2.2.le

set_option maxHeartbeats 4000000 in
/-- Step 2 of H3: grid of `(ρ/10)`-cubes covering `[-4,4)^3` and dyadic pigeonholing on density
`λ = 2^(-(i+1))`. -/
lemma dyadic_grid_density
    {ρ K mass₁ : ℝ} {I : ℕ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) (hK : 1 ≤ K)
    (hmass₁ : 0 ≤ mass₁) (hI : 1 ≤ I)
    {Q : Finset P} {V : Set S} {Sq : P → Set S}
    (hQbd : ∀ q ∈ Q, ‖q.2‖ ≤ 2)
    (hSq_meas : ∀ q ∈ Q, MeasurableSet (Sq q))
    (hSq_sub : ∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q)
    (hmass : ENNReal.ofReal mass₁ ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q))
    (htail : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤ mass₁ / 2) :
    let s : ℝ := ρ / 10
    let V_K : Set S := ⋃ q ∈ Q, Sq q
    ∃ (lam : ℝ) (G : Finset (ℕ × ℕ × ℕ)),
      0 < lam ∧ lam ≤ 1 / 2 ∧
      let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
        WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      let B : ℕ × ℕ × ℕ → Set S := fun idx =>
        {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
      let W : Set S := ⋃ idx ∈ G, B idx
      Set.PairwiseDisjoint (G : Set (ℕ × ℕ × ℕ)) B ∧
      MeasurableSet W ∧
      ENNReal.ofReal lam * volume W ≤ volume V ∧
      (∀ idx ∈ G, ENNReal.ofReal (lam * s ^ 3) ≤ volume (B idx ∩ V_K) ∧
        volume (B idx ∩ V_K) ≤ ENNReal.ofReal (2 * lam * s ^ 3)) ∧
      ENNReal.ofReal (mass₁ / (2 * (I : ℝ))) ≤
        ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
  classical
  intro s V_K
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let Ng : ℕ := Nat.ceil (8 / s) + 1
  have hNg_ge : 8 / s ≤ (Ng : ℝ) := by
    dsimp [Ng]; push_cast; linarith [Nat.le_ceil (8 / s)]
  have hNg_le : (Ng : ℝ) * s ≤ 9 := by
    dsimp [Ng]; push_cast
    have h1 : (Nat.ceil (8 / s) : ℝ) < 8 / s + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (Nat.ceil (8 / s) : ℝ) + 1 ≤ 8 / s + 2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hs_pos.le
    have h4 : (8 / s + 2) * s = 8 + 2 * s := by field_simp [hs_pos.ne']
    rw [h4] at h3
    dsimp [s] at h3 ⊢; linarith
  let Gall : Finset (ℕ × ℕ × ℕ) := Finset.range Ng ×ˢ (Finset.range Ng ×ˢ Finset.range Ng)
  let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
    WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
  let B : ℕ × ℕ × ℕ → Set S := fun idx =>
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
  have hB_meas : ∀ idx, MeasurableSet (B idx) := fun idx => measurableSet_cube_Ico (x₀ idx) s
  have hB_vol : ∀ idx, volume (B idx) = ENNReal.ofReal (s ^ 3) := fun idx =>
    volume_cube_Ico (x₀ idx) hs_pos.le
  have hB_disj : Set.PairwiseDisjoint (Gall : Set (ℕ × ℕ × ℕ)) B := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    apply hab
    have hcoord : ∀ (k₁ k₂ : ℕ) (v : ℝ),
        v ∈ Ico (-4 + (k₁ : ℝ) * s) (-4 + (k₁ : ℝ) * s + s) →
        v ∈ Ico (-4 + (k₂ : ℝ) * s) (-4 + (k₂ : ℝ) * s + s) → k₁ = k₂ := by
      intro k₁ k₂ v h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        have := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [h1.2, h2.1]
      · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        have := mul_le_mul_of_nonneg_right hle hs_pos.le
        linarith [h2.2, h1.1]
    have hc0 : a.1 = b.1 := hcoord a.1 b.1 (x 0) (by simpa [B, x₀] using hxa 0) (by simpa [B, x₀] using hxb 0)
    have hc1 : a.2.1 = b.2.1 := hcoord a.2.1 b.2.1 (x 1) (by simpa [B, x₀] using hxa 1) (by simpa [B, x₀] using hxb 1)
    have hc2 : a.2.2 = b.2.2 := hcoord a.2.2 b.2.2 (x 2) (by simpa [B, x₀] using hxa 2) (by simpa [B, x₀] using hxb 2)
    ext <;> assumption
  have hcov_tb : ∀ q ∈ Q, tb (ρ / 4) q ⊆ ⋃ idx ∈ Gall, B idx := by
    intro q hq x ⟨t, ht, hdist⟩
    have hx_norm : ‖x‖ < 4 := by
      have h1 : ‖x - (q.2 + t • (q.1 : S))‖ ≤ ρ / 4 := by rwa [← dist_eq_norm]
      have h2 : ‖q.2 + t • (q.1 : S)‖ ≤ 3 := by
        calc ‖q.2 + t • (q.1 : S)‖ ≤ ‖q.2‖ + ‖t • (q.1 : S)‖ := norm_add_le _ _
          _ ≤ 2 + |t| * 1 := by rw [norm_smul, Real.norm_eq_abs, show ‖(q.1 : S)‖ = 1 by simp]; linarith [hQbd q hq]
          _ = 2 + t := by rw [abs_of_nonneg ht.1, mul_one]
          _ ≤ 3 := by linarith [ht.2]
      have h3 : ‖x‖ ≤ ‖x - (q.2 + t • (q.1 : S))‖ + ‖q.2 + t • (q.1 : S)‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - (q.2 + t • (q.1 : S))) (q.2 + t • (q.1 : S))
      linarith
    have hxi : ∀ i : Fin 3, -4 ≤ x i ∧ x i < 4 := fun i => by
      have habs : |x i| < 4 := lt_of_le_of_lt (PiLp.norm_apply_le x i) hx_norm
      exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2⟩
    let k (i : Fin 3) : ℕ := Nat.floor ((x i + 4) / s)
    have hk_lt : ∀ i : Fin 3, k i < Ng := fun i => by
      have h1 : ((k i : ℕ) : ℝ) ≤ (x i + 4) / s := Nat.floor_le (div_nonneg (by linarith [(hxi i).1]) hs_pos.le)
      have h2 : (x i + 4) / s < 8 / s := div_lt_div_of_pos_right (by linarith [(hxi i).2]) hs_pos
      have h3 : ((k i : ℕ) : ℝ) < (Ng : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hNg_ge)
      exact_mod_cast h3
    have hk_mem : ∀ i : Fin 3, x i ∈ Ico (-4 + (k i : ℝ) * s) (-4 + (k i : ℝ) * s + s) := fun i => by
      have hfl : ((k i : ℕ) : ℝ) ≤ (x i + 4) / s := Nat.floor_le (div_nonneg (by linarith [(hxi i).1]) hs_pos.le)
      have hlt : (x i + 4) / s < ((k i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := mul_le_mul_of_nonneg_right hfl hs_pos.le
      have h2 := mul_lt_mul_of_pos_right hlt hs_pos
      rw [div_mul_cancel₀ _ hs_pos.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    refine Set.mem_iUnion₂.mpr ⟨(k 0, k 1, k 2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hk_lt 0),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hk_lt 1), Finset.mem_range.mpr (hk_lt 2)⟩⟩, ?_⟩
    intro i; fin_cases i
    · simpa [x₀] using hk_mem 0
    · simpa [x₀] using hk_mem 1
    · simpa [x₀] using hk_mem 2
  have hVK_meas : MeasurableSet V_K := Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq
  have hVK_sub_V : V_K ⊆ V := by
    rintro x hx; simp only [V_K, Set.mem_iUnion] at hx; rcases hx with ⟨q, hq, hxq⟩; exact (hSq_sub q hq hxq).1
  let Gtail : Finset (ℕ × ℕ × ℕ) :=
    Gall.filter fun idx => volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
  let Gi (i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    Gall.filter fun idx =>
      ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) * s ^ 3) < volume (B idx ∩ V_K) ∧
      volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ)) * s ^ 3)
  have hGall_part : ∀ idx ∈ Gall, idx ∈ Gtail ∨ ∃ i ∈ Finset.range I, idx ∈ Gi i := by
    intro idx hidx
    by_cases ht : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hidx, ht⟩)
    · right
      push Not at ht
      have hle0 : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(0 : ℝ)) * s ^ 3) := by
        simp only [neg_zero, Real.rpow_zero, one_mul, ← hB_vol idx]
        exact measure_mono Set.inter_subset_left
      let S_idx : Finset ℕ := (Finset.range (I + 1)).filter fun k =>
        volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ)) * s ^ 3)
      have h0_mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hle0⟩
      let i := S_idx.max' ⟨0, h0_mem⟩
      have hi_mem : i ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
      have hi_le : volume (B idx ∩ V_K) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(i : ℝ)) * s ^ 3) :=
        (Finset.mem_filter.mp hi_mem).2
      have hi_lt : i < I := by
        have hleI : i ≤ I := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
        refine lt_of_le_of_ne hleI fun heq => ?_
        rw [heq] at hi_le
        exact not_lt_of_ge hi_le ht
      have hi_gt : ENNReal.ofReal ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) * s ^ 3) < volume (B idx ∩ V_K) := by
        by_contra hnot; push Not at hnot
        have hmem1 : i + 1 ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have hle1 : i + 1 ≤ i := Finset.le_max' S_idx (i + 1) hmem1
        omega
      exact ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_filter.mpr ⟨hidx, hi_gt, hi_le⟩⟩
  have hSq_decomp : ∀ q ∈ Q,
      volume (Sq q) ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
        ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    intro q hq
    have hsub : Sq q ⊆ (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ∪
        ⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
      intro x hx
      have hxG : x ∈ ⋃ idx ∈ Gall, B idx := hcov_tb q hq (hSq_sub q hq hx).2
      simp only [Set.mem_iUnion] at hxG
      rcases hxG with ⟨idx, hidx, hxB⟩
      rcases hGall_part idx hidx with ht | ⟨i, hi, hgi⟩
      · exact Or.inl ⟨hx, Set.mem_biUnion ht hxB⟩
      · exact Or.inr (Set.mem_biUnion hi ⟨hx, Set.mem_biUnion hgi hxB⟩)
    calc volume (Sq q)
        ≤ volume ((Sq q ∩ ⋃ idx ∈ Gtail, B idx) ∪
            ⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) := measure_mono hsub
      _ ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
            volume (⋃ i ∈ Finset.range I, (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) := measure_union_le _ _
      _ ≤ volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
            ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) :=
            add_le_add le_rfl (measure_biUnion_finset_le _ _)
  have htail_vol : ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤
      ENNReal.ofReal (mass₁ / 2) := by
    have hstep : ∀ q ∈ Q, volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤
        ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) := by
      intro q hq
      have h1 : volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) ≤ volume (V_K ∩ ⋃ idx ∈ Gtail, B idx) :=
        measure_mono (Set.inter_subset_inter_left _ (Set.subset_biUnion_of_mem hq))
      have h2 : V_K ∩ ⋃ idx ∈ Gtail, B idx = ⋃ idx ∈ Gtail, (B idx ∩ V_K) := by
        rw [Set.inter_iUnion₂]; exact Set.iUnion₂_congr fun idx _ => Set.inter_comm _ _
      rw [h2] at h1
      calc volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)
          ≤ volume (⋃ idx ∈ Gtail, (B idx ∩ V_K)) := h1
        _ ≤ ∑ idx ∈ Gtail, volume (B idx ∩ V_K) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _idx ∈ Gtail, ENNReal.ofReal ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3) :=
              Finset.sum_le_sum fun idx hidx => (Finset.mem_filter.mp hidx).2
        _ = ENNReal.ofReal ((Gtail.card : ℝ) * ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hcard : (Gtail.card : ℝ) ≤ (Ng : ℝ) ^ 3 := by
                have hle : Gtail.card ≤ Gall.card := Finset.card_le_card (Finset.filter_subset _ _)
                have heq : Gall.card = Ng ^ 3 := by
                  simp [Gall, Finset.card_product, Finset.card_range]; ring
                exact_mod_cast hle.trans_eq heq
              have hprod : (Gtail.card : ℝ) * s ^ 3 ≤ 729 := by
                calc (Gtail.card : ℝ) * s ^ 3 ≤ (Ng : ℝ) ^ 3 * s ^ 3 :=
                      mul_le_mul_of_nonneg_right hcard (by positivity)
                  _ = ((Ng : ℝ) * s) ^ 3 := by ring
                  _ ≤ 9 ^ 3 := pow_le_pow_left₀ (by positivity) hNg_le 3
                  _ = 729 := by norm_num
              calc (Gtail.card : ℝ) * ((2 : ℝ) ^ (-(I : ℝ)) * s ^ 3)
                  = ((Gtail.card : ℝ) * s ^ 3) * (2 : ℝ) ^ (-(I : ℝ)) := by ring
                _ ≤ 729 * (2 : ℝ) ^ (-(I : ℝ)) :=
                    mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (by norm_num) _)
    calc ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)
        ≤ ∑ _q ∈ Q, ENNReal.ofReal (2 * K) * ENNReal.ofReal (729 * (2 : ℝ) ^ (-(I : ℝ))) :=
            Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl (hstep q hq)
      _ = ENNReal.ofReal (2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
      _ ≤ ENNReal.ofReal (mass₁ / 2) := ENNReal.ofReal_le_ofReal htail
  have hmain_sum : ENNReal.ofReal (mass₁ / 2) ≤
      ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    have hcomb : ENNReal.ofReal mass₁ ≤ ENNReal.ofReal (mass₁ / 2) +
        ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
      calc ENNReal.ofReal mass₁
          ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q) := hmass
        _ ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) *
              (volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx) +
              ∑ i ∈ Finset.range I, volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx)) :=
              Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl (hSq_decomp q hq)
        _ = (∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gtail, B idx)) +
              ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
              simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
              rw [Finset.sum_comm]
        _ ≤ ENNReal.ofReal (mass₁ / 2) +
              ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) :=
              add_le_add htail_vol le_rfl
    have hsplit : ENNReal.ofReal mass₁ = ENNReal.ofReal (mass₁ / 2) + ENNReal.ofReal (mass₁ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit] at hcomb
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hcomb
  have hIp : (0 : ℝ) < (I : ℝ) := by positivity
  have hsum_card : ENNReal.ofReal (((Finset.range I).card : ℝ) * (mass₁ / (2 * (I : ℝ)))) ≤
      ∑ i ∈ Finset.range I, ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx) := by
    rw [Finset.card_range]
    have heq : (I : ℝ) * (mass₁ / (2 * (I : ℝ))) = mass₁ / 2 := by field_simp [hIp.ne']
    rw [heq]; exact hmain_sum
  obtain ⟨i, hi_mem, hi_win⟩ := exists_ge_of_sum_ge_ennreal (Finset.range I)
    (Finset.nonempty_range_iff.mpr (by omega))
    (fun i => ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ Gi i, B idx))
    (by positivity) hsum_card
  let lam : ℝ := (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by norm_num) _
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp [lam]
    have h1 : (-((i + 1 : ℕ) : ℝ)) ≤ -1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
    calc (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have h2lam : 2 * lam = (2 : ℝ) ^ (-(i : ℝ)) := by
    dsimp [lam]
    have h1 : (-(i : ℝ)) = 1 + (-((i + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [h1, Real.rpow_add (by norm_num), Real.rpow_one]
  have hGi_sub : Gi i ⊆ Gall := Finset.filter_subset _ _
  have hGi_disj : Set.PairwiseDisjoint (Gi i : Set (ℕ × ℕ × ℕ)) B := hB_disj.subset hGi_sub
  refine ⟨lam, Gi i, hlam_pos, hlam_le, hGi_disj,
    Finset.measurableSet_biUnion (Gi i) (fun idx _ => hB_meas idx), ?_, ?_, hi_win⟩
  · -- lam * volume W ≤ volume V
    have hvolW : volume (⋃ idx ∈ Gi i, B idx) = ∑ idx ∈ Gi i, ENNReal.ofReal (s ^ 3) := by
      rw [measure_biUnion_finset hGi_disj (fun idx _ => hB_meas idx)]
      exact Finset.sum_congr rfl fun idx _ => hB_vol idx
    have hdisj_inter : Set.PairwiseDisjoint (Gi i : Set (ℕ × ℕ × ℕ)) (fun idx => B idx ∩ V_K) :=
      hGi_disj.mono fun idx => Set.inter_subset_left
    have hsubV : (⋃ idx ∈ Gi i, (B idx ∩ V_K)) ⊆ V := by
      rintro x hx; simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨_, _, _, hxK⟩; exact hVK_sub_V hxK
    calc ENNReal.ofReal lam * volume (⋃ idx ∈ Gi i, B idx)
        = ∑ idx ∈ Gi i, ENNReal.ofReal (lam * s ^ 3) := by
            rw [hvolW, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_mul hlam_pos.le).symm
      _ ≤ ∑ idx ∈ Gi i, volume (B idx ∩ V_K) :=
            Finset.sum_le_sum fun idx hidx => (Finset.mem_filter.mp hidx).2.1.le
      _ = volume (⋃ idx ∈ Gi i, (B idx ∩ V_K)) :=
            (measure_biUnion_finset hdisj_inter (fun idx _ => (hB_meas idx).inter hVK_meas)).symm
      _ ≤ volume V := measure_mono hsubV
  · intro idx hidx
    have hf := (Finset.mem_filter.mp hidx).2
    exact ⟨hf.1.le, by rw [h2lam]; exact hf.2⟩

set_option maxHeartbeats 4000000 in
/-- Step 3 of H3: heavy-tube filtering `Q_final`, `NC` at scale `ρ`, and two-case closure via
`hstr` (Case 1: `K * lam ≤ ρ ^ (-η₂ / 2)`) or `hab` (Case 2: `K * lam > ρ ^ (-η₂ / 2)`). -/
lemma dyadic_grid_closure
    {δ ρ ε₂ ε' ε'' η η₁ η₂ μ C K lam : ℝ} {J I : ℕ}
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4)
    (hC : 0 < C) (hη : 0 < η) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hμ : 0 < μ)
    (hK : 1 ≤ K) (hlam_pos : 0 < lam) (_hlam_le : lam ≤ 1 / 2) (hJ : 1 ≤ J) (hI : 1 ≤ I)
    {T Q : Finset P} {V : Set S} {n : S → D} {Tof : P → Finset P}
    {Sq : P → Set S} {G : Finset (ℕ × ℕ × ℕ)}
    (hnc : NC δ η T V) (hQsub : Q ⊆ T)
    (hQsep : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ρ ≤ dist (a.1 : S) (b.1 : S) ∨ ρ ≤ dist a.2 b.2)
    (hQcard : (Q.card : ℝ) ≤ δ ^ (-μ) / ρ ^ 2)
    (hTof_sub : ∀ q ∈ Q, Tof q ⊆ T)
    (hTof_disj : Set.PairwiseDisjoint (Q : Set P) Tof)
    (hTof_in : ∀ q ∈ Q, ∀ p ∈ Tof q, tb δ p ⊆ tb (ρ / 4) q)
    (hTof_heavy : ∀ q ∈ Q, (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)) ≤ ((Tof q).card : ℝ))
    (hSq_meas : ∀ q ∈ Q, MeasurableSet (Sq q))
    (hSq_sub : ∀ q ∈ Q, Sq q ⊆ V ∩ tb (ρ / 4) q)
    (hSq_ang : ∀ q ∈ Q, ∀ x ∈ Sq q, |⟪(q.1 : S), (n x : S)⟫| ≤ 2 * ρ)
    (hSq_mult : ∀ q ∈ Q, ∀ A, MeasurableSet A →
      ENNReal.ofReal K * volume (Sq q ∩ A) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ A)))
    (hG_disj : Set.PairwiseDisjoint (G : Set (ℕ × ℕ × ℕ)) (fun idx =>
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}))
    (hV_lb : ENNReal.ofReal lam * volume (⋃ idx ∈ G,
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤ volume V)
    (hB_dens : ∀ idx ∈ G,
      let s := ρ / 10
      let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
      let B := {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}
      volume (B ∩ ⋃ q ∈ Q, Sq q) ≤ ENNReal.ofReal (2 * lam * s ^ 3))
    (hW_mass : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / (2 * (I : ℝ))) ≤
      ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ ⋃ idx ∈ G,
        let s := ρ / 10
        let x₀ : S := WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
        {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}))
    (hloc : ∀ q ∈ Q, ∀ A, MeasurableSet A →
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume (tb δ p ∩ A) →
      ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume A)
    (hab : ∀ Q' ⊆ Q, ∀ W, NC ρ η₁ Q' W → ENNReal.ofReal (C * ρ ^ ε') ≤ volume W)
    (hstr : ∀ Q' ⊆ Q, ∀ W, NC ρ η₂ Q' W → SP ρ η₂ Q' W → ENNReal.ofReal (C * ρ ^ ε₂) ≤ volume W)
    (hnum_loc : 24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ) ≤ 1)
    (hnum_card1 : δ ^ (-μ) ≤ ρ ^ (-η₁)) (hnum_card2 : δ ^ (-μ) ≤ ρ ^ (-η₂))
    (hnum_wolff1 : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η₁))
    (hnum_wolff2 : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η₂))
    (hnum_shade1 : ρ ^ η₁ ≤ δ ^ (3 * η + 2 * μ) / 800)
    (hnum_shade2 : ρ ^ η₂ ≤ δ ^ (3 * η + 2 * μ) / 800)
    (hnum_ang : 2 * ρ ≤ ρ ^ (1 - η₂))
    (hnum_sp : 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ) ≤ 1)
    (hnum_case1 : δ ^ ε'' ≤ 4 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * ρ ^ ε₂)
    (hnum_case2 : δ ^ ε'' ≤ 8 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) * ρ ^ ε') :
    ENNReal.ofReal (δ ^ ε'') ≤ volume V := by
  classical
  let s : ℝ := ρ / 10
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let x₀ : ℕ × ℕ × ℕ → S := fun idx =>
    WithLp.toLp 2 ![-4 + (idx.1 : ℝ) * s, -4 + (idx.2.1 : ℝ) * s, -4 + (idx.2.2 : ℝ) * s]
  let B : ℕ × ℕ × ℕ → Set S := fun idx =>
    {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ idx i) (x₀ idx i + s)}
  let W : Set S := ⋃ idx ∈ G, B idx
  have hB_meas : ∀ idx, MeasurableSet (B idx) := fun idx => measurableSet_cube_Ico (x₀ idx) s
  have hB_vol : ∀ idx, volume (B idx) = ENNReal.ofReal (s ^ 3) := fun idx =>
    volume_cube_Ico (x₀ idx) hs_pos.le
  have hW_meas : MeasurableSet W := Finset.measurableSet_biUnion G fun idx _ => hB_meas idx
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hnc.2.1.card_pos
  have hJp : (0 : ℝ) < (J : ℝ) := by positivity
  have hIp : (0 : ℝ) < (I : ℝ) := by positivity
  have hKpos : 0 < K := by linarith
  let mass_W : ℝ := (T.card : ℝ) * (δ ^ η * δ ^ 2) / (6e12 * (J : ℝ) * (I : ℝ))
  have hmassW_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / (2 * (I : ℝ)) = mass_W := by
    dsimp [mass_W]; field_simp [hJp.ne', hIp.ne']; ring
  have hW_mass' : ENNReal.ofReal mass_W ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
    rw [← hmassW_eq]; exact hW_mass
  have hQne : Q.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hW_mass'
    have hpos : 0 < mass_W := by dsimp [mass_W]; positivity
    have hlt : (0 : ℝ≥0∞) < ENNReal.ofReal mass_W := ENNReal.ofReal_pos.mpr hpos
    exact not_lt_of_ge hW_mass' hlt
  have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQne.card_pos
  -- Upper bound on |Tof q| for all q ∈ Q via CWA on tb (ρ/4) q
  have hTof_ub : ∀ q ∈ Q, ((Tof q).card : ℝ) ≤ δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
    intro q hq
    obtain ⟨U, y₀, hpr⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hw := hnc.2.2.2.2.2.1 U y₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) (Tof q) (hTof_sub q hq)
      (fun p hp => (hTof_in q hq p hp).trans hpr)
    have hvol : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    have h1 : δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) ≤ δ ^ (-η) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hδpos.le _)
    exact hw.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  -- Filter Q to heavy tubes Q_final
  let thresh : ℝ := mass_W / (4 * K * (Q.card : ℝ))
  let Q_final : Finset P := Q.filter fun q => ENNReal.ofReal thresh ≤ volume (Sq q ∩ W)
  have hQf_sub : Q_final ⊆ Q := Finset.filter_subset _ _
  have hQf_mass : ENNReal.ofReal (mass_W / 2) ≤
      ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := by
    have hsplit : ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) =
        (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
        (∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; ext q; simp [Q_final]; tauto
    have hlow : ∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) ≤
        ENNReal.ofReal (mass_W / 2) := by
      calc ∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)
          ≤ ∑ _q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * ENNReal.ofReal thresh := by
              refine Finset.sum_le_sum fun q hq => mul_le_mul' le_rfl ?_
              have hnot : ¬ ENNReal.ofReal thresh ≤ volume (Sq q ∩ W) := by
                simp only [Finset.mem_sdiff, Q_final, Finset.mem_filter] at hq
                exact fun h => hq.2 ⟨hq.1, h⟩
              exact le_of_not_ge hnot
        _ = ENNReal.ofReal (((Q \ Q_final).card : ℝ) * (2 * K * thresh)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (mass_W / 2) := by
              apply ENNReal.ofReal_le_ofReal
              have hle : ((Q \ Q_final).card : ℝ) ≤ (Q.card : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.sdiff_subset
              have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * K * thresh by dsimp [thresh, mass_W]; positivity)
              have heq : (Q.card : ℝ) * (2 * K * thresh) = mass_W / 2 := by
                dsimp [thresh]; field_simp [hQpos.ne', hKpos.ne']; ring
              linarith
    have hcomb : ENNReal.ofReal mass_W ≤
        (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) + ENNReal.ofReal (mass_W / 2) := by
      calc ENNReal.ofReal mass_W
          ≤ ∑ q ∈ Q, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hW_mass'
        _ = (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
            (∑ q ∈ Q \ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) := hsplit
        _ ≤ (∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)) +
            ENNReal.ofReal (mass_W / 2) := add_le_add le_rfl hlow
    have hsp : ENNReal.ofReal mass_W = ENNReal.ofReal (mass_W / 2) + ENNReal.ofReal (mass_W / 2) := by
      rw [← ENNReal.ofReal_add (by dsimp [mass_W]; positivity) (by dsimp [mass_W]; positivity)]
      congr 1; ring
    rw [hsp] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  have hQf_ne : Q_final.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; rw [hemp, Finset.sum_empty] at hQf_mass
    have hpos : 0 < mass_W / 2 := by dsimp [mass_W]; positivity
    exact not_lt_of_ge hQf_mass (ENNReal.ofReal_pos.mpr hpos)
  -- For every q ∈ Q_final, local mass threshold holds, so hloc applies
  have hQf_loc_mass : ∀ q ∈ Q_final,
      ENNReal.ofReal (δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2) ≤
        ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := by
    intro q hq
    have hqQ : q ∈ Q := hQf_sub hq
    have hvol_ge : ENNReal.ofReal thresh ≤ volume (Sq q ∩ W) := (Finset.mem_filter.mp hq).2
    have h1 : ENNReal.ofReal (K * thresh) ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := by
      calc ENNReal.ofReal (K * thresh)
          = ENNReal.ofReal K * ENNReal.ofReal thresh := ENNReal.ofReal_mul hKpos.le
        _ ≤ ENNReal.ofReal K * volume (Sq q ∩ W) := mul_le_mul' le_rfl hvol_ge
        _ ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := hSq_mult q hqQ W hW_meas
    refine (ENNReal.ofReal_le_ofReal ?_).trans h1
    have hKt : K * thresh = (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (Q.card : ℝ)) := by
      dsimp [thresh, mass_W]; field_simp [hKpos.ne', hJp.ne', hIp.ne', hQpos.ne']; ring
    rw [hKt]
    have hdivQ : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (δ ^ (-μ) / ρ ^ 2)) ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (Q.card : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left hQcard (by positivity)
    refine le_trans ?_ hdivQ
    have hTof_le := hTof_ub q hqQ
    have hstep1 : δ ^ (3 * η + 2 * μ) * ((Tof q).card : ℝ) * δ ^ 2 ≤
        δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2 := by
      have h1a := mul_le_mul_of_nonneg_left hTof_le (Real.rpow_nonneg hδpos.le (3 * η + 2 * μ))
      exact mul_le_mul_of_nonneg_right h1a (sq_nonneg _)
    refine hstep1.trans ?_
    have hrhs_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (24e12 * (J : ℝ) * (I : ℝ) * (δ ^ (-μ) / ρ ^ 2)) =
        (1 / (24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ))) *
          (δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2) := by
      have hinv1 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
      have hinv2 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
      have hsum1 : δ ^ (3 * η + 2 * μ) = δ ^ η * δ ^ η * δ ^ η * δ ^ μ * δ ^ μ := by
        rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
        congr 1; ring
      have hsum2 : δ ^ (η + μ) = δ ^ η * δ ^ μ := Real.rpow_add hδpos η μ
      rw [hinv1, hinv2, hsum1, hsum2]
      have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      have hp2 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      field_simp [hJp.ne', hIp.ne', hρpos.ne', hp1, hp2]
    rw [hrhs_eq]
    have hge1 : 1 ≤ 1 / (24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ)) :=
      (one_le_div (by positivity)).mpr hnum_loc
    have hnn : 0 ≤ δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2 := by positivity
    calc δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2
        = 1 * (δ ^ (3 * η + 2 * μ) * (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * δ ^ 2) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hge1 hnn
  have hQf_loc : ∀ q ∈ Q_final,
      ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume (Sq q ∩ W) := fun q hq =>
    hloc q (hQf_sub hq) (Sq q ∩ W) ((hSq_meas q (hQf_sub hq)).inter hW_meas) (hQf_loc_mass q hq)
  -- Lower bound on |Q_final|
  have hQf_card_lb : δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2) ≤ (Q_final.card : ℝ) := by
    have hub_each : ∀ q ∈ Q_final,
        ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) ≤
          ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
      intro q hq
      have h1 : ENNReal.ofReal K * volume (Sq q ∩ W) ≤
          ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
        calc ENNReal.ofReal K * volume (Sq q ∩ W)
            ≤ ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) := hSq_mult q (hQf_sub hq) W hW_meas
          _ ≤ ∑ _p ∈ Tof q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδhalf p)
          _ = ENNReal.ofReal (((Tof q).card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                have := mul_le_mul_of_nonneg_right (hTof_ub q (hQf_sub hq)) (by positivity : 0 ≤ 8 * δ ^ 2)
                linarith
      calc ENNReal.ofReal (2 * K) * volume (Sq q ∩ W)
          = ENNReal.ofReal 2 * (ENNReal.ofReal K * volume (Sq q ∩ W)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
              mul_le_mul' le_rfl h1
        _ = ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hsum_ub : ENNReal.ofReal (mass_W / 2) ≤
        ENNReal.ofReal ((Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
      calc ENNReal.ofReal (mass_W / 2)
          ≤ ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hQf_mass
        _ ≤ ∑ _q ∈ Q_final, ENNReal.ofReal (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
              Finset.sum_le_sum hub_each
        _ = ENNReal.ofReal ((Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
    have hreal : mass_W / 2 ≤ (Q_final.card : ℝ) * (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum_ub
    have hden_pos : 0 < 16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have heq : (mass_W / 2) / (16 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) =
        δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2) := by
      dsimp [mass_W]
      have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
      have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
      rw [hinv, h2e]
      have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
      field_simp [hJp.ne', hIp.ne', hρpos.ne', hTpos.ne', hδpos.ne', hp1]; ring
    have hdiv := (div_le_iff₀ hden_pos).mpr hreal
    rw [heq] at hdiv
    exact (div_le_iff₀ (by positivity)).mp hdiv
  -- Shared NC verification for any η' ∈ {η₁, η₂}
  have hNC_of : ∀ {η' : ℝ}, 0 < η' → δ ^ (-μ) ≤ ρ ^ (-η') →
      (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) ≤ ρ ^ (-η') →
      ρ ^ η' ≤ δ ^ (3 * η + 2 * μ) / 800 → NC ρ η' Q_final W := by
    intro η' hη' hcard' hwolff' hshade'
    refine ⟨hW_meas, hQf_ne, fun q hq => hnc.2.2.1 q (hQsub (hQf_sub hq)),
      fun a ha b hb hne => hQsep a (hQf_sub ha) b (hQf_sub hb) hne, ?_, ?_, ?_⟩
    · have hle : (Q_final.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast Finset.card_le_card hQf_sub
      exact hle.trans (hQcard.trans (div_le_div_of_nonneg_right hcard' (sq_nonneg _)))
    · -- Wolff bound for Q_final
      intro U y₀ a b c ha hb hc Q' hQ'sub hQ'in
      let T' : Finset P := Q'.biUnion Tof
      have hT'_sub : T' ⊆ T := by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
        exact hTof_sub q (hQf_sub (hQ'sub hq)) hpq
      have hT'_in : ∀ p ∈ T', tb δ p ⊆ prism U y₀ a b c := by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hpq⟩
        have h1 : tb δ p ⊆ tb (ρ / 4) q := hTof_in q (hQf_sub (hQ'sub hq)) p hpq
        have h2 : tb (ρ / 4) q ⊆ tb ρ q := fun x ⟨t, ht, hd⟩ => ⟨t, ht, hd.trans (by linarith)⟩
        exact h1.trans (h2.trans (hQ'in q hq))
      have hwT := hnc.2.2.2.2.2.1 U y₀ a b c ha hb hc T' hT'_sub hT'_in
      have hT'_card : (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) ≤
          (T'.card : ℝ) := by
        have hdisj : Set.PairwiseDisjoint (Q' : Set P) Tof :=
          hTof_disj.subset (hQ'sub.trans hQf_sub)
        have hcard_eq : T'.card = ∑ q ∈ Q', (Tof q).card := Finset.card_biUnion hdisj
        have hcast : (T'.card : ℝ) = ∑ q ∈ Q', ((Tof q).card : ℝ) := by exact_mod_cast hcard_eq
        rw [hcast]
        calc (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)))
            = ∑ _q ∈ Q', ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ Q', ((Tof q).card : ℝ) :=
                Finset.sum_le_sum fun q hq => hTof_heavy q (hQf_sub (hQ'sub hq))
      have hchain : (Q'.card : ℝ) * ((T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2))) ≤
          δ ^ (-η) * (a * b * c) * (T.card : ℝ) := hT'_card.trans hwT
      have hQ'_ub : (Q'.card : ℝ) ≤ (49e12 * δ ^ (-2 * η - μ) / ρ ^ 2) * (a * b * c) := by
        have hpos_m : 0 < (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-μ) / ρ ^ 2)) := by positivity
        have h1 := (le_div_iff₀ hpos_m).mpr hchain
        refine h1.trans_eq ?_
        have hinv1 : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le _
        have hinv2 : δ ^ (-μ) = (δ ^ μ)⁻¹ := Real.rpow_neg hδpos.le _
        have hinv3 : δ ^ (-2 * η - μ) = (δ ^ η)⁻¹ * (δ ^ η)⁻¹ * (δ ^ μ)⁻¹ := by
          rw [← Real.rpow_neg hδpos.le, ← Real.rpow_neg hδpos.le, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
          congr 1; ring
        rw [hinv1, hinv2, hinv3]
        have hp1 : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        have hp2 : δ ^ μ ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        field_simp [hTpos.ne', hρpos.ne', hp1, hp2]
      have hstep_qf : 49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 ≤ ρ ^ (-η') * (Q_final.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hQf_card_lb
          (show 0 ≤ (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) by positivity)
        have heq : (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) *
            (δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2)) =
            49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 := by
          have hadd : δ ^ (-4 * η - μ) * δ ^ (2 * η) = δ ^ (-2 * η - μ) := by
            rw [← Real.rpow_add hδpos]; congr 1; ring
          calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) *
                (δ ^ (2 * η) / (192e12 * (J : ℝ) * (I : ℝ) * ρ ^ 2))
              = (49e12 * (δ ^ (-4 * η - μ) * δ ^ (2 * η)) / ρ ^ 2) *
                ((192e12 * (J : ℝ) * (I : ℝ)) / (192e12 * (J : ℝ) * (I : ℝ))) := by ring
            _ = 49e12 * δ ^ (-2 * η - μ) / ρ ^ 2 := by
                rw [hadd, div_self (by positivity), mul_one]
        rw [heq] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hwolff' (Nat.cast_nonneg _))
      calc (Q'.card : ℝ) ≤ (49e12 * δ ^ (-2 * η - μ) / ρ ^ 2) * (a * b * c) := hQ'_ub
        _ ≤ (ρ ^ (-η') * (Q_final.card : ℝ)) * (a * b * c) :=
              mul_le_mul_of_nonneg_right hstep_qf (by positivity)
        _ = ρ ^ (-η') * (a * b * c) * (Q_final.card : ℝ) := by ring
    · -- Shading for q ∈ Q_final via volume_tb_inter_cube_le
      intro q hq
      let Gq : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => (B idx ∩ Sq q).Nonempty
      have hGq_sub_tb : ∀ idx ∈ Gq, B idx ⊆ tb ρ q := by
        intro idx hidx
        rcases (Finset.mem_filter.mp hidx).2 with ⟨y, hyB, hyS⟩
        exact cube_hits_tb_subset hρpos q (x₀ idx) ⟨y, (hSq_sub q (hQf_sub hq) hyS).2, hyB⟩
      have hGq_vol : ENNReal.ofReal ((Gq.card : ℝ) * s ^ 3) ≤ volume (tb ρ q ∩ W) := by
        have hdisj : Set.PairwiseDisjoint (Gq : Set (ℕ × ℕ × ℕ)) B :=
          hG_disj.subset (Finset.filter_subset _ _)
        have hsub : (⋃ idx ∈ Gq, B idx) ⊆ tb ρ q ∩ W := by
          rintro x hx; simp only [Set.mem_iUnion] at hx
          rcases hx with ⟨idx, hidx, hxB⟩
          exact ⟨hGq_sub_tb idx hidx hxB, Set.mem_biUnion (Finset.filter_subset _ _ hidx) hxB⟩
        calc ENNReal.ofReal ((Gq.card : ℝ) * s ^ 3)
            = ∑ _idx ∈ Gq, ENNReal.ofReal (s ^ 3) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ = ∑ idx ∈ Gq, volume (B idx) := Finset.sum_congr rfl fun idx _ => (hB_vol idx).symm
          _ = volume (⋃ idx ∈ Gq, B idx) :=
                (measure_biUnion_finset hdisj fun idx _ => hB_meas idx).symm
          _ ≤ volume (tb ρ q ∩ W) := measure_mono hsub
      have hmass_ub : ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W)) ≤
          ENNReal.ofReal (((Tof q).card : ℝ) * ((Gq.card : ℝ) * (8 * s * δ ^ 2))) := by
        have hcover : Sq q ∩ W ⊆ ⋃ idx ∈ Gq, B idx := by
          rintro x ⟨hxS, hxW⟩
          simp only [W, Set.mem_iUnion] at hxW
          rcases hxW with ⟨idx, hidx, hxB⟩
          exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hidx, ⟨x, hxB, hxS⟩⟩) hxB
        calc ∑ p ∈ Tof q, volume (tb δ p ∩ (Sq q ∩ W))
            ≤ ∑ p ∈ Tof q, volume (⋃ idx ∈ Gq, (tb δ p ∩ B idx)) := by
                refine Finset.sum_le_sum fun p _ => measure_mono ?_
                rintro x ⟨hxp, hxSW⟩
                rcases Set.mem_iUnion₂.mp (hcover hxSW) with ⟨idx, hidx, hxB⟩
                exact Set.mem_biUnion hidx ⟨hxp, hxB⟩
          _ ≤ ∑ p ∈ Tof q, ∑ idx ∈ Gq, volume (tb δ p ∩ B idx) :=
                Finset.sum_le_sum fun p _ => measure_biUnion_finset_le _ _
          _ ≤ ∑ _p ∈ Tof q, ∑ _idx ∈ Gq, ENNReal.ofReal (8 * s * δ ^ 2) :=
                Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun idx _ =>
                  volume_tb_inter_cube_le hδpos hs_pos p (x₀ idx)
          _ = ENNReal.ofReal (((Tof q).card : ℝ) * ((Gq.card : ℝ) * (8 * s * δ ^ 2))) := by
                simp only [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((hQf_loc_mass q hq).trans hmass_ub)
      have hTof_pos : (0 : ℝ) < ((Tof q).card : ℝ) :=
        lt_of_lt_of_le (by positivity) (hTof_heavy q (hQf_sub hq))
      have hGq_lb : δ ^ (3 * η + 2 * μ) / (8 * s) ≤ (Gq.card : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hpos2 : 0 < ((Tof q).card : ℝ) * δ ^ 2 := by positivity
        have h1 : (δ ^ (3 * η + 2 * μ)) * (((Tof q).card : ℝ) * δ ^ 2) ≤
            ((Gq.card : ℝ) * (8 * s)) * (((Tof q).card : ℝ) * δ ^ 2) := by linarith
        exact le_of_mul_le_mul_right h1 hpos2
      have hvol_lb : ρ ^ η' * ρ ^ 2 ≤ (Gq.card : ℝ) * s ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_right hGq_lb (by positivity : 0 ≤ s ^ 3)
        have heq : δ ^ (3 * η + 2 * μ) / (8 * s) * s ^ 3 = (δ ^ (3 * η + 2 * μ) / 800) * ρ ^ 2 := by
          dsimp [s]; field_simp [hρpos.ne']; ring
        rw [heq] at hmul
        exact (mul_le_mul_of_nonneg_right hshade' (sq_nonneg ρ)).trans hmul
      exact (ENNReal.ofReal_le_ofReal hvol_lb).trans hGq_vol
  -- Pick one representative q₀ ∈ Q_final for K and lam bounds
  rcases hQf_ne with ⟨q₀, hq₀⟩
  have hloc₀ := hQf_loc q₀ hq₀
  -- Lower bound on lam: lam ≥ 4 * C * (δ / (4 * ρ)) ^ ε'
  have hlam_lb : 4 * C * (δ / (4 * ρ)) ^ ε' ≤ lam := by
    let Gq₀ : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => (B idx ∩ Sq q₀).Nonempty
    have hGq₀_sub : ∀ idx ∈ Gq₀, B idx ⊆ tb ρ q₀ := fun idx hidx => by
      rcases (Finset.mem_filter.mp hidx).2 with ⟨y, hyB, hyS⟩
      exact cube_hits_tb_subset hρpos q₀ (x₀ idx) ⟨y, (hSq_sub q₀ (hQf_sub hq₀) hyS).2, hyB⟩
    have hcov₀ : Sq q₀ ∩ W ⊆ ⋃ idx ∈ Gq₀, (B idx ∩ ⋃ q ∈ Q, Sq q) := by
      rintro x ⟨hxS, hxW⟩
      simp only [W, Set.mem_iUnion] at hxW
      rcases hxW with ⟨idx, hidx, hxB⟩
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hidx, ⟨x, hxB, hxS⟩⟩)
        ⟨hxB, Set.mem_biUnion (hQf_sub hq₀) hxS⟩
    have hGq₀_card : ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3) ≤ ENNReal.ofReal (8 * ρ ^ 2) := by
      have hdisj : Set.PairwiseDisjoint (Gq₀ : Set (ℕ × ℕ × ℕ)) B :=
        hG_disj.subset (Finset.filter_subset _ _)
      have hsub : (⋃ idx ∈ Gq₀, B idx) ⊆ tb ρ q₀ := Set.iUnion₂_subset hGq₀_sub
      calc ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3)
          = ∑ idx ∈ Gq₀, volume (B idx) := by
              rw [Finset.sum_congr rfl fun idx _ => hB_vol idx, Finset.sum_const, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ = volume (⋃ idx ∈ Gq₀, B idx) :=
              (measure_biUnion_finset hdisj fun idx _ => hB_meas idx).symm
        _ ≤ volume (tb ρ q₀) := measure_mono hsub
        _ ≤ ENNReal.ofReal (8 * ρ ^ 2) := volume_tb_le hρpos (by linarith) q₀
    have hSq₀_ub : volume (Sq q₀ ∩ W) ≤ ENNReal.ofReal (16 * lam * ρ ^ 2) := by
      calc volume (Sq q₀ ∩ W)
          ≤ volume (⋃ idx ∈ Gq₀, (B idx ∩ ⋃ q ∈ Q, Sq q)) := measure_mono hcov₀
        _ ≤ ∑ idx ∈ Gq₀, volume (B idx ∩ ⋃ q ∈ Q, Sq q) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _idx ∈ Gq₀, ENNReal.ofReal (2 * lam * s ^ 3) :=
              Finset.sum_le_sum fun idx hidx => hB_dens idx (Finset.filter_subset _ _ hidx)
        _ = ENNReal.ofReal (2 * lam) * ENNReal.ofReal ((Gq₀.card : ℝ) * s ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal (8 * ρ ^ 2) := mul_le_mul' le_rfl hGq₀_card
        _ = ENNReal.ofReal (16 * lam * ρ ^ 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hloc₀.trans hSq₀_ub)
    have h1 : (4 * C * (δ / (4 * ρ)) ^ ε') * (16 * ρ ^ 2) ≤ lam * (16 * ρ ^ 2) := by linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  -- Split into Case 1 (K * lam ≤ ρ ^ (-η₂ / 2)) and Case 2 (K * lam > ρ ^ (-η₂ / 2))
  by_cases hcase : K * lam ≤ ρ ^ (-η₂ / 2)
  · -- Case 1: Prove SP ρ η₂ Q_final W and apply hstr
    have hNC2 : NC ρ η₂ Q_final W := hNC_of hη₂ hnum_card2 hnum_wolff2 hnum_shade2
    have hSP2 : SP ρ η₂ Q_final W := by
      let cnt (x : S) : ℕ := (Q_final.filter fun q => x ∈ Sq q).card
      let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
      have hex_pt : ∀ idx ∈ G, ∃ x₀' ∈ B idx, ∀ x ∈ B idx, cnt x ≤ cnt x₀' := fun idx _ =>
        exists_argmax_on_set (B idx) ⟨x₀ idx, fun i => ⟨le_refl _, by linarith⟩⟩ cnt Q_final.card
          (fun x _ => Finset.card_filter_le _ _)
      let xstar (idx : ℕ × ℕ × ℕ) : S := if h : idx ∈ G then Classical.choose (hex_pt idx h) else 0
      let nW (x : S) : D :=
        if h : ∃ idx ∈ G, x ∈ B idx then n (xstar (Classical.choose h)) else d₀
      have hnW_meas : Measurable nW := by
        -- Piecewise constant on finitely many disjoint measurable sets B idx
        intro U hU
        let G_U : Finset (ℕ × ℕ × ℕ) := G.filter fun idx => n (xstar idx) ∈ U
        have hpre : nW ⁻¹' U = (⋃ idx ∈ G_U, B idx) ∪ (if d₀ ∈ U then Wᶜ else ∅) := by
          ext x
          by_cases hxW : ∃ idx ∈ G, x ∈ B idx
          · have hidx_mem : Classical.choose hxW ∈ G := (Classical.choose_spec hxW).1
            have hidx_in : x ∈ B (Classical.choose hxW) := (Classical.choose_spec hxW).2
            have huniq : ∀ idx ∈ G, x ∈ B idx → idx = Classical.choose hxW := by
              intro idx hidx hxB
              by_contra hne
              exact Set.disjoint_left.mp (hG_disj hidx hidx_mem hne) hxB hidx_in
            have hnotWc : x ∉ Wᶜ := fun h => h (Set.mem_biUnion hidx_mem hidx_in)
            simp only [Set.mem_preimage, nW, dif_pos hxW, Set.mem_union, Set.mem_iUnion,
              G_U, Finset.mem_filter]
            constructor
            · intro hmem
              exact Or.inl ⟨Classical.choose hxW, ⟨hidx_mem, hmem⟩, hidx_in⟩
            · rintro (⟨idx, ⟨hidx, hmem⟩, hxB⟩ | h2)
              · rwa [← huniq idx hidx hxB]
              · split_ifs at h2 with hd
                · exact absurd h2 hnotWc
                · exact absurd h2 (Set.notMem_empty x)
          · have hxWc : x ∈ Wᶜ := by
              intro h; exact hxW (by simpa only [W, Set.mem_iUnion, exists_prop] using h)
            simp only [Set.mem_preimage, nW, dif_neg hxW, Set.mem_union, Set.mem_iUnion,
              G_U, Finset.mem_filter]
            constructor
            · intro hd; right; simp [hd, hxWc]
            · rintro (⟨idx, ⟨hidx, _⟩, hxB⟩ | h2)
              · exact absurd ⟨idx, hidx, hxB⟩ hxW
              · split_ifs at h2 with hd
                · exact hd
                · exact absurd h2 (Set.notMem_empty x)
        rw [hpre]
        refine (Finset.measurableSet_biUnion G_U fun idx _ => hB_meas idx).union ?_
        split_ifs
        · exact hW_meas.compl
        · exact MeasurableSet.empty
      refine ⟨nW, hnW_meas, ?_⟩
      -- Per-cube lower bound on plany integral
      have hcube_lb : ∀ idx ∈ G,
          ∑ q ∈ Q_final, volume (Sq q ∩ B idx) ≤
            ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        intro idx hidx
        let xb := xstar idx
        have hxb_in : xb ∈ B idx := by
          dsimp only [xb, xstar]; rw [dif_pos hidx]; exact (Classical.choose_spec (hex_pt idx hidx)).1
        have hxb_max : ∀ x ∈ B idx, cnt x ≤ cnt xb := by
          dsimp only [xb, xstar]; rw [dif_pos hidx]; exact (Classical.choose_spec (hex_pt idx hidx)).2
        have hsum_cnt : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) ≤
            ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := by
          have h1 : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) =
              ∫⁻ x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞) := by
            have hmeas_q : ∀ q ∈ Q_final, Measurable ((Sq q).indicator (1 : S → ℝ≥0∞)) :=
              fun q hq => measurable_const.indicator (hSq_meas q (hQf_sub hq))
            have h2 : ∑ q ∈ Q_final, volume (Sq q ∩ B idx) =
                ∫⁻ x in B idx, ∑ q ∈ Q_final, (Sq q).indicator (1 : S → ℝ≥0∞) x := by
              rw [lintegral_finsetSum Q_final hmeas_q]
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [lintegral_indicator_one (hSq_meas q (hQf_sub hq)),
                Measure.restrict_apply (hSq_meas q (hQf_sub hq))]
            rw [h2]
            have hcnt_eq : ∀ x, ∑ q ∈ Q_final, (Sq q).indicator (1 : S → ℝ≥0∞) x = (cnt x : ℝ≥0∞) := by
              intro x; simp only [cnt, Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases h : x ∈ Sq q <;> simp [Set.indicator, h]
            simp_rw [hcnt_eq]
            have hsplit : B idx = (B idx ∩ ⋃ q ∈ Q, Sq q) ∪ (B idx \ ⋃ q ∈ Q, Sq q) :=
              (Set.inter_union_diff _ _).symm
            have hVKm : MeasurableSet (⋃ q ∈ Q, Sq q) :=
              Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq
            conv_lhs => rw [hsplit]
            rw [lintegral_union ((hB_meas idx).diff hVKm) (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)]
            have hz : ∫⁻ x in B idx \ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞) = 0 := by
              refine setLIntegral_zero_of_forall ((hB_meas idx).diff hVKm) fun x hx => ?_
              have h0 : cnt x = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro q hq hxq
                exact hx.2 (Set.mem_biUnion (hQf_sub hq) hxq)
              simp [h0]
            rw [hz, add_zero]
          rw [h1]
          calc ∫⁻ x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt x : ℝ≥0∞)
              ≤ ∫⁻ _x in B idx ∩ ⋃ q ∈ Q, Sq q, (cnt xb : ℝ≥0∞) :=
                  setLIntegral_mono' ((hB_meas idx).inter (Finset.measurableSet_biUnion Q fun q hq => hSq_meas q hq))
                    fun x hx => by exact_mod_cast hxb_max x hx.1
            _ = (cnt xb : ℝ≥0∞) * volume (B idx ∩ ⋃ q ∈ Q, Sq q) := setLIntegral_const _ _
            _ ≤ (cnt xb : ℝ≥0∞) * ENNReal.ofReal (2 * lam * s ^ 3) := mul_le_mul' le_rfl (hB_dens idx hidx)
            _ = ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := mul_comm _ _
        have hint_lb : ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞) ≤
            ∫⁻ y in B idx, ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
          have hpt : ∀ y ∈ B idx, (cnt xb : ℝ≥0∞) ≤ ∑ q ∈ Q_final,
              if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
            intro y hy
            have hnW_eq : nW y = n xb := by
              have hex : ∃ idx' ∈ G, y ∈ B idx' := ⟨idx, hidx, hy⟩
              have hch : Classical.choose hex = idx := by
                by_contra hne
                exact Set.disjoint_left.mp (hG_disj (Classical.choose_spec hex).1 hidx hne)
                  (Classical.choose_spec hex).2 hy
              dsimp only [nW]; rw [dif_pos hex, hch]
            rw [hnW_eq]
            have hsub_f : Q_final.filter (fun q => xb ∈ Sq q) ⊆ Q_final := Finset.filter_subset _ _
            calc (cnt xb : ℝ≥0∞)
                = ∑ _q ∈ Q_final.filter (fun q => xb ∈ Sq q), (1 : ℝ≥0∞) := by
                    simp [cnt]
              _ ≤ ∑ q ∈ Q_final.filter (fun q => xb ∈ Sq q),
                    (if |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) := by
                    refine Finset.sum_le_sum fun q hq => ?_
                    have hqQf : q ∈ Q_final := (Finset.mem_filter.mp hq).1
                    have hxbS : xb ∈ Sq q := (Finset.mem_filter.mp hq).2
                    have hang : |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) :=
                      (hSq_ang q (hQf_sub hqQf) xb hxbS).trans hnum_ang
                    have hy_tb : y ∈ tb ρ q :=
                      cube_hits_tb_subset hρpos q (x₀ idx) ⟨xb, (hSq_sub q (hQf_sub hqQf) hxbS).2, hxb_in⟩ hy
                    simp [hang, Set.indicator, hy_tb]
              _ ≤ ∑ q ∈ Q_final,
                    (if |⟪(q.1 : S), (n xb : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) :=
                    Finset.sum_le_sum_of_subset hsub_f
          calc ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞)
              = (cnt xb : ℝ≥0∞) * volume (B idx) := by rw [hB_vol idx, mul_comm]
            _ = ∫⁻ _y in B idx, (cnt xb : ℝ≥0∞) := (setLIntegral_const _ _).symm
            _ ≤ _ := setLIntegral_mono' (hB_meas idx) hpt
        calc ∑ q ∈ Q_final, volume (Sq q ∩ B idx)
            ≤ ENNReal.ofReal (2 * lam * s ^ 3) * (cnt xb : ℝ≥0∞) := hsum_cnt
          _ = ENNReal.ofReal (2 * lam) * (ENNReal.ofReal (s ^ 3) * (cnt xb : ℝ≥0∞)) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 :=
                mul_le_mul' le_rfl hint_lb
      -- Sum hcube_lb over idx ∈ G
      have hW_int : ENNReal.ofReal (mass_W / 2) ≤
          ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
            if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        have hvol_sum : ∀ q ∈ Q_final, volume (Sq q ∩ W) = ∑ idx ∈ G, volume (Sq q ∩ B idx) := by
          intro q hq
          have heq : Sq q ∩ W = ⋃ idx ∈ G, (Sq q ∩ B idx) := by ext x; simp [W]
          rw [heq]
          exact measure_biUnion_finset (hG_disj.mono fun idx => Set.inter_subset_right)
            fun idx _ => (hSq_meas q (hQf_sub hq)).inter (hB_meas idx)
        calc ENNReal.ofReal (mass_W / 2)
            ≤ ∑ q ∈ Q_final, ENNReal.ofReal (2 * K) * volume (Sq q ∩ W) := hQf_mass
          _ = ENNReal.ofReal (2 * K) * ∑ q ∈ Q_final, ∑ idx ∈ G, volume (Sq q ∩ B idx) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun q hq => by rw [hvol_sum q hq]
          _ = ENNReal.ofReal (2 * K) * ∑ idx ∈ G, ∑ q ∈ Q_final, volume (Sq q ∩ B idx) := by
                rw [Finset.sum_comm]
          _ ≤ ENNReal.ofReal (2 * K) * ∑ idx ∈ G, ENNReal.ofReal (2 * lam) * ∫⁻ y in B idx, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 :=
                mul_le_mul' le_rfl (Finset.sum_le_sum hcube_lb)
          _ = ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
                rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  show 2 * K * (2 * lam) = 4 * K * lam by ring,
                  ← lintegral_biUnion_finset hG_disj fun idx _ => hB_meas idx]
      -- Divide by 4 * K * lam using hcase and nc_card_lb
      have hcard_T_lb : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := nc_card_lb hδpos hδhalf hnc
      have hnum_check : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) * (4 * K * lam) ≤ mass_W / 2 := by
        have h1 : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) ≤ δ ^ (-μ) * ρ ^ η₂ := by
          have hqle : (Q_final.card : ℝ) ≤ δ ^ (-μ) / ρ ^ 2 :=
            (Nat.cast_le.mpr (Finset.card_le_card hQf_sub)).trans hQcard
          have hmul := mul_le_mul_of_nonneg_right hqle (show 0 ≤ ρ ^ η₂ * ρ ^ 2 by positivity)
          have hcancel : δ ^ (-μ) / ρ ^ 2 * (ρ ^ η₂ * ρ ^ 2) = δ ^ (-μ) * ρ ^ η₂ := by
            field_simp [hρpos.ne']
          linarith
        have h2 : (Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2) * (4 * K * lam) ≤
            4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by
          have hprod : (δ ^ (-μ) * ρ ^ η₂) * (4 * ρ ^ (-η₂ / 2)) = 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by
            have hadd : ρ ^ η₂ * ρ ^ (-η₂ / 2) = ρ ^ (η₂ / 2) := by
              rw [← Real.rpow_add hρpos]; congr 1; ring
            calc (δ ^ (-μ) * ρ ^ η₂) * (4 * ρ ^ (-η₂ / 2))
                = 4 * δ ^ (-μ) * (ρ ^ η₂ * ρ ^ (-η₂ / 2)) := by ring
              _ = 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) := by rw [hadd]
          rw [← hprod]
          exact mul_le_mul h1 (by linarith) (by positivity) (by positivity)
        have h3 : δ ^ (2 * η) / (96e12 * (J : ℝ) * (I : ℝ)) ≤ mass_W / 2 := by
          dsimp [mass_W]
          have hmul := mul_le_mul_of_nonneg_right hcard_T_lb (show 0 ≤ δ ^ η * δ ^ 2 by positivity)
          have hcancel : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 * (δ ^ η * δ ^ 2) = δ ^ (2 * η) / 8 := by
            have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
            rw [h2e]; field_simp [hδpos.ne']
          rw [hcancel] at hmul
          have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 6e12 * (J : ℝ) * (I : ℝ) by positivity)
          have heq : (δ ^ (2 * η) / 8) / (6e12 * (J : ℝ) * (I : ℝ)) / 2 =
              δ ^ (2 * η) / (96e12 * (J : ℝ) * (I : ℝ)) := by ring
          linarith
        refine h2.trans (le_trans ?_ h3)
        rw [le_div_iff₀ (by positivity)]
        have hrew : 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) * (96e12 * (J : ℝ) * (I : ℝ)) =
            (384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ)) * δ ^ (2 * η) := by
          have hadd : δ ^ (-2 * η - μ) * δ ^ (2 * η) = δ ^ (-μ) := by
            rw [← Real.rpow_add hδpos]; congr 1; ring
          calc 4 * δ ^ (-μ) * ρ ^ (η₂ / 2) * (96e12 * (J : ℝ) * (I : ℝ))
              = 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-μ) := by ring
            _ = 384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * (δ ^ (-2 * η - μ) * δ ^ (2 * η)) := by rw [hadd]
            _ = _ := by ring
        rw [hrew]
        calc (384e12 * (J : ℝ) * (I : ℝ) * ρ ^ (η₂ / 2) * δ ^ (-2 * η - μ)) * δ ^ (2 * η)
            ≤ 1 * δ ^ (2 * η) := mul_le_mul_of_nonneg_right hnum_sp (Real.rpow_nonneg hδpos.le _)
          _ = δ ^ (2 * η) := one_mul _
      have h4pos : 0 < 4 * K * lam := by positivity
      have hfin_ne0 : ENNReal.ofReal (4 * K * lam) ≠ 0 := (ENNReal.ofReal_pos.mpr h4pos).ne'
      have hfin_top : ENNReal.ofReal (4 * K * lam) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hinv : (ENNReal.ofReal (4 * K * lam))⁻¹ * ENNReal.ofReal (4 * K * lam) = 1 :=
        ENNReal.inv_mul_cancel hfin_ne0 hfin_top
      have hmul_le : ENNReal.ofReal (4 * K * lam) * ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2)) ≤
          ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
            if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0 := by
        rw [← ENNReal.ofReal_mul h4pos.le, mul_comm (4 * K * lam)]
        exact (ENNReal.ofReal_le_ofReal hnum_check).trans hW_int
      calc ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2))
          = (ENNReal.ofReal (4 * K * lam))⁻¹ *
              (ENNReal.ofReal (4 * K * lam) * ENNReal.ofReal ((Q_final.card : ℝ) * (ρ ^ η₂ * ρ ^ 2))) := by
              rw [← mul_assoc (ENNReal.ofReal (4 * K * lam))⁻¹, hinv, one_mul]
        _ ≤ (ENNReal.ofReal (4 * K * lam))⁻¹ *
              (ENNReal.ofReal (4 * K * lam) * ∫⁻ y in W, ∑ q ∈ Q_final,
                if |⟪(q.1 : S), (nW y : S)⟫| ≤ ρ ^ (1 - η₂) then (tb ρ q).indicator (1 : S → ℝ≥0∞) y else 0) :=
              mul_le_mul' le_rfl hmul_le
        _ = _ := by rw [← mul_assoc (ENNReal.ofReal (4 * K * lam))⁻¹, hinv, one_mul]
    have hvolW : ENNReal.ofReal (C * ρ ^ ε₂) ≤ volume W := hstr Q_final hQf_sub W hNC2 hSP2
    calc ENNReal.ofReal (δ ^ ε'')
        ≤ ENNReal.ofReal (4 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * ρ ^ ε₂) := ENNReal.ofReal_le_ofReal hnum_case1
      _ = ENNReal.ofReal (4 * C * (δ / (4 * ρ)) ^ ε') * ENNReal.ofReal (C * ρ ^ ε₂) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal lam * volume W := mul_le_mul' (ENNReal.ofReal_le_ofReal hlam_lb) hvolW
      _ ≤ volume V := hV_lb
  · -- Case 2: K * lam > ρ ^ (-η₂ / 2), apply hab
    push Not at hcase
    have hNC1 : NC ρ η₁ Q_final W := hNC_of hη₁ hnum_card1 hnum_wolff1 hnum_shade1
    have hvolW : ENNReal.ofReal (C * ρ ^ ε') ≤ volume W := hab Q_final hQf_sub W hNC1
    -- Upper bound on K from hloc₀ and total tube volume in Tof q₀
    have hK_ub : K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ 8 * δ ^ (-2 * η) * ρ ^ 2 := by
      have h1 : ENNReal.ofReal (K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε')) ≤
          ENNReal.ofReal (8 * δ ^ (-2 * η) * ρ ^ 2) := by
        calc ENNReal.ofReal (K * (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε'))
            = ENNReal.ofReal K * ENNReal.ofReal (C * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') :=
                ENNReal.ofReal_mul hKpos.le
          _ ≤ ENNReal.ofReal K * volume (Sq q₀ ∩ W) := mul_le_mul' le_rfl hloc₀
          _ ≤ ∑ p ∈ Tof q₀, volume (tb δ p ∩ (Sq q₀ ∩ W)) := hSq_mult q₀ (hQf_sub hq₀) W hW_meas
          _ ≤ ∑ _p ∈ Tof q₀, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδhalf p)
          _ = ENNReal.ofReal (((Tof q₀).card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (8 * δ ^ (-2 * η) * ρ ^ 2) := by
                apply ENNReal.ofReal_le_ofReal
                have hTcard := hnc.2.2.2.2.1
                have hTof_le := hTof_ub q₀ (hQf_sub hq₀)
                have h2e : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
                  rw [← Real.rpow_add hδpos]; congr 1; ring
                calc ((Tof q₀).card : ℝ) * (8 * δ ^ 2)
                    ≤ (δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) * (8 * δ ^ 2) :=
                        mul_le_mul_of_nonneg_right hTof_le (by positivity)
                  _ ≤ (δ ^ (-η) * ρ ^ 2 * (δ ^ (-η) / δ ^ 2)) * (8 * δ ^ 2) := by
                        have h1a := mul_le_mul_of_nonneg_left hTcard (show 0 ≤ δ ^ (-η) * ρ ^ 2 by positivity)
                        exact mul_le_mul_of_nonneg_right h1a (by positivity)
                  _ = 8 * (δ ^ (-η) * δ ^ (-η)) * ρ ^ 2 := by field_simp [hδpos.ne'] <;> ring
                  _ = 8 * δ ^ (-2 * η) * ρ ^ 2 := by rw [h2e]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hlam_lb2 : 8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) ≤ lam := by
      have hK_le : K ≤ δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (K * (8 * C * (δ / (4 * ρ)) ^ ε')) * (8 * ρ ^ 2) ≤ δ ^ (-2 * η) * (8 * ρ ^ 2) := by linarith
        exact le_of_mul_le_mul_right h1 (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hK_le hlam_pos.le
      have hlt : ρ ^ (-η₂ / 2) ≤ δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam := hcase.le.trans hmul
      have hpos_fac : 0 < 8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hlt hpos_fac.le
      have hcancel : (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η)) *
          (δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam) = lam := by
        have h1 : δ ^ (2 * η) * δ ^ (-2 * η) = 1 := by
          rw [← Real.rpow_add hδpos]; simp
        have hne : 8 * C * (δ / (4 * ρ)) ^ ε' ≠ 0 := by positivity
        calc (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η)) *
              (δ ^ (-2 * η) / (8 * C * (δ / (4 * ρ)) ^ ε') * lam)
            = ((8 * C * (δ / (4 * ρ)) ^ ε') / (8 * C * (δ / (4 * ρ)) ^ ε')) *
              (δ ^ (2 * η) * δ ^ (-2 * η)) * lam := by ring
          _ = lam := by rw [div_self hne, h1, one_mul, one_mul]
      rw [hcancel] at hmul2
      linarith
    calc ENNReal.ofReal (δ ^ ε'')
        ≤ ENNReal.ofReal (8 * C ^ 2 * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2) * ρ ^ ε') :=
            ENNReal.ofReal_le_ofReal hnum_case2
      _ = ENNReal.ofReal (8 * C * (δ / (4 * ρ)) ^ ε' * δ ^ (2 * η) * ρ ^ (-η₂ / 2)) *
            ENNReal.ofReal (C * ρ ^ ε') := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal lam * volume W := mul_le_mul' (ENNReal.ofReal_le_ofReal hlam_lb2) hvolW
      _ ≤ volume V := hV_lb

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
    OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3 in
  intro ε₂ ε' ε'' η η₁ η₂ μ C N₀ hε₂ hε' hε'' hη hη₁ hη₂ hμ hC hN₀ hc1 hc2 hc3 hc4
  classical
  have hN₀p : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hN₀5 : (5 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin_η : 10 * η + 3 * μ < min η₁ η₂ / (N₀ : ℝ) := by
    rw [lt_div_iff₀ hN₀p]; linarith
  have hmin_η₁ : 10 * η + 3 * μ < η₁ / (N₀ : ℝ) :=
    hmin_η.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) hN₀p.le)
  have hmin_η₂ : 10 * η + 3 * μ < η₂ / (N₀ : ℝ) :=
    hmin_η.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) hN₀p.le)
  have hsp_gap : 2 * η + μ < η₂ / (4 * (N₀ : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  let β : ℝ := min (min ((η + μ) / 8) ((min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 8))
    (min ((η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 8) (1 / 2))
  have hβpos : 0 < β := by
    dsimp [β]
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min ?_ (by norm_num))
    have : η₂ / (4 * (N₀ : ℝ)) < η₂ / (2 * (N₀ : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < η₂ * (N₀ : ℝ) := mul_pos hη₂ hN₀p; linarith
    linarith
  have hβ_loc : 2 * β ≤ (η + μ) / 4 := by
    have h : β ≤ (η + μ) / 8 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hβ_w : 2 * β ≤ (min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 4 := by
    have h : β ≤ (min η₁ η₂ / (N₀ : ℝ) - (4 * η + μ)) / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hβ_sp : 2 * β ≤ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 4 := by
    have h : β ≤ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ)) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ_half : β ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let M_I : ℝ := 6 + 4 * η + 2 * μ
  let CJ : ℝ := (3 + η) / (Real.log 2 * β) + 3
  let CI : ℝ := M_I / (Real.log 2 * β) + 2
  have hCJp : 0 < CJ := by dsimp [CJ]; positivity
  have hCIp : 0 < CI := by dsimp [CI, M_I]; positivity
  -- Thresholds via thr_rpow_le_one
  obtain ⟨δ_ρ, hδ_ρp, hδ_ρ⟩ := thr_rpow_le_one (K := 4) (α := 1 / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_tail, hδ_tailp, hδ_tail⟩ := thr_rpow_le_one (K := 11664 * 48e12 * CJ)
    (α := 3 - 2 / (N₀ : ℝ) + η + μ - β) (by positivity) (by
      have : 2 / (N₀ : ℝ) ≤ 2 / 5 := by rw [div_le_div_iff₀ hN₀p (by norm_num)]; linarith
      linarith)
  obtain ⟨δ_loc, hδ_locp, hδ_loc⟩ := thr_rpow_le_one (K := 24e12 * CJ * CI)
    (α := η + μ - 2 * β) (by positivity) (by linarith)
  obtain ⟨δ_w1, hδ_w1p, hδ_w1⟩ := thr_rpow_le_one (K := 49e12 * 192e12 * CJ * CI)
    (α := η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) (by positivity) (by
      have hle : min η₁ η₂ / (N₀ : ℝ) ≤ η₁ / (N₀ : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) hN₀p.le
      linarith)
  obtain ⟨δ_w2, hδ_w2p, hδ_w2⟩ := thr_rpow_le_one (K := 49e12 * 192e12 * CJ * CI)
    (α := η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) (by positivity) (by
      have hle : min η₁ η₂ / (N₀ : ℝ) ≤ η₂ / (N₀ : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hN₀p.le
      linarith)
  obtain ⟨δ_sh1, hδ_sh1p, hδ_sh1⟩ := thr_rpow_le_one (K := 800)
    (α := η₁ / (N₀ : ℝ) - (3 * η + 2 * μ)) (by norm_num) (by linarith)
  obtain ⟨δ_sh2, hδ_sh2p, hδ_sh2⟩ := thr_rpow_le_one (K := 800)
    (α := η₂ / (N₀ : ℝ) - (3 * η + 2 * μ)) (by norm_num) (by linarith)
  obtain ⟨δ_ang, hδ_angp, hδ_ang⟩ := thr_rpow_le_one (K := 2)
    (α := η₂ / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_sp, hδ_spp, hδ_sp⟩ := thr_rpow_le_one (K := 384e12 * CJ * CI)
    (α := η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) (by positivity) (by
      have : η₂ / (4 * (N₀ : ℝ)) < η₂ / (2 * (N₀ : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have : 0 < η₂ * (N₀ : ℝ) := mul_pos hη₂ hN₀p; linarith
      linarith)
  obtain ⟨δ_c1, hδ_c1p, hδ_c1⟩ := thr_rpow_le_one (K := (4 : ℝ) ^ ε' / (4 * C ^ 2))
    (α := ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) (by positivity) (by linarith)
  obtain ⟨δ_c2, hδ_c2p, hδ_c2⟩ := thr_rpow_le_one (K := (4 : ℝ) ^ ε' / (8 * C ^ 2))
    (α := ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) (by positivity) (by linarith)
  let δA := min (min (1 / 2 : ℝ) δ_ρ) (min δ_tail δ_loc)
  let δB := min (min δ_w1 δ_w2) (min δ_sh1 δ_sh2)
  let δC := min (min δ_ang δ_sp) (min δ_c1 δ_c2)
  let δ₀ := min (min δA δB) δC
  have hδ₀p : 0 < δ₀ := by
    dsimp [δ₀, δA, δB, δC]
    exact lt_min (lt_min (lt_min (lt_min (by norm_num) hδ_ρp) (lt_min hδ_tailp hδ_locp))
      (lt_min (lt_min hδ_w1p hδ_w2p) (lt_min hδ_sh1p hδ_sh2p)))
      (lt_min (lt_min hδ_angp hδ_spp) (lt_min hδ_c1p hδ_c2p))
  refine ⟨δ₀, hδ₀p, ?_⟩
  intro δ hδpos hδle
  dsimp only
  intro T V n Q Tof hnc hn hQsub hQsep hQcard hTof_sub hTof_disj hTof_in hTof_heavy
    hloc hab hstr hmass
  have hδA : δ ≤ δA := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδB : δ ≤ δB := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδC : δ ≤ δC := hδle.trans (min_le_right _ _)
  have hδhalf : δ ≤ 1 / 2 := (hδA.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδlt1 : δ < 1 := lt_of_le_of_lt hδhalf (by norm_num)
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hρle : ρ ≤ 1 / 4 := by
    have h := hδ_ρ δ hδpos ((hδA.trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have hδ_negβ_ge1 : (1 : ℝ) ≤ δ ^ (-β) := by
    calc (1 : ℝ) = δ ^ (0 : ℝ) := (Real.rpow_zero δ).symm
      _ ≤ δ ^ (-β) := Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le (by linarith)
  -- Dyadic counts J and I
  let J : ℕ := Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) + 2
  let I : ℕ := Nat.ceil (M_I * Real.log (1 / δ) / Real.log 2) + 1
  have hJ1 : 1 ≤ J := by dsimp [J]; omega
  have hI1 : 1 ≤ I := by dsimp [I]; omega
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδpos]; exact hδlt1)
  have hJ_ub : (J : ℝ) ≤ CJ * δ ^ (-β) := by
    have hceil : (Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) : ℝ) <
        (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlog := log_inv_le_rpow hδpos hβpos
    have hterm : (3 + η) * Real.log (1 / δ) / Real.log 2 ≤ (3 + η) / (Real.log 2 * β) * δ ^ (-β) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (3 + η) / Real.log 2 by positivity)
      have heq1 : (3 + η) / Real.log 2 * Real.log (1 / δ) = (3 + η) * Real.log (1 / δ) / Real.log 2 := by ring
      have heq2 : (3 + η) / Real.log 2 * (1 / β * δ ^ (-β)) = (3 + η) / (Real.log 2 * β) * δ ^ (-β) := by ring
      linarith
    dsimp [J, CJ]; push_cast
    linarith [mul_le_mul_of_nonneg_left hδ_negβ_ge1 (show (0 : ℝ) ≤ 3 by norm_num)]
  have hI_ub : (I : ℝ) ≤ CI * δ ^ (-β) := by
    have hceil : (Nat.ceil (M_I * Real.log (1 / δ) / Real.log 2) : ℝ) <
        M_I * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by dsimp [M_I]; positivity)
    have hlog := log_inv_le_rpow hδpos hβpos
    have hterm : M_I * Real.log (1 / δ) / Real.log 2 ≤ M_I / (Real.log 2 * β) * δ ^ (-β) := by
      have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ M_I / Real.log 2 by dsimp [M_I]; positivity)
      have heq1 : M_I / Real.log 2 * Real.log (1 / δ) = M_I * Real.log (1 / δ) / Real.log 2 := by ring
      have heq2 : M_I / Real.log 2 * (1 / β * δ ^ (-β)) = M_I / (Real.log 2 * β) * δ ^ (-β) := by ring
      linarith
    dsimp [I, CI]; push_cast
    linarith [mul_le_mul_of_nonneg_left hδ_negβ_ge1 (show (0 : ℝ) ≤ 2 by norm_num)]
  have hJI_ub : (J : ℝ) * (I : ℝ) ≤ CJ * CI * δ ^ (-2 * β) := by
    have h2β : δ ^ (-β) * δ ^ (-β) = δ ^ (-2 * β) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc (J : ℝ) * (I : ℝ) ≤ (CJ * δ ^ (-β)) * (CI * δ ^ (-β)) :=
          mul_le_mul hJ_ub hI_ub (Nat.cast_nonneg _) (by positivity)
      _ = CJ * CI * (δ ^ (-β) * δ ^ (-β)) := by ring
      _ = CJ * CI * δ ^ (-2 * β) := by rw [h2β]
  have hT_lt_2J : T.card < 2 ^ J := by
    have hreal : (T.card : ℝ) < (2 : ℝ) ^ J := by
      have hlog_lt : Real.log ((1 / δ) ^ (3 + η)) < Real.log ((2 : ℝ) ^ J) := by
        rw [Real.log_rpow (by positivity), Real.log_pow]
        have hceil := Nat.le_ceil ((3 + η) * Real.log (1 / δ) / Real.log 2)
        have hJge : (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 < (J : ℝ) := by
          dsimp [J]; push_cast; linarith
        have hmul := mul_lt_mul_of_pos_right hJge hlog2
        rw [add_mul, div_mul_cancel₀ _ hlog2.ne'] at hmul
        linarith
      have hpow_lt : (1 / δ) ^ (3 + η) < (2 : ℝ) ^ J :=
        (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) (by positivity)).mp hlog_lt
      have hcard_le : (T.card : ℝ) ≤ (1 / δ) ^ (3 + η) := by
        have h1 : δ ^ (-η) / δ ^ 2 = (1 / δ) ^ (2 + η) := by
          rw [one_div, Real.inv_rpow hδpos.le, Real.rpow_add hδpos, Real.rpow_two,
            Real.rpow_neg hδpos.le, div_eq_mul_inv, mul_inv, mul_comm]
        have h2 : (1 / δ) ^ (2 + η) ≤ (1 / δ) ^ (3 + η) :=
          Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div hδpos]; exact hδlt1.le) (by linarith)
        exact hnc.2.2.2.2.1.trans (h1 ▸ h2)
      exact lt_of_le_of_lt hcard_le hpow_lt
    exact_mod_cast hreal
  have h2_negI : (2 : ℝ) ^ (-(I : ℝ)) ≤ δ ^ M_I := by
    have hlog_le : Real.log ((2 : ℝ) ^ (-(I : ℝ))) ≤ Real.log (δ ^ M_I) := by
      rw [Real.log_rpow (by norm_num), Real.log_rpow hδpos]
      have hceil := Nat.le_ceil (M_I * Real.log (1 / δ) / Real.log 2)
      have hIge : M_I * Real.log (1 / δ) / Real.log 2 ≤ (I : ℝ) := by
        dsimp [I]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hIge hlog2.le
      rw [div_mul_cancel₀ _ hlog2.ne', one_div, Real.log_inv] at hmul
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hδpos _)).mp hlog_le
  -- Step 1: dyadic pigeonhole on K
  obtain ⟨j, Sq, hj_lt, hSq_meas, hSq_sub, hSq_ang, hSq_mult, hK_mass⟩ :=
    dyadic_pigeonhole_K hδpos.le hJ1 (by positivity) hnc.1 hn hTof_sub hTof_in hT_lt_2J hmass
  let K : ℝ := (2 : ℝ) ^ j
  have hK1 : 1 ≤ K := by
    dsimp [K]; exact one_le_pow₀ (by norm_num)
  have hK_ub_J : K ≤ 8 * δ ^ (-(3 + η)) := by
    have hj_le : (j : ℝ) ≤ (3 + η) * Real.log (1 / δ) / Real.log 2 + 3 := by
      have hj1 : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj_lt.le
      have hceil : (Nat.ceil ((3 + η) * Real.log (1 / δ) / Real.log 2) : ℝ) <
          (3 + η) * Real.log (1 / δ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp [J] at hj1; push_cast at hj1; linarith
    have hlog_le : Real.log K ≤ Real.log (8 * δ ^ (-(3 + η))) := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hδpos _).ne',
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_rpow hδpos]
      rw [Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_right hj_le hlog2.le
      rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_div, Real.log_inv] at hmul
      push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
  -- Step 2: grid density pigeonhole on lam
  have htail_ok : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤
      (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 := by
    have hcard_T : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 ≤ (T.card : ℝ) := nc_card_lb hδpos hδhalf hnc
    have hrhs_lb : δ ^ (2 * η) / (48e12 * (J : ℝ)) ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hcard_T (show 0 ≤ δ ^ η * δ ^ 2 by positivity)
      have hcancel : (1 / 8 : ℝ) * δ ^ η / δ ^ 2 * (δ ^ η * δ ^ 2) = δ ^ (2 * η) / 8 := by
        have h2e : δ ^ (2 * η) = δ ^ η * δ ^ η := by rw [← Real.rpow_add hδpos]; congr 1; ring
        rw [h2e]; field_simp [hδpos.ne']
      rw [hcancel] at hmul
      have hdiv := div_le_div_of_nonneg_right hmul (show 0 ≤ 3e12 * (J : ℝ) * 2 by positivity)
      have h1 : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 / (J : ℝ) / 2 =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / (3e12 * (J : ℝ) * 2) := by ring
      have h2 : (δ ^ (2 * η) / 8) / (3e12 * (J : ℝ) * 2) = δ ^ (2 * η) / (48e12 * (J : ℝ)) := by ring
      linarith
    have hlhs_ub : 2 * K * (Q.card : ℝ) * 729 * (2 : ℝ) ^ (-(I : ℝ)) ≤
        11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
      have hρ2 : ρ ^ 2 = δ ^ (2 / (N₀ : ℝ)) := by
        dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
      have hprod : 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) / ρ ^ 2) * 729 * δ ^ M_I =
          11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
        rw [hρ2, div_eq_mul_inv, ← Real.rpow_neg hδpos.le]
        have hpow : δ ^ (-(3 + η)) * δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ))) * δ ^ M_I =
            δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by
          rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
          congr 1; dsimp [M_I]; ring
        calc 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ)))) * 729 * δ ^ M_I
            = 11664 * (δ ^ (-(3 + η)) * δ ^ (-μ) * δ ^ (-(2 / (N₀ : ℝ))) * δ ^ M_I) := by ring
          _ = 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) := by rw [hpow]
      rw [← hprod]
      have h1 : 2 * K * (Q.card : ℝ) * 729 ≤ 2 * (8 * δ ^ (-(3 + η))) * (δ ^ (-μ) / ρ ^ 2) * 729 := by
        have h1a : 2 * K ≤ 2 * (8 * δ ^ (-(3 + η))) := by linarith
        have h1b := mul_le_mul h1a hQcard (Nat.cast_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right h1b (by norm_num)
      exact mul_le_mul h1 h2_negI (Real.rpow_nonneg (by norm_num) _) (by positivity)
    refine hlhs_ub.trans (le_trans ?_ hrhs_lb)
    rw [le_div_iff₀ (by positivity)]
    have hht := hδ_tail δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_left _ _))
    calc 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (J : ℝ))
        ≤ 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (CJ * δ ^ (-β))) := by
            have h1 := mul_le_mul_of_nonneg_left hJ_ub (by norm_num : (0 : ℝ) ≤ 48e12)
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (11664 * 48e12 * CJ * δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β)) * δ ^ (2 * η) := by
            have hadd : δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β) * δ ^ (2 * η) =
                δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * δ ^ (-β) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 11664 * δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * (48e12 * (CJ * δ ^ (-β)))
                = 11664 * 48e12 * CJ * (δ ^ (3 - 2 / (N₀ : ℝ) + 3 * η + μ) * δ ^ (-β)) := by ring
              _ = 11664 * 48e12 * CJ * (δ ^ (3 - 2 / (N₀ : ℝ) + η + μ - β) * δ ^ (2 * η)) := by rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (2 * η) := mul_le_mul_of_nonneg_right hht (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (2 * η) := one_mul _
  obtain ⟨lam, G, hlam_pos, hlam_le, hG_disj, _hW_meas, hV_lb, hB_dens_both, hW_mass⟩ :=
    dyadic_grid_density hρpos hρle hK1 (by positivity) hI1
      (fun q hq => hnc.2.2.1 q (hQsub hq)) hSq_meas hSq_sub hK_mass htail_ok
  -- Step 3: verify all numeric bounds and close via dyadic_grid_closure
  have hρ_pow : ∀ a : ℝ, ρ ^ a = δ ^ (a / (N₀ : ℝ)) := fun a => by
    dsimp [ρ]; rw [← Real.rpow_mul hδpos.le]; congr 1; ring
  have hδ'_pow : (δ / (4 * ρ)) ^ ε' = (1 / (4 : ℝ) ^ ε') * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') := by
    have heq : δ / (4 * ρ) = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
      dsimp [ρ]; rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
    rw [heq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
      ← Real.rpow_mul hδpos.le, one_div (4 : ℝ), Real.inv_rpow (by norm_num), one_div ((4 : ℝ) ^ ε')]
  apply dyadic_grid_closure hδpos hδhalf hρpos hρle hC hη hη₁ hη₂ hμ hK1 hlam_pos hlam_le hJ1 hI1
    hnc hQsub hQsep hQcard hTof_sub hTof_disj hTof_in hTof_heavy
    hSq_meas hSq_sub hSq_ang hSq_mult hG_disj hV_lb (fun idx hidx => (hB_dens_both idx hidx).2)
    hW_mass hloc hab hstr
  · -- hnum_loc
    have h := hδ_loc δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_right _ _))
    calc 24e12 * (J : ℝ) * (I : ℝ) * δ ^ (η + μ)
        = 24e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (η + μ) := by ring
      _ ≤ 24e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (η + μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 24e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = 24e12 * CJ * CI * δ ^ (η + μ - 2 * β) := by
            have e : δ ^ (-2 * β) * δ ^ (η + μ) = δ ^ (η + μ - 2 * β) := by
              rw [← Real.rpow_add hδpos]; congr 1; ring
            linear_combination (24e12 * CJ * CI) * e
      _ ≤ 1 := h
  · -- hnum_card1
    rw [hρ_pow]
    refine Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le ?_
    rw [neg_div]
    linarith only [hmin_η₁, hη, hμ]
  · -- hnum_card2
    rw [hρ_pow]
    refine Real.rpow_le_rpow_of_exponent_ge hδpos hδlt1.le ?_
    rw [neg_div]
    linarith only [hmin_η₂, hη, hμ]
  · -- hnum_wolff1
    have h := hδ_w1 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_left _ _))
    rw [hρ_pow]
    calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ)
        = 49e12 * 192e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) := by ring
      _ ≤ 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 49e12 * 192e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = (49e12 * 192e12 * CJ * CI * δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β)) * δ ^ (-η₁ / (N₀ : ℝ)) := by
            have hadd : δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₁ / (N₀ : ℝ)) =
                δ ^ (-2 * β) * δ ^ (-4 * η - μ) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ)
                = 49e12 * 192e12 * CJ * CI * (δ ^ (-2 * β) * δ ^ (-4 * η - μ)) := by ring
              _ = 49e12 * 192e12 * CJ * CI * (δ ^ (η₁ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₁ / (N₀ : ℝ))) := by
                  rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (-η₁ / (N₀ : ℝ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₁ / (N₀ : ℝ)) := one_mul _
  · -- hnum_wolff2
    have h := hδ_w2 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_right _ _))
    rw [hρ_pow]
    calc (49e12 * 192e12 * (J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ)
        = 49e12 * 192e12 * ((J : ℝ) * (I : ℝ)) * δ ^ (-4 * η - μ) := by ring
      _ ≤ 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 49e12 * 192e12)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hδpos.le _)
      _ = (49e12 * 192e12 * CJ * CI * δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β)) * δ ^ (-η₂ / (N₀ : ℝ)) := by
            have hadd : δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₂ / (N₀ : ℝ)) =
                δ ^ (-2 * β) * δ ^ (-4 * η - μ) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 49e12 * 192e12 * (CJ * CI * δ ^ (-2 * β)) * δ ^ (-4 * η - μ)
                = 49e12 * 192e12 * CJ * CI * (δ ^ (-2 * β) * δ ^ (-4 * η - μ)) := by ring
              _ = 49e12 * 192e12 * CJ * CI * (δ ^ (η₂ / (N₀ : ℝ) - (4 * η + μ) - 2 * β) * δ ^ (-η₂ / (N₀ : ℝ))) := by
                  rw [← hadd]
              _ = _ := by ring
      _ ≤ 1 * δ ^ (-η₂ / (N₀ : ℝ)) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (-η₂ / (N₀ : ℝ)) := one_mul _
  · -- hnum_shade1
    have h := hδ_sh1 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [hρ_pow, le_div_iff₀ (by norm_num)]
    have hsplit : 800 * δ ^ (η₁ / (N₀ : ℝ)) =
        (800 * δ ^ (η₁ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ) := by
      rw [mul_assoc, ← Real.rpow_add hδpos]; congr 2; ring
    have hcomm : δ ^ (η₁ / (N₀ : ℝ)) * 800 = 800 * δ ^ (η₁ / (N₀ : ℝ)) := mul_comm _ _
    rw [hcomm, hsplit]
    calc (800 * δ ^ (η₁ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ)
        ≤ 1 * δ ^ (3 * η + 2 * μ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (3 * η + 2 * μ) := one_mul _
  · -- hnum_shade2
    have h := hδ_sh2 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hρ_pow, le_div_iff₀ (by norm_num)]
    have hsplit : 800 * δ ^ (η₂ / (N₀ : ℝ)) =
        (800 * δ ^ (η₂ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ) := by
      rw [mul_assoc, ← Real.rpow_add hδpos]; congr 2; ring
    have hcomm : δ ^ (η₂ / (N₀ : ℝ)) * 800 = 800 * δ ^ (η₂ / (N₀ : ℝ)) := mul_comm _ _
    rw [hcomm, hsplit]
    calc (800 * δ ^ (η₂ / (N₀ : ℝ) - (3 * η + 2 * μ))) * δ ^ (3 * η + 2 * μ)
        ≤ 1 * δ ^ (3 * η + 2 * μ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ (3 * η + 2 * μ) := one_mul _
  · -- hnum_ang
    have h := hδ_ang δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_left _ _))
    have hsplit : ρ = ρ ^ η₂ * ρ ^ (1 - η₂) := by
      rw [← Real.rpow_add hρpos, add_sub_cancel, Real.rpow_one]
    calc 2 * ρ = 2 * (ρ ^ η₂ * ρ ^ (1 - η₂)) := congrArg (fun y : ℝ => 2 * y) hsplit
      _ = 2 * (δ ^ (η₂ / (N₀ : ℝ)) * ρ ^ (1 - η₂)) := by rw [hρ_pow η₂]
      _ = (2 * δ ^ (η₂ / (N₀ : ℝ))) * ρ ^ (1 - η₂) := by ring
      _ ≤ 1 * ρ ^ (1 - η₂) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρpos.le _)
      _ = ρ ^ (1 - η₂) := one_mul _
  · -- hnum_sp
    have h := hδ_sp δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_right _ _))
    rw [hρ_pow]
    calc 384e12 * (J : ℝ) * (I : ℝ) * δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)
        = 384e12 * ((J : ℝ) * (I : ℝ)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) := by ring
      _ ≤ 384e12 * (CJ * CI * δ ^ (-2 * β)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) := by
            have h1 := mul_le_mul_of_nonneg_left hJI_ub (by norm_num : (0 : ℝ) ≤ 384e12)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 384e12 * CJ * CI * δ ^ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) := by
            have hadd : δ ^ (-2 * β) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ)) =
                δ ^ (η₂ / (2 * (N₀ : ℝ)) - (2 * η + μ) - 2 * β) := by
              rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
            calc 384e12 * (CJ * CI * δ ^ (-2 * β)) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ))
                = 384e12 * CJ * CI * (δ ^ (-2 * β) * (δ ^ (η₂ / 2 / (N₀ : ℝ)) * δ ^ (-2 * η - μ))) := by ring
              _ = _ := by rw [hadd]
      _ ≤ 1 := h
  · -- hnum_case1
    have h := hδ_c1 δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_left _ _))
    rw [hδ'_pow, hρ_pow]
    have hrhs : 4 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (ε₂ / (N₀ : ℝ)) =
        (4 * C ^ 2 / (4 : ℝ) ^ ε') * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
      have hadd : δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (ε₂ / (N₀ : ℝ)) =
          δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
        rw [← Real.rpow_add hδpos]; congr 1; ring
      calc 4 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (ε₂ / (N₀ : ℝ))
          = (4 * C ^ 2 / (4 : ℝ) ^ ε') * (δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (ε₂ / (N₀ : ℝ))) := by ring
        _ = _ := by rw [hadd]
    rw [hrhs]
    have hsplit : δ ^ ε'' =
        δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) *
          δ ^ ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [hsplit]
    have hle1 : δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) ≤ 4 * C ^ 2 / (4 : ℝ) ^ ε' := by
      have hpos1 : 0 < 4 * C ^ 2 / (4 : ℝ) ^ ε' := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hpos1.le
      have hcancel : (4 * C ^ 2 / (4 : ℝ) ^ ε') * ((4 : ℝ) ^ ε' / (4 * C ^ 2) *
          δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂))) =
          δ ^ (ε'' - ((1 - 1 / (N₀ : ℝ)) * ε' + 1 / (N₀ : ℝ) * ε₂)) := by
        have hne1 : (4 : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne2 : 4 * C ^ 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hδpos.le _)
  · -- hnum_case2
    have h := hδ_c2 δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hδ'_pow, hρ_pow, hρ_pow]
    have hrhs : 8 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (2 * η) *
        δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ)) =
        (8 * C ^ 2 / (4 : ℝ) ^ ε') * δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
      have hadd : δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (2 * η) *
          δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ)) =
          δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
        rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
        congr 1; ring
      calc 8 * C ^ 2 * (1 / (4 : ℝ) ^ ε' * δ ^ ((1 - 1 / (N₀ : ℝ)) * ε')) * δ ^ (2 * η) *
            δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ))
          = (8 * C ^ 2 / (4 : ℝ) ^ ε') * (δ ^ ((1 - 1 / (N₀ : ℝ)) * ε') * δ ^ (2 * η) *
              δ ^ (-η₂ / 2 / (N₀ : ℝ)) * δ ^ (ε' / (N₀ : ℝ))) := by ring
        _ = _ := by rw [hadd]
    rw [hrhs]
    have hsplit : δ ^ ε'' =
        δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) *
          δ ^ (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [hsplit]
    have hle1 : δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) ≤ 8 * C ^ 2 / (4 : ℝ) ^ ε' := by
      have hpos1 : 0 < 8 * C ^ 2 / (4 : ℝ) ^ ε' := by positivity
      have hmul := mul_le_mul_of_nonneg_left h hpos1.le
      have hcancel : (8 * C ^ 2 / (4 : ℝ) ^ ε') * ((4 : ℝ) ^ ε' / (8 * C ^ 2) *
          δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ))))) =
          δ ^ (ε'' - (ε' + 2 * η - η₂ / (2 * (N₀ : ℝ)))) := by
        have hne1 : (4 : ℝ) ^ ε' ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hne2 : 8 * C ^ 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hδpos.le _)
