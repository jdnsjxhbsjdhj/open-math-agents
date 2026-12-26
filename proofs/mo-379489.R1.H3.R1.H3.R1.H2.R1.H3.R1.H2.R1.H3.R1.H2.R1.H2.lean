import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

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

def FS (m : ℕ) (σ δ : ℝ) (T : Finset P) : Prop :=
  ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧
    ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q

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
    let e : S ≃ₗ[ℝ] S := LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    let U : S ≃ₗᵢ[ℝ] S := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hnorm_w : ‖w‖ ^ 2 = 2 - 2 * ⟪(u : S), e0⟫ := by
      dsimp [w]; rw [norm_sub_sq_real, hu, he0]; ring
    have hinner : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - 1 := by
      dsimp [w]; rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]; ring
    have hc : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hinner, hnorm_w, div_eq_iff (by rw [← hnorm_w]; exact hw_sq)]; ring
    rw [hc, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

lemma tb_subset_prism {r : ℝ} (_hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 (fun _ => -r)
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]; abel
    rw [← U.norm_map, heq, ← dist_eq_norm]; exact hdist
  have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]; constructor <;> linarith [ht.1, ht.2, h0.1, h0.2, hd0]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]; constructor <;> linarith [h1.1, h1.2, hd1]
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]; constructor <;> linarith [h2.1, h2.2, hd2]
  · dsimp [z]; rw [map_sub, LinearIsometryEquiv.apply_symm_apply]; abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by apply ENNReal.ofReal_le_ofReal; nlinarith

def flipTube (p : P) : P := (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S))

lemma tb_flip (r : ℝ) (p : P) : tb r (flipTube p) = tb r p := by
  ext x; constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (1 - t) • (p.1 : S) = p.2 + (p.1 : S) + t • -(p.1 : S) := by module
    rw [heq]; exact hdist
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (p.1 : S) + (1 - t) • -(p.1 : S) = p.2 + t • (p.1 : S) := by module
    dsimp [flipTube]; rw [heq]; exact hdist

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
    constructor
    · have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
      linarith
    · have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by abel
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one, abs_of_nonneg ht₀.1]; linarith
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = t₀ - t₁ := by rw [abs_of_neg (by linarith)]; ring
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    constructor
    · have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
      linarith
    · have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
      linarith

lemma tb_subset_of_close {r₁ α β : ℝ} {p q : P}
    (h1 : ‖(p.1 : S) - (q.1 : S)‖ ≤ α) (h2 : ‖p.2 - q.2‖ ≤ β) :
    tb r₁ p ⊆ tb (r₁ + α + β) q := by
  rintro x ⟨t, ht, hdist⟩
  refine ⟨t, ht, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have heq : x - (q.2 + t • (q.1 : S)) =
      (x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S)) := by module
  rw [heq]
  have h1' : ‖t • ((p.1 : S) - (q.1 : S))‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖(p.1 : S) - (q.1 : S)‖ ≤ 1 * α := mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one
      _ = α := one_mul α
  calc ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S))‖
      ≤ ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2)‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := norm_add_le _ _
    _ ≤ ‖x - (p.2 + t • (p.1 : S))‖ + ‖p.2 - q.2‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := by
        linarith [norm_add_le (x - (p.2 + t • (p.1 : S))) (p.2 - q.2)]
    _ ≤ r₁ + α + β := by linarith

open Classical in
noncomputable def orientTube (q p : P) : P :=
  if ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ then p else flipTube p

lemma tb_orientTube (r : ℝ) (q p : P) : tb r (orientTube q p) = tb r p := by
  classical
  unfold orientTube; split_ifs
  · rfl
  · exact tb_flip r p

lemma orientTube_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {p q : P}
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    ‖((orientTube q p).1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube q p).2 - q.2‖ ≤ 7 * r₂ := by
  classical
  have hq : ‖(q.1 : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hr₁ p q hsub with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have hplus : 1 < ‖(p.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1; linarith
    have hle : ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_pos hle]
    have hr₂_nn : 0 ≤ r₂ := by linarith [norm_nonneg ((p.1 : S) - (q.1 : S))]
    exact ⟨hd, by linarith⟩
  · have hminus : 1 < ‖(p.1 : S) - (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1; linarith
    have hnot : ¬ ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_neg hnot, flipTube]
    constructor
    · have heq : -(p.1 : S) - (q.1 : S) = -((p.1 : S) + (q.1 : S)) := by abel
      rw [heq, norm_neg]; exact hd
    · have heq : p.2 + (p.1 : S) - q.2 = (p.2 - (q.2 + (q.1 : S))) + ((p.1 : S) + (q.1 : S)) := by abel
      rw [heq]; exact (norm_add_le _ _).trans (by linarith)

lemma orientTube_coords_rev {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {op u : P}
    (hsub : tb r₁ op ⊆ tb r₂ u) :
    ‖((orientTube op u).1 : S) - (op.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube op u).2 - op.2‖ ≤ 11 * r₂ := by
  classical
  have hc := orientTube_coords hr₁ hr₂ hsub
  have heq1 : ‖(u.1 : S) - (op.1 : S)‖ = ‖(op.1 : S) - (u.1 : S)‖ := norm_sub_rev _ _
  have heq2 : ‖(u.1 : S) + (op.1 : S)‖ = ‖(op.1 : S) + (u.1 : S)‖ := by rw [add_comm]
  dsimp [orientTube] at hc ⊢
  by_cases h1 : ‖(op.1 : S) - (u.1 : S)‖ ≤ ‖(op.1 : S) + (u.1 : S)‖
  · have h1' : ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_pos h1] at hc; rw [if_pos h1']
    exact ⟨by rw [norm_sub_rev]; exact hc.1,
      by rw [norm_sub_rev]; linarith [hc.2, norm_nonneg (op.2 - u.2)]⟩
  · have h1' : ¬ ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_neg h1] at hc; rw [if_neg h1']
    simp only [flipTube] at hc ⊢
    have hd : ‖-(u.1 : S) - (op.1 : S)‖ ≤ 4 * r₂ := by
      have heq : -(u.1 : S) - (op.1 : S) = -(op.1 : S) - (u.1 : S) := by abel
      rw [heq]; exact hc.1
    refine ⟨hd, ?_⟩
    have heq : u.2 + (u.1 : S) - op.2 = -(op.2 + (op.1 : S) - u.2) - (-(u.1 : S) - (op.1 : S)) := by abel
    rw [heq]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]; linarith [hc.2]

lemma tube_trans_close {δ r : ℝ} (hδ : 0 ≤ δ) (hδr : δ ≤ 2 * r) (hr : 4 * r < 1)
    {p p₀ u : P} (hp : tb δ p ⊆ tb r u) (hp₀ : tb δ p₀ ⊆ tb r u) :
    tb δ p ⊆ tb (24 * r) p₀ := by
  have hc1 := orientTube_coords hδ hr hp
  have hc2 := orientTube_coords hδ hr hp₀
  have hd : ‖((orientTube u p).1 : S) - ((orientTube u p₀).1 : S)‖ ≤ 8 * r := by
    have heq : ((orientTube u p).1 : S) - ((orientTube u p₀).1 : S) =
        (((orientTube u p).1 : S) - (u.1 : S)) - (((orientTube u p₀).1 : S) - (u.1 : S)) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hc1.1, hc2.1])
  have hb : ‖(orientTube u p).2 - (orientTube u p₀).2‖ ≤ 14 * r := by
    have heq : (orientTube u p).2 - (orientTube u p₀).2 =
        ((orientTube u p).2 - u.2) - ((orientTube u p₀).2 - u.2) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hc1.2, hc2.2])
  have hsub := tb_subset_of_close (r₁ := δ) hd hb
  rw [tb_orientTube, tb_orientTube] at hsub
  intro x hx
  rcases hsub hx with ⟨t, ht, hdist⟩
  exact ⟨t, ht, hdist.trans (by linarith)⟩

lemma tube_overlap_close {δ ρ r : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hr : r ≤ ρ / 16)
    {p q u : P} (hq : tb δ p ⊆ tb (ρ / 4) q) (hu : tb δ p ⊆ tb r u) :
    (dist (q.1 : S) (u.1 : S) ≤ 3 * ρ ∧ dist q.2 u.2 ≤ 3 * ρ) ∨
    (dist (q.1 : S) (-(u.1 : S)) ≤ 3 * ρ ∧ dist q.2 (u.2 + (u.1 : S)) ≤ 3 * ρ) := by
  rcases tb_subset_tb_coords hδ p q hq with ⟨hdq, hbq⟩ | ⟨hdq, hbq⟩ <;>
  rcases tb_subset_tb_coords hδ p u hu with ⟨hdu, hbu⟩ | ⟨hdu, hbu⟩
  · left
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · have heq : (q.1 : S) - (u.1 : S) = ((p.1 : S) - (u.1 : S)) - ((p.1 : S) - (q.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    · have heq : q.2 - u.2 = (p.2 - u.2) - (p.2 - q.2) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  · right
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · have heq : (q.1 : S) - -(u.1 : S) = ((p.1 : S) + (u.1 : S)) - ((p.1 : S) - (q.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    · have heq : q.2 - (u.2 + (u.1 : S)) = (p.2 - (u.2 + (u.1 : S))) - (p.2 - q.2) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
  · right
    rw [dist_eq_norm, dist_eq_norm]
    have hdir : ‖(q.1 : S) - -(u.1 : S)‖ ≤ ρ + 4 * r := by
      have heq : (q.1 : S) - -(u.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (u.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨by linarith, ?_⟩
    have heq : q.2 - (u.2 + (u.1 : S)) =
        (p.2 - u.2) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - -(u.1 : S)) := by abel
    rw [heq]
    calc ‖(p.2 - u.2) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - -(u.1 : S))‖
        ≤ ‖(p.2 - u.2) - (p.2 - (q.2 + (q.1 : S)))‖ + ‖(q.1 : S) - -(u.1 : S)‖ := norm_sub_le _ _
      _ ≤ ‖p.2 - u.2‖ + ‖p.2 - (q.2 + (q.1 : S))‖ + ‖(q.1 : S) - -(u.1 : S)‖ := by
          linarith [norm_sub_le (p.2 - u.2) (p.2 - (q.2 + (q.1 : S)))]
      _ ≤ 3 * ρ := by linarith
  · left
    rw [dist_eq_norm, dist_eq_norm]
    have hdir : ‖(q.1 : S) - (u.1 : S)‖ ≤ ρ + 4 * r := by
      have heq : (q.1 : S) - (u.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) + (u.1 : S)) := by abel
      rw [heq]; exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨by linarith, ?_⟩
    have heq : q.2 - u.2 =
        (p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - (u.1 : S)) := by abel
    rw [heq]
    calc ‖(p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S))) - ((q.1 : S) - (u.1 : S))‖
        ≤ ‖(p.2 - (u.2 + (u.1 : S))) - (p.2 - (q.2 + (q.1 : S)))‖ + ‖(q.1 : S) - (u.1 : S)‖ := norm_sub_le _ _
      _ ≤ ‖p.2 - (u.2 + (u.1 : S))‖ + ‖p.2 - (q.2 + (q.1 : S))‖ + ‖(q.1 : S) - (u.1 : S)‖ := by
          linarith [norm_sub_le (p.2 - (u.2 + (u.1 : S))) (p.2 - (q.2 + (q.1 : S)))]
      _ ≤ 3 * ρ := by linarith

lemma tube_sup_contain {δ ρ r : ℝ} (hδ : 0 ≤ δ) (hρpos : 0 < ρ) (hρ : ρ ≤ 1 / 4) (hr : 4 * r < 1)
    {p q u : P} (hq : tb δ p ⊆ tb (ρ / 4) q) (hu : tb δ p ⊆ tb r u) :
    tb ρ q ⊆ tb (5 * ρ + 15 * r) u := by
  have hcq := orientTube_coords_rev hδ (by linarith) hq
  have hcu := orientTube_coords_rev hδ hr hu
  have hd : ‖((orientTube p q).1 : S) - ((orientTube p u).1 : S)‖ ≤ ρ + 4 * r := by
    have heq : ((orientTube p q).1 : S) - ((orientTube p u).1 : S) =
        (((orientTube p q).1 : S) - (p.1 : S)) - (((orientTube p u).1 : S) - (p.1 : S)) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hcq.1, hcu.1])
  have hb : ‖(orientTube p q).2 - (orientTube p u).2‖ ≤ 11 * (ρ / 4) + 11 * r := by
    have heq : (orientTube p q).2 - (orientTube p u).2 =
        ((orientTube p q).2 - p.2) - ((orientTube p u).2 - p.2) := by abel
    rw [heq]; exact (norm_sub_le _ _).trans (by linarith [hcq.2, hcu.2])
  have hsub := tb_subset_of_close (r₁ := ρ) hd hb
  rw [tb_orientTube, tb_orientTube] at hsub
  intro x hx
  rcases hsub hx with ⟨t, ht, hdist⟩
  exact ⟨t, ht, hdist.trans (by linarith)⟩

lemma exists_maximal_separated {α : Type*} [DecidableEq α] (A : Finset α)
    (close : α → α → Prop) [DecidableRel close] (hclose_symm : ∀ x y, close x y → close y x)
    (hclose_refl : ∀ x, close x x) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ close x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, close x y) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hBs, hBsep, hBcov⟩ := ih
    by_cases h : ∃ y ∈ B, close a y
    · refine ⟨B, hBs.trans (Finset.subset_insert a s), hBsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact h
      · exact hBcov x hxs
    · push Not at h
      refine ⟨insert a B, Finset.insert_subset_insert a hBs, ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxa | hxB <;>
        rcases Finset.mem_insert.mp hy with hya | hyB
        · exact (hne (hxa.trans hya.symm)).elim
        · rw [hxa]; exact h y hyB
        · rw [hya]; intro hc; exact h x hxB (hclose_symm x a hc)
        · exact hBsep x hxB y hyB hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · rw [hxa]; exact ⟨a, Finset.mem_insert_self a B, hclose_refl a⟩
        · obtain ⟨y, hyB, hxy⟩ := hBcov x hxs
          exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩

lemma exists_fin_coloring {α : Type*} [DecidableEq α] (A : Finset α) {k : ℕ} (hk : 0 < k)
    (adj : α → α → Prop) [DecidableRel adj]
    (hdeg : ∀ x ∈ A, (A.filter fun y => y ≠ x ∧ adj x y).card < k)
    (hsymm : ∀ x y, adj x y → adj y x) :
    ∃ col : α → Fin k, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y → col x ≠ col y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
  | @insert a s ha ih =>
    have hdeg_s : ∀ x ∈ s, (s.filter fun y => y ≠ x ∧ adj x y).card < k := by
      intro x hx
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg x (Finset.mem_insert_of_mem hx))
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, hy.2⟩
    obtain ⟨col, hcol⟩ := ih hdeg_s
    let nbrs : Finset α := s.filter (fun y => adj a y)
    have hnbr_lt : nbrs.card < k := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg a (Finset.mem_insert_self a s))
      intro y hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, fun hya => ha (hya ▸ hy.1), hy.2⟩
    have hused_lt : (nbrs.image col).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hnbr_lt
    have hex : ∃ c : Fin k, c ∉ nbrs.image col := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ nbrs.image col := fun c _ => hall c
      exact not_lt_of_ge (Finset.card_le_card hsub) hused_lt
    obtain ⟨c, hc⟩ := hex
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_insert.mp hx with hxa | hxs <;>
    rcases Finset.mem_insert.mp hy with hya | hys
    · exact (hne (hxa.trans hya.symm)).elim
    · rw [hxa] at hne hadj ⊢
      simp only [ite_true, if_neg (Ne.symm hne)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hadj⟩, heq.symm⟩)
    · rw [hya] at hne hadj ⊢
      simp only [if_neg hne, ite_true]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hsymm x a hadj⟩, heq⟩)
    · have hxne : x ≠ a := fun h => ha (h ▸ hxs)
      have hyne : y ≠ a := fun h => ha (h ▸ hys)
      simp only [if_neg hxne, if_neg hyne]
      exact hcol x hxs y hys hne hadj

lemma packing_bound_prod {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (u₁ u₂ : S)
    (A : Finset P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist (p.1 : S) (q.1 : S) ∨ r ≤ dist p.2 q.2)
    (hball : ∀ p ∈ A, dist (p.1 : S) u₁ ≤ R ∧ dist p.2 u₂ ≤ R) :
    (A.card : ℝ) ≤ (4 * R / r + 1) ^ 6 := by
  let box3 (c : S) (rad : ℝ) : Set S :=
    {z : S | z 0 ∈ Icc (c 0 - rad) (c 0 + rad) ∧
      z 1 ∈ Icc (c 1 - rad) (c 1 + rad) ∧ z 2 ∈ Icc (c 2 - rad) (c 2 + rad)}
  let obox3 (c : S) (rad : ℝ) : Set S :=
    {z : S | ∀ i : Fin 3, |z i - c i| < rad}
  let B (p : P) : Set (S × S) := obox3 (p.1 : S) (r / 4) ×ˢ obox3 p.2 (r / 4)
  let Big : Set (S × S) := box3 u₁ (R + r / 4) ×ˢ box3 u₂ (R + r / 4)
  have hB_meas : ∀ p : P, MeasurableSet (B p) := by
    intro p
    have ho : ∀ c : S, MeasurableSet (obox3 c (r / 4)) := fun c => by
      have : obox3 c (r / 4) = ⋂ i : Fin 3, (fun z : S => |z i - c i|) ⁻¹' Iio (r / 4) := by
        ext z; simp [obox3]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable)
    exact (ho _).prod (ho _)
  have hB_disj : Set.PairwiseDisjoint (A : Set P) B := by
    intro p hp q hq hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hcoord_dist : ∀ (a b x : S), (∀ i : Fin 3, |x i - a i| < r / 4) →
        (∀ i : Fin 3, |x i - b i| < r / 4) → dist a b < r := by
      intro a b x ha hb
      rw [dist_eq_norm]
      have hsq : ‖a - b‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hi : ∀ i : Fin 3, (a - b) i ^ 2 < (r / 2) ^ 2 := by
          intro i
          have h1 : |a i - b i| < r / 2 := by
            calc |a i - b i| = |(a i - x i) + (x i - b i)| := by ring_nf
              _ ≤ |a i - x i| + |x i - b i| := abs_add_le _ _
              _ = |x i - a i| + |x i - b i| := by rw [abs_sub_comm]
              _ < r / 4 + r / 4 := add_lt_add (ha i) (hb i)
              _ = r / 2 := by ring
          have h2 : |(a - b) i| < r / 2 := by simpa [PiLp.sub_apply] using h1
          have h3 : |(a - b) i| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg ((a - b) i)]
          simpa [sq_abs] using h3
        nlinarith [hi 0, hi 1, hi 2]
      nlinarith [norm_nonneg (a - b)]
    rcases hsep p hp q hq hne with h1 | h2
    · exact not_lt_of_ge h1 (hcoord_dist (p.1 : S) (q.1 : S) x hx1 hx2)
    · exact not_lt_of_ge h2 (hcoord_dist p.2 q.2 y hy1 hy2)
  have hB_sub : (⋃ p ∈ A, B p) ⊆ Big := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion] at hxy
    rcases hxy with ⟨p, hpA, hx, hy⟩
    obtain ⟨hd1, hd2⟩ := hball p hpA
    have hstep : ∀ (v u c : S), dist c u ≤ R → (∀ i : Fin 3, |v i - c i| < r / 4) →
        v ∈ box3 u (R + r / 4) := by
      intro v u c hdc hv
      have hcoord : ∀ i : Fin 3, v i ∈ Icc (u i - (R + r / 4)) (u i + (R + r / 4)) := by
        intro i
        have hc_le : |c i - u i| ≤ R := by
          have := PiLp.norm_apply_le (c - u) i
          rw [← dist_eq_norm] at this; exact this.trans hdc
        have htri : |v i - u i| ≤ R + r / 4 := by
          calc |v i - u i| = |(v i - c i) + (c i - u i)| := by ring_nf
            _ ≤ |v i - c i| + |c i - u i| := abs_add_le _ _
            _ ≤ r / 4 + R := add_le_add (hv i).le hc_le
            _ = R + r / 4 := by ring
        have habs := abs_le.mp htri; exact ⟨by linarith, by linarith⟩
      exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
    exact ⟨hstep x u₁ (p.1 : S) hd1 hx, hstep y u₂ p.2 hd2 hy⟩
  have hB_vol : ∀ p : P, ENNReal.ofReal ((r / 2) ^ 6) ≤ volume (B p) := by
    intro p
    have hbox_sub : ∀ c : S,
        {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
          z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
          z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} ⊆ obox3 c (r / 4) := by
      intro c z ⟨h0, h1, h2⟩ i
      fin_cases i
      · change |z 0 - c 0| < r / 4; exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |z 1 - c 1| < r / 4; exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · change |z 2 - c 2| < r / 4; exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have ho_vol : ∀ c : S, ENNReal.ofReal ((r / 2) ^ 3) ≤ volume (obox3 c (r / 4)) := by
      intro c
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
      let ioo : Set (Fin 3 → ℝ) := Set.univ.pi ![Ioo (c 0 - r / 4) (c 0 + r / 4),
        Ioo (c 1 - r / 4) (c 1 + r / 4), Ioo (c 2 - r / 4) (c 2 + r / 4)]
      have hpre : {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
            z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
            z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} =
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, ioo, Set.mem_univ_pi]
        constructor
        · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        · intro h; exact ⟨h 0, h 1, h 2⟩
      have hmeas_ioo : MeasurableSet ioo :=
        MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ioo)
      calc ENNReal.ofReal ((r / 2) ^ 3)
          = volume ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo) := by
              rw [hmp.measure_preimage hmeas_ioo.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Real.volume_Ioo]
              have hr2 : 0 ≤ r / 2 := by positivity
              have hs0 : c 0 + r / 4 - (c 0 - r / 4) = r / 2 := by ring
              have hs1 : c 1 + r / 4 - (c 1 - r / 4) = r / 2 := by ring
              have hs2 : c 2 + r / 4 - (c 2 - r / 4) = r / 2 := by ring
              rw [hs0, hs1, hs2, ← ENNReal.ofReal_mul hr2, ← ENNReal.ofReal_mul (mul_nonneg hr2 hr2)]
              congr 1; ring
        _ ≤ volume (obox3 c (r / 4)) := by rw [← hpre]; exact measure_mono (hbox_sub c)
    dsimp [B]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    calc ENNReal.ofReal ((r / 2) ^ 6)
        = ENNReal.ofReal ((r / 2) ^ 3) * ENNReal.ofReal ((r / 2) ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ volume (obox3 (p.1 : S) (r / 4)) * volume (obox3 p.2 (r / 4)) :=
            mul_le_mul' (ho_vol _) (ho_vol _)
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    dsimp [Big]; rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hb : ∀ c : S, volume (box3 c (R + r / 4)) = ENNReal.ofReal ((2 * R + r / 2) ^ 3) := by
      intro c
      have h := volume_box_Icc (a₀ := c 0 - (R + r / 4)) (b₀ := c 0 + (R + r / 4))
        (a₁ := c 1 - (R + r / 4)) (b₁ := c 1 + (R + r / 4))
        (a₂ := c 2 - (R + r / 4)) (b₂ := c 2 + (R + r / 4))
        (by linarith) (by linarith) (by linarith)
      rw [h]; congr 1; ring
    rw [hb u₁, hb u₂, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hchain : ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6) ≤ ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    calc ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6)
        = ∑ _p ∈ A, ENNReal.ofReal ((r / 2) ^ 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ A, volume (B p) := Finset.sum_le_sum fun p _ => hB_vol p
      _ = volume (⋃ p ∈ A, B p) := (measure_biUnion_finset hB_disj fun p _ => hB_meas p).symm
      _ ≤ volume Big := measure_mono hB_sub
      _ = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := hBig_vol
  have hreal : (A.card : ℝ) * (r / 2) ^ 6 ≤ (2 * R + r / 2) ^ 6 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hpos : (0 : ℝ) < (r / 2) ^ 6 := by positivity
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ) ≤ (2 * R + r / 2) ^ 6 / (r / 2) ^ 6 := hreal
    _ = ((2 * R + r / 2) / (r / 2)) ^ 6 := (div_pow _ _ 6).symm
    _ = (4 * R / r + 1) ^ 6 := by congr 1; field_simp [hr.ne']; ring

open Classical in
lemma exists_measurable_plany_normal (δ θ : ℝ) (T : Finset P) (V : Set S) :
    ∃ n : S → D, Measurable n ∧
      ∀ x ∈ V, (∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card) →
        (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ θ).card := by
  classical
  let good : Finset P → Prop := fun F =>
    ∃ n₀ : D, F.card ≤ 8 * (F.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pickN : Finset P → D := fun F => if h : good F then Classical.choose h else d₀
  let F_of (x : S) : Finset P := T.filter (fun p => x ∈ tb δ p)
  let n : S → D := fun x => pickN (F_of x)
  refine ⟨n, ?_, ?_⟩
  · intro U _hU
    let fiber : Finset P → Set S := fun F =>
      (⋂ p ∈ F, tb δ p) ∩ (⋂ p ∈ T \ F, (tb δ p)ᶜ)
    have hpre : n ⁻¹' U = ⋃ F ∈ T.powerset.filter (fun F => pickN F ∈ U), fiber F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hxU
        refine ⟨F_of x, ⟨Finset.filter_subset _ _, hxU⟩, ?_, ?_⟩
        · simp only [Set.mem_iInter, F_of, Finset.mem_filter]; intro p ⟨_, hp⟩; exact hp
        · simp only [Set.mem_iInter, Finset.mem_sdiff, F_of, Finset.mem_filter, Set.mem_compl_iff]
          intro p ⟨hpT, hnot⟩ hmem; exact hnot ⟨hpT, hmem⟩
      · rintro ⟨F, ⟨hFT, hFU⟩, hxF, hxNotF⟩
        have hEq : F_of x = F := by
          ext p; simp only [F_of, Finset.mem_filter]; constructor
          · rintro ⟨hpT, hmem⟩; by_contra hpF
            exact Set.mem_iInter₂.mp hxNotF p (Finset.mem_sdiff.mpr ⟨hpT, hpF⟩) hmem
          · intro hpF; exact ⟨hFT hpF, Set.mem_iInter₂.mp hxF p hpF⟩
        dsimp [n]; rw [hEq]; exact hFU
    rw [hpre]
    refine Finset.measurableSet_biUnion _ fun F _ => ?_
    exact (Finset.measurableSet_biInter F fun p _ => measurableSet_tb δ p).inter
      (Finset.measurableSet_biInter (T \ F) fun p _ => (measurableSet_tb δ p).compl)
  · intro x _hxV ⟨n₀, hcard⟩
    have hgood : good (F_of x) := by
      refine ⟨n₀, ?_⟩; simpa only [F_of, Finset.filter_filter] using hcard
    have hspec := Classical.choose_spec hgood
    have hn_eq : n x = Classical.choose hgood := by simp [n, pickN, hgood]
    rw [hn_eq]; simpa only [F_of, Finset.filter_filter] using hspec

lemma thr_rpow_le_one {K α : ℝ} (hK : 0 < K) (hα : 0 < α) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → K * δ ^ α ≤ 1 := by
  let δ₀ : ℝ := min (1 / 2 : ℝ) ((1 / (K + 1)) ^ (1 / α))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, ?_⟩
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

lemma exists_rpow_le_one_finset {ι : Type*} (s : Finset ι) (K α : ι → ℝ)
    (hK : ∀ i ∈ s, 0 < K i) (hα : ∀ i ∈ s, 0 < α i) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ i ∈ s, K i * δ ^ (α i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨δ₁, hδ₁p, hδ₁1, h1⟩ := thr_rpow_le_one (hK a (Finset.mem_insert_self a t))
      (hα a (Finset.mem_insert_self a t))
    obtain ⟨δ₂, hδ₂p, hδ₂1, h2⟩ := ih
      (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      (fun i hi => hα i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ δ₂, lt_min hδ₁p hδ₂p, lt_of_le_of_lt (min_le_left _ _) hδ₁1, ?_⟩
    intro δ hδp hδl i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact h1 δ hδp (hδl.trans (min_le_left _ _))
    · exact h2 δ hδp (hδl.trans (min_le_right _ _)) i hit

lemma sum_union_le_ennreal {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have hun : s ∪ t = s ∪ (t \ s) := (Finset.union_sdiff_self_eq_union).symm
  rw [hun, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset Finset.sdiff_subset)

lemma sum_biUnion_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ≥0∞) : ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_union_le_ennreal (t a) (s.biUnion t) f).trans (add_le_add le_rfl ih)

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

lemma mem_filter_any {α : Type*} {p : α → Prop} (i : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p i s ↔ a ∈ s ∧ p a := Finset.mem_filter

lemma aux_cancel (a d : ℝ) (hd : d ≠ 0) : d * (a / (16 * d)) = a / 16 := by
  field_simp

set_option maxHeartbeats 4000000 in
open Classical in
lemma extract_Q2_core
    {m₁ m₂ N₀ L : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) (hN₀ : 5 ≤ N₀) (hL : 2 ≤ L)
    {σ σ₁ σ₂ η δ : ℝ} (hσ : 0 < σ) (_hσ₁ : 0 < σ₁) (_hσ₂ : 0 < σ₂) (hη : 0 < η)
    (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hρle : δ ^ ((1 : ℝ) / (N₀ : ℝ)) ≤ 1 / 4)
    (hδ'le : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) ≤ 1 / 2)
    (hr0_le : 24 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) ≤
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8)
    (hδ_le_2r0 : δ ≤ 2 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)))
    (hsub_num : ∀ j ∈ Finset.Ioo 0 m₁,
      let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
      let δ' : ℝ := δ / (4 * ρ)
      let r_j : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
      r_j ≤ ρ / 16 ∧
      δ' + 75 * r_j / (4 * ρ) ≤ δ' ^ ((j : ℝ) / (m₁ : ℝ)) ∧
      (64 * 8 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)) *
        δ ^ (-2 * η - σ) * (ρ / r_j) ^ 2 ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2)
    (hsup2_num : ∀ j ∈ Finset.Ioo 0 m₂,
      let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
      let r_s : ℝ := δ ^ (((m₁ * (L * j + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
      4 * r_s < 1 ∧
      5 * ρ + 15 * r_s ≤ ρ ^ ((j : ℝ) / (m₂ : ℝ)) ∧
      δ ^ (-σ) / r_s ^ 2 ≤ ρ ^ (-σ₂) / (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2)
    (T : Finset P) (V : Set S)
    (hnc : NC δ η T V) (hfs : FS (L * N₀ * m₁ * m₂) σ δ T)
    (hpl : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
      ∫⁻ x in {x ∈ V | ∃ n : D, (T.filter fun p => x ∈ tb δ p).card ≤
        8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n : S)⟫| ≤ δ ^ ((1 : ℝ) / (N₀ : ℝ))).card},
        ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x) :
    let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    let δ' : ℝ := δ / (4 * ρ)
    let r₀ : ℝ := δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    ∃ (n : S → D) (Q₂ : Finset P) (T_of : P → Finset P),
      Measurable n ∧ Q₂ ⊆ T ∧
      (∀ q₁ ∈ Q₂, ∀ q₂ ∈ Q₂, q₁ ≠ q₂ →
        ρ ≤ dist (q₁.1 : S) (q₂.1 : S) ∨ ρ ≤ dist q₁.2 q₂.2) ∧
      (Q₂.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 ∧
      (∀ q ∈ Q₂, T_of q ⊆ T) ∧
      Set.PairwiseDisjoint (Q₂ : Set P) T_of ∧
      (∀ q ∈ Q₂, ∀ p ∈ T_of q, tb δ p ⊆ tb (ρ / 4) q) ∧
      (∀ q ∈ Q₂, (T.card : ℝ) * δ ^ η / (640 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (δ ^ (-σ) / r₀ ^ 2)) ≤
        ((T_of q).card : ℝ)) ∧
      (∀ q ∈ Q₂, ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r_j : ℝ) (U_j : Finset P),
        0 < r_j ∧ r_j ≤ ρ / 16 ∧
        δ' + 75 * r_j / (4 * ρ) ≤ δ' ^ ((j : ℝ) / (m₁ : ℝ)) ∧
        (U_j.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ∧
        ∀ p ∈ T_of q, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u) ∧
      FS m₂ σ₂ ρ Q₂ ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * ((65 ^ 6 + 1 : ℕ) : ℝ))) ≤
        ∑ q ∈ Q₂, ∫⁻ x in V, ∑ p ∈ T_of q,
          if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
  classical
  let m : ℕ := L * N₀ * m₁ * m₂
  let ρ : ℝ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
  let δ' : ℝ := δ / (4 * ρ)
  let r₀ : ℝ := δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / (m : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos _
  have hr₀pos : 0 < r₀ := Real.rpow_pos_of_pos hδpos _
  rcases hnc with ⟨hVmeas, hTne, _hTbd, _hTsep, _hTcard, hTwolff, _hTshade⟩
  -- Step 1: Extract measurable plany normal field n
  obtain ⟨n, hn_meas, hn_spec⟩ := exists_measurable_plany_normal δ ρ T V
  let wp (p : P) : ℝ≥0∞ :=
    ∫⁻ x in V, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0
  have hmeas_term : ∀ p : P, Measurable (fun x : S =>
      if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) := by
    intro p
    have hcond : MeasurableSet {x : S | |⟪(p.1 : S), (n x : S)⟫| ≤ ρ} := by
      have hcont : Continuous (fun d : D => |⟪(p.1 : S), (d : S)⟫|) :=
        (continuous_const.inner continuous_subtype_val).abs
      exact measurableSet_Iic.preimage (hcont.measurable.comp hn_meas)
    exact Measurable.ite hcond (measurable_const.indicator (measurableSet_tb δ p)) measurable_const
  have hwp_le : ∀ p : P, wp p ≤ ENNReal.ofReal (8 * δ ^ 2) := by
    intro p
    calc wp p ≤ ∫⁻ x in V, (tb δ p).indicator (1 : S → ℝ≥0∞) x := by
            refine lintegral_mono fun x => ?_
            split_ifs
            · exact le_rfl
            · exact bot_le
      _ = volume (tb δ p ∩ V) := by
            rw [lintegral_indicator_one (measurableSet_tb δ p),
              Measure.restrict_apply (measurableSet_tb δ p)]
      _ ≤ volume (tb δ p) := measure_mono Set.inter_subset_left
      _ ≤ ENNReal.ofReal (8 * δ ^ 2) := volume_tb_le hδpos hδhalf p
  have htotal_pl : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤ ∑ p ∈ T, wp p := by
    let Vp : Set S := {x ∈ V | ∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
      8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ).card}
    have hpt : ∀ x ∈ Vp,
        ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x ≤
          8 * ∑ p ∈ T, if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
      intro x hx
      have hcard := hn_spec x hx.1 hx.2
      have hL : ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x =
          ((T.filter fun p => x ∈ tb δ p).card : ℝ≥0∞) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : x ∈ tb δ p <;> simp [Set.indicator, h]
      have hR : ∑ p ∈ T, (if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
          ((T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ ρ).card : ℝ≥0∞) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h1 : x ∈ tb δ p <;> by_cases h2 : |⟪(p.1 : S), (n x : S)⟫| ≤ ρ <;>
          simp [Set.indicator, h1, h2]
      rw [hL, hR]
      exact_mod_cast hcard
    have hVp_meas : MeasurableSet Vp := by
      have heq : Vp = V ∩ ⋃ A ∈ T.powerset.filter (fun A => ∃ n₀ : D, A.card ≤
          8 * (A.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ).card),
          ((⋂ p ∈ A, tb δ p) ∩ (⋂ p ∈ T \ A, (tb δ p)ᶜ)) := by
        ext x; simp only [Vp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion,
          Finset.mem_filter, Finset.mem_powerset, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨hxV, n₀, hn₀⟩
          refine ⟨hxV, T.filter (fun p => x ∈ tb δ p), ⟨Finset.filter_subset _ _, n₀, ?_⟩, ?_, ?_⟩
          · have hf : (T.filter fun p => x ∈ tb δ p).filter (fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) =
                T.filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) := by
              ext p; simp [Finset.mem_filter, and_assoc]
            rw [hf]; exact hn₀
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p ⟨hpT, hpnot⟩ hxin; exact hpnot (Finset.mem_filter.mpr ⟨hpT, hxin⟩)
        · rintro ⟨hxV, A, ⟨hAsub, n₀, hn₀⟩, hAin, hAout⟩
          have hAf : T.filter (fun p => x ∈ tb δ p) = A := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpT, hxin⟩; by_contra hnot; exact hAout p ⟨hpT, hnot⟩ hxin
            · intro hpA; exact ⟨hAsub hpA, hAin p hpA⟩
          refine ⟨hxV, n₀, ?_⟩
          have hf : T.filter (fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) =
              A.filter (fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ ρ) := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpT, hxin, hang⟩; exact ⟨hAf ▸ Finset.mem_filter.mpr ⟨hpT, hxin⟩, hang⟩
            · rintro ⟨hpA, hang⟩; exact ⟨hAsub hpA, hAin p hpA, hang⟩
          rw [hAf, hf]; exact hn₀
      rw [heq]
      refine hVmeas.inter (Finset.measurableSet_biUnion _ fun A _ => ?_)
      exact (Finset.measurableSet_biInter _ fun p _ => measurableSet_tb δ p).inter
        (Finset.measurableSet_biInter _ fun p _ => (measurableSet_tb δ p).compl)
    have hint1 : ∫⁻ x in Vp, ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x ≤
        8 * ∫⁻ x in V, ∑ p ∈ T,
          if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 := by
      calc ∫⁻ x in Vp, ∑ p ∈ T, (tb δ p).indicator (1 : S → ℝ≥0∞) x
          ≤ ∫⁻ x in Vp, 8 * ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              setLIntegral_mono' hVp_meas hpt
        _ = 8 * ∫⁻ x in Vp, ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              lintegral_const_mul _ (Finset.measurable_sum T fun p _ => hmeas_term p)
        _ ≤ 8 * ∫⁻ x in V, ∑ p ∈ T,
              if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0 :=
              mul_le_mul' le_rfl (lintegral_mono_set (fun _ hx => hx.1))
    have hsum_eq : ∫⁻ x in V, ∑ p ∈ T,
        (if |⟪(p.1 : S), (n x : S)⟫| ≤ ρ then (tb δ p).indicator (1 : S → ℝ≥0∞) x else 0) =
        ∑ p ∈ T, wp p :=
      lintegral_finsetSum T (fun p _ => hmeas_term p)
    rw [hsum_eq] at hint1
    have h8 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) =
        8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) := by
      have h8e : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
      rw [h8e, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    have hle8 : 8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤ 8 * ∑ p ∈ T, wp p :=
      h8 ▸ hpl.trans hint1
    have h8inv : (8 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)
        = (8 : ℝ≥0∞)⁻¹ * (8 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)) := by
            rw [← mul_assoc (8 : ℝ≥0∞)⁻¹, h8inv, one_mul]
      _ ≤ (8 : ℝ≥0∞)⁻¹ * (8 * ∑ p ∈ T, wp p) := mul_le_mul' le_rfl hle8
      _ = ∑ p ∈ T, wp p := by
            rw [← mul_assoc (8 : ℝ≥0∞)⁻¹, h8inv, one_mul]
  -- Step 2: Apply FS at scale r₀, replace by representatives Q_rep ⊆ T, take maximal (ρ/16)-net Q_net
  have hk0_mem : (L + 1) * m₁ * m₂ ∈ Finset.Ioo 0 m := by
    rw [Finset.mem_Ioo]
    have hm12 : 0 < m₁ * m₂ := by nlinarith
    constructor
    · positivity
    · dsimp [m]
      have h1 : L + 1 < L * N₀ := by nlinarith
      calc (L + 1) * m₁ * m₂ = (L + 1) * (m₁ * m₂) := by ring
        _ < (L * N₀) * (m₁ * m₂) := Nat.mul_lt_mul_of_pos_right h1 hm12
        _ = L * N₀ * m₁ * m₂ := by ring
  obtain ⟨Q_raw, hQraw_card, hQraw_cov⟩ := hfs ((L + 1) * m₁ * m₂) hk0_mem
  let Q_used : Finset P := Q_raw.filter (fun u => ∃ p ∈ T, tb δ p ⊆ tb r₀ u)
  let rep (u : P) : P := if h : ∃ p ∈ T, tb δ p ⊆ tb r₀ u then Classical.choose h else u
  let Q_rep : Finset P := Q_used.image rep
  have hQrep_sub : Q_rep ⊆ T := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
    have hex : ∃ p ∈ T, tb δ p ⊆ tb r₀ u := (Finset.mem_filter.mp hu).2
    dsimp only [rep]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
  have hQrep_card : (Q_rep.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 := by
    have hle : (Q_rep.card : ℝ) ≤ (Q_raw.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    exact hle.trans hQraw_card
  have hQrep_cov : ∀ p ∈ T, ∃ q ∈ Q_rep, tb δ p ⊆ tb (24 * r₀) q := by
    intro p hp
    obtain ⟨u, hu_raw, hpu⟩ := hQraw_cov p hp
    have hex : ∃ p' ∈ T, tb δ p' ⊆ tb r₀ u := ⟨p, hp, hpu⟩
    have hu_used : u ∈ Q_used := Finset.mem_filter.mpr ⟨hu_raw, hex⟩
    refine ⟨rep u, Finset.mem_image_of_mem rep hu_used, ?_⟩
    have hrep_sub : tb δ (rep u) ⊆ tb r₀ u := by
      dsimp only [rep]; rw [dif_pos hex]; exact (Classical.choose_spec hex).2
    exact tube_trans_close hδpos.le hδ_le_2r0 (by linarith) hpu hrep_sub
  -- Maximal (ρ/16)-separated net Q_net ⊆ Q_rep
  let close16 : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < ρ / 16 ∧ dist a.2 b.2 < ρ / 16
  obtain ⟨Q_net, hQnet_sub, hQnet_sep, hQnet_cov⟩ :=
    exists_maximal_separated Q_rep close16
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
      (fun x => ⟨by simp [show 0 < ρ / 16 by positivity], by simp [show 0 < ρ / 16 by positivity]⟩)
  have hQnet_covT : ∀ p ∈ T, ∃ q ∈ Q_net, tb δ p ⊆ tb (ρ / 4) q := by
    intro p hp
    obtain ⟨qr, hqr, hpqr⟩ := hQrep_cov p hp
    obtain ⟨q, hq, hcl⟩ := hQnet_cov qr hqr
    refine ⟨q, hq, ?_⟩
    have h1 := tb_subset_of_close (r₁ := 24 * r₀) (p := qr) (q := q) hcl.1.le hcl.2.le
    intro x hx
    rcases h1 (hpqr hx) with ⟨t, ht, hd⟩
    exact ⟨t, ht, hd.trans (by linarith [hcl.1, hcl.2, hr0_le])⟩
  -- Disjoint assignment T → Q_net
  let assign (p : P) : P := if h : p ∈ T then Classical.choose (hQnet_covT p h) else p
  let T_of (q : P) : Finset P := T.filter (fun p => assign p = q)
  have hTof_sub : ∀ q, T_of q ⊆ T := fun q => Finset.filter_subset _ _
  have hTof_disj : Set.PairwiseDisjoint (Q_net : Set P) T_of := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hTof_in : ∀ q ∈ Q_net, ∀ p ∈ T_of q, tb δ p ⊆ tb (ρ / 4) q := by
    intro q _ p hp
    have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
    have hass : assign p = q := (Finset.mem_filter.mp hp).2
    rw [← hass]; dsimp only [assign]; rw [dif_pos hpT]
    exact (Classical.choose_spec (hQnet_covT p hpT)).2
  -- Step 3: Greedy coloring of Q_net with Δcol = 65^6 + 1 colors (isolated so Fin Δcol does not leak)
  have hΔpos : (0 : ℝ) < ((65 ^ 6 + 1 : ℕ) : ℝ) := by norm_num
  have hΔne : ((65 ^ 6 + 1 : ℕ) : ℝ) ≠ 0 := hΔpos.ne'
  have hC13pos : (0 : ℝ) < ((2 * 13 ^ 6 : ℕ) : ℝ) := by norm_num
  have hQ₁_ex : ∃ Q₁ ⊆ Q_net,
      (∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₁, q₁ ≠ q₂ →
        ρ ≤ dist (q₁.1 : S) (q₂.1 : S) ∨ ρ ≤ dist q₁.2 q₂.2) ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * ((65 ^ 6 + 1 : ℕ) : ℝ))) ≤
        ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p := by
    let Δcol : ℕ := 65 ^ 6 + 1
    let adj : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < ρ ∧ dist a.2 b.2 < ρ
    have hdeg : ∀ x ∈ Q_net, (Q_net.filter fun y => y ≠ x ∧ adj x y).card < Δcol := by
      intro x _hx
      let nbr := Q_net.filter (fun y => y ≠ x ∧ adj x y)
      have hsep_nbr : ∀ p ∈ nbr, ∀ q ∈ nbr, p ≠ q →
          ρ / 16 ≤ dist (p.1 : S) (q.1 : S) ∨ ρ / 16 ≤ dist p.2 q.2 := by
        intro p hp q hq hne
        have hnot := hQnet_sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne
        dsimp [close16] at hnot
        by_cases h1 : ρ / 16 ≤ dist (p.1 : S) (q.1 : S)
        · exact Or.inl h1
        · right; push Not at h1; by_contra h2; push Not at h2; exact hnot ⟨h1, h2⟩
      have hball_nbr : ∀ p ∈ nbr, dist (p.1 : S) (x.1 : S) ≤ ρ ∧ dist p.2 x.2 ≤ ρ := by
        intro p hp
        have hadj := (Finset.mem_filter.mp hp).2.2
        exact ⟨by rw [dist_comm]; exact hadj.1.le, by rw [dist_comm]; exact hadj.2.le⟩
      have hpack := packing_bound_prod (r := ρ / 16) (R := ρ) (by positivity) hρpos.le
        (x.1 : S) x.2 nbr hsep_nbr hball_nbr
      have hval : (4 * ρ / (ρ / 16) + 1) ^ 6 = ((65 ^ 6 : ℕ) : ℝ) := by
        have : 4 * ρ / (ρ / 16) + 1 = 65 := by field_simp [hρpos.ne']; ring
        rw [this]; norm_num
      rw [hval] at hpack
      have hnat : nbr.card ≤ 65 ^ 6 := by exact_mod_cast hpack
      change nbr.card < Δcol
      dsimp [Δcol]; omega
    obtain ⟨col, hcol⟩ := exists_fin_coloring Q_net (k := Δcol) (by dsimp [Δcol]; norm_num) adj hdeg
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
    have hsum_part : ∑ p ∈ T, wp p = ∑ c : Fin Δcol, ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p := by
      have h1 : ∑ p ∈ T, wp p = ∑ q ∈ Q_net, ∑ p ∈ T_of q, wp p := by
        rw [← Finset.sum_biUnion hTof_disj]
        congr 1; ext p; simp only [Finset.mem_biUnion, T_of, Finset.mem_filter]
        constructor
        · intro hpT
          have hq := (Classical.choose_spec (hQnet_covT p hpT)).1
          exact ⟨assign p, by dsimp only [assign]; rw [dif_pos hpT]; exact hq, hpT, rfl⟩
        · rintro ⟨_, _, hpT, _⟩; exact hpT
      rw [h1]
      exact (Finset.sum_fiberwise_of_maps_to (s := Q_net) (t := Finset.univ) (g := col) (fun _ _ => Finset.mem_univ _)
        (fun q => ∑ p ∈ T_of q, wp p)).symm
    have hsum' : ENNReal.ofReal (((Finset.univ : Finset (Fin Δcol)).card : ℝ) *
        ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)))) ≤
        ∑ c : Fin Δcol, ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p := by
      rw [← hsum_part, Finset.card_univ, Fintype.card_fin]
      have heq : (Δcol : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / 16 := aux_cancel _ _ hΔne
      rw [heq]; exact htotal_pl
    have hnn_c : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
        (mul_nonneg (by norm_num) hΔpos.le)
    obtain ⟨c_win, _, hc_win⟩ := exists_ge_of_sum_ge_ennreal Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by dsimp [Δcol]; norm_num⟩⟩)
      (fun c => ∑ q ∈ Q_net.filter (fun q => col q = c), ∑ p ∈ T_of q, wp p)
      hnn_c hsum'
    refine ⟨Q_net.filter (fun q => col q = c_win), Finset.filter_subset _ _, ?_, hc_win⟩
    intro q₁ h1 q₂ h2 hne
    have hcol_eq : col q₁ = col q₂ := (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
    have hnot_adj : ¬ adj q₁ q₂ := fun hadj =>
      hcol q₁ (Finset.filter_subset _ _ h1) q₂ (Finset.filter_subset _ _ h2) hne hadj hcol_eq
    dsimp [adj] at hnot_adj
    by_cases hd1 : ρ ≤ dist (q₁.1 : S) (q₂.1 : S)
    · exact Or.inl hd1
    · right; push Not at hd1; by_contra hd2; push Not at hd2; exact hnot_adj ⟨hd1, hd2⟩
  obtain ⟨Q₁, hQ₁_sub_net, hQ₁_sep, hc_win⟩ := hQ₁_ex
  let Δcol : ℕ := 65 ^ 6 + 1
  have hQ₁_sub_T : Q₁ ⊆ T := hQ₁_sub_net.trans (hQnet_sub.trans hQrep_sub)
  have hQ₁_card : (Q₁.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 := by
    have hle : (Q₁.card : ℝ) ≤ (Q_rep.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hQ₁_sub_net).trans (Finset.card_le_card hQnet_sub)
    exact hle.trans hQrep_card
  -- Upper bound on |T_of q| for q ∈ Q₁ by CWA
  have hTof_ub : ∀ q ∈ Q₁, ((T_of q).card : ℝ) ≤ δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
    intro q hq
    obtain ⟨U, x₀, hpr⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hin : ∀ p ∈ T_of q, tb δ p ⊆ prism U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4)) :=
      fun p hp => (hTof_in q (hQ₁_sub_net hq) p hp).trans hpr
    have hw := hTwolff U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) (T_of q) (hTof_sub q) hin
    have hvol : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    exact hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hδpos.le _)) (Nat.cast_nonneg _))
  have hmass_q_ub : ∀ q ∈ Q₁,
      ∑ p ∈ T_of q, wp p ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
    intro q hq
    calc ∑ p ∈ T_of q, wp p
        ≤ ∑ _p ∈ T_of q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ => hwp_le p
      _ = ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            have := mul_le_mul_of_nonneg_right (hTof_ub q hq) (by positivity : 0 ≤ 8 * δ ^ 2)
            linarith
  -- Step 4: Filter Q₁ by heavy M_low and sub-scale coverings U_j
  let M_low : ℝ := (T.card : ℝ) * δ ^ η / (640 * (Δcol : ℝ) * (δ ^ (-σ) / r₀ ^ 2))
  -- For each j ∈ Ioo 0 m₁, get U_j from FS at k_sub(j)
  have hsub_ex : ∀ j ∈ Finset.Ioo 0 m₁, ∃ U_j : Finset P,
      let r_j : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / (m : ℝ))
      (U_j.card : ℝ) ≤ δ ^ (-σ) / r_j ^ 2 ∧ ∀ p ∈ T, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hk_mem : m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]
      constructor
      · positivity
      · dsimp [m]
        have h1 : L * m₁ + L * j * (N₀ - 1) + 1 < L * N₀ * m₁ := by
          have hjle : j + 1 ≤ m₁ := hj.2
          have hsub : N₀ = (N₀ - 1) + 1 := by omega
          have hstep : L * j * (N₀ - 1) + L * (N₀ - 1) ≤ L * m₁ * (N₀ - 1) := by
            have : j + 1 ≤ m₁ := hjle
            calc L * j * (N₀ - 1) + L * (N₀ - 1) = L * (j + 1) * (N₀ - 1) := by ring
              _ ≤ L * m₁ * (N₀ - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
          have hge2 : 2 ≤ L * (N₀ - 1) := by
            have h1 : 1 ≤ N₀ - 1 := by omega
            calc 2 ≤ L := hL
              _ = L * 1 := (Nat.mul_one L).symm
              _ ≤ L * (N₀ - 1) := Nat.mul_le_mul_left L h1
          have hsplit : L * N₀ * m₁ = L * m₁ + L * m₁ * (N₀ - 1) := by
            calc L * N₀ * m₁ = L * ((N₀ - 1) + 1) * m₁ := by rw [← hsub]
              _ = L * m₁ + L * m₁ * (N₀ - 1) := by ring
          omega
        calc m₂ * (L * m₁ + L * j * (N₀ - 1) + 1)
            < m₂ * (L * N₀ * m₁) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
          _ = L * N₀ * m₁ * m₂ := by ring
    exact hfs _ hk_mem
  let U_of (j : ℕ) : Finset P := if h : j ∈ Finset.Ioo 0 m₁ then Classical.choose (hsub_ex j h) else ∅
  let r_sub (j : ℕ) : ℝ := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / (m : ℝ))
  let U_jq (j : ℕ) (q : P) : Finset P :=
    (U_of j).filter (fun u => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u)
  let B_sub (j : ℕ) : ℝ :=
    (64 * 8 * (Δcol : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)) * δ ^ (-2 * η - σ) * (ρ / r_sub j) ^ 2
  -- Overlap bound: each u ∈ U_of j belongs to U_jq j q for at most 2 * 13^6 values of q ∈ Q₁
  have hoverlap : ∀ j ∈ Finset.Ioo 0 m₁,
      ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := by
    intro j hj
    have hrj_le : r_sub j ≤ ρ / 16 := (hsub_num j hj).1
    have hswap : ∑ q ∈ Q₁, (U_jq j q).card =
        ∑ u ∈ U_of j, (Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card := by
      simp only [U_jq, Finset.card_filter]
      exact Finset.sum_comm
    have hcast : ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) =
        ∑ u ∈ U_of j, ((Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast]
    calc ∑ u ∈ U_of j, ((Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u).card : ℝ)
        ≤ ∑ _u ∈ U_of j, ((2 * 13 ^ 6 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun u _hu => ?_
            let A := Q₁.filter fun q => ∃ p ∈ T_of q, tb δ p ⊆ tb (r_sub j) u
            let A₁ := A.filter fun q => dist (q.1 : S) (u.1 : S) ≤ 3 * ρ ∧ dist q.2 u.2 ≤ 3 * ρ
            let A₂ := A.filter fun q => dist (q.1 : S) (-(u.1 : S)) ≤ 3 * ρ ∧ dist q.2 (u.2 + (u.1 : S)) ≤ 3 * ρ
            have hA_sub : A ⊆ A₁ ∪ A₂ := by
              intro q hq
              have hq1 : q ∈ Q₁ := (Finset.mem_filter.mp hq).1
              obtain ⟨p, hp, hpu⟩ := (Finset.mem_filter.mp hq).2
              have hpq : tb δ p ⊆ tb (ρ / 4) q := hTof_in q (hQ₁_sub_net hq1) p hp
              rcases tube_overlap_close hδpos.le hρpos hrj_le hpq hpu with h | h
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)
            have h1 := packing_bound_prod (r := ρ) (R := 3 * ρ) hρpos (by positivity)
              (u.1 : S) u.2 A₁
              (fun a ha b hb hne => hQ₁_sep a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hne)
              (fun a ha => (Finset.mem_filter.mp ha).2)
            have h2 := packing_bound_prod (r := ρ) (R := 3 * ρ) hρpos (by positivity)
              (-(u.1 : S)) (u.2 + (u.1 : S)) A₂
              (fun a ha b hb hne => hQ₁_sep a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
                b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 hne)
              (fun a ha => (Finset.mem_filter.mp ha).2)
            have hval : (4 * (3 * ρ) / ρ + 1) ^ 6 = ((13 ^ 6 : ℕ) : ℝ) := by
              have : 4 * (3 * ρ) / ρ + 1 = 13 := by field_simp [hρpos.ne']; ring
              rw [this]; norm_num
            rw [hval] at h1 h2
            have hcard_u : (A.card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hA_sub).trans (Finset.card_union_le A₁ A₂)
            have h2_eq : ((2 * 13 ^ 6 : ℕ) : ℝ) = ((13 ^ 6 : ℕ) : ℝ) + ((13 ^ 6 : ℕ) : ℝ) := by
              push_cast; ring
            linarith
      _ = ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  let Q_light : Finset P := Q₁.filter (fun q => ((T_of q).card : ℝ) < M_low)
  let Q_bad (j : ℕ) : Finset P := Q₁.filter (fun q => B_sub j < ((U_jq j q).card : ℝ))
  let Q₂ : Finset P := Q₁.filter (fun q =>
    M_low ≤ ((T_of q).card : ℝ) ∧ ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j)
  have hQ₂_mem : ∀ q, q ∈ Q₂ ↔ q ∈ Q₁ ∧ (M_low ≤ ((T_of q).card : ℝ) ∧
      ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j) :=
    fun q => mem_filter_any _ Q₁ q
  -- Mass lost to Q_light ≤ 1/(80 * Δcol) * |T| δ^η δ^2
  have hlight_mass : ∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p ≤
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
    calc ∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p
        ≤ ∑ q ∈ Q_light, ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
            refine Finset.sum_le_sum fun q _ => ?_
            calc ∑ p ∈ T_of q, wp p
                ≤ ∑ _p ∈ T_of q, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ => hwp_le p
              _ = ENNReal.ofReal (((T_of q).card : ℝ) * (8 * δ ^ 2)) := by
                    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                      ENNReal.ofReal_natCast]
      _ ≤ ∑ _q ∈ Q_light, ENNReal.ofReal (M_low * (8 * δ ^ 2)) := by
            refine Finset.sum_le_sum fun q hq => ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hq).2.le (by positivity)
      _ = ENNReal.ofReal ((Q_light.card : ℝ) * (M_low * (8 * δ ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hql : (Q_light.card : ℝ) ≤ δ ^ (-σ) / r₀ ^ 2 :=
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hQ₁_card
            have hM : (δ ^ (-σ) / r₀ ^ 2) * (M_low * (8 * δ ^ 2)) =
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (80 * (Δcol : ℝ)) := by
              dsimp [M_low]
              have hne1 : δ ^ (-σ) / r₀ ^ 2 ≠ 0 := by positivity
              field_simp [hne1, hΔne]; ring
            have hMnn : 0 ≤ M_low * (8 * δ ^ 2) := by
              dsimp [M_low]
              exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hδpos.le _))
                (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le) (div_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _))))
                (mul_nonneg (by norm_num) (sq_nonneg _))
            have hle1 : (Q_light.card : ℝ) * (M_low * (8 * δ ^ 2)) ≤
                (δ ^ (-σ) / r₀ ^ 2) * (M_low * (8 * δ ^ 2)) :=
              mul_le_mul_of_nonneg_right hql hMnn
            have h80 : (T.card : ℝ) * (δ ^ η * δ ^ 2) / (80 * (Δcol : ℝ)) ≤
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
                (mul_pos (by norm_num) hΔpos) (by linarith)
            linarith
  -- Mass lost to Q_bad j for each j ∈ Ioo 0 m₁
  have hbad_mass : ∀ j ∈ Finset.Ioo 0 m₁,
      ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p ≤
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) := by
    intro j hj
    have hUj_card : ((U_of j).card : ℝ) ≤ δ ^ (-σ) / (r_sub j) ^ 2 := by
      dsimp only [U_of]; rw [dif_pos hj]; exact (Classical.choose_spec (hsub_ex j hj)).1
    have hBpos : 0 < B_sub j := by
      dsimp [B_sub]; have : 0 < r_sub j := Real.rpow_pos_of_pos hδpos _; positivity
    have hQbad_card : ((Q_bad j).card : ℝ) ≤
        ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) / B_sub j := by
      rw [le_div_iff₀ hBpos]
      calc ((Q_bad j).card : ℝ) * B_sub j
          = ∑ _q ∈ Q_bad j, B_sub j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Q_bad j, ((U_jq j q).card : ℝ) :=
              Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q ∈ Q₁, ((U_jq j q).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * ((U_of j).card : ℝ) := hoverlap j hj
        _ ≤ ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) :=
              mul_le_mul_of_nonneg_left hUj_card (Nat.cast_nonneg _)
    calc ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p
        ≤ ∑ _q ∈ Q_bad j, ENNReal.ofReal (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) :=
            Finset.sum_le_sum fun q hq => hmass_q_ub q (Finset.mem_filter.mp hq).1
      _ = ENNReal.ofReal (((Q_bad j).card : ℝ) * (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            have hnn_ub : 0 ≤ 8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hδpos.le _))
                (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
            have hmul := mul_le_mul_of_nonneg_right hQbad_card hnn_ub
            have heq : ((2 * 13 ^ 6 : ℕ) : ℝ) * (δ ^ (-σ) / (r_sub j) ^ 2) / B_sub j *
                (8 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) * δ ^ 2) =
                (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)) := by
              dsimp [B_sub]
              have hrj_pos : 0 < r_sub j := Real.rpow_pos_of_pos hδpos _
              have hsplit : δ ^ (-2 * η - σ) = δ ^ (-η) * δ ^ (-η) * δ ^ (-σ) := by
                rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
              have hinv : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδpos.le η
              rw [hsplit, div_pow]
              have hne_c : ((2 * 13 ^ 6 : ℕ) : ℝ) ≠ 0 := hC13pos.ne'
              have hne_m : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hne_s : δ ^ (-σ) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
              have hne_p : δ ^ η ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
              rw [hinv]
              field_simp [hrj_pos.ne', hρpos.ne', hne_c, hΔne, hne_m, hne_s, hne_p]
            linarith
  -- Conclude Q₂ retains at least 1/2 of Q₁ mass = 1/(32 * Δcol) * |T| δ^η δ^2
  have hQ₂_mass : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) ≤
      ∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p := by
    have hcov : Q₁ ⊆ Q₂ ∪ (Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad) := by
      intro q hq
      by_cases h1 : M_low ≤ ((T_of q).card : ℝ)
      · by_cases h2 : ∀ j ∈ Finset.Ioo 0 m₁, ((U_jq j q).card : ℝ) ≤ B_sub j
        · exact Finset.mem_union_left _ ((hQ₂_mem q).mpr ⟨hq, h1, h2⟩)
        · push Not at h2
          rcases h2 with ⟨j, hj, hlt⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩))
      · push Not at h1
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1⟩))
    have hsum_le : ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p ≤
        (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
        (∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
        ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p := by
      calc ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p
          ≤ ∑ q ∈ Q₂ ∪ (Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad), ∑ p ∈ T_of q, wp p :=
              Finset.sum_le_sum_of_subset hcov
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ∑ q ∈ Q_light ∪ (Finset.Ioo 0 m₁).biUnion Q_bad, ∑ p ∈ T_of q, wp p :=
              sum_union_le_ennreal _ _ _
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ((∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ q ∈ (Finset.Ioo 0 m₁).biUnion Q_bad, ∑ p ∈ T_of q, wp p) :=
              add_le_add le_rfl (sum_union_le_ennreal _ _ _)
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            (∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p := by
              rw [add_assoc]
              exact add_le_add le_rfl (add_le_add le_rfl (sum_biUnion_le_ennreal _ _ _))
    have hbad_sum : ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p ≤
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
      calc ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p
          ≤ ∑ _j ∈ Finset.Ioo 0 m₁,
              ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) :=
              Finset.sum_le_sum fun j hj => hbad_mass j hj
        _ = ENNReal.ofReal (((Finset.Ioo 0 m₁).card : ℝ) *
              ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hcard_ioo : ((Finset.Ioo 0 m₁).card : ℝ) ≤ (m₁ : ℝ) := by
                rw [Nat.card_Ioo]; exact_mod_cast Nat.sub_le m₁ 1
              have hnn : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ)) :=
                div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _)))
                  (mul_nonneg (mul_nonneg (by norm_num) hΔpos.le) (Nat.cast_nonneg _))
              have hle := mul_le_mul_of_nonneg_right hcard_ioo hnn
              have heq : (m₁ : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ) * (m₁ : ℝ))) =
                  (T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)) := by
                have hmne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [hmne]
              linarith
    -- Now: ofReal(A/16) ≤ mass(Q₂) + ofReal(A/64) + ofReal(A/64) = mass(Q₂) + ofReal(A/32)
    have hcomb : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) ≤
        (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
      have hadd32 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) +
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) =
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ)))
          ≤ ∑ q ∈ Q₁, ∑ p ∈ T_of q, wp p := hc_win
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ((∑ q ∈ Q_light, ∑ p ∈ T_of q, wp p) +
            ∑ j ∈ Finset.Ioo 0 m₁, ∑ q ∈ Q_bad j, ∑ p ∈ T_of q, wp p) := by
              rw [← add_assoc]; exact hsum_le
        _ ≤ (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            (ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ))) +
            ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (64 * (Δcol : ℝ)))) :=
              add_le_add le_rfl (add_le_add hlight_mass hbad_sum)
        _ = (∑ q ∈ Q₂, ∑ p ∈ T_of q, wp p) +
            ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by rw [hadd32]
    have hsplit16 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (16 * (Δcol : ℝ))) =
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * (Δcol : ℝ))) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hsplit16] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcomb
  -- Step 5: Assemble all outputs
  have hQ₂_sub_Q₁ : Q₂ ⊆ Q₁ := fun q hq => ((hQ₂_mem q).mp hq).1
  have hQ₂_ne_Tof : ∀ q ∈ Q₂, (T_of q).Nonempty := by
    intro q hq
    have hge := ((hQ₂_mem q).mp hq).2.1
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hge
    have hpos : 0 < M_low := by
      dsimp [M_low]
      have : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
      positivity
    linarith
  refine ⟨n, Q₂, T_of, hn_meas, hQ₂_sub_Q₁.trans hQ₁_sub_T,
    fun q₁ h1 q₂ h2 hne => hQ₁_sep q₁ (hQ₂_sub_Q₁ h1) q₂ (hQ₂_sub_Q₁ h2) hne,
    (Nat.cast_le.mpr (Finset.card_le_card hQ₂_sub_Q₁)).trans hQ₁_card,
    fun q _ => hTof_sub q,
    hTof_disj.subset (hQ₂_sub_Q₁.trans hQ₁_sub_net),
    fun q hq p hp => hTof_in q (hQ₁_sub_net (hQ₂_sub_Q₁ hq)) p hp,
    fun q hq => ((hQ₂_mem q).mp hq).2.1, ?_, ?_, ?_⟩
  · -- Sub-scale coverings for Q₂
    intro q hq j hj
    refine ⟨r_sub j, U_jq j q, Real.rpow_pos_of_pos hδpos _, (hsub_num j hj).1,
      (hsub_num j hj).2.1, (((hQ₂_mem q).mp hq).2.2 j hj).trans (hsub_num j hj).2.2, ?_⟩
    intro p hp
    have hpT : p ∈ T := hTof_sub q hp
    have hcov : ∀ p ∈ T, ∃ u ∈ U_of j, tb δ p ⊆ tb (r_sub j) u := by
      dsimp only [U_of]; rw [dif_pos hj]; exact (Classical.choose_spec (hsub_ex j hj)).2
    obtain ⟨u, hu, hpu⟩ := hcov p hpT
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, p, hp, hpu⟩, hpu⟩
  · -- FS m₂ σ₂ ρ Q₂
    intro j hj
    rw [Finset.mem_Ioo] at hj
    have hk_mem : m₁ * (L * j + 1) ∈ Finset.Ioo 0 m := by
      rw [Finset.mem_Ioo]
      refine ⟨by positivity, ?_⟩
      dsimp [m]
      have h1 : L * j + 1 < L * N₀ * m₂ := by
        have e1 : L * (j + 1) ≤ L * m₂ := Nat.mul_le_mul_left L hj.2
        have e2 : L * m₂ * 1 ≤ L * m₂ * N₀ := Nat.mul_le_mul_left _ (by omega)
        have e3 : L * m₂ * N₀ = L * N₀ * m₂ := by ring
        have e4 : L * (j + 1) = L * j + L := by ring
        omega
      calc m₁ * (L * j + 1) < m₁ * (L * N₀ * m₂) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = L * N₀ * m₁ * m₂ := by ring
    obtain ⟨Q_s, hQs_card, hQs_cov⟩ := hfs _ hk_mem
    obtain ⟨h4r, hrad, hcard⟩ := hsup2_num j (Finset.mem_Ioo.mpr hj)
    refine ⟨Q_s, hQs_card.trans hcard, ?_⟩
    intro q hq
    obtain ⟨p, hp⟩ := hQ₂_ne_Tof q hq
    obtain ⟨u, hu, hpu⟩ := hQs_cov p (hTof_sub q hp)
    refine ⟨u, hu, ?_⟩
    have hsup := tube_sup_contain hδpos.le hρpos hρle h4r
      (hTof_in q (hQ₁_sub_net (hQ₂_sub_Q₁ hq)) p hp) hpu
    intro x hx
    rcases hsup hx with ⟨t, ht, hd⟩
    exact ⟨t, ht, hd.trans hrad⟩
  · -- Final plany mass equality
    refine hQ₂_mass.trans ?_
    refine Finset.sum_le_sum fun q _ => ?_
    rw [lintegral_finsetSum (T_of q) (fun p _ => hmeas_term p)]

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
    OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2 in
  intro m₁ m₂ N₀ L hm₁ hm₂ hN₀ hL σ σ₁ σ₂ η hσ hσ₁ hσ₂ hη hgap1 hgap2
  classical
  have hm₁p : (0 : ℝ) < (m₁ : ℝ) := by positivity
  have hm₂p : (0 : ℝ) < (m₂ : ℝ) := by positivity
  have hN₀p : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((L * N₀ * m₁ * m₂ : ℕ) : ℝ) := by positivity
  -- Thresholds via thr_rpow_le_one and exists_rpow_le_one_finset
  obtain ⟨δ_ρ, hδ_ρp, _, hδ_ρ⟩ := thr_rpow_le_one (K := 4) (α := 1 / (N₀ : ℝ)) (by norm_num) (by positivity)
  obtain ⟨δ_δ', hδ_δ'p, _, hδ_δ'⟩ := thr_rpow_le_one (K := 1 / 2) (α := 1 - 1 / (N₀ : ℝ)) (by norm_num) (by
    have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
    linarith)
  obtain ⟨δ_r0, hδ_r0p, _, hδ_r0⟩ := thr_rpow_le_one (K := 192) (α := 1 / ((L : ℝ) * N₀)) (by norm_num) (by positivity)
  obtain ⟨δ_2r0, hδ_2r0p, _, hδ_2r0⟩ := thr_rpow_le_one (K := 1 / 2)
    (α := 1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) (by norm_num) (by
      have h1 : ((L : ℝ) + 1) / ((L : ℝ) * N₀) < 1 := by
        rw [div_lt_one (by positivity)]
        have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have hN5 : (5 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
        nlinarith
      linarith)
  -- Sub-scale thresholds for j ∈ Ioo 0 m₁
  let s1 := Finset.Ioo 0 m₁
  obtain ⟨δ_sub1, hδ_sub1p, _, hδ_sub1⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 16)
    (α := fun j => ((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁))
    (fun _ _ => by norm_num) (fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).1
      have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
      have hsub : 0 < 1 - 1 / (N₀ : ℝ) := by linarith
      have : 0 < ((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) := by positivity
      positivity)
  obtain ⟨δ_sub2a, hδ_sub2ap, _, hδ_sub2a⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 2)
    (α := fun j => (1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))
    (fun _ _ => by norm_num) (fun j hj => by
      have hjlt : (j : ℝ) < (m₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).2
      have h1 : 0 < 1 - (j : ℝ) / (m₁ : ℝ) := by rw [sub_pos, div_lt_one hm₁p]; exact hjlt
      have hN5 : (1 : ℝ) / (N₀ : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ hN₀p (by norm_num)]; simp only [one_mul]; exact_mod_cast hN₀
      have h2 : 0 < 1 - 1 / (N₀ : ℝ) := by linarith
      exact mul_pos h1 h2)
  obtain ⟨δ_sub2b, hδ_sub2bp, _, hδ_sub2b⟩ := exists_rpow_le_one_finset s1
    (K := fun _ => 150)
    (α := fun _ => 1 / ((L : ℝ) * N₀ * m₁))
    (fun _ _ => by norm_num) (fun _ _ => by positivity)
  let Ksub : ℝ := 64 * 8 * ((65 ^ 6 + 1 : ℕ) : ℝ) * (m₁ : ℝ) * ((2 * 13 ^ 6 : ℕ) : ℝ)
  obtain ⟨δ_sub3, hδ_sub3p, _, hδ_sub3⟩ := thr_rpow_le_one (K := Ksub)
    (α := σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁)))
    (by dsimp [Ksub]; positivity) (by linarith)
  -- Super-scale thresholds for j ∈ Ioo 0 m₂
  let s2 := Finset.Ioo 0 m₂
  obtain ⟨δ_sup2a, hδ_sup2ap, _, hδ_sup2a⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 10)
    (α := fun j => (1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ))
    (fun _ _ => by norm_num) (fun j hj => by
      have hjlt : (j : ℝ) < (m₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).2
      have h1 : 0 < 1 - (j : ℝ) / (m₂ : ℝ) := by rw [sub_pos, div_lt_one hm₂p]; exact hjlt
      positivity)
  obtain ⟨δ_sup2b, hδ_sup2bp, _, hδ_sup2b⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 30)
    (α := fun _ => 1 / ((L : ℝ) * N₀ * m₂))
    (fun _ _ => by norm_num) (fun _ _ => by positivity)
  obtain ⟨δ_sup2c, hδ_sup2cp, _, hδ_sup2c⟩ := exists_rpow_le_one_finset s2
    (K := fun _ => 5)
    (α := fun j => ((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂))
    (fun _ _ => by norm_num) (fun j hj => by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ioo.mp hj).1
      positivity)
  obtain ⟨δ_sup2d, hδ_sup2dp, _, hδ_sup2d⟩ := thr_rpow_le_one (K := 1)
    (α := σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))
    one_pos (by
      have h1 : σ + 2 / ((L : ℝ) * N₀ * m₂) < σ₂ / (N₀ : ℝ) := by
        rw [lt_div_iff₀ hN₀p]; linarith
      linarith)
  let δA := min (min (1 / 2 : ℝ) δ_ρ) (min δ_δ' (min δ_r0 δ_2r0))
  let δB := min (min δ_sub1 δ_sub2a) (min δ_sub2b δ_sub3)
  let δC := min (min δ_sup2a δ_sup2b) (min δ_sup2c δ_sup2d)
  let δ₀ := min (min δA δB) δC
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀, δA, δB, δC]
    exact lt_min (lt_min (lt_min (lt_min (by norm_num) hδ_ρp) (lt_min hδ_δ'p (lt_min hδ_r0p hδ_2r0p)))
      (lt_min (lt_min hδ_sub1p hδ_sub2ap) (lt_min hδ_sub2bp hδ_sub3p)))
      (lt_min (lt_min hδ_sup2ap hδ_sup2bp) (lt_min hδ_sup2cp hδ_sup2dp))
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδpos hδle
  dsimp only
  intro T V hnc hfs hpl
  have hδA : δ ≤ δA := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδB : δ ≤ δB := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδC : δ ≤ δC := hδle.trans (min_le_right _ _)
  have hδhalf : δ ≤ 1 / 2 := (hδA.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρpos : 0 < δ ^ ((1 : ℝ) / (N₀ : ℝ)) := Real.rpow_pos_of_pos hδpos _
  have hρle : δ ^ ((1 : ℝ) / (N₀ : ℝ)) ≤ 1 / 4 := by
    have h := hδ_ρ δ hδpos ((hδA.trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith
  have hδ'eq : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := by
    rw [Real.rpow_sub hδpos, Real.rpow_one]; ring
  have hδ'le : δ / (4 * δ ^ ((1 : ℝ) / (N₀ : ℝ))) ≤ 1 / 2 := by
    rw [hδ'eq]
    have h := hδ_δ' δ hδpos ((hδA.trans (min_le_right _ _)).trans (min_le_left _ _))
    linarith
  have hexp0 : (((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ) =
      ((L : ℝ) + 1) / ((L : ℝ) * N₀) := by
    push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne']
  have hr0_eq : δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) =
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀)) := by
    rw [← Real.rpow_add hδpos]; congr 1
    push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne']
  have hr0_le : 24 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) ≤
      δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8 := by
    rw [hr0_eq]
    have h := hδ_r0 δ hδpos (((hδA.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h1 : δ ^ (1 / ((L : ℝ) * N₀)) ≤ 1 / 192 := by linarith
    calc 24 * (δ ^ ((1 : ℝ) / (N₀ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀)))
        ≤ 24 * (δ ^ ((1 : ℝ) / (N₀ : ℝ)) * (1 / 192)) := by
            gcongr
      _ = δ ^ ((1 : ℝ) / (N₀ : ℝ)) / 8 := by ring
  have hδ_le_2r0 : δ ≤ 2 * δ ^ ((((L + 1) * m₁ * m₂ : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ)) := by
    have h := hδ_2r0 δ hδpos (((hδA.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [hexp0]
    have hsplit : δ = δ ^ (1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) * δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := by
      rw [← Real.rpow_add hδpos, sub_add_cancel, Real.rpow_one]
    have hpos : 0 < δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := Real.rpow_pos_of_pos hδpos _
    have h1 : δ ^ (1 - ((L : ℝ) + 1) / ((L : ℝ) * N₀)) ≤ 2 := by linarith
    exact hsplit.le.trans (mul_le_mul_of_nonneg_right h1 hpos.le)
  have hcore := extract_Q2_core hm₁ hm₂ hN₀ hL hσ hσ₁ hσ₂ hη hδpos hδhalf hρle hδ'le hr0_le hδ_le_2r0
    (by
    -- Sub-scale numerical bounds
    intro j hj
    dsimp only
    let ρ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    have hρpos1 : 0 < ρ := hρpos
    let δ' := δ / (4 * ρ)
    let r_j := δ ^ (((m₂ * (L * m₁ + L * j * (N₀ - 1) + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    have hrj_eq : r_j = ρ * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁)) := by
      dsimp [r_j, ρ]; rw [← Real.rpow_add hδpos]; congr 1
      have hN1 : ((N₀ - 1 : ℕ) : ℝ) = (N₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N₀ by omega), Nat.cast_one]
      push_cast; rw [hN1]; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
    have hδ'_pow : δ' ^ ((j : ℝ) / (m₁ : ℝ)) =
        (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
      have : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := hδ'eq
      rw [this, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
        ← Real.rpow_mul hδpos.le]; congr 2; ring
    have h14_ge : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by
      have hjle : (j : ℝ) / (m₁ : ℝ) ≤ 1 := (div_le_one hm₁p).mpr (by exact_mod_cast (Finset.mem_Ioo.mp hj).2.le)
      calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hjle
    have h14_le : (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) ≤ 1 := by
      have hjnn : 0 ≤ (j : ℝ) / (m₁ : ℝ) := by positivity
      calc (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) ≤ (1 / 4 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hjnn
        _ = 1 := Real.rpow_zero _
    refine ⟨?_, ?_, ?_⟩
    · have h := hδ_sub1 δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_left _ _)) j hj
      have h1 : δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁)) ≤ 1 / 16 := by linarith
      change r_j ≤ ρ / 16
      rw [hrj_eq]
      calc ρ * δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)) + 1 / ((L : ℝ) * N₀ * m₁))
          ≤ ρ * (1 / 16) := mul_le_mul_of_nonneg_left h1 hρpos.le
        _ = ρ / 16 := by ring
    · have ha := hδ_sub2a δ hδpos ((hδB.trans (min_le_left _ _)).trans (min_le_right _ _)) j hj
      have hb := hδ_sub2b δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_left _ _)) j hj
      have hpart1 : δ' ≤ (1 / 2) * δ' ^ ((j : ℝ) / (m₁ : ℝ)) := by
        rw [hδ'_pow, show δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) from hδ'eq]
        have hsplit : δ ^ (1 - 1 / (N₀ : ℝ)) =
            δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
            δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
          rw [← Real.rpow_add hδpos]; congr 1; ring
        rw [hsplit]
        have hp1 : 0 < δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := Real.rpow_pos_of_pos hδpos _
        have hstep : (1 / 4) * δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) ≤
            (1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by linarith
        calc (1 / 4) * (δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))))
            = ((1 / 4) * δ ^ ((1 - (j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by ring
          _ ≤ ((1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hstep hp1.le
          _ = (1 / 2) * ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) := by ring
      have hpart2 : 75 * r_j / (4 * ρ) ≤ (1 / 2) * δ' ^ ((j : ℝ) / (m₁ : ℝ)) := by
        rw [hrj_eq, hδ'_pow, Real.rpow_add hδpos]
        have hcancel : 75 * (ρ * (δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) *
            δ ^ (1 / ((L : ℝ) * N₀ * m₁)))) / (4 * ρ) =
            (75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁))) *
            δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := by
          field_simp [hρpos1.ne']
        rw [hcancel]
        have hp1 : 0 < δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) := Real.rpow_pos_of_pos hδpos _
        have hstep : 75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁)) ≤
            (1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := by linarith
        calc (75 / 4 * δ ^ (1 / ((L : ℝ) * N₀ * m₁))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))
            ≤ ((1 / 2) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hstep hp1.le
          _ = (1 / 2) * ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) *
              δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ)))) := by ring
      linarith
    · have hc := hδ_sub3 δ hδpos ((hδB.trans (min_le_right _ _)).trans (min_le_right _ _))
      have hδ'p_pos : 0 < (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 := by
        have : 0 < δ' := by dsimp [δ']; positivity
        positivity
      rw [le_div_iff₀ hδ'p_pos]
      have hprod_eq : (ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 =
          ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁))) := by
        rw [hrj_eq, hδ'_pow, Real.rpow_add hδpos]
        have hne1 : δ ^ (((j : ℝ) / (m₁ : ℝ)) * (1 - 1 / (N₀ : ℝ))) ≠ 0 :=
          (Real.rpow_pos_of_pos hδpos _).ne'
        have hne2 : δ ^ (1 / ((L : ℝ) * N₀ * m₁)) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
        have hsq : (δ ^ (1 / ((L : ℝ) * N₀ * m₁))) ^ 2 = δ ^ (2 / ((L : ℝ) * N₀ * m₁)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
        rw [Real.rpow_neg hδpos.le, ← hsq]
        field_simp [hρpos1.ne', hne1, hne2]
      have hδ'_neg : δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) ≤ δ' ^ (-σ₁) := by
        have : δ' = (1 / 4) * δ ^ (1 - 1 / (N₀ : ℝ)) := hδ'eq
        rw [this, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδpos.le _),
          ← Real.rpow_mul hδpos.le]
        have h14_ge1 : (1 : ℝ) ≤ (1 / 4 : ℝ) ^ (-σ₁) := by
          calc (1 : ℝ) = (1 / 4 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
            _ ≤ (1 / 4 : ℝ) ^ (-σ₁) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have hcomm : (1 - 1 / (N₀ : ℝ)) * -σ₁ = -σ₁ * (1 - 1 / (N₀ : ℝ)) := by ring
        rw [hcomm]
        calc δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) = 1 * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := (one_mul _).symm
          _ ≤ (1 / 4 : ℝ) ^ (-σ₁) * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right h14_ge1 (Real.rpow_nonneg hδpos.le _)
      have h14sq : ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := Real.rpow_nonneg (by norm_num) _
        calc ((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2
            = (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) * (1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ)) := sq _
          _ ≤ 1 * 1 := mul_le_mul h14_le h14_le h0 zero_le_one
          _ = 1 := one_mul 1
      calc Ksub * δ ^ (-2 * η - σ) * (ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2
          = Ksub * δ ^ (-2 * η - σ) * ((ρ / r_j) ^ 2 * (δ' ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2) := by ring
        _ = Ksub * δ ^ (-2 * η - σ) *
              (((1 / 4 : ℝ) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁)))) := by
              rw [hprod_eq]
        _ ≤ Ksub * δ ^ (-2 * η - σ) * (1 * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁)))) := by
              have hnn : 0 ≤ Ksub * δ ^ (-2 * η - σ) := by dsimp [Ksub]; positivity
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h14sq (Real.rpow_nonneg hδpos.le _)) hnn
        _ = (Ksub * δ ^ (σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁)))) *
              δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := by
              have e : δ ^ (-2 * η - σ) * δ ^ (-(2 / ((L : ℝ) * N₀ * m₁))) =
                  δ ^ (σ₁ * (1 - 1 / (N₀ : ℝ)) - (2 * η + σ + 2 / ((L : ℝ) * N₀ * m₁))) *
                    δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := by
                rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 1; ring
              linear_combination Ksub * e
        _ ≤ 1 * δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-σ₁ * (1 - 1 / (N₀ : ℝ))) := one_mul _
        _ ≤ δ' ^ (-σ₁) := hδ'_neg)
    (by
    -- Super-scale 2 bounds
    intro j hj
    dsimp only
    let ρ := δ ^ ((1 : ℝ) / (N₀ : ℝ))
    let r_s := δ ^ (((m₁ * (L * j + 1) : ℕ) : ℝ) / ((L * N₀ * m₁ * m₂ : ℕ) : ℝ))
    have hrs_eq : r_s = ρ ^ ((j : ℝ) / (m₂ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀ * m₂)) := by
      dsimp [r_s, ρ]; rw [← Real.rpow_mul hδpos.le, ← Real.rpow_add hδpos]; congr 1
      push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
    have ha := hδ_sup2a δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_left _ _)) j hj
    have hb := hδ_sup2b δ hδpos ((hδC.trans (min_le_left _ _)).trans (min_le_right _ _)) j hj
    have hc := hδ_sup2c δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_left _ _)) j hj
    have hd := hδ_sup2d δ hδpos ((hδC.trans (min_le_right _ _)).trans (min_le_right _ _))
    refine ⟨?_, ?_, ?_⟩
    · have hrs_eq2 : r_s = δ ^ (((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂)) := by
        dsimp [r_s]; congr 1; push_cast; field_simp [hLp.ne', hN₀p.ne', hm₁p.ne', hm₂p.ne'] <;> ring
      change 4 * r_s < 1
      rw [hrs_eq2]
      have hpp : 0 < δ ^ (((j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ) + 1 / ((L : ℝ) * N₀ * m₂)) := Real.rpow_pos_of_pos hδpos _
      linarith
    · have h1 : 5 * ρ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
        have hsplit : ρ = δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
          dsimp [ρ]; rw [← Real.rpow_mul hδpos.le, ← Real.rpow_add hδpos]; congr 1; ring
        have hp : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _
        have ha' : 5 * δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) ≤ 1 / 2 := by linarith
        calc 5 * ρ = 5 * (δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ)) * ρ ^ ((j : ℝ) / (m₂ : ℝ))) :=
              congrArg (fun y : ℝ => 5 * y) hsplit
          _ = (5 * δ ^ ((1 - (j : ℝ) / (m₂ : ℝ)) / (N₀ : ℝ))) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by ring
          _ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := mul_le_mul_of_nonneg_right ha' hp.le
      have h2 : 15 * r_s ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by
        rw [hrs_eq]
        have hp : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _
        have hb' : 15 * δ ^ (1 / ((L : ℝ) * N₀ * m₂)) ≤ 1 / 2 := by linarith
        calc 15 * (ρ ^ ((j : ℝ) / (m₂ : ℝ)) * δ ^ (1 / ((L : ℝ) * N₀ * m₂)))
            = (15 * δ ^ (1 / ((L : ℝ) * N₀ * m₂))) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := by ring
          _ ≤ (1 / 2) * ρ ^ ((j : ℝ) / (m₂ : ℝ)) := mul_le_mul_of_nonneg_right hb' hp.le
      linarith
    · have hp2 : 0 < (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 := by
        have : 0 < ρ ^ ((j : ℝ) / (m₂ : ℝ)) := Real.rpow_pos_of_pos hρpos _; positivity
      rw [le_div_iff₀ hp2]
      have hcancel : δ ^ (-σ) / r_s ^ 2 * (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 =
          δ ^ (-(σ + 2 / ((L : ℝ) * N₀ * m₂))) := by
        rw [hrs_eq, mul_pow]
        have hne1 : (ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2 ≠ 0 := hp2.ne'
        have hsq : (δ ^ (1 / ((L : ℝ) * N₀ * m₂))) ^ 2 = δ ^ (2 / ((L : ℝ) * N₀ * m₂)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hδpos.le]; congr 1; push_cast; ring
        rw [hsq, div_mul_eq_mul_div, mul_comm ((ρ ^ ((j : ℝ) / (m₂ : ℝ))) ^ 2) (δ ^ (2 / ((L : ℝ) * N₀ * m₂))),
          mul_div_mul_right _ _ hne1, ← Real.rpow_sub hδpos]
        congr 1; ring
      rw [hcancel]
      have hρ_neg : ρ ^ (-σ₂) = δ ^ (-(σ₂ / (N₀ : ℝ))) := by
        dsimp [ρ]; rw [← Real.rpow_mul hδpos.le]; congr 1; ring
      rw [hρ_neg]
      have hsplit : δ ^ (-(σ + 2 / ((L : ℝ) * N₀ * m₂))) =
          (1 * δ ^ (σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))) * δ ^ (-(σ₂ / (N₀ : ℝ))) := by
        rw [one_mul, ← Real.rpow_add hδpos]; congr 1; ring
      rw [hsplit]
      calc (1 * δ ^ (σ₂ / (N₀ : ℝ) - (σ + 2 / ((L : ℝ) * N₀ * m₂)))) * δ ^ (-(σ₂ / (N₀ : ℝ)))
          ≤ 1 * δ ^ (-(σ₂ / (N₀ : ℝ))) := mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hδpos.le _)
        _ = δ ^ (-(σ₂ / (N₀ : ℝ))) := one_mul _)
    T V hnc hfs hpl
  rcases hcore with ⟨n, Q₂, T_of, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in,
    hTof_heavy, hTof_sub_sc, hQ₂fs, hmass⟩
  rw [hexp0] at hQ₂card hTof_heavy
  refine ⟨n, Q₂, T_of, hn, hQ₂sub, hQ₂sep, hQ₂card, hTof_sub, hTof_disj, hTof_in, ?_, hTof_sub_sc, hQ₂fs, ?_⟩
  · intro q hq
    have hcpos : 0 < δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2 := by
      have h1 : 0 < δ ^ (-σ) := Real.rpow_pos_of_pos hδpos _
      have h2 : 0 < δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀)) := Real.rpow_pos_of_pos hδpos _
      positivity
    have hnum : (640 : ℝ) * ((65 ^ 6 + 1 : ℕ) : ℝ) ≤ 49e12 := by norm_num
    have hle : (T.card : ℝ) * δ ^ η / (49e12 * (δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2)) ≤
        (T.card : ℝ) * δ ^ η / (640 * ((65 ^ 6 + 1 : ℕ) : ℝ) *
          (δ ^ (-σ) / (δ ^ (((L : ℝ) + 1) / ((L : ℝ) * N₀))) ^ 2)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hnum hcpos.le)
    exact hle.trans (hTof_heavy q hq)
  · have hnum : (32 : ℝ) * ((65 ^ 6 + 1 : ℕ) : ℝ) ≤ 3e12 := by norm_num
    have hle : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 3e12 ≤
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / (32 * ((65 ^ 6 + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hnum
    exact (ENNReal.ofReal_le_ofReal hle).trans hmass
