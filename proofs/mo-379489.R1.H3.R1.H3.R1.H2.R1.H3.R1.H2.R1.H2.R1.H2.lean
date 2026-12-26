import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
  OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

-- ============================================================
-- Section 1: Elementary 3D Euclidean geometry and frames
-- ============================================================

lemma sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have h1 := abs_nonneg a
  have h2 : |a| ^ 2 ≤ b ^ 2 := by nlinarith only [h, h1]
  simpa only [sq_abs] using h2

lemma abs_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  have h1 := abs_nonneg a
  rw [← sq_abs] at h
  nlinarith only [h, hb, h1]

lemma le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith only [h, hb]

lemma dir_norm (v : Direction 3) : ‖(v : Space 3)‖ = 1 := by
  have h := v.2
  rw [Metric.mem_sphere, dist_zero_right] at h
  exact h

lemma space3_inner_eq (a b : Space 3) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

lemma space3_norm_sq (a : Space 3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  have h := real_inner_self_eq_norm_sq a
  rw [space3_inner_eq] at h
  linarith only [h, sq (a 0), sq (a 1), sq (a 2)]

lemma norm_vec1_ge_one (a b : ℝ) : 1 ≤ ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ := by
  have hsq : 1 ^ 2 ≤ ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ ^ 2 := by
    rw [space3_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith only [sq_nonneg a, sq_nonneg b]
  exact le_of_sq_le (norm_nonneg _) hsq

lemma norm_vec1_le_two {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ ≤ 2 := by
  have hsq : ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ ^ 2 ≤ 2 ^ 2 := by
    rw [space3_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 := sq_le_of_abs_le ha
    have h2 := sq_le_of_abs_le hb
    linarith only [h1, h2]
  exact le_of_sq_le (by norm_num) hsq

lemma norm_vec1_le_three {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ ≤ 3 := by
  have hsq : ‖(WithLp.toLp 2 ![1, a, b] : Space 3)‖ ^ 2 ≤ 3 ^ 2 := by
    rw [space3_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 := sq_le_of_abs_le ha
    have h2 := sq_le_of_abs_le hb
    linarith only [h1, h2]
  exact le_of_sq_le (by norm_num) hsq

noncomputable def e0Std : Space 3 := WithLp.toLp 2 ![1, 0, 0]
noncomputable def e1Std : Space 3 := WithLp.toLp 2 ![0, 1, 0]
noncomputable def e2Std : Space 3 := WithLp.toLp 2 ![0, 0, 1]

lemma norm_e0Std : ‖e0Std‖ = 1 := by
  have hsq : ‖e0Std‖ ^ 2 = 1 := by rw [space3_norm_sq]; simp [e0Std]
  nlinarith only [hsq, norm_nonneg e0Std]

lemma norm_e1Std : ‖e1Std‖ = 1 := by
  have hsq : ‖e1Std‖ ^ 2 = 1 := by rw [space3_norm_sq]; simp [e1Std]
  nlinarith only [hsq, norm_nonneg e1Std]

lemma norm_e2Std : ‖e2Std‖ = 1 := by
  have hsq : ‖e2Std‖ ^ 2 = 1 := by rw [space3_norm_sq]; simp [e2Std]
  nlinarith only [hsq, norm_nonneg e2Std]

noncomputable def cross3 (a b : Space 3) : Space 3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross3_apply_0 (a b : Space 3) : cross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cross3_apply_1 (a b : Space 3) : cross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cross3_apply_2 (a b : Space 3) : cross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma inner_cross3_left (a b : Space 3) : ⟪cross3 a b, a⟫ = 0 := by
  rw [space3_inner_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma inner_cross3_right (a b : Space 3) : ⟪cross3 a b, b⟫ = 0 := by
  rw [space3_inner_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma cross3_anticomm (a b : Space 3) : cross3 a b = -cross3 b a := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma norm_cross3_comm (a b : Space 3) : ‖cross3 a b‖ = ‖cross3 b a‖ := by
  rw [cross3_anticomm, norm_neg]

lemma cross3_smul_left (c : ℝ) (a b : Space 3) : cross3 (c • a) b = c • cross3 a b := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_smul_right (c : ℝ) (a b : Space 3) : cross3 a (c • b) = c • cross3 a b := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma det_eq_inner_cross3 (a b c : Space 3) :
    Matrix.det ![a.ofLp, b.ofLp, c.ofLp] = ⟪cross3 a b, c⟫ := by
  have hdet : Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]) =
      Matrix.det ![a.ofLp, b.ofLp, c.ofLp] := rfl
  rw [← hdet, Matrix.det_fin_three, space3_inner_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2]
  simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ring

lemma norm_cross3_sq (a b : Space 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [space3_norm_sq, space3_norm_sq, space3_norm_sq, space3_inner_eq,
    cross3_apply_0, cross3_apply_1, cross3_apply_2]; ring

lemma norm_cross3_le (a b : Space 3) : ‖cross3 a b‖ ≤ ‖a‖ * ‖b‖ := by
  have hsq : ‖cross3 a b‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [norm_cross3_sq, mul_pow]; nlinarith only [sq_nonneg ⟪a, b⟫]
  exact le_of_sq_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsq

lemma cross3_sub_smul_left (a b c : Space 3) (t : ℝ) :
    cross3 (a - t • b) c = cross3 a c - t • cross3 b c := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_triangle_unit {a b c : Space 3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖cross3 a c‖ ≤ ‖cross3 a b‖ + ‖cross3 b c‖ := by
  set t : ℝ := ⟪a, b⟫
  set u : Space 3 := a - t • b
  have hu_sq : ‖u‖ ^ 2 = ‖cross3 a b‖ ^ 2 := by
    have h1 : ‖u‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * ⟪a, b⟫ + t ^ 2 * ‖b‖ ^ 2 := by
      dsimp [u]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [h1, norm_cross3_sq, ha, hb]; dsimp [t]; ring
  have hu : ‖u‖ = ‖cross3 a b‖ := by
    nlinarith only [hu_sq, norm_nonneg u, norm_nonneg (cross3 a b)]
  have hdecomp : cross3 a c = t • cross3 b c + cross3 u c := by
    have h := cross3_sub_smul_left a b c t
    dsimp [u]; rw [h]; abel
  have ht : |t| ≤ 1 := by
    have hcs := abs_real_inner_le_norm a b
    rw [ha, hb, mul_one] at hcs; exact hcs
  calc ‖cross3 a c‖
      = ‖t • cross3 b c + cross3 u c‖ := by rw [hdecomp]
    _ ≤ ‖t • cross3 b c‖ + ‖cross3 u c‖ := norm_add_le _ _
    _ = |t| * ‖cross3 b c‖ + ‖cross3 u c‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖cross3 b c‖ + ‖u‖ * ‖c‖ := by gcongr; exact norm_cross3_le u c
    _ = ‖cross3 a b‖ + ‖cross3 b c‖ := by rw [one_mul, hu, hc, mul_one, add_comm]

noncomputable def mkFrame (e0 e1 e2 : Space 3)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) (h02 : ⟪e0, e2⟫ = 0) (h12 : ⟪e1, e2⟫ = 0) :
    Space 3 ≃ₗᵢ[ℝ] Space 3 := by
  let f : Space 3 →ₗ[ℝ] Space 3 :=
    { toFun := fun w => w 0 • e0 + w 1 • e1 + w 2 • e2
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, mul_smul] }
  have hnorm : ∀ w : Space 3, ‖f w‖ = ‖w‖ := by
    intro w
    have hsq : ‖f w‖ ^ 2 = ‖w‖ ^ 2 := by
      have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
      have h20 : ⟪e2, e0⟫ = 0 := by rw [real_inner_comm]; exact h02
      have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
      have he0 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h0]; norm_num
      have he1 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
      have he2 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
      rw [← real_inner_self_eq_norm_sq, space3_norm_sq]
      dsimp [f]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h01, h02, h12, h10, h20, h21, he0, he1, he2]
      ring
    nlinarith only [hsq, norm_nonneg (f w), norm_nonneg w]
  let fli : Space 3 →ₗᵢ[ℝ] Space 3 := ⟨f, hnorm⟩
  have hsurj : Function.Surjective fli :=
    LinearMap.surjective_of_injective (f := fli.toLinearMap) fli.injective
  exact (LinearIsometryEquiv.ofSurjective fli hsurj).symm

lemma mkFrame_symm_apply (e0 e1 e2 : Space 3)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) (h02 : ⟪e0, e2⟫ = 0) (h12 : ⟪e1, e2⟫ = 0) (w : Space 3) :
    (mkFrame e0 e1 e2 h0 h1 h2 h01 h02 h12).symm w = w 0 • e0 + w 1 • e1 + w 2 • e2 := rfl

lemma mkFrame_apply (e0 e1 e2 : Space 3)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : ⟪e0, e1⟫ = 0) (h02 : ⟪e0, e2⟫ = 0) (h12 : ⟪e1, e2⟫ = 0) (v : Space 3) :
    let U := mkFrame e0 e1 e2 h0 h1 h2 h01 h02 h12
    U v 0 = ⟪v, e0⟫ ∧ U v 1 = ⟪v, e1⟫ ∧ U v 2 = ⟪v, e2⟫ := by
  intro U
  have hv : v = U v 0 • e0 + U v 1 • e1 + U v 2 • e2 := by
    have h := U.symm_apply_apply v
    rw [mkFrame_symm_apply] at h; exact h.symm
  have h10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e2, e0⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact h12
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [hv]; simp [inner_add_left, inner_smul_left, h10, h20, h0]
  · conv_rhs => rw [hv]; simp [inner_add_left, inner_smul_left, h01, h21, h1]
  · conv_rhs => rw [hv]; simp [inner_add_left, inner_smul_left, h02, h12, h2]

lemma mkFrame_from_two (e0 e2 : Space 3) (h0 : ‖e0‖ = 1) (h2 : ‖e2‖ = 1) (h02 : ⟪e0, e2⟫ = 0) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      ∀ v : Space 3, U v 0 = ⟪v, e0⟫ ∧ U v 1 = ⟪v, cross3 e2 e0⟫ ∧ U v 2 = ⟪v, e2⟫ := by
  set e1 : Space 3 := cross3 e2 e0
  have h1 : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      dsimp [e1]; rw [norm_cross3_sq, h2, h0, real_inner_comm, h02]; norm_num
    nlinarith only [hsq, norm_nonneg e1]
  have h01 : ⟪e0, e1⟫ = 0 := by rw [real_inner_comm]; exact inner_cross3_right e2 e0
  have h12 : ⟪e1, e2⟫ = 0 := inner_cross3_left e2 e0
  refine ⟨mkFrame e0 e1 e2 h0 h1 h2 h01 h02 h12, fun v => mkFrame_apply e0 e1 e2 h0 h1 h2 h01 h02 h12 v⟩

lemma exists_orth_unit (e : Space 3) (he : ‖e‖ = 1) :
    ∃ u : Space 3, ‖u‖ = 1 ∧ ⟪e, u⟫ = 0 := by
  by_cases h : ‖cross3 e e0Std‖ = 0
  · have hpos : 0 < ‖cross3 e e1Std‖ := by
      have hsq0 : ⟪e, e0Std⟫ ^ 2 = 1 := by
        have := norm_cross3_sq e e0Std; rw [h, he, norm_e0Std] at this; linarith only [this]
      have he0 : e 0 ^ 2 = 1 := by simpa [space3_inner_eq, e0Std] using hsq0
      have he1 : e 1 = 0 := by
        have hns := space3_norm_sq e; rw [he] at hns
        nlinarith only [hns, he0, sq_nonneg (e 1), sq_nonneg (e 2)]
      have hsq1 : ‖cross3 e e1Std‖ ^ 2 = 1 := by
        rw [norm_cross3_sq, he, norm_e1Std, space3_inner_eq]; simp [e1Std, he1]
      nlinarith only [hsq1, norm_nonneg (cross3 e e1Std)]
    refine ⟨(‖cross3 e e1Std‖)⁻¹ • cross3 e e1Std, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
  · have hpos : 0 < ‖cross3 e e0Std‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    refine ⟨(‖cross3 e e0Std‖)⁻¹ • cross3 e e0Std, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    · rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]

lemma frame_inner_e0 (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (v : Space 3) :
    ⟪v, U.symm e0Std⟫ = U v 0 := by
  have h := U.inner_map_map v (U.symm e0Std)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, space3_inner_eq]; simp [e0Std]

lemma frame_inner_e2 (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (v : Space 3) :
    ⟪v, U.symm e2Std⟫ = U v 2 := by
  have h := U.inner_map_map v (U.symm e2Std)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, space3_inner_eq]; simp [e2Std]

lemma frame_norm_cross_e0 (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (v : Space 3) :
    ‖cross3 v (U.symm e0Std)‖ ^ 2 = (U v 1) ^ 2 + (U v 2) ^ 2 := by
  have he0_norm : ‖U.symm e0Std‖ = 1 := by rw [U.symm.norm_map, norm_e0Std]
  have hinner : ⟪v, U.symm e0Std⟫ = U v 0 := frame_inner_e0 U v
  have hv_norm : ‖v‖ ^ 2 = (U v 0) ^ 2 + (U v 1) ^ 2 + (U v 2) ^ 2 := by
    rw [← U.norm_map, space3_norm_sq]
  rw [norm_cross3_sq, he0_norm, hinner, hv_norm]; ring

lemma abs_coord_le_one {v : Space 3} (hv : ‖v‖ = 1) (i : Fin 3) : |v i| ≤ 1 := by
  have hsq := space3_norm_sq v
  rw [hv] at hsq
  have hi : (v i) ^ 2 ≤ 1 ^ 2 := by
    fin_cases i
    · dsimp; nlinarith only [hsq, sq_nonneg (v 1), sq_nonneg (v 2)]
    · dsimp; nlinarith only [hsq, sq_nonneg (v 0), sq_nonneg (v 2)]
    · dsimp; nlinarith only [hsq, sq_nonneg (v 0), sq_nonneg (v 1)]
  exact abs_le_of_sq_le zero_le_one hi

lemma card_filter_add_card_filter_not_eq {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

-- ============================================================
-- Section 2: Single-Point Broad Triple Theorem
-- ============================================================

lemma geom_step2a {s r : ℝ} (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hrpos : 0 < r) (hcase : r ≤ s / 10) (hs1 : s ≤ 1)
    (p : Direction 3) (hp2 : |U (p : Space 3) 2| ≤ r) :
    ∃ U' : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ q : Direction 3,
      |U (q : Space 3) 2| ≤ r → ‖cross3 (p : Space 3) (q : Space 3)‖ ≤ s / 10 →
      |U' (q : Space 3) 1| ≤ s / 5 ∧ |U' (q : Space 3) 2| ≤ r := by
  have hp_norm : ‖(p : Space 3)‖ = 1 := dir_norm p
  let e2s : Space 3 := U.symm e2Std
  have he2_norm : ‖e2s‖ = 1 := by dsimp [e2s]; rw [U.symm.norm_map, norm_e2Std]
  have hpe2 : |⟪(p : Space 3), e2s⟫| ≤ r := by rw [frame_inner_e2 U (p : Space 3)]; exact hp2
  let w0 : Space 3 := (p : Space 3) - ⟪(p : Space 3), e2s⟫ • e2s
  have hw0_sq : ‖w0‖ ^ 2 = 1 - ⟪(p : Space 3), e2s⟫ ^ 2 := by
    dsimp [w0]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hp_norm, he2_norm]; ring
  have hw0_pos : 0 < ‖w0‖ := by
    have h1 : ⟪(p : Space 3), e2s⟫ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
      sq_le_of_abs_le (by linarith only [hpe2, hcase, hs1])
    nlinarith only [hw0_sq, h1, norm_nonneg w0]
  let e0' : Space 3 := (‖w0‖)⁻¹ • w0
  have he0'_norm : ‖e0'‖ = 1 := by
    dsimp [e0']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0_pos), inv_mul_cancel₀ hw0_pos.ne']
  have he0'_orth : ⟪e0', e2s⟫ = 0 := by
    dsimp [e0', w0]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he2_norm]; simp
  obtain ⟨U', hU'⟩ := mkFrame_from_two e0' e2s he0'_norm he2_norm he0'_orth
  have hpe0'_inner : ⟪(p : Space 3), e0'⟫ = ‖w0‖ := by
    have hpw : ⟪(p : Space 3), w0⟫ = ‖w0‖ ^ 2 := by
      dsimp [w0]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp_norm]
      linarith only [hw0_sq]
    dsimp [e0']; rw [inner_smul_right, hpw]; field_simp [hw0_pos.ne']
  have hpe0'_cross : ‖cross3 (p : Space 3) e0'‖ ≤ r := by
    have hsq : ‖cross3 (p : Space 3) e0'‖ ^ 2 = ⟪(p : Space 3), e2s⟫ ^ 2 := by
      rw [norm_cross3_sq, hp_norm, he0'_norm, hpe0'_inner, hw0_sq]; ring
    exact le_of_sq_le hrpos.le (by rw [hsq]; exact sq_le_of_abs_le hpe2)
  refine ⟨U', fun q hq2 hcross => ⟨?_, ?_⟩⟩
  · have htri := cross3_triangle_unit (dir_norm q) hp_norm he0'_norm
    rw [norm_cross3_comm (q : Space 3) (p : Space 3)] at htri
    have hcross_q : ‖cross3 (q : Space 3) e0'‖ ≤ s / 5 := by linarith only [htri, hcross, hpe0'_cross, hcase]
    have hq0 := (hU' (q : Space 3)).1
    have h1 : ‖(q : Space 3)‖ ^ 2 = (U' (q : Space 3) 0) ^ 2 + (U' (q : Space 3) 1) ^ 2 + (U' (q : Space 3) 2) ^ 2 := by
      rw [← U'.norm_map, space3_norm_sq]
    have hsq : (U' (q : Space 3) 1) ^ 2 ≤ ‖cross3 (q : Space 3) e0'‖ ^ 2 := by
      rw [norm_cross3_sq, he0'_norm, ← hq0, h1]; nlinarith only [sq_nonneg (U' (q : Space 3) 2)]
    exact (abs_le_of_sq_le (norm_nonneg _) hsq).trans hcross_q
  · rw [(hU' (q : Space 3)).2.2, frame_inner_e2 U (q : Space 3)]; exact hq2

lemma geom_step2b {s : ℝ} (hspos : 0 < s) (p : Direction 3) :
    ∃ U' : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ q : Direction 3,
      ‖cross3 (p : Space 3) (q : Space 3)‖ ≤ s / 10 →
      |U' (q : Space 3) 1| ≤ s / 10 ∧ |U' (q : Space 3) 2| ≤ s / 10 := by
  have hp_norm : ‖(p : Space 3)‖ = 1 := dir_norm p
  obtain ⟨e2', he2'_norm, he2'_orth⟩ := exists_orth_unit (p : Space 3) hp_norm
  obtain ⟨U', hU'⟩ := mkFrame_from_two (p : Space 3) e2' hp_norm he2'_norm he2'_orth
  refine ⟨U', fun q hcross => ?_⟩
  have hq0 := (hU' (q : Space 3)).1
  have h1 : ‖(q : Space 3)‖ ^ 2 = (U' (q : Space 3) 0) ^ 2 + (U' (q : Space 3) 1) ^ 2 + (U' (q : Space 3) 2) ^ 2 := by
    rw [← U'.norm_map, space3_norm_sq]
  have hcross_sq : (U' (q : Space 3) 1) ^ 2 + (U' (q : Space 3) 2) ^ 2 = ‖cross3 (p : Space 3) (q : Space 3)‖ ^ 2 := by
    rw [norm_cross3_sq, hp_norm, real_inner_comm, ← hq0, h1]; ring
  have hcs_le : ‖cross3 (p : Space 3) (q : Space 3)‖ ^ 2 ≤ (s / 10) ^ 2 := by
    nlinarith only [hcross, norm_nonneg (cross3 (p : Space 3) (q : Space 3)), hspos]
  exact ⟨abs_le_of_sq_le (by linarith only [hspos]) (by nlinarith only [hcross_sq, hcs_le, sq_nonneg (U' (q : Space 3) 2)]),
         abs_le_of_sq_le (by linarith only [hspos]) (by nlinarith only [hcross_sq, hcs_le, sq_nonneg (U' (q : Space 3) 1)])⟩

lemma geom_step3 {s r : ℝ} (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hrpos : 0 < r) (hrs : r ≤ s) (p q : Direction 3)
    (hp1 : |U (p : Space 3) 1| ≤ s) (hp2 : |U (p : Space 3) 2| ≤ r)
    (hcross_gt : s / 10 < ‖cross3 (p : Space 3) (q : Space 3)‖) :
    let n : Space 3 := (‖cross3 (p : Space 3) (q : Space 3)‖)⁻¹ • cross3 (p : Space 3) (q : Space 3)
    ∃ U'' : Space 3 ≃ₗᵢ[ℝ] Space 3, ∀ w : Direction 3,
      |U (w : Space 3) 1| ≤ s → |U (w : Space 3) 2| ≤ r → |⟪(w : Space 3), n⟫| ≤ r / 20 →
      |U'' (w : Space 3) 1| ≤ min (3 * s) 1 ∧ |U'' (w : Space 3) 2| ≤ r / 20 := by
  intro n
  have hspos : 0 < s := lt_of_lt_of_le hrpos hrs
  have hcross_pos : 0 < ‖cross3 (p : Space 3) (q : Space 3)‖ := by linarith only [hspos, hcross_gt]
  have hn_norm : ‖n‖ = 1 := by
    dsimp [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcross_pos), inv_mul_cancel₀ hcross_pos.ne']
  have hpn_orth : ⟪(p : Space 3), n⟫ = 0 := by
    dsimp [n]; rw [inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero]
  obtain ⟨U'', hU''⟩ := mkFrame_from_two (p : Space 3) n (dir_norm p) hn_norm hpn_orth
  have he0_norm : ‖U.symm e0Std‖ = 1 := by rw [U.symm.norm_map, norm_e0Std]
  have hp_e0 : ‖cross3 (p : Space 3) (U.symm e0Std)‖ ≤ (3 / 2 : ℝ) * s := by
    have hsq := frame_norm_cross_e0 U (p : Space 3)
    have h1 := sq_le_of_abs_le hp1
    have h2 := sq_le_of_abs_le (hp2.trans hrs)
    exact le_of_sq_le (by linarith only [hspos]) (by nlinarith only [hsq, h1, h2])
  refine ⟨U'', fun w hw1 hw2 hwn => ?_⟩
  refine ⟨le_min ?_ (abs_coord_le_one (by rw [U''.norm_map, dir_norm w]) 1), ?_⟩
  · have hw0 := (hU'' (w : Space 3)).1
    have h1 : ‖(w : Space 3)‖ ^ 2 = (U'' (w : Space 3) 0) ^ 2 + (U'' (w : Space 3) 1) ^ 2 + (U'' (w : Space 3) 2) ^ 2 := by
      rw [← U''.norm_map, space3_norm_sq]
    have hsq : (U'' (w : Space 3) 1) ^ 2 ≤ ‖cross3 (w : Space 3) (p : Space 3)‖ ^ 2 := by
      rw [norm_cross3_sq, dir_norm p, ← hw0, h1]; nlinarith only [sq_nonneg (U'' (w : Space 3) 2)]
    have habs : |U'' (w : Space 3) 1| ≤ ‖cross3 (w : Space 3) (p : Space 3)‖ :=
      abs_le_of_sq_le (norm_nonneg _) hsq
    have htri := cross3_triangle_unit (dir_norm w) he0_norm (dir_norm p)
    rw [norm_cross3_comm (U.symm e0Std) (p : Space 3)] at htri
    have hw_e0 : ‖cross3 (w : Space 3) (U.symm e0Std)‖ ≤ (3 / 2 : ℝ) * s := by
      have hsqw := frame_norm_cross_e0 U (w : Space 3)
      have ha := sq_le_of_abs_le hw1
      have hb := sq_le_of_abs_le (hw2.trans hrs)
      exact le_of_sq_le (by linarith only [hspos]) (by nlinarith only [hsqw, ha, hb])
    linarith only [habs, htri, hw_e0, hp_e0]
  · rw [(hU'' (w : Space 3)).2.2]; exact hwn

open Classical in
lemma sp_step2 {A : Finset (Direction 3 × Space 3)} {s r θ_low θ_high : ℝ}
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hrpos : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1)
    (hcard_star : θ_high * (A.card : ℝ) ≤
      ((A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r).card : ℝ))
    (hsmall : ∀ (s' r' : ℝ) (U' : Space 3 ≃ₗᵢ[ℝ] Space 3),
      0 < r' → r' ≤ s' → s' ≤ 1 → s' * r' ≤ (2 / 5 : ℝ) * (s * r) →
      ((A.filter fun p => |(U' (p.1 : Space 3)) 1| ≤ s' ∧ |(U' (p.1 : Space 3)) 2| ≤ r').card : ℝ) <
        θ_low * (A.card : ℝ)) :
    let A' := A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r
    ∀ p ∈ A',
      (θ_high - θ_low) * (A.card : ℝ) ≤
        ((A'.filter fun q => s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖).card : ℝ) := by
  intro A' p hp
  have hspos : 0 < s := lt_of_lt_of_le hrpos hrs
  have hbad_lt : ((A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10).card : ℝ) <
      θ_low * (A.card : ℝ) := by
    by_cases hcase : r ≤ s / 10
    · obtain ⟨U', hU'⟩ := geom_step2a U hrpos hcase hs1 p.1 (Finset.mem_filter.mp hp).2.2
      have hsub : (A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10) ⊆
          (A.filter fun q => |(U' (q.1 : Space 3)) 1| ≤ s / 5 ∧ |(U' (q.1 : Space 3)) 2| ≤ r) := by
        intro q hq
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨h2.1, hU' q.1 h2.2.2 h1.2⟩
      have hcle : ((A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10).card : ℝ) ≤
          ((A.filter fun q => |(U' (q.1 : Space 3)) 1| ≤ s / 5 ∧ |(U' (q.1 : Space 3)) 2| ≤ r).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact lt_of_le_of_lt hcle
        (hsmall (s / 5) r U' hrpos (by linarith only [hcase, hspos]) (by linarith only [hs1])
          (by nlinarith only [hrpos, hspos]))
    · push Not at hcase
      obtain ⟨U', hU'⟩ := geom_step2b hspos p.1
      have hsub : (A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10) ⊆
          (A.filter fun q => |(U' (q.1 : Space 3)) 1| ≤ s / 10 ∧ |(U' (q.1 : Space 3)) 2| ≤ s / 10) := by
        intro q hq
        have h1 := Finset.mem_filter.mp hq
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨h2.1, hU' q.1 h1.2⟩
      have hcle : ((A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10).card : ℝ) ≤
          ((A.filter fun q => |(U' (q.1 : Space 3)) 1| ≤ s / 10 ∧ |(U' (q.1 : Space 3)) 2| ≤ s / 10).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact lt_of_le_of_lt hcle
        (hsmall (s / 10) (s / 10) U' (by linarith only [hspos]) le_rfl (by linarith only [hs1])
          (by nlinarith only [hcase, hspos]))
  have hpart : (A'.filter fun q => s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖).card +
      (A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10).card = A'.card := by
    have h := card_filter_add_card_filter_not_eq A' (fun q => s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖)
    simpa only [not_lt] using h
  have hpartR : ((A'.filter fun q => s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖).card : ℝ) +
      ((A'.filter fun q => ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ ≤ s / 10).card : ℝ) = (A'.card : ℝ) := by
    exact_mod_cast hpart
  linarith only [hpartR, hbad_lt, hcard_star]

open Classical in
lemma sp_step3 {A : Finset (Direction 3 × Space 3)} {s r θ_low θ_high : ℝ}
    (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hrpos : 0 < r) (hrs : r ≤ s) (hs1 : s ≤ 1)
    (hcard_star : θ_high * (A.card : ℝ) ≤
      ((A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r).card : ℝ))
    (hsmall : ∀ (s' r' : ℝ) (U' : Space 3 ≃ₗᵢ[ℝ] Space 3),
      0 < r' → r' ≤ s' → s' ≤ 1 → s' * r' ≤ (2 / 5 : ℝ) * (s * r) →
      ((A.filter fun p => |(U' (p.1 : Space 3)) 1| ≤ s' ∧ |(U' (p.1 : Space 3)) 2| ≤ r').card : ℝ) <
        θ_low * (A.card : ℝ)) :
    let A' := A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r
    ∀ p ∈ A', ∀ q ∈ A', s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ →
      (θ_high - θ_low) * (A.card : ℝ) ≤
        ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
          |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) := by
  intro A' p hp q hq hcross_gt
  have hspos : 0 < s := lt_of_lt_of_le hrpos hrs
  have hcross_pos : 0 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ := by linarith only [hspos, hcross_gt]
  let n : Space 3 := (‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖)⁻¹ • cross3 (p.1 : Space 3) (q.1 : Space 3)
  have hp_filt := (Finset.mem_filter.mp hp).2
  obtain ⟨U'', hU''⟩ := geom_step3 U hrpos hrs p.1 q.1 hp_filt.1 hp_filt.2 hcross_gt
  let s'' : ℝ := min (3 * s) 1
  let r'' : ℝ := r / 20
  have hbad_lt : ((A'.filter fun w => |⟪(w.1 : Space 3), n⟫| ≤ r / 20).card : ℝ) < θ_low * (A.card : ℝ) := by
    have hsub : (A'.filter fun w => |⟪(w.1 : Space 3), n⟫| ≤ r / 20) ⊆
        (A.filter fun w => |(U'' (w.1 : Space 3)) 1| ≤ s'' ∧ |(U'' (w.1 : Space 3)) 2| ≤ r'') := by
      intro w hw
      have h1 := Finset.mem_filter.mp hw
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, hU'' w.1 h2.2.1 h2.2.2 h1.2⟩
    have hcle : ((A'.filter fun w => |⟪(w.1 : Space 3), n⟫| ≤ r / 20).card : ℝ) ≤
        ((A.filter fun w => |(U'' (w.1 : Space 3)) 1| ≤ s'' ∧ |(U'' (w.1 : Space 3)) 2| ≤ r'').card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hr''pos : 0 < r'' := by dsimp [r'']; linarith only [hrpos]
    have hr''le : r'' ≤ s'' := le_min (by dsimp [r'']; linarith only [hrs, hrpos]) (by dsimp [r'']; linarith only [hrs, hs1])
    have hs''le : s'' ≤ 3 * s := min_le_left _ _
    have harea : s'' * r'' ≤ (2 / 5 : ℝ) * (s * r) := by dsimp [r'']; nlinarith only [hs''le, hrpos, hspos]
    exact lt_of_le_of_lt hcle (hsmall s'' r'' U'' hr''pos hr''le (min_le_right _ _) harea)
  have hgood_sub : (A'.filter fun w => r / 20 < |⟪(w.1 : Space 3), n⟫|) ⊆
      (A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
        |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|) := by
    intro w hw
    have h1 := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
    rw [det_eq_inner_cross3]
    have heq : ⟪cross3 (p.1 : Space 3) (q.1 : Space 3), (w.1 : Space 3)⟫ =
        ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖ * ⟪(w.1 : Space 3), n⟫ := by
      dsimp [n]; rw [inner_smul_right, real_inner_comm]; field_simp [hcross_pos.ne']
    rw [heq, abs_mul, abs_of_pos hcross_pos]
    have hprod := mul_le_mul hcross_gt.le h1.2.le (by linarith only [hrpos]) hcross_pos.le
    linarith only [hprod]
  have hpart : (A'.filter fun w => r / 20 < |⟪(w.1 : Space 3), n⟫|).card +
      (A'.filter fun w => |⟪(w.1 : Space 3), n⟫| ≤ r / 20).card = A'.card := by
    have h := card_filter_add_card_filter_not_eq A' (fun w => r / 20 < |⟪(w.1 : Space 3), n⟫|)
    simpa only [not_lt] using h
  have hpartR : ((A'.filter fun w => r / 20 < |⟪(w.1 : Space 3), n⟫|).card : ℝ) +
      ((A'.filter fun w => |⟪(w.1 : Space 3), n⟫| ≤ r / 20).card : ℝ) = (A'.card : ℝ) := by
    exact_mod_cast hpart
  have hcle : ((A'.filter fun w => r / 20 < |⟪(w.1 : Space 3), n⟫|).card : ℝ) ≤
      ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
        |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hgood_sub)
  linarith only [hpartR, hbad_lt, hcard_star, hcle]

open Classical in
theorem single_point_broad_triples
    {δ α : ℝ} (hδpos : 0 < δ) (hδle : δ ≤ 1 / 2) (_hαpos : 0 < α) (hαle : α ≤ 1)
    (A : Finset (Direction 3 × Space 3))
    (hnp : ∀ n : Direction 3,
      8 * (A.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card < A.card) :
    ∃ (s r : ℝ) (U : Space 3 ≃ₗᵢ[ℝ] Space 3),
      δ ^ α < r ∧ r ≤ s ∧ s ≤ 1 ∧
      let A' := A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r
      (A.card : ℝ) ^ 3 ≤
        500 * (Real.log (1 / δ) + 1) ^ 2 *
          (((A' ×ˢ (A' ×ˢ A')).filter fun t =>
            (1 / 200 : ℝ) * s * r ≤
              |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) := by
  have hApos : 0 < A.card := by
    let n0 : Direction 3 := ⟨e0Std, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_e0Std⟩
    have h0 := hnp n0; omega
  have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
  have hδle1 : δ ≤ 1 := hδle.trans (by norm_num)
  let ρ : ℝ := δ ^ α
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos hδpos α
  have hfilt_all : (A.filter fun p => |((LinearIsometryEquiv.refl ℝ (Space 3)) (p.1 : Space 3)) 1| ≤ 1 ∧
      |((LinearIsometryEquiv.refl ℝ (Space 3)) (p.1 : Space 3)) 2| ≤ 1) = A := by
    refine Finset.filter_true_of_mem fun p _ => ?_
    exact ⟨abs_coord_le_one (dir_norm p.1) 1, abs_coord_le_one (dir_norm p.1) 2⟩
  let S : ℝ → Set ℝ := fun θ =>
    {a : ℝ | ∃ (s r : ℝ) (U : Space 3 ≃ₗᵢ[ℝ] Space 3),
      0 < r ∧ r ≤ s ∧ s ≤ 1 ∧ a = s * r ∧
      θ * (A.card : ℝ) ≤ ((A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r).card : ℝ)}
  have hS_ne : ∀ θ, θ ≤ 1 → (S θ).Nonempty := fun θ hθ =>
    ⟨1, 1, 1, LinearIsometryEquiv.refl ℝ (Space 3), one_pos, le_rfl, le_rfl, (one_mul 1).symm, by
      rw [hfilt_all]; nlinarith only [hθ, hAposR]⟩
  have hr_gt_of_card : ∀ (s r : ℝ) (U : Space 3 ≃ₗᵢ[ℝ] Space 3),
      (1 / 4 : ℝ) * (A.card : ℝ) ≤
        ((A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r).card : ℝ) →
      ρ < r := by
    intro s r U hcard
    by_contra hle; push Not at hle
    let n : Direction 3 := ⟨U.symm e2Std, by rw [Metric.mem_sphere, dist_zero_right, U.symm.norm_map]; exact norm_e2Std⟩
    have hsub : (A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r) ⊆
        (A.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ ρ) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
      change |⟪(p.1 : Space 3), U.symm e2Std⟫| ≤ ρ
      rw [frame_inner_e2 U (p.1 : Space 3)]; exact h1.2.2.trans hle
    have hcle : ((A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r).card : ℝ) ≤
        ((A.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ ρ).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hnp_n : (8 : ℝ) * ((A.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ ρ).card : ℝ) < (A.card : ℝ) := by
      exact_mod_cast hnp n
    linarith only [hcard, hcle, hnp_n]
  have hS_lb : ∀ θ, (1 / 4 : ℝ) ≤ θ → ∀ a ∈ S θ, ρ ^ 2 < a := by
    intro θ hθ a ⟨s, r, U, hrpos, hrs, _, ha, hcard⟩
    have hr_gt : ρ < r := hr_gt_of_card s r U (by nlinarith only [hθ, hcard, hAposR])
    rw [ha, sq]; nlinarith only [hr_gt, hrs, hρpos, hrpos]
  have hS_bdd : ∀ θ, (1 / 4 : ℝ) ≤ θ → BddBelow (S θ) := fun θ hθ =>
    ⟨ρ ^ 2, fun a ha => (hS_lb θ hθ a ha).le⟩
  let Φ : ℝ → ℝ := fun θ => sInf (S θ)
  have hΦ_ge : ∀ θ, (1 / 4 : ℝ) ≤ θ → θ ≤ 1 → ρ ^ 2 ≤ Φ θ := fun θ hθ1 hθ2 =>
    le_csInf (hS_ne θ hθ2) (fun a ha => (hS_lb θ hθ1 a ha).le)
  have hΦ_pos : ∀ θ, (1 / 4 : ℝ) ≤ θ → θ ≤ 1 → 0 < Φ θ := fun θ hθ1 hθ2 =>
    lt_of_lt_of_le (sq_pos_of_pos hρpos) (hΦ_ge θ hθ1 hθ2)
  have hΦ_le1 : Φ 1 ≤ 1 := csInf_le (hS_bdd 1 (by norm_num))
    ⟨1, 1, LinearIsometryEquiv.refl ℝ (Space 3), one_pos, le_rfl, le_rfl, (one_mul 1).symm, by rw [hfilt_all, one_mul]⟩
  let L : ℝ := Real.log (1 / δ) + 1
  have hLge1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδle1
    linarith only [Real.log_nonneg h1]
  let M : ℕ := 4 * Nat.ceil L
  have hMpos : 0 < M := by
    have hceil : 1 ≤ Nat.ceil L := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil L; rw [h0] at this; norm_num at this; linarith only [this, hLge1])
    dsimp [M]; omega
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hM_ge : 4 * L ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith only [Nat.le_ceil L]
  have hM_le : (M : ℝ) ≤ 8 * L := by
    dsimp [M]; push_cast
    have hc : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith only [hLge1])
    linarith only [hc, hLge1]
  let θ : ℕ → ℝ := fun k => 1 / 4 + 3 * (k : ℝ) / (4 * (M : ℝ))
  have hθ_ge : ∀ k, (1 / 4 : ℝ) ≤ θ k := fun k => by
    have h0 : 0 ≤ 3 * (k : ℝ) / (4 * (M : ℝ)) := by positivity
    dsimp [θ]; linarith only [h0]
  have hθ_le : ∀ k, k ≤ M → θ k ≤ 1 := fun k hk => by
    have hkR : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
    have hdiv : 3 * (k : ℝ) / (4 * (M : ℝ)) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith only [hkR]
    dsimp [θ]; linarith only [hdiv]
  have hθ0 : θ 0 = 1 / 4 := by dsimp [θ]; simp
  have hθM : θ M = 1 := by dsimp [θ]; field_simp [hMposR.ne']; ring
  have hex_k : ∃ k < M, Φ (θ (k + 1)) < 2 * Φ (θ k) := by
    by_contra hall; push Not at hall
    have hpow_step : ∀ k ≤ M, (2 : ℝ) ^ k * Φ (θ 0) ≤ Φ (θ k) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega); have h2 := hall k (by omega)
        calc (2 : ℝ) ^ (k + 1) * Φ (θ 0) = 2 * ((2 : ℝ) ^ k * Φ (θ 0)) := by ring
          _ ≤ 2 * Φ (θ k) := by linarith only [h1]
          _ ≤ Φ (θ (k + 1)) := h2
    have hM_ineq := hpow_step M le_rfl
    rw [hθ0, hθM] at hM_ineq
    have hρ2_ge : δ ^ 2 ≤ ρ ^ 2 := by
      have hδleρ : δ ≤ ρ := by simpa [ρ] using Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 hαle
      nlinarith only [hδleρ, hδpos]
    have h2M_gt : 1 / δ ^ 2 < (2 : ℝ) ^ M := by
      have he_lt : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
      have hexp_M : Real.exp ((M : ℝ) / 2) < (2 : ℝ) ^ M := by
        have h1 : Real.exp ((M : ℝ) / 2) = (Real.exp (1 / 2)) ^ M := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h1]
        have hsqrt : Real.exp (1 / 2) < 2 := by
          have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith only [hsq, he_lt, Real.exp_pos (1 / 2)]
        exact pow_lt_pow_left₀ hsqrt (Real.exp_pos _).le hMpos.ne'
      have hinv_eq : 1 / δ ^ 2 = Real.exp (2 * Real.log (1 / δ)) := by
        have h2 : Real.exp (2 * Real.log (1 / δ)) = (Real.exp (Real.log (1 / δ))) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2, Real.exp_log (one_div_pos.mpr hδpos)]; ring
      have hlt_exp : Real.exp (2 * Real.log (1 / δ)) < Real.exp ((M : ℝ) / 2) :=
        Real.exp_lt_exp.mpr (by linarith only [hM_ge])
      linarith only [hinv_eq, hlt_exp, hexp_M]
    have hΦ0_ge : δ ^ 2 ≤ Φ (1 / 4) := hρ2_ge.trans (hΦ_ge (1 / 4) le_rfl (by norm_num))
    have h1 : (1 / δ ^ 2) * δ ^ 2 < (2 : ℝ) ^ M * δ ^ 2 := mul_lt_mul_of_pos_right h2M_gt (sq_pos_of_pos hδpos)
    have h2 : (1 / δ ^ 2) * δ ^ 2 = 1 := by field_simp [hδpos.ne']
    have h3 : (2 : ℝ) ^ M * δ ^ 2 ≤ (2 : ℝ) ^ M * Φ (1 / 4) := mul_le_mul_of_nonneg_left hΦ0_ge (by positivity)
    linarith only [h1, h2, h3, hM_ineq, hΦ_le1]
  obtain ⟨k, hkM, hratio⟩ := hex_k
  have hΦk1_pos : 0 < Φ (θ (k + 1)) := hΦ_pos (θ (k + 1)) (hθ_ge _) (hθ_le _ (by omega))
  obtain ⟨a_star, ha_mem, ha_lt⟩ :=
    (csInf_lt_iff (hS_bdd (θ (k + 1)) (hθ_ge _)) (hS_ne (θ (k + 1)) (hθ_le _ (by omega)))).mp
      (show Φ (θ (k + 1)) < (5 / 4 : ℝ) * Φ (θ (k + 1)) by linarith only [hΦk1_pos])
  rcases ha_mem with ⟨s, r, U, hrpos, hrs, hs1, rfl, hcard_star⟩
  have hΦk_gt : (2 / 5 : ℝ) * (s * r) < Φ (θ k) := by linarith only [ha_lt, hratio]
  have hr_gt_ρ : ρ < r := hr_gt_of_card s r U (by nlinarith only [hθ_ge (k + 1), hcard_star, hAposR])
  refine ⟨s, r, U, hr_gt_ρ, hrs, hs1, ?_⟩
  let A' : Finset (Direction 3 × Space 3) :=
    A.filter fun p => |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r
  let Δθ : ℝ := θ (k + 1) - θ k
  have hΔθ_eq : Δθ = 3 / (4 * (M : ℝ)) := by dsimp [Δθ, θ]; push_cast; ring
  have hΔθ_ge : 3 / (32 * L) ≤ Δθ := by
    rw [hΔθ_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hM_le]
  have hΔθ_pos : 0 < Δθ := lt_of_lt_of_le (by positivity) hΔθ_ge
  have hsmall_rect : ∀ (s' r' : ℝ) (U' : Space 3 ≃ₗᵢ[ℝ] Space 3),
      0 < r' → r' ≤ s' → s' ≤ 1 → s' * r' ≤ (2 / 5 : ℝ) * (s * r) →
      ((A.filter fun p => |(U' (p.1 : Space 3)) 1| ≤ s' ∧ |(U' (p.1 : Space 3)) 2| ≤ r').card : ℝ) <
        θ k * (A.card : ℝ) := by
    intro s' r' U' hr'pos hr's' hs'1 harea
    by_contra hge; push Not at hge
    have hle : Φ (θ k) ≤ s' * r' := csInf_le (hS_bdd (θ k) (hθ_ge _)) ⟨s', r', U', hr'pos, hr's', hs'1, rfl, hge⟩
    linarith only [hle, harea, hΦk_gt]
  have hstep2 := sp_step2 U hrpos hrs hs1 hcard_star hsmall_rect
  have hstep3 := sp_step3 U hrpos hrs hs1 hcard_star hsmall_rect
  have htriple_lb : (1 / 4 : ℝ) * Δθ ^ 2 * (A.card : ℝ) ^ 3 ≤
      (((A' ×ˢ (A' ×ˢ A')).filter fun t =>
        (1 / 200 : ℝ) * s * r ≤
          |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) := by
    have hcard_eq : (((A' ×ˢ (A' ×ˢ A')).filter fun t =>
        (1 / 200 : ℝ) * s * r ≤
          |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) =
        ∑ p ∈ A', ∑ q ∈ A',
          ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
            |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    rw [hcard_eq]
    have hinner : ∀ p ∈ A',
        Δθ ^ 2 * (A.card : ℝ) ^ 2 ≤
          ∑ q ∈ A', ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
            |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) := by
      intro p hp
      let Gp := A'.filter fun q => s / 10 < ‖cross3 (p.1 : Space 3) (q.1 : Space 3)‖
      calc Δθ ^ 2 * (A.card : ℝ) ^ 2
          = (Δθ * (A.card : ℝ)) * (Δθ * (A.card : ℝ)) := by ring
        _ ≤ (Gp.card : ℝ) * (Δθ * (A.card : ℝ)) :=
            mul_le_mul_of_nonneg_right (hstep2 p hp) (by positivity)
        _ = ∑ _q ∈ Gp, (Δθ * (A.card : ℝ)) := by simp
        _ ≤ ∑ q ∈ Gp, ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
              |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) :=
            Finset.sum_le_sum fun q hq => hstep3 p hp q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
        _ ≤ ∑ q ∈ A', ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
              |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hA'_ge : (1 / 4 : ℝ) * (A.card : ℝ) ≤ (A'.card : ℝ) := by nlinarith only [hθ_ge (k + 1), hcard_star, hAposR]
    calc (1 / 4 : ℝ) * Δθ ^ 2 * (A.card : ℝ) ^ 3
        = ((1 / 4 : ℝ) * (A.card : ℝ)) * (Δθ ^ 2 * (A.card : ℝ) ^ 2) := by ring
      _ ≤ (A'.card : ℝ) * (Δθ ^ 2 * (A.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hA'_ge (by positivity)
      _ = ∑ _p ∈ A', (Δθ ^ 2 * (A.card : ℝ) ^ 2) := by simp
      _ ≤ ∑ p ∈ A', ∑ q ∈ A', ((A'.filter fun w => (1 / 200 : ℝ) * s * r ≤
            |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|).card : ℝ) :=
          Finset.sum_le_sum hinner
  have h500 : (1 : ℝ) ≤ 500 * L ^ 2 * ((1 / 4 : ℝ) * Δθ ^ 2) := by
    have hLpos : 0 < L := by linarith only [hLge1]
    have hsq : (3 / (32 * L)) ^ 2 ≤ Δθ ^ 2 := by
      nlinarith only [hΔθ_ge, show (0 : ℝ) < 3 / (32 * L) by positivity]
    have h1 : 500 * L ^ 2 * ((1 / 4 : ℝ) * (3 / (32 * L)) ^ 2) = 1125 / 1024 := by
      field_simp [hLpos.ne']; ring
    nlinarith only [h1, hsq, sq_nonneg L]
  calc (A.card : ℝ) ^ 3
      = 1 * (A.card : ℝ) ^ 3 := (one_mul _).symm
    _ ≤ (500 * L ^ 2 * ((1 / 4 : ℝ) * Δθ ^ 2)) * (A.card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h500 (by positivity)
    _ = 500 * L ^ 2 * ((1 / 4 : ℝ) * Δθ ^ 2 * (A.card : ℝ) ^ 3) := by ring
    _ ≤ 500 * L ^ 2 * (((A' ×ˢ (A' ×ˢ A')).filter fun t =>
          (1 / 200 : ℝ) * s * r ≤
            |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) :=
        mul_le_mul_of_nonneg_left htriple_lb (by positivity)

-- ============================================================
-- Section 3: 3-Face Projective (s x r)-Rectangle Net on S^2
-- ============================================================

noncomputable def cycEquiv (f : Fin 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 := by
  let perm : Fin 3 ≃ Fin 3 :=
    match f with
    | ⟨0, _⟩ => Equiv.refl (Fin 3)
    | ⟨1, _⟩ =>
      { toFun := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
        invFun := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    | ⟨2, _⟩ =>
      { toFun := fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
        invFun := fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
  exact LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ perm

lemma cycEquiv_symm_0 (v : Space 3) :
    ((cycEquiv 0).symm v) 0 = v 0 ∧ ((cycEquiv 0).symm v) 1 = v 1 ∧ ((cycEquiv 0).symm v) 2 = v 2 :=
  ⟨rfl, rfl, rfl⟩

lemma cycEquiv_symm_1 (v : Space 3) :
    ((cycEquiv 1).symm v) 0 = v 1 ∧ ((cycEquiv 1).symm v) 1 = v 2 ∧ ((cycEquiv 1).symm v) 2 = v 0 :=
  ⟨rfl, rfl, rfl⟩

lemma cycEquiv_symm_2 (v : Space 3) :
    ((cycEquiv 2).symm v) 0 = v 2 ∧ ((cycEquiv 2).symm v) 1 = v 0 ∧ ((cycEquiv 2).symm v) 2 = v 1 :=
  ⟨rfl, rfl, rfl⟩

lemma exists_max_coord (v : Space 3) (hv : ‖v‖ = 1) :
    ∃ f : Fin 3,
      |((cycEquiv f).symm v) 1| ≤ |((cycEquiv f).symm v) 0| ∧
      |((cycEquiv f).symm v) 2| ≤ |((cycEquiv f).symm v) 0| ∧
      (1 / 2 : ℝ) ≤ |((cycEquiv f).symm v) 0| := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := space3_norm_sq v; rw [hv] at this; linarith only [this]
  have half_of_max : ∀ {a b c : ℝ}, a ^ 2 + b ^ 2 + c ^ 2 = 1 → |b| ≤ |a| → |c| ≤ |a| → (1 / 2 : ℝ) ≤ |a| := by
    intro a b c hs hb hc
    have h1 : b ^ 2 ≤ a ^ 2 := by have := sq_le_of_abs_le hb; simpa only [sq_abs] using this
    have h2 : c ^ 2 ≤ a ^ 2 := by have := sq_le_of_abs_le hc; simpa only [sq_abs] using this
    have h3 : (1 / 2 : ℝ) ^ 2 ≤ |a| ^ 2 := by rw [sq_abs]; linarith only [hs, h1, h2]
    exact le_of_sq_le (abs_nonneg a) h3
  by_cases h01 : |v 1| ≤ |v 0|
  · by_cases h02 : |v 2| ≤ |v 0|
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [(cycEquiv_symm_0 v).1, (cycEquiv_symm_0 v).2.1]; exact h01
      · rw [(cycEquiv_symm_0 v).1, (cycEquiv_symm_0 v).2.2]; exact h02
      · rw [(cycEquiv_symm_0 v).1]; exact half_of_max hsq h01 h02
    · push Not at h02
      refine ⟨2, ?_, ?_, ?_⟩
      · rw [(cycEquiv_symm_2 v).1, (cycEquiv_symm_2 v).2.1]; exact h02.le
      · rw [(cycEquiv_symm_2 v).1, (cycEquiv_symm_2 v).2.2]; exact h01.trans h02.le
      · rw [(cycEquiv_symm_2 v).1]; exact half_of_max (by linarith only [hsq]) h02.le (h01.trans h02.le)
  · push Not at h01
    by_cases h12 : |v 2| ≤ |v 1|
    · refine ⟨1, ?_, ?_, ?_⟩
      · rw [(cycEquiv_symm_1 v).1, (cycEquiv_symm_1 v).2.1]; exact h12
      · rw [(cycEquiv_symm_1 v).1, (cycEquiv_symm_1 v).2.2]; exact h01.le
      · rw [(cycEquiv_symm_1 v).1]; exact half_of_max (by linarith only [hsq]) h12 h01.le
    · push Not at h12
      refine ⟨2, ?_, ?_, ?_⟩
      · rw [(cycEquiv_symm_2 v).1, (cycEquiv_symm_2 v).2.1]; exact h01.le.trans h12.le
      · rw [(cycEquiv_symm_2 v).1, (cycEquiv_symm_2 v).2.2]; exact h12.le
      · rw [(cycEquiv_symm_2 v).1]; exact half_of_max (by linarith only [hsq]) (h01.le.trans h12.le) h12.le

lemma card_int_abs_sub_le (a R : ℝ) (S : Finset ℤ) :
    (S.filter fun k : ℤ => |(k : ℝ) - a| ≤ R).card ≤ 2 * Nat.ceil R + 1 := by
  let c : ℤ := Int.floor a
  let n : ℕ := Nat.ceil R
  have hsub : (S.filter fun k : ℤ => |(k : ℝ) - a| ≤ R) ⊆ Finset.Icc (c - (n : ℤ)) (c + (n : ℤ)) := by
    intro k hk
    have habs := (Finset.mem_filter.mp hk).2
    rw [abs_le] at habs
    have hc1 : (c : ℝ) ≤ a := Int.floor_le a
    have hc2 : a < (c : ℝ) + 1 := Int.lt_floor_add_one a
    have hn : R ≤ (n : ℝ) := Nat.le_ceil R
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((c - (n : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith only [habs.1, hc1, hn]
      exact_mod_cast h1
    · have h2 : (k : ℝ) < ((c + (n : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith only [habs.2, hc2, hn]
      have h2' : k < c + (n : ℤ) + 1 := by exact_mod_cast h2
      omega
  have hcard : (Finset.Icc (c - (n : ℤ)) (c + (n : ℤ))).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  exact (Finset.card_le_card hsub).trans hcard.le

lemma norm_unit_sub_le {x y : Space 3} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖(‖x‖)⁻¹ • x - (‖y‖)⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have hxpos : 0 < ‖x‖ := by linarith only [hx]
  have hypos : 0 < ‖y‖ := by linarith only [hy]
  have hdecomp : (‖x‖)⁻¹ • x - (‖y‖)⁻¹ • y =
      (‖x‖)⁻¹ • (x - y) + ((‖x‖)⁻¹ - (‖y‖)⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  have h1 : ‖(‖x‖)⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    have hinv : (‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    nlinarith only [hinv, norm_nonneg (x - y)]
  have h2 : ‖((‖x‖)⁻¹ - (‖y‖)⁻¹) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : (‖x‖)⁻¹ - (‖y‖)⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by
      field_simp [hxpos.ne', hypos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hxpos hypos)]
    have hmul : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
      field_simp [hxpos.ne', hypos.ne']
    rw [hmul]
    have hlip : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    exact (div_le_self (abs_nonneg _) hx).trans hlip
  linarith only [h1, h2, norm_add_le ((‖x‖)⁻¹ • (x - y)) (((‖x‖)⁻¹ - (‖y‖)⁻¹) • y)]

lemma exists_sign_norm_sub_le_cross {v e0 : Space 3} (hv : ‖v‖ = 1) (he0 : ‖e0‖ = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖σ • v - e0‖ ^ 2 ≤ 2 * ‖cross3 v e0‖ ^ 2 := by
  by_cases h : 0 ≤ ⟪v, e0⟫
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, norm_sub_sq_real, norm_cross3_sq, hv, he0]
    have hle : ⟪v, e0⟫ ≤ 1 := by
      have := abs_real_inner_le_norm v e0; rw [hv, he0, mul_one] at this; exact (abs_le.mp this).2
    nlinarith only [h, hle]
  · push Not at h
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_smul, norm_sub_sq_real, inner_neg_left, norm_neg, norm_cross3_sq, hv, he0]
    have hge : -1 ≤ ⟪v, e0⟫ := by
      have := abs_real_inner_le_norm v e0; rw [hv, he0, mul_one] at this; exact (abs_le.mp this).1
    nlinarith only [h, hge]

lemma card_filter_prod_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α × β → Prop) [DecidablePred P]
    (M : ℕ) (hM : ∀ a ∈ A, (B.filter fun b => P (a, b)).card ≤ M) :
    ((A ×ˢ B).filter P).card ≤ A.card * M := by
  have heq : ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter fun b => P (a, b)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [heq]
  calc ∑ a ∈ A, (B.filter fun b => P (a, b)).card
      ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hM
    _ = A.card * M := by simp

lemma card_filter_prod_le_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α × β → Prop) [DecidablePred P]
    (M : ℕ) (hM : ∀ b ∈ B, (A.filter fun a => P (a, b)).card ≤ M) :
    ((A ×ˢ B).filter P).card ≤ B.card * M := by
  have heq : ((A ×ˢ B).filter P).card = ∑ b ∈ B, (A.filter fun a => P (a, b)).card := by
    simp only [Finset.card_filter, Finset.sum_product_right]
  rw [heq]
  calc ∑ b ∈ B, (A.filter fun a => P (a, b)).card
      ≤ ∑ _b ∈ B, M := Finset.sum_le_sum hM
    _ = B.card * M := by simp

lemma abs_div_nat_le_one {k : ℤ} {m : ℕ} (hm : 0 < m) (hk : k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)) :
    |(k : ℝ) / (m : ℝ)| ≤ 1 := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hI := Finset.mem_Icc.mp hk
  rw [abs_div, abs_of_pos hmR, div_le_one hmR, abs_le]
  exact ⟨by exact_mod_cast hI.1, by exact_mod_cast hI.2⟩

open Classical in
lemma regime2_grid_overlap {r0 : ℝ} {m : ℕ} (hr0pos : 0 < r0) (hr0lt : 64 * r0 < 1)
    (hm_pos : 0 < m) (hm_le : (m : ℝ) ≤ 3 / r0) (v : Direction 3) :
    let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    (((I ×ˢ I).filter fun q : ℤ × ℤ =>
      |(v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
        (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| ≤ 8 * r0).card : ℝ) ≤
    5404 * (1 / (4 * r0)) := by
  intro I
  have hv_norm : ‖(v : Space 3)‖ = 1 := dir_norm v
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hI_card : I.card = 2 * m + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hm2_le : ((2 * m + 1 : ℕ) : ℝ) ≤ 7 / r0 := by
    push_cast
    have h1 : (1 : ℝ) ≤ 1 / r0 := (one_le_div hr0pos).mpr (by linarith only [hr0lt])
    have hsum : 2 * (3 / r0) + 1 / r0 = 7 / r0 := by ring
    linarith only [hm_le, h1, hsum]
  have hmr0 : (m : ℝ) * r0 ≤ 3 := (le_div_iff₀ hr0pos).mp hm_le
  by_cases hv2 : (1 / 4 : ℝ) ≤ |(v : Space 3) 2|
  · have hv2_pos : 0 < |(v : Space 3) 2| := by linarith only [hv2]
    have hv2_ne : (v : Space 3) 2 ≠ 0 := abs_pos.mp hv2_pos
    have hcard : ((I ×ˢ I).filter fun q : ℤ × ℤ =>
        |(v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
          (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| ≤ 8 * r0).card ≤ (2 * m + 1) * 193 := by
      rw [← hI_card]
      refine card_filter_prod_le I I _ 193 fun k1 _ => ?_
      let center : ℝ := -(m : ℝ) * ((v : Space 3) 0 + (v : Space 3) 1 * ((k1 : ℝ) / (m : ℝ))) / (v : Space 3) 2
      have hsub : (I.filter fun k2 : ℤ =>
          |(v : Space 3) 0 + (v : Space 3) 1 * ((k1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((k2 : ℝ) / (m : ℝ))| ≤ 8 * r0) ⊆
          (I.filter fun k2 : ℤ => |(k2 : ℝ) - center| ≤ 96) := by
        intro k2 hk2
        have hmem := (Finset.mem_filter.mp hk2).1
        have habs := (Finset.mem_filter.mp hk2).2
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        have heq : (k2 : ℝ) - center =
            ((m : ℝ) / (v : Space 3) 2) *
              ((v : Space 3) 0 + (v : Space 3) 1 * ((k1 : ℝ) / (m : ℝ)) +
                (v : Space 3) 2 * ((k2 : ℝ) / (m : ℝ))) := by
          dsimp [center]; field_simp [hm_posR.ne', hv2_ne]; ring
        rw [heq, abs_mul, abs_div, abs_of_pos hm_posR]
        have hdiv : (m : ℝ) / |(v : Space 3) 2| ≤ 4 * (m : ℝ) := by
          rw [div_le_iff₀ hv2_pos]; nlinarith only [hv2, hm_posR]
        have h1 := mul_le_mul hdiv habs (abs_nonneg _) (by positivity)
        linarith only [h1, hmr0]
      have h193 := (Finset.card_le_card hsub).trans (card_int_abs_sub_le center 96 I)
      have hceil : Nat.ceil (96 : ℝ) = 96 := by norm_num
      rw [hceil] at h193; exact h193
    calc (((I ×ˢ I).filter _).card : ℝ) ≤ ((2 * m + 1) * 193 : ℕ) := Nat.cast_le.mpr hcard
      _ = ((2 * m + 1 : ℕ) : ℝ) * 193 := by push_cast; ring
      _ ≤ (7 / r0) * 193 := by linarith only [hm2_le]
      _ = 5404 * (1 / (4 * r0)) := by ring
  · push Not at hv2
    by_cases hv1 : (1 / 4 : ℝ) ≤ |(v : Space 3) 1|
    · have hv1_pos : 0 < |(v : Space 3) 1| := by linarith only [hv1]
      have hv1_ne : (v : Space 3) 1 ≠ 0 := abs_pos.mp hv1_pos
      have hcard : ((I ×ˢ I).filter fun q : ℤ × ℤ =>
          |(v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| ≤ 8 * r0).card ≤ (2 * m + 1) * 193 := by
        rw [← hI_card]
        refine card_filter_prod_le_right I I _ 193 fun k2 _ => ?_
        let center : ℝ := -(m : ℝ) * ((v : Space 3) 0 + (v : Space 3) 2 * ((k2 : ℝ) / (m : ℝ))) / (v : Space 3) 1
        have hsub : (I.filter fun k1 : ℤ =>
            |(v : Space 3) 0 + (v : Space 3) 1 * ((k1 : ℝ) / (m : ℝ)) +
              (v : Space 3) 2 * ((k2 : ℝ) / (m : ℝ))| ≤ 8 * r0) ⊆
            (I.filter fun k1 : ℤ => |(k1 : ℝ) - center| ≤ 96) := by
          intro k1 hk1
          have hmem := (Finset.mem_filter.mp hk1).1
          have habs := (Finset.mem_filter.mp hk1).2
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          have heq : (k1 : ℝ) - center =
              ((m : ℝ) / (v : Space 3) 1) *
                ((v : Space 3) 0 + (v : Space 3) 1 * ((k1 : ℝ) / (m : ℝ)) +
                  (v : Space 3) 2 * ((k2 : ℝ) / (m : ℝ))) := by
            dsimp [center]; field_simp [hm_posR.ne', hv1_ne]; ring
          rw [heq, abs_mul, abs_div, abs_of_pos hm_posR]
          have hdiv : (m : ℝ) / |(v : Space 3) 1| ≤ 4 * (m : ℝ) := by
            rw [div_le_iff₀ hv1_pos]; nlinarith only [hv1, hm_posR]
          have h1 := mul_le_mul hdiv habs (abs_nonneg _) (by positivity)
          linarith only [h1, hmr0]
        have h193 := (Finset.card_le_card hsub).trans (card_int_abs_sub_le center 96 I)
        have hceil : Nat.ceil (96 : ℝ) = 96 := by norm_num
        rw [hceil] at h193; exact h193
      calc (((I ×ˢ I).filter _).card : ℝ) ≤ ((2 * m + 1) * 193 : ℕ) := Nat.cast_le.mpr hcard
        _ = ((2 * m + 1 : ℕ) : ℝ) * 193 := by push_cast; ring
        _ ≤ (7 / r0) * 193 := by linarith only [hm2_le]
        _ = 5404 * (1 / (4 * r0)) := by ring
    · push Not at hv1
      have hemp : ((I ×ˢ I).filter fun q : ℤ × ℤ =>
          |(v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| ≤ 8 * r0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have hq12 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        have habs := (Finset.mem_filter.mp hq).2
        have ha_le := abs_div_nat_le_one hm_pos hq12.1
        have hb_le := abs_div_nat_le_one hm_pos hq12.2
        have hv0_gt : (3 / 4 : ℝ) ≤ |(v : Space 3) 0| := by
          have hsq := space3_norm_sq (v : Space 3); rw [hv_norm] at hsq
          have h1 := sq_le_of_abs_le hv1.le
          have h2 := sq_le_of_abs_le hv2.le
          have h0 : (3 / 4 : ℝ) ^ 2 ≤ |(v : Space 3) 0| ^ 2 := by rw [sq_abs]; linarith only [hsq, h1, h2]
          exact le_of_sq_le (abs_nonneg _) h0
        have hrest : |(v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| < 1 / 2 := by
          have h1 : |(v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ))| < 1 / 4 := by
            rw [abs_mul]; nlinarith only [hv1, ha_le, abs_nonneg ((v : Space 3) 1), abs_nonneg ((q.1 : ℝ) / (m : ℝ))]
          have h2 : |(v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| < 1 / 4 := by
            rw [abs_mul]; nlinarith only [hv2, hb_le, abs_nonneg ((v : Space 3) 2), abs_nonneg ((q.2 : ℝ) / (m : ℝ))]
          linarith only [h1, h2, abs_add_le ((v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ))) ((v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ)))]
        have htri := abs_sub_abs_le_abs_add ((v : Space 3) 0)
          ((v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) + (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ)))
        have hadd_assoc : (v : Space 3) 0 + ((v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))) =
            (v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
            (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ)) := by ring
        rw [hadd_assoc] at htri
        linarith only [htri, hv0_gt, hrest, habs, hr0lt]
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

open Classical in
lemma regime2_face0_net {r0 : ℝ} (hr0pos : 0 < r0) (hr0lt : 64 * r0 < 1) :
    ∃ (N0 : ℕ) (U0 : Fin N0 → Space 3 ≃ₗᵢ[ℝ] Space 3),
      (∀ (Ustar : Space 3 ≃ₗᵢ[ℝ] Space 3),
        |(Ustar.symm e2Std) 1| ≤ |(Ustar.symm e2Std) 0| →
        |(Ustar.symm e2Std) 2| ≤ |(Ustar.symm e2Std) 0| →
        (1 / 2 : ℝ) ≤ |(Ustar.symm e2Std) 0| →
        ∃ i : Fin N0, ∀ v : Direction 3, |Ustar (v : Space 3) 2| ≤ r0 →
          |U0 i (v : Space 3) 1| ≤ 1 ∧ |U0 i (v : Space 3) 2| ≤ 4 * r0) ∧
      (∀ v : Direction 3,
        ((Finset.univ.filter fun i : Fin N0 =>
          |U0 i (v : Space 3) 1| ≤ 1 ∧ |U0 i (v : Space 3) 2| ≤ 4 * r0).card : ℝ) ≤
        5404 * (1 / (4 * r0))) := by
  let m : ℕ := Nat.ceil (2 / r0)
  have hm_ge : 2 / r0 ≤ (m : ℝ) := Nat.le_ceil (2 / r0)
  have hm_pos : 0 < m := by
    have h1 : (1 : ℝ) < 2 / r0 := by rw [lt_div_iff₀ hr0pos]; linarith only [hr0lt]
    have h2 : (0 : ℝ) < (m : ℝ) := by linarith only [h1, hm_ge]
    exact_mod_cast h2
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_le : (m : ℝ) ≤ 3 / r0 := by
    have hlt : (m : ℝ) < 2 / r0 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / r0 := (one_le_div hr0pos).mpr (by linarith only [hr0lt])
    have hsum : 2 / r0 + 1 / r0 = 3 / r0 := by ring
    linarith only [hlt, h1, hsum]
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let grid : Finset (ℤ × ℤ) := I ×ˢ I
  let N0 : ℕ := Fintype.card {q // q ∈ grid}
  let eIdx : Fin N0 ≃ {q // q ∈ grid} := (Fintype.equivFin {q // q ∈ grid}).symm
  have hgrid_frame : ∀ q : ℤ × ℤ, ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      let p : Space 3 := WithLp.toLp 2 ![1, (q.1 : ℝ) / (m : ℝ), (q.2 : ℝ) / (m : ℝ)]
      ∀ v : Space 3, U v 2 = ⟪v, (‖p‖)⁻¹ • p⟫ := by
    intro q
    let p : Space 3 := WithLp.toLp 2 ![1, (q.1 : ℝ) / (m : ℝ), (q.2 : ℝ) / (m : ℝ)]
    have hp_ge1 : 1 ≤ ‖p‖ := norm_vec1_ge_one _ _
    have hp_pos : 0 < ‖p‖ := by linarith only [hp_ge1]
    let e2 : Space 3 := (‖p‖)⁻¹ • p
    have he2 : ‖e2‖ = 1 := by
      dsimp [e2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
    obtain ⟨e0, he0, he02⟩ := exists_orth_unit e2 he2
    obtain ⟨U, hU⟩ := mkFrame_from_two e0 e2 he0 he2 (by rw [real_inner_comm]; exact he02)
    exact ⟨U, fun v => (hU v).2.2⟩
  choose Ugrid hUgrid using hgrid_frame
  let U0 : Fin N0 → Space 3 ≃ₗᵢ[ℝ] Space 3 := fun i => Ugrid (eIdx i).1
  refine ⟨N0, U0, ?_, ?_⟩
  · intro Ustar h1le h2le h0ge
    let e2s : Space 3 := Ustar.symm e2Std
    have he2s_norm : ‖e2s‖ = 1 := by dsimp [e2s]; rw [Ustar.symm.norm_map, norm_e2Std]
    have he2s0_ne : e2s 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at h0ge; linarith only [h0ge]
    let astar : ℝ := e2s 1 / e2s 0
    let bstar : ℝ := e2s 2 / e2s 0
    have hastar : |astar| ≤ 1 := by dsimp [astar]; rw [abs_div, div_le_one (by linarith only [h0ge])]; exact h1le
    have hbstar : |bstar| ≤ 1 := by dsimp [bstar]; rw [abs_div, div_le_one (by linarith only [h0ge])]; exact h2le
    let k1 : ℤ := Int.floor (astar * (m : ℝ) + 1 / 2)
    let k2 : ℤ := Int.floor (bstar * (m : ℝ) + 1 / 2)
    have hk1_mem : k1 ∈ I := by
      rw [Finset.mem_Icc]
      have ha1 := (abs_le.mp hastar).1; have ha2 := (abs_le.mp hastar).2
      constructor
      · exact Int.le_floor.mpr (by push_cast; nlinarith only [ha1, hm_posR])
      · have hlt : k1 < (m : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; nlinarith only [ha2, hm_posR])
        omega
    have hk2_mem : k2 ∈ I := by
      rw [Finset.mem_Icc]
      have hb1 := (abs_le.mp hbstar).1; have hb2 := (abs_le.mp hbstar).2
      constructor
      · exact Int.le_floor.mpr (by push_cast; nlinarith only [hb1, hm_posR])
      · have hlt : k2 < (m : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; nlinarith only [hb2, hm_posR])
        omega
    have hq_mem : (k1, k2) ∈ grid := Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩
    let i : Fin N0 := eIdx.symm ⟨(k1, k2), hq_mem⟩
    refine ⟨i, fun v hv => ?_⟩
    refine ⟨abs_coord_le_one (by rw [(U0 i).norm_map, dir_norm v]) 1, ?_⟩
    have hi_eq : (eIdx i).1 = (k1, k2) := by simp [i]
    have hU02 : U0 i (v : Space 3) 2 =
        ⟪(v : Space 3), (‖(WithLp.toLp 2 ![1, (k1 : ℝ) / (m : ℝ), (k2 : ℝ) / (m : ℝ)] : Space 3)‖)⁻¹ •
          WithLp.toLp 2 ![1, (k1 : ℝ) / (m : ℝ), (k2 : ℝ) / (m : ℝ)]⟫ := by
      dsimp [U0]; rw [hi_eq]; exact hUgrid (k1, k2) (v : Space 3)
    rw [hU02]
    let pstar : Space 3 := WithLp.toLp 2 ![1, astar, bstar]
    let pgrid : Space 3 := WithLp.toLp 2 ![1, (k1 : ℝ) / (m : ℝ), (k2 : ℝ) / (m : ℝ)]
    have hpstar_ge1 : 1 ≤ ‖pstar‖ := norm_vec1_ge_one _ _
    have hpgrid_ge1 : 1 ≤ ‖pgrid‖ := norm_vec1_ge_one _ _
    have hpstar_unit : (‖pstar‖)⁻¹ • pstar = (if 0 ≤ e2s 0 then (1 : ℝ) else -1) • e2s := by
      have hscale : pstar = (e2s 0)⁻¹ • e2s := by
        ext j; fin_cases j <;> simp [pstar, astar, bstar, div_eq_inv_mul, inv_mul_cancel₀ he2s0_ne]
      have hnorm : ‖pstar‖ = (|e2s 0|)⁻¹ := by
        rw [hscale, norm_smul, Real.norm_eq_abs, abs_inv, he2s_norm, mul_one]
      rw [hnorm, inv_inv, hscale, smul_smul]; congr 1
      split_ifs with hpos
      · rw [abs_of_nonneg hpos, mul_inv_cancel₀ he2s0_ne]
      · rw [abs_of_neg (lt_of_not_ge hpos), neg_mul, mul_inv_cancel₀ he2s0_ne]
    have hmr0_ge : 2 ≤ (m : ℝ) * r0 := (div_le_iff₀ hr0pos).mp hm_ge
    have hdiff_a : |astar - (k1 : ℝ) / (m : ℝ)| ≤ r0 / 4 := by
      have h1 : (k1 : ℝ) ≤ astar * (m : ℝ) + 1 / 2 := Int.floor_le _
      have h2 : astar * (m : ℝ) + 1 / 2 < (k1 : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : |astar * (m : ℝ) - (k1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
      have heq : astar - (k1 : ℝ) / (m : ℝ) = (astar * (m : ℝ) - (k1 : ℝ)) / (m : ℝ) := by field_simp [hm_posR.ne']
      rw [heq, abs_div, abs_of_pos hm_posR]
      have h5 : (1 / 2 : ℝ) / (m : ℝ) ≤ r0 / 4 := by
        rw [div_le_div_iff₀ hm_posR (by norm_num : (0 : ℝ) < 4)]; linarith only [hmr0_ge]
      exact (div_le_div_of_nonneg_right h3 hm_posR.le).trans h5
    have hdiff_b : |bstar - (k2 : ℝ) / (m : ℝ)| ≤ r0 / 4 := by
      have h1 : (k2 : ℝ) ≤ bstar * (m : ℝ) + 1 / 2 := Int.floor_le _
      have h2 : bstar * (m : ℝ) + 1 / 2 < (k2 : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : |bstar * (m : ℝ) - (k2 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
      have heq : bstar - (k2 : ℝ) / (m : ℝ) = (bstar * (m : ℝ) - (k2 : ℝ)) / (m : ℝ) := by field_simp [hm_posR.ne']
      rw [heq, abs_div, abs_of_pos hm_posR]
      have h5 : (1 / 2 : ℝ) / (m : ℝ) ≤ r0 / 4 := by
        rw [div_le_div_iff₀ hm_posR (by norm_num : (0 : ℝ) < 4)]; linarith only [hmr0_ge]
      exact (div_le_div_of_nonneg_right h3 hm_posR.le).trans h5
    have hp_dist : ‖pstar - pgrid‖ ≤ r0 / 2 := by
      have hsq : ‖pstar - pgrid‖ ^ 2 ≤ (r0 / 2) ^ 2 := by
        rw [space3_norm_sq]
        have h0 : (pstar - pgrid) 0 = 0 := by simp [pstar, pgrid]
        have h1 : (pstar - pgrid) 1 = astar - (k1 : ℝ) / (m : ℝ) := by simp [pstar, pgrid]
        have h2 : (pstar - pgrid) 2 = bstar - (k2 : ℝ) / (m : ℝ) := by simp [pstar, pgrid]
        rw [h0, h1, h2]
        have ha := sq_le_of_abs_le hdiff_a
        have hb := sq_le_of_abs_le hdiff_b
        nlinarith only [ha, hb]
      exact le_of_sq_le (by linarith only [hr0pos]) hsq
    have hunit_dist : ‖(‖pstar‖)⁻¹ • pstar - (‖pgrid‖)⁻¹ • pgrid‖ ≤ r0 := by
      linarith only [hp_dist, norm_unit_sub_le hpstar_ge1 hpgrid_ge1]
    have hinner_star : |⟪(v : Space 3), (‖pstar‖)⁻¹ • pstar⟫| ≤ r0 := by
      rw [hpstar_unit, inner_smul_right, abs_mul]
      have hsig : |if 0 ≤ e2s 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      rw [hsig, one_mul, frame_inner_e2 Ustar (v : Space 3)]; exact hv
    have hinner_diff : |⟪(v : Space 3), (‖pgrid‖)⁻¹ • pgrid⟫ - ⟪(v : Space 3), (‖pstar‖)⁻¹ • pstar⟫| ≤ r0 := by
      rw [← inner_sub_right]
      have hcs := abs_real_inner_le_norm (v : Space 3) ((‖pgrid‖)⁻¹ • pgrid - (‖pstar‖)⁻¹ • pstar)
      rw [dir_norm v, one_mul, norm_sub_rev] at hcs
      exact hcs.trans hunit_dist
    have htri := abs_add_le (⟪(v : Space 3), (‖pgrid‖)⁻¹ • pgrid⟫ - ⟪(v : Space 3), (‖pstar‖)⁻¹ • pstar⟫)
      ⟪(v : Space 3), (‖pstar‖)⁻¹ • pstar⟫
    rw [sub_add_cancel] at htri
    linarith only [htri, hinner_diff, hinner_star, hr0pos]
  · intro v
    let S := grid.filter fun q : ℤ × ℤ =>
      |(v : Space 3) 0 + (v : Space 3) 1 * ((q.1 : ℝ) / (m : ℝ)) +
        (v : Space 3) 2 * ((q.2 : ℝ) / (m : ℝ))| ≤ 8 * r0
    have hcard_eq : (Finset.univ.filter fun i : Fin N0 =>
        |U0 i (v : Space 3) 1| ≤ 1 ∧ |U0 i (v : Space 3) 2| ≤ 4 * r0).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun i => (eIdx i).1) ?_ ?_
      · intro i hi
        have hi2 := (Finset.mem_filter.mp hi).2.2
        have hqmem := (eIdx i).2
        refine Finset.mem_filter.mpr ⟨hqmem, ?_⟩
        dsimp [U0] at hi2
        rw [hUgrid (eIdx i).1 (v : Space 3)] at hi2
        have hq12 := Finset.mem_product.mp hqmem
        have ha_le := abs_div_nat_le_one hm_pos hq12.1
        have hb_le := abs_div_nat_le_one hm_pos hq12.2
        let p : Space 3 := WithLp.toLp 2 ![1, ((eIdx i).1.1 : ℝ) / (m : ℝ), ((eIdx i).1.2 : ℝ) / (m : ℝ)]
        have hp_le2 : ‖p‖ ≤ 2 := norm_vec1_le_two ha_le hb_le
        have hp_pos : 0 < ‖p‖ := by linarith only [norm_vec1_ge_one ((eIdx i).1.1 / (m : ℝ)) ((eIdx i).1.2 / (m : ℝ))]
        have hinner_eq : ⟪(v : Space 3), p⟫ =
            (v : Space 3) 0 + (v : Space 3) 1 * (((eIdx i).1.1 : ℝ) / (m : ℝ)) +
              (v : Space 3) 2 * (((eIdx i).1.2 : ℝ) / (m : ℝ)) := by
          rw [space3_inner_eq]; simp [p]
        rw [← hinner_eq]
        have hmul : |⟪(v : Space 3), p⟫| = ‖p‖ * |⟪(v : Space 3), (‖p‖)⁻¹ • p⟫| := by
          rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
          field_simp [hp_pos.ne']
        rw [hmul]
        nlinarith only [hp_le2, hi2, abs_nonneg ⟪(v : Space 3), (‖p‖)⁻¹ • p⟫]
      · intro i₁ _ i₂ _ heq; exact eIdx.injective (Subtype.ext heq)
    exact (Nat.cast_le.mpr hcard_eq).trans (regime2_grid_overlap hr0pos hr0lt hm_pos hm_le v)

lemma norm_n2_ge_one (y0 z0 θ : ℝ) :
    1 ≤ ‖cross3 (WithLp.toLp 2 ![1, y0, z0]) (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ])‖ := by
  have hsq : 1 ^ 2 ≤ ‖cross3 (WithLp.toLp 2 ![1, y0, z0]) (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ])‖ ^ 2 := by
    rw [space3_norm_sq]
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc := Real.cos_sq_add_sin_sq θ
    have h1 : (y0 * Real.sin θ - z0 * Real.cos θ) ^ 2 + (z0 * 0 - 1 * Real.sin θ) ^ 2 +
        (1 * Real.cos θ - y0 * 0) ^ 2 = (y0 * Real.sin θ - z0 * Real.cos θ) ^ 2 +
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    nlinarith only [h1, hsc, sq_nonneg (y0 * Real.sin θ - z0 * Real.cos θ)]
  exact le_of_sq_le (norm_nonneg _) hsq

lemma norm_n2_le_three {y0 z0 θ : ℝ} (hy : |y0| ≤ 2) (hz : |z0| ≤ 2) :
    ‖cross3 (WithLp.toLp 2 ![1, y0, z0]) (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ])‖ ≤ 3 := by
  have hsq : ‖cross3 (WithLp.toLp 2 ![1, y0, z0]) (WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ])‖ ^ 2 ≤ 3 ^ 2 := by
    rw [space3_norm_sq]
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsc := Real.cos_sq_add_sin_sq θ
    have hrot : (y0 * Real.sin θ - z0 * Real.cos θ) ^ 2 + (y0 * Real.cos θ + z0 * Real.sin θ) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (y0 ^ 2 + z0 ^ 2) := by ring
    rw [hsc, one_mul] at hrot
    have hy2 := sq_le_of_abs_le hy
    have hz2 := sq_le_of_abs_le hz
    have h1 : (y0 * Real.sin θ - z0 * Real.cos θ) ^ 2 + (z0 * 0 - 1 * Real.sin θ) ^ 2 +
        (1 * Real.cos θ - y0 * 0) ^ 2 = (y0 * Real.sin θ - z0 * Real.cos θ) ^ 2 +
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    nlinarith only [h1, hsc, hrot, hy2, hz2, sq_nonneg (y0 * Real.cos θ + z0 * Real.sin θ)]
  exact le_of_sq_le (by norm_num) hsq

lemma regime3_point_cover {s0 r0 θ θstar σ σu ρ2 ystar zstar : ℝ} {k1 k2 : ℤ}
    (Ustar U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hr0pos : 0 < r0) (hr0s0 : r0 ≤ s0) (hs0lt : 1536 * s0 < 1)
    (h0ge : (1 / 2 : ℝ) ≤ |(Ustar.symm e0Std) 0|)
    (hystar_eq : ystar = (Ustar.symm e0Std) 1 / (Ustar.symm e0Std) 0)
    (hzstar_eq : zstar = (Ustar.symm e0Std) 2 / (Ustar.symm e0Std) 0)
    (horth : (Ustar.symm e2Std) 0 + (Ustar.symm e2Std) 1 * ystar + (Ustar.symm e2Std) 2 * zstar = 0)
    (hρ2_ge : (1 / 2 : ℝ) ≤ ρ2) (hσu_abs : |σu| = 1) (hσ_abs : |σ| = 1)
    (hcos_star : Real.cos θstar = σu * (-(Ustar.symm e2Std) 2 / ρ2))
    (hsin_star : Real.sin θstar = σu * ((Ustar.symm e2Std) 1 / ρ2))
    (hcos_err : |Real.cos θ - σ * Real.cos θstar| ≤ r0 / s0)
    (hsin_err : |Real.sin θ - σ * Real.sin θstar| ≤ r0 / s0)
    (hk1_diff : |Real.cos θ * ystar + Real.sin θ * zstar - (k1 : ℝ) * s0| ≤ s0)
    (hk2_diff : |-Real.sin θ * ystar + Real.cos θ * zstar - (k2 : ℝ) * r0| ≤ r0)
    (hy0_le2 : |Real.cos θ * ((k1 : ℝ) * s0) - Real.sin θ * ((k2 : ℝ) * r0)| ≤ 2)
    (hz0_le2 : |Real.sin θ * ((k1 : ℝ) * s0) + Real.cos θ * ((k2 : ℝ) * r0)| ≤ 2)
    (hU_spec :
      let y0 := Real.cos θ * ((k1 : ℝ) * s0) - Real.sin θ * ((k2 : ℝ) * r0)
      let z0 := Real.sin θ * ((k1 : ℝ) * s0) + Real.cos θ * ((k2 : ℝ) * r0)
      let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
      let d1 : Space 3 := WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ]
      let n2 : Space 3 := cross3 p0 d1
      ∀ v : Space 3, U v 0 = ⟪v, (‖p0‖)⁻¹ • p0⟫ ∧ U v 2 = ⟪v, (‖n2‖)⁻¹ • n2⟫)
    (v : Direction 3) (hv1 : |Ustar (v : Space 3) 1| ≤ s0) (hv2 : |Ustar (v : Space 3) 2| ≤ r0) :
    |U (v : Space 3) 1| ≤ 128 * s0 ∧ |U (v : Space 3) 2| ≤ 128 * r0 := by
  have hs0pos : 0 < s0 := lt_of_lt_of_le hr0pos hr0s0
  have hρ2_pos : 0 < ρ2 := by linarith only [hρ2_ge]
  let e0s : Space 3 := Ustar.symm e0Std
  let e2s : Space 3 := Ustar.symm e2Std
  have he0s_norm : ‖e0s‖ = 1 := by dsimp [e0s]; rw [Ustar.symm.norm_map, norm_e0Std]
  have he0s0_ne : e0s 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at h0ge; linarith only [h0ge]
  have hv_norm : ‖(v : Space 3)‖ = 1 := dir_norm v
  have hcross_star : ‖cross3 (v : Space 3) e0s‖ ^ 2 ≤ 2 * s0 ^ 2 := by
    rw [frame_norm_cross_e0 Ustar (v : Space 3)]
    have h1 := sq_le_of_abs_le hv1
    have h2 := sq_le_of_abs_le (hv2.trans hr0s0)
    linarith only [h1, h2]
  obtain ⟨τ, hτ, hτ_sq⟩ := exists_sign_norm_sub_le_cross hv_norm he0s_norm
  have hτ_dist : ‖τ • (v : Space 3) - e0s‖ ≤ 2 * s0 :=
    le_of_sq_le (by linarith only [hs0pos]) (by linarith only [hτ_sq, hcross_star])
  have hτ_abs : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have h0diff : |τ * (v : Space 3) 0 - e0s 0| ≤ 2 * s0 := by
    have hsq : (τ * (v : Space 3) 0 - e0s 0) ^ 2 ≤ ‖τ • (v : Space 3) - e0s‖ ^ 2 := by
      rw [space3_norm_sq]
      have h0 : (τ • (v : Space 3) - e0s) 0 = τ * (v : Space 3) 0 - e0s 0 := by simp
      rw [h0]; nlinarith only [sq_nonneg ((τ • (v : Space 3) - e0s) 1), sq_nonneg ((τ • (v : Space 3) - e0s) 2)]
    exact (abs_le_of_sq_le (norm_nonneg _) hsq).trans hτ_dist
  have hv0_ge : (1 / 3 : ℝ) ≤ |(v : Space 3) 0| := by
    have htv0 : |τ * (v : Space 3) 0| = |(v : Space 3) 0| := by rw [abs_mul, hτ_abs, one_mul]
    have htri : |e0s 0| - |(v : Space 3) 0| ≤ |τ * (v : Space 3) 0 - e0s 0| := by
      rw [← htv0, abs_sub_comm]; exact abs_sub_abs_le_abs_sub (e0s 0) (τ * (v : Space 3) 0)
    linarith only [htri, h0diff, h0ge, hs0lt]
  have hv0_ne : (v : Space 3) 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hv0_ge; linarith only [hv0_ge]
  let y : ℝ := (v : Space 3) 1 / (v : Space 3) 0
  let z : ℝ := (v : Space 3) 2 / (v : Space 3) 0
  let p : Space 3 := WithLp.toLp 2 ![1, y, z]
  let pstar : Space 3 := WithLp.toLp 2 ![1, ystar, zstar]
  have hp_eq : p = ((v : Space 3) 0)⁻¹ • (v : Space 3) := by
    ext j; fin_cases j <;> simp [p, y, z, div_eq_inv_mul, inv_mul_cancel₀ hv0_ne]
  have hpstar_eq : pstar = (e0s 0)⁻¹ • e0s := by
    ext j; fin_cases j <;> simp [pstar, hystar_eq, hzstar_eq, e0s, div_eq_inv_mul, inv_mul_cancel₀ he0s0_ne]
  have hp_norm : ‖p‖ = (|(v : Space 3) 0|)⁻¹ := by
    rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_inv, hv_norm, mul_one]
  have hp_ge1 : 1 ≤ ‖p‖ := norm_vec1_ge_one y z
  have hv0_inv : (|(v : Space 3) 0|)⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ (by linarith only [hv0_ge] : (0 : ℝ) < |(v : Space 3) 0|) (by norm_num : (0 : ℝ) < 3)]
    linarith only [hv0_ge]
  have hp_sub_pstar : ‖p - pstar‖ ≤ 18 * s0 := by
    have htv_eq : p = (τ * (v : Space 3) 0)⁻¹ • (τ • (v : Space 3)) := by
      rw [smul_smul, mul_inv, mul_comm τ⁻¹, mul_assoc]
      have hτinv : τ⁻¹ * τ = 1 := inv_mul_cancel₀ (by rcases hτ with rfl | rfl <;> norm_num)
      rw [hτinv, mul_one]; exact hp_eq
    have hdecomp : p - pstar =
        (τ * (v : Space 3) 0)⁻¹ • (τ • (v : Space 3) - e0s) +
        ((τ * (v : Space 3) 0)⁻¹ - (e0s 0)⁻¹) • e0s := by
      rw [htv_eq, hpstar_eq, smul_sub, sub_smul]; abel
    rw [hdecomp]
    have htv0_abs : |τ * (v : Space 3) 0| = |(v : Space 3) 0| := by rw [abs_mul, hτ_abs, one_mul]
    have h1 : ‖(τ * (v : Space 3) 0)⁻¹ • (τ • (v : Space 3) - e0s)‖ ≤ 6 * s0 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, htv0_abs]
      nlinarith only [hv0_inv, hτ_dist, norm_nonneg (τ • (v : Space 3) - e0s)]
    have h2 : ‖((τ * (v : Space 3) 0)⁻¹ - (e0s 0)⁻¹) • e0s‖ ≤ 12 * s0 := by
      rw [norm_smul, Real.norm_eq_abs, he0s_norm, mul_one]
      have hdiff : (τ * (v : Space 3) 0)⁻¹ - (e0s 0)⁻¹ =
          (e0s 0 - τ * (v : Space 3) 0) / (τ * (v : Space 3) 0 * e0s 0) := by
        have hτ_ne : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
        field_simp [hτ_ne, hv0_ne, he0s0_ne]
      rw [hdiff, abs_div, abs_mul, htv0_abs, abs_sub_comm]
      have hden : (1 / 6 : ℝ) ≤ |(v : Space 3) 0| * |e0s 0| := by nlinarith only [hv0_ge, h0ge]
      rw [div_le_iff₀ (by linarith only [hden] : (0 : ℝ) < |(v : Space 3) 0| * |e0s 0|)]
      nlinarith only [h0diff, hden, hs0pos]
    linarith only [h1, h2, norm_add_le ((τ * (v : Space 3) 0)⁻¹ • (τ • (v : Space 3) - e0s))
      (((τ * (v : Space 3) 0)⁻¹ - (e0s 0)⁻¹) • e0s)]
  have hy_diff : |y - ystar| ≤ 18 * s0 := by
    have hsq : (y - ystar) ^ 2 ≤ ‖p - pstar‖ ^ 2 := by
      rw [space3_norm_sq]
      have h1 : (p - pstar) 1 = y - ystar := by simp [p, pstar]
      rw [h1]; nlinarith only [sq_nonneg ((p - pstar) 0), sq_nonneg ((p - pstar) 2)]
    exact (abs_le_of_sq_le (norm_nonneg _) hsq).trans hp_sub_pstar
  have hz_diff : |z - zstar| ≤ 18 * s0 := by
    have hsq : (z - zstar) ^ 2 ≤ ‖p - pstar‖ ^ 2 := by
      rw [space3_norm_sq]
      have h2 : (p - pstar) 2 = z - zstar := by simp [p, pstar]
      rw [h2]; nlinarith only [sq_nonneg ((p - pstar) 0), sq_nonneg ((p - pstar) 1)]
    exact (abs_le_of_sq_le (norm_nonneg _) hsq).trans hp_sub_pstar
  let cθ := Real.cos θ
  let sθ := Real.sin θ
  have hcs_sq : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  let y0 := cθ * ((k1 : ℝ) * s0) - sθ * ((k2 : ℝ) * r0)
  let z0 := sθ * ((k1 : ℝ) * s0) + cθ * ((k2 : ℝ) * r0)
  let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
  let d1 : Space 3 := WithLp.toLp 2 ![0, cθ, sθ]
  let n2 : Space 3 := cross3 p0 d1
  have hp0_ge1 : 1 ≤ ‖p0‖ := norm_vec1_ge_one y0 z0
  have hn2_ge1 : 1 ≤ ‖n2‖ := norm_n2_ge_one y0 z0 θ
  have hU_v := hU_spec (v : Space 3)
  have hv_eq : (v : Space 3) = (v : Space 3) 0 • p := by
    rw [hp_eq, smul_smul, mul_inv_cancel₀ hv0_ne, one_smul]
  constructor
  · have h1_le_cross : |U (v : Space 3) 1| ≤ ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ := by
      have hnorm_v : ‖(v : Space 3)‖ ^ 2 = (U (v : Space 3) 0) ^ 2 + (U (v : Space 3) 1) ^ 2 + (U (v : Space 3) 2) ^ 2 := by
        rw [← U.norm_map, space3_norm_sq]
      have he0_n : ‖(‖p0‖)⁻¹ • p0‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith only [hp0_ge1])),
          inv_mul_cancel₀ (by linarith only [hp0_ge1])]
      have hsq : (U (v : Space 3) 1) ^ 2 ≤ ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ ^ 2 := by
        rw [norm_cross3_sq, he0_n, ← hU_v.1, hnorm_v]; nlinarith only [sq_nonneg (U (v : Space 3) 2)]
      exact abs_le_of_sq_le (norm_nonneg _) hsq
    have hcross_eq : ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ = ‖cross3 p p0‖ / (‖p‖ * ‖p0‖) := by
      conv_lhs => rw [hv_eq]
      rw [cross3_smul_left, cross3_smul_right, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr (by linarith only [hp0_ge1] : 0 < ‖p0‖)), hp_norm]
      have hv0_pos : 0 < |(v : Space 3) 0| := by linarith only [hv0_ge]
      field_simp [hv0_pos.ne', (by linarith only [hp0_ge1] : ‖p0‖ ≠ 0)]
    have hcross_p_p0 : ‖cross3 p p0‖ ≤ 3 * ‖p - p0‖ := by
      have hsq : ‖cross3 p p0‖ ^ 2 ≤ (3 * ‖p - p0‖) ^ 2 := by
        rw [mul_pow, space3_norm_sq, space3_norm_sq]
        simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, p, p0,
          PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hdet : y * z0 - z * y0 = (y - y0) * z0 - (z - z0) * y0 := by ring
        rw [hdet]
        have h1 : ((y - y0) * z0 - (z - z0) * y0) ^ 2 ≤ 2 * (((y - y0) * z0) ^ 2 + ((z - z0) * y0) ^ 2) := by
          nlinarith only [sq_nonneg ((y - y0) * z0 + (z - z0) * y0)]
        have hy02 := sq_le_of_abs_le hy0_le2
        have hz02 := sq_le_of_abs_le hz0_le2
        have h2 : ((y - y0) * z0) ^ 2 ≤ 4 * (y - y0) ^ 2 := by rw [mul_pow]; nlinarith only [hz02, sq_nonneg (y - y0)]
        have h3 : ((z - z0) * y0) ^ 2 ≤ 4 * (z - z0) ^ 2 := by rw [mul_pow]; nlinarith only [hy02, sq_nonneg (z - z0)]
        nlinarith only [h1, h2, h3]
      exact le_of_sq_le (by positivity) hsq
    have hpstar_p0 : ‖pstar - p0‖ ≤ 2 * s0 := by
      have hsq : ‖pstar - p0‖ ^ 2 ≤ (2 * s0) ^ 2 := by
        rw [space3_norm_sq]
        have h0 : (pstar - p0) 0 = 0 := by simp [pstar, p0]
        have h1 : (pstar - p0) 1 = ystar - y0 := by simp [pstar, p0]
        have h2 : (pstar - p0) 2 = zstar - z0 := by simp [pstar, p0]
        rw [h0, h1, h2]
        have heq : (ystar - y0) ^ 2 + (zstar - z0) ^ 2 =
            (cθ * ystar + sθ * zstar - (k1 : ℝ) * s0) ^ 2 +
            (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) ^ 2 := by
          have hy1 : ystar - y0 = cθ * (cθ * ystar + sθ * zstar - (k1 : ℝ) * s0) -
              sθ * (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) := by
            dsimp [y0]; calc ystar - _ = (cθ ^ 2 + sθ ^ 2) * ystar - _ := by rw [hcs_sq, one_mul]
              _ = _ := by ring
          have hz1 : zstar - z0 = sθ * (cθ * ystar + sθ * zstar - (k1 : ℝ) * s0) +
              cθ * (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) := by
            dsimp [z0]; calc zstar - _ = (cθ ^ 2 + sθ ^ 2) * zstar - _ := by rw [hcs_sq, one_mul]
              _ = _ := by ring
          rw [hy1, hz1]
          calc _ = (cθ ^ 2 + sθ ^ 2) * ((cθ * ystar + sθ * zstar - (k1 : ℝ) * s0) ^ 2 +
                (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) ^ 2) := by ring
            _ = _ := by rw [hcs_sq, one_mul]
        have ha := sq_le_of_abs_le hk1_diff
        have hb := sq_le_of_abs_le (hk2_diff.trans hr0s0)
        nlinarith only [heq, ha, hb]
      exact le_of_sq_le (by linarith only [hs0pos]) hsq
    have hp_p0 : ‖p - p0‖ ≤ 20 * s0 := by
      linarith only [hp_sub_pstar, hpstar_p0, norm_sub_le_norm_sub_add_norm_sub p pstar p0]
    have hdiv_le : ‖cross3 p p0‖ / (‖p‖ * ‖p0‖) ≤ ‖cross3 p p0‖ :=
      div_le_self (norm_nonneg _) (by nlinarith only [hp_ge1, hp0_ge1])
    linarith only [h1_le_cross, hcross_eq, hdiv_le, hcross_p_p0, hp_p0, hs0pos]
  · rw [hU_v.2]
    have hinner_v : |⟪(v : Space 3), (‖n2‖)⁻¹ • n2⟫| = |⟪p, n2⟫| / (‖p‖ * ‖n2‖) := by
      conv_lhs => rw [hv_eq]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr (by linarith only [hn2_ge1] : 0 < ‖n2‖)), hp_norm]
      have hv0_pos : 0 < |(v : Space 3) 0| := by linarith only [hv0_ge]
      field_simp [hv0_pos.ne', (by linarith only [hn2_ge1] : ‖n2‖ ≠ 0)]
    rw [hinner_v]
    have hdiv_le : |⟪p, n2⟫| / (‖p‖ * ‖n2‖) ≤ |⟪p, n2⟫| :=
      div_le_self (abs_nonneg _) (by nlinarith only [hp_ge1, hn2_ge1])
    have hpn2_eq : ⟪p, n2⟫ = (z - z0) * cθ - (y - y0) * sθ := by
      rw [space3_inner_eq]
      simp only [p, n2, cross3_apply_0, cross3_apply_1, cross3_apply_2, p0, d1,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hzz0 : (zstar - z0) * cθ - (ystar - y0) * sθ = -sθ * ystar + cθ * zstar - (k2 : ℝ) * r0 := by
      dsimp [y0, z0]
      calc (zstar - (sθ * ((k1 : ℝ) * s0) + cθ * ((k2 : ℝ) * r0))) * cθ -
            (ystar - (cθ * ((k1 : ℝ) * s0) - sθ * ((k2 : ℝ) * r0))) * sθ
          = -sθ * ystar + cθ * zstar - (cθ ^ 2 + sθ ^ 2) * ((k2 : ℝ) * r0) := by ring
        _ = -sθ * ystar + cθ * zstar - (k2 : ℝ) * r0 := by rw [hcs_sq, one_mul]
    have hsplit : (z - z0) * cθ - (y - y0) * sθ =
        (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) +
        σ * ((z - zstar) * Real.cos θstar - (y - ystar) * Real.sin θstar) +
        (z - zstar) * (cθ - σ * Real.cos θstar) -
        (y - ystar) * (sθ - σ * Real.sin θstar) := by linarith only [hzz0]
    have hterm2 : |(z - zstar) * Real.cos θstar - (y - ystar) * Real.sin θstar| ≤ 6 * r0 := by
      rw [hcos_star, hsin_star]
      have hpe2 : ⟪p, e2s⟫ = e2s 0 + e2s 1 * y + e2s 2 * z := by rw [space3_inner_eq]; simp [p]; ring
      have heq : (z - zstar) * (σu * (-e2s 2 / ρ2)) - (y - ystar) * (σu * (e2s 1 / ρ2)) =
          -(σu / ρ2) * ⟪p, e2s⟫ := by
        rw [hpe2]
        have h0 : e2s 0 = -(e2s 1 * ystar + e2s 2 * zstar) := by linarith only [horth]
        rw [h0]; field_simp [hρ2_pos.ne']; ring
      rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos hρ2_pos, hσu_abs]
      have hpe2_le : |⟪p, e2s⟫| ≤ 3 * r0 := by
        rw [hp_eq, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_inv, frame_inner_e2 Ustar (v : Space 3)]
        nlinarith only [hv0_inv, hv2, abs_nonneg (Ustar (v : Space 3) 2)]
      have h1ρ2 : 1 / ρ2 ≤ 2 := by rw [div_le_iff₀ hρ2_pos]; linarith only [hρ2_ge]
      nlinarith only [h1ρ2, hpe2_le, abs_nonneg ⟪p, e2s⟫]
    have hterm3 : |(z - zstar) * (cθ - σ * Real.cos θstar)| ≤ 18 * r0 := by
      rw [abs_mul]
      have h1 := mul_le_mul hz_diff hcos_err (abs_nonneg _) (by positivity)
      have h2 : (18 * s0) * (r0 / s0) = 18 * r0 := by field_simp [hs0pos.ne']
      linarith only [h1, h2]
    have hterm4 : |(y - ystar) * (sθ - σ * Real.sin θstar)| ≤ 18 * r0 := by
      rw [abs_mul]
      have h1 := mul_le_mul hy_diff hsin_err (abs_nonneg _) (by positivity)
      have h2 : (18 * s0) * (r0 / s0) = 18 * r0 := by field_simp [hs0pos.ne']
      linarith only [h1, h2]
    have hpn2_le : |⟪p, n2⟫| ≤ 43 * r0 := by
      rw [hpn2_eq, hsplit]
      have h1 := abs_sub ((-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) +
        σ * ((z - zstar) * Real.cos θstar - (y - ystar) * Real.sin θstar) +
        (z - zstar) * (cθ - σ * Real.cos θstar)) ((y - ystar) * (sθ - σ * Real.sin θstar))
      have h2 := abs_add_le ((-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0) +
        σ * ((z - zstar) * Real.cos θstar - (y - ystar) * Real.sin θstar))
        ((z - zstar) * (cθ - σ * Real.cos θstar))
      have h3 := abs_add_le (-sθ * ystar + cθ * zstar - (k2 : ℝ) * r0)
        (σ * ((z - zstar) * Real.cos θstar - (y - ystar) * Real.sin θstar))
      rw [abs_mul, hσ_abs, one_mul] at h3
      linarith only [h1, h2, h3, hk2_diff, hterm2, hterm3, hterm4]
    linarith only [hdiv_le, hpn2_le, hr0pos]

open Classical in
lemma regime3_angle_overlap {s0 r0 θ : ℝ} (hr0pos : 0 < r0) (hr0s0 : r0 ≤ s0) (hs0lt : 1536 * s0 < 1)
    (I1 I2 : Finset ℤ)
    (Ugrid : ℤ × ℤ → Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hUgrid : ∀ q : ℤ × ℤ,
      let y0 := Real.cos θ * ((q.1 : ℝ) * s0) - Real.sin θ * ((q.2 : ℝ) * r0)
      let z0 := Real.sin θ * ((q.1 : ℝ) * s0) + Real.cos θ * ((q.2 : ℝ) * r0)
      let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
      let d1 : Space 3 := WithLp.toLp 2 ![0, Real.cos θ, Real.sin θ]
      let n2 : Space 3 := cross3 p0 d1
      ∀ v : Space 3, Ugrid q v 0 = ⟪v, (‖p0‖)⁻¹ • p0⟫ ∧ Ugrid q v 2 = ⟪v, (‖n2‖)⁻¹ • n2⟫)
    (v : Direction 3) :
    ((I1 ×ˢ I2).filter fun q : ℤ × ℤ =>
      |Real.cos θ * ((q.1 : ℝ) * s0) - Real.sin θ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
      |Real.sin θ * ((q.1 : ℝ) * s0) + Real.cos θ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
      |Ugrid q (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid q (v : Space 3) 2| ≤ 128 * r0).card ≤
    9217 * 4609 := by
  have hs0pos : 0 < s0 := lt_of_lt_of_le hr0pos hr0s0
  have hv_norm : ‖(v : Space 3)‖ = 1 := dir_norm v
  let cθ := Real.cos θ
  let sθ := Real.sin θ
  have hcs_sq : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  by_cases hv0 : |(v : Space 3) 0| < 1 / 6
  · have hemp : ((I1 ×ˢ I2).filter fun q : ℤ × ℤ =>
        |cθ * ((q.1 : ℝ) * s0) - sθ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
        |sθ * ((q.1 : ℝ) * s0) + cθ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
        |Ugrid q (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid q (v : Space 3) 2| ≤ 128 * r0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨hy0, hz0, hu1, hu2⟩
      let y0 := cθ * ((q.1 : ℝ) * s0) - sθ * ((q.2 : ℝ) * r0)
      let z0 := sθ * ((q.1 : ℝ) * s0) + cθ * ((q.2 : ℝ) * r0)
      let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
      have hp0_le3 : ‖p0‖ ≤ 3 := norm_vec1_le_three hy0 hz0
      have hp0_pos : 0 < ‖p0‖ := by linarith only [norm_vec1_ge_one y0 z0]
      let e0 : Space 3 := (‖p0‖)⁻¹ • p0
      have he0_norm : ‖e0‖ = 1 := by
        dsimp [e0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0_pos), inv_mul_cancel₀ hp0_pos.ne']
      have he0_0 : (1 / 3 : ℝ) ≤ e0 0 := by
        have h0 : e0 0 = (‖p0‖)⁻¹ := by simp [e0, p0]
        rw [h0, le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 3) hp0_pos]; linarith only [hp0_le3]
      have hcross_sq : ‖cross3 (v : Space 3) e0‖ ^ 2 ≤ 2 * (128 * s0) ^ 2 := by
        have h0 := (hUgrid q (v : Space 3)).1
        have hnorm_v : ‖(v : Space 3)‖ ^ 2 = (Ugrid q (v : Space 3) 0) ^ 2 +
            (Ugrid q (v : Space 3) 1) ^ 2 + (Ugrid q (v : Space 3) 2) ^ 2 := by
          rw [← (Ugrid q).norm_map, space3_norm_sq]
        rw [norm_cross3_sq, he0_norm, ← h0, hnorm_v]
        have h1 := sq_le_of_abs_le hu1
        have h2 := sq_le_of_abs_le (hu2.trans (show 128 * r0 ≤ 128 * s0 by linarith only [hr0s0]))
        linarith only [h1, h2]
      obtain ⟨τ, hτ, hτ_sq⟩ := exists_sign_norm_sub_le_cross hv_norm he0_norm
      have hτ_dist : ‖τ • (v : Space 3) - e0‖ < 1 / 6 := by
        have hsq : ‖τ • (v : Space 3) - e0‖ ^ 2 < (1 / 6 : ℝ) ^ 2 := by
          have hs_small : 2 * (128 * s0) < 1 / 6 := by linarith only [hs0lt]
          nlinarith only [hτ_sq, hcross_sq, hs_small, hs0pos]
        nlinarith only [hsq, norm_nonneg (τ • (v : Space 3) - e0)]
      have h0diff : |τ * (v : Space 3) 0 - e0 0| < 1 / 6 := by
        have hsq : (τ * (v : Space 3) 0 - e0 0) ^ 2 ≤ ‖τ • (v : Space 3) - e0‖ ^ 2 := by
          rw [space3_norm_sq]
          have h0 : (τ • (v : Space 3) - e0) 0 = τ * (v : Space 3) 0 - e0 0 := by simp
          rw [h0]; nlinarith only [sq_nonneg ((τ • (v : Space 3) - e0) 1), sq_nonneg ((τ • (v : Space 3) - e0) 2)]
        exact lt_of_le_of_lt (abs_le_of_sq_le (norm_nonneg _) hsq) hτ_dist
      have hτ_abs : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
      have htv0 : |τ * (v : Space 3) 0| = |(v : Space 3) 0| := by rw [abs_mul, hτ_abs, one_mul]
      have htri : |e0 0| - |(v : Space 3) 0| ≤ |τ * (v : Space 3) 0 - e0 0| := by
        rw [← htv0, abs_sub_comm]; exact abs_sub_abs_le_abs_sub (e0 0) (τ * (v : Space 3) 0)
      have he0_abs : |e0 0| = e0 0 := abs_of_nonneg (by linarith only [he0_0])
      linarith only [htri, he0_abs, he0_0, hv0, h0diff]
    rw [hemp, Finset.card_empty]; omega
  · push Not at hv0
    have hv0_ne : (v : Space 3) 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at hv0; linarith only [hv0]
    let y : ℝ := (v : Space 3) 1 / (v : Space 3) 0
    let z : ℝ := (v : Space 3) 2 / (v : Space 3) 0
    let p : Space 3 := WithLp.toLp 2 ![1, y, z]
    have hp_eq : p = ((v : Space 3) 0)⁻¹ • (v : Space 3) := by
      ext j; fin_cases j <;> simp [p, y, z, div_eq_inv_mul, inv_mul_cancel₀ hv0_ne]
    have hp_norm : ‖p‖ = (|(v : Space 3) 0|)⁻¹ := by
      rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_inv, hv_norm, mul_one]
    have hp_le6 : ‖p‖ ≤ 6 := by
      rw [hp_norm, inv_le_comm₀ (by linarith only [hv0] : (0 : ℝ) < |(v : Space 3) 0|) (by norm_num : (0 : ℝ) < 6)]
      linarith only [hv0]
    let a1 : ℝ := (cθ * y + sθ * z) / s0
    let a2 : ℝ := (-sθ * y + cθ * z) / r0
    have hsub : ((I1 ×ˢ I2).filter fun q : ℤ × ℤ =>
        |cθ * ((q.1 : ℝ) * s0) - sθ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
        |sθ * ((q.1 : ℝ) * s0) + cθ * ((q.2 : ℝ) * r0)| ≤ 2 ∧
        |Ugrid q (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid q (v : Space 3) 2| ≤ 128 * r0) ⊆
        (I1.filter fun k1 : ℤ => |(k1 : ℝ) - a1| ≤ 4608) ×ˢ
        (I2.filter fun k2 : ℤ => |(k2 : ℝ) - a2| ≤ 2304) := by
      intro q hq
      have hqmem := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      rcases (Finset.mem_filter.mp hq).2 with ⟨hy0, hz0, hu1, hu2⟩
      let y0 := cθ * ((q.1 : ℝ) * s0) - sθ * ((q.2 : ℝ) * r0)
      let z0 := sθ * ((q.1 : ℝ) * s0) + cθ * ((q.2 : ℝ) * r0)
      let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
      let d1 : Space 3 := WithLp.toLp 2 ![0, cθ, sθ]
      let n2 : Space 3 := cross3 p0 d1
      have hp0_le3 : ‖p0‖ ≤ 3 := norm_vec1_le_three hy0 hz0
      have hp0_pos : 0 < ‖p0‖ := by linarith only [norm_vec1_ge_one y0 z0]
      have hn2_le3 : ‖n2‖ ≤ 3 := norm_n2_le_three hy0 hz0
      have hn2_pos : 0 < ‖n2‖ := by linarith only [norm_n2_ge_one y0 z0 θ]
      have hv_eq : (v : Space 3) = (v : Space 3) 0 • p := by
        rw [hp_eq, smul_smul, mul_inv_cancel₀ hv0_ne, one_smul]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hqmem.1, ?_⟩, Finset.mem_filter.mpr ⟨hqmem.2, ?_⟩⟩
      · have hcross_e0 : ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ ≤ 2 * (128 * s0) := by
          have h0 := (hUgrid q (v : Space 3)).1
          have he0_n : ‖(‖p0‖)⁻¹ • p0‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0_pos), inv_mul_cancel₀ hp0_pos.ne']
          have hnorm_v : ‖(v : Space 3)‖ ^ 2 = (Ugrid q (v : Space 3) 0) ^ 2 +
              (Ugrid q (v : Space 3) 1) ^ 2 + (Ugrid q (v : Space 3) 2) ^ 2 := by
            rw [← (Ugrid q).norm_map, space3_norm_sq]
          have hsq : ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ ^ 2 ≤ (2 * (128 * s0)) ^ 2 := by
            rw [norm_cross3_sq, he0_n, ← h0, hnorm_v]
            have h1 := sq_le_of_abs_le hu1
            have h2 := sq_le_of_abs_le (hu2.trans (show 128 * r0 ≤ 128 * s0 by linarith only [hr0s0]))
            nlinarith only [h1, h2]
          exact le_of_sq_le (by linarith only [hs0pos]) hsq
        have hcross_p_p0 : ‖cross3 p p0‖ ≤ 4608 * s0 := by
          have heq : ‖cross3 p p0‖ = ‖p‖ * ‖p0‖ * ‖cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0)‖ := by
            conv_rhs => rw [hv_eq]
            rw [cross3_smul_left, cross3_smul_right, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (inv_pos.mpr hp0_pos), hp_norm]
            have hv0_pos : 0 < |(v : Space 3) 0| := by linarith only [hv0]
            field_simp [hv0_pos.ne', hp0_pos.ne']
          rw [heq]
          have hmul : ‖p‖ * ‖p0‖ ≤ 18 := by nlinarith only [hp_le6, hp0_le3, norm_nonneg p, norm_nonneg p0]
          nlinarith only [hmul, hcross_e0, norm_nonneg (cross3 (v : Space 3) ((‖p0‖)⁻¹ • p0))]
        have hrot_le : |(q.1 : ℝ) * s0 - (cθ * y + sθ * z)| ≤ ‖cross3 p p0‖ := by
          have h1 : (q.1 : ℝ) * s0 - (cθ * y + sθ * z) = cθ * (y0 - y) + sθ * (z0 - z) := by
            dsimp [y0, z0]
            calc (q.1 : ℝ) * s0 - (cθ * y + sθ * z)
                = (cθ ^ 2 + sθ ^ 2) * ((q.1 : ℝ) * s0) - (cθ * y + sθ * z) := by rw [hcs_sq, one_mul]
              _ = _ := by ring
          have hsq : ((q.1 : ℝ) * s0 - (cθ * y + sθ * z)) ^ 2 ≤ ‖cross3 p p0‖ ^ 2 := by
            rw [h1, space3_norm_sq]
            simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, p, p0,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
            have hcs : (cθ * (y0 - y) + sθ * (z0 - z)) ^ 2 ≤
                (cθ ^ 2 + sθ ^ 2) * ((y0 - y) ^ 2 + (z0 - z) ^ 2) := by
              nlinarith only [sq_nonneg (sθ * (y0 - y) - cθ * (z0 - z))]
            rw [hcs_sq, one_mul] at hcs
            nlinarith only [hcs, sq_nonneg (y * z0 - z * y0)]
          exact abs_le_of_sq_le (norm_nonneg _) hsq
        have heq : (q.1 : ℝ) - a1 = ((q.1 : ℝ) * s0 - (cθ * y + sθ * z)) / s0 := by
          dsimp [a1]; field_simp [hs0pos.ne']
        rw [heq, abs_div, abs_of_pos hs0pos, div_le_iff₀ hs0pos]
        linarith only [hrot_le, hcross_p_p0]
      · have hpn2 : |⟪p, n2⟫| ≤ 2304 * r0 := by
          have h2 : Ugrid q (v : Space 3) 2 = ⟪(v : Space 3), (‖n2‖)⁻¹ • n2⟫ := (hUgrid q (v : Space 3)).2
          have hinner_v : |Ugrid q (v : Space 3) 2| = |⟪p, n2⟫| / (‖p‖ * ‖n2‖) := by
            rw [h2, hv_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul,
              abs_of_pos (inv_pos.mpr hn2_pos), hp_norm]
            have hv0_pos : 0 < |(v : Space 3) 0| := by linarith only [hv0]
            field_simp [hv0_pos.ne', hn2_pos.ne']
          have heq : |⟪p, n2⟫| = ‖p‖ * ‖n2‖ * |Ugrid q (v : Space 3) 2| := by
            rw [hinner_v]
            have hp_ne : ‖p‖ ≠ 0 := by linarith only [norm_vec1_ge_one y z]
            field_simp [hp_ne, hn2_pos.ne']
          rw [heq]
          have hmul : ‖p‖ * ‖n2‖ ≤ 18 := by nlinarith only [hp_le6, hn2_le3, norm_nonneg p, norm_nonneg n2]
          nlinarith only [hmul, hu2, abs_nonneg (Ugrid q (v : Space 3) 2)]
        have hpn2_eq : ⟪p, n2⟫ = (-sθ * y + cθ * z) - (q.2 : ℝ) * r0 := by
          rw [space3_inner_eq]
          simp only [p, n2, cross3_apply_0, cross3_apply_1, cross3_apply_2, p0, d1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          dsimp [y0, z0]
          calc 1 * ((cθ * (↑q.1 * s0) - sθ * (↑q.2 * r0)) * sθ - (sθ * (↑q.1 * s0) + cθ * (↑q.2 * r0)) * cθ) +
                y * ((sθ * (↑q.1 * s0) + cθ * (↑q.2 * r0)) * 0 - 1 * sθ) +
                z * (1 * cθ - (cθ * (↑q.1 * s0) - sθ * (↑q.2 * r0)) * 0)
              = -sθ * y + cθ * z - (cθ ^ 2 + sθ ^ 2) * (↑q.2 * r0) := by ring
            _ = -sθ * y + cθ * z - ↑q.2 * r0 := by rw [hcs_sq, one_mul]
        have heq : (q.2 : ℝ) - a2 = -⟪p, n2⟫ / r0 := by
          rw [hpn2_eq]; dsimp [a2]; field_simp [hr0pos.ne']; ring
        rw [heq, abs_div, abs_neg, abs_of_pos hr0pos, div_le_iff₀ hr0pos]
        exact hpn2
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    have h1 := card_int_abs_sub_le a1 4608 I1
    have h2 := card_int_abs_sub_le a2 2304 I2
    have hc1 : Nat.ceil (4608 : ℝ) = 4608 := by norm_num
    have hc2 : Nat.ceil (2304 : ℝ) = 2304 := by norm_num
    rw [hc1] at h1; rw [hc2] at h2
    exact Nat.mul_le_mul h1 h2

open Classical in
lemma regime3_face0_net {s0 r0 : ℝ} (hr0pos : 0 < r0) (hr0s0 : r0 ≤ s0) (hs0lt : 1536 * s0 < 1) :
    ∃ (N0 : ℕ) (U0 : Fin N0 → Space 3 ≃ₗᵢ[ℝ] Space 3),
      (∀ (Ustar : Space 3 ≃ₗᵢ[ℝ] Space 3),
        |(Ustar.symm e0Std) 1| ≤ |(Ustar.symm e0Std) 0| →
        |(Ustar.symm e0Std) 2| ≤ |(Ustar.symm e0Std) 0| →
        (1 / 2 : ℝ) ≤ |(Ustar.symm e0Std) 0| →
        ∃ i : Fin N0, ∀ v : Direction 3,
          |Ustar (v : Space 3) 1| ≤ s0 → |Ustar (v : Space 3) 2| ≤ r0 →
          |U0 i (v : Space 3) 1| ≤ 128 * s0 ∧ |U0 i (v : Space 3) 2| ≤ 128 * r0) ∧
      (∀ v : Direction 3,
        ((Finset.univ.filter fun i : Fin N0 =>
          |U0 i (v : Space 3) 1| ≤ 128 * s0 ∧ |U0 i (v : Space 3) 2| ≤ 128 * r0).card : ℝ) ≤
        220000000 * (s0 / r0)) := by
  have hs0pos : 0 < s0 := lt_of_lt_of_le hr0pos hr0s0
  let Mθ : ℕ := Nat.ceil (4 * s0 / r0)
  have hMθ_ge : 4 * s0 / r0 ≤ (Mθ : ℝ) := Nat.le_ceil _
  have hMθ_pos : 0 < Mθ := by
    have h1 : (4 : ℝ) ≤ 4 * s0 / r0 := by rw [le_div_iff₀ hr0pos]; linarith only [hr0s0]
    have h2 : (0 : ℝ) < (Mθ : ℝ) := by linarith only [h1, hMθ_ge]
    exact_mod_cast h2
  have hMθ_posR : (0 : ℝ) < (Mθ : ℝ) := Nat.cast_pos.mpr hMθ_pos
  have hMθ_le : (Mθ : ℝ) ≤ 5 * (s0 / r0) := by
    have hlt : (Mθ : ℝ) < 4 * s0 / r0 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ s0 / r0 := (one_le_div hr0pos).mpr hr0s0
    have hsum : 4 * s0 / r0 + s0 / r0 = 5 * (s0 / r0) := by ring
    linarith only [hlt, h1, hsum]
  have hpi_div : Real.pi / (Mθ : ℝ) ≤ r0 / s0 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    rw [div_le_div_iff₀ hMθ_posR hs0pos]
    have hmul : 4 * s0 ≤ (Mθ : ℝ) * r0 := (div_le_iff₀ hr0pos).mp hMθ_ge
    nlinarith only [hpi, hmul, hs0pos]
  let K1 : ℕ := Nat.ceil (2 / s0)
  let K2 : ℕ := Nat.ceil (2 / r0)
  have hK1_ge : 2 / s0 ≤ (K1 : ℝ) := Nat.le_ceil _
  have hK2_ge : 2 / r0 ≤ (K2 : ℝ) := Nat.le_ceil _
  let I1 : Finset ℤ := Finset.Icc (-(K1 : ℤ)) (K1 : ℤ)
  let I2 : Finset ℤ := Finset.Icc (-(K2 : ℤ)) (K2 : ℤ)
  let θf : Fin Mθ → ℝ := fun m => Real.pi * (m : ℝ) / (Mθ : ℝ)
  let y0f : Fin Mθ → ℤ × ℤ → ℝ := fun m q =>
    Real.cos (θf m) * ((q.1 : ℝ) * s0) - Real.sin (θf m) * ((q.2 : ℝ) * r0)
  let z0f : Fin Mθ → ℤ × ℤ → ℝ := fun m q =>
    Real.sin (θf m) * ((q.1 : ℝ) * s0) + Real.cos (θf m) * ((q.2 : ℝ) * r0)
  let allGrid : Finset (Fin Mθ × (ℤ × ℤ)) :=
    (Finset.univ ×ˢ (I1 ×ˢ I2)).filter fun idx =>
      |y0f idx.1 idx.2| ≤ 2 ∧ |z0f idx.1 idx.2| ≤ 2
  let N0 : ℕ := Fintype.card {idx // idx ∈ allGrid}
  let eIdx : Fin N0 ≃ {idx // idx ∈ allGrid} := (Fintype.equivFin {idx // idx ∈ allGrid}).symm
  have hframe_build : ∀ idx : Fin Mθ × (ℤ × ℤ), ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      let y0 := y0f idx.1 idx.2
      let z0 := z0f idx.1 idx.2
      let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
      let d1 : Space 3 := WithLp.toLp 2 ![0, Real.cos (θf idx.1), Real.sin (θf idx.1)]
      let n2 : Space 3 := cross3 p0 d1
      ∀ v : Space 3, U v 0 = ⟪v, (‖p0‖)⁻¹ • p0⟫ ∧ U v 2 = ⟪v, (‖n2‖)⁻¹ • n2⟫ := by
    intro idx
    let y0 := y0f idx.1 idx.2
    let z0 := z0f idx.1 idx.2
    let p0 : Space 3 := WithLp.toLp 2 ![1, y0, z0]
    let d1 : Space 3 := WithLp.toLp 2 ![0, Real.cos (θf idx.1), Real.sin (θf idx.1)]
    let n2 : Space 3 := cross3 p0 d1
    have hp0_pos : 0 < ‖p0‖ := by linarith only [norm_vec1_ge_one y0 z0]
    have hn2_pos : 0 < ‖n2‖ := by linarith only [norm_n2_ge_one y0 z0 (θf idx.1)]
    let e0 : Space 3 := (‖p0‖)⁻¹ • p0
    let e2 : Space 3 := (‖n2‖)⁻¹ • n2
    have he0 : ‖e0‖ = 1 := by
      dsimp [e0]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0_pos), inv_mul_cancel₀ hp0_pos.ne']
    have he2 : ‖e2‖ = 1 := by
      dsimp [e2]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn2_pos), inv_mul_cancel₀ hn2_pos.ne']
    have he02 : ⟪e0, e2⟫ = 0 := by
      dsimp [e0, e2, n2]
      rw [inner_smul_left, inner_smul_right, real_inner_comm, inner_cross3_left, mul_zero, mul_zero]
    obtain ⟨U, hU⟩ := mkFrame_from_two e0 e2 he0 he2 he02
    exact ⟨U, fun v => ⟨(hU v).1, (hU v).2.2⟩⟩
  choose Ugrid hUgrid using hframe_build
  let U0 : Fin N0 → Space 3 ≃ₗᵢ[ℝ] Space 3 := fun i => Ugrid (eIdx i).1
  refine ⟨N0, U0, ?_, ?_⟩
  · intro Ustar h1le h2le h0ge
    let e0s : Space 3 := Ustar.symm e0Std
    let e2s : Space 3 := Ustar.symm e2Std
    have he2s_norm : ‖e2s‖ = 1 := by dsimp [e2s]; rw [Ustar.symm.norm_map, norm_e2Std]
    have he02s : ⟪e0s, e2s⟫ = 0 := by
      dsimp [e0s, e2s]; rw [Ustar.symm.inner_map_map, space3_inner_eq]; simp [e0Std, e2Std]
    have he0s0_ne : e0s 0 ≠ 0 := by intro h0; rw [h0, abs_zero] at h0ge; linarith only [h0ge]
    let ystar : ℝ := e0s 1 / e0s 0
    let zstar : ℝ := e0s 2 / e0s 0
    have hystar : |ystar| ≤ 1 := by dsimp [ystar]; rw [abs_div, div_le_one (by linarith only [h0ge])]; exact h1le
    have hzstar : |zstar| ≤ 1 := by dsimp [zstar]; rw [abs_div, div_le_one (by linarith only [h0ge])]; exact h2le
    have horth_eq : e2s 0 + e2s 1 * ystar + e2s 2 * zstar = 0 := by
      have h1 : e0s 0 * e2s 0 + e0s 1 * e2s 1 + e0s 2 * e2s 2 = 0 := by rw [← space3_inner_eq]; exact he02s
      dsimp [ystar, zstar]; field_simp [he0s0_ne]; linarith only [h1]
    let ρ2 : ℝ := Real.sqrt (e2s 1 ^ 2 + e2s 2 ^ 2)
    have hρ2_ge : (1 / 2 : ℝ) ≤ ρ2 := by
      have hsq2 : e2s 0 ^ 2 + e2s 1 ^ 2 + e2s 2 ^ 2 = 1 := by
        have := space3_norm_sq e2s; rw [he2s_norm] at this; linarith only [this]
      have h0 : e2s 0 = -(e2s 1 * ystar + e2s 2 * zstar) := by linarith only [horth_eq]
      have hy2 := sq_le_of_abs_le hystar
      have hz2 := sq_le_of_abs_le hzstar
      have h1 : (e2s 1 * ystar + e2s 2 * zstar) ^ 2 ≤ 2 * ((e2s 1 * ystar) ^ 2 + (e2s 2 * zstar) ^ 2) := by
        nlinarith only [sq_nonneg (e2s 1 * ystar - e2s 2 * zstar)]
      have h2 : (e2s 1 * ystar) ^ 2 ≤ e2s 1 ^ 2 := by rw [mul_pow]; nlinarith only [hy2, sq_nonneg (e2s 1)]
      have h3 : (e2s 2 * zstar) ^ 2 ≤ e2s 2 ^ 2 := by rw [mul_pow]; nlinarith only [hz2, sq_nonneg (e2s 2)]
      have he2s0_le : e2s 0 ^ 2 ≤ 2 * (e2s 1 ^ 2 + e2s 2 ^ 2) := by rw [h0, neg_sq]; linarith only [h1, h2, h3]
      have hge : (1 / 2 : ℝ) ^ 2 ≤ e2s 1 ^ 2 + e2s 2 ^ 2 := by linarith only [hsq2, he2s0_le]
      have hsqrt := Real.sqrt_le_sqrt hge
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsqrt
      exact hsqrt
    have hρ2_pos : 0 < ρ2 := by linarith only [hρ2_ge]
    have hρ2_sq : ρ2 ^ 2 = e2s 1 ^ 2 + e2s 2 ^ 2 := Real.sq_sqrt (by positivity)
    let σu : ℝ := if 0 ≤ e2s 1 then 1 else -1
    have hσu_abs : |σu| = 1 := by dsimp [σu]; split_ifs <;> norm_num
    have hσu_sq : σu ^ 2 = 1 := by dsimp [σu]; split_ifs <;> norm_num
    let u1 : ℝ := σu * (-e2s 2 / ρ2)
    let u2 : ℝ := σu * (e2s 1 / ρ2)
    have hu2_nn : 0 ≤ u2 := by
      dsimp [u2, σu]; split_ifs with hpos
      · positivity
      · have hneg : e2s 1 < 0 := lt_of_not_ge hpos
        linarith only [div_neg_of_neg_of_pos hneg hρ2_pos]
    have hu_sq : u1 ^ 2 + u2 ^ 2 = 1 := by
      dsimp [u1, u2]
      have h : (σu * (-e2s 2 / ρ2)) ^ 2 + (σu * (e2s 1 / ρ2)) ^ 2 =
          σu ^ 2 * ((e2s 1 ^ 2 + e2s 2 ^ 2) / ρ2 ^ 2) := by ring
      have hne : e2s 1 ^ 2 + e2s 2 ^ 2 ≠ 0 := by nlinarith only [hρ2_ge, hρ2_sq]
      rw [h, hσu_sq, hρ2_sq, div_self hne, mul_one]
    have hu1_le : |u1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hu_sq, sq_nonneg u2])
    let θstar : ℝ := Real.arccos u1
    have hcos_star : Real.cos θstar = u1 := Real.cos_arccos (abs_le.mp hu1_le).1 (abs_le.mp hu1_le).2
    have hsin_star : Real.sin θstar = u2 := by
      rw [Real.sin_arccos, show 1 - u1 ^ 2 = u2 ^ 2 by linarith only [hu_sq], Real.sqrt_sq hu2_nn]
    have hex_m : ∃ (m : Fin Mθ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
        |Real.cos (θf m) - σ * Real.cos θstar| ≤ r0 / s0 ∧
        |Real.sin (θf m) - σ * Real.sin θstar| ≤ r0 / s0 := by
      let m0 : ℕ := Nat.floor (θstar * (Mθ : ℝ) / Real.pi)
      have hθnn : 0 ≤ θstar := Real.arccos_nonneg u1
      have hθle : θstar ≤ Real.pi := Real.arccos_le_pi u1
      by_cases hm0 : m0 < Mθ
      · have hfl1 : (m0 : ℝ) ≤ θstar * (Mθ : ℝ) / Real.pi := Nat.floor_le (by positivity)
        have hfl2 : θstar * (Mθ : ℝ) / Real.pi < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hdiff : |θf ⟨m0, hm0⟩ - θstar| ≤ Real.pi / (Mθ : ℝ) := by
          dsimp [θf]
          have h1 : Real.pi * (m0 : ℝ) / (Mθ : ℝ) ≤ θstar := by
            rw [div_le_iff₀ hMθ_posR]
            have := (le_div_iff₀ Real.pi_pos).mp hfl1; linarith only [this]
          have h2 : θstar - Real.pi * (m0 : ℝ) / (Mθ : ℝ) ≤ Real.pi / (Mθ : ℝ) := by
            have hmul : θstar * (Mθ : ℝ) < Real.pi * ((m0 : ℝ) + 1) := by
              have := (div_lt_iff₀ Real.pi_pos).mp hfl2; linarith only [this]
            have h3 : θstar ≤ (Real.pi * (m0 : ℝ) + Real.pi) / (Mθ : ℝ) := by
              rw [le_div_iff₀ hMθ_posR]; linarith only [hmul]
            have h4 : (Real.pi * (m0 : ℝ) + Real.pi) / (Mθ : ℝ) =
                Real.pi / (Mθ : ℝ) + Real.pi * (m0 : ℝ) / (Mθ : ℝ) := by ring
            linarith only [h3, h4]
          have hpi_nn : 0 ≤ Real.pi / (Mθ : ℝ) := by positivity
          exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1, hpi_nn]⟩
        refine ⟨⟨m0, hm0⟩, 1, Or.inl rfl, ?_, ?_⟩
        · rw [one_mul]; exact (Real.abs_cos_sub_cos_le _ _).trans (hdiff.trans hpi_div)
        · rw [one_mul]; exact (Real.abs_sin_sub_sin_le _ _).trans (hdiff.trans hpi_div)
      · push Not at hm0
        have hm0_le : (m0 : ℝ) ≤ θstar * (Mθ : ℝ) / Real.pi := Nat.floor_le (by positivity)
        have hM_le_m0 : (Mθ : ℝ) ≤ (m0 : ℝ) := Nat.cast_le.mpr hm0
        have hθ_eq_pi : θstar = Real.pi := by
          have h2 : Real.pi * (Mθ : ℝ) ≤ θstar * (Mθ : ℝ) := by
            have := (le_div_iff₀ Real.pi_pos).mp (hM_le_m0.trans hm0_le); linarith only [this]
          linarith only [hθle, le_of_mul_le_mul_right h2 hMθ_posR]
        refine ⟨⟨0, hMθ_pos⟩, -1, Or.inr rfl, ?_, ?_⟩
        · simp [θf, hθ_eq_pi]; positivity
        · simp [θf, hθ_eq_pi]; positivity
    obtain ⟨m, σ, hσ, hcos_err, hsin_err⟩ := hex_m
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let cθ := Real.cos (θf m)
    let sθ := Real.sin (θf m)
    have hcs_sq : cθ ^ 2 + sθ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    let yrot : ℝ := cθ * ystar + sθ * zstar
    let zrot : ℝ := -sθ * ystar + cθ * zstar
    have hrot_sq : yrot ^ 2 + zrot ^ 2 = ystar ^ 2 + zstar ^ 2 := by
      dsimp [yrot, zrot]
      calc _ = (cθ ^ 2 + sθ ^ 2) * (ystar ^ 2 + zstar ^ 2) := by ring
        _ = _ := by rw [hcs_sq, one_mul]
    have hy2 := sq_le_of_abs_le hystar
    have hz2 := sq_le_of_abs_le hzstar
    have hyrot_le : |yrot| ≤ 3 / 2 := abs_le_of_sq_le (by norm_num) (by nlinarith only [hrot_sq, hy2, hz2, sq_nonneg zrot])
    have hzrot_le : |zrot| ≤ 3 / 2 := abs_le_of_sq_le (by norm_num) (by nlinarith only [hrot_sq, hy2, hz2, sq_nonneg yrot])
    let k1 : ℤ := Int.floor (yrot / s0)
    let k2 : ℤ := Int.floor (zrot / r0)
    have hk1_diff : |yrot - (k1 : ℝ) * s0| ≤ s0 := by
      have h1 : (k1 : ℝ) * s0 ≤ yrot := (le_div_iff₀ hs0pos).mp (Int.floor_le _)
      have h2 : yrot < ((k1 : ℝ) + 1) * s0 := (div_lt_iff₀ hs0pos).mp (Int.lt_floor_add_one _)
      exact abs_le.mpr ⟨by linarith only [h1, hs0pos], by linarith only [h2]⟩
    have hk2_diff : |zrot - (k2 : ℝ) * r0| ≤ r0 := by
      have h1 : (k2 : ℝ) * r0 ≤ zrot := (le_div_iff₀ hr0pos).mp (Int.floor_le _)
      have h2 : zrot < ((k2 : ℝ) + 1) * r0 := (div_lt_iff₀ hr0pos).mp (Int.lt_floor_add_one _)
      exact abs_le.mpr ⟨by linarith only [h1, hr0pos], by linarith only [h2]⟩
    have hk1_mem : k1 ∈ I1 := by
      rw [Finset.mem_Icc]
      have ha := abs_le.mp hyrot_le; have hd := abs_le.mp hk1_diff
      have hK1s0 : 2 ≤ (K1 : ℝ) * s0 := (div_le_iff₀ hs0pos).mp hK1_ge
      constructor
      · have hle : (-(K1 : ℝ)) * s0 ≤ (k1 : ℝ) * s0 := by linarith only [ha.1, hd.2, hK1s0, hs0lt]
        have hle' : ((-(K1 : ℤ) : ℤ) : ℝ) ≤ (k1 : ℝ) := by push_cast; exact le_of_mul_le_mul_right hle hs0pos
        exact_mod_cast hle'
      · have hle : (k1 : ℝ) * s0 ≤ (K1 : ℝ) * s0 := by linarith only [ha.2, hd.1, hK1s0, hs0lt]
        have hle' : (k1 : ℝ) ≤ ((K1 : ℤ) : ℝ) := by push_cast; exact le_of_mul_le_mul_right hle hs0pos
        exact_mod_cast hle'
    have hk2_mem : k2 ∈ I2 := by
      rw [Finset.mem_Icc]
      have ha := abs_le.mp hzrot_le; have hd := abs_le.mp hk2_diff
      have hK2r0 : 2 ≤ (K2 : ℝ) * r0 := (div_le_iff₀ hr0pos).mp hK2_ge
      constructor
      · have hle : (-(K2 : ℝ)) * r0 ≤ (k2 : ℝ) * r0 := by linarith only [ha.1, hd.2, hK2r0, hr0s0, hs0lt]
        have hle' : ((-(K2 : ℤ) : ℤ) : ℝ) ≤ (k2 : ℝ) := by push_cast; exact le_of_mul_le_mul_right hle hr0pos
        exact_mod_cast hle'
      · have hle : (k2 : ℝ) * r0 ≤ (K2 : ℝ) * r0 := by linarith only [ha.2, hd.1, hK2r0, hr0s0, hs0lt]
        have hle' : (k2 : ℝ) ≤ ((K2 : ℤ) : ℝ) := by push_cast; exact le_of_mul_le_mul_right hle hr0pos
        exact_mod_cast hle'
    let y0 := y0f m (k1, k2)
    let z0 := z0f m (k1, k2)
    have hyz_sq : (ystar - y0) ^ 2 + (zstar - z0) ^ 2 ≤ 2 * s0 ^ 2 := by
      have hy1 : ystar - y0 = cθ * (yrot - (k1 : ℝ) * s0) - sθ * (zrot - (k2 : ℝ) * r0) := by
        dsimp [y0, y0f, yrot, zrot, cθ, sθ]
        calc ystar - _ = (Real.cos (θf m) ^ 2 + Real.sin (θf m) ^ 2) * ystar - _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
          _ = _ := by ring
      have hz1 : zstar - z0 = sθ * (yrot - (k1 : ℝ) * s0) + cθ * (zrot - (k2 : ℝ) * r0) := by
        dsimp [z0, z0f, yrot, zrot, cθ, sθ]
        calc zstar - _ = (Real.cos (θf m) ^ 2 + Real.sin (θf m) ^ 2) * zstar - _ := by rw [Real.cos_sq_add_sin_sq, one_mul]
          _ = _ := by ring
      have heq : (ystar - y0) ^ 2 + (zstar - z0) ^ 2 = (yrot - (k1 : ℝ) * s0) ^ 2 + (zrot - (k2 : ℝ) * r0) ^ 2 := by
        rw [hy1, hz1]
        calc (cθ * (yrot - (k1 : ℝ) * s0) - sθ * (zrot - (k2 : ℝ) * r0)) ^ 2 +
              (sθ * (yrot - (k1 : ℝ) * s0) + cθ * (zrot - (k2 : ℝ) * r0)) ^ 2
            = (cθ ^ 2 + sθ ^ 2) * ((yrot - (k1 : ℝ) * s0) ^ 2 + (zrot - (k2 : ℝ) * r0) ^ 2) := by ring
          _ = (yrot - (k1 : ℝ) * s0) ^ 2 + (zrot - (k2 : ℝ) * r0) ^ 2 := by rw [hcs_sq, one_mul]
      have ha := sq_le_of_abs_le hk1_diff
      have hb := sq_le_of_abs_le (hk2_diff.trans hr0s0)
      linarith only [heq, ha, hb]
    have hy0_le2 : |y0| ≤ 2 := by
      have hdiff : |ystar - y0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hyz_sq, sq_nonneg (zstar - z0), hs0lt, hs0pos])
      have htri : |y0| ≤ |ystar| + |ystar - y0| := by
        have h := abs_add_le ystar (y0 - ystar)
        rw [add_sub_cancel, abs_sub_comm y0 ystar] at h; exact h
      linarith only [htri, hdiff, hystar]
    have hz0_le2 : |z0| ≤ 2 := by
      have hdiff : |zstar - z0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hyz_sq, sq_nonneg (ystar - y0), hs0lt, hs0pos])
      have htri : |z0| ≤ |zstar| + |zstar - z0| := by
        have h := abs_add_le zstar (z0 - zstar)
        rw [add_sub_cancel, abs_sub_comm z0 zstar] at h; exact h
      linarith only [htri, hdiff, hzstar]
    have hidx_mem : (m, (k1, k2)) ∈ allGrid :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ m, Finset.mem_product.mpr ⟨hk1_mem, hk2_mem⟩⟩,
        hy0_le2, hz0_le2⟩
    let i : Fin N0 := eIdx.symm ⟨(m, (k1, k2)), hidx_mem⟩
    have hi_eq : (eIdx i).1 = (m, (k1, k2)) := by simp [i]
    refine ⟨i, fun v hv1 hv2 => ?_⟩
    have hU_eq : U0 i = Ugrid (m, (k1, k2)) := by dsimp [U0]; rw [hi_eq]
    rw [hU_eq]
    exact regime3_point_cover Ustar (Ugrid (m, (k1, k2))) hr0pos hr0s0 hs0lt h0ge rfl rfl horth_eq
      hρ2_ge hσu_abs hσ_abs hcos_star hsin_star hcos_err hsin_err hk1_diff hk2_diff hy0_le2 hz0_le2
      (hUgrid (m, (k1, k2))) v hv1 hv2
  · intro v
    have hcard_le : (Finset.univ.filter fun i : Fin N0 =>
        |U0 i (v : Space 3) 1| ≤ 128 * s0 ∧ |U0 i (v : Space 3) 2| ≤ 128 * r0).card ≤
        (allGrid.filter fun idx =>
          |Ugrid idx (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid idx (v : Space 3) 2| ≤ 128 * r0).card := by
      refine Finset.card_le_card_of_injOn (fun i => (eIdx i).1) ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨(eIdx i).2, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact eIdx.injective (Subtype.ext heq)
    have hgrid_bound : (allGrid.filter fun idx =>
        |Ugrid idx (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid idx (v : Space 3) 2| ≤ 128 * r0).card ≤
        Mθ * (9217 * 4609) := by
      have hsub_all : (allGrid.filter fun idx =>
          |Ugrid idx (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid idx (v : Space 3) 2| ≤ 128 * r0) ⊆
          (Finset.univ ×ˢ (I1 ×ˢ I2)).filter fun idx =>
            |y0f idx.1 idx.2| ≤ 2 ∧ |z0f idx.1 idx.2| ≤ 2 ∧
            |Ugrid idx (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid idx (v : Space 3) 2| ≤ 128 * r0 := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx ⊢
        have h1 := Finset.mem_filter.mp hidx.1
        exact ⟨h1.1, h1.2.1, h1.2.2, hidx.2.1, hidx.2.2⟩
      refine (Finset.card_le_card hsub_all).trans ?_
      have hM_card : (Finset.univ : Finset (Fin Mθ)).card = Mθ := Fintype.card_fin Mθ
      have hm_bound : ∀ m ∈ (Finset.univ : Finset (Fin Mθ)),
          ((I1 ×ˢ I2).filter fun q =>
            |y0f m q| ≤ 2 ∧ |z0f m q| ≤ 2 ∧
            |Ugrid (m, q) (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid (m, q) (v : Space 3) 2| ≤ 128 * r0).card ≤
          9217 * 4609 := by
        intro m _
        have h1 := regime3_angle_overlap (θ := θf m) hr0pos hr0s0 hs0lt I1 I2
          (fun q => Ugrid (m, q)) (fun q => hUgrid (m, q)) v
        exact (Finset.card_le_card (fun q hq => by
          simpa only [Finset.mem_filter, y0f, z0f] using hq)).trans h1
      have hstep := card_filter_prod_le (Finset.univ : Finset (Fin Mθ)) (I1 ×ˢ I2)
        (fun idx => |y0f idx.1 idx.2| ≤ 2 ∧ |z0f idx.1 idx.2| ≤ 2 ∧
          |Ugrid idx (v : Space 3) 1| ≤ 128 * s0 ∧ |Ugrid idx (v : Space 3) 2| ≤ 128 * r0)
        (9217 * 4609) hm_bound
      rw [hM_card] at hstep
      exact hstep
    calc ((Finset.univ.filter fun i : Fin N0 =>
            |U0 i (v : Space 3) 1| ≤ 128 * s0 ∧ |U0 i (v : Space 3) 2| ≤ 128 * r0).card : ℝ)
        ≤ (Mθ * (9217 * 4609) : ℕ) := Nat.cast_le.mpr (hcard_le.trans hgrid_bound)
      _ = (Mθ : ℝ) * (9217 * 4609 : ℝ) := by push_cast; ring
      _ ≤ (5 * (s0 / r0)) * (9217 * 4609 : ℝ) := by linarith only [hMθ_le]
      _ ≤ 220000000 * (s0 / r0) := by
          have : 0 ≤ s0 / r0 := by positivity
          linarith only [this]

open Classical in
theorem exists_projective_net {s0 r0 : ℝ} (hr0pos : 0 < r0) (hr0s0 : r0 ≤ s0) (hs0le1 : s0 ≤ 1) :
    ∃ (s r : ℝ) (N : ℕ) (U : Fin N → Space 3 ≃ₗᵢ[ℝ] Space 3),
      r0 ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
      s * r ≤ 1536 * 64 * s0 * r0 ∧
      (∀ (Ustar : Space 3 ≃ₗᵢ[ℝ] Space 3), ∃ i : Fin N, ∀ v : Direction 3,
        |Ustar (v : Space 3) 1| ≤ s0 → |Ustar (v : Space 3) 2| ≤ r0 →
        |U i (v : Space 3) 1| ≤ s ∧ |U i (v : Space 3) 2| ≤ r) ∧
      (∀ v : Direction 3,
        ((Finset.univ.filter fun i : Fin N =>
          |U i (v : Space 3) 1| ≤ s ∧ |U i (v : Space 3) 2| ≤ r).card : ℝ) ≤
        660000000 * (s / r)) := by
  have hs0pos : 0 < s0 := lt_of_lt_of_le hr0pos hr0s0
  by_cases hR3 : 1536 * s0 < 1
  · obtain ⟨N0, U0, hcov0, hov0⟩ := regime3_face0_net hr0pos hr0s0 hR3
    let idxEquiv : Fin (3 * N0) ≃ Fin 3 × Fin N0 := finProdFinEquiv.symm
    let U : Fin (3 * N0) → Space 3 ≃ₗᵢ[ℝ] Space 3 := fun i =>
      (cycEquiv (idxEquiv i).1).symm.trans (U0 (idxEquiv i).2)
    refine ⟨128 * s0, 128 * r0, 3 * N0, U, by linarith only [hr0pos], by linarith only [hr0s0],
      by linarith only [hR3], by nlinarith only [hs0pos, hr0pos], ?_, ?_⟩
    · intro Ustar
      have he0_norm : ‖Ustar.symm e0Std‖ = 1 := by rw [Ustar.symm.norm_map, norm_e0Std]
      obtain ⟨f, h1, h2, h0⟩ := exists_max_coord (Ustar.symm e0Std) he0_norm
      let Ustar' : Space 3 ≃ₗᵢ[ℝ] Space 3 := (cycEquiv f).trans Ustar
      have he0'_eq : Ustar'.symm e0Std = (cycEquiv f).symm (Ustar.symm e0Std) := rfl
      rw [← he0'_eq] at h1 h2 h0
      obtain ⟨j, hj⟩ := hcov0 Ustar' h1 h2 h0
      refine ⟨idxEquiv.symm (f, j), fun v hv1 hv2 => ?_⟩
      let w : Direction 3 := ⟨(cycEquiv f).symm (v : Space 3), by
        rw [Metric.mem_sphere, dist_zero_right, (cycEquiv f).symm.norm_map]; exact dir_norm v⟩
      have hw1 : |Ustar' (w : Space 3) 1| ≤ s0 := by simpa [Ustar', w] using hv1
      have hw2 : |Ustar' (w : Space 3) 2| ≤ r0 := by simpa [Ustar', w] using hv2
      simpa [U, w] using hj w hw1 hw2
    · intro v
      have hcard_eq : (Finset.univ.filter fun i : Fin (3 * N0) =>
          |U i (v : Space 3) 1| ≤ 128 * s0 ∧ |U i (v : Space 3) 2| ≤ 128 * r0).card =
          ∑ f : Fin 3, (Finset.univ.filter fun j : Fin N0 =>
            |U0 j ((cycEquiv f).symm (v : Space 3)) 1| ≤ 128 * s0 ∧
            |U0 j ((cycEquiv f).symm (v : Space 3)) 2| ≤ 128 * r0).card := by
        have h1 : (Finset.univ.filter fun i : Fin (3 * N0) =>
            |U i (v : Space 3) 1| ≤ 128 * s0 ∧ |U i (v : Space 3) 2| ≤ 128 * r0).card =
            ((Finset.univ : Finset (Fin 3 × Fin N0)).filter fun p =>
              |U0 p.2 ((cycEquiv p.1).symm (v : Space 3)) 1| ≤ 128 * s0 ∧
              |U0 p.2 ((cycEquiv p.1).symm (v : Space 3)) 2| ≤ 128 * r0).card := by
          refine Finset.card_bij (fun i _ => idxEquiv i) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
          · intro i₁ _ i₂ _ h; exact idxEquiv.injective h
          · intro p hp
            refine ⟨idxEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            simpa [U] using (Finset.mem_filter.mp hp).2
        rw [h1]; simp only [Finset.card_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
      rw [hcard_eq, Nat.cast_sum]
      have hsr : (128 * s0) / (128 * r0) = s0 / r0 := by field_simp [hr0pos.ne']
      rw [hsr]
      calc ∑ f : Fin 3, ((Finset.univ.filter fun j : Fin N0 =>
              |U0 j ((cycEquiv f).symm (v : Space 3)) 1| ≤ 128 * s0 ∧
              |U0 j ((cycEquiv f).symm (v : Space 3)) 2| ≤ 128 * r0).card : ℝ)
          ≤ ∑ _f : Fin 3, (220000000 * (s0 / r0)) := by
            refine Finset.sum_le_sum fun f _ => ?_
            let w : Direction 3 := ⟨(cycEquiv f).symm (v : Space 3), by
              rw [Metric.mem_sphere, dist_zero_right, (cycEquiv f).symm.norm_map]; exact dir_norm v⟩
            exact hov0 w
        _ = 660000000 * (s0 / r0) := by simp; ring
  · push Not at hR3
    by_cases hR2 : 64 * r0 < 1
    · obtain ⟨N0, U0, hcov0, hov0⟩ := regime2_face0_net hr0pos hR2
      let idxEquiv : Fin (3 * N0) ≃ Fin 3 × Fin N0 := finProdFinEquiv.symm
      let U : Fin (3 * N0) → Space 3 ≃ₗᵢ[ℝ] Space 3 := fun i =>
        (cycEquiv (idxEquiv i).1).symm.trans (U0 (idxEquiv i).2)
      refine ⟨1, 4 * r0, 3 * N0, U, by linarith only [hr0pos], by linarith only [hR2], le_rfl,
        by nlinarith only [hR3, hr0pos], ?_, ?_⟩
      · intro Ustar
        have he2_norm : ‖Ustar.symm e2Std‖ = 1 := by rw [Ustar.symm.norm_map, norm_e2Std]
        obtain ⟨f, h1, h2, h0⟩ := exists_max_coord (Ustar.symm e2Std) he2_norm
        let Ustar' : Space 3 ≃ₗᵢ[ℝ] Space 3 := (cycEquiv f).trans Ustar
        have he2'_eq : Ustar'.symm e2Std = (cycEquiv f).symm (Ustar.symm e2Std) := rfl
        rw [← he2'_eq] at h1 h2 h0
        obtain ⟨j, hj⟩ := hcov0 Ustar' h1 h2 h0
        refine ⟨idxEquiv.symm (f, j), fun v _ hv2 => ?_⟩
        let w : Direction 3 := ⟨(cycEquiv f).symm (v : Space 3), by
          rw [Metric.mem_sphere, dist_zero_right, (cycEquiv f).symm.norm_map]; exact dir_norm v⟩
        have hw2 : |Ustar' (w : Space 3) 2| ≤ r0 := by simpa [Ustar', w] using hv2
        simpa [U, w] using hj w hw2
      · intro v
        have hcard_eq : (Finset.univ.filter fun i : Fin (3 * N0) =>
            |U i (v : Space 3) 1| ≤ 1 ∧ |U i (v : Space 3) 2| ≤ 4 * r0).card =
            ∑ f : Fin 3, (Finset.univ.filter fun j : Fin N0 =>
              |U0 j ((cycEquiv f).symm (v : Space 3)) 1| ≤ 1 ∧
              |U0 j ((cycEquiv f).symm (v : Space 3)) 2| ≤ 4 * r0).card := by
          have h1 : (Finset.univ.filter fun i : Fin (3 * N0) =>
              |U i (v : Space 3) 1| ≤ 1 ∧ |U i (v : Space 3) 2| ≤ 4 * r0).card =
              ((Finset.univ : Finset (Fin 3 × Fin N0)).filter fun p =>
                |U0 p.2 ((cycEquiv p.1).symm (v : Space 3)) 1| ≤ 1 ∧
                |U0 p.2 ((cycEquiv p.1).symm (v : Space 3)) 2| ≤ 4 * r0).card := by
            refine Finset.card_bij (fun i _ => idxEquiv i) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ h; exact idxEquiv.injective h
            · intro p hp
              refine ⟨idxEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              simpa [U] using (Finset.mem_filter.mp hp).2
          rw [h1]; simp only [Finset.card_filter]; rw [← Finset.univ_product_univ, Finset.sum_product]
        rw [hcard_eq, Nat.cast_sum]
        have hsum : ∑ f : Fin 3, ((Finset.univ.filter fun j : Fin N0 =>
              |U0 j ((cycEquiv f).symm (v : Space 3)) 1| ≤ 1 ∧
              |U0 j ((cycEquiv f).symm (v : Space 3)) 2| ≤ 4 * r0).card : ℝ) ≤
            3 * (5404 * (1 / (4 * r0))) := by
          calc _ ≤ ∑ _f : Fin 3, (5404 * (1 / (4 * r0))) := by
                refine Finset.sum_le_sum fun f _ => ?_
                let w : Direction 3 := ⟨(cycEquiv f).symm (v : Space 3), by
                  rw [Metric.mem_sphere, dist_zero_right, (cycEquiv f).symm.norm_map]; exact dir_norm v⟩
                exact hov0 w
            _ = 3 * (5404 * (1 / (4 * r0))) := by simp
        have hpos : (0 : ℝ) < 1 / (4 * r0) := by positivity
        linarith only [hsum, hpos]
    · push Not at hR2
      refine ⟨1, 1, 1, fun _ => LinearIsometryEquiv.refl ℝ (Space 3),
        hr0s0.trans hs0le1, le_rfl, le_rfl, by nlinarith only [hR3, hR2], ?_, ?_⟩
      · intro _
        exact ⟨0, fun v _ _ => ⟨abs_coord_le_one (dir_norm v) 1, abs_coord_le_one (dir_norm v) 2⟩⟩
      · intro v
        have hle : ((Finset.univ.filter fun _ : Fin 1 =>
            |((LinearIsometryEquiv.refl ℝ (Space 3)) (v : Space 3)) 1| ≤ 1 ∧
            |((LinearIsometryEquiv.refl ℝ (Space 3)) (v : Space 3)) 2| ≤ 1).card : ℝ) ≤ 1 := by
          have : (Finset.univ.filter fun _ : Fin 1 =>
              |((LinearIsometryEquiv.refl ℝ (Space 3)) (v : Space 3)) 1| ≤ 1 ∧
              |((LinearIsometryEquiv.refl ℝ (Space 3)) (v : Space 3)) 2| ≤ 1).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast this
        linarith only [hle]

-- ============================================================
-- Section 4: Dyadic Scale Pigeonholing and Assembly of H2
-- ============================================================

lemma dyadic_snap {x : ℝ} (hxpos : 0 < x) (hxle1 : x ≤ 1) :
    let k : ℕ := Nat.floor (Real.log (1 / x) / Real.log 2)
    x ≤ (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ (k + 1) < x := by
  intro k
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1x : 1 ≤ 1 / x := (one_le_div hxpos).mpr hxle1
  have hlog_nn : 0 ≤ Real.log (1 / x) := Real.log_nonneg h1x
  have hfl1 : (k : ℝ) ≤ Real.log (1 / x) / Real.log 2 := Nat.floor_le (div_nonneg hlog_nn hlog2.le)
  have hfl2 : Real.log (1 / x) / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · have hmul : (k : ℝ) * Real.log 2 ≤ Real.log (1 / x) := (le_div_iff₀ hlog2).mp hfl1
    have hexp : Real.exp ((k : ℝ) * Real.log 2) ≤ Real.exp (Real.log (1 / x)) := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (one_div_pos.mpr hxpos)] at hexp
    rw [one_div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]
    have := (le_div_iff₀ hxpos).mp hexp
    linarith only [this]
  · have hmul : Real.log (1 / x) < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hfl2
    have hexp : Real.exp (Real.log (1 / x)) < Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
      push_cast; exact Real.exp_lt_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (one_div_pos.mpr hxpos)] at hexp
    rw [one_div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
    have := (div_lt_iff₀ hxpos).mp hexp
    linarith only [this]

lemma lintegral_biUnion_finset_le {ι : Type*} (S : Finset ι) (E : ι → Set (Space 3))
    (f : Space 3 → ℝ≥0∞) :
    ∫⁻ x in (⋃ i ∈ S, E i), f x ≤ ∑ i ∈ S, ∫⁻ x in E i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp [Finset.mem_insert]
    rw [hunion]
    exact (lintegral_union_le f (E a) (⋃ i ∈ s, E i)).trans (add_le_add le_rfl ih)

open Classical in
lemma indicator_sum_eq_card (δ : ℝ) (T : Finset (Direction 3 × Space 3)) (x : Space 3) :
    let tb (p : Direction 3 × Space 3) := {y : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}
    (∑ p ∈ T, (tb p).indicator (1 : Space 3 → ℝ≥0∞) x) = ((T.filter fun p => x ∈ tb p).card : ℝ≥0∞) := by
  intro tb
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : x ∈ tb p <;> simp [Set.indicator, hx]

open Classical in
lemma triple_indicator_sum_eq_card (δ thr : ℝ) (Ti : Finset (Direction 3 × Space 3)) (x : Space 3) :
    let tb (p : Direction 3 × Space 3) := {y : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}
    let Ai := Ti.filter fun p => x ∈ tb p
    (∑ p ∈ Ti, ∑ q ∈ Ti, ∑ w ∈ Ti,
      if thr ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
      then (tb p).indicator (1 : Space 3 → ℝ≥0∞) x *
           (tb q).indicator (1 : Space 3 → ℝ≥0∞) x *
           (tb w).indicator (1 : Space 3 → ℝ≥0∞) x
      else 0) =
    (((Ai ×ˢ (Ai ×ˢ Ai)).filter fun t =>
      thr ≤ |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ≥0∞) := by
  intro tb Ai
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Finset.sum_product, Ai, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : x ∈ tb p
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : x ∈ tb q
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : x ∈ tb w <;>
        by_cases hd : thr ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]| <;>
        simp [Set.indicator, hp, hq, hw, hd]
    · simp [Set.indicator, hq]
  · simp [Set.indicator, hp]

open Classical in
lemma measurable_triple_sum (δ thr : ℝ) (Ti : Finset (Direction 3 × Space 3)) :
    let tb (p : Direction 3 × Space 3) := {y : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}
    Measurable fun x : Space 3 =>
      ∑ p ∈ Ti, ∑ q ∈ Ti, ∑ w ∈ Ti,
        if thr ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
        then (tb p).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb q).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb w).indicator (1 : Space 3 → ℝ≥0∞) x
        else 0 := by
  intro tb
  refine Finset.measurable_sum Ti fun p _ => Finset.measurable_sum Ti fun q _ => Finset.measurable_sum Ti fun w _ => ?_
  split_ifs
  · exact ((measurable_const.indicator (measurableSet_tube δ p)).mul
      (measurable_const.indicator (measurableSet_tube δ q))).mul
      (measurable_const.indicator (measurableSet_tube δ w))
  · exact measurable_const

open Classical in
lemma solution_body : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  let c₀ : ℝ := 1 / (200 * 1536 * 64 * 4 : ℝ)
  let C₁ : ℝ := 660000000
  let C₂ : ℝ := 500
  refine ⟨c₀, by positivity, C₁, by positivity, C₂, by positivity, ?_⟩
  intro δ α hδpos hδle hαpos hαle T V hVmeas hnonplany
  have hδle1 : δ ≤ 1 := hδle.trans (by norm_num)
  let L : ℝ := Real.log (1 / δ) + 1
  have hLge1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδle1
    linarith only [Real.log_nonneg h1]
  let tb (p : Direction 3 × Space 3) : Set (Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tb p).indicator (1 : Space 3 → ℝ≥0∞) x
  let K : ℕ := Nat.ceil (2 * Real.log (1 / δ)) + 1
  let Pairs : Finset (ℕ × ℕ) :=
    (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter fun jk =>
      jk.1 ≤ jk.2 ∧ δ ^ α ≤ (1 / 2 : ℝ) ^ jk.2
  have hPairs_ne : Pairs.Nonempty := by
    refine ⟨(0, 0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, le_rfl, ?_⟩⟩
    simpa only [pow_zero] using Real.rpow_le_one hδpos.le hδle1 hαpos.le
  have hPairs_card : (Pairs.card : ℝ) ≤ C₂ * L ^ 2 := by
    have hle1 : Pairs.card ≤ (K + 1) * (K + 1) := by
      have hsub : Pairs ⊆ Finset.range (K + 1) ×ˢ Finset.range (K + 1) :=
        Finset.filter_subset _ _
      have := Finset.card_le_card hsub
      simpa only [Finset.card_product, Finset.card_range] using this
    have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 3 * L := by
      dsimp [K]; push_cast
      have hc : (Nat.ceil (2 * Real.log (1 / δ)) : ℝ) < 2 * Real.log (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (by have := Real.log_nonneg ((one_le_div hδpos).mpr hδle1); linarith only [this])
      dsimp [L] at hLge1 ⊢
      linarith only [hc, hLge1]
    have h1 : (Pairs.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast hle1
    have h2 : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * L) ^ 2 := by
      nlinarith only [hK_le, hLge1, Nat.cast_nonneg (α := ℝ) (K + 1)]
    dsimp [C₂]; nlinarith only [h1, h2, hLge1]
  -- Build a net for every (j, k) in Pairs
  have hnet_ex : ∀ jk : ℕ × ℕ,
      ∃ (s r : ℝ) (N : ℕ) (U : Fin N → Space 3 ≃ₗᵢ[ℝ] Space 3),
        (jk ∈ Pairs →
          δ ^ α ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
          s * r ≤ 1536 * 64 * ((1 / 2 : ℝ) ^ jk.1) * ((1 / 2 : ℝ) ^ jk.2) ∧
          (∀ (Ustar : Space 3 ≃ₗᵢ[ℝ] Space 3), ∃ i : Fin N, ∀ v : Direction 3,
            |Ustar (v : Space 3) 1| ≤ (1 / 2 : ℝ) ^ jk.1 →
            |Ustar (v : Space 3) 2| ≤ (1 / 2 : ℝ) ^ jk.2 →
            |U i (v : Space 3) 1| ≤ s ∧ |U i (v : Space 3) 2| ≤ r) ∧
          (∀ v : Direction 3,
            ((Finset.univ.filter fun i : Fin N =>
              |U i (v : Space 3) 1| ≤ s ∧ |U i (v : Space 3) 2| ≤ r).card : ℝ) ≤
            C₁ * (s / r))) := by
    intro jk
    by_cases hjk : jk ∈ Pairs
    · have hjk_cond := (Finset.mem_filter.mp hjk).2
      have hr0pos : (0 : ℝ) < (1 / 2 : ℝ) ^ jk.2 := by positivity
      have hr0s0 : (1 / 2 : ℝ) ^ jk.2 ≤ (1 / 2 : ℝ) ^ jk.1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk_cond.1
      have hs0le1 : (1 / 2 : ℝ) ^ jk.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      obtain ⟨s, r, N, U, hr_ge, hrs, hs1, harea, hcov, hov⟩ := exists_projective_net hr0pos hr0s0 hs0le1
      refine ⟨s, r, N, U, fun _ => ⟨hjk_cond.2.trans hr_ge, hrs, hs1, harea, hcov, hov⟩⟩
    · exact ⟨1, 1, 0, Fin.elim0, fun h => False.elim (hjk h)⟩
  choose sF rF NF UF hnet_spec using hnet_ex
  let WF : ∀ jk : ℕ × ℕ, Fin (NF jk) → Set (Space 3) := fun jk i =>
    let Ti := T.filter fun p => |(UF jk i (p.1 : Space 3)) 1| ≤ sF jk ∧ |(UF jk i (p.1 : Space 3)) 2| ≤ rF jk
    {x ∈ V |
      (f x) ^ 3 ≤ ENNReal.ofReal (C₂ * L ^ 2) *
        ∑ p ∈ Ti, ∑ q ∈ Ti, ∑ w ∈ Ti,
          if c₀ * sF jk * rF jk ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
          then (tb p).indicator (1 : Space 3 → ℝ≥0∞) x *
               (tb q).indicator (1 : Space 3 → ℝ≥0∞) x *
               (tb w).indicator (1 : Space 3 → ℝ≥0∞) x
          else 0}
  have hWF_meas : ∀ jk i, MeasurableSet (WF jk i) ∧ WF jk i ⊆ V := by
    intro jk i
    refine ⟨?_, fun _ hx => hx.1⟩
    have hf_meas : Measurable f := measurable_tube_sum δ T
    let Ti := T.filter fun p => |(UF jk i (p.1 : Space 3)) 1| ≤ sF jk ∧ |(UF jk i (p.1 : Space 3)) 2| ≤ rF jk
    have hg_meas := measurable_triple_sum δ (c₀ * sF jk * rF jk) Ti
    exact hVmeas.inter (measurableSet_le (hf_meas.pow_const 3) (hg_meas.const_mul _))
  -- Pointwise covering: every x in V belongs to WF jk i for some jk in Pairs and i : Fin (NF jk)
  have hV_cov : V ⊆ ⋃ jk ∈ Pairs, ⋃ i : Fin (NF jk), WF jk i := by
    intro x hxV
    let A : Finset (Direction 3 × Space 3) := T.filter fun p => x ∈ tb p
    have hnpA : ∀ n : Direction 3,
        8 * (A.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card < A.card := by
      intro n
      have h := hnonplany x hxV n
      simpa only [A, Finset.filter_filter] using h
    obtain ⟨sstar, rstar, Ustar, hr_gt, hrs, hs1, htriple_real⟩ :=
      single_point_broad_triples hδpos hδle hαpos hαle A hnpA
    have hr_pos : 0 < rstar := lt_trans (Real.rpow_pos_of_pos hδpos α) hr_gt
    have hs_pos : 0 < sstar := lt_of_lt_of_le hr_pos hrs
    let j : ℕ := Nat.floor (Real.log (1 / sstar) / Real.log 2)
    let k : ℕ := Nat.floor (Real.log (1 / rstar) / Real.log 2)
    have hsnap_s := dyadic_snap hs_pos hs1
    have hsnap_r := dyadic_snap hr_pos (hrs.trans hs1)
    have hjk_le : j ≤ k := by
      apply Nat.floor_mono
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine div_le_div_of_nonneg_right (Real.log_le_log (one_div_pos.mpr hs_pos) ?_) hlog2.le
      exact one_div_le_one_div_of_le hr_pos hrs
    have hk_le_K : k ≤ K := by
      have hδle_r : δ < rstar := lt_of_le_of_lt
        (by simpa using Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 hαle) hr_gt
      have h1div : 1 / rstar < 1 / δ := one_div_lt_one_div_of_lt hδpos hδle_r
      have hlog_lt : Real.log (1 / rstar) < Real.log (1 / δ) :=
        Real.log_lt_log (one_div_pos.mpr hr_pos) h1div
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hlog_nn : 0 ≤ Real.log (1 / rstar) := Real.log_nonneg ((one_le_div hr_pos).mpr (hrs.trans hs1))
      have hdiv_lt : Real.log (1 / rstar) / Real.log 2 ≤ 2 * Real.log (1 / δ) := by
        rw [div_le_iff₀ (by linarith only [hlog2_gt])]
        nlinarith only [hlog_lt, hlog2_gt, hlog_nn]
      have hk_leR : (k : ℝ) ≤ (K : ℝ) := by
        have hfl : (k : ℝ) ≤ Real.log (1 / rstar) / Real.log 2 := Nat.floor_le (by positivity)
        have hceil : 2 * Real.log (1 / δ) ≤ (Nat.ceil (2 * Real.log (1 / δ)) : ℝ) := Nat.le_ceil _
        dsimp [K]; push_cast; linarith only [hfl, hdiv_lt, hceil]
      exact_mod_cast hk_leR
    have hjk_mem : (j, k) ∈ Pairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hjk_le, hr_gt.le.trans hsnap_r.1⟩
    obtain ⟨_, _, _, harea, hcov, _⟩ := hnet_spec (j, k) hjk_mem
    obtain ⟨i, hi⟩ := hcov Ustar
    refine Set.mem_iUnion₂.mpr ⟨(j, k), hjk_mem, Set.mem_iUnion.mpr ⟨i, hxV, ?_⟩⟩
    -- Prove the triple bound at x for (j, k, i)
    let Ti := T.filter fun p => |(UF (j, k) i (p.1 : Space 3)) 1| ≤ sF (j, k) ∧ |(UF (j, k) i (p.1 : Space 3)) 2| ≤ rF (j, k)
    let A' := A.filter fun p => |(Ustar (p.1 : Space 3)) 1| ≤ sstar ∧ |(Ustar (p.1 : Space 3)) 2| ≤ rstar
    let Ai := Ti.filter fun p => x ∈ tb p
    have hA'_sub_Ai : A' ⊆ Ai := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := hi p.1 (h1.2.1.trans hsnap_s.1) (h1.2.2.trans hsnap_r.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2.1, h3⟩, h2.2⟩
    have hthr_le : c₀ * sF (j, k) * rF (j, k) ≤ (1 / 200 : ℝ) * sstar * rstar := by
      have hs0_lt : (1 / 2 : ℝ) ^ j < 2 * sstar := by
        have h := hsnap_s.2; rw [pow_succ] at h; linarith only [h]
      have hr0_lt : (1 / 2 : ℝ) ^ k < 2 * rstar := by
        have h := hsnap_r.2; rw [pow_succ] at h; linarith only [h]
      have hprod_lt : ((1 / 2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ k) ≤ (2 * sstar) * (2 * rstar) :=
        mul_le_mul hs0_lt.le hr0_lt.le (by positivity) (by linarith only [hs_pos])
      dsimp only at harea
      calc c₀ * sF (j, k) * rF (j, k)
          = c₀ * (sF (j, k) * rF (j, k)) := by ring
        _ ≤ c₀ * (1536 * 64 * ((1 / 2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left harea (by dsimp [c₀]; positivity)
        _ = (c₀ * (1536 * 64)) * (((1 / 2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ k)) := by ring
        _ ≤ (c₀ * (1536 * 64)) * ((2 * sstar) * (2 * rstar)) :=
            mul_le_mul_of_nonneg_left hprod_lt (by dsimp [c₀]; positivity)
        _ = (1 / 200 : ℝ) * sstar * rstar := by dsimp [c₀]; ring
    have htriple_sub :
        ((A' ×ˢ (A' ×ˢ A')).filter fun t =>
          (1 / 200 : ℝ) * sstar * rstar ≤
            |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|) ⊆
        ((Ai ×ˢ (Ai ×ˢ Ai)).filter fun t =>
          c₀ * sF (j, k) * rF (j, k) ≤
            |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|) := by
      intro t ht
      have h1 := Finset.mem_filter.mp ht
      have h2 := Finset.mem_product.mp h1.1
      have h3 := Finset.mem_product.mp h2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA'_sub_Ai h2.1,
        Finset.mem_product.mpr ⟨hA'_sub_Ai h3.1, hA'_sub_Ai h3.2⟩⟩, hthr_le.trans h1.2⟩
    have hcard_mono :
        (((A' ×ˢ (A' ×ˢ A')).filter fun t =>
          (1 / 200 : ℝ) * sstar * rstar ≤
            |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) ≤
        (((Ai ×ˢ (Ai ×ˢ Ai)).filter fun t =>
          c₀ * sF (j, k) * rF (j, k) ≤
            |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card htriple_sub)
    have hreal_bound : (A.card : ℝ) ^ 3 ≤
        C₂ * L ^ 2 *
          (((Ai ×ˢ (Ai ×ˢ Ai)).filter fun t =>
            c₀ * sF (j, k) * rF (j, k) ≤
              |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ) :=
      htriple_real.trans (mul_le_mul_of_nonneg_left hcard_mono (by positivity))
    have hENN := ENNReal.ofReal_le_ofReal hreal_bound
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity : 0 ≤ C₂ * L ^ 2), ENNReal.ofReal_natCast] at hENN
    have hf_eq : f x = (A.card : ℝ≥0∞) := indicator_sum_eq_card δ T x
    have hg_eq : (∑ p ∈ Ti, ∑ q ∈ Ti, ∑ w ∈ Ti,
        if c₀ * sF (j, k) * rF (j, k) ≤
          |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
        then (tb p).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb q).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tb w).indicator (1 : Space 3 → ℝ≥0∞) x
        else 0) =
      (((Ai ×ˢ (Ai ×ˢ Ai)).filter fun t =>
        c₀ * sF (j, k) * rF (j, k) ≤
          |Matrix.det ![(t.1.1 : Space 3).ofLp, (t.2.1.1 : Space 3).ofLp, (t.2.2.1 : Space 3).ofLp]|).card : ℝ≥0∞) :=
      triple_indicator_sum_eq_card δ (c₀ * sF (j, k) * rF (j, k)) Ti x
    rw [hf_eq, hg_eq]
    exact hENN
  -- Mass pigeonholing over Pairs
  have hmass_sum : ∫⁻ x in V, f x ≤ ∑ jk ∈ Pairs, ∑ i : Fin (NF jk), ∫⁻ x in WF jk i, f x := by
    calc ∫⁻ x in V, f x
        ≤ ∫⁻ x in (⋃ jk ∈ Pairs, ⋃ i : Fin (NF jk), WF jk i), f x := lintegral_mono_set hV_cov
      _ ≤ ∑ jk ∈ Pairs, ∫⁻ x in (⋃ i : Fin (NF jk), WF jk i), f x :=
          lintegral_biUnion_finset_le Pairs (fun jk => ⋃ i : Fin (NF jk), WF jk i) f
      _ ≤ ∑ jk ∈ Pairs, ∑ i : Fin (NF jk), ∫⁻ x in WF jk i, f x := by
          refine Finset.sum_le_sum fun jk _ => ?_
          have hunion : (⋃ i : Fin (NF jk), WF jk i) = ⋃ i ∈ (Finset.univ : Finset (Fin (NF jk))), WF jk i := by
            ext x; simp
          rw [hunion]
          exact lintegral_biUnion_finset_le Finset.univ (WF jk) f
  obtain ⟨jk_star, hjk_star_mem, hjk_star_max⟩ :=
    Finset.exists_max_image Pairs (fun jk => ∑ i : Fin (NF jk), ∫⁻ x in WF jk i, f x) hPairs_ne
  obtain ⟨hr_ge, hrs, hs1, _, _, hov⟩ := hnet_spec jk_star hjk_star_mem
  refine ⟨sF jk_star, rF jk_star, NF jk_star, UF jk_star, WF jk_star, hr_ge, hrs, hs1,
    fun i => hWF_meas jk_star i, fun p _ => hov p.1, fun i x hx => hx.2, ?_⟩
  have hsum_le : ∑ jk ∈ Pairs, ∑ i : Fin (NF jk), ∫⁻ x in WF jk i, f x ≤
      (Pairs.card : ℝ≥0∞) * ∑ i : Fin (NF jk_star), ∫⁻ x in WF jk_star i, f x := by
    calc ∑ jk ∈ Pairs, ∑ i : Fin (NF jk), ∫⁻ x in WF jk i, f x
        ≤ ∑ _jk ∈ Pairs, ∑ i : Fin (NF jk_star), ∫⁻ x in WF jk_star i, f x :=
          Finset.sum_le_sum fun jk hjk => hjk_star_max jk hjk
      _ = (Pairs.card : ℝ≥0∞) * ∑ i : Fin (NF jk_star), ∫⁻ x in WF jk_star i, f x := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_ENN : (Pairs.card : ℝ≥0∞) ≤ ENNReal.ofReal (C₂ * L ^ 2) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hPairs_card
  exact hmass_sum.trans (hsum_le.trans (by gcongr))

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.solution_body
