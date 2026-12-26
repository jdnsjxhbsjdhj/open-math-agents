import OMAReductions.R_mo_364543_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.P_mo_364543_R1_H1

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_ne_zero {a b : E} (h : a ≠ b) : direction a b ≠ 0 := by
  intro h0
  have h1 := direction_norm_eq_one h
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma direction_swap (a b : E) : direction b a = -direction a b := by
  simp only [direction]
  rw [← neg_sub b a, norm_neg, smul_neg]

private lemma noSelfIntersection_of_length_le_two {γ : List E} (h : γ.length ≤ 2) :
    NoSelfIntersection γ := by
  constructor
  · intro i hi; omega
  · intro i j hi hj hij; omega

private lemma mem_zip_tail_ne {γ : List E} (hγ : IsRope γ) {p : E × E} (hp : p ∈ γ.zip γ.tail) :
    p.1 ≠ p.2 := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  have hlen : (γ.zip γ.tail).length = γ.length - 1 := by
    simp [List.length_zip, List.length_tail]
  have hi1 : i + 1 < γ.length := by omega
  have hget : (γ.zip γ.tail)[i]'hi = (γ[i]'(by omega), γ[i + 1]'hi1) := by
    simp [List.getElem_zip, List.getElem_tail]
  rw [hget]
  exact hγ i hi1

private lemma mem_left_of_mem_zip_tail {γ : List E} {p : E × E} (hp : p ∈ γ.zip γ.tail) :
    p.1 ∈ γ :=
  (List.of_mem_zip hp).1

private lemma mem_right_of_mem_zip_tail {γ : List E} {p : E × E} (hp : p ∈ γ.zip γ.tail) :
    p.2 ∈ γ :=
  List.mem_of_mem_tail (List.of_mem_zip hp).2

private lemma exists_edge_of_mem {γ : List E} (hlen : 2 ≤ γ.length) {z : E} (hz : z ∈ γ) :
    ∃ p ∈ γ.zip γ.tail, p.1 = z ∨ p.2 = z := by
  rw [List.mem_iff_getElem] at hz
  rcases hz with ⟨i, hi, rfl⟩
  by_cases hi1 : i + 1 < γ.length
  · have hzi : i < (γ.zip γ.tail).length := by
      simp [List.length_zip, List.length_tail]; omega
    refine ⟨(γ.zip γ.tail)[i]'hzi, List.getElem_mem hzi, Or.inl ?_⟩
    simp [List.getElem_zip]
  · have hip : 0 < i := by omega
    have hzi : i - 1 < (γ.zip γ.tail).length := by
      simp [List.length_zip, List.length_tail]; omega
    refine ⟨(γ.zip γ.tail)[i - 1]'hzi, List.getElem_mem hzi, Or.inr ?_⟩
    simp [List.getElem_zip, List.getElem_tail, show i - 1 + 1 = i by omega]

private lemma inner_force_eq_sum (v : E) (γ : List E) (z : E) :
    @inner ℝ E _ v (force γ z) =
      ((γ.zip γ.tail).map fun p =>
        (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ v (direction p.1 p.2))).sum := by
  simp only [force]
  have h := map_list_sum (innerSL ℝ v)
    ((γ.zip γ.tail).map fun p =>
      ((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) • direction p.1 p.2)
  rw [List.map_map] at h
  simpa [Function.comp_def, innerSL_apply_apply, inner_smul_right] using h

private lemma two_mul_inner_sub_eq (x y : E) :
    2 * @inner ℝ E _ x (x - y) = ‖x‖ ^ 2 + ‖x - y‖ ^ 2 - ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * @inner ℝ E _ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have h2 : @inner ℝ E _ x (x - y) = ‖x‖ ^ 2 - @inner ℝ E _ x y := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

private lemma edge_inner_pos_of_norm_le {c z y : E} (hne : z ≠ y) (hle : ‖y - c‖ ≤ ‖z - c‖) :
    0 < @inner ℝ E _ (z - c) (direction y z) := by
  have hnorm : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsub : (z - c) - (y - c) = z - y := by abel
  have h2 := two_mul_inner_sub_eq (z - c) (y - c)
  rw [hsub] at h2
  have hsq : ‖y - c‖ ^ 2 ≤ ‖z - c‖ ^ 2 := by
    nlinarith [norm_nonneg (y - c), norm_nonneg (z - c)]
  have hpos_in : 0 < @inner ℝ E _ (z - c) (z - y) := by nlinarith [sq_pos_of_pos hnorm]
  simp only [direction, inner_smul_right]
  exact mul_pos (inv_pos.mpr hnorm) hpos_in

private lemma list_sum_pos_of_nonneg_of_exists_pos {l : List ℝ}
    (hnn : ∀ x ∈ l, 0 ≤ x) (hpos : ∃ x ∈ l, 0 < x) : 0 < l.sum := by
  induction l with
  | nil => rcases hpos with ⟨_, hx, _⟩; cases hx
  | cons a as ih =>
    simp only [List.sum_cons]
    rcases hpos with ⟨x, hx, hxp⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hsum : 0 ≤ as.sum := List.sum_nonneg (fun y hy => hnn y (List.mem_cons_of_mem _ hy))
      linarith
    · have ha : 0 ≤ a := hnn a (List.mem_cons_self)
      have hih := ih (fun y hy => hnn y (List.mem_cons_of_mem _ hy)) ⟨x, hmem, hxp⟩
      linarith

private lemma ball_extremum_force_pos {γ' : List E} (hγ' : IsRope γ') (hlen : 2 ≤ γ'.length)
    (c z : E) (hz : z ∈ γ') (hmax : ∀ x ∈ γ', ‖x - c‖ ≤ ‖z - c‖) :
    0 < @inner ℝ E _ (z - c) (force γ' z) := by
  rw [inner_force_eq_sum]
  apply list_sum_pos_of_nonneg_of_exists_pos
  · intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨p, hp, rfl⟩
    have hpne : p.1 ≠ p.2 := mem_zip_tail_ne hγ' hp
    by_cases h2 : z = p.2
    · have h1 : z ≠ p.1 := by rw [h2]; exact hpne.symm
      simp only [if_pos h2, if_neg h1, sub_zero, one_mul]
      rw [← h2]
      exact le_of_lt (edge_inner_pos_of_norm_le h1 (hmax p.1 (mem_left_of_mem_zip_tail hp)))
    · by_cases h1 : z = p.1
      · simp only [if_neg h2, if_pos h1, zero_sub, neg_mul, one_mul]
        rw [← h1, direction_swap p.2 z, inner_neg_right, neg_neg]
        exact le_of_lt (edge_inner_pos_of_norm_le h2 (hmax p.2 (mem_right_of_mem_zip_tail hp)))
      · simp [h1, h2]
  · obtain ⟨p, hp, hinc⟩ := exists_edge_of_mem hlen hz
    refine ⟨((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
        @inner ℝ E _ (z - c) (direction p.1 p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    have hpne : p.1 ≠ p.2 := mem_zip_tail_ne hγ' hp
    rcases hinc with h1 | h2
    · have h2 : z ≠ p.2 := by rw [← h1]; exact hpne
      simp only [if_neg h2, if_pos h1.symm, zero_sub, neg_mul, one_mul]
      rw [h1, direction_swap p.2 z, inner_neg_right, neg_neg]
      exact edge_inner_pos_of_norm_le h2 (hmax p.2 (mem_right_of_mem_zip_tail hp))
    · have h1 : z ≠ p.1 := by rw [← h2]; exact hpne.symm
      simp only [if_pos h2.symm, if_neg h1, sub_zero, one_mul]
      rw [h2]
      exact edge_inner_pos_of_norm_le h1 (hmax p.1 (mem_left_of_mem_zip_tail hp))

private lemma length_le_one_of_force_zero {γ' : List E} (hγ' : IsRope γ')
    (hf : ∀ z, force γ' z = 0) : γ'.length ≤ 1 := by
  by_contra hlt
  have hlen : 2 ≤ γ'.length := by omega
  have hne : γ'.toFinset.Nonempty := by
    refine ⟨γ'[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  obtain ⟨z, hz_mem, hmax⟩ := Finset.exists_max_image γ'.toFinset (fun x => ‖x - (0 : E)‖) hne
  have hpos := ball_extremum_force_pos hγ' hlen 0 z (List.mem_toFinset.mp hz_mem)
    (fun x hx => hmax x (List.mem_toFinset.mpr hx))
  rw [hf z, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

private lemma force_two_eq {a b : E} (hab : a ≠ b) (z : E) :
    force [a, b] z = ((if z = b then (1 : ℝ) else 0) - if z = a then 1 else 0) • direction a b := by
  simp [force]

private lemma mem_of_force_ne_zero {γ' : List E} {z : E} (h : force γ' z ≠ 0) : z ∈ γ' := by
  by_contra hnot
  apply h
  simp only [force]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩
  have h1 : z ≠ p.1 := fun heq => hnot (heq ▸ mem_left_of_mem_zip_tail hp)
  have h2 : z ≠ p.2 := fun heq => hnot (heq ▸ mem_right_of_mem_zip_tail hp)
  simp [h1, h2]

private lemma mem_ball_of_force_two {a b : E} {γ' : List E} (hab : a ≠ b) (hγ' : IsRope γ')
    (hf : force [a, b] = force γ') :
    ∀ x ∈ γ', ‖x - (2 : ℝ)⁻¹ • (a + b)‖ ≤ ‖a - (2 : ℝ)⁻¹ • (a + b)‖ := by
  set m : E := (2 : ℝ)⁻¹ • (a + b)
  have hlen : 2 ≤ γ'.length := by
    by_contra hlt
    have hle1 : γ'.length ≤ 1 := by omega
    have hfz : force γ' b = 0 := by
      cases γ' with
      | nil => simp [force]
      | cons x xs =>
        cases xs with
        | nil => simp [force]
        | cons y ys => simp at hle1
    have hfb : force [a, b] b = direction a b := by
      rw [force_two_eq hab]; simp [hab.symm]
    rw [hf] at hfb
    exact direction_ne_zero hab (hfb.symm.trans hfz)
  have hne : γ'.toFinset.Nonempty :=
    ⟨γ'[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  obtain ⟨z, hz_mem, hmax⟩ := Finset.exists_max_image γ'.toFinset (fun x => ‖x - m‖) hne
  intro x hx
  have hxz : ‖x - m‖ ≤ ‖z - m‖ := hmax x (List.mem_toFinset.mpr hx)
  by_contra hgt
  have hzm : ‖a - m‖ < ‖z - m‖ := lt_of_lt_of_le (not_le.mp hgt) hxz
  have hbm : ‖b - m‖ = ‖a - m‖ := by
    have : b - m = -(a - m) := by
      dsimp only [m]
      module
    rw [this, norm_neg]
  have hza : z ≠ a := by intro heq; rw [heq] at hzm; exact lt_irrefl _ hzm
  have hzb : z ≠ b := by intro heq; rw [heq, hbm] at hzm; exact lt_irrefl _ hzm
  have hfz : force γ' z = 0 := by
    rw [← hf, force_two_eq hab]
    simp [hza, hzb]
  have hpos := ball_extremum_force_pos hγ' hlen m z (List.mem_toFinset.mp hz_mem)
    (fun y hy => hmax y (List.mem_toFinset.mpr hy))
  rw [hfz, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

private lemma mem_line_of_force_two {a b : E} {γ' : List E} (hab : a ≠ b) (hγ' : IsRope γ')
    (hf : force [a, b] = force γ') :
    ∀ x ∈ γ', (x - a) - @inner ℝ E _ (x - a) (direction a b) • direction a b = 0 := by
  set u : E := direction a b
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one hab
  have hu_sq : @inner ℝ E _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  set P : E → E := fun x => (x - a) - @inner ℝ E _ (x - a) u • u
  have hPa : P a = 0 := by simp [P]
  have hPb : P b = 0 := by
    have hba : b - a = ‖b - a‖ • u := by
      have hne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
      simp only [u, direction, smul_smul, mul_inv_cancel₀ hne, one_smul]
    dsimp only [P]
    rw [hba, inner_smul_left, RCLike.conj_to_real, hu_sq, mul_one, sub_self]
  have hP_orth : ∀ w : E, @inner ℝ E _ (P w) u = 0 := by
    intro w
    simp only [P, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu_sq, mul_one, sub_self]
  have hP_inner : ∀ w y : E, @inner ℝ E _ (P w) (w - y) = @inner ℝ E _ (P w) (P w - P y) := by
    intro w y
    have hdiff : (w - y) - (P w - P y) = @inner ℝ E _ (w - y) u • u := by
      simp only [P]
      have : @inner ℝ E _ (w - a) u - @inner ℝ E _ (y - a) u = @inner ℝ E _ (w - y) u := by
        rw [← inner_sub_left]; congr 1; abel
      rw [← this]
      module
    have horth : @inner ℝ E _ (P w) ((w - y) - (P w - P y)) = 0 := by
      rw [hdiff, inner_smul_right, hP_orth w, mul_zero]
    rw [inner_sub_right] at horth
    linarith
  have hb_mem : b ∈ γ' := by
    apply mem_of_force_ne_zero
    rw [← hf, force_two_eq hab]
    simp only [↓reduceIte, if_neg hab.symm, sub_zero, one_smul]
    exact direction_ne_zero hab
  have hne : γ'.toFinset.Nonempty := ⟨b, List.mem_toFinset.mpr hb_mem⟩
  obtain ⟨z0, hz0_mem, hmax⟩ := Finset.exists_max_image γ'.toFinset (fun x => ‖P x‖) hne
  have hmax_all : ∀ x ∈ γ', ‖P x‖ ≤ ‖P z0‖ := fun x hx => hmax x (List.mem_toFinset.mpr hx)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨x0, hx0, hPx0⟩
  have hPz0_pos : 0 < ‖P z0‖ := lt_of_lt_of_le (norm_pos_iff.mpr hPx0) (hmax_all x0 hx0)
  -- Any vertex w in γ' with P w = P z0 has all its adjacent vertices y also satisfying P y = P z0
  have hprop_adj : ∀ (w : E), w ∈ γ' → P w = P z0 →
      ∀ (p : E × E), p ∈ γ'.zip γ'.tail → (p.1 = w → P p.2 = P z0) ∧ (p.2 = w → P p.1 = P z0) := by
    intro w hw hPw
    have hwa : w ≠ a := by
      intro heq; rw [heq, hPa] at hPw; rw [← hPw, norm_zero] at hPz0_pos; exact lt_irrefl 0 hPz0_pos
    have hwb : w ≠ b := by
      intro heq; rw [heq, hPb] at hPw; rw [← hPw, norm_zero] at hPz0_pos; exact lt_irrefl 0 hPz0_pos
    have hfw : force γ' w = 0 := by
      rw [← hf, force_two_eq hab]; simp [hwa, hwb]
    have hsum0 : @inner ℝ E _ (P w) (force γ' w) = 0 := by rw [hfw, inner_zero_right]
    rw [inner_force_eq_sum] at hsum0
    have hterm_nn : ∀ p ∈ γ'.zip γ'.tail,
        0 ≤ ((if w = p.2 then (1 : ℝ) else 0) - if w = p.1 then 1 else 0) *
          @inner ℝ E _ (P w) (direction p.1 p.2) := by
      intro p hp
      have hpne := mem_zip_tail_ne hγ' hp
      by_cases h2 : w = p.2
      · have h1 : w ≠ p.1 := by rw [h2]; exact hpne.symm
        simp only [if_pos h2, if_neg h1, sub_zero, one_mul]
        rw [← h2, direction, inner_smul_right, hP_inner w p.1]
        have h2in := two_mul_inner_sub_eq (P w) (P p.1)
        have hle := hmax_all p.1 (mem_left_of_mem_zip_tail hp)
        rw [← hPw] at hle
        have hsq : ‖P p.1‖ ^ 2 ≤ ‖P w‖ ^ 2 := by nlinarith [norm_nonneg (P p.1), norm_nonneg (P w)]
        have hin_nn : 0 ≤ @inner ℝ E _ (P w) (P w - P p.1) := by nlinarith [sq_nonneg ‖P w - P p.1‖]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hin_nn
      · by_cases h1 : w = p.1
        · simp only [if_neg h2, if_pos h1, zero_sub, neg_mul, one_mul]
          rw [← h1, direction_swap p.2 w, inner_neg_right, neg_neg, direction, inner_smul_right,
            hP_inner w p.2]
          have h2in := two_mul_inner_sub_eq (P w) (P p.2)
          have hle := hmax_all p.2 (mem_right_of_mem_zip_tail hp)
          rw [← hPw] at hle
          have hsq : ‖P p.2‖ ^ 2 ≤ ‖P w‖ ^ 2 := by nlinarith [norm_nonneg (P p.2), norm_nonneg (P w)]
          have hin_nn : 0 ≤ @inner ℝ E _ (P w) (P w - P p.2) := by nlinarith [sq_nonneg ‖P w - P p.2‖]
          exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hin_nn
        · simp [h1, h2]
    intro p hp
    have hpne := mem_zip_tail_ne hγ' hp
    have hterm_zero : ((if w = p.2 then (1 : ℝ) else 0) - if w = p.1 then 1 else 0) *
        @inner ℝ E _ (P w) (direction p.1 p.2) = 0 := by
      by_contra hne0
      have hpos : 0 < ((if w = p.2 then (1 : ℝ) else 0) - if w = p.1 then 1 else 0) *
          @inner ℝ E _ (P w) (direction p.1 p.2) :=
        lt_of_le_of_ne (hterm_nn p hp) (Ne.symm hne0)
      have hspos := list_sum_pos_of_nonneg_of_exists_pos
        (fun r hr => by rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩; exact hterm_nn q hq)
        ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hpos⟩
      linarith
    constructor
    · intro h1
      have h2 : w ≠ p.2 := by rw [← h1]; exact hpne
      simp only [if_neg h2, if_pos h1.symm, zero_sub, neg_mul, one_mul] at hterm_zero
      rw [h1, direction_swap p.2 w, inner_neg_right, neg_neg, direction, inner_smul_right,
        hP_inner w p.2] at hterm_zero
      have hnorm_pos : 0 < ‖w - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
      have hin0 : @inner ℝ E _ (P w) (P w - P p.2) = 0 :=
        (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (inv_pos.mpr hnorm_pos))
      have h2in := two_mul_inner_sub_eq (P w) (P p.2)
      have hle := hmax_all p.2 (mem_right_of_mem_zip_tail hp)
      rw [← hPw] at hle
      have hsq : ‖P p.2‖ ^ 2 ≤ ‖P w‖ ^ 2 := by nlinarith [norm_nonneg (P p.2), norm_nonneg (P w)]
      have hdiff0 : ‖P w - P p.2‖ = 0 := by nlinarith [norm_nonneg (P w - P p.2)]
      have heq := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
      rw [← heq, hPw]
    · intro h2
      have h1 : w ≠ p.1 := by rw [← h2]; exact hpne.symm
      simp only [if_pos h2.symm, if_neg h1, sub_zero, one_mul] at hterm_zero
      rw [h2, direction, inner_smul_right, hP_inner w p.1] at hterm_zero
      have hnorm_pos : 0 < ‖w - p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
      have hin0 : @inner ℝ E _ (P w) (P w - P p.1) = 0 :=
        (mul_eq_zero.mp hterm_zero).resolve_left (ne_of_gt (inv_pos.mpr hnorm_pos))
      have h2in := two_mul_inner_sub_eq (P w) (P p.1)
      have hle := hmax_all p.1 (mem_left_of_mem_zip_tail hp)
      rw [← hPw] at hle
      have hsq : ‖P p.1‖ ^ 2 ≤ ‖P w‖ ^ 2 := by nlinarith [norm_nonneg (P p.1), norm_nonneg (P w)]
      have hdiff0 : ‖P w - P p.1‖ = 0 := by nlinarith [norm_nonneg (P w - P p.1)]
      have heq := sub_eq_zero.mp (norm_eq_zero.mp hdiff0)
      rw [← heq, hPw]
  -- Propagate P γ'[i] = P z0 across all indices of γ'
  have hstep : ∀ (i : ℕ) (hi : i + 1 < γ'.length),
      (P γ'[i] = P z0 → P γ'[i + 1] = P z0) ∧ (P γ'[i + 1] = P z0 → P γ'[i] = P z0) := by
    intro i hi
    have hzi : i < (γ'.zip γ'.tail).length := by
      simp [List.length_zip, List.length_tail]; omega
    have hmem : (γ'[i]'(by omega), γ'[i + 1]'hi) ∈ γ'.zip γ'.tail := by
      have hget : (γ'.zip γ'.tail)[i]'hzi = (γ'[i]'(by omega), γ'[i + 1]'hi) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [← hget]
      exact List.getElem_mem hzi
    exact ⟨fun h => (hprop_adj γ'[i] (List.getElem_mem _) h _ hmem).1 rfl,
           fun h => (hprop_adj γ'[i + 1] (List.getElem_mem _) h _ hmem).2 rfl⟩
  obtain ⟨i0, hi0, hzi0⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz0_mem)
  have hP_all : ∀ (j : ℕ) (hj : j < γ'.length), P γ'[j] = P z0 := by
    have hright : ∀ d : ℕ, ∀ (h : i0 + d < γ'.length), P γ'[i0 + d] = P z0 := by
      intro d
      induction d with
      | zero => intro _; simpa using congrArg P hzi0
      | succ d ih =>
        intro h
        exact (hstep (i0 + d) h).1 (ih (by omega))
    have hleft : ∀ d : ℕ, d ≤ i0 → P (γ'[i0 - d]'(by omega)) = P z0 := by
      intro d
      induction d with
      | zero => intro _; simpa using congrArg P hzi0
      | succ d ih =>
        intro hd
        have h1 := (hstep (i0 - (d + 1)) (by omega)).2
        have heq : i0 - (d + 1) + 1 = i0 - d := by omega
        exact h1 (by simpa only [heq] using ih (by omega))
    intro j hj
    by_cases hle : i0 ≤ j
    · have := hright (j - i0) (by omega)
      simpa only [show i0 + (j - i0) = j by omega] using this
    · have := hleft (i0 - j) (by omega)
      simpa only [show i0 - (i0 - j) = j by omega] using this
  have hPb_all : ∀ x ∈ γ', P x = P z0 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    exact hP_all j hj
  have hPb_eq : P b = P z0 := hPb_all b hb_mem
  rw [hPb] at hPb_eq
  rw [← hPb_eq, norm_zero] at hPz0_pos
  exact lt_irrefl 0 hPz0_pos

private lemma cut_count_contradiction {a b : E} {γ' : List E}
    (hab : a ≠ b) (hγ' : IsRope γ')
    (hred : ∀ (i : ℕ) (h : i + 2 < γ'.length),
      direction γ'[i] γ'[i + 1] ≠ direction γ'[i + 1] γ'[i + 2])
    (hf : force [a, b] = force γ') : γ'.length ≤ 2 := by
  set u : E := direction a b
  have hu1 : ‖u‖ = 1 := direction_norm_eq_one hab
  have hu_sq : @inner ℝ E _ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  set L : ℝ := ‖b - a‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  set s : E → ℝ := fun x => @inner ℝ E _ (x - a) u
  have hline := mem_line_of_force_two hab hγ' hf
  have hball := mem_ball_of_force_two hab hγ' hf
  have hcoord : ∀ x ∈ γ', x - a = s x • u := fun x hx => sub_eq_zero.mp (hline x hx)
  have hbounds : ∀ x ∈ γ', 0 ≤ s x ∧ s x ≤ L := by
    intro x hx
    have hxm : x - (2 : ℝ)⁻¹ • (a + b) = (s x - L / 2) • u := by
      have hba : b - a = L • u := by
        simp only [u, L, direction, smul_smul, mul_inv_cancel₀ (ne_of_gt hL), one_smul]
      have h1 : x - (2 : ℝ)⁻¹ • (a + b) = (x - a) - (2 : ℝ)⁻¹ • (b - a) := by module
      rw [h1, hcoord x hx, hba, smul_smul, ← sub_smul]
      congr 1; ring
    have ham : a - (2 : ℝ)⁻¹ • (a + b) = (-(L / 2)) • u := by
      have hba : b - a = L • u := by
        simp only [u, L, direction, smul_smul, mul_inv_cancel₀ (ne_of_gt hL), one_smul]
      have h1 : a - (2 : ℝ)⁻¹ • (a + b) = -((2 : ℝ)⁻¹ • (b - a)) := by module
      rw [h1, hba, smul_smul, ← neg_smul]
      congr 1; ring
    have hb := hball x hx
    rw [hxm, ham, norm_smul, norm_smul, hu1, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < L / 2)] at hb
    rw [abs_le] at hb
    constructor <;> linarith
  have hdir_sign : ∀ x ∈ γ', ∀ y ∈ γ', x ≠ y →
      (s x < s y → direction x y = u) ∧ (s y < s x → direction x y = -u) := by
    intro x hx y hy hxy
    have hdiff : y - x = (s y - s x) • u := by
      have : y - x = (y - a) - (x - a) := by abel
      rw [this, hcoord y hy, hcoord x hx, ← sub_smul]
    constructor
    · intro hlt
      have hpos : 0 < s y - s x := sub_pos.mpr hlt
      simp only [direction, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu1, mul_one,
        smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
    · intro hlt
      have hpos : 0 < s x - s y := sub_pos.mpr hlt
      have hdiff' : y - x = -((s x - s y) • u) := by rw [hdiff, ← neg_smul]; congr 1; ring
      simp only [direction, hdiff', norm_neg, smul_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hpos, hu1, mul_one, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
  have hs_ne : ∀ x ∈ γ', ∀ y ∈ γ', x ≠ y → s x ≠ s y := by
    intro x hx y hy hxy heq
    apply hxy
    have h1 : y - x = 0 := by
      have : y - x = (y - a) - (x - a) := by abel
      rw [this, hcoord y hy, hcoord x hx, heq, sub_self]
    exact (sub_eq_zero.mp h1).symm
  by_contra hlen_gt
  have hlen3 : 3 ≤ γ'.length := by omega
  set x0 := γ'[0]'(by omega)
  set x1 := γ'[1]'(by omega)
  set x2 := γ'[2]'(by omega)
  have hx0 : x0 ∈ γ' := List.getElem_mem _
  have hx1 : x1 ∈ γ' := List.getElem_mem _
  have hx2 : x2 ∈ γ' := List.getElem_mem _
  have h01 : x0 ≠ x1 := hγ' 0 (by omega)
  have h12 : x1 ≠ x2 := hγ' 1 (by omega)
  have hd01_ne : direction x0 x1 ≠ direction x1 x2 := hred 0 (by omega)
  have hne01 : s x0 ≠ s x1 := hs_ne x0 hx0 x1 hx1 h01
  have hne12 : s x1 ≠ s x2 := hs_ne x1 hx1 x2 hx2 h12
  -- Either s x0 < s x1 and s x2 < s x1, or s x1 < s x0 and s x1 < s x2
  have hturn : (s x0 < s x1 ∧ s x2 < s x1) ∨ (s x1 < s x0 ∧ s x1 < s x2) := by
    rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01
    · rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
      · exfalso
        exact hd01_ne (((hdir_sign x0 hx0 x1 hx1 h01).1 hlt01).trans
          ((hdir_sign x1 hx1 x2 hx2 h12).1 hlt12).symm)
      · exact Or.inl ⟨hlt01, hgt12⟩
    · rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
      · exact Or.inr ⟨hgt01, hlt12⟩
      · exfalso
        exact hd01_ne (((hdir_sign x0 hx0 x1 hx1 h01).2 hgt01).trans
          ((hdir_sign x1 hx1 x2 hx2 h12).2 hgt12).symm)
  -- Pick t in (lo, hi) avoiding all s(x) for x in γ'
  have hex_t : ∃ t : ℝ, 0 < t ∧ t < L ∧ (∀ x ∈ γ', s x ≠ t) ∧
      ((s x0 < t ∧ t < s x1) ∨ (s x1 < t ∧ t < s x0)) ∧
      ((s x1 < t ∧ t < s x2) ∨ (s x2 < t ∧ t < s x1)) := by
    rcases hturn with ⟨hlt01, hlt21⟩ | ⟨hlt10, hlt12⟩
    · set lo := max (s x0) (s x2)
      have hlo_lt : lo < s x1 := max_lt hlt01 hlt21
      have hinf : (Set.Ioo lo (s x1)).Infinite := Set.Ioo_infinite hlo_lt
      have hfin : (γ'.toFinset.image s : Set ℝ).Finite := Finset.finite_toSet _
      obtain ⟨t, ht_oo, ht_not⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨t, ?_, ?_, ?_, Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) ht_oo.1, ht_oo.2⟩,
        Or.inr ⟨lt_of_le_of_lt (le_max_right _ _) ht_oo.1, ht_oo.2⟩⟩
      · exact lt_of_le_of_lt (le_trans (hbounds x0 hx0).1 (le_max_left _ _)) ht_oo.1
      · exact lt_of_lt_of_le ht_oo.2 (hbounds x1 hx1).2
      · intro x hx heq
        apply ht_not
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, heq⟩)
    · set hi := min (s x0) (s x2)
      have hlt_hi : s x1 < hi := lt_min hlt10 hlt12
      have hinf : (Set.Ioo (s x1) hi).Infinite := Set.Ioo_infinite hlt_hi
      have hfin : (γ'.toFinset.image s : Set ℝ).Finite := Finset.finite_toSet _
      obtain ⟨t, ht_oo, ht_not⟩ := (hinf.sdiff hfin).nonempty
      refine ⟨t, ?_, ?_, ?_, Or.inr ⟨ht_oo.1, lt_of_lt_of_le ht_oo.2 (min_le_left _ _)⟩,
        Or.inl ⟨ht_oo.1, lt_of_lt_of_le ht_oo.2 (min_le_right _ _)⟩⟩
      · exact lt_of_le_of_lt (hbounds x1 hx1).1 ht_oo.1
      · exact lt_of_lt_of_le ht_oo.2 (le_trans (min_le_left _ _) (hbounds x0 hx0).2)
      · intro x hx heq
        apply ht_not
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, heq⟩)
  rcases hex_t with ⟨t, ht0, htL, ht_avoid, hcross0, hcross1⟩
  set S : Finset E := γ'.toFinset.filter (fun z => t < s z)
  -- LHS: sum over z in S of <u, force γ' z> = 1
  have hLHS : ∑ z ∈ S, @inner ℝ E _ u (force γ' z) = 1 := by
    have hb_mem : b ∈ γ' := by
      apply mem_of_force_ne_zero
      rw [← hf, force_two_eq hab]
      simp only [↓reduceIte, if_neg hab.symm, sub_zero, one_smul]
      exact direction_ne_zero hab
    have hsb : s b = L := by
      have hba : b - a = L • u := by
        simp only [u, L, direction, smul_smul, mul_inv_cancel₀ (ne_of_gt hL), one_smul]
      simp only [s, hba, inner_smul_left, RCLike.conj_to_real, hu_sq, mul_one]
    have hsa : s a = 0 := by simp [s]
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb_mem, by rw [hsb]; exact htL⟩
    rw [Finset.sum_eq_single b]
    · rw [← hf, force_two_eq hab]
      simp only [↓reduceIte, if_neg hab.symm, sub_zero, one_smul]
      exact hu_sq
    · intro z hz hzb
      rw [← hf, force_two_eq hab]
      have hza : z ≠ a := by
        intro heq
        have htz : t < s z := (Finset.mem_filter.mp hz).2
        rw [heq, hsa] at htz
        linarith
      simp [hzb, hza]
    · intro hnot; exact absurd hbS hnot
  -- RHS: swap sums to count edges crossing t
  have hRHS : ∑ z ∈ S, @inner ℝ E _ u (force γ' z) =
      ((γ'.zip γ'.tail).map fun p =>
        ∑ z ∈ S, (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ u (direction p.1 p.2))).sum := by
    simp_rw [inner_force_eq_sum]
    clear hLHS
    induction (γ'.zip γ'.tail) with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  -- Evaluate each edge's contribution
  have hedge_val : ∀ p ∈ γ'.zip γ'.tail,
      (∑ z ∈ S, (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ u (direction p.1 p.2))) =
        if (s p.1 < t ∧ t < s p.2) ∨ (s p.2 < t ∧ t < s p.1) then 1 else 0 := by
    intro p hp
    have hp1 : p.1 ∈ γ' := mem_left_of_mem_zip_tail hp
    have hp2 : p.2 ∈ γ' := mem_right_of_mem_zip_tail hp
    have hpne : p.1 ≠ p.2 := mem_zip_tail_ne hγ' hp
    have hsne : s p.1 ≠ s p.2 := hs_ne p.1 hp1 p.2 hp2 hpne
    have hsum_split :
        (∑ z ∈ S, (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ u (direction p.1 p.2))) =
        ((if p.2 ∈ S then (1 : ℝ) else 0) - (if p.1 ∈ S then 1 else 0)) *
          @inner ℝ E _ u (direction p.1 p.2) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      congr 1
      have h1 : ∀ q : E, ∑ z ∈ S, (if z = q then (1 : ℝ) else 0) = if q ∈ S then 1 else 0 := by
        intro q
        by_cases hq : q ∈ S
        · rw [if_pos hq, Finset.sum_eq_single q]
          · simp
          · intro z _ hzq; simp [hzq]
          · intro hnot; exact absurd hq hnot
        · rw [if_neg hq, Finset.sum_eq_zero]
          intro z hz
          have hzq : z ≠ q := fun heq => hq (heq ▸ hz)
          simp [hzq]
      rw [h1 p.2, h1 p.1]
    rw [hsum_split]
    have hm1 : p.1 ∈ S ↔ t < s p.1 := by
      simp [S, List.mem_toFinset.mpr hp1]
    have hm2 : p.2 ∈ S ↔ t < s p.2 := by
      simp [S, List.mem_toFinset.mpr hp2]
    have ht1 : s p.1 ≠ t := ht_avoid p.1 hp1
    have ht2 : s p.2 ≠ t := ht_avoid p.2 hp2
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hdir : @inner ℝ E _ u (direction p.1 p.2) = 1 := by
        rw [(hdir_sign p.1 hp1 p.2 hp2 hpne).1 hlt]; exact hu_sq
      rw [hdir, mul_one]
      rcases lt_or_gt_of_ne ht1 with h1lt | h1gt
      · rcases lt_or_gt_of_ne ht2 with h2lt | h2gt
        · have c1 : ¬ (p.1 ∈ S) := by rw [hm1]; linarith
          have c2 : ¬ (p.2 ∈ S) := by rw [hm2]; linarith
          rw [if_neg c2, if_neg c1, if_neg (by intro h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)]
          ring
        · have c1 : ¬ (p.1 ∈ S) := by rw [hm1]; linarith
          have c2 : p.2 ∈ S := by rw [hm2]; exact h2gt
          rw [if_pos c2, if_neg c1, if_pos (Or.inl ⟨h1lt, h2gt⟩)]
          ring
      · have h2gt : t < s p.2 := lt_trans h1gt hlt
        have c1 : p.1 ∈ S := by rw [hm1]; exact h1gt
        have c2 : p.2 ∈ S := by rw [hm2]; exact h2gt
        rw [if_pos c2, if_pos c1, if_neg (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)]
        ring
    · have hdir : @inner ℝ E _ u (direction p.1 p.2) = -1 := by
        rw [(hdir_sign p.1 hp1 p.2 hp2 hpne).2 hgt, inner_neg_right, hu_sq]
      rw [hdir]
      rcases lt_or_gt_of_ne ht2 with h2lt | h2gt
      · rcases lt_or_gt_of_ne ht1 with h1lt | h1gt
        · have c1 : ¬ (p.1 ∈ S) := by rw [hm1]; linarith
          have c2 : ¬ (p.2 ∈ S) := by rw [hm2]; linarith
          rw [if_neg c2, if_neg c1, if_neg (by intro h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)]
          ring
        · have c1 : p.1 ∈ S := by rw [hm1]; exact h1gt
          have c2 : ¬ (p.2 ∈ S) := by rw [hm2]; linarith
          rw [if_neg c2, if_pos c1, if_pos (Or.inr ⟨h2lt, h1gt⟩)]
          ring
      · have h1gt : t < s p.1 := lt_trans h2gt hgt
        have c1 : p.1 ∈ S := by rw [hm1]; exact h1gt
        have c2 : p.2 ∈ S := by rw [hm2]; exact h2gt
        rw [if_pos c2, if_pos c1, if_neg (by intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)]
        ring
  -- Now edges 0 and 1 both contribute 1, and all remaining edges contribute ≥ 0!
  have hge2 : (2 : ℝ) ≤
      ((γ'.zip γ'.tail).map fun p =>
        ∑ z ∈ S, (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ u (direction p.1 p.2))).sum := by
    have hzip_split : ∃ rest : List (E × E), γ'.zip γ'.tail = (x0, x1) :: (x1, x2) :: rest := by
      cases hγ'eq : γ' with
      | nil => simp [hγ'eq] at hlen3
      | cons a0 r0 =>
        cases r0 with
        | nil => simp [hγ'eq] at hlen3
        | cons a1 r1 =>
          cases r1 with
          | nil => simp [hγ'eq] at hlen3
          | cons a2 r2 =>
            refine ⟨(a2 :: r2).zip r2, ?_⟩
            have ha0 : a0 = x0 := by simp [x0, hγ'eq]
            have ha1 : a1 = x1 := by simp [x1, hγ'eq]
            have ha2 : a2 = x2 := by simp [x2, hγ'eq]
            simp [ha0, ha1, ha2]
    rcases hzip_split with ⟨rest, hzip_eq⟩
    have hmem0 : (x0, x1) ∈ γ'.zip γ'.tail := by rw [hzip_eq]; simp
    have hmem1 : (x1, x2) ∈ γ'.zip γ'.tail := by rw [hzip_eq]; simp
    have hv0 := hedge_val (x0, x1) hmem0
    have hv1 := hedge_val (x1, x2) hmem1
    rw [if_pos hcross0] at hv0
    rw [if_pos hcross1] at hv1
    have hrest_nn : 0 ≤ (rest.map fun p =>
        ∑ z ∈ S, (((if z = p.2 then (1 : ℝ) else 0) - if z = p.1 then 1 else 0) *
          @inner ℝ E _ u (direction p.1 p.2))).sum := by
      apply List.sum_nonneg
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      have hp' : p ∈ γ'.zip γ'.tail := by rw [hzip_eq]; simp [hp]
      rw [hedge_val p hp']
      split_ifs <;> norm_num
    rw [hzip_eq]
    simp only [List.map_cons, List.sum_cons]
    linarith
  linarith

theorem main : OMA.R_mo_364543_R1.H1 := by
  intro γ γ' hγ hγ' _hgen hred hle2 hforce
  cases hγeq : γ with
  | nil =>
    have hf0 : ∀ z, force γ' z = 0 := by
      intro z; rw [← hforce, hγeq]; simp [force]
    exact noSelfIntersection_of_length_le_two (le_trans (length_le_one_of_force_zero hγ' hf0) (by norm_num))
  | cons a r =>
    cases r with
    | nil =>
      have hf0 : ∀ z, force γ' z = 0 := by
        intro z; rw [← hforce, hγeq]; simp [force]
      exact noSelfIntersection_of_length_le_two (le_trans (length_le_one_of_force_zero hγ' hf0) (by norm_num))
    | cons b r2 =>
      cases r2 with
      | nil =>
        have hab : a ≠ b := by
          have := hγ 0 (by simp [hγeq])
          simpa [hγeq] using this
        have hf2 : force [a, b] = force γ' := by rw [← hγeq]; exact hforce
        exact noSelfIntersection_of_length_le_two (cut_count_contradiction hab hγ' hred hf2)
      | cons c r3 =>
        simp [hγeq] at hle2

end OMA.P_mo_364543_R1_H1

theorem OMA.solution : OMA.R_mo_364543_R1.H1 := OMA.P_mo_364543_R1_H1.main
