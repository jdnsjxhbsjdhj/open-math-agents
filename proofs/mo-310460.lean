import OMAStatements.S_mo_310460

namespace OMA.P_mo_310460

open OMA.S_mo_310460

private lemma fin5_cases (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

/-! ### Section 1: Exact trigonometry of `starVec` and the golden ratio `φ` -/

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def s1 : ℝ := Real.sin (2 * Real.pi / 5)
private noncomputable def s2 : ℝ := Real.sin (4 * Real.pi / 5)

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma sqrt5_bounds : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma phi_bounds : (1.618 : ℝ) < phi ∧ phi < 1.619 := by
  unfold phi
  have ⟨h1, h2⟩ := sqrt5_bounds
  constructor <;> linarith

private lemma irrational_phi : Irrational phi := by
  unfold phi
  have h5 : Irrational (Real.sqrt 5) := irrational_sqrt_ofNat_iff.mpr (by
    intro ⟨k, hk⟩
    have : k ≤ 2 := by nlinarith
    interval_cases k <;> omega)
  have h1 : Irrational ((1 : ℚ) + Real.sqrt 5) := h5.ratCast_add 1
  have h2 : Irrational (((1 : ℚ) + Real.sqrt 5) / (2 : ℚ)) := h1.div_ratCast (by norm_num)
  simpa using h2

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos θ
  have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    have h : 3 * θ = 2 * Real.pi - 2 * θ := by simp [θ]; ring
    rw [h, Real.cos_two_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfact : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hθ0 : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hc_lt1 : c < 1 := by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    rcases mul_eq_zero.mp hfact with h | h
    · linarith
    · exact h
  have hsq : (4 * c + 1) ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith
  have hpos1 : 0 ≤ 4 * c + 1 := by linarith
  have hpos2 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have heq : 4 * c + 1 = Real.sqrt 5 := by nlinarith
  linarith

private lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma s1_pos : 0 < s1 := by
  unfold s1
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

private lemma s2_pos : 0 < s2 := by
  unfold s2
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

private lemma s1_eq_phi_mul_s2 : s1 = phi * s2 := by
  have hs2 : s2 = 2 * s1 * Real.cos (2 * Real.pi / 5) := by
    unfold s2 s1
    have h : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
    rw [h, Real.sin_two_mul]
  rw [hs2, cos_two_pi_div_five]
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : (1 + Real.sqrt 5) / 2 * (2 * ((Real.sqrt 5 - 1) / 4)) = 1 := by nlinarith
  calc s1 = s1 * 1 := (mul_one s1).symm
    _ = s1 * ((1 + Real.sqrt 5) / 2 * (2 * ((Real.sqrt 5 - 1) / 4))) := by rw [hprod]
    _ = (1 + Real.sqrt 5) / 2 * (2 * s1 * ((Real.sqrt 5 - 1) / 4)) := by ring

private lemma starVec_eq_exp_ofReal (j : Fin 5) :
    starVec j = Complex.exp (↑(2 * Real.pi * (j.val : ℝ) / 5) * Complex.I) := by
  unfold starVec
  congr 1
  push_cast
  ring

private lemma starVec_re (j : Fin 5) :
    (starVec j).re = Real.cos (2 * Real.pi * (j.val : ℝ) / 5) := by
  rw [starVec_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re]

private lemma starVec_im (j : Fin 5) :
    (starVec j).im = Real.sin (2 * Real.pi * (j.val : ℝ) / 5) := by
  rw [starVec_eq_exp_ofReal, Complex.exp_ofReal_mul_I_im]

private lemma norm_starVec (j : Fin 5) : ‖starVec j‖ = 1 := by
  rw [starVec_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]

private lemma starVec_0_re : (starVec 0).re = 1 := by simp [starVec_re]
private lemma starVec_0_im : (starVec 0).im = 0 := by simp [starVec_im]

private lemma starVec_1_re : (starVec 1).re = (phi - 1) / 2 := by
  rw [starVec_re]; simp only [Fin.val_one, Nat.cast_one, mul_one]
  rw [cos_two_pi_div_five]; unfold phi; ring

private lemma starVec_1_im : (starVec 1).im = s1 := by
  rw [starVec_im]; simp [s1]

private lemma starVec_2_re : (starVec 2).re = -phi / 2 := by
  rw [starVec_re]
  have h : 2 * Real.pi * ((2 : Fin 5).val : ℝ) / 5 = 4 * Real.pi / 5 := by norm_num; ring
  rw [h, cos_four_pi_div_five]; unfold phi; ring

private lemma starVec_2_im : (starVec 2).im = s2 := by
  rw [starVec_im]
  have h : 2 * Real.pi * ((2 : Fin 5).val : ℝ) / 5 = 4 * Real.pi / 5 := by norm_num; ring
  rw [h]; rfl

private lemma starVec_3_re : (starVec 3).re = -phi / 2 := by
  rw [starVec_re]
  have h : 2 * Real.pi * ((3 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
    norm_num; ring
  rw [h, Real.cos_two_pi_sub, cos_four_pi_div_five]; unfold phi; ring

private lemma starVec_3_im : (starVec 3).im = -s2 := by
  rw [starVec_im]
  have h : 2 * Real.pi * ((3 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
    norm_num; ring
  rw [h, Real.sin_two_pi_sub]; rfl

private lemma starVec_4_re : (starVec 4).re = (phi - 1) / 2 := by
  rw [starVec_re]
  have h : 2 * Real.pi * ((4 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    norm_num; ring
  rw [h, Real.cos_two_pi_sub, cos_two_pi_div_five]; unfold phi; ring

private lemma starVec_4_im : (starVec 4).im = -s1 := by
  rw [starVec_im]
  have h : 2 * Real.pi * ((4 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
    norm_num; ring
  rw [h, Real.sin_two_pi_sub]; rfl

private lemma sum_starVec : ∑ j : Fin 5, starVec j = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.zero_re, Fin.sum_univ_five,
      starVec_0_re, starVec_1_re, starVec_2_re, starVec_3_re, starVec_4_re]
    ring
  · simp only [Complex.add_im, Complex.zero_im, Fin.sum_univ_five,
      starVec_0_im, starVec_1_im, starVec_2_im, starVec_3_im, starVec_4_im]
    ring

private lemma gridCoord_eq (γ : Fin 5 → ℝ) (j : Fin 5) (z : ℂ) :
    gridCoord γ j z = z.re * (starVec j).re + z.im * (starVec j).im + γ j := by
  unfold gridCoord
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma sum_gridCoord (γ : Fin 5 → ℝ) (z : ℂ) :
    ∑ j : Fin 5, gridCoord γ j z = ∑ j : Fin 5, γ j := by
  have h0 : ∑ j : Fin 5, (z * starRingEnd ℂ (starVec j)).re = 0 := by
    calc
      ∑ j : Fin 5, (z * starRingEnd ℂ (starVec j)).re
          = (∑ j : Fin 5, z * starRingEnd ℂ (starVec j)).re := by rw [← Complex.re_sum]
      _ = (z * starRingEnd ℂ (∑ j : Fin 5, starVec j)).re := by
          rw [← Finset.mul_sum, ← map_sum]
      _ = 0 := by rw [sum_starVec, map_zero, mul_zero, Complex.zero_re]
  simp only [gridCoord, Finset.sum_add_distrib, h0, zero_add]

private noncomputable def starDet (r s : Fin 5) : ℝ :=
  (starVec r).re * (starVec s).im - (starVec r).im * (starVec s).re

private lemma starDet_eq_sin (r s : Fin 5) :
    starDet r s = Real.sin (2 * Real.pi * ((s.val : ℝ) - (r.val : ℝ)) / 5) := by
  unfold starDet
  rw [starVec_re, starVec_im, starVec_re, starVec_im]
  have h : 2 * Real.pi * ((s.val : ℝ) - (r.val : ℝ)) / 5 =
      2 * Real.pi * (s.val : ℝ) / 5 - 2 * Real.pi * (r.val : ℝ) / 5 := by ring
  rw [h, Real.sin_sub]
  ring

private lemma starDet_ne_zero {r s : Fin 5} (h : r ≠ s) : starDet r s ≠ 0 := by
  rw [starDet_eq_sin]
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hk' : 5 * (k : ℝ) = 2 * ((s.val : ℝ) - (r.val : ℝ)) := by
    have h1 : (k : ℝ) * Real.pi = (2 * ((s.val : ℝ) - (r.val : ℝ)) / 5) * Real.pi := by
      linarith
    have h2 := mul_right_cancel₀ hpi h1
    linarith
  have hkZ : (5 * k : ℤ) = 2 * ((s.val : ℤ) - (r.val : ℤ)) := by
    exact_mod_cast hk'
  have hr : r.val < 5 := r.isLt
  have hs : s.val < 5 := s.isLt
  have hrs : r.val ≠ s.val := Fin.val_ne_of_ne h
  omega

private lemma starDet_antisymm (r s : Fin 5) : starDet r s = -starDet s r := by
  unfold starDet; ring

private lemma gridIntersect_spec (γ : Fin 5 → ℝ) (q : TileIx) :
    gridCoord γ q.1.1.1 (gridIntersect γ q) = q.2.1 ∧
    gridCoord γ q.1.1.2 (gridIntersect γ q) = q.2.2 := by
  have hne : q.1.1.1 ≠ q.1.1.2 := ne_of_lt q.1.2
  set ar := (starVec q.1.1.1).re
  set br := (starVec q.1.1.1).im
  set as_ := (starVec q.1.1.2).re
  set bs := (starVec q.1.1.2).im
  set cr := (q.2.1 : ℝ) - γ q.1.1.1
  set cs := (q.2.2 : ℝ) - γ q.1.1.2
  set det := ar * bs - br * as_
  have hdet : det ≠ 0 := starDet_ne_zero hne
  have hx : (gridIntersect γ q).re = (cr * bs - br * cs) / det := rfl
  have hy : (gridIntersect γ q).im = (ar * cs - cr * as_) / det := rfl
  constructor
  · rw [gridCoord_eq, hx, hy]
    have h : (cr * bs - br * cs) / det * ar + (ar * cs - cr * as_) / det * br = cr := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      dsimp [det]; ring
    linarith
  · rw [gridCoord_eq, hx, hy]
    have h : (cr * bs - br * cs) / det * as_ + (ar * cs - cr * as_) / det * bs = cs := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      dsimp [det]; ring
    linarith

private lemma gridIntersect_unique (γ : Fin 5 → ℝ) (q : TileIx) (z : ℂ)
    (h1 : gridCoord γ q.1.1.1 z = q.2.1) (h2 : gridCoord γ q.1.1.2 z = q.2.2) :
    z = gridIntersect γ q := by
  have hne : q.1.1.1 ≠ q.1.1.2 := ne_of_lt q.1.2
  set ar := (starVec q.1.1.1).re
  set br := (starVec q.1.1.1).im
  set as_ := (starVec q.1.1.2).re
  set bs := (starVec q.1.1.2).im
  set cr := (q.2.1 : ℝ) - γ q.1.1.1
  set cs := (q.2.2 : ℝ) - γ q.1.1.2
  set det := ar * bs - br * as_
  have hdet : det ≠ 0 := starDet_ne_zero hne
  rw [gridCoord_eq] at h1 h2
  have hcr : z.re * ar + z.im * br = cr := by linarith
  have hcs : z.re * as_ + z.im * bs = cs := by linarith
  apply Complex.ext
  · change z.re = (cr * bs - br * cs) / det
    rw [eq_div_iff hdet]
    dsimp [det]; linear_combination bs * hcr - br * hcs
  · change z.im = (ar * cs - cr * as_) / det
    rw [eq_div_iff hdet]
    dsimp [det]; linear_combination ar * hcs - as_ * hcr

/-! ### Section 2: `tileCornerCode` helpers, vertex-index invariant, and unit rhombus edges -/

private lemma tileCornerCode_fst (γ : Fin 5 → ℝ) (q : TileIx) (er es : Fin 2) :
    tileCornerCode γ q er es q.1.1.1 = q.2.1 + er.val := by
  simp [tileCornerCode]

private lemma tileCornerCode_snd (γ : Fin 5 → ℝ) (q : TileIx) (er es : Fin 2) :
    tileCornerCode γ q er es q.1.1.2 = q.2.2 + es.val := by
  simp [tileCornerCode, ne_of_gt q.1.2]

private lemma tileCornerCode_other (γ : Fin 5 → ℝ) (q : TileIx) (er es : Fin 2)
    {j : Fin 5} (h1 : j ≠ q.1.1.1) (h2 : j ≠ q.1.1.2) :
    tileCornerCode γ q er es j = Int.ceil (gridCoord γ j (gridIntersect γ q)) := by
  simp [tileCornerCode, h1, h2]

private lemma realizes_gamma0_gamma2 {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ) :
    γ 0 = 0 ∧ γ 2 = 0 := by
  have ⟨h1, h2⟩ := gridIntersect_spec γ startTile
  rw [hγ.2.1] at h1 h2
  simp only [startTile, gridCoord_eq, Complex.zero_re, Complex.zero_im, zero_mul, add_zero,
    zero_add, Int.cast_zero] at h1 h2
  exact ⟨h1, h2⟩

private lemma vertex_index_bounds {γ : Fin 5 → ℝ} (hγ : IsRegularPentagrid γ)
    (q : TileIx) (er es : Fin 2) :
    1 ≤ ∑ j : Fin 5, tileCornerCode γ q er es j ∧
    ∑ j : Fin 5, tileCornerCode γ q er es j ≤ 4 := by
  have hrs : q.1.1.1 ≠ q.1.1.2 := ne_of_lt q.1.2
  have ⟨hr, hs⟩ := gridIntersect_spec γ q
  have hnotInt : ∀ j : Fin 5, j ≠ q.1.1.1 → j ≠ q.1.1.2 →
      ∀ k : ℤ, gridCoord γ j (gridIntersect γ q) ≠ (k : ℝ) := by
    intro j hjr hjs k hk
    exact hγ.2 q.1.1.1 q.1.1.2 j hrs hjr.symm hjs.symm q.2.1 q.2.2 k (gridIntersect γ q) ⟨hr, hs, hk⟩
  have hdiff_pos : ∀ j : Fin 5, j ≠ q.1.1.1 → j ≠ q.1.1.2 →
      0 < (Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) -
        gridCoord γ j (gridIntersect γ q) := by
    intro j hjr hjs
    have hle : gridCoord γ j (gridIntersect γ q) ≤
        (Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) := Int.le_ceil _
    have hne := hnotInt j hjr hjs (Int.ceil (gridCoord γ j (gridIntersect γ q)))
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hdiff_lt1 : ∀ j : Fin 5, j ≠ q.1.1.1 → j ≠ q.1.1.2 →
      (Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) -
        gridCoord γ j (gridIntersect γ q) < 1 := by
    intro j hjr hjs
    have hlt : (Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) <
        gridCoord γ j (gridIntersect γ q) + 1 := Int.ceil_lt_add_one _
    linarith
  set S : ℤ := ∑ j : Fin 5, tileCornerCode γ q 0 0 j
  have hS_real : (S : ℝ) = ∑ j : Fin 5,
      ((tileCornerCode γ q 0 0 j : ℝ) - gridCoord γ j (gridIntersect γ q)) := by
    simp only [S, Int.cast_sum, Finset.sum_sub_distrib, sum_gridCoord, hγ.1, sub_zero]
  have hterm : ∀ j : Fin 5,
      ((tileCornerCode γ q 0 0 j : ℝ) - gridCoord γ j (gridIntersect γ q)) =
        if j = q.1.1.1 ∨ j = q.1.1.2 then 0
        else (Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) -
          gridCoord γ j (gridIntersect γ q) := by
    intro j
    by_cases hjr : j = q.1.1.1
    · rw [hjr, if_pos (Or.inl rfl), tileCornerCode_fst, hr]; simp
    · by_cases hjs : j = q.1.1.2
      · rw [hjs, if_pos (Or.inr rfl), tileCornerCode_snd, hs]; simp
      · rw [if_neg (not_or.mpr ⟨hjr, hjs⟩), tileCornerCode_other _ _ _ _ hjr hjs]
  have hfilter : (Finset.univ.filter (fun j : Fin 5 => ¬ (j = q.1.1.1 ∨ j = q.1.1.2))).card = 3 := by
    have h1 : Finset.univ.filter (fun j : Fin 5 => j = q.1.1.1 ∨ j = q.1.1.2) = {q.1.1.1, q.1.1.2} := by
      ext j; simp
    have h2 : (Finset.univ.filter (fun j : Fin 5 => j = q.1.1.1 ∨ j = q.1.1.2)).card +
        (Finset.univ.filter (fun j : Fin 5 => ¬ (j = q.1.1.1 ∨ j = q.1.1.2))).card = 5 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
        (p := fun j => j = q.1.1.1 ∨ j = q.1.1.2)
      simpa using this
    rw [h1, Finset.card_pair hrs] at h2
    omega
  have hS_eq : (S : ℝ) = ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ (j = q.1.1.1 ∨ j = q.1.1.2)),
      ((Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) - gridCoord γ j (gridIntersect γ q)) := by
    rw [hS_real]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 5 => j = q.1.1.1 ∨ j = q.1.1.2)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => j = q.1.1.1 ∨ j = q.1.1.2),
        ((tileCornerCode γ q 0 0 j : ℝ) - gridCoord γ j (gridIntersect γ q)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [hterm j, if_pos hj.2]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [hterm j, if_neg hj.2]
  have hS_gt0 : (0 : ℝ) < (S : ℝ) := by
    rw [hS_eq]
    apply Finset.sum_pos
    · intro j hj
      rw [Finset.mem_filter] at hj
      push Not at hj
      exact hdiff_pos j hj.2.1 hj.2.2
    · rw [Finset.card_pos.symm, hfilter]; omega
  have hS_lt3 : (S : ℝ) < 3 := by
    rw [hS_eq]
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ (j = q.1.1.1 ∨ j = q.1.1.2)),
          ((Int.ceil (gridCoord γ j (gridIntersect γ q)) : ℝ) - gridCoord γ j (gridIntersect γ q))
        < ∑ _j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ (j = q.1.1.1 ∨ j = q.1.1.2)), (1 : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty
          · rw [← Finset.card_pos, hfilter]; omega
          · intro j hj
            rw [Finset.mem_filter] at hj
            push Not at hj
            exact hdiff_lt1 j hj.2.1 hj.2.2
      _ = 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hfilter]
          norm_num
  have hS_ge1 : 1 ≤ S := by
    have : (0 : ℤ) < S := by exact_mod_cast hS_gt0
    omega
  have hS_le2 : S ≤ 2 := by
    have : S < (3 : ℤ) := by exact_mod_cast hS_lt3
    omega
  have hshift : ∑ j : Fin 5, tileCornerCode γ q er es j = S + (er.val : ℤ) + (es.val : ℤ) := by
    have hdiff : ∀ j : Fin 5, tileCornerCode γ q er es j - tileCornerCode γ q 0 0 j =
        (if j = q.1.1.1 then (er.val : ℤ) else 0) + (if j = q.1.1.2 then (es.val : ℤ) else 0) := by
      intro j
      by_cases hjr : j = q.1.1.1
      · rw [hjr, if_pos rfl, if_neg hrs, tileCornerCode_fst, tileCornerCode_fst]; simp
      · by_cases hjs : j = q.1.1.2
        · rw [hjs, if_neg hrs.symm, if_pos rfl, tileCornerCode_snd, tileCornerCode_snd]; simp
        · rw [if_neg hjr, if_neg hjs, tileCornerCode_other _ _ _ _ hjr hjs,
            tileCornerCode_other _ _ _ _ hjr hjs]; simp
    have hsum : ∑ j : Fin 5, (tileCornerCode γ q er es j - tileCornerCode γ q 0 0 j) =
        (er.val : ℤ) + (es.val : ℤ) := by
      simp_rw [hdiff]
      rw [Finset.sum_add_distrib]
      simp
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  have her : er.val < 2 := er.isLt
  have hes : es.val < 2 := es.isLt
  omega

private lemma rhombus_unit_edges (γ : Fin 5 → ℝ) (q : TileIx) (er es : Fin 2) :
    ‖dualPoint (tileCornerCode γ q 1 es) - dualPoint (tileCornerCode γ q 0 es)‖ = 1 ∧
    ‖dualPoint (tileCornerCode γ q er 1) - dualPoint (tileCornerCode γ q er 0)‖ = 1 := by
  have hrs : q.1.1.1 ≠ q.1.1.2 := ne_of_lt q.1.2
  constructor
  · have hsub : dualPoint (tileCornerCode γ q 1 es) - dualPoint (tileCornerCode γ q 0 es) =
        starVec q.1.1.1 := by
      unfold dualPoint
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin 5,
          ((tileCornerCode γ q 1 es j : ℂ) * starVec j -
            (tileCornerCode γ q 0 es j : ℂ) * starVec j) =
          if j = q.1.1.1 then starVec q.1.1.1 else 0 := by
        intro j
        by_cases hjr : j = q.1.1.1
        · rw [hjr, if_pos rfl, tileCornerCode_fst, tileCornerCode_fst]
          simp; ring
        · by_cases hjs : j = q.1.1.2
          · rw [hjs, if_neg hrs.symm, tileCornerCode_snd, tileCornerCode_snd]; simp
          · rw [if_neg hjr, tileCornerCode_other _ _ _ _ hjr hjs,
              tileCornerCode_other _ _ _ _ hjr hjs]; simp
      simp_rw [hterm]
      simp
    rw [hsub, norm_starVec]
  · have hsub : dualPoint (tileCornerCode γ q er 1) - dualPoint (tileCornerCode γ q er 0) =
        starVec q.1.1.2 := by
      unfold dualPoint
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin 5,
          ((tileCornerCode γ q er 1 j : ℂ) * starVec j -
            (tileCornerCode γ q er 0 j : ℂ) * starVec j) =
          if j = q.1.1.2 then starVec q.1.1.2 else 0 := by
        intro j
        by_cases hjr : j = q.1.1.1
        · rw [hjr, if_neg hrs, tileCornerCode_fst, tileCornerCode_fst]; simp
        · by_cases hjs : j = q.1.1.2
          · rw [hjs, if_pos rfl, tileCornerCode_snd, tileCornerCode_snd]
            simp; ring
          · rw [if_neg hjs, tileCornerCode_other _ _ _ _ hjr hjs,
              tileCornerCode_other _ _ _ _ hjr hjs]; simp
      simp_rw [hterm]
      simp
    rw [hsub, norm_starVec]

/-! ### Section 3: Order-preserving enumeration of well-ordered types with finite initial segments -/

private lemma finite_initial_equiv_nat {α : Type*} [Infinite α] (lt : α → α → Prop)
    (hirr : ∀ x, ¬ lt x x)
    (htrans : ∀ x y z, lt x y → lt y z → lt x z)
    (htrich : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (hfin : ∀ x, {y : α | lt y x}.Finite) :
    ∃ e : ℕ ≃ α, ∀ m n : ℕ, m < n → lt (e m) (e n) := by
  classical
  let rank : α → ℕ := fun x => (hfin x).toFinset.card
  have hmono : ∀ x y, lt x y → rank x < rank y := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Set.Finite.mem_toFinset] at hz ⊢
      exact htrans z x y hz hxy
    · intro heq
      have hx : x ∈ (hfin y).toFinset := by rw [Set.Finite.mem_toFinset]; exact hxy
      rw [← heq, Set.Finite.mem_toFinset] at hx
      exact hirr x hx
  have hinj : Function.Injective rank := by
    intro x y hxy
    rcases htrich x y with h | rfl | h
    · exact absurd hxy (ne_of_lt (hmono x y h))
    · rfl
    · exact absurd hxy (ne_of_gt (hmono y x h))
  have hsurj : Function.Surjective rank := by
    intro n
    by_contra hnot
    have hdown : ∀ (k : ℕ) (x : α), rank x = k → ∀ m < k, ∃ y : α, rank y = m := by
      intro k x hxk m hm
      let S := (hfin x).toFinset
      have hScard : S.card = k := hxk
      have hsub : S.image rank ⊆ Finset.range k := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨y, hy, rfl⟩ := hr
        rw [Finset.mem_range, ← hxk]
        rw [Set.Finite.mem_toFinset] at hy
        exact hmono y x hy
      have himg_card : (S.image rank).card = k := by
        rw [Finset.card_image_of_injective S hinj, hScard]
      have heq : S.image rank = Finset.range k :=
        Finset.eq_of_subset_of_card_le hsub (by rw [himg_card, Finset.card_range])
      have hm_mem : m ∈ S.image rank := by rw [heq, Finset.mem_range]; exact hm
      rw [Finset.mem_image] at hm_mem
      obtain ⟨y, _, hy⟩ := hm_mem
      exact ⟨y, hy⟩
    have hbd : ∀ x : α, rank x ≤ n := by
      intro x
      by_contra hgt
      push Not at hgt
      exact hnot (hdown (rank x) x rfl n hgt)
    have hfinα : Finite α := by
      have : Function.Injective (fun x : α => (⟨rank x, Nat.lt_succ_of_le (hbd x)⟩ : Fin (n + 1))) := by
        intro x y h
        exact hinj (congrArg Fin.val h)
      exact Finite.of_injective _ this
    exact not_finite α
  let e : ℕ ≃ α := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).symm
  refine ⟨e, ?_⟩
  intro m n hmn
  rcases htrich (e m) (e n) with h | heq | h
  · exact h
  · have : m = n := e.injective heq
    omega
  · have hlt := hmono (e n) (e m) h
    have hm : rank (e m) = m := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).apply_symm_apply m
    have hn : rank (e n) = n := (Equiv.ofBijective rank ⟨hinj, hsurj⟩).apply_symm_apply n
    omega

private lemma finite_tiles_in_ball (γ : Fin 5 → ℝ) (R : ℝ) :
    {q : TileIx | ‖gridIntersect γ q‖ ≤ R}.Finite := by
  let M : ℤ := ⌈R + ∑ i : Fin 5, |γ i|⌉ + 1
  have hγ_le : ∀ j : Fin 5, |γ j| ≤ ∑ i : Fin 5, |γ i| := fun j =>
    Finset.single_le_sum (fun i _ => abs_nonneg (γ i)) (Finset.mem_univ j)
  have hcoord_bd : ∀ {z : ℂ} {j : Fin 5} {k : ℤ},
      ‖z‖ ≤ R → gridCoord γ j z = (k : ℝ) → k ∈ Set.Icc (-M) M := by
    intro z j k hz hgc
    have hre : |(z * starRingEnd ℂ (starVec j)).re| ≤ R := by
      calc
        |(z * starRingEnd ℂ (starVec j)).re|
          ≤ ‖z * starRingEnd ℂ (starVec j)‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ * ‖starRingEnd ℂ (starVec j)‖ := norm_mul _ _
        _ = ‖z‖ := by rw [Complex.norm_conj, norm_starVec, mul_one]
        _ ≤ R := hz
    have hq : |(k : ℝ)| ≤ R + ∑ i : Fin 5, |γ i| := by
      unfold gridCoord at hgc
      have htri : |(k : ℝ)| ≤ |(z * starRingEnd ℂ (starVec j)).re| + |γ j| := by
        rw [← hgc]; exact abs_add_le _ _
      linarith [hγ_le j]
    have hleM : R + ∑ i : Fin 5, |γ i| ≤ (M : ℝ) := by
      dsimp [M]; push_cast
      linarith [Int.le_ceil (R + ∑ i : Fin 5, |γ i|)]
    rw [Set.mem_Icc]
    have habs : |(k : ℝ)| ≤ (M : ℝ) := le_trans hq hleM
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hsub : {q : TileIx | ‖gridIntersect γ q‖ ≤ R} ⊆
      (Set.univ : Set GridPair) ×ˢ ((Set.Icc (-M) M) ×ˢ (Set.Icc (-M) M)) := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq
    have ⟨h1, h2⟩ := gridIntersect_spec γ q
    exact ⟨trivial, hcoord_bd hq h1, hcoord_bd hq h2⟩
  exact ((Set.finite_univ.prod ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M))).subset hsub)

private lemma gridIntersect_ne_zero_of_ne_start {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ)
    {q : TileIx} (hq : q ≠ startTile) : gridIntersect γ q ≠ 0 := by
  intro hz
  have ⟨h1, h2⟩ := gridIntersect_spec γ q
  rw [hz] at h1 h2
  have ⟨h0, h2_0⟩ := realizes_gamma0_gamma2 hγ
  have hst0 : gridCoord γ 0 0 = (0 : ℤ) := by simp [gridCoord_eq, h0]
  have hst2 : gridCoord γ 2 0 = (0 : ℤ) := by simp [gridCoord_eq, h2_0]
  set r := q.1.1.1
  set s := q.1.1.2
  have hrs : r < s := q.1.2
  by_cases hr0 : r = 0
  · by_cases hs2 : s = 2
    · apply hq
      have hp : q.1 = ⟨(0, 2), by decide⟩ := Subtype.ext (Prod.ext hr0 hs2)
      have hkr : q.2.1 = 0 := by
        rw [hr0, hst0] at h1; exact_mod_cast h1.symm
      have hks : q.2.2 = 0 := by
        rw [hs2, hst2] at h2; exact_mod_cast h2.symm
      rcases q with ⟨p, kr, ks⟩
      simp only at hp hkr hks
      subst hp hkr hks; rfl
    · exact hγ.1.2 0 2 s (by decide) (ne_of_lt (by simpa [hr0] using hrs)) (Ne.symm hs2)
        0 0 q.2.2 0 ⟨hst0, hst2, h2⟩
  · by_cases hr2 : r = 2
    · exact hγ.1.2 0 2 s (by decide)
        (ne_of_lt (lt_trans (by decide : (0 : Fin 5) < 2) (by simpa [hr2] using hrs)))
        (ne_of_lt (by simpa [hr2] using hrs)) 0 0 q.2.2 0 ⟨hst0, hst2, h2⟩
    · exact hγ.1.2 0 2 r (by decide) (Ne.symm hr0) (Ne.symm hr2) 0 0 q.2.1 0 ⟨hst0, hst2, h1⟩

private lemma exists_radial_enum {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ) :
    ∃ e : ℕ ≃ TileIx, IsRadialEnum γ e := by
  have : Infinite TileIx := Infinite.of_injective
    (fun k : ℤ => (⟨(0, 2), by decide⟩, (0 : ℤ), k))
    (fun _ _ h => by injection h with _ h2; injection h2)
  let encFn : TileIx → ℕ := (Countable.exists_injective_nat TileIx).choose
  have henc : Function.Injective encFn := (Countable.exists_injective_nat TileIx).choose_spec
  let lt : TileIx → TileIx → Prop := fun q₁ q₂ =>
    ‖gridIntersect γ q₁‖ < ‖gridIntersect γ q₂‖ ∨
      (‖gridIntersect γ q₁‖ = ‖gridIntersect γ q₂‖ ∧ encFn q₁ < encFn q₂)
  have ⟨e, he⟩ := finite_initial_equiv_nat lt
    (fun x hx => by rcases hx with h | ⟨_, h⟩ <;> exact lt_irrefl _ h)
    (fun x y z hxy hyz => by
      rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (e2 ▸ h1)
      · exact Or.inl (e1.symm ▸ h2)
      · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩)
    (fun x y => by
      rcases lt_trichotomy ‖gridIntersect γ x‖ ‖gridIntersect γ y‖ with h | heq | h
      · exact Or.inl (Or.inl h)
      · rcases lt_trichotomy (encFn x) (encFn y) with h' | heq' | h'
        · exact Or.inl (Or.inr ⟨heq, h'⟩)
        · exact Or.inr (Or.inl (henc heq'))
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h'⟩))
      · exact Or.inr (Or.inr (Or.inl h)))
    (fun x => (finite_tiles_in_ball γ ‖gridIntersect γ x‖).subset (fun y hy => by
      rcases hy with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h))
  refine ⟨e, ?_, ?_⟩
  · by_contra hne
    have h0pos : 0 < ‖gridIntersect γ (e 0)‖ :=
      norm_pos_iff.mpr (gridIntersect_ne_zero_of_ne_start hγ hne)
    let k := e.symm startTile
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exfalso; apply hne
        have := congrArg e hk; simpa [k] using this.symm
      · exact hk
    have hlt := he 0 k hk0
    dsimp only [lt] at hlt
    have hst : gridIntersect γ (e k) = 0 := by simp [k, hγ.2.1]
    rw [hst, norm_zero] at hlt
    rcases hlt with h | ⟨h, _⟩ <;> linarith
  · intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    · rcases he m n hlt with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h

/-! ### Section 4: Positive ribbon enumeration and consecutive edge-adjacency -/

private lemma line0_re_zero {γ : Fin 5 → ℝ} (hγ0 : γ 0 = 0) {q : TileIx}
    (hr : q.1.1.1 = 0) (hkr : q.2.1 = 0) : (gridIntersect γ q).re = 0 := by
  have h1 := (gridIntersect_spec γ q).1
  rw [hr, hkr, gridCoord_eq, starVec_0_re, starVec_0_im, hγ0] at h1
  simpa using h1

private lemma starVec_im_ne_zero {j : Fin 5} (hj : j ≠ 0) : (starVec j).im ≠ 0 := by
  have h := starDet_ne_zero hj.symm
  unfold starDet at h
  rw [starVec_0_re, starVec_0_im] at h
  simpa using h

private lemma line0_im_eq {γ : Fin 5 → ℝ} (hγ0 : γ 0 = 0) {q : TileIx}
    (hr : q.1.1.1 = 0) (hkr : q.2.1 = 0) :
    (gridIntersect γ q).im = ((q.2.2 : ℝ) - γ q.1.1.2) / (starVec q.1.1.2).im := by
  have hre := line0_re_zero hγ0 hr hkr
  have h2 := (gridIntersect_spec γ q).2
  rw [gridCoord_eq, hre, zero_mul, zero_add] at h2
  have hs0 : q.1.1.2 ≠ 0 := ne_of_gt (hr ▸ q.1.2)
  have him_ne := starVec_im_ne_zero hs0
  rw [eq_div_iff him_ne]
  linarith

private lemma line0_im_inj {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ) {q₁ q₂ : TileIx}
    (hr1 : q₁.1.1.1 = 0) (hk1 : q₁.2.1 = 0) (hr2 : q₂.1.1.1 = 0) (hk2 : q₂.2.1 = 0)
    (him : (gridIntersect γ q₁).im = (gridIntersect γ q₂).im) : q₁ = q₂ := by
  have hγ0 := (realizes_gamma0_gamma2 hγ).1
  have hz : gridIntersect γ q₁ = gridIntersect γ q₂ :=
    Complex.ext (by rw [line0_re_zero hγ0 hr1 hk1, line0_re_zero hγ0 hr2 hk2]) him
  have ⟨ha1, hb1⟩ := gridIntersect_spec γ q₁
  have ⟨_, hb2⟩ := gridIntersect_spec γ q₂
  rw [← hz] at hb2
  by_cases hs : q₁.1.1.2 = q₂.1.1.2
  · have hp : q₁.1 = q₂.1 := Subtype.ext (Prod.ext (hr1.trans hr2.symm) hs)
    have hks : q₁.2.2 = q₂.2.2 := by
      rw [hs] at hb1
      have : (q₁.2.2 : ℝ) = (q₂.2.2 : ℝ) := hb1.symm.trans hb2
      exact_mod_cast this
    rcases q₁ with ⟨p1, kr1, ks1⟩
    rcases q₂ with ⟨p2, kr2, ks2⟩
    simp only at hp hk1 hk2 hks
    subst hp hks
    rw [hk1, hk2]
  · exfalso
    have hs1 : (0 : Fin 5) ≠ q₁.1.1.2 := ne_of_lt (hr1 ▸ q₁.1.2)
    have hs2 : (0 : Fin 5) ≠ q₂.1.1.2 := ne_of_lt (hr2 ▸ q₂.1.2)
    rw [hr1, hk1] at ha1
    exact hγ.1.2 0 q₁.1.1.2 q₂.1.1.2 hs1 hs2 hs 0 q₁.2.2 q₂.2.2 (gridIntersect γ q₁)
      ⟨ha1, hb1, hb2⟩

private lemma exists_positive_ribbon_enum {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ) :
    ∃ seq : ℕ → TileIx, IsPositiveRibbonEnum γ seq := by
  have hγ0 := (realizes_gamma0_gamma2 hγ).1
  let PosRay := {q : TileIx // q.1.1.1 = 0 ∧ q.2.1 = 0 ∧ 0 ≤ (gridIntersect γ q).im}
  have : Infinite PosRay := by
    refine Infinite.of_injective (fun n : ℕ =>
      ⟨(⟨(0, 2), by decide⟩, 0, (n : ℤ)), rfl, rfl, ?_⟩) ?_
    · rw [line0_im_eq hγ0 rfl rfl]
      simp only [starVec_2_im, (realizes_gamma0_gamma2 hγ).2, sub_zero]
      exact div_nonneg (Nat.cast_nonneg n) (le_of_lt s2_pos)
    · intro m n h
      have h' := congrArg (fun x : PosRay => x.1.2.2) h
      dsimp at h'
      exact_mod_cast h'
  let lt : PosRay → PosRay → Prop := fun a b =>
    (gridIntersect γ a.1).im < (gridIntersect γ b.1).im
  have ⟨e, he⟩ := finite_initial_equiv_nat lt
    (fun _ h => lt_irrefl _ h)
    (fun _ _ _ h1 h2 => lt_trans h1 h2)
    (fun a b => by
      rcases lt_trichotomy (gridIntersect γ a.1).im (gridIntersect γ b.1).im with h | heq | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext (line0_im_inj hγ a.2.1 a.2.2.1 b.2.1 b.2.2.1 heq)))
      · exact Or.inr (Or.inr h))
    (fun a => by
      have hfin : {q : TileIx | ‖gridIntersect γ q‖ ≤ (gridIntersect γ a.1).im}.Finite :=
        finite_tiles_in_ball γ (gridIntersect γ a.1).im
      refine (hfin.preimage (Subtype.val_injective.injOn)).subset ?_
      intro b hb
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hre : (gridIntersect γ b.1).re = 0 := line0_re_zero hγ0 b.2.1 b.2.2.1
      have hnorm : ‖gridIntersect γ b.1‖ = (gridIntersect γ b.1).im := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre]
        simp [Real.sqrt_sq b.2.2.2]
      rw [hnorm]
      exact le_of_lt hb)
  let seq : ℕ → TileIx := fun n => (e n).1
  have hst_mem : startTile.1.1.1 = 0 ∧ startTile.2.1 = 0 ∧ 0 ≤ (gridIntersect γ startTile).im :=
    ⟨rfl, rfl, by rw [hγ.2.1]; simp⟩
  have hseq0 : seq 0 = startTile := by
    by_contra hne
    let st : PosRay := ⟨startTile, hst_mem⟩
    let k := e.symm st
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exfalso; apply hne
        have := congrArg (fun x => (e x).1) hk
        simpa [seq, k, st] using this.symm
      · exact hk
    have hlt := he 0 k hk0
    have h0le : 0 ≤ (gridIntersect γ (e 0).1).im := (e 0).2.2.2
    have hst_im : (gridIntersect γ (e k).1).im = 0 := by
      simp [k, st, hγ.2.1]
    linarith
  refine ⟨seq, hseq0, fun n => ⟨(e n).2.1, (e n).2.2.1⟩, fun n => he n (n + 1) (Nat.lt_succ_self n), ?_⟩
  intro q hr hkr him
  exact ⟨e.symm ⟨q, hr, hkr, him⟩, by simp [seq]⟩

-- Affine-interval no-integer-crossing helper for ribbon edge adjacency
private lemma affine_no_int_between {a b t₁ t₂ : ℝ} (ha : a ≠ 0) (ht : t₁ < t₂)
    (hno : ∀ (k : ℤ) (t : ℝ), t₁ < t → t < t₂ → t * a + b ≠ (k : ℝ))
    (k : ℤ) (hlo : min (t₁ * a + b) (t₂ * a + b) < (k : ℝ))
    (hhi : (k : ℝ) < max (t₁ * a + b) (t₂ * a + b)) : False := by
  let t : ℝ := ((k : ℝ) - b) / a
  have hval : t * a + b = (k : ℝ) := by dsimp [t]; field_simp [ha]; ring
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hord : t₂ * a + b < t₁ * a + b := by nlinarith
    rw [min_eq_right (le_of_lt hord)] at hlo
    rw [max_eq_left (le_of_lt hord)] at hhi
    have ht1 : t₁ < t := by dsimp [t]; rw [lt_div_iff_of_neg hneg]; linarith
    have ht2 : t < t₂ := by dsimp [t]; rw [div_lt_iff_of_neg hneg]; linarith
    exact hno k t ht1 ht2 hval
  · have hord : t₁ * a + b < t₂ * a + b := by nlinarith
    rw [min_eq_left (le_of_lt hord)] at hlo
    rw [max_eq_right (le_of_lt hord)] at hhi
    have ht1 : t₁ < t := by dsimp [t]; rw [lt_div_iff₀ hpos]; linarith
    have ht2 : t < t₂ := by dsimp [t]; rw [div_lt_iff₀ hpos]; linarith
    exact hno k t ht1 ht2 hval

private lemma ribbon_step_edgeAdj {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ)
    {seq : ℕ → TileIx} (hrib : IsPositiveRibbonEnum γ seq) (n : ℕ) :
    EdgeAdjacent γ (seq n) (seq (n + 1)) := by
  have hγ0 := (realizes_gamma0_gamma2 hγ).1
  have hmono : StrictMono (fun m => (gridIntersect γ (seq m)).im) :=
    strictMono_nat_of_lt_succ hrib.2.2.1
  set q₁ := seq n
  set q₂ := seq (n + 1)
  have hlt : (gridIntersect γ q₁).im < (gridIntersect γ q₂).im := hrib.2.2.1 n
  have hne : q₁ ≠ q₂ := fun h => lt_irrefl _ (h ▸ hlt)
  refine ⟨hne, ?_⟩
  set t₁ := (gridIntersect γ q₁).im
  set t₂ := (gridIntersect γ q₂).im
  have ht1_nn : 0 ≤ t₁ := by
    have h0 : (gridIntersect γ (seq 0)).im = 0 := by rw [hrib.1, hγ.2.1]; simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_of_eq h0.symm
    · exact le_of_lt (h0 ▸ hmono hn)
  have hr1 : q₁.1.1.1 = 0 := (hrib.2.1 n).1
  have hk1 : q₁.2.1 = 0 := (hrib.2.1 n).2
  have hr2 : q₂.1.1.1 = 0 := (hrib.2.1 (n + 1)).1
  have hk2 : q₂.2.1 = 0 := (hrib.2.1 (n + 1)).2
  have hs1_ne0 : q₁.1.1.2 ≠ 0 := ne_of_gt (hr1 ▸ q₁.1.2)
  have hs2_ne0 : q₂.1.1.2 ≠ 0 := ne_of_gt (hr2 ▸ q₂.1.2)
  have hz1 : gridIntersect γ q₁ = ⟨0, t₁⟩ := Complex.ext (line0_re_zero hγ0 hr1 hk1) rfl
  have hz2 : gridIntersect γ q₂ = ⟨0, t₂⟩ := Complex.ext (line0_re_zero hγ0 hr2 hk2) rfl
  have hgc_im : ∀ (j : Fin 5) (t : ℝ), gridCoord γ j ⟨0, t⟩ = t * (starVec j).im + γ j := by
    intro j t; rw [gridCoord_eq]; simp
  have hno_cross : ∀ (j : Fin 5), j ≠ 0 → ∀ (k : ℤ) (t : ℝ),
      t₁ < t → t < t₂ → t * (starVec j).im + γ j ≠ (k : ℝ) := by
    intro j hj k t ht1 ht2 hjk
    have hjpos : (0 : Fin 5) < j := Fin.pos_of_ne_zero hj
    let q : TileIx := (⟨(0, j), hjpos⟩, 0, k)
    have hq_z : gridIntersect γ q = ⟨0, t⟩ := by
      symm
      apply gridIntersect_unique γ q ⟨0, t⟩
      · simp [q, gridCoord_eq, starVec_0_re, starVec_0_im, hγ0]
      · rw [← hgc_im j t] at hjk; exact hjk
    have hq_im : (gridIntersect γ q).im = t := by rw [hq_z]
    obtain ⟨m, hm⟩ := hrib.2.2.2 q rfl rfl (by linarith)
    have hmt : (gridIntersect γ (seq m)).im = t := by rw [hm, hq_im]
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · have := hmono hmn; linarith
    · linarith
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with rfl | hgt
      · linarith
      · have := hmono hgt; linarith
  have hreg1 : ∀ (j : Fin 5), j ≠ 0 → j ≠ q₁.1.1.2 →
      ∀ k : ℤ, t₁ * (starVec j).im + γ j ≠ (k : ℝ) := by
    intro j hj0 hjs1 k hk
    have ⟨ha, hb⟩ := gridIntersect_spec γ q₁
    rw [hz1, hr1, hk1] at ha; rw [hz1] at hb
    rw [← hgc_im j t₁] at hk
    exact hγ.1.2 0 q₁.1.1.2 j hs1_ne0.symm hj0.symm hjs1.symm 0 q₁.2.2 k ⟨0, t₁⟩ ⟨ha, hb, hk⟩
  have hreg2 : ∀ (j : Fin 5), j ≠ 0 → j ≠ q₂.1.1.2 →
      ∀ k : ℤ, t₂ * (starVec j).im + γ j ≠ (k : ℝ) := by
    intro j hj0 hjs2 k hk
    have ⟨ha, hb⟩ := gridIntersect_spec γ q₂
    rw [hz2, hr2, hk2] at ha; rw [hz2] at hb
    rw [← hgc_im j t₂] at hk
    exact hγ.1.2 0 q₂.1.1.2 j hs2_ne0.symm hj0.symm hjs2.symm 0 q₂.2.2 k ⟨0, t₂⟩ ⟨ha, hb, hk⟩
  have hceil_eq : ∀ (j : Fin 5), j ≠ 0 → j ≠ q₁.1.1.2 → j ≠ q₂.1.1.2 →
      Int.ceil (gridCoord γ j (gridIntersect γ q₁)) =
      Int.ceil (gridCoord γ j (gridIntersect γ q₂)) := by
    intro j hj0 hjs1 hjs2
    rw [hz1, hz2, hgc_im, hgc_im]
    set x₁ := t₁ * (starVec j).im + γ j
    set x₂ := t₂ * (starVec j).im + γ j
    have hne1 := hreg1 j hj0 hjs1
    have hne2 := hreg2 j hj0 hjs2
    apply le_antisymm
    · rw [Int.ceil_le]
      by_contra hgt; push Not at hgt
      have hle2 : x₂ < (Int.ceil x₂ : ℝ) := lt_of_le_of_ne (Int.le_ceil x₂) (hne2 _)
      exact affine_no_int_between (starVec_im_ne_zero hj0) hlt (hno_cross j hj0) (Int.ceil x₂)
        (lt_of_le_of_lt (min_le_right _ _) hle2) (lt_of_lt_of_le hgt (le_max_left _ _))
    · rw [Int.ceil_le]
      by_contra hgt; push Not at hgt
      have hle1 : x₁ < (Int.ceil x₁ : ℝ) := lt_of_le_of_ne (Int.le_ceil x₁) (hne1 _)
      exact affine_no_int_between (starVec_im_ne_zero hj0) hlt (hno_cross j hj0) (Int.ceil x₁)
        (lt_of_le_of_lt (min_le_left _ _) hle1) (lt_of_lt_of_le hgt (le_max_right _ _))
  have hq1_s : t₁ * (starVec q₁.1.1.2).im + γ q₁.1.1.2 = q₁.2.2 := by
    rw [← hgc_im, ← hz1]; exact (gridIntersect_spec γ q₁).2
  have hq2_s : t₂ * (starVec q₂.1.1.2).im + γ q₂.1.1.2 = q₂.2.2 := by
    rw [← hgc_im, ← hz2]; exact (gridIntersect_spec γ q₂).2
  have hshared : ∃ es₁ es₂ : Fin 2, ∀ er : Fin 2,
      tileCornerCode γ q₁ er es₁ = tileCornerCode γ q₂ er es₂ := by
    by_cases hs12 : q₁.1.1.2 = q₂.1.1.2
    · have hq2_s' : t₂ * (starVec q₁.1.1.2).im + γ q₁.1.1.2 = q₂.2.2 := by rw [hs12]; exact hq2_s
      rcases lt_or_gt_of_ne (starVec_im_ne_zero hs1_ne0) with hneg | hpos
      · have hltZ : q₂.2.2 < q₁.2.2 := by
          have : (q₂.2.2 : ℝ) < (q₁.2.2 : ℝ) := by nlinarith
          exact_mod_cast this
        have hstep : q₂.2.2 = q₁.2.2 - 1 := by
          by_contra hne_s
          have h1 : (q₂.2.2 : ℝ) < ((q₁.2.2 - 1 : ℤ) : ℝ) := by exact_mod_cast (show q₂.2.2 < q₁.2.2 - 1 by omega)
          have h2 : ((q₁.2.2 - 1 : ℤ) : ℝ) < (q₁.2.2 : ℝ) := by push_cast; linarith
          exact affine_no_int_between (ne_of_lt hneg) hlt (hno_cross q₁.1.1.2 hs1_ne0) (q₁.2.2 - 1)
            (by rw [hq1_s, hq2_s', min_eq_right (le_of_lt (by linarith))]; exact h1)
            (by rw [hq1_s, hq2_s', max_eq_left (le_of_lt (by linarith))]; exact h2)
        refine ⟨0, 1, fun er => ?_⟩
        ext j
        by_cases hj0 : j = 0
        · rw [hj0, ← hr1, tileCornerCode_fst, hr1, ← hr2, tileCornerCode_fst, hk1, hk2]
        · by_cases hjs : j = q₁.1.1.2
          · rw [hjs, tileCornerCode_snd, hs12, tileCornerCode_snd, hstep]; simp
          · have hjs2 : j ≠ q₂.1.1.2 := hs12 ▸ hjs
            rw [tileCornerCode_other _ _ _ _ (hr1 ▸ hj0) hjs,
              tileCornerCode_other _ _ _ _ (hr2 ▸ hj0) hjs2]
            exact hceil_eq j hj0 hjs hjs2
      · have hltZ : q₁.2.2 < q₂.2.2 := by
          have : (q₁.2.2 : ℝ) < (q₂.2.2 : ℝ) := by nlinarith
          exact_mod_cast this
        have hstep : q₂.2.2 = q₁.2.2 + 1 := by
          by_contra hne_s
          have h1 : (q₁.2.2 : ℝ) < ((q₁.2.2 + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((q₁.2.2 + 1 : ℤ) : ℝ) < (q₂.2.2 : ℝ) := by exact_mod_cast (show q₁.2.2 + 1 < q₂.2.2 by omega)
          exact affine_no_int_between (ne_of_gt hpos) hlt (hno_cross q₁.1.1.2 hs1_ne0) (q₁.2.2 + 1)
            (by rw [hq1_s, hq2_s', min_eq_left (le_of_lt (by linarith))]; exact h1)
            (by rw [hq1_s, hq2_s', max_eq_right (le_of_lt (by linarith))]; exact h2)
        refine ⟨1, 0, fun er => ?_⟩
        ext j
        by_cases hj0 : j = 0
        · rw [hj0, ← hr1, tileCornerCode_fst, hr1, ← hr2, tileCornerCode_fst, hk1, hk2]
        · by_cases hjs : j = q₁.1.1.2
          · rw [hjs, tileCornerCode_snd, hs12, tileCornerCode_snd, hstep]; simp
          · have hjs2 : j ≠ q₂.1.1.2 := hs12 ▸ hjs
            rw [tileCornerCode_other _ _ _ _ (hr1 ▸ hj0) hjs,
              tileCornerCode_other _ _ _ _ (hr2 ▸ hj0) hjs2]
            exact hceil_eq j hj0 hjs hjs2
    · -- Different crossing families q₁.1.1.2 ≠ q₂.1.1.2
      have hex1 : ∃ es₁ : Fin 2, q₁.2.2 + (es₁.val : ℤ) =
          Int.ceil (gridCoord γ q₁.1.1.2 (gridIntersect γ q₂)) := by
        rw [hz2, hgc_im]
        rcases lt_or_gt_of_ne (starVec_im_ne_zero hs1_ne0) with hneg | hpos
        · refine ⟨0, ?_⟩; simp only [Fin.val_zero, Nat.cast_zero, add_zero]
          symm; rw [Int.ceil_eq_iff]
          have hlt2 : t₂ * (starVec q₁.1.1.2).im + γ q₁.1.1.2 < (q₁.2.2 : ℝ) := by nlinarith
          refine ⟨?_, le_of_lt hlt2⟩
          by_contra hle; push Not at hle
          have hlt' : t₂ * (starVec q₁.1.1.2).im + γ q₁.1.1.2 < ((q₁.2.2 - 1 : ℤ) : ℝ) :=
            lt_of_le_of_ne (by push_cast; linarith) (hreg2 q₁.1.1.2 hs1_ne0 hs12 (q₁.2.2 - 1))
          exact affine_no_int_between (ne_of_lt hneg) hlt (hno_cross q₁.1.1.2 hs1_ne0) (q₁.2.2 - 1)
            (by rw [hq1_s, min_eq_right (le_of_lt hlt2)]; exact hlt')
            (by rw [hq1_s, max_eq_left (le_of_lt hlt2)]; push_cast; linarith)
        · refine ⟨1, ?_⟩; simp only [Fin.val_one, Nat.cast_one]
          symm; rw [Int.ceil_eq_iff]
          have hgt2 : (q₁.2.2 : ℝ) < t₂ * (starVec q₁.1.1.2).im + γ q₁.1.1.2 := by nlinarith
          refine ⟨by push_cast; linarith, ?_⟩
          by_contra hgt; push Not at hgt
          exact affine_no_int_between (ne_of_gt hpos) hlt (hno_cross q₁.1.1.2 hs1_ne0) (q₁.2.2 + 1)
            (by rw [hq1_s, min_eq_left (le_of_lt hgt2)]; push_cast; linarith)
            (by rw [hq1_s, max_eq_right (le_of_lt hgt2)]; push_cast at hgt ⊢; linarith)
      have hex2 : ∃ es₂ : Fin 2, Int.ceil (gridCoord γ q₂.1.1.2 (gridIntersect γ q₁)) =
          q₂.2.2 + (es₂.val : ℤ) := by
        rw [hz1, hgc_im]
        rcases lt_or_gt_of_ne (starVec_im_ne_zero hs2_ne0) with hneg | hpos
        · refine ⟨1, ?_⟩; simp only [Fin.val_one, Nat.cast_one]
          rw [Int.ceil_eq_iff]
          have hgt1 : (q₂.2.2 : ℝ) < t₁ * (starVec q₂.1.1.2).im + γ q₂.1.1.2 := by nlinarith
          refine ⟨by push_cast; linarith, ?_⟩
          by_contra hgt; push Not at hgt
          exact affine_no_int_between (ne_of_lt hneg) hlt (hno_cross q₂.1.1.2 hs2_ne0) (q₂.2.2 + 1)
            (by rw [hq2_s, min_eq_right (le_of_lt hgt1)]; push_cast; linarith)
            (by rw [hq2_s, max_eq_left (le_of_lt hgt1)]; push_cast at hgt ⊢; linarith)
        · refine ⟨0, ?_⟩; simp only [Fin.val_zero, Nat.cast_zero, add_zero]
          rw [Int.ceil_eq_iff]
          have hlt1 : t₁ * (starVec q₂.1.1.2).im + γ q₂.1.1.2 < (q₂.2.2 : ℝ) := by nlinarith
          refine ⟨?_, le_of_lt hlt1⟩
          by_contra hle; push Not at hle
          have hlt' : t₁ * (starVec q₂.1.1.2).im + γ q₂.1.1.2 < ((q₂.2.2 - 1 : ℤ) : ℝ) :=
            lt_of_le_of_ne (by push_cast; linarith) (hreg1 q₂.1.1.2 hs2_ne0 (Ne.symm hs12) (q₂.2.2 - 1))
          exact affine_no_int_between (ne_of_gt hpos) hlt (hno_cross q₂.1.1.2 hs2_ne0) (q₂.2.2 - 1)
            (by rw [hq2_s, min_eq_left (le_of_lt hlt1)]; exact hlt')
            (by rw [hq2_s, max_eq_right (le_of_lt hlt1)]; push_cast; linarith)
      obtain ⟨es₁, hes₁⟩ := hex1
      obtain ⟨es₂, hes₂⟩ := hex2
      refine ⟨es₁, es₂, fun er => ?_⟩
      ext j
      by_cases hj0 : j = 0
      · rw [hj0, ← hr1, tileCornerCode_fst, hr1, ← hr2, tileCornerCode_fst, hk1, hk2]
      · by_cases hjs1 : j = q₁.1.1.2
        · rw [hjs1, tileCornerCode_snd, tileCornerCode_other _ _ _ _ (hr2 ▸ hs1_ne0) hs12]
          exact hes₁
        · by_cases hjs2 : j = q₂.1.1.2
          · rw [hjs2, tileCornerCode_other _ _ _ _ (hr1 ▸ hs2_ne0) (Ne.symm hs12), tileCornerCode_snd]
            exact hes₂
          · rw [tileCornerCode_other _ _ _ _ (hr1 ▸ hj0) hjs1,
              tileCornerCode_other _ _ _ _ (hr2 ▸ hj0) hjs2]
            exact hceil_eq j hj0 hjs1 hjs2
  obtain ⟨es₁, es₂, hsh⟩ := hshared
  have hmem0 : tileCornerCode γ q₁ 0 es₁ ∈ tileCornerCodes γ q₁ ∩ tileCornerCodes γ q₂ := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨(0, es₁), Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨(0, es₂), Finset.mem_univ _, (hsh 0).symm⟩⟩
  have hmem1 : tileCornerCode γ q₁ 1 es₁ ∈ tileCornerCodes γ q₁ ∩ tileCornerCodes γ q₂ := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨(1, es₁), Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨(1, es₂), Finset.mem_univ _, (hsh 1).symm⟩⟩
  have hdiff : tileCornerCode γ q₁ 0 es₁ ≠ tileCornerCode γ q₁ 1 es₁ := by
    intro heq
    have h0 := congrFun heq q₁.1.1.1
    rw [tileCornerCode_fst, tileCornerCode_fst] at h0
    simp at h0
  calc
    2 = ({tileCornerCode γ q₁ 0 es₁, tileCornerCode γ q₁ 1 es₁} : Finset (Fin 5 → ℤ)).card :=
      (Finset.card_pair hdiff).symm
    _ ≤ (tileCornerCodes γ q₁ ∩ tileCornerCodes γ q₂).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption

private lemma exists_positive_ribbon {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ) :
    ∃ seq : ℕ → TileIx, IsPositiveRibbonEnum γ seq ∧
      ∀ n : ℕ, EdgeAdjacent γ (seq n) (seq (n + 1)) := by
  obtain ⟨seq, hrib⟩ := exists_positive_ribbon_enum hγ
  exact ⟨seq, hrib, fun n => ribbon_step_edgeAdj hγ hrib n⟩

/-! ### Section 5: The 1-parameter family `paramVec c u` and countability of singular `u` -/

private def paramVec (c u : ℝ) : Fin 5 → ℝ :=
  ![0, u, 0, c, -(u + c)]

private lemma sum_paramVec (c u : ℝ) : ∑ j : Fin 5, paramVec c u j = 0 := by
  simp [paramVec, Fin.sum_univ_five]

private lemma paramVec_realizes_of_regular {c u : ℝ}
    (hreg : IsRegularPentagrid (paramVec c u))
    (hu0 : 0 < u) (hc0 : 0 < c) (huc : u + c < 1) :
    RealizesStartTile (paramVec c u) := by
  have hz : gridIntersect (paramVec c u) startTile = 0 := by
    symm
    apply gridIntersect_unique (paramVec c u) startTile 0
    · simp [startTile, gridCoord_eq, paramVec]
    · simp [startTile, gridCoord_eq, paramVec]
  refine ⟨hreg, hz, fun er es => ?_⟩
  ext j
  fin_cases j
  · change tileCornerCode (paramVec c u) startTile er es startTile.1.1.1 = _
    rw [tileCornerCode_fst]; simp [startTile, startCornerCode]
  · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide), hz]
    simp only [gridCoord_eq, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, zero_add,
      paramVec, Matrix.cons_val_one, Matrix.cons_val_zero, startCornerCode]
    change Int.ceil u = 1
    rw [Int.ceil_eq_iff]; norm_num; exact ⟨hu0, by linarith⟩
  · change tileCornerCode (paramVec c u) startTile er es startTile.1.1.2 = _
    rw [tileCornerCode_snd]; simp [startTile, startCornerCode]
  · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide), hz]
    simp only [gridCoord_eq, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, zero_add,
      paramVec, Matrix.cons_val, startCornerCode]
    change Int.ceil c = 1
    rw [Int.ceil_eq_iff]; norm_num; exact ⟨hc0, by linarith⟩
  · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide), hz]
    simp only [gridCoord_eq, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, zero_add,
      paramVec, Matrix.cons_val, startCornerCode]
    change Int.ceil (-(u + c)) = 0
    rw [Int.ceil_eq_iff]; norm_num; exact ⟨by linarith, by linarith⟩

private lemma triple_concurrency_eq {γ : Fin 5 → ℝ} {r s t : Fin 5} {kr ks kt : ℤ} {z : ℂ}
    (hr : gridCoord γ r z = kr) (hs : gridCoord γ s z = ks) (ht : gridCoord γ t z = kt) :
    starDet s t * ((kr : ℝ) - γ r) + starDet t r * ((ks : ℝ) - γ s) +
      starDet r s * ((kt : ℝ) - γ t) = 0 := by
  rw [gridCoord_eq] at hr hs ht
  unfold starDet
  have h1 : (kr : ℝ) - γ r = z.re * (starVec r).re + z.im * (starVec r).im := by linarith
  have h2 : (ks : ℝ) - γ s = z.re * (starVec s).re + z.im * (starVec s).im := by linarith
  have h3 : (kt : ℝ) - γ t = z.re * (starVec t).re + z.im * (starVec t).im := by linarith
  rw [h1, h2, h3]
  ring

private lemma starDet_01 : starDet 0 1 = phi * s2 := by
  unfold starDet; rw [starVec_0_re, starVec_0_im, starVec_1_im, s1_eq_phi_mul_s2]; ring
private lemma starDet_02 : starDet 0 2 = s2 := by
  unfold starDet; rw [starVec_0_re, starVec_0_im, starVec_2_im]; ring
private lemma starDet_03 : starDet 0 3 = -s2 := by
  unfold starDet; rw [starVec_0_re, starVec_0_im, starVec_3_im]; ring
private lemma starDet_04 : starDet 0 4 = -(phi * s2) := by
  unfold starDet; rw [starVec_0_re, starVec_0_im, starVec_4_im, s1_eq_phi_mul_s2]; ring
private lemma starDet_12 : starDet 1 2 = phi * s2 := by
  unfold starDet
  rw [starVec_1_re, starVec_1_im, starVec_2_re, starVec_2_im, s1_eq_phi_mul_s2]
  linear_combination (s2 / 2) * phi_sq
private lemma starDet_13 : starDet 1 3 = s2 := by
  unfold starDet
  rw [starVec_1_re, starVec_1_im, starVec_3_re, starVec_3_im, s1_eq_phi_mul_s2]
  linear_combination (s2 / 2) * phi_sq
private lemma starDet_14 : starDet 1 4 = -s2 := by
  unfold starDet
  rw [starVec_1_re, starVec_1_im, starVec_4_re, starVec_4_im, s1_eq_phi_mul_s2]
  linear_combination -s2 * phi_sq
private lemma starDet_23 : starDet 2 3 = phi * s2 := by
  unfold starDet
  rw [starVec_2_re, starVec_2_im, starVec_3_re, starVec_3_im]
  ring
private lemma starDet_24 : starDet 2 4 = s2 := by
  unfold starDet
  rw [starVec_2_re, starVec_2_im, starVec_4_re, starVec_4_im, s1_eq_phi_mul_s2]
  linear_combination (s2 / 2) * phi_sq
private lemma starDet_34 : starDet 3 4 = phi * s2 := by
  unfold starDet
  rw [starVec_3_re, starVec_3_im, starVec_4_re, starVec_4_im, s1_eq_phi_mul_s2]
  linear_combination (s2 / 2) * phi_sq

private lemma no_triple_014 {c : ℚ} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1) (u : ℝ)
    (k0 k1 k4 : ℤ) (z : ℂ) :
    ¬ (gridCoord (paramVec c u) 0 z = k0 ∧
       gridCoord (paramVec c u) 1 z = k1 ∧
       gridCoord (paramVec c u) 4 z = k4) := by
  intro ⟨h0, h1, h4⟩
  have heq := triple_concurrency_eq h0 h1 h4
  have hd40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
  rw [starDet_14, hd40, starDet_01] at heq
  simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
  have hs2 : s2 ≠ 0 := ne_of_gt s2_pos
  have hlin : phi * ((k1 : ℝ) + (k4 : ℝ) + (c : ℝ)) = (k0 : ℝ) := by
    have : s2 * (phi * ((k1 : ℝ) + (k4 : ℝ) + (c : ℝ)) - (k0 : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs2
    · linarith
  have hden : ((k1 : ℝ) + (k4 : ℝ) + (c : ℝ)) ≠ 0 := by
    intro hzero
    have hc_eq : (c : ℝ) = ((-(k1 + k4) : ℤ) : ℝ) := by push_cast; linarith
    have hgt : (0 : ℤ) < -(k1 + k4) := by exact_mod_cast (hc_eq ▸ hc0)
    have hlt : -(k1 + k4) < (1 : ℤ) := by exact_mod_cast (hc_eq ▸ hc1)
    omega
  have hphi_rat : phi = (((k0 : ℚ) / ((k1 : ℚ) + (k4 : ℚ) + c) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hden]
    exact hlin
  exact irrational_phi ⟨(k0 : ℚ) / ((k1 : ℚ) + (k4 : ℚ) + c), hphi_rat.symm⟩

private lemma no_triple_023 {c : ℚ} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1) (u : ℝ)
    (k0 k2 k3 : ℤ) (z : ℂ) :
    ¬ (gridCoord (paramVec c u) 0 z = k0 ∧
       gridCoord (paramVec c u) 2 z = k2 ∧
       gridCoord (paramVec c u) 3 z = k3) := by
  intro ⟨h0, h2, h3⟩
  have heq := triple_concurrency_eq h0 h2 h3
  have hd30 : starDet 3 0 = s2 := by rw [starDet_antisymm, starDet_03]; ring
  rw [starDet_23, hd30, starDet_02] at heq
  simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at heq
  have hs2 : s2 ≠ 0 := ne_of_gt s2_pos
  have hlin : phi * (k0 : ℝ) = (c : ℝ) - (k2 : ℝ) - (k3 : ℝ) := by
    have : s2 * (phi * (k0 : ℝ) - ((c : ℝ) - (k2 : ℝ) - (k3 : ℝ))) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hs2
    · linarith
  by_cases hk0 : k0 = 0
  · subst hk0
    have hc_eq : (c : ℝ) = ((k2 + k3 : ℤ) : ℝ) := by push_cast at hlin ⊢; linarith
    have hgt : (0 : ℤ) < k2 + k3 := by exact_mod_cast (hc_eq ▸ hc0)
    have hlt : k2 + k3 < (1 : ℤ) := by exact_mod_cast (hc_eq ▸ hc1)
    omega
  · have hk0' : (k0 : ℝ) ≠ 0 := by exact_mod_cast hk0
    have hphi_rat : phi = (((c - (k2 : ℚ) - (k3 : ℚ)) / (k0 : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hk0']
      exact hlin
    exact irrational_phi ⟨(c - (k2 : ℚ) - (k3 : ℚ)) / (k0 : ℚ), hphi_rat.symm⟩

private lemma bad_u_countable {c : ℚ} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1) :
    {u : ℝ | ¬ IsRegularPentagrid (paramVec c u)}.Countable := by
  let OrderedTriple := {p : Fin 5 × Fin 5 × Fin 5 // p.1 < p.2.1 ∧ p.2.1 < p.2.2}
  let badAt (p : OrderedTriple) (ks : ℤ × ℤ × ℤ) : Set ℝ :=
    {u : ℝ | ∃ z : ℂ,
      gridCoord (paramVec c u) p.1.1 z = ks.1 ∧
      gridCoord (paramVec c u) p.1.2.1 z = ks.2.1 ∧
      gridCoord (paramVec c u) p.1.2.2 z = ks.2.2}
  have hsub : {u : ℝ | ¬ IsRegularPentagrid (paramVec c u)} ⊆
      ⋃ (p : OrderedTriple) (ks : ℤ × ℤ × ℤ), badAt p ks := by
    intro u hu
    simp only [Set.mem_ofPred_eq, IsRegularPentagrid, sum_paramVec, true_and, not_forall,
      not_not] at hu
    obtain ⟨r, s, t, hrs, hrt, hst, kr, ks, kt, z, hr, hs, ht⟩ := hu
    have hmk : ∀ (x y w : Fin 5) (kx ky kw : ℤ), x < y → y < w →
        gridCoord (paramVec c u) x z = kx →
        gridCoord (paramVec c u) y z = ky →
        gridCoord (paramVec c u) w z = kw →
        u ∈ ⋃ (p : OrderedTriple) (ks : ℤ × ℤ × ℤ), badAt p ks := by
      intro x y w kx ky kw hxy hyw hx hy hw
      exact Set.mem_iUnion.mpr ⟨⟨(x, y, w), hxy, hyw⟩,
        Set.mem_iUnion.mpr ⟨(kx, ky, kw), ⟨z, hx, hy, hw⟩⟩⟩
    rcases lt_or_gt_of_ne hrs with h1 | h1 <;>
    rcases lt_or_gt_of_ne hrt with h2 | h2 <;>
    rcases lt_or_gt_of_ne hst with h3 | h3
    · exact hmk r s t kr ks kt h1 h3 hr hs ht
    · exact hmk r t s kr kt ks h2 h3 hr ht hs
    · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
    · exact hmk t r s kt kr ks h2 h1 ht hr hs
    · exact hmk s r t ks kr kt h1 h2 hs hr ht
    · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
    · exact hmk s t r ks kt kr h3 h2 hs ht hr
    · exact hmk t s r kt ks kr h3 h1 ht hs hr
  apply Set.Countable.mono hsub
  apply Set.countable_iUnion; intro p
  apply Set.countable_iUnion; intro ks
  apply Set.Subsingleton.countable
  intro u₁ hu₁ u₂ hu₂
  obtain ⟨z₁, ha1, hb1, hc1'⟩ := hu₁
  obtain ⟨z₂, ha2, hb2, hc2'⟩ := hu₂
  have heq1 := triple_concurrency_eq ha1 hb1 hc1'
  have heq2 := triple_concurrency_eq ha2 hb2 hc2'
  have hdiff : starDet p.1.2.1 p.1.2.2 * (paramVec c u₂ p.1.1 - paramVec c u₁ p.1.1) +
      starDet p.1.2.2 p.1.1 * (paramVec c u₂ p.1.2.1 - paramVec c u₁ p.1.2.1) +
      starDet p.1.1 p.1.2.1 * (paramVec c u₂ p.1.2.2 - paramVec c u₁ p.1.2.2) = 0 := by
    linarith
  rcases p with ⟨⟨r, s, t⟩, hrs, hst⟩
  dsimp only at ha1 hb1 hc1' hdiff
  have hs2 : 0 < s2 := s2_pos
  have hphi : 1.618 < phi := phi_bounds.1
  rcases fin5_cases r with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases s with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases t with rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd hrs (by decide)) <;>
    (try exact absurd hst (by decide))
  · have h20 : starDet 2 0 = -s2 := by rw [starDet_antisymm, starDet_02]
    rw [starDet_12, h20, starDet_01] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (-s2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · have h30 : starDet 3 0 = s2 := by rw [starDet_antisymm, starDet_03]; ring
    rw [starDet_13, h30, starDet_01] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * s2 = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · exact absurd ⟨ha1, hb1, hc1'⟩ (no_triple_014 hc0 hc1 u₁ ks.1 ks.2.1 ks.2.2 z₁)
  · exact absurd ⟨ha1, hb1, hc1'⟩ (no_triple_023 hc0 hc1 u₁ ks.1 ks.2.1 ks.2.2 z₁)
  · have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
    rw [starDet_24, h40, starDet_02] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (-s2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
    rw [starDet_34, h40, starDet_03] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * s2 = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  · have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
    rw [starDet_23, h31, starDet_12] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (phi * s2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h (ne_of_gt (mul_pos (by linarith) hs2))
  · have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
    rw [starDet_24, h41, starDet_12] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (s2 * (1 - phi)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h (ne_of_lt (mul_neg_of_pos_of_neg hs2 (by linarith)))
  · have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
    rw [starDet_34, h41, starDet_13] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (s2 * (phi - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h (ne_of_gt (mul_pos hs2 (by linarith)))
  · have h42 : starDet 4 2 = -s2 := by rw [starDet_antisymm, starDet_24]
    rw [starDet_34, h42, starDet_23] at hdiff
    simp only [paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdiff
    have hfac : (u₂ - u₁) * (-(phi * s2)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd h (neg_ne_zero.mpr (ne_of_gt (mul_pos (by linarith) hs2)))

private lemma reg_Ioo_uncountable {c : ℚ} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1)
    {a b : ℝ} (hab : a < b) :
    ¬ {u : ℝ | u ∈ Set.Ioo a b ∧ IsRegularPentagrid (paramVec c u)}.Countable := by
  intro hcnt
  have hbad := bad_u_countable hc0 hc1
  have hIoo : (Set.Ioo a b).Countable := by
    apply (hcnt.union hbad).mono
    intro u hu
    by_cases hr : IsRegularPentagrid (paramVec c u)
    · exact Or.inl ⟨hu, hr⟩
    · exact Or.inr hr
  have hcard : Cardinal.mk (Set.Ioo a b) = Cardinal.continuum := Cardinal.mk_Ioo_real hab
  have hle : Cardinal.mk (Set.Ioo a b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hIoo
  rw [hcard] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

private lemma exists_reg_in_Ioo {c : ℚ} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1)
    {a b : ℝ} (hab : a < b) :
    ∃ u ∈ Set.Ioo a b, IsRegularPentagrid (paramVec c u) := by
  by_contra h
  push Not at h
  have hemp : {u : ℝ | u ∈ Set.Ioo a b ∧ IsRegularPentagrid (paramVec c u)} = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact h u
  exact reg_Ioo_uncountable hc0 hc1 hab (hemp ▸ Set.countable_empty)

/-! ### Section 6: Immediate edge-neighbor non-uniqueness -/

private lemma gridCoord_at_intersect {γ : Fin 5 → ℝ} (q : TileIx) (j : Fin 5) :
    gridCoord γ j (gridIntersect γ q) =
      (starDet q.1.1.2 j * ((q.2.1 : ℝ) - γ q.1.1.1) +
        starDet j q.1.1.1 * ((q.2.2 : ℝ) - γ q.1.1.2)) / (-starDet q.1.1.1 q.1.1.2) + γ j := by
  have hne : q.1.1.1 ≠ q.1.1.2 := ne_of_lt q.1.2
  set ar := (starVec q.1.1.1).re
  set br := (starVec q.1.1.1).im
  set as_ := (starVec q.1.1.2).re
  set bs := (starVec q.1.1.2).im
  set aj := (starVec j).re
  set bj := (starVec j).im
  set cr := (q.2.1 : ℝ) - γ q.1.1.1
  set cs := (q.2.2 : ℝ) - γ q.1.1.2
  set det := ar * bs - br * as_
  have hdet : det ≠ 0 := starDet_ne_zero hne
  have hdet' : -det ≠ 0 := neg_ne_zero.mpr hdet
  rw [gridCoord_eq]
  change ((cr * bs - br * cs) / det) * aj + ((ar * cs - cr * as_) / det) * bj + γ j =
    ((as_ * bj - bs * aj) * cr + (aj * br - bj * ar) * cs) / (-det) + γ j
  congr 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_div_iff hdet hdet']
  ring

private lemma edgeAdj_start_of_two_corners {γ : Fin 5 → ℝ} (hγ : RealizesStartTile γ)
    {q : TileIx} (hne : q ≠ startTile)
    {a1 b1 c1 d1 a2 b2 c2 d2 : Fin 2}
    (h1 : tileCornerCode γ q a1 b1 = startCornerCode c1 d1)
    (h2 : tileCornerCode γ q a2 b2 = startCornerCode c2 d2)
    (hdiff : startCornerCode c1 d1 ≠ startCornerCode c2 d2) :
    EdgeAdjacent γ startTile q := by
  refine ⟨hne.symm, ?_⟩
  have hm1 : startCornerCode c1 d1 ∈ tileCornerCodes γ startTile ∩ tileCornerCodes γ q := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨(c1, d1), Finset.mem_univ _, hγ.2.2 c1 d1⟩,
      Finset.mem_image.mpr ⟨(a1, b1), Finset.mem_univ _, h1⟩⟩
  have hm2 : startCornerCode c2 d2 ∈ tileCornerCodes γ startTile ∩ tileCornerCodes γ q := by
    rw [Finset.mem_inter]
    exact ⟨Finset.mem_image.mpr ⟨(c2, d2), Finset.mem_univ _, hγ.2.2 c2 d2⟩,
      Finset.mem_image.mpr ⟨(a2, b2), Finset.mem_univ _, h2⟩⟩
  calc
    2 = ({startCornerCode c1 d1, startCornerCode c2 d2} : Finset (Fin 5 → ℤ)).card :=
      (Finset.card_pair hdiff).symm
    _ ≤ (tileCornerCodes γ startTile ∩ tileCornerCodes γ q).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption

private def qA : TileIx := (⟨(0, 1), by decide⟩, 0, 0)
private def qB : TileIx := (⟨(0, 4), by decide⟩, 0, -1)
private def qC : TileIx := (⟨(1, 2), by decide⟩, 0, 0)
private def qD : TileIx := (⟨(2, 3), by decide⟩, 0, 0)
private def qT : TileIx := (⟨(0, 3), by decide⟩, 0, 0)

private lemma startCornerCode_0 (a b : Fin 2) : startCornerCode a b 0 = a.val := rfl
private lemma startCornerCode_1 (a b : Fin 2) : startCornerCode a b 1 = 1 := rfl
private lemma startCornerCode_2 (a b : Fin 2) : startCornerCode a b 2 = b.val := rfl
private lemma startCornerCode_3 (a b : Fin 2) : startCornerCode a b 3 = 1 := rfl
private lemma startCornerCode_4 (a b : Fin 2) : startCornerCode a b 4 = 0 := rfl

private lemma part2_gamma1_in_S {u₁ : ℝ} (hu1_lo : 13 / 20 < u₁) (hu1_hi : u₁ < 15 / 20)
    (hreal1 : RealizesStartTile (paramVec (3 / 20) u₁)) :
    EdgeAdjacent (paramVec (3 / 20) u₁) startTile qA ∧
    EdgeAdjacent (paramVec (3 / 20) u₁) startTile qB ∧
    EdgeAdjacent (paramVec (3 / 20) u₁) startTile qC ∧
    EdgeAdjacent (paramVec (3 / 20) u₁) startTile qD := by
  let γ₁ := paramVec (3 / 20) u₁
  have hphi := phi_bounds
  have hs2ne : s2 ≠ 0 := ne_of_gt s2_pos
  have hphi_ne : phi ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- qA = ((0, 1), 0, 0)
    have hceils : Int.ceil (gridCoord γ₁ 2 (gridIntersect γ₁ qA)) = 0 ∧
        Int.ceil (gridCoord γ₁ 3 (gridIntersect γ₁ qA)) = 1 ∧
        Int.ceil (gridCoord γ₁ 4 (gridIntersect γ₁ qA)) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h12 := starDet_12; have h20 : starDet 2 0 = -s2 := by rw [starDet_antisymm, starDet_02]
        have h01 := starDet_01
        simp only [qA, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h12, h20, h01]
        have hval : (phi * s2 * 0 + -s2 * -u₁) / -(phi * s2) + 0 = -u₁ / phi := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        exact ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith,
          by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h13 := starDet_13; have h30 : starDet 3 0 = s2 := by rw [starDet_antisymm, starDet_03]; ring
        have h01 := starDet_01
        simp only [qA, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h13, h30, h01]
        have hval : (s2 * 0 + s2 * -u₁) / -(phi * s2) + 3 / 20 = u₁ / phi + 3 / 20 := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        have h1 : 0 < u₁ / phi := div_pos (by linarith) (by linarith)
        have h2 : u₁ / phi ≤ 17 / 20 := by rw [div_le_iff₀ (by linarith)]; nlinarith
        exact ⟨by linarith, by linarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h14 := starDet_14; have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
        have h01 := starDet_01
        simp only [qA, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h14, h40, h01]
        have hval : (-s2 * 0 + phi * s2 * -u₁) / -(phi * s2) + -(u₁ + 3 / 20) = -(3 / 20) := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
    apply edgeAdj_start_of_two_corners hreal1 (by decide)
      (a1 := 0) (b1 := 1) (c1 := 0) (d1 := 0)
      (a2 := 1) (b2 := 1) (c2 := 1) (d2 := 0)
    · ext j; fin_cases j
      · change tileCornerCode γ₁ qA 0 1 qA.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qA 0 1 qA.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · ext j; fin_cases j
      · change tileCornerCode γ₁ qA 1 1 qA.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qA 1 1 qA.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · intro h; have := congrFun h 0; simp [startCornerCode] at this
  · -- qB = ((0, 4), 0, -1)
    have hceils : Int.ceil (gridCoord γ₁ 1 (gridIntersect γ₁ qB)) = 1 ∧
        Int.ceil (gridCoord γ₁ 2 (gridIntersect γ₁ qB)) = 1 ∧
        Int.ceil (gridCoord γ₁ 3 (gridIntersect γ₁ qB)) = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
        have h10 : starDet 1 0 = -(phi * s2) := by rw [starDet_antisymm, starDet_01]
        have h04 := starDet_04
        simp only [qB, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, h41, h10, h04]
        have hval : (s2 * 0 + -(phi * s2) * (-1 - -(u₁ + 3 / 20))) / - -(phi * s2) + u₁ = 17 / 20 := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h42 : starDet 4 2 = -s2 := by rw [starDet_antisymm, starDet_24]
        have h20 : starDet 2 0 = -s2 := by rw [starDet_antisymm, starDet_02]
        have h04 := starDet_04
        simp only [qB, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, h42, h20, h04]
        have hval : (-s2 * 0 + -s2 * (-1 - -(u₁ + 3 / 20))) / - -(phi * s2) + 0 = (17 / 20 - u₁) / phi := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        exact ⟨div_pos (by linarith) (by linarith), by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h43 : starDet 4 3 = -(phi * s2) := by rw [starDet_antisymm, starDet_34]
        have h30 : starDet 3 0 = s2 := by rw [starDet_antisymm, starDet_03]; ring
        have h04 := starDet_04
        simp only [qB, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, h43, h30, h04]
        have hval : (-(phi * s2) * 0 + s2 * (-1 - -(u₁ + 3 / 20))) / - -(phi * s2) + 3 / 20 =
            3 / 20 - (17 / 20 - u₁) / phi := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        have h1 : (17 / 20 - u₁) / phi < 3 / 20 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
        have h2 : 0 < (17 / 20 - u₁) / phi := div_pos (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
    apply edgeAdj_start_of_two_corners hreal1 (by decide)
      (a1 := 0) (b1 := 1) (c1 := 0) (d1 := 1)
      (a2 := 1) (b2 := 1) (c2 := 1) (d2 := 1)
    · ext j; fin_cases j
      · change tileCornerCode γ₁ qB 0 1 qB.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
      · change tileCornerCode γ₁ qB 0 1 qB.1.1.2 = _; rw [tileCornerCode_snd]; rfl
    · ext j; fin_cases j
      · change tileCornerCode γ₁ qB 1 1 qB.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
      · change tileCornerCode γ₁ qB 1 1 qB.1.1.2 = _; rw [tileCornerCode_snd]; rfl
    · intro h; have := congrFun h 0; simp [startCornerCode] at this
  · -- qC = ((1, 2), 0, 0)
    have hceils : Int.ceil (gridCoord γ₁ 0 (gridIntersect γ₁ qC)) = 0 ∧
        Int.ceil (gridCoord γ₁ 3 (gridIntersect γ₁ qC)) = 1 ∧
        Int.ceil (gridCoord γ₁ 4 (gridIntersect γ₁ qC)) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h20 : starDet 2 0 = -s2 := by rw [starDet_antisymm, starDet_02]
        have h01 := starDet_01; have h12 := starDet_12
        simp only [qC, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h20, h01, h12]
        have hval : (-s2 * -u₁ + phi * s2 * 0) / -(phi * s2) + 0 = -u₁ / phi := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        exact ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith,
          by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h23 := starDet_23; have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
        have h12 := starDet_12
        simp only [qC, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h23, h31, h12]
        have hval : (phi * s2 * -u₁ + -s2 * 0) / -(phi * s2) + 3 / 20 = u₁ + 3 / 20 := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num; exact ⟨by linarith, by linarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h24 := starDet_24; have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
        have h12 := starDet_12
        simp only [qC, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h24, h41, h12]
        have hval : (s2 * -u₁ + s2 * 0) / -(phi * s2) + -(u₁ + 3 / 20) = u₁ / phi - u₁ - 3 / 20 := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; norm_num
        have h1 : u₁ + 3 / 20 - 1 < u₁ / phi := by rw [lt_div_iff₀ (by linarith)]; nlinarith
        have h2 : u₁ / phi ≤ u₁ + 3 / 20 := by rw [div_le_iff₀ (by linarith)]; nlinarith
        exact ⟨by linarith, by linarith⟩
    apply edgeAdj_start_of_two_corners hreal1 (by decide)
      (a1 := 1) (b1 := 0) (c1 := 0) (d1 := 0)
      (a2 := 1) (b2 := 1) (c2 := 0) (d2 := 1)
    · ext j; fin_cases j
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · change tileCornerCode γ₁ qC 1 0 qC.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qC 1 0 qC.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · ext j; fin_cases j
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · change tileCornerCode γ₁ qC 1 1 qC.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qC 1 1 qC.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · intro h; have := congrFun h 2; simp [startCornerCode] at this
  · -- qD = ((2, 3), 0, 0)
    have hceils : Int.ceil (gridCoord γ₁ 0 (gridIntersect γ₁ qD)) = 1 ∧
        Int.ceil (gridCoord γ₁ 1 (gridIntersect γ₁ qD)) = 1 ∧
        Int.ceil (gridCoord γ₁ 4 (gridIntersect γ₁ qD)) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h30 : starDet 3 0 = s2 := by rw [starDet_antisymm, starDet_03]; ring
        have h02 := starDet_02; have h23 := starDet_23
        simp only [qD, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h30, h02, h23]
        have hval : (s2 * 0 + s2 * -(3 / 20)) / -(phi * s2) + 0 = (3 / 20) / phi := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; simp only [Int.cast_one, sub_self]
        exact ⟨div_pos (by norm_num) (by linarith), by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
        have h12 := starDet_12; have h23 := starDet_23
        simp only [qD, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h31, h12, h23]
        have hval : (-s2 * 0 + phi * s2 * -(3 / 20)) / -(phi * s2) + u₁ = 3 / 20 + u₁ := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]; simp only [Int.cast_one, sub_self]; exact ⟨by linarith, by linarith⟩
      · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
        have h34 := starDet_34; have h42 : starDet 4 2 = -s2 := by rw [starDet_antisymm, starDet_24]
        have h23 := starDet_23
        simp only [qD, γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Int.cast_zero, sub_zero, zero_sub, h34, h42, h23]
        have hval : (phi * s2 * 0 + -s2 * -(3 / 20)) / -(phi * s2) + -(u₁ + 3 / 20) =
            -(3 / 20) / phi - u₁ - 3 / 20 := by
          field_simp [hs2ne, hphi_ne]; ring
        rw [hval]
        have h1 : -1 + u₁ + 3 / 20 < -(3 / 20) / phi := by rw [lt_div_iff₀ (by linarith)]; nlinarith
        have h2 : 0 < (3 / 20) / phi := div_pos (by norm_num) (by linarith)
        have h3 : -(3 / 20) / phi = -((3 / 20) / phi) := neg_div _ _
        exact ⟨by linarith, by linarith⟩
    apply edgeAdj_start_of_two_corners hreal1 (by decide)
      (a1 := 0) (b1 := 1) (c1 := 1) (d1 := 0)
      (a2 := 1) (b2 := 1) (c2 := 1) (d2 := 1)
    · ext j; fin_cases j
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · change tileCornerCode γ₁ qD 0 1 qD.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qD 0 1 qD.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · ext j; fin_cases j
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
      · change tileCornerCode γ₁ qD 1 1 qD.1.1.1 = _; rw [tileCornerCode_fst]; rfl
      · change tileCornerCode γ₁ qD 1 1 qD.1.1.2 = _; rw [tileCornerCode_snd]; rfl
      · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
    · intro h; have := congrFun h 2; simp [startCornerCode] at this

set_option maxHeartbeats 400000 in
private lemma part2_gamma1_only_S {u₁ : ℝ} (hu1_lo : 13 / 20 < u₁) (hu1_hi : u₁ < 15 / 20)
    (hreal1 : RealizesStartTile (paramVec (3 / 20) u₁))
    (q : TileIx) (hadj : EdgeAdjacent (paramVec (3 / 20) u₁) startTile q) :
    q ∈ ({qA, qB, qC, qD} : Finset TileIx) := by
  let γ₁ := paramVec (3 / 20) u₁
  have hphi := phi_bounds
  have hs2ne : s2 ≠ 0 := ne_of_gt s2_pos
  have hphi_ne : phi ≠ 0 := by linarith
  rcases hadj with ⟨hne_st, hcard⟩
  have hgt1 : 1 < (tileCornerCodes γ₁ startTile ∩ tileCornerCodes γ₁ q).card := by
    dsimp only [γ₁]; omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp hgt1
  rw [Finset.mem_inter] at hv₁ hv₂
  obtain ⟨⟨c₁', d₁'⟩, _, hvc1⟩ := Finset.mem_image.mp hv₁.1
  obtain ⟨⟨a₁', b₁'⟩, _, hva1⟩ := Finset.mem_image.mp hv₁.2
  obtain ⟨⟨c₂', d₂'⟩, _, hvc2⟩ := Finset.mem_image.mp hv₂.1
  obtain ⟨⟨a₂', b₂'⟩, _, hva2⟩ := Finset.mem_image.mp hv₂.2
  rw [hreal1.2.2] at hvc1 hvc2
  subst hvc1 hvc2
  have hdiff_in : ∀ j : Fin 5, startCornerCode c₁' d₁' j ≠ startCornerCode c₂' d₂' j →
      (j = 0 ∨ j = 2) ∧ (j = q.1.1.1 ∨ j = q.1.1.2) := by
    intro j hj
    constructor
    · fin_cases j <;> simp [startCornerCode] at hj ⊢
    · by_contra hnot; push Not at hnot
      have e1 := congrFun hva1 j
      have e2 := congrFun hva2 j
      rw [tileCornerCode_other _ _ _ _ hnot.1 hnot.2] at e1 e2
      exact hj (e1.symm.trans e2)
  have hne_coord : ∃ j : Fin 5, startCornerCode c₁' d₁' j ≠ startCornerCode c₂' d₂' j := by
    by_contra hall; push Not at hall; exact hvne (funext hall)
  have hcoord_r : q.2.1 + (a₁'.val : ℤ) = startCornerCode c₁' d₁' q.1.1.1 := by
    have := congrFun hva1 q.1.1.1; rwa [tileCornerCode_fst] at this
  have hcoord_s : q.2.2 + (b₁'.val : ℤ) = startCornerCode c₁' d₁' q.1.1.2 := by
    have := congrFun hva1 q.1.1.2; rwa [tileCornerCode_snd] at this
  have hcoord_other : ∀ j : Fin 5, j ≠ q.1.1.1 → j ≠ q.1.1.2 →
      Int.ceil (gridCoord γ₁ j (gridIntersect γ₁ q)) = startCornerCode c₁' d₁' j := by
    intro j hjr hjs
    have := congrFun hva1 j; rwa [tileCornerCode_other _ _ _ _ hjr hjs] at this
  have hnot_both : ¬ (q.1.1.1 = 0 ∧ q.1.1.2 = 2 ∧ q.2.1 = 0 ∧ q.2.2 = 0) := by
    rintro ⟨hr0, hs2, hkr, hks⟩
    apply hne_st
    rcases q with ⟨⟨⟨r', s'⟩, hlt'⟩, kr', ks'⟩
    simp only at hr0 hs2 hkr hks
    subst hr0 hs2 hkr hks; rfl
  obtain ⟨j₀, hj₀⟩ := hne_coord
  have ⟨hj₀_02, hj₀_rs⟩ := hdiff_in j₀ hj₀
  have hkr_of_0 : q.1.1.1 = 0 → j₀ = 0 → q.2.1 = 0 := by
    intro hr0 hj0
    have e1 := congrFun hva1 q.1.1.1; have e2 := congrFun hva2 q.1.1.1
    rw [tileCornerCode_fst] at e1 e2
    rw [hr0] at e1 e2
    simp only [startCornerCode, ↓reduceIte] at e1 e2
    subst hj0
    have hne0 : (c₁'.val : ℤ) ≠ (c₂'.val : ℤ) := by simpa [startCornerCode] using hj₀
    have := a₁'.isLt; have := a₂'.isLt; have := c₁'.isLt; have := c₂'.isLt
    omega
  have hkr_of_2 : q.1.1.1 = 2 → j₀ = 2 → q.2.1 = 0 := by
    intro hr2 hj2
    have e1 := congrFun hva1 q.1.1.1; have e2 := congrFun hva2 q.1.1.1
    rw [tileCornerCode_fst] at e1 e2
    rw [hr2] at e1 e2
    simp only [startCornerCode, Fin.isValue, Fin.reduceEq, ↓reduceIte] at e1 e2
    subst hj2
    have hne2 : (d₁'.val : ℤ) ≠ (d₂'.val : ℤ) := by simpa [startCornerCode] using hj₀
    have := a₁'.isLt; have := a₂'.isLt; have := d₁'.isLt; have := d₂'.isLt
    omega
  have hks_of_2 : q.1.1.2 = 2 → j₀ = 2 → q.2.2 = 0 := by
    intro hs2 hj2
    have e1 := congrFun hva1 q.1.1.2; have e2 := congrFun hva2 q.1.1.2
    rw [tileCornerCode_snd] at e1 e2
    rw [hs2] at e1 e2
    simp only [startCornerCode, Fin.isValue, Fin.reduceEq, ↓reduceIte] at e1 e2
    subst hj2
    have hne2 : (d₁'.val : ℤ) ≠ (d₂'.val : ℤ) := by simpa [startCornerCode] using hj₀
    have := b₁'.isLt; have := b₂'.isLt; have := d₁'.isLt; have := d₂'.isLt
    omega
  rcases q with ⟨⟨⟨r', s'⟩, hlt'⟩, kr', ks'⟩
  dsimp only at hj₀_rs hcoord_r hcoord_s hcoord_other hnot_both hkr_of_0 hkr_of_2 hks_of_2
  have := a₁'.isLt; have := b₁'.isLt; have := c₁'.isLt; have := d₁'.isLt
  rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl <;>
  rcases fin5_cases s' with rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd hlt' (by decide))
  · -- (0, 1)
    have hj0 : j₀ = 0 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hkr0 : kr' = 0 := hkr_of_0 rfl hj0
    subst hkr0
    rw [startCornerCode_1] at hcoord_s
    have hks_cases : ks' = 0 ∨ ks' = 1 := by omega
    rcases hks_cases with rfl | rfl
    · exact Finset.mem_insert_self qA _
    · exfalso
      have h4 := hcoord_other 4 (by decide) (by decide)
      rw [startCornerCode_4, Int.ceil_eq_iff, gridCoord_at_intersect] at h4
      have h14 := starDet_14; have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
      have h01 := starDet_01
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_one, sub_zero, h14, h40, h01] at h4
      have hval : (-s2 * 0 + phi * s2 * (1 - u₁)) / -(phi * s2) + -(u₁ + 3 / 20) = -23 / 20 := by
        field_simp [hs2ne, hphi_ne]; ring
      rw [hval] at h4; norm_num at h4
  · -- (0, 2)
    have hcases : (kr' = 0 ∧ (ks' = -1 ∨ ks' = 1)) ∨ (ks' = 0 ∧ (kr' = -1 ∨ kr' = 1)) := by
      rw [startCornerCode_0] at hcoord_r
      rw [startCornerCode_2] at hcoord_s
      rcases hj₀_02 with hj0 | hj2
      · have hkr0 := hkr_of_0 rfl hj0
        have hks_ne : ks' ≠ 0 := fun h => hnot_both ⟨rfl, rfl, hkr0, h⟩
        left; exact ⟨hkr0, by omega⟩
      · have hks0 := hks_of_2 rfl hj2
        have hkr_ne : kr' ≠ 0 := fun h => hnot_both ⟨rfl, rfl, h, hks0⟩
        right; exact ⟨hks0, by omega⟩
    exfalso
    have h1 := hcoord_other 1 (by decide) (by decide)
    rw [startCornerCode_1, Int.ceil_eq_iff, gridCoord_at_intersect] at h1
    have h21 : starDet 2 1 = -(phi * s2) := by rw [starDet_antisymm, starDet_12]
    have h10 : starDet 1 0 = -(phi * s2) := by rw [starDet_antisymm, starDet_01]
    have h02 := starDet_02
    simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero, h21, h10, h02] at h1
    have hval : (-(phi * s2) * (kr' : ℝ) + -(phi * s2) * (ks' : ℝ)) / -s2 + u₁ =
        phi * ((kr' : ℝ) + (ks' : ℝ)) + u₁ := by
      field_simp [hs2ne]; ring
    rw [hval] at h1; simp only [Int.cast_one, sub_self] at h1
    rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp at h1 <;> nlinarith
  · -- (0, 3)
    have hj0 : j₀ = 0 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hkr0 : kr' = 0 := hkr_of_0 rfl hj0
    subst hkr0
    rw [startCornerCode_3] at hcoord_s
    have hks_cases : ks' = 0 ∨ ks' = 1 := by omega
    exfalso
    rcases hks_cases with rfl | rfl
    · have h4 := hcoord_other 4 (by decide) (by decide)
      rw [startCornerCode_4, Int.ceil_eq_iff, gridCoord_at_intersect] at h4
      have h34 := starDet_34; have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
      have h03 := starDet_03
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h34, h40, h03] at h4
      have hval : (phi * s2 * 0 + phi * s2 * -(3 / 20)) / - -s2 + -(u₁ + 3 / 20) =
          -(phi * (3 / 20) + u₁ + 3 / 20) := by
        field_simp [hs2ne]; ring
      rw [hval] at h4; nlinarith
    · have h1 := hcoord_other 1 (by decide) (by decide)
      rw [startCornerCode_1, Int.ceil_eq_iff, gridCoord_at_intersect] at h1
      have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
      have h10 : starDet 1 0 = -(phi * s2) := by rw [starDet_antisymm, starDet_01]
      have h03 := starDet_03
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_one, sub_zero, h31, h10, h03] at h1
      have hval : (-s2 * 0 + -(phi * s2) * (1 - 3 / 20)) / - -s2 + u₁ = u₁ - phi * (17 / 20) := by
        field_simp [hs2ne]; ring
      rw [hval] at h1; simp only [Int.cast_one, sub_self] at h1; nlinarith
  · -- (0, 4)
    have hj0 : j₀ = 0 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hkr0 : kr' = 0 := hkr_of_0 rfl hj0
    subst hkr0
    rw [startCornerCode_4] at hcoord_s
    have hks_cases : ks' = -1 ∨ ks' = 0 := by omega
    rcases hks_cases with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self qB _)
    · exfalso
      have h1 := hcoord_other 1 (by decide) (by decide)
      rw [startCornerCode_1, Int.ceil_eq_iff, gridCoord_at_intersect] at h1
      have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
      have h10 : starDet 1 0 = -(phi * s2) := by rw [starDet_antisymm, starDet_01]
      have h04 := starDet_04
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h41, h10, h04] at h1
      have hval : (s2 * 0 + -(phi * s2) * - -(u₁ + 3 / 20)) / - -(phi * s2) + u₁ = -(3 / 20) := by
        field_simp [hs2ne, hphi_ne]; ring
      rw [hval] at h1; norm_num at h1
  · -- (1, 2)
    have hj2 : j₀ = 2 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hks0 : ks' = 0 := hks_of_2 rfl hj2
    subst hks0
    rw [startCornerCode_1] at hcoord_r
    have hkr_cases : kr' = 0 ∨ kr' = 1 := by omega
    rcases hkr_cases with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self qC _))
    · exfalso
      have h3 := hcoord_other 3 (by decide) (by decide)
      rw [startCornerCode_3, Int.ceil_eq_iff, gridCoord_at_intersect] at h3
      have h23 := starDet_23; have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
      have h12 := starDet_12
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_one, sub_zero, h23, h31, h12] at h3
      have hval : (phi * s2 * (1 - u₁) + -s2 * 0) / -(phi * s2) + 3 / 20 = u₁ + 3 / 20 - 1 := by
        field_simp [hs2ne, hphi_ne]; ring
      rw [hval] at h3; simp only [Int.cast_one, sub_self] at h3; linarith
  · rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
  · rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
  · -- (2, 3)
    have hj2 : j₀ = 2 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hkr0 : kr' = 0 := hkr_of_2 rfl hj2
    subst hkr0
    rw [startCornerCode_3] at hcoord_s
    have hks_cases : ks' = 0 ∨ ks' = 1 := by omega
    rcases hks_cases with rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self qD)))
    · exfalso
      have h1 := hcoord_other 1 (by decide) (by decide)
      rw [startCornerCode_1, Int.ceil_eq_iff, gridCoord_at_intersect] at h1
      have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
      have h12 := starDet_12; have h23 := starDet_23
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_one, sub_zero, h31, h12, h23] at h1
      have hval : (-s2 * 0 + phi * s2 * (1 - 3 / 20)) / -(phi * s2) + u₁ = u₁ - 17 / 20 := by
        field_simp [hs2ne, hphi_ne]; ring
      rw [hval] at h1; simp only [Int.cast_one, sub_self] at h1; linarith
  · -- (2, 4)
    have hj2 : j₀ = 2 := by rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all
    have hkr0 : kr' = 0 := hkr_of_2 rfl hj2
    subst hkr0
    rw [startCornerCode_4] at hcoord_s
    have hks_cases : ks' = -1 ∨ ks' = 0 := by omega
    exfalso
    rcases hks_cases with rfl | rfl
    · have h3 := hcoord_other 3 (by decide) (by decide)
      rw [startCornerCode_3, Int.ceil_eq_iff, gridCoord_at_intersect] at h3
      have h43 : starDet 4 3 = -(phi * s2) := by rw [starDet_antisymm, starDet_34]
      have h32 : starDet 3 2 = -(phi * s2) := by rw [starDet_antisymm, starDet_23]
      have h24 := starDet_24
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, Int.cast_neg, Int.cast_one, sub_zero, h43, h32, h24] at h3
      have hval : (-(phi * s2) * 0 + -(phi * s2) * (-1 - -(u₁ + 3 / 20))) / -s2 + 3 / 20 =
          3 / 20 - phi * (17 / 20 - u₁) := by
        field_simp [hs2ne]; ring
      rw [hval] at h3; simp only [Int.cast_one, sub_self] at h3; nlinarith
    · have h1 := hcoord_other 1 (by decide) (by decide)
      rw [startCornerCode_1, Int.ceil_eq_iff, gridCoord_at_intersect] at h1
      have h41 : starDet 4 1 = s2 := by rw [starDet_antisymm, starDet_14]; ring
      have h12 := starDet_12; have h24 := starDet_24
      simp only [γ₁, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h41, h12, h24] at h1
      have hval : (s2 * 0 + phi * s2 * - -(u₁ + 3 / 20)) / -s2 + u₁ = u₁ - phi * (u₁ + 3 / 20) := by
        field_simp [hs2ne]; ring
      rw [hval] at h1; simp only [Int.cast_one, sub_self] at h1; nlinarith
  · rcases hj₀_02 with h | h <;> rcases hj₀_rs with h' | h' <;> simp_all

private lemma part2_gamma2_thin {u₂ : ℝ} (hu2_lo : 3 / 20 < u₂) (hu2_hi : u₂ < 5 / 20)
    (hreal2 : RealizesStartTile (paramVec (1 / 5) u₂)) :
    EdgeAdjacent (paramVec (1 / 5) u₂) startTile qT := by
  let γ₂ := paramVec (1 / 5) u₂
  have hphi := phi_bounds
  have hs2ne : s2 ≠ 0 := ne_of_gt s2_pos
  have hceils : Int.ceil (gridCoord γ₂ 1 (gridIntersect γ₂ qT)) = 1 ∧
      Int.ceil (gridCoord γ₂ 2 (gridIntersect γ₂ qT)) = 1 ∧
      Int.ceil (gridCoord γ₂ 4 (gridIntersect γ₂ qT)) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
      have h31 : starDet 3 1 = -s2 := by rw [starDet_antisymm, starDet_13]
      have h10 : starDet 1 0 = -(phi * s2) := by rw [starDet_antisymm, starDet_01]
      have h03 := starDet_03
      simp only [qT, γ₂, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h31, h10, h03]
      have hval : (-s2 * 0 + -(phi * s2) * -(1 / 5)) / - -s2 + u₂ = phi * (1 / 5) + u₂ := by
        field_simp [hs2ne]; ring
      rw [hval]; norm_num; constructor <;> nlinarith
    · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
      have h32 : starDet 3 2 = -(phi * s2) := by rw [starDet_antisymm, starDet_23]
      have h20 : starDet 2 0 = -s2 := by rw [starDet_antisymm, starDet_02]
      have h03 := starDet_03
      simp only [qT, γ₂, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h32, h20, h03]
      have hval : (-(phi * s2) * 0 + -s2 * -(1 / 5)) / - -s2 + 0 = 1 / 5 := by
        field_simp [hs2ne]; ring
      rw [hval]; norm_num
    · rw [Int.ceil_eq_iff, gridCoord_at_intersect]
      have h34 := starDet_34; have h40 : starDet 4 0 = phi * s2 := by rw [starDet_antisymm, starDet_04]; ring
      have h03 := starDet_03
      simp only [qT, γ₂, paramVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Int.cast_zero, sub_zero, zero_sub, h34, h40, h03]
      have hval : (phi * s2 * 0 + phi * s2 * -(1 / 5)) / - -s2 + -(u₂ + 1 / 5) =
          -(phi * (1 / 5) + u₂ + 1 / 5) := by
        field_simp [hs2ne]; ring
      rw [hval]; norm_num; constructor <;> nlinarith
  apply edgeAdj_start_of_two_corners hreal2 (by decide)
    (a1 := 0) (b1 := 1) (c1 := 0) (d1 := 1)
    (a2 := 1) (b2 := 1) (c2 := 1) (d2 := 1)
  · ext j; fin_cases j
    · change tileCornerCode γ₂ qT 0 1 qT.1.1.1 = _; rw [tileCornerCode_fst]; rfl
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
    · change tileCornerCode γ₂ qT 0 1 qT.1.1.2 = _; rw [tileCornerCode_snd]; rfl
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
  · ext j; fin_cases j
    · change tileCornerCode γ₂ qT 1 1 qT.1.1.1 = _; rw [tileCornerCode_fst]; rfl
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.1
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.1
    · change tileCornerCode γ₂ qT 1 1 qT.1.1.2 = _; rw [tileCornerCode_snd]; rfl
    · rw [tileCornerCode_other _ _ _ _ (by decide) (by decide)]; exact hceils.2.2
  · intro h; have := congrFun h 0; simp [startCornerCode] at this

private lemma part2_nonuniqueness :
    ∃ γ₁ γ₂ : Fin 5 → ℝ,
      RealizesStartTile γ₁ ∧ RealizesStartTile γ₂ ∧
      (∃ S : Finset TileIx, S.card = 4 ∧
        ∀ q : TileIx, q ∈ S ↔ EdgeAdjacent γ₁ startTile q) ∧
      (∀ q : TileIx, EdgeAdjacent γ₁ startTile q → isFat q = true) ∧
      (∃ q : TileIx, EdgeAdjacent γ₂ startTile q ∧ isFat q = false) := by
  obtain ⟨u₁, ⟨hu1_lo, hu1_hi⟩, hreg1⟩ := exists_reg_in_Ioo
    (c := 3 / 20) (by norm_num) (by norm_num) (show (13 / 20 : ℝ) < 15 / 20 by norm_num)
  obtain ⟨u₂, ⟨hu2_lo, hu2_hi⟩, hreg2⟩ := exists_reg_in_Ioo
    (c := 1 / 5) (by norm_num) (by norm_num) (show (3 / 20 : ℝ) < 5 / 20 by norm_num)
  have hreg1' : IsRegularPentagrid (paramVec (3 / 20) u₁) := by
    convert hreg1 using 2; norm_num
  have hreg2' : IsRegularPentagrid (paramVec (1 / 5) u₂) := by
    convert hreg2 using 2; norm_num
  have hreal1 : RealizesStartTile (paramVec (3 / 20) u₁) :=
    paramVec_realizes_of_regular hreg1' (by linarith) (by norm_num) (by linarith)
  have hreal2 : RealizesStartTile (paramVec (1 / 5) u₂) :=
    paramVec_realizes_of_regular hreg2' (by linarith) (by norm_num) (by linarith)
  have ⟨hA, hB, hC, hD⟩ := part2_gamma1_in_S hu1_lo hu1_hi hreal1
  let S : Finset TileIx := {qA, qB, qC, qD}
  have hS_iff : ∀ q : TileIx, q ∈ S ↔ EdgeAdjacent (paramVec (3 / 20) u₁) startTile q := by
    intro q
    constructor
    · intro hq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hA
      · exact hB
      · exact hC
      · exact hD
    · exact part2_gamma1_only_S hu1_lo hu1_hi hreal1 q
  refine ⟨paramVec (3 / 20) u₁, paramVec (1 / 5) u₂, hreal1, hreal2,
    ⟨S, by decide, hS_iff⟩, ?_, ⟨qT, part2_gamma2_thin hu2_lo hu2_hi hreal2, rfl⟩⟩
  intro q hq
  rw [← hS_iff] at hq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rfl

/-! ### Section 7: Kronecker density of `Int.fract (phi * k)` and uncountability of ribbon sequences -/

private lemma dense_fract_irrational {α : ℝ} (hα : Irrational α)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ a < Int.fract (α * k) ∧ Int.fract (α * k) < b := by
  let δ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  let M : ℕ := Nat.floor (1 / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_inv : 1 / (M : ℝ) < δ := by
    have hlt : 1 / δ < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one (1 / δ)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have := (div_lt_iff₀ hδ).mp hlt
    linarith
  let bin : Fin (M + 1) → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract (α * (i.val : ℕ))), by
      have hlt : (M : ℝ) * Int.fract (α * (i.val : ℕ)) < (M : ℝ) := by
        have h1 := Int.fract_lt_one (α * (i.val : ℕ))
        have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))).mpr hlt⟩
  have hnot_inj : ¬ Function.Injective bin := by
    intro hinj
    have hle := Fintype.card_le_of_injective bin hinj
    simp at hle
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnot_inj
  have hpair : ∃ d : ℕ, 1 ≤ d ∧
      (Int.fract (α * (d : ℕ)) < δ ∨ 1 - δ < Int.fract (α * (d : ℕ))) := by
    have hstep : ∀ (p q : Fin (M + 1)), p.val < q.val → bin p = bin q →
        ∃ d : ℕ, 1 ≤ d ∧ (Int.fract (α * d) < δ ∨ 1 - δ < Int.fract (α * d)) := by
      intro p q hpq hbpq
      have hfloor_eq : Nat.floor ((M : ℝ) * Int.fract (α * p.val)) =
          Nat.floor ((M : ℝ) * Int.fract (α * q.val)) := congrArg Fin.val hbpq
      have hdiff_lt : |Int.fract (α * q.val) - Int.fract (α * p.val)| < δ := by
        set fp := Int.fract (α * p.val)
        set fq := Int.fract (α * q.val)
        set n := Nat.floor ((M : ℝ) * fp)
        have h1 : (n : ℝ) ≤ (M : ℝ) * fp :=
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
        have h2 : (M : ℝ) * fp < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : (n : ℝ) ≤ (M : ℝ) * fq := by
          rw [hfloor_eq]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _))
        have h4 : (M : ℝ) * fq < (n : ℝ) + 1 := by rw [hfloor_eq]; exact Nat.lt_floor_add_one _
        have hM' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have hbd : |(M : ℝ) * (fq - fp)| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        rw [abs_mul, abs_of_pos hM'] at hbd
        have hdiv : |fq - fp| < 1 / (M : ℝ) := by rw [lt_div_iff₀ hM']; linarith
        exact lt_trans hdiv hM_inv
      let d : ℕ := q.val - p.val
      have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hpq
      refine ⟨d, hd1, ?_⟩
      have hd_eq : α * (d : ℕ) = α * q.val - α * p.val := by
        have : (d : ℝ) = (q.val : ℝ) - (p.val : ℝ) := Nat.cast_sub (le_of_lt hpq)
        rw [this]; ring
      have hfrac_sub : Int.fract (α * q.val) - Int.fract (α * p.val) =
          (α * d) - ((⌊α * q.val⌋ : ℝ) - (⌊α * p.val⌋ : ℝ)) := by
        rw [hd_eq]; unfold Int.fract; ring
      set diff := Int.fract (α * q.val) - Int.fract (α * p.val)
      have hdiff_ne0 : diff ≠ 0 := by
        intro h0
        rw [h0] at hfrac_sub
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrat : α = ((((⌊α * q.val⌋ - ⌊α * p.val⌋ : ℤ) : ℚ) / (d : ℚ) : ℚ) : ℝ) := by
          push_cast; rw [eq_div_iff hd_ne]; linarith
        exact hα ⟨_, hrat.symm⟩
      rcases lt_or_gt_of_ne hdiff_ne0 with hneg | hpos
      · right
        have hfr : Int.fract (α * d) = 1 + diff := by
          have h1 : 0 ≤ 1 + diff := by
            have := Int.fract_nonneg (α * q.val); have := Int.fract_lt_one (α * p.val); linarith
          have h2 : 1 + diff < 1 := by linarith
          have hfl : ⌊α * d⌋ = ⌊α * q.val⌋ - ⌊α * p.val⌋ - 1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
          unfold Int.fract; rw [hfl]; push_cast; linarith
        rw [hfr]
        rw [abs_of_neg hneg] at hdiff_lt
        linarith
      · left
        have hfr : Int.fract (α * d) = diff := by
          have h2 : diff < 1 := by
            have := Int.fract_lt_one (α * q.val); have := Int.fract_nonneg (α * p.val); linarith
          have hfl : ⌊α * d⌋ = ⌊α * q.val⌋ - ⌊α * p.val⌋ := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
          unfold Int.fract; rw [hfl]; push_cast; linarith
        rw [hfr]
        rw [abs_of_pos hpos] at hdiff_lt
        exact hdiff_lt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h | h
    · exact hstep i j h hij_eq
    · exact hstep j i h hij_eq.symm
  obtain ⟨d, hd1, hcase⟩ := hpair
  set r := Int.fract (α * d)
  have hr_pos : 0 < r := by
    have hnn := Int.fract_nonneg (α * d)
    have hne : r ≠ 0 := by
      intro h0
      have : α * (d : ℝ) = (⌊α * d⌋ : ℝ) := by unfold r Int.fract at h0; linarith
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact hα ⟨(⌊α * d⌋ : ℚ) / (d : ℚ), by push_cast; rw [div_eq_iff hd_ne]; linarith⟩
    exact lt_of_le_of_ne hnn hne.symm
  have hr_lt1 : r < 1 := Int.fract_lt_one (α * d)
  rcases hcase with hsmall | hlarge
  · let m : ℕ := Nat.floor (a / r) + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hmr_gt : a < (m : ℝ) * r := by
      have := Nat.lt_floor_add_one (a / r)
      have hm' : (m : ℝ) = (Nat.floor (a / r) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      rw [hm']
      have := (div_lt_iff₀ hr_pos).mp this
      linarith
    have hmr_lt : (m : ℝ) * r < b := by
      have hle : (Nat.floor (a / r) : ℝ) ≤ a / r :=
        Nat.floor_le (div_nonneg (le_of_lt ha) (le_of_lt hr_pos))
      have hm' : (m : ℝ) = (Nat.floor (a / r) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      rw [hm']
      have h1 : (Nat.floor (a / r) : ℝ) * r ≤ a := (le_div_iff₀ hr_pos).mp hle
      dsimp [δ] at hsmall; linarith
    refine ⟨m * d, Nat.mul_le_mul hm1 hd1, ?_⟩
    have hfr_eq : Int.fract (α * ((m * d : ℕ) : ℝ)) = (m : ℝ) * r := by
      have heq : α * ((m * d : ℕ) : ℝ) = (m : ℝ) * r + ((m : ℤ) * ⌊α * d⌋ : ℤ) := by
        dsimp [r]; unfold Int.fract; push_cast; ring
      rw [heq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by positivity, lt_trans hmr_lt hb⟩
    rw [hfr_eq]
    exact ⟨hmr_gt, hmr_lt⟩
  · set s := 1 - r
    have hs_pos : 0 < s := by linarith
    have hs_lt : s < δ := by linarith
    let m : ℕ := Nat.floor ((1 - b) / s) + 1
    have hm1 : 1 ≤ m := Nat.succ_pos _
    have hms_gt : 1 - b < (m : ℝ) * s := by
      have := Nat.lt_floor_add_one ((1 - b) / s)
      have hm' : (m : ℝ) = (Nat.floor ((1 - b) / s) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      rw [hm']
      have := (div_lt_iff₀ hs_pos).mp this
      linarith
    have hms_lt : (m : ℝ) * s < 1 - a := by
      have hle : (Nat.floor ((1 - b) / s) : ℝ) ≤ (1 - b) / s :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hs_pos))
      have hm' : (m : ℝ) = (Nat.floor ((1 - b) / s) : ℝ) + 1 := by dsimp [m]; push_cast; rfl
      rw [hm']
      have h1 : (Nat.floor ((1 - b) / s) : ℝ) * s ≤ 1 - b := (le_div_iff₀ hs_pos).mp hle
      dsimp [δ] at hs_lt; linarith
    refine ⟨m * d, Nat.mul_le_mul hm1 hd1, ?_⟩
    have hfr_eq : Int.fract (α * ((m * d : ℕ) : ℝ)) = 1 - (m : ℝ) * s := by
      have heq : α * ((m * d : ℕ) : ℝ) =
          (1 - (m : ℝ) * s) + (((m : ℤ) * (⌊α * d⌋ + 1) - 1 : ℤ) : ℝ) := by
        dsimp [s, r]; unfold Int.fract; push_cast; ring
      rw [heq, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr_eq]
    exact ⟨by linarith, by linarith⟩

private lemma count_true_before_nth_false_eq {f g : ℕ → Bool} (hfg : f = g)
    {N₁ N₂ T : ℕ}
    (hfN : f N₁ = false) (hgN : g N₂ = false)
    (hfF : ((Finset.range N₁).filter (fun m => f m = false)).card = T)
    (hgF : ((Finset.range N₂).filter (fun m => g m = false)).card = T) :
    ((Finset.range N₁).filter (fun m => f m = true)).card =
    ((Finset.range N₂).filter (fun m => g m = true)).card := by
  subst hfg
  have hN : N₁ = N₂ := by
    rcases lt_trichotomy N₁ N₂ with hlt | rfl | hlt
    · exfalso
      have hsub : (Finset.range N₁).filter (fun m => f m = false) ⊂
          (Finset.range N₂).filter (fun m => f m = false) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hlt)), ?_⟩
        intro heq
        have hmem : N₁ ∈ (Finset.range N₂).filter (fun m => f m = false) := by
          rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hlt, hfN⟩
        rw [← heq, Finset.mem_filter, Finset.mem_range] at hmem
        exact lt_irrefl _ hmem.1
      have := Finset.card_lt_card hsub
      omega
    · rfl
    · exfalso
      have hsub : (Finset.range N₂).filter (fun m => f m = false) ⊂
          (Finset.range N₁).filter (fun m => f m = false) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hlt)), ?_⟩
        intro heq
        have hmem : N₂ ∈ (Finset.range N₁).filter (fun m => f m = false) := by
          rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hlt, hgN⟩
        rw [← heq, Finset.mem_filter, Finset.mem_range] at hmem
        exact lt_irrefl _ hmem.1
      have := Finset.card_lt_card hsub
      omega
  subst hN; rfl

private lemma ribbon_counts_at_k {c u : ℝ} (hc0 : 0 < c) (hu0 : 0 < u) (huc : u + c < 1)
    (hreg : IsRegularPentagrid (paramVec c u))
    {seq : ℕ → TileIx} (hrib : IsPositiveRibbonEnum (paramVec c u) seq)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ N : ℕ, isFat (seq N) = false ∧
      ((Finset.range N).filter (fun m => isFat (seq m) = false)).card = 2 * k ∧
      ((Finset.range N).filter (fun m => isFat (seq m) = true)).card =
        Nat.floor (phi * k + u) + Nat.floor (phi * k + u + c) := by
  let γ := paramVec c u
  have hreal : RealizesStartTile γ := paramVec_realizes_of_regular hreg hu0 hc0 huc
  have hγ0 : γ 0 = 0 := rfl
  have hmono : StrictMono (fun m => (gridIntersect γ (seq m)).im) :=
    strictMono_nat_of_lt_succ hrib.2.2.1
  let qk : TileIx := (⟨(0, 2), by decide⟩, 0, (k : ℤ))
  have hqk_im : (gridIntersect γ qk).im = (k : ℝ) / s2 := by
    rw [line0_im_eq hγ0 rfl rfl]
    simp [qk, γ, paramVec, starVec_2_im]
  obtain ⟨N, hN⟩ := hrib.2.2.2 qk rfl rfl (by rw [hqk_im]; exact div_nonneg (Nat.cast_nonneg k) (le_of_lt s2_pos))
  have hseq_inj : Function.Injective seq := fun m n hmn =>
    hmono.injective (congrArg (fun q => (gridIntersect γ q).im) hmn)
  have hseq_lt_iff : ∀ m : ℕ, m < N ↔ (gridIntersect γ (seq m)).im < (k : ℝ) / s2 := by
    intro m
    rw [← hqk_im, ← hN]
    exact hmono.lt_iff_lt.symm
  have hseq_nn : ∀ m : ℕ, 0 ≤ (gridIntersect γ (seq m)).im := by
    intro m
    have h0 : (gridIntersect γ (seq 0)).im = 0 := by rw [hrib.1, hreal.2.1]; simp
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact le_of_eq h0.symm
    · exact le_of_lt (h0 ▸ hmono hmpos)
  have hnotInt1 : ∀ m : ℤ, phi * (k : ℝ) + u ≠ (m : ℝ) := by
    intro m hm
    have hz0 : gridCoord γ 0 ⟨0, (k : ℝ) / s2⟩ = (0 : ℤ) := by
      simp [gridCoord_eq, starVec_0_re, starVec_0_im, γ, paramVec]
    have hz2 : gridCoord γ 2 ⟨0, (k : ℝ) / s2⟩ = (k : ℤ) := by
      simp [gridCoord_eq, starVec_2_im, γ, paramVec]; field_simp [ne_of_gt s2_pos]
    have hz1 : gridCoord γ 1 ⟨0, (k : ℝ) / s2⟩ = m := by
      simp only [gridCoord_eq, starVec_1_im, s1_eq_phi_mul_s2, γ, paramVec,
        Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, zero_add]
      have : (k : ℝ) / s2 * (phi * s2) + u = phi * (k : ℝ) + u := by
        field_simp [ne_of_gt s2_pos]
      rw [this, hm]
    exact hreg.2 0 1 2 (by decide) (by decide) (by decide) 0 m k ⟨0, (k : ℝ) / s2⟩ ⟨hz0, hz1, hz2⟩
  have hnotInt4 : ∀ m : ℤ, phi * (k : ℝ) + u + c ≠ (m : ℝ) := by
    intro m hm
    have hz0 : gridCoord γ 0 ⟨0, (k : ℝ) / s2⟩ = (0 : ℤ) := by
      simp [gridCoord_eq, starVec_0_re, starVec_0_im, γ, paramVec]
    have hz2 : gridCoord γ 2 ⟨0, (k : ℝ) / s2⟩ = (k : ℤ) := by
      simp [gridCoord_eq, starVec_2_im, γ, paramVec]; field_simp [ne_of_gt s2_pos]
    have hz4 : gridCoord γ 4 ⟨0, (k : ℝ) / s2⟩ = ((-m : ℤ) : ℝ) := by
      simp only [gridCoord_eq, starVec_4_im, s1_eq_phi_mul_s2, γ, paramVec,
        Matrix.cons_val, zero_mul, zero_add, Int.cast_neg]
      have : (k : ℝ) / s2 * -(phi * s2) + -(u + c) = -(phi * (k : ℝ) + u + c) := by
        field_simp [ne_of_gt s2_pos]; ring
      rw [this, hm]
    exact hreg.2 0 2 4 (by decide) (by decide) (by decide) 0 k (-m) ⟨0, (k : ℝ) / s2⟩ ⟨hz0, hz2, hz4⟩
  let T2 : Finset TileIx := (Finset.range k).image (fun n : ℕ => (⟨(0, 2), by decide⟩, 0, (n : ℤ)))
  let T3 : Finset TileIx := (Finset.range k).image (fun n : ℕ => (⟨(0, 3), by decide⟩, 0, -(n : ℤ)))
  let F1 : Finset TileIx := (Finset.Icc 1 (Nat.floor (phi * k + u))).image
    (fun n : ℕ => (⟨(0, 1), by decide⟩, 0, (n : ℤ)))
  let F4 : Finset TileIx := (Finset.Icc 1 (Nat.floor (phi * k + u + c))).image
    (fun n : ℕ => (⟨(0, 4), by decide⟩, 0, -(n : ℤ)))
  have hT2_card : T2.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h; have := congrArg (fun q : TileIx => q.2.2) h; dsimp at this; exact_mod_cast this
  have hT3_card : T3.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h; have := congrArg (fun q : TileIx => q.2.2) h; dsimp at this; omega
  have hF1_card : F1.card = Nat.floor (phi * k + u) := by
    rw [Finset.card_image_of_injective, Nat.card_Icc]; omega
    intro a b h; have := congrArg (fun q : TileIx => q.2.2) h; dsimp at this; exact_mod_cast this
  have hF4_card : F4.card = Nat.floor (phi * k + u + c) := by
    rw [Finset.card_image_of_injective, Nat.card_Icc]; omega
    intro a b h; have := congrArg (fun q : TileIx => q.2.2) h; dsimp at this; omega
  have hdisjT : Disjoint T2 T3 := by
    rw [Finset.disjoint_left]
    intro q hq2 hq3
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq2
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq3
    have := congrArg (fun x : TileIx => x.1.1.2) h; simp at this
  have hdisjF : Disjoint F1 F4 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq4
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hq4
    have := congrArg (fun x : TileIx => x.1.1.2) h; simp at this
  have himg_thin : ((Finset.range N).filter (fun m => isFat (seq m) = false)).image seq = T2 ∪ T3 := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨m, ⟨hmN, hthin⟩, rfl⟩
      have ⟨hr0, hkr0⟩ := hrib.2.1 m
      have him_nn := hseq_nn m
      have him_lt : (gridIntersect γ (seq m)).im < (k : ℝ) / s2 := (hseq_lt_iff m).mp hmN
      have him_eq := line0_im_eq hγ0 hr0 hkr0
      rcases hq : seq m with ⟨⟨⟨r', s'⟩, hlt'⟩, kr', ks'⟩
      rw [hq] at hr0 hkr0 hthin him_nn him_lt him_eq
      simp only at hr0 hkr0
      subst hr0 hkr0
      rcases fin5_cases s' with rfl | rfl | rfl | rfl | rfl
      · exact absurd hlt' (by decide)
      · simp [isFat] at hthin
      · left
        rw [Finset.mem_image]
        rw [him_eq] at him_nn him_lt
        simp only [starVec_2_im, γ, paramVec, Matrix.cons_val, sub_zero] at him_nn him_lt
        have hks_nn : 0 ≤ ks' := by
          have : (0 : ℝ) ≤ (ks' : ℝ) := (div_nonneg_iff.mp him_nn).elim And.left
            (fun h => absurd h.2 (not_le_of_gt s2_pos))
          exact_mod_cast this
        have hks_lt : ks' < k := by
          have : (ks' : ℝ) < (k : ℝ) := (div_lt_div_iff_of_pos_right s2_pos).mp him_lt
          exact_mod_cast this
        refine ⟨ks'.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> simp [Int.toNat_of_nonneg hks_nn]
      · right
        rw [Finset.mem_image]
        rw [him_eq] at him_nn him_lt
        simp only [starVec_3_im, γ, paramVec, Matrix.cons_val] at him_nn him_lt
        have him_eq' : ((ks' : ℝ) - c) / -s2 = (c - (ks' : ℝ)) / s2 := by ring
        rw [him_eq'] at him_nn him_lt
        have hks_le0 : ks' ≤ 0 := by
          have : 0 ≤ c - (ks' : ℝ) := (div_nonneg_iff.mp him_nn).elim And.left
            (fun h => absurd h.2 (not_le_of_gt s2_pos))
          have h1 : ks' < (1 : ℤ) := by exact_mod_cast (show (ks' : ℝ) < 1 by linarith)
          omega
        have hks_gt : -(k : ℤ) < ks' := by
          have : c - (ks' : ℝ) < (k : ℝ) := (div_lt_div_iff_of_pos_right s2_pos).mp him_lt
          have : (-(k : ℤ) : ℝ) < (ks' : ℝ) := by push_cast; linarith
          exact_mod_cast this
        refine ⟨(-ks').toNat, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> simp [Int.toNat_of_nonneg (show 0 ≤ -ks' by omega)]
      · simp [isFat] at hthin
    · rintro (hq2 | hq3)
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq2
        rw [Finset.mem_range] at hn
        have him : (gridIntersect γ (⟨(0, 2), by decide⟩, 0, (n : ℤ))).im = (n : ℝ) / s2 := by
          rw [line0_im_eq hγ0 rfl rfl]; simp [starVec_2_im, γ, paramVec]
        obtain ⟨m, hm⟩ := hrib.2.2.2 _ rfl rfl
          (by rw [him]; exact div_nonneg (Nat.cast_nonneg n) (le_of_lt s2_pos))
        refine ⟨m, ⟨(hseq_lt_iff m).mpr ?_, by rw [hm]; rfl⟩, hm⟩
        rw [hm, him]; exact (div_lt_div_iff_of_pos_right s2_pos).mpr (Nat.cast_lt.mpr hn)
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq3
        rw [Finset.mem_range] at hn
        have him : (gridIntersect γ (⟨(0, 3), by decide⟩, 0, -(n : ℤ))).im = ((n : ℝ) + c) / s2 := by
          rw [line0_im_eq hγ0 rfl rfl]; simp [starVec_3_im, γ, paramVec]; ring
        obtain ⟨m, hm⟩ := hrib.2.2.2 _ rfl rfl
          (by rw [him]; exact div_nonneg (by positivity) (le_of_lt s2_pos))
        refine ⟨m, ⟨(hseq_lt_iff m).mpr ?_, by rw [hm]; rfl⟩, hm⟩
        rw [hm, him]
        apply (div_lt_div_iff_of_pos_right s2_pos).mpr
        have : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hn
        linarith
  have himg_fat : ((Finset.range N).filter (fun m => isFat (seq m) = true)).image seq = F1 ∪ F4 := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨m, ⟨hmN, hfat⟩, rfl⟩
      have ⟨hr0, hkr0⟩ := hrib.2.1 m
      have him_nn := hseq_nn m
      have him_lt : (gridIntersect γ (seq m)).im < (k : ℝ) / s2 := (hseq_lt_iff m).mp hmN
      have him_eq := line0_im_eq hγ0 hr0 hkr0
      rcases hq : seq m with ⟨⟨⟨r', s'⟩, hlt'⟩, kr', ks'⟩
      rw [hq] at hr0 hkr0 hfat him_nn him_lt him_eq
      simp only at hr0 hkr0
      subst hr0 hkr0
      rcases fin5_cases s' with rfl | rfl | rfl | rfl | rfl
      · exact absurd hlt' (by decide)
      · left
        rw [Finset.mem_image]
        rw [him_eq] at him_nn him_lt
        simp only [starVec_1_im, γ, paramVec, Matrix.cons_val_one, Matrix.cons_val_zero] at him_nn him_lt
        have hks_ge1 : 1 ≤ ks' := by
          have : 0 ≤ (ks' : ℝ) - u := (div_nonneg_iff.mp him_nn).elim And.left
            (fun h => absurd h.2 (not_le_of_gt s1_pos))
          have h0 : (0 : ℤ) < ks' := by exact_mod_cast (show (0 : ℝ) < (ks' : ℝ) by linarith)
          omega
        have hks_lt : (ks' : ℝ) < phi * (k : ℝ) + u := by
          have h1 : (ks' : ℝ) - u < (k : ℝ) / s2 * s1 := (div_lt_iff₀ s1_pos).mp him_lt
          have h2 : (k : ℝ) / s2 * s1 = phi * (k : ℝ) := by
            rw [s1_eq_phi_mul_s2]; field_simp [ne_of_gt s2_pos]
          linarith
        refine ⟨ks'.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · rw [Nat.le_floor_iff (by have := phi_bounds.1; positivity)]
          have : (ks'.toNat : ℝ) = (ks' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          linarith
        · ext <;> simp [Int.toNat_of_nonneg (show 0 ≤ ks' by omega)]
      · simp [isFat] at hfat
      · simp [isFat] at hfat
      · right
        rw [Finset.mem_image]
        rw [him_eq] at him_nn him_lt
        simp only [starVec_4_im, γ, paramVec, Matrix.cons_val] at him_nn him_lt
        have him_eq' : ((ks' : ℝ) - -(u + c)) / -s1 = (-(ks' : ℝ) - (u + c)) / s1 := by ring
        rw [him_eq'] at him_nn him_lt
        have hks_le : ks' ≤ -1 := by
          have : 0 ≤ -(ks' : ℝ) - (u + c) := (div_nonneg_iff.mp him_nn).elim And.left
            (fun h => absurd h.2 (not_le_of_gt s1_pos))
          have h0 : ks' < (0 : ℤ) := by exact_mod_cast (show (ks' : ℝ) < 0 by linarith)
          omega
        have hks_lt : -(ks' : ℝ) < phi * (k : ℝ) + u + c := by
          have h1 : -(ks' : ℝ) - (u + c) < (k : ℝ) / s2 * s1 := (div_lt_iff₀ s1_pos).mp him_lt
          have h2 : (k : ℝ) / s2 * s1 = phi * (k : ℝ) := by
            rw [s1_eq_phi_mul_s2]; field_simp [ne_of_gt s2_pos]
          linarith
        refine ⟨(-ks').toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
        · rw [Nat.le_floor_iff (by have := phi_bounds.1; positivity)]
          have : ((-ks').toNat : ℝ) = -(ks' : ℝ) := by
            have h1 := Int.toNat_of_nonneg (show 0 ≤ -ks' by omega)
            have h2 : (((-ks').toNat : ℤ) : ℝ) = ((-ks' : ℤ) : ℝ) := by exact_mod_cast h1
            push_cast at h2; exact h2
          linarith
        · ext <;> simp [Int.toNat_of_nonneg (show 0 ≤ -ks' by omega)]
    · rintro (hq1 | hq4)
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq1
        rw [Finset.mem_Icc] at hn
        have him : (gridIntersect γ (⟨(0, 1), by decide⟩, 0, (n : ℤ))).im = ((n : ℝ) - u) / s1 := by
          rw [line0_im_eq hγ0 rfl rfl]; simp [starVec_1_im, γ, paramVec]
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        obtain ⟨m, hm⟩ := hrib.2.2.2 _ rfl rfl (by rw [him]; exact div_nonneg (by linarith) (le_of_lt s1_pos))
        refine ⟨m, ⟨(hseq_lt_iff m).mpr ?_, by rw [hm]; rfl⟩, hm⟩
        rw [hm, him, div_lt_iff₀ s1_pos]
        have h2 : (k : ℝ) / s2 * s1 = phi * (k : ℝ) := by
          rw [s1_eq_phi_mul_s2]; field_simp [ne_of_gt s2_pos]
        rw [h2]
        have hle : (n : ℝ) ≤ phi * (k : ℝ) + u :=
          (Nat.le_floor_iff (by have := phi_bounds.1; positivity)).mp hn.2
        have hne : phi * (k : ℝ) + u ≠ (n : ℝ) := by simpa using hnotInt1 (n : ℤ)
        have hlt_n : (n : ℝ) < phi * (k : ℝ) + u := lt_of_le_of_ne hle hne.symm
        linarith
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq4
        rw [Finset.mem_Icc] at hn
        have him : (gridIntersect γ (⟨(0, 4), by decide⟩, 0, -(n : ℤ))).im = ((n : ℝ) - (u + c)) / s1 := by
          rw [line0_im_eq hγ0 rfl rfl]; simp [starVec_4_im, γ, paramVec]; ring
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        obtain ⟨m, hm⟩ := hrib.2.2.2 _ rfl rfl (by rw [him]; exact div_nonneg (by linarith) (le_of_lt s1_pos))
        refine ⟨m, ⟨(hseq_lt_iff m).mpr ?_, by rw [hm]; rfl⟩, hm⟩
        rw [hm, him, div_lt_iff₀ s1_pos]
        have h2 : (k : ℝ) / s2 * s1 = phi * (k : ℝ) := by
          rw [s1_eq_phi_mul_s2]; field_simp [ne_of_gt s2_pos]
        rw [h2]
        have hle : (n : ℝ) ≤ phi * (k : ℝ) + u + c :=
          (Nat.le_floor_iff (by have := phi_bounds.1; positivity)).mp hn.2
        have hne : phi * (k : ℝ) + u + c ≠ (n : ℝ) := by simpa using hnotInt4 (n : ℤ)
        have hlt_n : (n : ℝ) < phi * (k : ℝ) + u + c := lt_of_le_of_ne hle hne.symm
        linarith
  refine ⟨N, by rw [hN]; rfl, ?_, ?_⟩
  · rw [← Finset.card_image_of_injective _ hseq_inj, himg_thin, Finset.card_union_of_disjoint hdisjT,
      hT2_card, hT3_card]; omega
  · rw [← Finset.card_image_of_injective _ hseq_inj, himg_fat, Finset.card_union_of_disjoint hdisjF,
      hF1_card, hF4_card]

private lemma part3_uncountable :
    ¬ Set.Countable {s : ℕ → Bool |
      ∃ (γ : Fin 5 → ℝ) (seq : ℕ → TileIx),
        RealizesStartTile γ ∧ IsPositiveRibbonEnum γ seq ∧ s = fun n => isFat (seq n)} := by
  set c : ℚ := 1 / 5
  have hc0 : (0 : ℝ) < (c : ℝ) := by norm_num [c]
  have hc1 : (c : ℝ) < 1 := by norm_num [c]
  let Reg := {u : ℝ | u ∈ Set.Ioo (0 : ℝ) (4 / 5) ∧ IsRegularPentagrid (paramVec (c : ℝ) u)}
  have hReg_unc : ¬ Reg.Countable := reg_Ioo_uncountable hc0 hc1 (by norm_num)
  have hRib : ∀ u : Reg, ∃ seq : ℕ → TileIx, IsPositiveRibbonEnum (paramVec (c : ℝ) u.1) seq := by
    intro u
    have hreal : RealizesStartTile (paramVec (c : ℝ) u.1) :=
      paramVec_realizes_of_regular u.2.2 u.2.1.1 hc0 (by have := u.2.1.2; norm_num [c]; linarith)
    exact exists_positive_ribbon_enum hreal
  let seqOf : Reg → (ℕ → TileIx) := fun u => (hRib u).choose
  let bitOf : Reg → (ℕ → Bool) := fun u n => isFat (seqOf u n)
  have hbit_inj : Function.Injective bitOf := by
    intro u₁ u₂ heq
    apply Subtype.ext
    by_contra hne
    have hstep : ∀ (v₁ v₂ : Reg), v₁.1 < v₂.1 → bitOf v₁ ≠ bitOf v₂ := by
      intro v₁ v₂ hlt hbeq
      have ha : 0 < 1 - v₂.1 := by have := v₂.2.1.2; linarith
      have hab : 1 - v₂.1 < 1 - v₁.1 := by linarith
      have hb : 1 - v₁.1 < 1 := by have := v₁.2.1.1; linarith
      obtain ⟨k, hk1, hfr_lo, hfr_hi⟩ := dense_fract_irrational irrational_phi ha hab hb
      obtain ⟨N₁, hN₁_f, hN₁_T, hN₁_F⟩ := ribbon_counts_at_k hc0 v₁.2.1.1
        (by have := v₁.2.1.2; norm_num [c]; linarith) v₁.2.2 (hRib v₁).choose_spec k hk1
      obtain ⟨N₂, hN₂_f, hN₂_T, hN₂_F⟩ := ribbon_counts_at_k hc0 v₂.2.1.1
        (by have := v₂.2.1.2; norm_num [c]; linarith) v₂.2.2 (hRib v₂).choose_spec k hk1
      have hcnt_eq := count_true_before_nth_false_eq hbeq hN₁_f hN₂_f hN₁_T hN₂_T
      rw [hN₁_F, hN₂_F] at hcnt_eq
      have hphik_nn : 0 ≤ phi * (k : ℝ) := by have := phi_bounds.1; positivity
      have hfl1 : Nat.floor (phi * k + v₁.1) = Nat.floor (phi * k) := by
        rw [Nat.floor_eq_iff (by linarith [v₁.2.1.1])]
        have hfl_eq : (Nat.floor (phi * k) : ℝ) = (⌊phi * k⌋ : ℝ) := by
          rw [← Int.natCast_floor_eq_floor hphik_nn]; norm_cast
        constructor
        · linarith [Nat.floor_le hphik_nn, v₁.2.1.1]
        · unfold Int.fract at hfr_hi; linarith
      have hfl2 : Nat.floor (phi * k) + 1 ≤ Nat.floor (phi * k + v₂.1) := by
        rw [Nat.le_floor_iff (by linarith [v₂.2.1.1])]
        have hfl_eq : (Nat.floor (phi * k) : ℝ) = (⌊phi * k⌋ : ℝ) := by
          rw [← Int.natCast_floor_eq_floor hphik_nn]; norm_cast
        push_cast; unfold Int.fract at hfr_lo; linarith
      have hfl3 : Nat.floor (phi * k + v₁.1 + c) ≤ Nat.floor (phi * k + v₂.1 + c) :=
        Nat.floor_mono (by linarith)
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact hstep u₁ u₂ h heq
    · exact hstep u₂ u₁ h heq.symm
  intro hS_cnt
  have himg_sub : Set.range bitOf ⊆ {s : ℕ → Bool |
      ∃ (γ : Fin 5 → ℝ) (seq : ℕ → TileIx),
        RealizesStartTile γ ∧ IsPositiveRibbonEnum γ seq ∧ s = fun n => isFat (seq n)} := by
    rintro s ⟨u, rfl⟩
    have hreal : RealizesStartTile (paramVec (c : ℝ) u.1) :=
      paramVec_realizes_of_regular u.2.2 u.2.1.1 hc0 (by have := u.2.1.2; norm_num [c]; linarith)
    exact ⟨paramVec (c : ℝ) u.1, seqOf u, hreal, (hRib u).choose_spec, rfl⟩
  have hrange_cnt : (Set.range bitOf).Countable := hS_cnt.mono himg_sub
  have : Countable (Set.range bitOf) := hrange_cnt.to_subtype
  have : Countable Reg := Function.Injective.countable
    (f := fun u => (⟨bitOf u, ⟨u, rfl⟩⟩ : Set.range bitOf))
    (fun _ _ h => hbit_inj (congrArg Subtype.val h))
  exact hReg_unc (Set.countable_coe_iff.mp inferInstance)

end OMA.P_mo_310460

theorem OMA.solution : type_of% @OMA.S_mo_310460.main := by
  refine ⟨?_, OMA.P_mo_310460.part2_nonuniqueness, OMA.P_mo_310460.part3_uncountable⟩
  intro γ hγ
  exact ⟨fun q er es => OMA.P_mo_310460.vertex_index_bounds hγ.1 q er es,
    fun q er es => OMA.P_mo_310460.rhombus_unit_edges γ q er es,
    OMA.P_mo_310460.exists_radial_enum hγ,
    OMA.P_mo_310460.exists_positive_ribbon hγ⟩
