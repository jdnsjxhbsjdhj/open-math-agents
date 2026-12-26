import OMAStatements.S_mo_441169

open OMA.S_mo_441169
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_441169.main := by
  have iSq := Complex.I_sq
  have hskew (n : ℕ) (u v : Fin n → ℂ) :
      hermH n v u = star (hermH n u v) := by
    simp [hermH, star_sum, star_mul, mul_comm]
  have hi (n : ℕ) (u v : Fin n → ℂ) :
      hermH n u (fun j => Complex.I * v j) = hermH n u v * Complex.I := by
    rw [hermH, hermH, Finset.sum_mul]
    congr 1
    ext j
    ring
  have hii (n : ℕ) (u v : Fin n → ℂ) :
      hermH n (fun j => Complex.I * u j) (fun j => Complex.I * v j) =
        hermH n u v := by
    unfold hermH
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul, Complex.star_def, Complex.conj_I]
    calc
      _ = -(Complex.I ^ 2) * (star (u j) * v j) := by
        change (star (u j) * -Complex.I) * (Complex.I * v j) = _
        ring
      _ = _ := by simp [iSq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z
    simp [fermatQ, mul_pow, Finset.mul_sum]
  · let s : ℂ := (Real.sqrt 2 : ℝ)
    have hs : s ^ 2 = 2 := by
      change ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hb : ((1 + Complex.I) / s) ^ 2 = Complex.I := by
      rw [div_pow, hs, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)]
      linear_combination iSq
    let p : Fin 4 → ℂ := fun j => if j = 0 then 1 else if j = 1 then (1 + Complex.I) / s else 0
    refine ⟨p, ?_, ?_⟩
    · intro hp
      simpa [p] using congrFun hp 0
    · have hb4 : ((1 + Complex.I) / s) ^ 4 = -1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hb, iSq]
      simp [fermatQ, Fin.sum_univ_succ, p, hb4]
  · intro z hz h
    apply hz
    funext j
    have hj : (4 : ℂ) * (z j)^3 = 0 := congrFun h j
    exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp
      ((mul_eq_zero.mp hj).resolve_left (by norm_num))
  · intro n u v
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [stdOmega, hskew n u v, Complex.star_def]
    · simp [stdOmega, stdG, hi, Complex.mul_im]
    · simp [stdOmega, hii]
    · intro hu
      rw [stdOmega, hi]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      unfold hermH
      rw [Complex.re_sum]
      have hpos (j : Fin n) : (star (u j) * u j).re =
          (u j).re ^ 2 + (u j).im ^ 2 := by
        simp [Complex.star_def, Complex.mul_re, pow_two]
      simp_rw [hpos]
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
        by_contra! h
        exact hu (funext h)
      have hp : 0 < (u j).re ^ 2 + (u j).im ^ 2 := by
        by_contra! h
        have hr : (u j).re = 0 := by nlinarith [sq_nonneg (u j).im]
        have hm : (u j).im = 0 := by nlinarith [sq_nonneg (u j).re]
        exact hj (Complex.ext hr hm)
      exact lt_of_lt_of_le hp
        (Finset.single_le_sum (fun k _ => add_nonneg (sq_nonneg (u k).re) (sq_nonneg (u k).im))
          (Finset.mem_univ j))
  · intro n U hU u v
    suffices h : hermH n (U.mulVec u) (U.mulVec v) = hermH n u v by
      exact ⟨h, congrArg Complex.im h⟩
    classical
    unfold hermH
    calc
      _ = ∑ i, ∑ j, ∑ k, star (u j) * (star (U i j) * U i k) * v k := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ j, ∑ k, star (u j) * ((U.conjTranspose * U) j k) * v k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum,
          Finset.sum_mul]
      _ = _ := by
        simp [hU, Matrix.one_apply]
  · intro n x y
    simp [stdOmega, hermH, Complex.im_sum, Complex.star_def, Complex.mul_im]
  · intro θ w
    let e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let d : ℂ := Complex.exp (-(Complex.I * (θ : ℂ)))
    have he : ‖e‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
    have hd : ‖d‖ = 1 := by simp [d, Complex.norm_exp, Complex.mul_re]
    have hde : d * e = 1 := by
      dsimp [d, e]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    change (d * w).re ≤ ‖w‖ ∧
      ((d * w).re = ‖w‖ ↔ ∃ r : ℝ, 0 ≤ r ∧ w = (r : ℂ) * e)
    have hn : ‖d * w‖ = ‖w‖ := by simp [norm_mul, hd]
    refine ⟨hn ▸ Complex.re_le_norm (d * w), ?_⟩
    constructor
    · intro h
      refine ⟨‖w‖, norm_nonneg _, ?_⟩
      have hsq : (d * w).re ^ 2 + (d * w).im ^ 2 = ‖d * w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq, pow_two]
      have hm : (d * w).im = 0 := by
        rw [hn, h] at hsq
        nlinarith
      have hreal : d * w = (‖w‖ : ℂ) := Complex.ext h hm
      calc
        w = (d * w) * e := by rw [mul_right_comm, hde, one_mul]
        _ = _ := by rw [hreal]
    · rintro ⟨r, hr, rfl⟩
      rw [← mul_left_comm (r : ℂ) d e, hde, mul_one, norm_mul, he, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.ofReal_re]
