import OMAStatements.S_mo_445570
import Mathlib

-- ID: mo-445570
-- UTC: 2026-12-25T07:35:42Z
-- SHA: 9f9ace53b5682c1b4b9f617769620cda4e1f8822
-- Local statement commit: f4d831d448f8376a6647417c08c9aec5dae111bd
-- Model: GPT-6

open MeasureTheory OMA.S_mo_445570

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_445570.main := by
  intro Ω Ω' _ _ P Q _ _ m v X Z B osc F A C δ ha hc smooth d2 d3 symm
    ix iz ib sx sz s0 lx lz qx qz rx rz cx cz variance bridge ir ho os io
  let R := fun x : ℝ => min (A*x^2) (C/6*|x|^3)
  have tay (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
      (h2 : ∀ t, |iteratedDeriv 2 f t| ≤ A) (h3 : ∀ t, |iteratedDeriv 3 f t| ≤ C)
      (x : ℝ) :
      |f x - f 0 - deriv f 0 * x - iteratedDeriv 2 f 0 / 2 * x^2| ≤ R x := by
    by_cases h : 0 = x
    · subst x; simp [R]
    obtain ⟨y,_,ey⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h
      ((hf.of_le (by norm_num)).contDiffOn)
    obtain ⟨z,_,ez⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) h
      ((hf.of_le (by norm_num)).contDiffOn)
    have e (i : ℕ) (hi : i ≤ 3) : iteratedDerivWithin i f (Set.uIcc 0 x) 0 = iteratedDeriv i f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h)
        (hf.of_le (by exact_mod_cast hi)).contDiffAt Set.left_mem_uIcc
    rw [taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0] at ez
    rw [taylorWithinEval_succ _ 0] at ey
    norm_num [e 1 (by decide),e 2 (by decide),Nat.factorial,smul_eq_mul] at ey ez
    apply le_min
    · rw [show f x - f 0 - deriv f 0 * x - iteratedDeriv 2 f 0 / 2 * x^2 =
          (iteratedDeriv 2 f y - iteratedDeriv 2 f 0) * x^2 / 2 by linarith only [ey],
          abs_div,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_pos (by norm_num : (0:ℝ)<2)]
      have b := (abs_sub _ _).trans (add_le_add (h2 y) (h2 0))
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg x)]
    · rw [show f x - f 0 - deriv f 0 * x - iteratedDeriv 2 f 0 / 2 * x^2 =
          iteratedDeriv 3 f z * x^3 / 6 by linarith only [ez],
          abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
      linarith only [mul_le_mul_of_nonneg_right (h3 z) (show 0 ≤ |x|^3 by positivity)]
  let f := stepFun F v X Z
  have rem (k : Fin m) (p : Ω × Ω') (x : ℝ) :
      |f k p x - f k p 0 - deriv (f k p) 0 * x - iteratedDeriv 2 (f k p) 0 / 2 * x^2| ≤ R x := by
    let w := polygonalPath v (hybrid X Z k p 0)
    have eq : f k p = fun u => F (fun s => w s + u * cellRamp v k s) := by
      funext u; apply congrArg F; funext s
      unfold w polygonalPath
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp [hybrid]
      · intro j _ hj; simp [hybrid,hj]
      · simp
    rw [eq]
    exact tay _ (smooth w k) (d2 w k) (d3 w k) x
  let μ := P.prod Q
  have bound (g h : Ω × Ω' → ℝ) (ih : Integrable h μ) (b : ∀ p, |g p| ≤ h p) :
      |∫ p, g p ∂μ| ≤ ∫ p, h p ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := g) ih
      (Filter.Eventually.of_forall fun p => by simpa using b p)
  have compare (k : Fin m) (U : Ω × Ω' → ℝ)
      (i : Integrable (fun p => f k p (U p)) μ)
      (l : Integrable (fun p => deriv (f k p) 0 * U p) μ)
      (q : Integrable (fun p => iteratedDeriv 2 (f k p) 0 / 2 * U p ^ 2) μ)
      (r : Integrable (fun p => R (U p)) μ)
      (c : ∫ p, deriv (f k p) 0 * U p ∂μ = 0) :
      |(∫ p, f k p (U p) ∂μ) - (∫ p, f k p 0 ∂μ) -
        (∫ p, iteratedDeriv 2 (f k p) 0 * U p ^ 2 ∂μ) / 2| ≤ ∫ p, R (U p) ∂μ := by
    have H := bound _ _ r (fun p => rem k p (U p))
    have i0 : Integrable (fun p => f k p 0) μ := s0 k
    rw [integral_sub ((i.sub' i0).sub' l) q, integral_sub (i.sub' i0) l,
        integral_sub i i0, c, sub_zero] at H
    simpa only [div_mul_eq_mul_div,integral_div] using H
  let H := fun n : ℕ => ∫ p : Ω × Ω', F (polygonalPath v
    (fun j => if j.val < n then X j p.1 else Z j p.2)) ∂μ
  let cost := fun k => (∫ w, R (X k w) ∂P) + ∫ w, R (Z k w) ∂Q
  have step (k : Fin m) : |H (k.val+1) - H k.val| ≤ A/2 * δ k + cost k := by
    have eX : H (k.val+1) = ∫ p, f k p (X k p.1) ∂μ := by
      unfold H f stepFun
      congr 1; funext p; apply congrArg F; apply congrArg (polygonalPath v)
      funext j; unfold hybrid; by_cases h : j = k
      · subst j; simp
      · split_ifs <;> first | rfl | omega
    have eZ : H k.val = ∫ p, f k p (Z k p.2) ∂μ := by
      unfold H f stepFun
      congr 1; funext p; apply congrArg F; apply congrArg (polygonalPath v)
      funext j; unfold hybrid; by_cases h : j = k
      · subst j; simp
      · simp [h]
    have bx := compare k (fun p => X k p.1) (sx k) (lx k) (qx k) ((rx k).comp_fst Q) (cx k)
    have bz := compare k (fun p => Z k p.2) (sz k) (lz k) (qz k) ((rz k).comp_snd P) (cz k)
    have fst (g : Ω → ℝ) : (∫ p, g p.1 ∂μ) = ∫ w, g w ∂P := by
      simp [μ,integral_fun_fst]
    have snd (g : Ω' → ℝ) : (∫ p, g p.2 ∂μ) = ∫ w, g w ∂Q := by
      simp [μ,integral_fun_snd]
    rw [fst (fun w => R (X k w))] at bx
    rw [snd (fun w => R (Z k w))] at bz
    rw [eX,eZ]
    have alg (x z t u w b c d : ℝ) (hx : |x-t-u/2| ≤ b) (hz : |z-t-w/2| ≤ c)
        (hu : |u-w| ≤ A*d) : |x-z| ≤ A/2*d+(b+c) := by
      rw [abs_le] at *
      constructor <;> linarith only [hx,hz,hu]
    exact alg _ _ _ _ _ _ _ _ bx bz (variance k)
  have total : |H m - H 0| ≤ A/2 * ∑ k, δ k + ∑ k, cost k := by
    rw [← Finset.sum_range_sub H m, ← Fin.sum_univ_eq_sum_range
      (fun i => H (i+1) - H i) m, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => step k)
  let W := fun w => polygonalPath v (fun j => Z j w)
  let Y := fun w => polygonalPath v (fun j => X j w)
  have em : H m = ∫ w, F (Y w) ∂P := by
    simp [H,μ,Y]
    rw [integral_fun_fst (fun w => F (Y w))]; simp [Y]
  have e0 : H 0 = ∫ w, F (W w) ∂Q := by
    simp [H,μ,W]
    rw [integral_fun_snd (fun w => F (W w))]; simp [W]
  rw [em,e0] at total
  let T := fun w s => 2 * W w s - B w s
  have interp : |(∫ w, F (W w) ∂Q) - ∫ w, F (B w) ∂Q| ≤ A/2 * ∫ w, osc w ^ 2 ∂Q := by
    have pt (w) : ‖F (B w) + F (T w) - 2 * F (W w)‖ ≤ A * osc w ^ 2 := by
      have s := symm (W w) (fun t => B w t - W w t) _ (ho w) (os w)
      rw [show (fun t => W w t + (B w t - W w t)) = B w by funext t; ring,
          show (fun t => W w t - (B w t - W w t)) = T w by funext t; unfold T; ring] at s
      exact s
    have b := norm_integral_le_of_norm_le (io.const_mul A) (Filter.Eventually.of_forall pt)
    have ii : Integrable (fun w => F (B w) + F (T w)) Q := ib.add ir
    have jj : Integrable (fun w => (2 : ℝ) * F (W w)) Q := iz.const_mul 2
    unfold T W at b ii
    unfold W at jj
    rw [Real.norm_eq_abs,integral_sub ii jj,integral_add ib ir,
        integral_const_mul,integral_const_mul,bridge] at b
    rw [abs_le] at b ⊢
    change -(A / 2 * ∫ w, osc w ^ 2 ∂Q) ≤ _ ∧ _
    unfold W
    constructor <;> linarith only [b]
  have result := (abs_sub_le (∫ w, F (Y w) ∂P) (∫ w, F (W w) ∂Q)
    (∫ w, F (B w) ∂Q)).trans (add_le_add total interp)
  refine ⟨result,?_⟩
  intro η D G L hm hl hd tx tz bx bz bo
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have sp : 0 < Real.sqrt m := by positivity
  have ms : Real.sqrt m ≤ (m : ℝ) := by
    have one : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact Real.sqrt_le_iff.mpr ⟨mp.le,by nlinarith⟩
  have cc (k : Fin m) : cost k ≤
      C/6 * (D / (m * Real.sqrt m)) + C/6 * (G / (m * Real.sqrt m)) := by
    apply add_le_add
    · refine (integral_mono (rx k) ((tx k).const_mul (C/6)) (fun w => min_le_right _ _)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (bx k) (by positivity)
    · refine (integral_mono (rz k) ((tz k).const_mul (C/6)) (fun w => min_le_right _ _)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (bz k) (by positivity)
  have sumc : ∑ k, cost k ≤ C*(D+G)/6 / Real.sqrt m := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => cc k)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have oscB := bo.trans (div_le_div_of_nonneg_left hl sp ms)
  refine result.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hd (by positivity)) sumc)
    (mul_le_mul_of_nonneg_left oscB (by positivity))).trans ?_)
  exact le_of_eq (by ring)
