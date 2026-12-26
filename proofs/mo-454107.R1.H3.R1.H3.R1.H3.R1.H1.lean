import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H1

open Real

private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private def diagEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.val, s.1 - s.2.val)
  invFun p := ⟨p.2 + p.1, ⟨p.1, by omega⟩⟩
  left_inv s := by
    rcases s with ⟨k, ⟨j, hj⟩⟩
    have hk : k - j + j = k := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hj)
    exact Sigma.ext hk ((Fin.heq_ext_iff (congrArg (· + 1) hk)).mpr rfl)
  right_inv p := by
    rcases p with ⟨j, m⟩
    ext
    · rfl
    · dsimp
      omega

private lemma diagEquiv_apply (k : ℕ) (j : Fin (k + 1)) :
    diagEquiv ⟨k, j⟩ = (j.val, k - j.val) := rfl

private noncomputable def lagTerm (w : ℂ) (u : ℝ) (p : ℕ × ℕ) : ℂ :=
  ((-1 : ℂ) ^ p.1 * (u : ℂ) ^ p.1 / (Nat.factorial p.1 : ℂ)) *
    (((p.2 + p.1).choose p.1 : ℂ) * w ^ (p.2 + p.1))

private lemma lagTerm_norm (w : ℂ) (u : ℝ) (p : ℕ × ℕ) :
    ‖lagTerm w u p‖ = (|u| ^ p.1 / (Nat.factorial p.1 : ℝ)) * ‖w‖ ^ p.1 *
      (((p.2 + p.1).choose p.1 : ℝ) * ‖w‖ ^ p.2) := by
  rcases p with ⟨j, m⟩
  dsimp [lagTerm]
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, pow_add,
    Complex.norm_natCast, Complex.norm_natCast]
  ring

private lemma lagTerm_diag_sum (w : ℂ) (u : ℝ) (k : ℕ) :
    (∑ j : Fin (k + 1), lagTerm w u (diagEquiv ⟨k, j⟩)) = w ^ k * (laguerre k u : ℂ) := by
  simp_rw [diagEquiv_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => lagTerm w u (j, k - j))]
  dsimp [lagTerm, laguerre]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.sub_add_cancel hj_le]
  ring

private lemma lagTerm_row_norm (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ => ‖lagTerm w u (j, m)‖)
      ((1 / (1 - ‖w‖)) * ((|u| * ‖w‖ / (1 - ‖w‖)) ^ j / (Nat.factorial j : ℝ))) := by
  have h1mw_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have hr_norm : ‖‖w‖‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w)]
    exact hw
  have hbin := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j hr_norm
  have hmul := hbin.mul_left ((|u| ^ j / (Nat.factorial j : ℝ)) * ‖w‖ ^ j)
  have hfun : (fun m : ℕ =>
      (|u| ^ j / (Nat.factorial j : ℝ)) * ‖w‖ ^ j *
        (((m + j).choose j : ℝ) * ‖w‖ ^ m)) = (fun m : ℕ => ‖lagTerm w u (j, m)‖) := by
    ext m
    exact (lagTerm_norm w u (j, m)).symm
  have hval : ((|u| ^ j / (Nat.factorial j : ℝ)) * ‖w‖ ^ j) * (1 / (1 - ‖w‖) ^ (j + 1)) =
      (1 / (1 - ‖w‖)) * ((|u| * ‖w‖ / (1 - ‖w‖)) ^ j / (Nat.factorial j : ℝ)) := by
    have hne : 1 - ‖w‖ ≠ 0 := h1mw_pos.ne'
    rw [pow_succ, div_pow, mul_pow]
    field_simp [hne]
  rw [hfun, hval] at hmul
  exact hmul

private lemma lagTerm_summable_norm (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    Summable (fun p : ℕ × ℕ => ‖lagTerm w u p‖) := by
  rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
  refine ⟨fun j => (lagTerm_row_norm w hw u j).summable, ?_⟩
  have hts : (fun j : ℕ => ∑' m : ℕ, ‖lagTerm w u (j, m)‖) =
      (fun j : ℕ => (1 / (1 - ‖w‖)) * ((|u| * ‖w‖ / (1 - ‖w‖)) ^ j / (Nat.factorial j : ℝ))) := by
    ext j
    exact (lagTerm_row_norm w hw u j).tsum_eq
  rw [hts]
  exact (Real.summable_pow_div_factorial (|u| * ‖w‖ / (1 - ‖w‖))).mul_left _

private lemma lagTerm_row_sum (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ => lagTerm w u (j, m))
      ((1 / (1 - w)) * ((-(w * (u : ℂ) / (1 - w))) ^ j / (Nat.factorial j : ℂ))) := by
  have h1mw_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (eq_of_sub_eq_zero h0).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl _ hw
  have hbin := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) j hw
  have hmul := hbin.mul_left (((-1 : ℂ) ^ j * (u : ℂ) ^ j / (Nat.factorial j : ℂ)) * w ^ j)
  have hfun : (fun m : ℕ =>
      ((-1 : ℂ) ^ j * (u : ℂ) ^ j / (Nat.factorial j : ℂ)) * w ^ j *
        (((m + j).choose j : ℂ) * w ^ m)) = (fun m : ℕ => lagTerm w u (j, m)) := by
    ext m
    dsimp [lagTerm]
    rw [pow_add]
    ring
  have hval : ((-1 : ℂ) ^ j * (u : ℂ) ^ j / (Nat.factorial j : ℂ)) * w ^ j *
      (1 / (1 - w) ^ (j + 1)) =
      (1 / (1 - w)) * ((-(w * (u : ℂ) / (1 - w))) ^ j / (Nat.factorial j : ℂ)) := by
    rw [neg_pow (w * (u : ℂ) / (1 - w)) j, div_pow, mul_pow, pow_succ]
    field_simp [h1mw_ne]
  rw [hfun, hval] at hmul
  exact hmul

private lemma lagTerm_hasSum_prod (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    HasSum (lagTerm w u) ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
  have hsum_G : Summable (lagTerm w u) := Summable.of_norm (lagTerm_summable_norm w hw u)
  have hexp : HasSum
      (fun j : ℕ => (1 / (1 - w)) * ((-(w * (u : ℂ) / (1 - w))) ^ j / (Nat.factorial j : ℂ)))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (-(w * (u : ℂ) / (1 - w)))).mul_left (1 / (1 - w))
    rwa [← Complex.exp_eq_exp_ℂ] at h0
  have hG_sigma : HasSum (fun s : (Σ _ : ℕ, ℕ) => lagTerm w u (Equiv.sigmaEquivProd ℕ ℕ s))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
    refine HasSum.sigma_of_hasSum hexp (fun j => lagTerm_row_sum w hw u j) ?_
    exact (Equiv.sigmaEquivProd ℕ ℕ).summable_iff.mpr hsum_G
  exact (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mp hG_sigma

private lemma laguerre_gen_and_summable (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    Summable (fun k : ℕ => ‖w‖ ^ k * |laguerre k u|) ∧
    HasSum (fun k : ℕ => w ^ k * (laguerre k u : ℂ))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
  have hsum_norm := lagTerm_summable_norm w hw u
  have hG_prod := lagTerm_hasSum_prod w hw u
  have hG_diag : HasSum (fun s : (Σ k : ℕ, Fin (k + 1)) => lagTerm w u (diagEquiv s))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) :=
    diagEquiv.hasSum_iff.mpr hG_prod
  have hhas : HasSum (fun k : ℕ => w ^ k * (laguerre k u : ℂ))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
    refine hG_diag.sigma fun k => ?_
    rw [← lagTerm_diag_sum w u k]
    exact hasSum_fintype _
  have hnorm_diag : Summable (fun s : (Σ k : ℕ, Fin (k + 1)) => ‖lagTerm w u (diagEquiv s)‖) :=
    diagEquiv.summable_iff.mpr hsum_norm
  have hnorm_row : Summable (fun k : ℕ => ∑ j : Fin (k + 1), ‖lagTerm w u (diagEquiv ⟨k, j⟩)‖) := by
    have hsig := (summable_sigma_of_nonneg (fun s => norm_nonneg (lagTerm w u (diagEquiv s)))).mp hnorm_diag
    simpa [tsum_fintype] using hsig.2
  have hsum_abs : Summable (fun k : ℕ => ‖w‖ ^ k * |laguerre k u|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hnorm_row
    have hnorm_eq : ‖w ^ k * (laguerre k u : ℂ)‖ = ‖w‖ ^ k * |laguerre k u| := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm_eq, ← lagTerm_diag_sum w u k]
    exact norm_sum_le _ _
  exact ⟨hsum_abs, hhas⟩

private lemma integral_exp_int_mul_I (n : ℤ) (hn : n ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((n : ℂ) * Complex.I) * (θ : ℂ))) = 0 := by
  have hc : (n : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  rw [integral_exp_mul_complex hc]
  have harg : (n : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  simp

private lemma re_one_add_div_one_sub_nonneg (w : ℂ) (hw : ‖w‖ < 1) :
    0 ≤ ((1 + w) / (1 - w)).re := by
  have h1mw : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (eq_of_sub_eq_zero h0).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl _ hw
  rw [Complex.div_re]
  have hns_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1mw
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h1m : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  calc
    0 ≤ (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := div_nonneg h1m hns_pos.le
    _ = ((1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im) / Complex.normSq (1 - w) := by
          rw [hnum]
    _ = (1 + w).re * (1 - w).re / Complex.normSq (1 - w) +
          (1 + w).im * (1 - w).im / Complex.normSq (1 - w) := by
          rw [add_div]

private lemma laguerre_linear_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    |laguerre k u| * Real.exp (-(u / 2)) ≤ 3 * ((k : ℝ) + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hL0 : laguerre 0 u = 1 := by simp [laguerre]
    rw [hL0, abs_one, one_mul]
    have hexp : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    set r : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := by
      dsimp [r]
      rw [div_lt_one (by positivity)]
      linarith
    have h1mr : 1 - r = 1 / ((k : ℝ) + 1) := by
      dsimp [r]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    let f : ℕ → C(ℝ, ℂ) := fun m =>
      ⟨fun θ =>
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m *
            ((laguerre m u * Real.exp (-(u / 2)) : ℝ) : ℂ) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)),
        by fun_prop⟩
    have hf_norm_pt : ∀ (m : ℕ) (θ : ℝ),
        ‖f m θ‖ = r ^ m * (|laguerre m u| * Real.exp (-(u / 2))) := by
      intro m θ
      dsimp [f]
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hneg_norm : ‖Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        have hrew : -((k : ℂ) * (θ : ℂ) * Complex.I) = (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hneg_norm, mul_one]
    have hr_norm_lt : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt
    have hsum_abs_r : Summable (fun m : ℕ => r ^ m * (|laguerre m u| * Real.exp (-(u / 2)))) := by
      have h1 := (laguerre_gen_and_summable (r : ℂ) hr_norm_lt u).1
      have hrew : (fun m : ℕ => ‖(r : ℂ)‖ ^ m * |laguerre m u| * Real.exp (-(u / 2))) =
          (fun m : ℕ => r ^ m * (|laguerre m u| * Real.exp (-(u / 2)))) := by
        ext m
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        ring
      rw [← hrew]
      exact h1.mul_right _
    have hf_sum_norm : Summable (fun m : ℕ =>
        ‖(f m).restrict (⟨Set.uIcc (0 : ℝ) (2 * Real.pi), isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
      refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hsum_abs_r
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro θ
      simp [hf_norm_pt]
    have hcomm := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hf_sum_norm
    have hint_m : ∀ m : ℕ,
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ) =
          if m = k then (2 * Real.pi : ℂ) * (r : ℂ) ^ k *
            ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ) else 0 := by
      intro m
      have hrew : (fun θ : ℝ => f m θ) = fun θ : ℝ =>
          ((r : ℂ) ^ m * ((laguerre m u * Real.exp (-(u / 2)) : ℝ) : ℂ)) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
        ext θ
        dsimp [f]
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp_mul : Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) =
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          (r : ℂ) ^ m * Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
              ↑(laguerre m u * Real.exp (-(u / 2))) *
              Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))
              = (r : ℂ) ^ m * ↑(laguerre m u * Real.exp (-(u / 2))) *
                  (Complex.exp ((m : ℂ) * ((θ : ℂ) * Complex.I)) *
                    Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) := by ring
          _ = (r : ℂ) ^ m * ↑(laguerre m u * Real.exp (-(u / 2))) *
                Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
                rw [hexp_mul]
      rw [hrew, intervalIntegral.integral_const_mul]
      split_ifs with hmk
      · subst hmk
        simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast
        ring
      · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
        rw [integral_exp_int_mul_I ((m : ℤ) - (k : ℤ)) hne, mul_zero]
    have hlhs : (∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ) =
        (2 * Real.pi : ℂ) * (r : ℂ) ^ k * ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ) := by
      simp_rw [hint_m]
      rw [tsum_ite_eq]
    have heq_int : (2 * Real.pi : ℂ) * (r : ℂ) ^ k *
        ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m θ := by
      rw [← hlhs]
      exact hcomm.tsum_eq
    have hpt_bound : ∀ θ : ℝ, ‖∑' m : ℕ, f m θ‖ ≤ 1 / (1 - r) := by
      intro θ
      set w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hw_norm : ‖w‖ = r := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hw_lt : ‖w‖ < 1 := by rwa [hw_norm]
      have hgen := (laguerre_gen_and_summable w hw_lt u).2
      have hmul := (hgen.mul_right ((Real.exp (-(u / 2)) : ℝ) : ℂ)).mul_right
        (Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
      have htsum_eq : (∑' m : ℕ, f m θ) =
          (1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w))) *
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) *
            Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
        have hfun : (fun m : ℕ => f m θ) = fun m : ℕ =>
            w ^ m * (laguerre m u : ℂ) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) *
              Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) := by
          ext m
          dsimp [f, w]
          push_cast
          ring
        rw [hfun]
        exact hmul.tsum_eq
      rw [htsum_eq]
      have h1mw_ne : (1 : ℂ) - w ≠ 0 := by
        intro h0
        have hw1 : w = 1 := (eq_of_sub_eq_zero h0).symm
        rw [hw1, norm_one] at hw_lt
        exact lt_irrefl _ hw_lt
      have hcexp : ((Real.exp (-(u / 2)) : ℝ) : ℂ) = Complex.exp (-((u : ℂ) / 2)) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      have hneg_norm : ‖Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
        have hrew : -((k : ℂ) * (θ : ℂ) * Complex.I) = (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      have hcomb_exp : Complex.exp (-(w * (u : ℂ) / (1 - w))) * ((Real.exp (-(u / 2)) : ℝ) : ℂ) =
          Complex.exp (-(((1 + w) / (1 - w)) * ((u / 2 : ℝ) : ℂ))) := by
        rw [hcexp, ← Complex.exp_add]
        congr 1
        push_cast
        field_simp [h1mw_ne]
        ring
      have hexp_le_one : ‖Complex.exp (-(((1 + w) / (1 - w)) * ((u / 2 : ℝ) : ℂ)))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre_eq : (-(((1 + w) / (1 - w)) * ((u / 2 : ℝ) : ℂ))).re =
            -((1 + w) / (1 - w)).re * (u / 2) := by
          simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
          ring
        rw [hre_eq]
        have hnn := re_one_add_div_one_sub_nonneg w hw_lt
        nlinarith
      have h1mw_ge : 1 - r ≤ ‖(1 : ℂ) - w‖ := by
        have h := norm_sub_norm_le (1 : ℂ) w
        simpa [norm_one, hw_norm] using h
      calc
        ‖(1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w))) *
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖
            = ‖1 / (1 - w)‖ * ‖Complex.exp (-(((1 + w) / (1 - w)) * ((u / 2 : ℝ) : ℂ)))‖ *
                ‖Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖ := by
              rw [mul_assoc (1 / (1 - w)), hcomb_exp, norm_mul, norm_mul]
        _ = (1 / ‖(1 : ℂ) - w‖) * ‖Complex.exp (-(((1 + w) / (1 - w)) * ((u / 2 : ℝ) : ℂ)))‖ := by
              rw [hneg_norm, mul_one, norm_div, norm_one]
        _ ≤ (1 / (1 - r)) * 1 := by gcongr
        _ = 1 / (1 - r) := mul_one _
    have hint_bound : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m θ‖ ≤
        (1 / (1 - r)) * |2 * Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => hpt_bound θ
    rw [← heq_int] at hint_bound
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hlhs_norm : ‖(2 * Real.pi : ℂ) * (r : ℂ) ^ k *
        ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ)‖ =
        (2 * Real.pi) * (r ^ k * (|laguerre k u| * Real.exp (-(u / 2)))) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        have h : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi_pos]
      rw [h2pi]
      ring
    rw [hlhs_norm, sub_zero, abs_of_pos hpi_pos] at hint_bound
    have hstep1 : r ^ k * (|laguerre k u| * Real.exp (-(u / 2))) ≤ 1 / (1 - r) := by
      nlinarith
    have hinv_r : 1 / r = 1 + 1 / (k : ℝ) := by
      dsimp [r]
      field_simp [hk_pos.ne']
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hstep2 : |laguerre k u| * Real.exp (-(u / 2)) ≤
        ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k := by
      have h1mr_inv : 1 / (1 - r) = (k : ℝ) + 1 := by
        rw [h1mr, one_div_one_div]
      rw [h1mr_inv] at hstep1
      have hdiv : |laguerre k u| * Real.exp (-(u / 2)) ≤ ((k : ℝ) + 1) / r ^ k :=
        (le_div_iff₀' hrk_pos).mpr hstep1
      have hrk_eq : ((k : ℝ) + 1) / r ^ k = ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k := by
        rw [← hinv_r, one_div, inv_pow, div_eq_mul_inv]
      rwa [hrk_eq] at hdiv
    have hpow_le_exp : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc
        (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by
          congr 1
          field_simp [hk_pos.ne']
    have hexp_le_3 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_one_lt_d9]
    have hpow_le_3 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := hpow_le_exp.trans hexp_le_3
    calc
      |laguerre k u| * Real.exp (-(u / 2))
          ≤ ((k : ℝ) + 1) * (1 + 1 / (k : ℝ)) ^ k := hstep2
      _ ≤ ((k : ℝ) + 1) * 3 := by gcongr
      _ = 3 * ((k : ℝ) + 1) := by ring

private lemma laguerre_zero_mul (u : ℝ) :
    u * laguerre 0 u = laguerre 0 u - laguerre 1 u := by
  simp [laguerre, Finset.sum_range_succ]

private lemma laguerre_recurrence (k : ℕ) (u : ℝ) :
    u * laguerre (k + 1) u =
      (2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
        ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
        ((k + 1 : ℕ) : ℝ) * laguerre k u := by
  let term : ℕ → ℕ → ℝ := fun n j =>
    (-1 : ℝ) ^ j * (Nat.choose n j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  have hlag : ∀ n : ℕ, laguerre n u = ∑ j ∈ Finset.range (n + 1), term n j := fun n => rfl
  have hpad : ∀ n m : ℕ, n ≤ m → laguerre n u = ∑ j ∈ Finset.range (m + 1), term n j := by
    intro n m hnm
    rw [hlag n]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm)) fun j _ hnot => ?_
    have hgt : n < j := by
      have := Finset.mem_range.not.mp hnot
      omega
    simp [term, Nat.choose_eq_zero_of_lt hgt]
  rw [hpad (k + 1) (k + 2) (by omega), hpad (k + 2) (k + 2) le_rfl, hpad k (k + 2) (by omega)]
  have hlhs : u * ∑ j ∈ Finset.range (k + 3), term (k + 1) j =
      ∑ j ∈ Finset.range (k + 3), (if j = 0 then (0 : ℝ) else u * term (k + 1) (j - 1)) := by
    rw [Finset.mul_sum]
    have hlast : u * term (k + 1) (k + 2) = 0 := by
      simp [term]
    rw [Finset.sum_range_succ, hlast, add_zero]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero =>
    simp [term]
    ring
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp [term]
    have hfact_j_ne : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hfact_succ : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_succ j
    have hbinom_int :
        ((2 * (k + 1) + 1 : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) -
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) -
          ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ)) =
        -((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) := by
      have h1 : Nat.choose (k + 2) (j + 1) = Nat.choose (k + 1) j + Nat.choose (k + 1) (j + 1) :=
        Nat.choose_succ_succ (k + 1) j
      have h2 : (j + 1) * Nat.choose (k + 1) (j + 1) = (k + 1) * Nat.choose k j := by
        have := Nat.add_one_mul_choose_eq k j
        linarith
      have h3 : Nat.choose (k + 1) (j + 1) = Nat.choose k j + Nat.choose k (j + 1) :=
        Nat.choose_succ_succ k j
      have h4 : (j + 1) * Nat.choose (k + 2) (j + 1) = (k + 2) * Nat.choose (k + 1) j := by
        have := Nat.add_one_mul_choose_eq (k + 1) j
        linarith
      have h1z : (Nat.choose (k + 2) (j + 1) : ℤ) =
          (Nat.choose (k + 1) j : ℤ) + (Nat.choose (k + 1) (j + 1) : ℤ) := by exact_mod_cast h1
      have h2z : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) =
          ((k + 1 : ℕ) : ℤ) * (Nat.choose k j : ℤ) := by exact_mod_cast h2
      have h3z : (Nat.choose (k + 1) (j + 1) : ℤ) =
          (Nat.choose k j : ℤ) + (Nat.choose k (j + 1) : ℤ) := by exact_mod_cast h3
      have h4z : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) := by exact_mod_cast h4
      have h5 : ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) =
          ((k + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) -
            ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        have hmul : ((k + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) =
            ((k + 1 : ℕ) : ℤ) * (Nat.choose k j : ℤ) + ((k + 1 : ℕ) : ℤ) * (Nat.choose k (j + 1) : ℤ) := by
          rw [h3z]; ring
        linarith
      have hmul2 : ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) +
            ((k + 2 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        rw [h1z]; ring
      have hmul3 : ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 2) (j + 1) : ℤ) =
          ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) j : ℤ) +
            ((j + 1 : ℕ) : ℤ) * (Nat.choose (k + 1) (j + 1) : ℤ) := by
        rw [h1z]; ring
      push_cast at h1z h2z h3z h4z h5 hmul2 hmul3 ⊢
      linarith
    have hbinom_real :
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
          ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) =
        -((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ) := by
      exact_mod_cast hbinom_int
    rw [hfact_succ, pow_succ (-1 : ℝ) j, pow_succ u j]
    field_simp [hfact_j_ne]
    calc
      u * (Nat.choose (k + 1) j : ℝ) * u ^ j * ((j + 1 : ℕ) : ℝ)
          = -(u * u ^ j) * (-((j + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) j : ℝ)) := by ring
      _ = -(u * u ^ j) *
            ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) -
              ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (j + 1) : ℝ) -
              ((k + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ)) := by rw [← hbinom_real]
      _ = _ := by ring

private lemma u_mul_laguerre_bound (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u * |laguerre k u * Real.exp (-(u / 2))| ≤ 12 * ((k : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  cases k with
  | zero =>
    have hrec := laguerre_zero_mul u
    have hb0 := laguerre_linear_bound 0 u hu
    have hb1 := laguerre_linear_bound 1 u hu
    have habs : u * |laguerre 0 u| = |u * laguerre 0 u| := by
      rw [abs_mul, abs_of_nonneg hu]
    rw [habs, hrec]
    have htri : |laguerre 0 u - laguerre 1 u| ≤ |laguerre 0 u| + |laguerre 1 u| :=
      abs_sub _ _
    have hexp_pos : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    calc
      |laguerre 0 u - laguerre 1 u| * Real.exp (-(u / 2))
          ≤ (|laguerre 0 u| + |laguerre 1 u|) * Real.exp (-(u / 2)) := by gcongr
      _ = |laguerre 0 u| * Real.exp (-(u / 2)) + |laguerre 1 u| * Real.exp (-(u / 2)) := by ring
      _ ≤ 3 * ((0 : ℝ) + 1) + 3 * ((1 : ℝ) + 1) := by
            have hb1' : |laguerre 1 u| * Real.exp (-(u / 2)) ≤ 3 * ((1 : ℝ) + 1) := by
              simpa using hb1
            linarith
      _ ≤ 12 * (((0 : ℕ) : ℝ) + 1) ^ 2 := by norm_num
  | succ k =>
    have hrec := laguerre_recurrence k u
    have hb1 := laguerre_linear_bound (k + 1) u hu
    have hb2 := laguerre_linear_bound (k + 2) u hu
    have hb0 := laguerre_linear_bound k u hu
    have habs : u * |laguerre (k + 1) u| = |u * laguerre (k + 1) u| := by
      rw [abs_mul, abs_of_nonneg hu]
    rw [habs, hrec]
    have htri :
        |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| ≤
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
      have h1 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u) (((k + 1 : ℕ) : ℝ) * laguerre k u)
      have h2 := abs_sub ((2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u)
          (((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u)
      have ha1 : |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u| =
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha2 : |((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u| =
          ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      have ha3 : |((k + 1 : ℕ) : ℝ) * laguerre k u| =
          ((k + 1 : ℕ) : ℝ) * |laguerre k u| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith
    have hexp_pos : 0 < Real.exp (-(u / 2)) := Real.exp_pos _
    calc
      |(2 * ((k + 1 : ℕ) : ℝ) + 1) * laguerre (k + 1) u -
          ((k + 2 : ℕ) : ℝ) * laguerre (k + 2) u -
          ((k + 1 : ℕ) : ℝ) * laguerre k u| * Real.exp (-(u / 2))
          ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) * |laguerre (k + 1) u| +
              ((k + 2 : ℕ) : ℝ) * |laguerre (k + 2) u| +
              ((k + 1 : ℕ) : ℝ) * |laguerre k u|) * Real.exp (-(u / 2)) := by gcongr
      _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (|laguerre (k + 1) u| * Real.exp (-(u / 2))) +
            ((k + 2 : ℕ) : ℝ) * (|laguerre (k + 2) u| * Real.exp (-(u / 2))) +
            ((k + 1 : ℕ) : ℝ) * (|laguerre k u| * Real.exp (-(u / 2))) := by ring
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (3 * (((k + 1 : ℕ) : ℝ) + 1)) +
            ((k + 2 : ℕ) : ℝ) * (3 * (((k + 2 : ℕ) : ℝ) + 1)) +
            ((k + 1 : ℕ) : ℝ) * (3 * ((k : ℝ) + 1)) := by gcongr
      _ ≤ 12 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            push_cast
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith

private lemma sum_choose_range (k m : ℕ) :
    (∑ r ∈ Finset.range k, Nat.choose r m) = Nat.choose k (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

private lemma hasDerivAt_laguerre (k : ℕ) (u : ℝ) :
    HasDerivAt (laguerre k) (-(∑ r ∈ Finset.range k, laguerre r u)) u := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * t ^ j / (Nat.factorial j : ℝ))
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((j : ℝ) * u ^ (j - 1)) / (Nat.factorial j : ℝ)) u := by
    intro j _
    have hp := ((hasDerivAt_pow j u).const_mul ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ))).div_const
      (Nat.factorial j : ℝ)
    exact hp
  have hsum : HasDerivAt (laguerre k)
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((j : ℝ) * u ^ (j - 1)) / (Nat.factorial j : ℝ)) u :=
    HasDerivAt.fun_sum hterm
  have hderiv_eq :
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((j : ℝ) * u ^ (j - 1)) / (Nat.factorial j : ℝ)) =
      -(∑ r ∈ Finset.range k, laguerre r u) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Nat.add_sub_cancel]
    have hshift :
        (∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ) *
            (((j + 1 : ℕ) : ℝ) * u ^ j) / (Nat.factorial (j + 1) : ℝ)) =
        -(∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j * (Nat.choose k (j + 1) : ℝ) * u ^ j / (Nat.factorial j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfact : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
        exact_mod_cast Nat.factorial_succ j
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      rw [pow_succ, hfact]
      field_simp [hj1, hfj]
    rw [hshift]
    congr 1
    have hpad : ∀ r ∈ Finset.range k,
        laguerre r u = ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * u ^ j / (Nat.factorial j : ℝ) := by
      intro r hr
      have hr_lt : r < k := Finset.mem_range.mp hr
      unfold laguerre
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hr_lt)) fun j _ hnot => ?_
      have hgt : r < j := by
        have := Finset.mem_range.not.mp hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcho : (∑ r ∈ Finset.range k, (Nat.choose r j : ℝ)) = (Nat.choose k (j + 1) : ℝ) := by
      exact_mod_cast sum_choose_range k j
    symm
    calc
      (∑ r ∈ Finset.range k, (-1 : ℝ) ^ j * (Nat.choose r j : ℝ) * u ^ j / (Nat.factorial j : ℝ))
          = (∑ r ∈ Finset.range k, (Nat.choose r j : ℝ)) *
              ((-1 : ℝ) ^ j * u ^ j / (Nat.factorial j : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = (Nat.choose k (j + 1) : ℝ) * ((-1 : ℝ) ^ j * u ^ j / (Nat.factorial j : ℝ)) := by
            rw [hcho]
      _ = (-1 : ℝ) ^ j * (Nat.choose k (j + 1) : ℝ) * u ^ j / (Nat.factorial j : ℝ) := by ring
  rwa [hderiv_eq] at hsum

private lemma laguerre_lipschitz (k : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |laguerre k u * Real.exp (-(u / 2)) - laguerre k v * Real.exp (-(v / 2))| ≤
      12 * ((k : ℝ) + 1) ^ 2 * |u - v| := by
  let g : ℝ → ℝ := fun t => laguerre k t * Real.exp (-(t / 2))
  let g' : ℝ → ℝ := fun t =>
    (-(∑ r ∈ Finset.range k, laguerre r t) - laguerre k t / 2) * Real.exp (-(t / 2))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici (0 : ℝ)) t := by
    intro t _
    have h1 := hasDerivAt_laguerre k t
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x / 2))) (Real.exp (-(t / 2)) * (-(1 / 2))) t := by
      have ha0 : HasDerivAt (fun x : ℝ => -(x / 2)) (-(1 / 2)) t := by
        have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        exact hdiv.fun_neg
      exact ha0.exp
    have hmul := h1.fun_mul h2
    have hmul_eq :
        -(∑ r ∈ Finset.range k, laguerre r t) * Real.exp (-(t / 2)) +
          laguerre k t * (Real.exp (-(t / 2)) * -(1 / 2)) = g' t := by
      dsimp [g']
      ring
    rw [hmul_eq] at hmul
    exact hmul.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖g' t‖ ≤ 12 * ((k : ℝ) + 1) ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    rw [Real.norm_eq_abs]
    dsimp [g']
    have hexp_pos : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
    rw [abs_mul, abs_of_pos hexp_pos]
    have htri : |-(∑ r ∈ Finset.range k, laguerre r t) - laguerre k t / 2| ≤
        (∑ r ∈ Finset.range k, |laguerre r t|) + |laguerre k t| := by
      have h1 : |-(∑ r ∈ Finset.range k, laguerre r t) - laguerre k t / 2| ≤
          |-(∑ r ∈ Finset.range k, laguerre r t)| + |laguerre k t / 2| := abs_sub _ _
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have h2 := Finset.abs_sum_le_sum_abs (fun r => laguerre r t) (Finset.range k)
      have h3 : |laguerre k t| / 2 ≤ |laguerre k t| := by linarith [abs_nonneg (laguerre k t)]
      linarith
    have hsum_le : (∑ r ∈ Finset.range k, |laguerre r t| * Real.exp (-(t / 2))) ≤
        (k : ℝ) * (3 * ((k : ℝ) + 1)) := by
      calc
        (∑ r ∈ Finset.range k, |laguerre r t| * Real.exp (-(t / 2)))
            ≤ ∑ _r ∈ Finset.range k, (3 * ((k : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr_lt : r < k := Finset.mem_range.mp hr
              have hr_le : ((r : ℝ) + 1) ≤ (k : ℝ) + 1 := by
                have : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hr_lt.le
                linarith
              calc
                |laguerre r t| * Real.exp (-(t / 2)) ≤ 3 * ((r : ℝ) + 1) :=
                  laguerre_linear_bound r t ht0
                _ ≤ 3 * ((k : ℝ) + 1) := by gcongr
        _ = (k : ℝ) * (3 * ((k : ℝ) + 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hk_bound := laguerre_linear_bound k t ht0
    calc
      |-(∑ r ∈ Finset.range k, laguerre r t) - laguerre k t / 2| * Real.exp (-(t / 2))
          ≤ ((∑ r ∈ Finset.range k, |laguerre r t|) + |laguerre k t|) * Real.exp (-(t / 2)) := by
            gcongr
      _ = (∑ r ∈ Finset.range k, |laguerre r t| * Real.exp (-(t / 2))) +
            |laguerre k t| * Real.exp (-(t / 2)) := by
            rw [add_mul, Finset.sum_mul]
      _ ≤ (k : ℝ) * (3 * ((k : ℝ) + 1)) + 3 * ((k : ℝ) + 1) := by linarith
      _ = 3 * ((k : ℝ) + 1) ^ 2 := by ring
      _ ≤ 12 * ((k : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici 0) hv hu
  simpa [g, Real.norm_eq_abs] using hmvt

theorem h1_proof : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H1 := by
  refine ⟨12, by norm_num, fun k => ⟨?_, ?_⟩⟩
  · intro u hu
    exact u_mul_laguerre_bound k u hu
  · intro u v hu hv
    exact laguerre_lipschitz k u v hu hv

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H1.h1_proof
