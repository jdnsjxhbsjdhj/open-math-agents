import OMAReductions.R_mo_454107_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H1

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

theorem h1_proof : OMA.R_mo_454107_R1_H3_R1.H1 := by
  intro k u hu
  change |laguerre k u| * Real.exp (-(u / 2)) ≤ 3 * ((k : ℝ) + 1)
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
        _ ≤ (1 / (1 - r)) * 1 := by
              gcongr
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

end OMA.P_mo_454107_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1.H1 :=
  OMA.P_mo_454107_R1_H3_R1_H1.h1_proof
