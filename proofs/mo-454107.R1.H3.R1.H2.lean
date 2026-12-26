import OMAReductions.R_mo_454107_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H2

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

private lemma hasSum_laguerre_generating (w : ℂ) (hw : ‖w‖ < 1) (u : ℝ) :
    HasSum (fun k : ℕ => w ^ k * (laguerre k u : ℂ))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) := by
  have hG_diag : HasSum (fun s : (Σ k : ℕ, Fin (k + 1)) => lagTerm w u (diagEquiv s))
      ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) :=
    diagEquiv.hasSum_iff.mpr (lagTerm_hasSum_prod w hw u)
  refine hG_diag.sigma fun k => ?_
  rw [← lagTerm_diag_sum w u k]
  exact hasSum_fintype _

theorem h2_proof : OMA.R_mo_454107_R1_H3_R1.H2 := by
  intro z u hz hu
  have hz1_pos : 0 < ‖z + 1‖ := by
    refine norm_pos_iff.mpr ?_
    intro h0
    have hre : (z + 1).re = 0 := by rw [h0]; simp
    simp at hre
    linarith
  have hz1_ne : z + 1 ≠ 0 := norm_pos_iff.mp hz1_pos
  set w : ℂ := (z - 1) / (z + 1)
  have hw_lt : ‖w‖ < 1 := by
    rw [norm_div, div_lt_one hz1_pos]
    have hsq_diff : ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have hsq_lt : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have h1mw : 1 - w = 2 / (z + 1) := by
    dsimp [w]
    field_simp [hz1_ne]
    ring
  have hgen := hasSum_laguerre_generating w hw_lt u
  have hmul := (hgen.mul_left (2 / (z + 1))).mul_right ((Real.exp (-(u / 2)) : ℝ) : ℂ)
  have hfun : (fun k : ℕ =>
      (2 / (z + 1)) * (w ^ k * (laguerre k u : ℂ)) * ((Real.exp (-(u / 2)) : ℝ) : ℂ)) =
      (fun k : ℕ =>
        (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k *
          (((laguerre k u) * Real.exp (-(u / 2)) : ℝ) : ℂ)) := by
    ext k
    push_cast
    ring
  have hval : (2 / (z + 1)) * ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) *
      ((Real.exp (-(u / 2)) : ℝ) : ℂ) = Complex.exp (-(z * (u : ℂ) / 2)) := by
    have hcancel : (2 / (z + 1)) * (1 / (1 - w)) = 1 := by
      rw [h1mw]
      field_simp [hz1_ne]
    have hcexp : ((Real.exp (-(u / 2)) : ℝ) : ℂ) = Complex.exp (-((u : ℂ) / 2)) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    have harg : -(w * (u : ℂ) / (1 - w)) + -((u : ℂ) / 2) = -(z * (u : ℂ) / 2) := by
      rw [h1mw]
      dsimp [w]
      field_simp [hz1_ne]
      ring
    calc
      (2 / (z + 1)) * ((1 / (1 - w)) * Complex.exp (-(w * (u : ℂ) / (1 - w)))) *
          ((Real.exp (-(u / 2)) : ℝ) : ℂ)
          = ((2 / (z + 1)) * (1 / (1 - w))) *
              (Complex.exp (-(w * (u : ℂ) / (1 - w))) * Complex.exp (-((u : ℂ) / 2))) := by
            rw [hcexp]; ring
      _ = 1 * Complex.exp (-(w * (u : ℂ) / (1 - w)) + -((u : ℂ) / 2)) := by
            rw [hcancel, ← Complex.exp_add]
      _ = Complex.exp (-(z * (u : ℂ) / 2)) := by rw [one_mul, harg]
  rw [hfun, hval] at hmul
  simpa [laguerre] using hmul

end OMA.P_mo_454107_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1.H2 :=
  OMA.P_mo_454107_R1_H3_R1_H2.h2_proof
