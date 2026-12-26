import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1

/-! # Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H3

Given a weight-2 cusp form `f` on `Gamma0(N)` with nonzero first Fourier coefficient and Fricke
functional equation `f(-1 / (N * tau)) = lam * N * tau^2 * f(tau)`, we:
1. Show `1` lies in the strict periods of `Gamma0(N)`, giving the `q`-expansion identity
   `f(tau) = tsum n, a_n * exp(2 * pi * I * n * tau)` and interval integral formula for `a_1`.
2. Deduce `exists tau_0, f tau_0 != 0` from `a_1 != 0`, and apply the functional equation twice
   at `tau_0` to obtain `lam^2 = 1`, hence `w = -lam` lies in `{1, -1}`.
3. Evaluate the functional equation and `q`-expansion at `tau = I * (t / sqrt N)` for `t > 0`.
-/

namespace OMA.Proof_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H3

open Complex UpperHalfPlane

private lemma one_mem_strictPeriods_gamma0 (N : ℕ) :
    (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_map]
  refine ⟨ModularGroup.T, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  · apply Units.ext
    ext i j
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((ModularGroup.T i j : ℤ) : ℝ) = _
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

private lemma inv_neg_N_im_pos {N : ℕ} (hN : 0 < N) (τ : UpperHalfPlane) :
    0 < (-1 / ((N : ℂ) * (τ : ℂ))).im := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have him : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    rw [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
    exact mul_pos hNpos τ.im_pos
  have hne : (N : ℂ) * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (UpperHalfPlane.ne_zero τ)
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos him (Complex.normSq_pos.mpr hne)

private lemma tsum_qExpansion_imag_axis {N : ℕ} (hN : 0 < N)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {s : ℝ} (hs : 0 < s) :
    let τ : UpperHalfPlane := ⟨Complex.I * ((s / Real.sqrt (N : ℝ) : ℝ) : ℂ), by
      rw [mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
      exact div_pos hs (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN))⟩
    (∑' n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n *
      Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * s / Real.sqrt (N : ℝ)))) = f τ := by
  intro τ
  have hΓ := one_mem_strictPeriods_gamma0 N
  have hcusp : Fact (IsCusp OnePoint.infty
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f hΓ)
    (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) τ
  rw [← hsum.tsum_eq]
  congr 1
  ext n
  rw [smul_eq_mul]
  congr 1
  simp only [Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  change (Complex.ofReal (-2 * Real.pi * (n : ℝ) * s / Real.sqrt (N : ℝ))) =
    (n : ℂ) * (2 * ↑Real.pi * Complex.I * (Complex.I * ((s / Real.sqrt (N : ℝ) : ℝ) : ℂ)))
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc -(2 : ℂ) * ↑Real.pi * (n : ℂ) * (s : ℂ) / (Real.sqrt (N : ℝ) : ℂ)
      = (n : ℂ) * (2 * ↑Real.pi * (-1) * ((s : ℂ) / (Real.sqrt (N : ℝ) : ℂ))) := by ring
    _ = (n : ℂ) * (2 * ↑Real.pi * (Complex.I * Complex.I) * ((s : ℂ) / (Real.sqrt (N : ℝ) : ℂ))) := by
        rw [hI2]
    _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I * (Complex.I * ((s : ℂ) / (Real.sqrt (N : ℝ) : ℂ)))) := by
        ring

theorem prove_H3 :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H3 := by
  intro N hN f lam hf1 hfe
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hΓ := one_mem_strictPeriods_gamma0 N
  -- Step 1: f is not identically zero on the upper half plane
  have hne0 : ∃ τ₀ : UpperHalfPlane, f τ₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hf1
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral f one_pos hΓ 1 one_pos]
    simp [h0]
  obtain ⟨τ₀, hτ₀⟩ := hne0
  -- Step 2: Apply the functional equation twice at tau_0 to get lam^2 = 1
  have hτ₀_ne : (τ₀ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ₀
  have him₁ : 0 < (-1 / ((N : ℂ) * (τ₀ : ℂ))).im := inv_neg_N_im_pos hN τ₀
  let τ₁ : UpperHalfPlane := ⟨-1 / ((N : ℂ) * (τ₀ : ℂ)), him₁⟩
  have hof₁ : UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ₀ : ℂ))) = τ₁ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos him₁
  have hinv_inv : -1 / ((N : ℂ) * (τ₁ : ℂ)) = (τ₀ : ℂ) := by
    change -1 / ((N : ℂ) * (-1 / ((N : ℂ) * (τ₀ : ℂ)))) = (τ₀ : ℂ)
    field_simp [hNne, hτ₀_ne]
  have hof₂ : UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ₁ : ℂ))) = τ₀ := by
    rw [hinv_inv]
    exact UpperHalfPlane.ofComplex_apply τ₀
  have h1 := hfe τ₀
  rw [hof₁] at h1
  have h2 := hfe τ₁
  rw [hof₂, h1] at h2
  have hlam2_mul : lam ^ 2 * f τ₀ = f τ₀ := by
    have hτ₁_val : (τ₁ : ℂ) = -1 / ((N : ℂ) * (τ₀ : ℂ)) := rfl
    rw [hτ₁_val] at h2
    have halg : lam * (N : ℂ) * (-1 / ((N : ℂ) * (τ₀ : ℂ))) ^ 2 *
        (lam * (N : ℂ) * (τ₀ : ℂ) ^ 2 * f τ₀) = lam ^ 2 * f τ₀ := by
      field_simp [hNne, hτ₀_ne]
    rw [← halg]
    exact h2.symm
  have hlam2 : lam ^ 2 = 1 := by
    have hsub : (lam ^ 2 - 1) * f τ₀ = 0 := by linear_combination hlam2_mul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hτ₀)
  have hlam_pm : lam = 1 ∨ lam = -1 := by
    have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hlam2
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  -- Step 3: Set w = -lam in {1, -1} and evaluate along the positive imaginary axis
  let w : ℤ := if lam = -1 then 1 else -1
  have hw_pm : w = 1 ∨ w = -1 := by dsimp only [w]; split_ifs <;> simp
  have hw_eq : (w : ℂ) = -lam := by
    dsimp only [w]
    rcases hlam_pm with rfl | rfl <;> simp
  refine ⟨w, hw_pm, fun t ht => ?_⟩
  have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsq_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let τ : UpperHalfPlane := ⟨Complex.I * ((t / Real.sqrt (N : ℝ) : ℝ) : ℂ), by
    rw [mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    exact div_pos ht hsq_pos⟩
  let τ' : UpperHalfPlane := ⟨Complex.I * ((t⁻¹ / Real.sqrt (N : ℝ) : ℝ) : ℂ), by
    rw [mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
    exact div_pos (inv_pos.mpr ht) hsq_pos⟩
  have hN_sq : (N : ℂ) = (Real.sqrt (N : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hNpos.le, Complex.ofReal_natCast]
  have hτ_inv : -1 / ((N : ℂ) * (τ : ℂ)) = (τ' : ℂ) := by
    change -1 / ((N : ℂ) * (Complex.I * ((t / Real.sqrt (N : ℝ) : ℝ) : ℂ))) =
      Complex.I * ((t⁻¹ / Real.sqrt (N : ℝ) : ℝ) : ℂ)
    push_cast
    rw [hN_sq]
    field_simp [hsq_ne, ht_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have hof_τ : UpperHalfPlane.ofComplex (-1 / ((N : ℂ) * (τ : ℂ))) = τ' := by
    rw [hτ_inv]
    exact UpperHalfPlane.ofComplex_apply τ'
  have hfac : lam * (N : ℂ) * (τ : ℂ) ^ 2 = (w : ℂ) * (t : ℂ) ^ 2 := by
    change lam * (N : ℂ) * (Complex.I * ((t / Real.sqrt (N : ℝ) : ℝ) : ℂ)) ^ 2 = (w : ℂ) * (t : ℂ) ^ 2
    push_cast
    rw [hN_sq, hw_eq, mul_pow, Complex.I_sq, div_pow]
    field_simp [hsq_ne]
  have hfe_t := hfe τ
  rw [hof_τ, hfac] at hfe_t
  rw [tsum_qExpansion_imag_axis hN f (inv_pos.mpr ht), tsum_qExpansion_imag_axis hN f ht]
  exact hfe_t

end OMA.Proof_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H3

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1.H3 :=
  OMA.Proof_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H3.prove_H3
