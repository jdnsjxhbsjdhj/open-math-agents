import OMAStatements.S_mo_453285

/-!
# Teichmuller versus harmonic Beltrami coefficients of a quadratic differential: the pointwise comparison

Source: https://mathoverflow.net/questions/453285
Credit: @Kay0k1

The post compares two maps called Bers embeddings: the one of Imayoshi and Taniguchi (Schwarzian
derivatives, landing in quadratic differentials, with tangent vectors represented by harmonic
Beltrami differentials conj(q)/rho) and the one of Farb and Margalit, which sends a quadratic
differential q of norm k < 1 to the Teichmuller deformation with Beltrami coefficient
k conj(q)/|q|; it asks whether they are inverse to each other and whether the pullback of
the pairing is the Weil-Petersson metric. The answer is no on both counts, and the reason is
visible pointwise. Main proves, for the two pointwise recipes teich k q = k conj(q)/|q| and
harm rho q = conj(q)/rho with rho > 0: (1) for q nonzero and k >= 0 the Teichmuller
coefficient has modulus exactly k and its pairing with q is k |q|, the L1 density defining
the Teichmuller norm; (2) it is invariant under positive rescaling of q, and (3) it is not
additive in q, so the Farb-Margalit parametrization is not linear; (4) the harmonic recipe is
additive and conjugate-linear, and (5) its pairing with q is |q|^2 / rho, the L2 density
defining the Weil-Petersson metric.
Scope: pointwise algebra of the two Beltrami recipes only. Teichmuller space, the Schwarzian
derivative, the Bers embedding itself, integration over the surface and the metrics are not
formalized. Weak fit (pointwise model), flagged.
-/

open OMA.S_mo_453285

theorem OMA.solution : type_of% @OMA.S_mo_453285.main := by
  intro ρ hρ
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k q hk hq
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hn' : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    constructor
    · unfold teich
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
        Real.norm_of_nonneg hk, norm_norm]
      field_simp
    · unfold teich
      rw [div_mul_eq_mul_div, mul_assoc, Complex.conj_mul']
      push_cast
      field_simp
  · intro k c q hc
    by_cases hq : q = 0
    · subst hq; simp
    have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hn' : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold teich
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  · have h2 : (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    have e1 : teich 1 1 = 1 := by simp [teich]
    have e2 : teich 1 (1 + 1) = 1 := by
      unfold teich
      rw [h2, Complex.norm_real, Complex.conj_ofReal]
      norm_num
    rw [e1, e2]
    norm_num
  · intro q q' c
    unfold harm
    constructor
    · rw [map_add, add_div]
    · rw [map_mul, mul_div_assoc]
  · intro q
    unfold harm
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    push_cast
    ring
