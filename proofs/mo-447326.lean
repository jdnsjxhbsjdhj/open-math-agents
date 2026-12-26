import OMAStatements.S_mo_447326

open OMA.S_mo_447326 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_447326.main := by
  intro k _ E _ _ _ _ _ D
  have poly : ∀ p : Polynomial k,
      D (p : PowerSeries k) = (derivative k (p : PowerSeries k)) • D X := by
    intro p
    have h1 := D.map_aeval p (X : PowerSeries k)
    have e : ∀ q : Polynomial k, Polynomial.aeval (X : PowerSeries k) q = (q : PowerSeries k) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [ha, hb]
      | monomial n a =>
        simp [Polynomial.aeval_monomial, monomial_eq_C_mul_X_pow, PowerSeries.algebraMap_eq]
    rw [e, e] at h1
    rw [h1, derivative_coe]
  have main : ∀ f : PowerSeries k, D f = (derivative k f) • D X := by
    intro f
    rw [← sub_eq_zero]
    have hI : (Ideal.span {(X : PowerSeries k)}) ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing
      (M := E) (Ideal.span {(X : PowerSeries k)}) hI
    have hmem : D f - (derivative k f) • D X ∈
        ⨅ n : ℕ, (Ideal.span {(X : PowerSeries k)}) ^ n • (⊤ : Submodule (PowerSeries k) E) := by
      rw [Submodule.mem_iInf]
      intro n
      set g : PowerSeries k := PowerSeries.mk fun i => coeff (i + (n + 1)) f with hg
      set p : Polynomial k := trunc (n + 1) f with hp
      have hf : f = X ^ (n + 1) * g + (p : PowerSeries k) :=
        eq_X_pow_mul_shift_add_trunc (n + 1) f
      have key : D f - (derivative k f) • D X =
          (X : PowerSeries k) ^ n • ((X : PowerSeries k) • D g - ((X : PowerSeries k) * derivative k g) • D X) := by
        have hD : D f = (X : PowerSeries k) ^ (n + 1) • D g
            + (g * (((n + 1 : ℕ) : PowerSeries k) * X ^ n)) • D X
            + (derivative k (p : PowerSeries k)) • D X := by
          conv_lhs => rw [hf]
          rw [map_add, D.leibniz, D.leibniz_pow, poly p]
          simp only [Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul (PowerSeries k), smul_smul]
        have hd : derivative k f = (X : PowerSeries k) ^ (n + 1) * derivative k g
            + g * (((n + 1 : ℕ) : PowerSeries k) * X ^ n) + derivative k (p : PowerSeries k) := by
          conv_lhs => rw [hf]
          rw [map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
          simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one]
        rw [hD, hd]
        simp only [add_smul, smul_sub, smul_smul, pow_succ, mul_assoc]
        abel
      rw [key, Ideal.span_singleton_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    rw [hbot] at hmem
    simpa using hmem
  refine ⟨main, LinearMap.toSpanSingleton (PowerSeries k) E (D X), ?_, ?_⟩
  · intro f
    simpa using main f
  · intro h hh
    apply LinearMap.ext_ring
    have := hh X
    rw [derivative_X] at this
    simp [← this]
