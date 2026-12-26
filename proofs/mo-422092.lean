import OMAStatements.S_mo_422092
open MvPolynomial Ideal in
theorem OMA.solution : type_of% @OMA.S_mo_422092.main := by
  refine ⟨fun K _ r hr => ?_, fun K _ r hr => ?_, fun K _ u v => ⟨by ring, by simp, fun r hr => by simp [Polynomial.derivative_X_pow]; right; omega⟩⟩
  · by_cases h : r = 1 <;> simp [h]; omega
  · intro f m
    have hm : ∀ i, (X i : MvPolynomial (Fin 3) K) ∈ m := fun i => subset_span (by fin_cases i <;> simp)
    have hxy : X 0 * X 1 ∈ m ^ 2 := pow_two m ▸ mul_mem_mul (hm 0) (hm 1)
    refine ⟨fun h => ?_, fun h => Ideal.sub_mem _ hxy (pow_le_pow_right h (pow_mem_pow (hm 2) r))⟩
    by_contra hc
    obtain rfl : r = 1 := by omega
    let φ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K := aeval ![0, 0, Polynomial.X]
    have h4 := pow_right_mono (map_le_iff_le_comap.2 (span_le.2 ?_) : m.map φ ≤ span {Polynomial.X}) 2 (Ideal.map_pow φ m 2 ▸ mem_map_of_mem φ (Ideal.sub_mem _ hxy h))
    · simp [φ, f, span_singleton_pow, mem_span_singleton, Polynomial.X_pow_dvd_iff] at h4
      have := h4 1 (by norm_num)
      simp at this
    · rintro _ (rfl | rfl | rfl) <;> simp [φ]
