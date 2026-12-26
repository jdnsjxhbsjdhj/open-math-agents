import OMAStatements.S_mo_191647

open OMA.S_mo_191647 MvPolynomial

theorem OMA.rs : Function.Surjective reduceCoeffs :=
  MvPolynomial.map_surjective _ fun c => ⟨⟨c, 0⟩, rfl⟩

theorem OMA.ed (p : P D) (h : reduceCoeffs p = 0) :
    C (σ := Fin 2) (DualNumber.eps : D) ∣ p := by
  have hc (m : Fin 2 →₀ ℕ) : (coeff m p).fst = 0 := by
    simpa [reduceCoeffs, coeff_map] using congrArg (coeff m) h
  refine ⟨∑ m ∈ p.support, monomial m (TrivSqZeroExt.inl (M := ℂ) (coeff m p).snd), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [C_mul_monomial]
  congr 1
  exact TrivSqZeroExt.ext ((hc m).trans (zero_mul _).symm) (by simp)

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_191647.main := by
  refine ⟨Module.Flat.trans D (P D) B, fun a => ?_, le_antisymm (fun b hb => ?_) ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := rs a.re
    obtain ⟨i, hi⟩ := rs a.im
    exact ⟨⟨r, i⟩, QuadraticAlgebra.ext hr hi⟩
  · have h := RingHom.mem_ker.1 hb
    apply Ideal.mem_span_singleton.2
    change algebraMap (P D) B (C DualNumber.eps) ∣ b
    exact QuadraticAlgebra.algebraMap_dvd_iff.2
      ⟨ed _ (congrArg QuadraticAlgebra.re h), ed _ (congrArg QuadraticAlgebra.im h)⟩
  · refine Ideal.span_le.2 (Set.singleton_subset_iff.2
      (RingHom.mem_ker.2 (QuadraticAlgebra.ext ?_ (map_zero reduceCoeffs))))
    change MvPolynomial.map _ (C DualNumber.eps) = 0
    rw [map_C]
    exact map_zero C
  · simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    simpa [hx, hy, hz, pow_two] using congrArg (·.snd) h
