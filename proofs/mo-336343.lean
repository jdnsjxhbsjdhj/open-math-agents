import OMAStatements.S_mo_336343

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_336343.main := by
  have reduced_iff (R : Type) [CommRing R] (I : Ideal R) :
      IsReduced (R ⧸ I) ↔ I.IsRadical := by
    exact (Ideal.isRadical_iff_quotient_reduced I).symm
  have power_case (R : Type) [CommRing R] [IsDomain R] (f : R) (k : ℕ)
      (hf : f ≠ 0) (hu : ¬ IsUnit f) (hk : 2 ≤ k) :
      ¬ (Ideal.span {f ^ k}).IsRadical ∧ ¬ IsReduced (R ⧸ Ideal.span {f ^ k}) := by
    have hn : ¬ (Ideal.span {f ^ k}).IsRadical := by
      intro hr
      have hm : f ∈ Ideal.span {f ^ k} :=
        (Ideal.isRadical_iff_pow_one_lt k (by omega)).mp hr f
          (Ideal.subset_span (Set.mem_singleton _))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hc : f * 1 = f * (f * (f ^ m * a)) := by
        calc
          f * 1 = f := mul_one f
          _ = f ^ (m + 2) * a := ha
          _ = f * (f * (f ^ m * a)) := by rw [pow_add, pow_two]; ac_rfl
      have he := mul_left_cancel₀ hf hc
      exact hu (IsUnit.of_mul_eq_one _ he.symm)
    exact ⟨hn, fun h => hn ((reduced_iff R _).mp h)⟩
  refine ⟨reduced_iff, power_case, ?_, ?_, ?_, ?_⟩
  · intro K _ k hk
    exact (power_case (Polynomial K) Polynomial.X k Polynomial.X_ne_zero
      Polynomial.not_isUnit_X hk).2
  · intro g a b hg hab
    constructor
    · omega
    · omega
  · intro K _ n k hn hk
    exact power_case _ _ k (MvPolynomial.X_ne_zero _) (MvPolynomial.X_prime.not_unit) hk
  · intro R _ p hp
    have hr : (Ideal.span {p}).IsRadical :=
      (Ideal.isPrime_span_singleton_of_prime hp).isRadical
    exact ⟨hr, (reduced_iff R _).mpr hr⟩
