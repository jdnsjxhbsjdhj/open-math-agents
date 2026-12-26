import OMAStatements.S_mo_318741

open OMA.S_mo_318741

theorem OMA.solution : type_of% @OMA.S_mo_318741.main := by
  have coeff_eq (n k : ℕ) (hk : k ≤ n) (p q : Polynomial ℤ)
      (he : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) p =
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) q) :
      p.coeff k = q.coeff k := by
    have hm : p - q ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)} :=
      Ideal.Quotient.eq.mp he
    have hd := Ideal.mem_span_singleton.mp hm
    have hz := (Polynomial.X_pow_dvd_iff.mp hd) k (by omega)
    exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using hz)
  have hn (n : ℕ) : hClass n ^ (n + 1) = 0 := by
    rw [hClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨fun n => ⟨hn n, ?_⟩, ?_, ?_, ?_⟩
  · intro k a b hk he
    simp only [hClass, ← map_pow, ← map_zsmul] at he
    simpa using coeff_eq n k hk _ _ he
  · intro he
    change hClass 3 ^ 2 = hClass 3 ^ 1 at he
    simp only [hClass, ← map_pow] at he
    have hc := coeff_eq 3 2 (by decide) _ _ he
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X] at hc
  · intro n d1 d2 deg1 deg2 hd1 hd2
    have hp : fundClass n d1 deg1 * fundClass n d2 deg2 =
        ((deg1 : ℤ) * (deg2 : ℤ)) • hClass n ^ ((n - d1) + (n - d2)) := by
      simp only [fundClass, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
      rw [mul_comm (deg2 : ℤ) (deg1 : ℤ)]
    constructor
    · intro h
      rw [hp, fundClass, Nat.cast_mul]
      congr 2
      omega
    · intro h
      have hsum : (n - d1) + (n - d2) = (n + 1) + ((n - d1) + (n - d2) - (n + 1)) := by
        omega
      rw [hp, hsum, pow_add (hClass n) (n + 1), hn n, zero_mul, smul_zero]
  · intro n d deg hd
    rw [fundClass, smul_mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
