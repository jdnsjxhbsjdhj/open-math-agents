import OMAStatements.S_mo_277112

/-!
Source: https://mathoverflow.net/questions/277112
Credit: @Kay0k1

Kleiman style description of denominators of rational functions on a reduced ring: an element is a nonzerodivisor exactly when it lies in no minimal prime, with no finiteness condition on the set of minimal primes. This is the affine chart statement; behaviour under smooth or flat base change and the sheaf on an algebraic stack are not proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_277112.main := by
  intro R _ _ x
  constructor
  · intro hx p hp hxp
    exact (Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp)) hxp hx
  · intro h
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    have hy' : y ∈ nilradical R := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      simp only [Ideal.mem_sInf]
      intro p hp
      have hpp : p.IsPrime := hp.1.1
      have : y * x ∈ p := by rw [hy]; exact p.zero_mem
      exact (hpp.mem_or_mem this).resolve_right (h p hp)
    rw [nilradical_eq_zero R] at hy'
    simpa using hy'
