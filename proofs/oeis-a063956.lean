import OMAStatements.S_oeis_a063956

-- First proved in Lean by @ivillar (#28104), with subsequent revisions.
open OMA.S_oeis_a063956 Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a063956.main := by
  intro m n hm hn
  -- Sum every term over the primes of the product.
  have extend {d} (hd : d ∣ m * n) :
      a d = ∑ p ∈ (m * n).primeFactors, if d.factorization p = 1 then p else 0 := by
    refine sum_subset (primeFactors_mono hd (mul_ne_zero hm.ne' hn.ne')) fun p _ h => ?_
    have h₀ : d.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using h)
    simp [h₀]
  simp (disch := solve_by_elim [dvd_mul_right, dvd_mul_left, gcd_dvd_right, gcd_dvd_left,
    Dvd.dvd.trans, dvd_rfl]) only [extend, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp [factorization_mul, factorization_gcd, hm.ne', hn.ne']
  split_ifs <;> omega
