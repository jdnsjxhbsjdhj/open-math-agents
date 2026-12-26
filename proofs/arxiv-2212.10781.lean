import OMAStatements.S_arxiv_2212_10781

open OMA.S_arxiv_2212_10781 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10781.main := by
  intro tail htail
  have hpaired : pairedMass tail = T (-1) * tail - T (-3) * tail := by
    simp only [pairedMass, pow_two, mul_sub, sub_mul, ← T_add]
    norm_num
    <;> ring
  have hvanish (k : ℤ) (hk : 1 < k) : tail.coeff k = 0 := by
    by_contra h
    have hmem : k ∈ tail.coeff.support := Finsupp.mem_support_iff.mpr h
    have hle := (Finset.le_max hmem).trans htail
    exact (not_le_of_gt hk) (WithBot.coe_le_coe.mp hle)
  rw [hpaired, LaurentPolynomial.degree, Finset.max_le_iff]
  intro n hn
  change (n : WithBot ℤ) ≤ ((0 : ℤ) : WithBot ℤ)
  rw [WithBot.coe_le_coe]
  by_contra h
  rw [Finsupp.mem_support_iff] at hn
  apply hn
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  rw [hvanish _ (by omega), hvanish _ (by omega), sub_self]
