import OMAStatements.S_mo_454676

/-!
Source: https://mathoverflow.net/questions/454676
Credit: @Kay0k1

Weight-to-Euler-characteristic specialization behind the Kazhdan-Lusztig stalk formula: if stalk cohomology dimensions h(j) vanish in odd degrees and Frobenius acts on degree 2i with eigenvalues q^i, then the graded trace with s a square root of q equals the polynomial with coefficients h(2i) evaluated at q = s^2, and at s = 1 the polynomial value equals the alternating sum of dimensions. This is the bookkeeping that turns the q-graded l-adic computation into the complex Euler characteristic P(1). Caveat: parity vanishing, purity and the comparison between l-adic and complex stalk dimensions are hypotheses or outside scope; no sheaves are formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454676.main := by
  intro n h hodd
  have key : ∀ s : ℤ, ∑ j ∈ Finset.range (2 * n), (-1 : ℤ) ^ j * h j * s ^ j =
      (∑ i ∈ Finset.range n, Polynomial.C (h (2 * i)) * Polynomial.X ^ i).eval (s ^ 2) := by
    intro s
    rw [Polynomial.eval_finsetSum]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have h1 := hodd (2 * k + 1) ⟨k, rfl⟩
      simp [h1, pow_mul]
  refine ⟨key, ?_⟩
  have := key 1
  simpa using this
