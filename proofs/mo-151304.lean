import OMAStatements.S_mo_151304
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_151304.main := by
  intro K _ n d hd G hG hGB
  set I := Ideal.span (OMA.S_mo_151304.gens K n d) with hI
  have hX0 : (X 0 : MvPolynomial (Fin (n+1)) K) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hstep : ∀ i : Fin n, (X i.castSucc - X i.succ ^ d : MvPolynomial (Fin (n+1)) K) ∈ I :=
    fun i => Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hmem : ∀ i : ℕ, (hi : i < n + 1) →
      (X ⟨i, hi⟩ : MvPolynomial (Fin (n+1)) K) ^ (d ^ i) ∈ I := by
    intro i
    induction i with
    | zero => intro hi; simpa using hX0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hstep ⟨i, by omega⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h1 ⊢
      rw [← Ideal.Quotient.eq] at h2
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
      rw [pow_succ, mul_comm, pow_mul, map_pow, ← h2, ← map_pow, h1]
  set L : Fin (n+1) := ⟨n, by omega⟩ with hL
  have hp := hmem n (by omega)
  have hp0 : (X L : MvPolynomial (Fin (n+1)) K) ^ (d ^ n) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  obtain ⟨g, hgG, hg0, hdeg⟩ := hGB _ hp hp0
  refine ⟨g, hgG, ?_⟩
  rw [MonomialOrder.degree_pow, MonomialOrder.degree_X] at hdeg
  set D := MonomialOrder.lex.degree g with hDdef
  have hD0 : ∀ j, j ≠ L → D j = 0 := by
    intro j hj
    have := hdeg j
    simp [Finsupp.single_apply] at this
    split_ifs at this with h
    · exact absurd h.symm hj
    · omega
  have hDLe : D L ≤ d ^ n := by
    have := hdeg L
    simp [Finsupp.single_apply] at this
    rwa [if_pos rfl] at this
  have hDs : D = Finsupp.single L (D L) := by
    ext j
    by_cases hj : j = L
    · subst hj; simp
    · rw [hD0 j hj, Finsupp.single_apply, if_neg (Ne.symm hj)]
  have hsupp : ∀ m ∈ g.support, m = Finsupp.single L (m L) := by
    intro m hm
    have hle := MonomialOrder.le_degree (m := MonomialOrder.lex) hm
    rw [MonomialOrder.lex_le_iff] at hle
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨i, hi1, hi2⟩ := hlt
      have hiL : i = L := by
        by_contra hne
        have := hD0 i hne
        simp only [ofLex_toLex] at hi2
        rw [← hDdef] at hi2
        omega
      ext j
      by_cases hj : j = L
      · subst hj; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
        have hjl : j < i := by
          rw [hiL]
          exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by simp [hL]; omega)) hj
        have := hi1 j hjl
        simp only [ofLex_toLex] at this
        rw [this, ← hDdef, hD0 j hj]
    · have : m = D := toLex.injective heq
      rw [this]; exact hDs
  have htot : D L ≤ g.totalDegree := by
    have := MvPolynomial.le_totalDegree (MonomialOrder.degree_mem_support hg0 (m := MonomialOrder.lex))
    rw [← hDdef, hDs] at this
    simpa [Finsupp.sum_single_index] using this
  by_contra hcon
  have hlt : D L < d ^ n := by omega
  set φ := aeval (R := K) (fun i : Fin (n+1) => (Polynomial.X : Polynomial K) ^ (d ^ (n - i.val)))
    with hφ
  have hIle : I ≤ Ideal.comap φ (Ideal.span {(Polynomial.X : Polynomial K) ^ (d ^ n)}) := by
    rw [hI, Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · simp only [SetLike.mem_coe, Ideal.mem_comap, hφ, aeval_X]
      simp
    · simp only [SetLike.mem_coe, Ideal.mem_comap, hφ, map_sub, map_pow, aeval_X,
        Fin.val_castSucc, Fin.val_succ]
      rw [← pow_mul, ← pow_succ, show n - (i.val + 1) + 1 = n - i.val by omega, sub_self]
      exact Ideal.zero_mem _
  have hdiv := Ideal.mem_span_singleton.mp (hIle (hG g hgG))
  have hφg : φ g = ∑ m ∈ g.support, Polynomial.monomial (m L) (coeff m g) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hφ, aeval_monomial, hsupp m hm, Finsupp.prod_single_index (by simp)]
    simp [hL, Polynomial.C_mul_X_pow_eq_monomial]
  have hc : (φ g).coeff (D L) = coeff D g := by
    rw [hφg, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single D]
    · simp
    · intro m hm hmD
      rw [Polynomial.coeff_monomial, if_neg]
      intro h
      apply hmD
      rw [hsupp m hm, hDs, h]
    · intro h
      exact absurd (MonomialOrder.degree_mem_support hg0) h
  have hcz : (φ g).coeff (D L) = 0 := by
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have hne : coeff D g ≠ 0 := by
    have := MonomialOrder.degree_mem_support hg0 (m := MonomialOrder.lex)
    rwa [mem_support_iff] at this
  exact hne (hc ▸ hcz)
