import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1

-- Credit: @Egor-971
/-
The sign changes force every exponent in every supported monomial to be
even. Halving the exponents produces a polynomial q with expand 2 q = p.
Renaming commutes with expansion, so injectivity makes q symmetric.
The fundamental theorem of symmetric polynomials then gives the result.
-/

open MvPolynomial

section
variable {K : Type} [Field K] {n : ℕ}

private lemma sign_coeff (i : Fin n) (p : MvPolynomial (Fin n) K)
    (m : Fin n →₀ ℕ) :
    coeff m (aeval (fun j => if i = j then -X j else X j) p) =
      (-1 : K) ^ m i * coeff m p := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    by_cases h : 0 = m
    · subst m
      simp [algebraMap_eq]
    · simp [algebraMap_eq, coeff_C, h]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, mul_neg, coeff_neg, coeff_mul_X', coeff_mul_X']
      by_cases hi : i ∈ m.support
      · rw [if_pos hi, if_pos hi, hp]
        have he : m i = (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).symm
        rw [show (-1 : K) ^ m i = (-1 : K) ^ ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i) * (-1) from
          congrArg (fun r : ℕ => (-1 : K)^r) he |>.trans (pow_succ _ _)]
        ring
      · simp [hi]
    · rw [if_neg hij, coeff_mul_X', coeff_mul_X']
      by_cases hj : j ∈ m.support
      · rw [if_pos hj, if_pos hj, hp]
        simp [Finsupp.tsub_apply, Ne.symm hij]
      · simp [hj]

variable [CharZero K]

private lemma even_exponents (p : MvPolynomial (Fin n) K)
    (hinv : ∀ i : Fin n, aeval (fun j => if i = j then -X j else X j) p = p)
    (m : Fin n →₀ ℕ) (hm : m ∈ p.support) (i : Fin n) : Even (m i) := by
  rcases Nat.even_or_odd (m i) with h | h
  · exact h
  have he := sign_coeff i p m
  rw [hinv i, h.neg_one_pow, neg_one_mul] at he
  have hn := mem_support_iff.mp hm
  exact False.elim (hn (by linear_combination he / 2))

private lemma has_half (p : MvPolynomial (Fin n) K)
    (hinv : ∀ i : Fin n, aeval (fun j => if i = j then -X j else X j) p = p) :
    ∃ q, expand 2 q = p := by
  let half (m : Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => m i / 2)
  refine ⟨∑ m ∈ p.support, monomial (half m) (coeff m p), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (as_sum p).symm
  apply Finset.sum_congr rfl
  intro m hm
  have h : (2 : ℕ) • half m = m := by
    ext i
    change 2 • (m i / 2) = m i
    rw [smul_eq_mul]
    obtain ⟨k, hk⟩ := even_exponents p hinv m hm i
    omega
  rw [expand_monomial, h]

end

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1.H4 := by
  intro K hK hchar n g
  let e := esymmAlgHom (Fin n) K n
  have eb : Function.Bijective e := esymmAlgHom_fin_bijective K n
  have he : g = (expand 2).comp ((symmetricSubalgebra (Fin n) K).val.comp e) := by
    ext i : 1
    simp [g, e, esymmAlgHom_apply]
  have hi : Function.Injective (expand 2 (σ := Fin n) (R := K)) :=
    expand_injective (by decide)
  rw [he]
  constructor
  · intro p q hpq
    apply eb.1
    exact Subtype.ext (hi hpq)
  · intro p hsym hsign
    obtain ⟨q, hq⟩ := has_half p hsign
    have hs : q.IsSymmetric := by
      intro σ
      apply hi
      rw [← rename_expand, hq, hsym σ]
    obtain ⟨r, hr⟩ := eb.2 ⟨q, hs⟩
    refine ⟨r, ?_⟩
    simp only [AlgHom.comp_apply, hr]
    exact hq
