import OMAStatements.S_mo_442767

/-!
# Why the closed adic unit disk over K is Spa of the Tate algebra, not of K[T]

Source: https://mathoverflow.net/questions/442767
Credit: @Kay0k1

The coproduct of the pairs (Z[T], Z[T]) and (K, O_K) has underlying ring K[T] with the topology
given by O_K[T], that is, the Gauss topology (sup of coefficient norms). Adic spaces only see the
completion of such a pair. Let K be a nonarchimedean nontrivially normed field and B a complete
ultrametric normed commutative K-algebra. We prove:

1. If the powers of b in B are bounded, then every series sum a_n b^n with a_n tending to 0
   converges in B. So every restricted power series can be evaluated at b.
2. In that case evaluation of polynomials at b is bounded for the Gauss norm.
3. Conversely, if evaluation at b is bounded for the Gauss norm, then the powers of b are bounded.
   Hence T to b gives a bounded map out of K[T] exactly when b is power bounded.
4. For 0 < norm pi < 1 the partial sums of sum pi^n T^n are Cauchy in the Gauss norm and have no
   limit in K[T]. So K[T] is not complete and differs from its completion.

About the other point of the post: D(Spa K) = O^+(Spa K) = O_K is a set of sections. The closed
disk over K is the fibre product D x Spa K, and O_K is its set of K-points, not the space itself.

Scope: the analytic core on normed algebras. Huber pairs, adic spaces, Spa, and the invariance of
Spa under completion are not formalized, and the Tate algebra is not constructed as an object.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442767.main := by
  intro K _ _ B _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b C hC a ha
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    apply squeeze_zero_norm (a := fun n => ‖a n‖ * C)
    · intro n
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
    · simpa using ha.norm.mul_const C
  · intro b C hC p M hM
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [Polynomial.aeval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC0 hM0) ?_
    intro i _
    refine (norm_smul_le _ _).trans ?_
    rw [mul_comm C M]
    exact mul_le_mul (hM i) (hC i) (norm_nonneg _) hM0
  · intro b C h n
    have := h (Polynomial.X ^ n) 1 (fun m => by
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> simp)
    simpa using this
  · intro ϖ h0 h1 S
    have hpos : 0 < ‖ϖ‖ := norm_pos_iff.mpr h0
    have hcoeff : ∀ m n, (S m).coeff n = if n < m then ϖ ^ n else 0 := by
      intro m n
      simp only [S, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    constructor
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε h1
      refine ⟨N, fun m l hm hl n => ?_⟩
      rw [Polynomial.coeff_sub, hcoeff, hcoeff]
      by_cases hn : n < N
      · rw [if_pos (lt_of_lt_of_le hn hm), if_pos (lt_of_lt_of_le hn hl), sub_self, norm_zero]
        exact hε.le
      · have hb : ‖ϖ ^ n‖ ≤ ε := by
          rw [norm_pow]
          exact (pow_le_pow_of_le_one hpos.le h1.le (not_lt.mp hn)).trans hN.le
        split_ifs
        · rw [sub_self, norm_zero]; exact hε.le
        · rw [sub_zero]; exact hb
        · rw [zero_sub, norm_neg]; exact hb
        · rw [sub_self, norm_zero]; exact hε.le
    · rintro ⟨p, hp⟩
      set d := p.natDegree + 1 with hd
      have hpd : 0 < ‖ϖ‖ ^ d := pow_pos hpos d
      obtain ⟨N, hN⟩ := hp (‖ϖ‖ ^ d / 2) (by linarith)
      have h := hN (max N (d + 1)) (le_max_left _ _) d
      rw [Polynomial.coeff_sub, hcoeff, if_pos (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right _ _)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, norm_pow] at h
      linarith
