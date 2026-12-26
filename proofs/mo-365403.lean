import OMAStatements.S_mo_365403

open OMA.S_mo_365403

private theorem dec_dual (n : ℕ) (μ : ℝ) (S : Fin n → ℝ) :
    isDEC μ S ↔ ∀ (v0 : ℝ) (v : Fin n → ℝ), 0 < v0 →
      (∑ i, v i ^ 2) < v0 ^ 2 → -μ * v0 + ∑ i, S i * v i ≤ 0 := by
  constructor
  · rintro ⟨hμ, hS⟩ v0 v hv0 hv
    have hvn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ S v
    have hbound : (∑ i, S i * v i) ^ 2 ≤ (μ * v0) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hS hv.le hvn (sq_nonneg μ))
    have hp : 0 ≤ μ * v0 := mul_nonneg hμ hv0.le
    by_contra! h
    have hgt : μ * v0 < ∑ i, S i * v i := by linarith
    exact (not_lt_of_ge hbound) (pow_lt_pow_left₀ hgt hp (by decide))
  · intro h
    have hμ : 0 ≤ μ := by
      have hz := h 1 (fun _ => 0) (by norm_num) (by simp)
      simpa using hz
    refine ⟨hμ, ?_⟩
    let A : ℝ := ∑ i, S i ^ 2
    change A ≤ μ ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (S i)
    let r := Real.sqrt A
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = A := Real.sq_sqrt hA
    by_contra! hbad
    have hgt : μ < r := by
      by_contra! hle
      have := pow_le_pow_left₀ hr hle (2 : ℕ)
      linarith
    have ht : r < 2 * r - μ := by linarith
    have hsq : r ^ 2 < (2 * r - μ) ^ 2 :=
      pow_lt_pow_left₀ ht hr (by decide)
    have hv : A < (2 * r - μ) ^ 2 := hr2 ▸ hsq
    have hh := h (2 * r - μ) S (hr.trans_lt ht) hv
    have hsum : (∑ i, S i * S i) = A := by simp [A, pow_two]
    rw [hsum, ← hr2] at hh
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hgt.ne)]

theorem OMA.solution : type_of% @OMA.S_mo_365403.main := by
  refine ⟨dec_dual, ?_, ?_, ?_, ?_⟩
  · intro n μ1 μ2 c S1 S2 hc h1 h2
    have d1 := (dec_dual n μ1 S1).mp h1
    have d2 := (dec_dual n μ2 S2).mp h2
    constructor
    · apply (dec_dual n _ _).mpr
      intro v0 v hv0 hv
      simp only [add_mul, Finset.sum_add_distrib]
      linarith [d1 v0 v hv0 hv, d2 v0 v hv0 hv]
    · apply (dec_dual n _ _).mpr
      intro v0 v hv0 hv
      have hh := mul_nonpos_of_nonneg_of_nonpos hc (d1 v0 v hv0 hv)
      simp only [mul_add] at hh
      simp only [mul_assoc, ← Finset.mul_sum, neg_mul]
      linarith
  · intro n lam
    constructor
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · cases n with
      | zero => simp
      | succ n =>
        have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn)) (sq_nonneg lam)
  · intro R μ h
    rw [← h]
    exact (mul_nonneg_iff_of_pos_left (by positivity)).symm
  · intro n p0 c1 c2 u0 u hu0 _
    have meet (c : ℝ) : ∃! t : ℝ, p0 + t * u0 = c := by
      refine ⟨(c - p0) / u0, ?_, ?_⟩
      · change p0 + ((c - p0) / u0) * u0 = c
        rw [div_mul_cancel₀ _ hu0.ne']
        ring
      · intro t ht
        apply (eq_div_iff hu0.ne').mpr
        linarith
    exact ⟨meet c1, meet c2⟩
