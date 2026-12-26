import OMAReductions.R_Green36_green_36_variants_cks05_R1_H2_R1

private lemma pow_le_exp_mul_fact (n : ℕ) :
    (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hsingle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_le_iff₀ hpos).mp (hsingle.trans hsum)

private lemma exp_one_mul_pow_le_succ_pow (n : ℕ) :
    Real.exp 1 * (n : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ Real.exp (-(1 / ((n : ℝ) + 1))) := by
    have h := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    have heq : -(1 / ((n : ℝ) + 1)) + 1 = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp [ne_of_gt hn1]; ring
    linarith
  have hpow : ((n : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) ≤
      (Real.exp (-(1 / ((n : ℝ) + 1)))) ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) h1 (n + 1)
  have hexp : (Real.exp (-(1 / ((n : ℝ) + 1)))) ^ (n + 1) = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    field_simp [ne_of_gt hn1]
  rw [hexp, div_pow] at hpow
  have h2 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
  rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hn1.le (n + 1))
  rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ (pow_ne_zero (n + 1) (ne_of_gt hn1))] at h3
  exact h3

private lemma fact_mul_exp_le_pos : ∀ n : ℕ, 1 ≤ n →
    (n.factorial : ℝ) * Real.exp (n : ℝ) ≤ Real.exp 1 * (n : ℝ) * (n : ℝ) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have hexp : Real.exp ((m + 1 + 1 : ℕ) : ℝ) = Real.exp ((m + 1 : ℕ) : ℝ) * Real.exp 1 := by
        push_cast; rw [Real.exp_add]
      have hfac : (((m + 1 + 1).factorial : ℕ) : ℝ) =
          (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hstep := exp_one_mul_pow_le_succ_pow (m + 1)
      have hmul : (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1).factorial : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ)) *
          Real.exp 1 ≤
          (((m + 1 : ℕ) : ℝ) + 1) * (Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) *
          Real.exp 1 := by
        gcongr
      have hre : (((m + 1 : ℕ) : ℝ) + 1) *
          (Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * Real.exp 1 =
          Real.exp 1 * (((m + 1 : ℕ) : ℝ) + 1) * (Real.exp 1 * ((m + 1 : ℕ) : ℝ) ^ (m + 2)) := by
        rw [pow_succ]; ring
      have hfin : Real.exp 1 * (((m + 1 : ℕ) : ℝ) + 1) * (Real.exp 1 * ((m + 1 : ℕ) : ℝ) ^ (m + 2)) ≤
          Real.exp 1 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 2) := by
        gcongr
      calc (((m + 1 + 1).factorial : ℕ) : ℝ) * Real.exp ((m + 1 + 1 : ℕ) : ℝ)
          = (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1).factorial : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ)) *
            Real.exp 1 := by rw [hfac, hexp]; ring
        _ ≤ Real.exp 1 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 2) := by
            linarith [hmul, hre, hfin]
        _ = Real.exp 1 * ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1 + 1 : ℕ) : ℝ) ^ (m + 1 + 1) := by
            push_cast; ring

private lemma fact_mul_exp_le (n : ℕ) :
    (n.factorial : ℝ) * Real.exp (n : ℝ) ≤ Real.exp 1 * ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  cases n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, Real.exp_zero, mul_one, zero_add,
      pow_zero]
    exact Real.one_le_exp (by norm_num)
  | succ k =>
    have h := fact_mul_exp_le_pos (k + 1) (by omega)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith
    calc ((k + 1).factorial : ℝ) * Real.exp ((k + 1 : ℕ) : ℝ)
        ≤ Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := h
      _ ≤ Real.exp 1 * (((k + 1 : ℕ) : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by gcongr

private lemma exists_poly_mul_pow_le_one (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∃ d : ℕ, max N 1 ≤ d ∧ C * (d : ℝ) ^ m * q ^ d ≤ 1 := by
  have h1q : 0 < 1 - q := by linarith
  let B : ℝ := C * ((m + 1).factorial : ℝ) / (1 - q) ^ (m + 1)
  let d : ℕ := max (max N 1) (Nat.ceil B)
  have hd1 : 1 ≤ d := le_trans (le_max_right N 1) (le_max_left _ _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdB : B ≤ (d : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨d, le_max_left _ _, ?_⟩
  have hq_exp : q ≤ Real.exp (-(1 - q)) := by
    have := Real.add_one_le_exp (-(1 - q))
    linarith
  have hqd : q ^ d ≤ (Real.exp ((1 - q) * (d : ℝ)))⁻¹ := by
    calc q ^ d ≤ (Real.exp (-(1 - q))) ^ d := pow_le_pow_left₀ hq0 hq_exp d
      _ = Real.exp (-((1 - q) * (d : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = (Real.exp ((1 - q) * (d : ℝ)))⁻¹ := Real.exp_neg _
  have hexp_ge : ((1 - q) * (d : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
      Real.exp ((1 - q) * (d : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (1 - q) * (d : ℝ) by positivity) (m + 2)
    have hsingle := Finset.single_le_sum (f := fun i => ((1 - q) * (d : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1)))
    exact hsingle.trans hsum
  have hinv_le : (Real.exp ((1 - q) * (d : ℝ)))⁻¹ ≤
      ((m + 1).factorial : ℝ) / ((1 - q) * (d : ℝ)) ^ (m + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hpos_exp : 0 < Real.exp ((1 - q) * (d : ℝ)) := Real.exp_pos _
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (inv_pos.mpr hpos_exp).le
    rw [inv_mul_cancel₀ hpos_exp.ne'] at hmul
    rw [mul_div_assoc', div_le_iff₀ hfac_pos] at hmul
    linarith
  have hbound : C * (d : ℝ) ^ m * (((m + 1).factorial : ℝ) / ((1 - q) * (d : ℝ)) ^ (m + 1)) ≤ 1 := by
    have hstep : C * (d : ℝ) ^ m * (((m + 1).factorial : ℝ) / ((1 - q) * (d : ℝ)) ^ (m + 1)) =
        B / (d : ℝ) := by
      dsimp only [B]
      rw [mul_pow, pow_succ]
      field_simp [ne_of_gt hd_pos, ne_of_gt h1q]
      rw [pow_succ]
      ring
    rw [hstep, div_le_one hd_pos]
    exact hdB
  calc C * (d : ℝ) ^ m * q ^ d
      ≤ C * (d : ℝ) ^ m * (Real.exp ((1 - q) * (d : ℝ)))⁻¹ := by gcongr
    _ ≤ C * (d : ℝ) ^ m * (((m + 1).factorial : ℝ) / ((1 - q) * (d : ℝ)) ^ (m + 1)) := by gcongr
    _ ≤ 1 := hbound

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R1_H2_R1.H2 := by
  intro m L r hL hlt N
  set M : ℕ := ∑ i : Fin m, r i
  set P : ℕ := ∏ i : Fin m, r i ^ r i
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun i _ => ?_
    cases h : r i with
    | zero => simp
    | succ k => positivity
  have hM_pos : 0 < M := by
    by_contra hM0
    push Not at hM0
    have hMeq : M = 0 := by omega
    rw [hMeq] at hlt
    simp only [pow_zero] at hlt
    have : 2 ≤ L * P := by nlinarith
    omega
  have hMM_pos : (0 : ℝ) < ((M ^ M : ℕ) : ℝ) := by positivity
  let q : ℝ := ((L * P : ℕ) : ℝ) / ((M ^ M : ℕ) : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one hMM_pos]
    exact_mod_cast hlt
  let C : ℝ := (Real.exp 1 * ((M : ℝ) + 1)) ^ m
  obtain ⟨d, hd, hCqd⟩ := exists_poly_mul_pow_le_one C (by positivity) m q hq0 hq1 N
  have hdN : N ≤ d := le_trans (le_max_left N 1) hd
  have hd1 : 1 ≤ d := le_trans (le_max_right N 1) hd
  refine ⟨d, hdN, ?_⟩
  suffices hreal : ((L ^ d * ∏ i : Fin m, (r i * d).factorial : ℕ) : ℝ) ≤
      (((M * d).factorial : ℕ) : ℝ) by
    exact_mod_cast hreal
  have hprod_le :
      (∏ i : Fin m, (((r i * d).factorial : ℝ) * Real.exp ((r i * d : ℕ) : ℝ))) ≤
      (∏ i : Fin m, (Real.exp 1 * (((r i * d : ℕ) : ℝ) + 1) * ((r i * d : ℕ) : ℝ) ^ (r i * d))) := by
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => fact_mul_exp_le (r i * d)
  have hlhs_prod :
      (∏ i : Fin m, (((r i * d).factorial : ℝ) * Real.exp ((r i * d : ℕ) : ℝ))) =
      (∏ i : Fin m, ((r i * d).factorial : ℝ)) * Real.exp ((M * d : ℕ) : ℝ) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    simp only [M, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul]
  have hri_le : ∀ i : Fin m,
      Real.exp 1 * (((r i * d : ℕ) : ℝ) + 1) ≤ Real.exp 1 * ((M : ℝ) + 1) * (d : ℝ) := by
    intro i
    have hriM : r i ≤ M := Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_univ i)
    have hriM' : (r i : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hriM
    have hd1' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have hexp_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h1 : ((r i * d : ℕ) : ℝ) + 1 ≤ ((M : ℝ) + 1) * (d : ℝ) := by
      push_cast; nlinarith
    nlinarith
  have hrhs_prod :
      (∏ i : Fin m, (Real.exp 1 * (((r i * d : ℕ) : ℝ) + 1) * ((r i * d : ℕ) : ℝ) ^ (r i * d))) ≤
      C * (d : ℝ) ^ m * (P : ℝ) ^ d * (d : ℝ) ^ (M * d) := by
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ i : Fin m, (Real.exp 1 * (((r i * d : ℕ) : ℝ) + 1))) ≤ C * (d : ℝ) ^ m := by
      calc (∏ i : Fin m, (Real.exp 1 * (((r i * d : ℕ) : ℝ) + 1)))
          ≤ ∏ _i : Fin m, (Real.exp 1 * ((M : ℝ) + 1) * (d : ℝ)) :=
            Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hri_le i
        _ = (Real.exp 1 * ((M : ℝ) + 1) * (d : ℝ)) ^ m := by simp
        _ = C * (d : ℝ) ^ m := by dsimp only [C]; rw [mul_pow]
    have h2 : (∏ i : Fin m, ((r i * d : ℕ) : ℝ) ^ (r i * d)) =
        (P : ℝ) ^ d * (d : ℝ) ^ (M * d) := by
      have hterm : ∀ i : Fin m, ((r i * d : ℕ) : ℝ) ^ (r i * d) =
          ((r i : ℝ) ^ (r i)) ^ d * (d : ℝ) ^ (r i * d) := by
        intro i
        push_cast
        rw [mul_pow, pow_mul]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]
      congr 1
      · simp only [P, Nat.cast_prod, Nat.cast_pow]
      · congr 1
        simp only [M, Finset.sum_mul]
    rw [h2, mul_assoc (C * (d : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hmain_exp :
      (L : ℝ) ^ d * (∏ i : Fin m, ((r i * d).factorial : ℝ)) * Real.exp ((M * d : ℕ) : ℝ) ≤
      ((M * d : ℕ) : ℝ) ^ (M * d) := by
    have hstep1 : (L : ℝ) ^ d * (∏ i : Fin m, ((r i * d).factorial : ℝ)) *
        Real.exp ((M * d : ℕ) : ℝ) ≤
        (L : ℝ) ^ d * (C * (d : ℝ) ^ m * (P : ℝ) ^ d * (d : ℝ) ^ (M * d)) := by
      rw [mul_assoc, ← hlhs_prod]
      exact mul_le_mul_of_nonneg_left (hprod_le.trans hrhs_prod) (by positivity)
    have hq_eq : (L : ℝ) ^ d * (C * (d : ℝ) ^ m * (P : ℝ) ^ d * (d : ℝ) ^ (M * d)) =
        (C * (d : ℝ) ^ m * q ^ d) * ((M * d : ℕ) : ℝ) ^ (M * d) := by
      dsimp only [q]
      rw [div_pow]
      push_cast
      rw [mul_pow, mul_pow, pow_mul]
      have hMM_ne : ((M : ℝ) ^ M) ^ d ≠ 0 := pow_ne_zero d (pow_ne_zero M (Nat.cast_ne_zero.mpr (by omega)))
      field_simp [hMM_ne]
      rw [← pow_mul]
    calc (L : ℝ) ^ d * (∏ i : Fin m, ((r i * d).factorial : ℝ)) * Real.exp ((M * d : ℕ) : ℝ)
        ≤ (C * (d : ℝ) ^ m * q ^ d) * ((M * d : ℕ) : ℝ) ^ (M * d) := by rw [← hq_eq]; exact hstep1
      _ ≤ 1 * ((M * d : ℕ) : ℝ) ^ (M * d) :=
          mul_le_mul_of_nonneg_right hCqd (by positivity)
      _ = ((M * d : ℕ) : ℝ) ^ (M * d) := one_mul _
  have hlow := pow_le_exp_mul_fact (M * d)
  have hcomb : (L : ℝ) ^ d * (∏ i : Fin m, ((r i * d).factorial : ℝ)) *
      Real.exp ((M * d : ℕ) : ℝ) ≤
      Real.exp ((M * d : ℕ) : ℝ) * (((M * d).factorial : ℕ) : ℝ) :=
    hmain_exp.trans hlow
  have hexp_pos : 0 < Real.exp ((M * d : ℕ) : ℝ) := Real.exp_pos _
  have hcancel : (L : ℝ) ^ d * (∏ i : Fin m, ((r i * d).factorial : ℝ)) ≤
      (((M * d).factorial : ℕ) : ℝ) := by
    nlinarith
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcancel
