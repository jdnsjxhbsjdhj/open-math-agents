import OMAReductions.R_Erdos200_erdos_200_R2_H2_R1

/-! A factorial ratio gives a lower bound for the primorial with exponential slack. -/
open Nat Finset Chebyshev

private theorem ratio_dvd (n : ℕ) :
    (6*n)! * n ! ∣ lcmUpto (6*n) * (3*n)! * (2*n)! * (2*n)! := by
  have hl := lcmUpto_pos (6*n)
  rw [← factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  let b := p.log (6*n) + 1
  have hf (m : ℕ) (hm : m ≤ 6*n) :
      m.factorial.factorization p = ∑ i ∈ Ico 1 b, m / p^i :=
    factorization_factorial hp (lt_succ_of_le (log_mono_right hm))
  have hc : p.log (6*n) = ∑ _i ∈ Ico 1 b, (1 : ℕ) := by simp [b]
  repeat rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp only [ Finsupp.add_apply,
    factorization_lcmUpto _ hp, hf (6*n) le_rfl, hf n (by omega), hf (3*n) (by omega),
    hf (2*n) (by omega), hc, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have aux (m c : ℕ) (h : 0 < c) (e : 6*n = c*m) :
      6*n / p^i / c = m / p^i := by
    rw [Nat.div_div_eq_div_mul, mul_comm (p^i), e, Nat.mul_div_mul_left _ _ h]
  rw [← aux n 6 (by decide) rfl, ← aux (3*n) 2 (by decide) (by ring),
    ← aux (2*n) 3 (by decide) (by ring)]
  omega

open Stirling
open Real in
private theorem fac_bounds (m : ℕ) (hm : 0 < m) :
    m * (Real.log m - 1) ≤ Real.log (m ! : ℝ) ∧
    Real.log (m ! : ℝ) ≤ m * (Real.log m - 1) + √m + 1 := by
  have h := log_stirlingSeq_formula m
  rw [Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity)] at h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < m))
  rw [Real.log_sqrt (by positivity)] at hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hu : Real.log (stirlingSeq (j+1)) ≤ Real.log (stirlingSeq 1) :=
    log_stirlingSeq'_antitone (Nat.zero_le j)
  rw [stirlingSeq_one, Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num)] at hu
  constructor
  · linarith [log_stirlingSeq_bounded_by_constant j, Real.log_nonneg hm']
  · linarith

private theorem psi_lower (n : ℕ) (hn : 0 < n) :
    (6*n : ℝ) * Real.log 2 + n / 3 ≤
      ψ (↑(6*n) : ℝ) + 3 * Real.sqrt (↑(6*n)) + 3 := by
  have hl := lcmUpto_pos (6*n)
  have h := Real.log_le_log (by positivity : (0 : ℝ) < ↑((6*n)! * n ! : ℕ))
    (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) (ratio_dvd n)))
  simp only [Nat.cast_mul, Real.log_mul (by positivity : (↑(6*n)! : ℝ) ≠ 0)
    (by positivity : (↑n ! : ℝ) ≠ 0)] at h
  repeat rw [Real.log_mul (by positivity) (by positivity)] at h
  rw [← psi_eq_log_lcmUpto] at h
  have hu (m : ℕ) (hm : 0 < m) (hm' : m ≤ 6*n) :=
    (fac_bounds m hm).2.trans (add_le_add_left
      (add_le_add_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm' : (m : ℝ) ≤ ↑(6*n))) _) _)
  have a := (fac_bounds (6*n) (by omega)).1
  have b := (fac_bounds n hn).1
  have c := hu (3*n) (by omega) (by omega)
  have d := hu (2*n) (by omega) (by omega)
  have e := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3^3 / 2^4)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at e
  norm_num at e
  have f : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  push_cast at *
  rw [Real.log_mul (by positivity) (by positivity), f] at a
  rw [Real.log_mul (by positivity) (by positivity)] at c d
  linarith only [a,b,c,d,h,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

private theorem eventual_primorial :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2^k ≤ primorial k := by
  obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
  obtain ⟨N,hN⟩ := exists_nat_gt (54 * (C+3)^2 + 60)
  refine ⟨6*(N+1), fun k hk => ?_⟩
  let n := k / 6
  have hn : 0 < n := by omega
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hk' : (k : ℝ) ≤ 6*n + 6 := by exact_mod_cast (show k ≤ 6*n+6 by omega)
  have h := psi_lower n hn
  have g := hC (↑(6*n) : ℝ)
  have t := theta_mono (Nat.cast_le.mpr (show 6*n ≤ k by omega) :
    (↑(6*n) : ℝ) ≤ k)
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 6*n by positivity)
  push_cast at h g t
  have ht : (k : ℝ) * Real.log 2 ≤ θ k := by
    linarith only [h,g,t,s,sq_nonneg (Real.sqrt (6*n) - 18*(C+3)),hN,hn',
      mul_le_mul_of_nonneg_right hk' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [theta_eq_log_primorial, Nat.floor_natCast, ← Real.log_pow] at ht
  have hp := primorial_pos k
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp ht

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R2_H2_R1.H1 := by
  obtain ⟨K,hK⟩ := eventual_primorial
  refine ⟨K, fun k a d hk ha hd h => ?_⟩
  have divs (p : ℕ) (hp : p.Prime) (hpk : p ≤ k) : p ∣ d := by
    letI : Fact p.Prime := ⟨hp⟩
    by_contra hnd
    have hd' : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hnd
    let x := -(a : ZMod p) / d
    have hi := x.val_lt
    have hv : p ∣ a + x.val*d := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      exact (congrArg ((a : ZMod p) + ·) (div_mul_cancel₀ (-(a : ZMod p)) hd')).trans
        (add_neg_cancel _)
    have := (Nat.dvd_prime_two_le (h x.val (by omega)) hp.two_le).mp hv
    omega
  refine ⟨(hK k hk).trans (Nat.le_of_dvd hd ?_), divs⟩
  rw [primorial_eq_prod_primesLE]
  exact prod_primes_dvd d (fun _ hp => (mem_primesLE.mp hp).2.prime)
    (fun p hp => divs p (mem_primesLE.mp hp).2 (mem_primesLE.mp hp).1)
