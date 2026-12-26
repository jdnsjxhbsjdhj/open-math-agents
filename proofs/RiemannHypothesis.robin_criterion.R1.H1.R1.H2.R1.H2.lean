-- Credit: @GusEllerm
import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1

namespace OMA.Sniper1_robin_H2

open Real Finset

/- Part 1: Elementary numerical logarithm bounds -/

private lemma log_two_gt : (0.693147 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma log_two_lt : Real.log 2 < (0.693148 : ℝ) := by
  have h := Real.log_two_lt_d9
  linarith

private lemma log_three_gt : (1.0985 : ℝ) < Real.log 3 := by
  have hpow : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 84) < Real.log ((3 : ℝ) ^ 53) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h2 := log_two_gt
  linarith

private lemma log_five_gt : (1.608 : ℝ) < Real.log 5 := by
  have hpow : (2 : ℝ) ^ 58 < (5 : ℝ) ^ 25 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 58) < Real.log ((5 : ℝ) ^ 25) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h2 := log_two_gt
  linarith

private lemma chebyshevA_gt :
    (0.921 : ℝ) < (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
  linarith [log_two_gt, log_three_gt, log_five_gt]

private lemma exp_30_gt : (10000000000000 : ℝ) < Real.exp 30 := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (2.718 : ℝ) ^ 30 < (Real.exp 1) ^ 30 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h3 : (Real.exp 1) ^ 30 = Real.exp 30 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4 : (10000000000000 : ℝ) < (2.718 : ℝ) ^ 30 := by norm_num
  linarith

/- Part 2: Elementary Stirling bounds for T(n) = log(n!) -/

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)

private lemma T_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ T n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ k hk ih =>
    have hT : T (k + 1) = T k + Real.log ((k + 1 : ℕ) : ℝ) := by
      simp only [T, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    rw [hT]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
    have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hk_pos.le
      have h2 : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by field_simp; ring
      linarith
    push_cast
    linarith

private lemma T_le {n : ℕ} (hn : 1 ≤ n) :
    T n ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [T]
  | succ k hk ih =>
    have hT : T (k + 1) = T k + Real.log ((k + 1 : ℕ) : ℝ) := by
      simp only [T, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    rw [hT]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hmul : ((k : ℝ) + 1) * (Real.log (k : ℝ) - Real.log ((k : ℝ) + 1)) ≤ -1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hk1_pos.le
      have h2 : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by field_simp; ring
      linarith
    push_cast
    linarith

/- Part 3: Chebyshev's 1852 factorial identity U(n) ≤ ψ(n) -/

private lemma card_Icc_dvd (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card = n / d := by
  have h1 : (Finset.Icc 1 (n / d)).card = n / d := by simp
  rw [← h1]
  symm
  refine Finset.card_bij (fun j _ => d * j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d j⟩
    exact (Nat.mul_le_mul_left d hj.2).trans (Nat.mul_div_le n d)
  · intro j₁ _ j₂ _ heq
    exact mul_left_cancel₀ (by omega : d ≠ 0) heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, ⟨j, rfl⟩⟩ := hk
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hj0
      have : j = 0 := by omega
      subst this
      omega
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hkn)

private lemma T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  unfold T
  have h1 : ∀ k ∈ Finset.Icc 1 n,
      Real.log (k : ℝ) = ∑ d ∈ Finset.Icc 1 n, if d ∣ k then ArithmeticFunction.vonMangoldt d else 0 := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hk0⟩
      refine ⟨⟨?_, (Nat.le_of_dvd (by omega) hdvd).trans hk.2⟩, hdvd⟩
      by_contra hd0
      have : d = 0 := by omega
      subst this
      rw [zero_dvd_iff] at hdvd
      omega
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_dvd n d hd.1]

private lemma T_eq_sum_vonMangoldt_of_le {m n : ℕ} (hmn : m ≤ n) :
    T m = ∑ d ∈ Finset.Icc 1 n, ((m / d : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt d := by
  rw [T_eq_sum_vonMangoldt m]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) ?_
  intro d hd hdm
  simp only [Finset.mem_Icc] at hd hdm
  have hlt : m < d := by omega
  rw [Nat.div_eq_of_lt hlt]
  simp

private lemma chebyshev_U_le_psi (n : ℕ) :
    T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) ≤ Chebyshev.psi (n : ℝ) := by
  rw [T_eq_sum_vonMangoldt n,
    T_eq_sum_vonMangoldt_of_le (Nat.div_le_self n 2),
    T_eq_sum_vonMangoldt_of_le (Nat.div_le_self n 3),
    T_eq_sum_vonMangoldt_of_le (Nat.div_le_self n 5),
    T_eq_sum_vonMangoldt_of_le (Nat.div_le_self n 30)]
  have hpsi : Chebyshev.psi (n : ℝ) = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt d := by
    simp only [Chebyshev.psi, Nat.floor_natCast]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [hpsi]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have hdiv (a : ℕ) : (n / a) / d = (n / d) / a := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  rw [hdiv 2, hdiv 3, hdiv 5, hdiv 30]
  set q := n / d
  have hq_nat : q + q / 30 ≤ q / 2 + q / 3 + q / 5 + 1 := by omega
  have hq_real : ((q : ℝ) - (q / 2 : ℕ) - (q / 3 : ℕ) - (q / 5 : ℕ) + (q / 30 : ℕ)) ≤ 1 := by
    have : (q : ℝ) + ((q / 30 : ℕ) : ℝ) ≤
        ((q / 2 : ℕ) : ℝ) + ((q / 3 : ℕ) : ℝ) + ((q / 5 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hq_nat
    linarith
  have hlam : 0 ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  nlinarith

/- Part 4: Explicit lower bound θ(n) ≥ 0.90 * n for n ≥ 4,000,000 -/

private lemma phi_mono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have h3 : (1 : ℝ) < Real.log 3 := by linarith [log_three_gt]
  have hloga : (1 : ℝ) < Real.log a := lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) ha)
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  nlinarith

private lemma phi_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b * Real.log b - b) - (a * Real.log a - a) ≤ (b - a) * Real.log b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have h1 := mul_le_mul_of_nonneg_left hlog ha.le
    have h2 : a * (b / a - 1) = b - a := by field_simp
    linarith
  nlinarith

private lemma theta_ge_point_nine {n : ℕ} (hn : 4000000 ≤ n) :
    (9 / 10 : ℝ) * (n : ℝ) ≤ Chebyshev.theta (n : ℝ) := by
  have hn_r : (4000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hT_n := T_ge (n := n) (by omega)
  have hT_2 := T_le (n := n / 2) (by omega)
  have hT_3 := T_le (n := n / 3) (by omega)
  have hT_5 := T_le (n := n / 5) (by omega)
  have hT_30 := T_ge (n := n / 30) (by omega)
  have hdiv_le (a : ℕ) (ha : 0 < a) : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast ha)]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n a)
  have hdiv_ge (a : ℕ) (ha : 0 < a) : (n : ℝ) / (a : ℝ) - 1 ≤ ((n / a : ℕ) : ℝ) := by
    have h1 : n < (n / a + 1) * a := by
      have := Nat.div_add_mod n a
      have := Nat.mod_lt n ha
      nlinarith
    have h2 : (n : ℝ) < (((n / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast h1
    have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    rw [sub_le_iff_le_add, div_le_iff₀ ha_r]
    linarith
  have hphi2 : ((n / 2 : ℕ) : ℝ) * Real.log ((n / 2 : ℕ) : ℝ) - ((n / 2 : ℕ) : ℝ) ≤
      ((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2 :=
    phi_mono (by exact_mod_cast (by omega : 3 ≤ n / 2)) (by simpa using hdiv_le 2 (by omega))
  have hphi3 : ((n / 3 : ℕ) : ℝ) * Real.log ((n / 3 : ℕ) : ℝ) - ((n / 3 : ℕ) : ℝ) ≤
      ((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3 :=
    phi_mono (by exact_mod_cast (by omega : 3 ≤ n / 3)) (by simpa using hdiv_le 3 (by omega))
  have hphi5 : ((n / 5 : ℕ) : ℝ) * Real.log ((n / 5 : ℕ) : ℝ) - ((n / 5 : ℕ) : ℝ) ≤
      ((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5 :=
    phi_mono (by exact_mod_cast (by omega : 3 ≤ n / 5)) (by simpa using hdiv_le 5 (by omega))
  have hphi30 : ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 - Real.log (n : ℝ) ≤
      ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ) - ((n / 30 : ℕ) : ℝ) := by
    have hsub := phi_sub_le (a := ((n / 30 : ℕ) : ℝ)) (b := (n : ℝ) / 30)
      (by exact_mod_cast (by omega : 0 < n / 30)) (by simpa using hdiv_le 30 (by omega))
    have hgap : (n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ) ≤ 1 := by
      have := hdiv_ge 30 (by omega); norm_num at this; linarith
    have hlog30 : Real.log ((n : ℝ) / 30) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog30_nn : 0 ≤ Real.log ((n : ℝ) / 30) := Real.log_nonneg (by linarith)
    nlinarith
  have hlog_le (a : ℕ) (ha : 1 ≤ a) (hle : 1 ≤ n / a) :
      Real.log ((n / a : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n / a))
      (by exact_mod_cast Nat.div_le_self n a)
  have hlog2_le := hlog_le 2 (by omega) (by omega)
  have hlog3_le := hlog_le 3 (by omega) (by omega)
  have hlog5_le := hlog_le 5 (by omega) (by omega)
  have hlog_div (c : ℝ) (hc : 0 < c) : Real.log ((n : ℝ) / c) = Real.log (n : ℝ) - Real.log c :=
    Real.log_div hn_pos.ne' hc.ne'
  have hlog30_eq : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have halg :
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))
      - (((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2)
      - (((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3)
      - (((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5)
      + (((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30)
      = ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * (n : ℝ) := by
    rw [hlog_div 2 (by norm_num), hlog_div 3 (by norm_num), hlog_div 5 (by norm_num),
      hlog_div 30 (by norm_num), hlog30_eq]
    ring
  have hpsi_lb : (0.921 : ℝ) * (n : ℝ) - 4 * Real.log (n : ℝ) - 1 ≤ Chebyshev.psi (n : ℝ) := by
    have hU := chebyshev_U_le_psi n
    have hA := chebyshevA_gt
    have hAn : (0.921 : ℝ) * (n : ℝ) ≤
        ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hA.le hn_pos.le
    linarith
  have hdiff := Chebyshev.psi_sub_theta_le (x := (n : ℝ)) (by linarith)
  set u := Real.sqrt (n : ℝ)
  have hu_sq : u ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hu_ge : (2000 : ℝ) ≤ u := by
    have : (2000 : ℝ) = Real.sqrt 4000000 := by
      rw [show (4000000 : ℝ) = 2000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
    exact Real.sqrt_le_sqrt hn_r
  have hu_pos : 0 < u := by linarith
  have hlogn_ub : Real.log (n : ℝ) ≤ u / 1000 + 13.26 := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]
      norm_num
    have h2 : Real.log u = Real.log (u / 2000) + Real.log 2000 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1; ring
    have h3 : Real.log (u / 2000) ≤ u / 2000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h4 : Real.log (2000 : ℝ) ≤ 11 * Real.log 2 := by
      have : (2000 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
      calc Real.log (2000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) this
        _ = 11 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have h5 := log_two_lt
    linarith
  have herr : 2 * u * Real.log (n : ℝ) + 4 * Real.log (n : ℝ) + 1 ≤ (0.021 : ℝ) * (n : ℝ) := by
    have h1 : 2 * u * Real.log (n : ℝ) ≤ 2 * u * (u / 1000 + 13.26) :=
      mul_le_mul_of_nonneg_left hlogn_ub (by linarith)
    nlinarith [hu_sq, hu_ge]
  linarith

/- Part 5: Finite Abel summation and telescoping sum bounds -/

private lemma primesLE_succ (m : ℕ) :
    Nat.primesLE (m + 1) =
      if (m + 1).Prime then insert (m + 1) (Nat.primesLE m) else Nat.primesLE m := by
  ext p
  by_cases hp : (m + 1).Prime
  · rw [if_pos hp]
    simp only [Nat.mem_primesLE, Finset.mem_insert]
    constructor
    · rintro ⟨hle, hpr⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact Or.inr ⟨by omega, hpr⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hle, hpr⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hpr⟩
  · rw [if_neg hp]
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hle, hpr⟩
      refine ⟨?_, hpr⟩
      by_contra hgt
      have : p = m + 1 := by omega
      subst this
      exact hp hpr
    · rintro ⟨hle, hpr⟩
      exact ⟨by omega, hpr⟩

private lemma theta_succ (m : ℕ) :
    Chebyshev.theta ((m + 1 : ℕ) : ℝ) =
      Chebyshev.theta (m : ℝ) + if (m + 1).Prime then Real.log ((m + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, primesLE_succ]
  split_ifs with hp
  · have hnot : m + 1 ∉ Nat.primesLE m := by
      simp only [Nat.mem_primesLE]
      omega
    rw [Finset.sum_insert hnot, add_comm]
  · simp

private lemma abel_sum_primes (g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) * g p =
      Chebyshev.theta (N : ℝ) * g N +
        ∑ k ∈ Finset.Icc 2 (N - 1), Chebyshev.theta (k : ℝ) * (g k - g (k + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hp2 : Nat.primesLE 2 = {2} := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hp⟩
        have := hp.two_le
        omega
      · rintro rfl
        exact ⟨le_rfl, Nat.prime_two⟩
    rw [Chebyshev.theta_eq_sum_primesLE_log, hp2]
    simp
  | succ m hm ih =>
    have hnot : m + 1 ∉ Nat.primesLE m := by
      simp only [Nat.mem_primesLE]
      omega
    have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_m : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [primesLE_succ, theta_succ, show m + 1 - 1 = m by omega, hIcc,
      Finset.sum_insert hnot_m]
    split_ifs with hp
    · rw [Finset.sum_insert hnot, ih]
      ring
    · rw [ih]
      ring

private lemma abel_telescope (g : ℕ → ℝ) {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    (N : ℝ) * g N + ∑ k ∈ Finset.Icc K (N - 1), (k : ℝ) * (g k - g (k + 1)) =
      (K : ℝ) * g K + ∑ k ∈ Finset.Icc (K + 1) N, g k := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc K (K - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (K + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, h2]
    simp
  | succ m hm ih =>
    have hIcc1 : Finset.Icc K m = insert m (Finset.Icc K (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : m ∉ Finset.Icc K (m - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m + 1 ∉ Finset.Icc (K + 1) m := by
      simp only [Finset.mem_Icc]; omega
    rw [show m + 1 - 1 = m by omega, hIcc1, Finset.sum_insert hnot1,
      hIcc2, Finset.sum_insert hnot2]
    push_cast
    linarith

private lemma sum_telescope_inv (a m : ℕ) :
    ∑ k ∈ Finset.Icc (a + 1) (a + m), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
      1 / ((a : ℝ) + 1) - 1 / ((a : ℝ) + (m : ℝ) + 1) := by
  induction m with
  | zero =>
    have h : Finset.Icc (a + 1) (a + 0) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h]; simp
  | succ m ih =>
    have hIcc : Finset.Icc (a + 1) (a + (m + 1)) =
        insert (a + m + 1) (Finset.Icc (a + 1) (a + m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : a + m + 1 ∉ Finset.Icc (a + 1) (a + m) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

private lemma sum_inv_sq_dyadic {a : ℕ} (ha : 10000 ≤ a) :
    (4999 / 10000 : ℝ) / (a : ℝ) ≤
      ∑ k ∈ Finset.Icc (a + 1) (2 * a), (1 : ℝ) / ((k : ℝ) ^ 2) := by
  have ha_r : (10000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have h1 : ∑ k ∈ Finset.Icc (a + 1) (2 * a), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) ≤
      ∑ k ∈ Finset.Icc (a + 1) (2 * a), (1 : ℝ) / ((k : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have heq : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp; ring
    rw [heq]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith only [hk_pos]
  have htel : ∑ k ∈ Finset.Icc (a + 1) (2 * a), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
      1 / ((a : ℝ) + 1) - 1 / (2 * (a : ℝ) + 1) := by
    rw [show 2 * a = a + a by omega, sum_telescope_inv a a]
    ring_nf
  rw [htel] at h1
  refine le_trans ?_ h1
  have hdiff : 1 / ((a : ℝ) + 1) - 1 / (2 * (a : ℝ) + 1) =
      (a : ℝ) / (((a : ℝ) + 1) * (2 * (a : ℝ) + 1)) := by
    field_simp; ring
  rw [hdiff, div_le_div_iff₀ ha_pos (by positivity)]
  nlinarith

/- Part 6: Main theorem (RiemannHypothesis.robin_criterion.R1.H1.R1.H2.R1.H2) -/

private theorem proof_H2 : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1.H2 := by
  intro _ H hH
  have hH_gt : (10000000000000 : ℝ) < H := lt_trans exp_30_gt hH
  have hH_pos : 0 < H := by linarith
  have hlogH_gt : (30 : ℝ) < Real.log H := by
    have := Real.log_lt_log (Real.exp_pos 30) hH
    rwa [Real.log_exp] at this
  have hlogH_pos : 0 < Real.log H := by linarith
  set sH := Real.sqrt H
  have hsH_sq : sH ^ 2 = H := Real.sq_sqrt hH_pos.le
  have hsH_gt : (3160000 : ℝ) < sH := by
    have : (3160000 : ℝ) ^ 2 < H := by linarith
    have h1 : Real.sqrt ((3160000 : ℝ) ^ 2) < Real.sqrt H :=
      Real.sqrt_lt_sqrt (by positivity) this
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hsH_pos : 0 < sH := by linarith
  set K : ℕ := ⌊Real.sqrt (2 * H)⌋₊ + 1
  have hK_gt_sqrt : Real.sqrt (2 * H) < (K : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (2 * H))
  have hK_le_sqrt : (K : ℝ) ≤ Real.sqrt (2 * H) + 1 := by
    have hfl : (⌊Real.sqrt (2 * H)⌋₊ : ℝ) ≤ Real.sqrt (2 * H) := Nat.floor_le (Real.sqrt_nonneg _)
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  have hK_ge : 4000000 ≤ K := by
    have h1 : (4000000 : ℝ) < Real.sqrt (2 * H) := by
      have : (4000000 : ℝ) ^ 2 < 2 * H := by linarith
      have h2 := Real.sqrt_lt_sqrt (by positivity) this
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have h2 : (4000000 : ℝ) < (K : ℝ) := lt_trans h1 hK_gt_sqrt
    exact_mod_cast h2.le
  have hK_r_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_le_rK : (K : ℝ) ≤ (14143 / 10000 : ℝ) * sH := by
    have hsq : (Real.sqrt (2 * H) + 1) ^ 2 ≤ ((14143 / 10000 : ℝ) * sH) ^ 2 := by
      have hs2 : Real.sqrt (2 * H) ^ 2 = 2 * H := Real.sq_sqrt (by linarith)
      have hs2_le : Real.sqrt (2 * H) ≤ 2 * sH := by
        rw [Real.sqrt_mul (by norm_num)]
        have hsq2 : Real.sqrt 2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
          rwa [Real.sqrt_sq (by norm_num)] at this
        exact mul_le_mul_of_nonneg_right hsq2 hsH_pos.le
      nlinarith only [hs2, hs2_le, hsH_sq, hsH_gt]
    have hle : Real.sqrt (2 * H) + 1 ≤ (14143 / 10000 : ℝ) * sH := by
      nlinarith only [hsq, Real.sqrt_nonneg (2 * H), hsH_pos]
    linarith
  have h16K_le : 16 * K ≤ ⌊H / 2⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    nlinarith only [hsH_sq, hsH_gt, hK_le_rK]
  let g : ℕ → ℝ := fun k =>
    if k < 2 then 0 else min (1 / (H * Real.log H)) (1 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)))
  have hg_nonneg : ∀ k, 0 ≤ g k := by
    intro k
    dsimp only [g]
    split_ifs with hk
    · exact le_rfl
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
      exact le_min (by positivity) (by positivity)
  have hg_anti : ∀ k, 2 ≤ k → g (k + 1) ≤ g k := by
    intro k hk
    have h1 : ¬ k < 2 := by omega
    have h2 : ¬ k + 1 < 2 := by omega
    simp only [g, if_neg h1, if_neg h2]
    refine min_le_min le_rfl ?_
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hsq_le : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith only [hk_r]
    exact mul_le_mul hsq_le hlog_le hlogk.le (by positivity)
  have hg_eq_of_ge_K : ∀ k, K ≤ k → g k = 1 / ((k : ℝ) ^ 2 * Real.log (k : ℝ)) := by
    intro k hk
    have hk2 : ¬ k < 2 := by omega
    simp only [g, if_neg hk2]
    refine min_eq_right ?_
    have hk_gt : Real.sqrt (2 * H) < (k : ℝ) := lt_of_lt_of_le hK_gt_sqrt (by exact_mod_cast hk)
    have hk_sq : 2 * H < (k : ℝ) ^ 2 := by
      have := pow_lt_pow_left₀ hk_gt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by linarith)] at this
    have hk_log : (1 / 2 : ℝ) * Real.log H < Real.log (k : ℝ) := by
      have h1 : Real.log (2 * H) < Real.log ((k : ℝ) ^ 2) := Real.log_lt_log (by linarith) hk_sq
      rw [Real.log_pow, Real.log_mul (by norm_num) hH_pos.ne'] at h1
      have h2 := log_two_gt
      push_cast at h1
      linarith
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith only [hk_sq, hk_log, hH_pos, hlogH_pos]
  have htrunc : ∑ p ∈ Nat.primesLE (16 * K),
      min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2) ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊,
        min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono h16K_le) ?_
    intro p hp _
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    exact le_min (by positivity) (by positivity)
  have hrew : ∑ p ∈ Nat.primesLE (16 * K),
      min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2) =
      ∑ p ∈ Nat.primesLE (16 * K), Real.log (p : ℝ) * g p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primesLE hp
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    simp only [g, if_neg (by omega : ¬ p < 2)]
    rw [mul_min_of_nonneg _ _ hlogp.le]
    congr 1
    · field_simp
    · field_simp
  have habel := abel_sum_primes g (N := 16 * K) (by omega)
  have hdrop : Chebyshev.theta ((16 * K : ℕ) : ℝ) * g (16 * K) +
      ∑ k ∈ Finset.Icc K (16 * K - 1), Chebyshev.theta (k : ℝ) * (g k - g (k + 1)) ≤
      Chebyshev.theta ((16 * K : ℕ) : ℝ) * g (16 * K) +
        ∑ k ∈ Finset.Icc 2 (16 * K - 1), Chebyshev.theta (k : ℝ) * (g k - g (k + 1)) := by
    refine add_le_add le_rfl ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) ?_
    intro k hk _
    simp only [Finset.mem_Icc] at hk
    have hth := Chebyshev.theta_nonneg (k : ℝ)
    have hdg : 0 ≤ g k - g (k + 1) := sub_nonneg.mpr (hg_anti k hk.1)
    exact mul_nonneg hth hdg
  have hplug : (9 / 10 : ℝ) * (((16 * K : ℕ) : ℝ) * g (16 * K) +
      ∑ k ∈ Finset.Icc K (16 * K - 1), (k : ℝ) * (g k - g (k + 1))) ≤
      Chebyshev.theta ((16 * K : ℕ) : ℝ) * g (16 * K) +
        ∑ k ∈ Finset.Icc K (16 * K - 1), Chebyshev.theta (k : ℝ) * (g k - g (k + 1)) := by
    rw [mul_add, Finset.mul_sum]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (theta_ge_point_nine (by omega)) (hg_nonneg _)
    · refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (theta_ge_point_nine (by omega))
        (sub_nonneg.mpr (hg_anti k (by omega)))
  rw [abel_telescope g (by omega) (by omega)] at hplug
  have hlogK_ub : Real.log (K : ℝ) ≤ (1535 / 3000 : ℝ) * Real.log H := by
    have h1 : Real.log (K : ℝ) ≤ Real.log ((14143 / 10000 : ℝ) * sH) :=
      Real.log_le_log hK_r_pos hK_le_rK
    rw [Real.log_mul (by norm_num) hsH_pos.ne'] at h1
    have hsH_log : Real.log sH = (1 / 2 : ℝ) * Real.log H := by
      have : Real.log H = 2 * Real.log sH := by
        rw [← hsH_sq, Real.log_pow]; norm_num
      linarith
    have h14143 : Real.log (14143 / 10000 : ℝ) ≤ (35 / 100 : ℝ) := by
      have hsq : ((14143 / 10000 : ℝ) ^ 2) ≤ (201 / 100 : ℝ) := by norm_num
      have hl1 : 2 * Real.log (14143 / 10000 : ℝ) ≤ Real.log (201 / 100 : ℝ) := by
        have := Real.log_le_log (by norm_num) hsq
        rw [Real.log_pow] at this
        norm_num at this
        exact this
      have hl2 : Real.log (201 / 100 : ℝ) = Real.log 2 + Real.log (201 / 200 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hl3 : Real.log (201 / 200 : ℝ) ≤ (1 / 200 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 201 / 200 by norm_num)
        linarith
      linarith [log_two_lt]
    linarith
  have hlog2pow (j : ℕ) :
      Real.log (((2 ^ j * K : ℕ) : ℝ)) ≤ ((1535 + 70 * (j : ℝ)) / 3000) * Real.log H := by
    have heq : ((2 ^ j * K : ℕ) : ℝ) = (2 : ℝ) ^ j * (K : ℝ) := by push_cast; rfl
    rw [heq, Real.log_mul (by positivity) hK_r_pos.ne', Real.log_pow]
    have h2 := log_two_lt
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith only [hlogK_ub, h2, hj_nn, hlogH_gt]
  have hterm0 : (1 / ((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ))) * (sH⁻¹ * (Real.log H)⁻¹) ≤
      (K : ℝ) * g K := by
    rw [hg_eq_of_ge_K K le_rfl]
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have heq : (K : ℝ) * (1 / ((K : ℝ) ^ 2 * Real.log (K : ℝ))) =
        1 / ((K : ℝ) * Real.log (K : ℝ)) := by field_simp
    rw [heq]
    have hden : (K : ℝ) * Real.log (K : ℝ) ≤
        ((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ)) * (sH * Real.log H) := by
      have hmul := mul_le_mul hK_le_rK hlogK_ub hlogK_pos.le (by positivity)
      linarith
    have hinv : 1 / (((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ)) * (sH * Real.log H)) ≤
        1 / ((K : ℝ) * Real.log (K : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hden
    have hrhs : (1 / ((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ))) * (sH⁻¹ * (Real.log H)⁻¹) =
        1 / (((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ)) * (sH * Real.log H)) := by
      field_simp
    linarith
  have hdyad (j : ℕ) :
      ((4999 / 10000 : ℝ) / ((2 : ℝ) ^ j * (14143 / 10000 : ℝ) * ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000))) *
          (sH⁻¹ * (Real.log H)⁻¹) ≤
        ∑ k ∈ Finset.Icc (2 ^ j * K + 1) (2 ^ (j + 1) * K), g k := by
    set a := 2 ^ j * K
    have ha_ge : 10000 ≤ a := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      exact (by omega : 10000 ≤ K).trans (Nat.le_mul_of_pos_left K (by omega))
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have h2a_eq : 2 ^ (j + 1) * K = 2 * a := by ring
    rw [h2a_eq]
    have hlog2a_pos : 0 < Real.log ((2 * a : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * a))
    have hstep1 : (∑ k ∈ Finset.Icc (a + 1) (2 * a), (1 : ℝ) / ((k : ℝ) ^ 2)) /
        Real.log ((2 * a : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc (a + 1) (2 * a), g k := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hKk : K ≤ k := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hKa : K ≤ a := Nat.le_mul_of_pos_left K (by omega)
        omega
      rw [hg_eq_of_ge_K k hKk, div_div]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      refine one_div_le_one_div_of_le (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.log_le_log hk_pos (by exact_mod_cast hk.2)
    have hstep2 := div_le_div_of_nonneg_right (sum_inv_sq_dyadic ha_ge) hlog2a_pos.le
    have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ j * (14143 / 10000 : ℝ) * sH := by
      have : (a : ℝ) = (2 : ℝ) ^ j * (K : ℝ) := by push_cast [a]; rfl
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left hK_le_rK (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
    have hlog2a_le : Real.log ((2 * a : ℕ) : ℝ) ≤
        ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000) * Real.log H := by
      rw [← h2a_eq]
      exact hlog2pow (j + 1)
    have hden : (a : ℝ) * Real.log ((2 * a : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ j * (14143 / 10000 : ℝ) * ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000)) *
          (sH * Real.log H) := by
      have hmul := mul_le_mul ha_le hlog2a_le hlog2a_pos.le (by positivity)
      linarith
    have hstep3 : ((4999 / 10000 : ℝ) /
        ((2 : ℝ) ^ j * (14143 / 10000 : ℝ) * ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000))) *
        (sH⁻¹ * (Real.log H)⁻¹) ≤
        ((4999 / 10000 : ℝ) / (a : ℝ)) / Real.log ((2 * a : ℕ) : ℝ) := by
      have hlhs : ((4999 / 10000 : ℝ) /
          ((2 : ℝ) ^ j * (14143 / 10000 : ℝ) * ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000))) *
          (sH⁻¹ * (Real.log H)⁻¹) =
          (4999 / 10000 : ℝ) /
            (((2 : ℝ) ^ j * (14143 / 10000 : ℝ) * ((1535 + 70 * ((j + 1 : ℕ) : ℝ)) / 3000)) *
              (sH * Real.log H)) := by
        field_simp
      rw [hlhs]
      conv_rhs => rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    linarith
  have hsplit : ∑ k ∈ Finset.Icc (K + 1) (16 * K), g k =
      (∑ k ∈ Finset.Icc (2 ^ 0 * K + 1) (2 ^ (0 + 1) * K), g k) +
      (∑ k ∈ Finset.Icc (2 ^ 1 * K + 1) (2 ^ (1 + 1) * K), g k) +
      (∑ k ∈ Finset.Icc (2 ^ 2 * K + 1) (2 ^ (2 + 1) * K), g k) +
      (∑ k ∈ Finset.Icc (2 ^ 3 * K + 1) (2 ^ (3 + 1) * K), g k) := by
    have hjoin (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
        (∑ k ∈ Finset.Icc (a + 1) b, g k) + (∑ k ∈ Finset.Icc (b + 1) c, g k) =
          ∑ k ∈ Finset.Icc (a + 1) c, g k := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have h12 := hjoin K (2 * K) (4 * K) (by omega) (by omega)
    have h123 := hjoin K (4 * K) (8 * K) (by omega) (by omega)
    have h1234 := hjoin K (8 * K) (16 * K) (by omega) (by omega)
    norm_num
    linarith
  have hd0 := hdyad 0
  have hd1 := hdyad 1
  have hd2 := hdyad 2
  have hd3 := hdyad 3
  have hrpow : H ^ (-(1 / 2 : ℝ)) = sH⁻¹ := by
    rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hscale_pos : 0 < sH⁻¹ * (Real.log H)⁻¹ := by positivity
  have hconst : (113 / 50 : ℝ) ≤ (9 / 10 : ℝ) * (
      1 / ((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ)) +
      (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 0 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((0 + 1 : ℕ) : ℝ)) / 3000)) +
      (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 1 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((1 + 1 : ℕ) : ℝ)) / 3000)) +
      (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 2 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((2 + 1 : ℕ) : ℝ)) / 3000)) +
      (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 3 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((3 + 1 : ℕ) : ℝ)) / 3000))) := by
    norm_num
  have hsum_ge :
      (1 / ((14143 / 10000 : ℝ) * (1535 / 3000 : ℝ)) +
        (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 0 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((0 + 1 : ℕ) : ℝ)) / 3000)) +
        (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 1 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((1 + 1 : ℕ) : ℝ)) / 3000)) +
        (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 2 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((2 + 1 : ℕ) : ℝ)) / 3000)) +
        (4999 / 10000 : ℝ) / ((2 : ℝ) ^ 3 * (14143 / 10000 : ℝ) * ((1535 + 70 * ((3 + 1 : ℕ) : ℝ)) / 3000))) *
        (sH⁻¹ * (Real.log H)⁻¹) ≤
      (K : ℝ) * g K + ∑ k ∈ Finset.Icc (K + 1) (16 * K), g k := by
    rw [hsplit]
    simp only [add_mul]
    linarith [hterm0, hd0, hd1, hd2, hd3]
  have hcomb : (113 / 50 : ℝ) * (sH⁻¹ * (Real.log H)⁻¹) ≤
      (9 / 10 : ℝ) * ((K : ℝ) * g K + ∑ k ∈ Finset.Icc (K + 1) (16 * K), g k) := by
    have hmul := mul_le_mul_of_nonneg_right hconst hscale_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hsum_ge (by norm_num : (0 : ℝ) ≤ 9 / 10)
    linarith
  linarith

end OMA.Sniper1_robin_H2

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R1_H2_R1.H2 :=
  OMA.Sniper1_robin_H2.proof_H2
