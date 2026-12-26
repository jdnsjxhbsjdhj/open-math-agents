import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1

/-!
# Proof of `RiemannHypothesis.robin_criterion_rhs.R1.H3.R1.H1`

Unconditional verification of Robin's inequality `σ(m) < e^γ m log(log m)` for all
`5040 < m < 131072` with exactly 4 distinct prime factors.
-/

-- Credit: @GusEllerm

open Real Finset
open scoped ArithmeticFunction.sigma

namespace OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1

/- Part 1: Elementary lower bound `17808 / 10000 < exp γ` via `H_n - log(n+1) + 1/(2(n+1)) ≤ γ` -/

private lemma log_one_add_lt_sub_div {x : ℝ} (hx : 0 < x) :
    log (1 + x) < x - x ^ 2 / (2 * (1 + x)) := by
  let g : ℝ → ℝ := fun t => t - t ^ 2 / (2 * (1 + t)) - log (1 + t)
  have hg_cont : ContinuousOn g (Set.Icc 0 x) := by
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) ?_
    · refine ContinuousOn.div (continuousOn_pow 2)
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
      intro t ht; linarith [ht.1]
    · refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
      intro t ht; linarith [ht.1]
  have hg_deriv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h2t : (2 : ℝ) * (1 + t) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have hlin : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / (2 * (1 + u)))
        ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 t := by
        simpa using hlin.const_mul (2 : ℝ)
      exact hnum.div hden h2t
    have hd3 : HasDerivAt (fun u : ℝ => log (1 + u)) (1 / (1 + t)) t := by
      simpa using hlin.log h1t
    have hcomb := (hd1.sub hd2).sub hd3
    refine hcomb.congr_deriv ?_
    field_simp
    ring
  have hstrict : StrictMonoOn g (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) hg_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg_deriv t ht).deriv]
    have ht0 : 0 < t := ht.1
    positivity
  have h0x : g 0 < g x := hstrict (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx
  dsimp only [g] at h0x
  norm_num at h0x
  linarith

private lemma seq_mono_step (k : ℕ) :
    (harmonic k : ℝ) - log ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) <
      (harmonic (k + 1) : ℝ) - log (((k + 1 : ℕ) : ℝ) + 1) +
        1 / (2 * (((k + 1 : ℕ) : ℝ) + 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlog := log_one_add_lt_sub_div (div_pos one_pos hk1)
  have h1 : 1 + 1 / ((k : ℝ) + 1) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by field_simp; ring
  have hident : 1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1)) ^ 2 / (2 * (((k : ℝ) + 2) / ((k : ℝ) + 1))) =
      1 / ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 2)) - 1 / (2 * ((k : ℝ) + 1)) := by
    field_simp [hk1.ne', hk2.ne']
    ring
  rw [h1, log_div hk2.ne' hk1.ne', hident] at hlog
  have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
    rw [harmonic_succ]
    push_cast
    ring
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  linarith

private lemma harmonic_lower_gamma (n : ℕ) :
    (harmonic n : ℝ) - log ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1)) ≤ eulerMascheroniConstant := by
  let a : ℕ → ℝ := fun k => eulerMascheroniSeq k + 1 / (2 * ((k : ℝ) + 1))
  have ha_eq : ∀ k : ℕ, a k = (harmonic k : ℝ) - log ((k : ℝ) + 1) + 1 / (2 * ((k : ℝ) + 1)) :=
    fun _ => rfl
  have ha_le : ∀ m : ℕ, n ≤ m → a n ≤ a m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (seq_mono_step k).le
  have htend : Filter.Tendsto a Filter.atTop (nhds eulerMascheroniConstant) := by
    have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (2 * ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hlin
    simpa [a] using tendsto_eulerMascheroniSeq.add h2
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨n, ha_le⟩)

private lemma exp_ge_of_taylor_pow {x y : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hxm : (m : ℝ) * x = y) :
    (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) ^ m ≤ exp y := by
  have h1 : ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) ≤ exp x :=
    Real.sum_le_exp_of_nonneg hx n
  have hnn : 0 ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) ^ m
      ≤ (exp x) ^ m := pow_le_pow_left₀ hnn h1 m
    _ = exp ((m : ℝ) * x) := (exp_nat_mul x m).symm
    _ = exp y := by rw [hxm]

private lemma exp_le_of_taylor_pow {x y : ℝ} {m n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n)
    (hxm : (m : ℝ) * x = y) :
    exp y ≤ (∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) +
      x ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * n))) ^ m := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) hn
  rw [abs_of_nonneg hx0] at hb
  push_cast at hb
  have h1 : exp x ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) +
      x ^ n * (((n : ℝ) + 1) / ((n.factorial : ℝ) * n)) := by
    linarith [(abs_le.mp hb).2]
  calc exp y = exp ((m : ℝ) * x) := by rw [hxm]
    _ = (exp x) ^ m := exp_nat_mul x m
    _ ≤ _ := pow_le_pow_left₀ (exp_pos x).le h1 m

private lemma exp_gamma_gt_17808 : (17808 : ℝ) / 10000 < exp eulerMascheroniConstant := by
  have hq : (349 : ℚ) / 91 < harmonic 25 + 1 / 52 := by decide +kernel
  have hqR' : (((349 : ℚ) / 91 : ℚ) : ℝ) < ((harmonic 25 + 1 / 52 : ℚ) : ℝ) := Rat.cast_lt.mpr hq
  have hqR : (349 : ℝ) / 91 < (harmonic 25 : ℝ) + 1 / 52 := by push_cast at hqR'; exact hqR'
  have hγ := harmonic_lower_gamma 25
  have hlt : (349 : ℝ) / 91 - log 26 < eulerMascheroniConstant := by
    have h26 : ((25 : ℕ) : ℝ) + 1 = 26 := by norm_num
    rw [h26] at hγ
    linarith
  have he := exp_lt_exp.mpr hlt
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 26)] at he
  have hlb := exp_ge_of_taylor_pow (x := (349 : ℝ) / 728) (y := (349 : ℝ) / 91) (m := 8) (n := 8)
    (by norm_num) (by norm_num)
  have hnum : (17808 : ℝ) / 10000 * 26 <
      (∑ i ∈ Finset.range 8, ((349 : ℝ) / 728) ^ i / (i.factorial : ℝ)) ^ 8 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma log_log_5041_gt : (857 : ℝ) / 400 < log (log 5041) := by
  have h1 : exp ((341 : ℝ) / 40) < 5041 := by
    have hub := exp_le_of_taylor_pow (x := (341 : ℝ) / 640) (y := (341 : ℝ) / 40) (m := 16) (n := 8)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 8, ((341 : ℝ) / 640) ^ i / (i.factorial : ℝ) +
        ((341 : ℝ) / 640) ^ 8 * (((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8))) ^ 16 < 5041 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog1 : (341 : ℝ) / 40 < log 5041 := (lt_log_iff_exp_lt (by norm_num)).mpr h1
  have h2 : exp ((857 : ℝ) / 400) < (341 : ℝ) / 40 := by
    have hub := exp_le_of_taylor_pow (x := (857 : ℝ) / 1600) (y := (857 : ℝ) / 400) (m := 4) (n := 8)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 8, ((857 : ℝ) / 1600) ^ i / (i.factorial : ℝ) +
        ((857 : ℝ) / 1600) ^ 8 * (((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8))) ^ 4 < (341 : ℝ) / 40 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  exact (lt_log_iff_exp_lt (by linarith)).mpr (h2.trans hlog1)

private lemma log_log_10080_gt : (111 : ℝ) / 50 < log (log 10080) := by
  have h1 : exp ((1843 : ℝ) / 200) < 10080 := by
    have hub := exp_le_of_taylor_pow (x := (1843 : ℝ) / 3200) (y := (1843 : ℝ) / 200) (m := 16) (n := 7)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 7, ((1843 : ℝ) / 3200) ^ i / (i.factorial : ℝ) +
        ((1843 : ℝ) / 3200) ^ 7 * (((7 : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * 7))) ^ 16 < 10080 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog1 : (1843 : ℝ) / 200 < log 10080 := (lt_log_iff_exp_lt (by norm_num)).mpr h1
  have h2 : exp ((111 : ℝ) / 50) < (1843 : ℝ) / 200 := by
    have hub := exp_le_of_taylor_pow (x := (111 : ℝ) / 200) (y := (111 : ℝ) / 50) (m := 4) (n := 7)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 7, ((111 : ℝ) / 200) ^ i / (i.factorial : ℝ) +
        ((111 : ℝ) / 200) ^ 7 * (((7 : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * 7))) ^ 4 < (1843 : ℝ) / 200 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  exact (lt_log_iff_exp_lt (by linarith)).mpr (h2.trans hlog1)

private lemma log_log_25200_gt : (463 : ℝ) / 200 < log (log 25200) := by
  have h1 : exp ((1013 : ℝ) / 100) < 25200 := by
    have hub := exp_le_of_taylor_pow (x := (1013 : ℝ) / 1600) (y := (1013 : ℝ) / 100) (m := 16) (n := 7)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 7, ((1013 : ℝ) / 1600) ^ i / (i.factorial : ℝ) +
        ((1013 : ℝ) / 1600) ^ 7 * (((7 : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * 7))) ^ 16 < 25200 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog1 : (1013 : ℝ) / 100 < log 25200 := (lt_log_iff_exp_lt (by norm_num)).mpr h1
  have h2 : exp ((463 : ℝ) / 200) < (1013 : ℝ) / 100 := by
    have hub := exp_le_of_taylor_pow (x := (463 : ℝ) / 800) (y := (463 : ℝ) / 200) (m := 4) (n := 7)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
    have hnum : (∑ i ∈ Finset.range 7, ((463 : ℝ) / 800) ^ i / (i.factorial : ℝ) +
        ((463 : ℝ) / 800) ^ 7 * (((7 : ℝ) + 1) / ((Nat.factorial 7 : ℝ) * 7))) ^ 4 < (1013 : ℝ) / 100 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  exact (lt_log_iff_exp_lt (by linarith)).mpr (h2.trans hlog1)

private lemma robin_rhs_gt_5041 {m : ℕ} (hm : 5040 < m) :
    (3815 : ℝ) / 1000 < exp eulerMascheroniConstant * log (log m) := by
  have hm1 : (5041 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < log 5041 := log_pos (by norm_num)
  have hll : log (log 5041) ≤ log (log m) :=
    log_le_log hlog_pos (log_le_log (by norm_num) hm1)
  have hll' : (857 : ℝ) / 400 < log (log m) := log_log_5041_gt.trans_le hll
  have hmul := mul_lt_mul'' exp_gamma_gt_17808 hll' (by norm_num) (by norm_num)
  linarith

private lemma robin_rhs_gt_10080 {m : ℕ} (hm : 10080 ≤ m) :
    (395 : ℝ) / 100 < exp eulerMascheroniConstant * log (log m) := by
  have hm1 : (10080 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < log 10080 := log_pos (by norm_num)
  have hll : log (log 10080) ≤ log (log m) :=
    log_le_log hlog_pos (log_le_log (by norm_num) hm1)
  have hll' : (111 : ℝ) / 50 < log (log m) := log_log_10080_gt.trans_le hll
  have hmul := mul_lt_mul'' exp_gamma_gt_17808 hll' (by norm_num) (by norm_num)
  linarith

private lemma robin_rhs_gt_25200 {m : ℕ} (hm : 25200 ≤ m) :
    (412 : ℝ) / 100 < exp eulerMascheroniConstant * log (log m) := by
  have hm1 : (25200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_pos : 0 < log 25200 := log_pos (by norm_num)
  have hll : log (log 25200) ≤ log (log m) :=
    log_le_log hlog_pos (log_le_log (by norm_num) hm1)
  have hll' : (463 : ℝ) / 200 < log (log m) := log_log_25200_gt.trans_le hll
  have hmul := mul_lt_mul'' exp_gamma_gt_17808 hll' (by norm_num) (by norm_num)
  linarith

/- Part 2: Divisor sum bound and 4-prime ratio monotonicity -/

private lemma sigma_lt_mul_prime_prod {m : ℕ} (hm : m ≠ 0) :
    (σ 1 m : ℝ) ≤ (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hs : σ 1 m = ∏ p ∈ m.primeFactors, (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm]
  have hsR : (σ 1 m : ℝ) =
      ∏ p ∈ m.primeFactors, (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := by
    rw [hs]; push_cast; rfl
  have hm_eq : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    have hnat : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
    exact_mod_cast hnat
  rw [hsR, ← hm_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hgeom : (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (m.factorization p + 1) - 1 := geom_sum_mul (p : ℝ) (m.factorization p + 1)
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← mul_div_assoc, le_div_iff₀ hpos, hgeom, pow_succ]
  linarith

private lemma prime_ratio_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/- Part 3: Pure-`Nat` finite checker for the 14 exceptional prime quadruples -/

private def geomSum (p e : ℕ) : ℕ :=
  match e with
  | 0 => 1
  | e' + 1 => geomSum p e' * p + 1

private lemma geomSum_eq_sum (p e : ℕ) :
    geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih =>
    rw [geomSum, ih]
    have hmul : (∑ i ∈ Finset.range (e + 1), p ^ i) * p =
        ∑ i ∈ Finset.range (e + 1), p ^ (i + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]
    rw [hmul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1), pow_zero]

private def checkBand (m s : ℕ) : Bool :=
  if m ≤ 5040 then true
  else if m < 10080 then decide (s * 1000 < 3815 * m)
  else if m < 25200 then decide (s * 100 < 395 * m)
  else decide (s * 100 < 412 * m)

private def checkLoop4 (p4 m3 s3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pw4, g4 =>
    let m := m3 * pw4
    if m < 131072 then
      checkBand m (s3 * g4) && checkLoop4 p4 m3 s3 fuel (pw4 * p4) (g4 * p4 + 1)
    else true

private def checkLoop3 (p3 p4 m2 s2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pw3, g3 =>
    let m3 := m2 * pw3
    if m3 * p4 < 131072 then
      checkLoop4 p4 m3 (s2 * g3) 8 p4 (p4 + 1) &&
      checkLoop3 p3 p4 m2 s2 fuel (pw3 * p3) (g3 * p3 + 1)
    else true

private def checkLoop2 (p2 p3 p4 m1 s1 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pw2, g2 =>
    let m2 := m1 * pw2
    if m2 * p3 * p4 < 131072 then
      checkLoop3 p3 p4 m2 (s1 * g2) 10 p3 (p3 + 1) &&
      checkLoop2 p2 p3 p4 m1 s1 fuel (pw2 * p2) (g2 * p2 + 1)
    else true

private def checkLoop1 (p1 p2 p3 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pw1, g1 =>
    if pw1 * p2 * p3 * p4 < 131072 then
      checkLoop2 p2 p3 p4 pw1 g1 14 p2 (p2 + 1) &&
      checkLoop1 p1 p2 p3 p4 fuel (pw1 * p1) (g1 * p1 + 1)
    else true

private def checkQuad (p1 p2 p3 p4 : ℕ) : Bool :=
  checkLoop1 p1 p2 p3 p4 18 p1 (p1 + 1)

private lemma checkLoop4_sound {p4 m3 s3 fuel pw4 g4 : ℕ}
    (hp4 : 1 ≤ p4)
    (h : checkLoop4 p4 m3 s3 fuel pw4 g4 = true)
    (k : ℕ) (hk : k < fuel)
    (hpw : pw4 = p4 ^ 1) (hg : g4 = geomSum p4 1)
    (hm : m3 * p4 ^ (k + 1) < 131072) :
    checkBand (m3 * p4 ^ (k + 1)) (s3 * geomSum p4 (k + 1)) = true := by
  suffices gen : ∀ (d : ℕ) (fuel pw4 g4 : ℕ),
      checkLoop4 p4 m3 s3 fuel pw4 g4 = true →
      ∀ (k : ℕ), k < fuel → pw4 = p4 ^ d → g4 = geomSum p4 d →
      m3 * p4 ^ (d + k) < 131072 →
      checkBand (m3 * p4 ^ (d + k)) (s3 * geomSum p4 (d + k)) = true by
    simpa [Nat.add_comm] using gen 1 fuel pw4 g4 h k hk hpw hg (by simpa [Nat.add_comm] using hm)
  intro d fuel pw4 g4 hloop k
  induction k generalizing d fuel pw4 g4 with
  | zero =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [checkLoop4, hpw, hg, Nat.add_zero] at hloop hm' ⊢
      rw [if_pos hm'] at hloop
      exact ((Bool.and_eq_true _ _).mp hloop).1
  | succ k ih =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm_curr : m3 * p4 ^ d < 131072 := by
        have hle : p4 ^ d ≤ p4 ^ (d + (k + 1)) := Nat.pow_le_pow_right hp4 (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left m3 hle) hm'
      simp only [checkLoop4, hpw, hg] at hloop
      rw [if_pos hm_curr] at hloop
      have hnext := ((Bool.and_eq_true _ _).mp hloop).2
      have hres := ih (d + 1) f (p4 ^ d * p4) (geomSum p4 d * p4 + 1) hnext (by omega)
        (by rw [pow_succ]) rfl (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hm')
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hres

private lemma checkLoop3_sound {p3 p4 m2 s2 : ℕ}
    (hp3 : 1 ≤ p3) (hp4 : 1 ≤ p4)
    (h : checkLoop3 p3 p4 m2 s2 10 p3 (p3 + 1) = true)
    {c d : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ 10) (hd1 : 1 ≤ d) (hd : d ≤ 8)
    (hm : m2 * p3 ^ c * p4 ^ d < 131072) :
    checkBand (m2 * p3 ^ c * p4 ^ d) (s2 * geomSum p3 c * geomSum p4 d) = true := by
  suffices gen : ∀ (c0 fuel pw3 g3 : ℕ),
      checkLoop3 p3 p4 m2 s2 fuel pw3 g3 = true →
      ∀ (k : ℕ), k < fuel → pw3 = p3 ^ c0 → g3 = geomSum p3 c0 →
      m2 * p3 ^ (c0 + k) * p4 ^ d < 131072 →
      checkBand (m2 * p3 ^ (c0 + k) * p4 ^ d) (s2 * geomSum p3 (c0 + k) * geomSum p4 d) = true by
    have hres := gen 1 10 p3 (p3 + 1) h (c - 1) (by omega) (by simp) (by simp [geomSum])
      (by rwa [show 1 + (c - 1) = c by omega])
    rwa [show 1 + (c - 1) = c by omega] at hres
  intro c0 fuel pw3 g3 hloop k
  induction k generalizing c0 fuel pw3 g3 with
  | zero =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm3 : m2 * p3 ^ c0 * p4 < 131072 := by
        have hle : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right hp4 hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) (by simpa using hm')
      simp only [checkLoop3, hpw, hg] at hloop
      rw [if_pos hm3] at hloop
      have h4 := ((Bool.and_eq_true _ _).mp hloop).1
      have hres := checkLoop4_sound hp4 h4 (d - 1) (by omega) (by simp) (by simp [geomSum])
        (by simpa [show d - 1 + 1 = d by omega] using hm')
      simpa [show d - 1 + 1 = d by omega] using hres
  | succ k ih =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm3 : m2 * p3 ^ c0 * p4 < 131072 := by
        have h1 : p3 ^ c0 ≤ p3 ^ (c0 + (k + 1)) := Nat.pow_le_pow_right hp3 (by omega)
        have h2 : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right hp4 hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left m2 h1) h2) hm'
      simp only [checkLoop3, hpw, hg] at hloop
      rw [if_pos hm3] at hloop
      have hnext := ((Bool.and_eq_true _ _).mp hloop).2
      have hres := ih (c0 + 1) f (p3 ^ c0 * p3) (geomSum p3 c0 * p3 + 1) hnext (by omega)
        (by rw [pow_succ]) rfl (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hm')
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hres

private lemma checkLoop2_sound {p2 p3 p4 m1 s1 : ℕ}
    (hp2 : 1 ≤ p2) (hp3 : 1 ≤ p3) (hp4 : 1 ≤ p4)
    (h : checkLoop2 p2 p3 p4 m1 s1 14 p2 (p2 + 1) = true)
    {b c d : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ 14) (hc1 : 1 ≤ c) (hc : c ≤ 10) (hd1 : 1 ≤ d) (hd : d ≤ 8)
    (hm : m1 * p2 ^ b * p3 ^ c * p4 ^ d < 131072) :
    checkBand (m1 * p2 ^ b * p3 ^ c * p4 ^ d) (s1 * geomSum p2 b * geomSum p3 c * geomSum p4 d) = true := by
  suffices gen : ∀ (b0 fuel pw2 g2 : ℕ),
      checkLoop2 p2 p3 p4 m1 s1 fuel pw2 g2 = true →
      ∀ (k : ℕ), k < fuel → pw2 = p2 ^ b0 → g2 = geomSum p2 b0 →
      m1 * p2 ^ (b0 + k) * p3 ^ c * p4 ^ d < 131072 →
      checkBand (m1 * p2 ^ (b0 + k) * p3 ^ c * p4 ^ d)
        (s1 * geomSum p2 (b0 + k) * geomSum p3 c * geomSum p4 d) = true by
    have hres := gen 1 14 p2 (p2 + 1) h (b - 1) (by omega) (by simp) (by simp [geomSum])
      (by rwa [show 1 + (b - 1) = b by omega])
    rwa [show 1 + (b - 1) = b by omega] at hres
  intro b0 fuel pw2 g2 hloop k
  induction k generalizing b0 fuel pw2 g2 with
  | zero =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm2 : m1 * p2 ^ b0 * p3 * p4 < 131072 := by
        have h3 : p3 ≤ p3 ^ c := le_trans (by simp) (Nat.pow_le_pow_right hp3 hc1)
        have h4 : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right hp4 hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) (by simpa using hm')
      simp only [checkLoop2, hpw, hg] at hloop
      rw [if_pos hm2] at hloop
      have h3 := ((Bool.and_eq_true _ _).mp hloop).1
      exact checkLoop3_sound hp3 hp4 h3 hc1 hc hd1 hd (by simpa using hm')
  | succ k ih =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm2 : m1 * p2 ^ b0 * p3 * p4 < 131072 := by
        have h2 : p2 ^ b0 ≤ p2 ^ (b0 + (k + 1)) := Nat.pow_le_pow_right hp2 (by omega)
        have h3 : p3 ≤ p3 ^ c := le_trans (by simp) (Nat.pow_le_pow_right hp3 hc1)
        have h4 : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right hp4 hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 h2) h3) h4) hm'
      simp only [checkLoop2, hpw, hg] at hloop
      rw [if_pos hm2] at hloop
      have hnext := ((Bool.and_eq_true _ _).mp hloop).2
      have hres := ih (b0 + 1) f (p2 ^ b0 * p2) (geomSum p2 b0 * p2 + 1) hnext (by omega)
        (by rw [pow_succ]) rfl (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hm')
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hres

private lemma checkQuad_sound {p1 p2 p3 p4 : ℕ}
    (hp1 : 2 ≤ p1) (hp2 : 3 ≤ p2) (hp3 : 5 ≤ p3) (hp4 : 7 ≤ p4)
    (h : checkQuad p1 p2 p3 p4 = true)
    {a b c d : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (hm : p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d < 131072) :
    checkBand (p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d)
      (geomSum p1 a * geomSum p2 b * geomSum p3 c * geomSum p4 d) = true := by
  have h1p : 1 ≤ p1 ^ a := Nat.one_le_pow _ _ (by omega)
  have h2p : 1 ≤ p2 ^ b := Nat.one_le_pow _ _ (by omega)
  have h3p : 1 ≤ p3 ^ c := Nat.one_le_pow _ _ (by omega)
  have h4p : 1 ≤ p4 ^ d := Nat.one_le_pow _ _ (by omega)
  have ha : a ≤ 18 := by
    by_contra! hgt
    have h1 : 2 ^ 18 ≤ p1 ^ a := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp1 a)
    have hrest : 1 ≤ p2 ^ b * (p3 ^ c * p4 ^ d) := Nat.mul_pos h2p (Nat.mul_pos h3p h4p)
    have : p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d = p1 ^ a * (p2 ^ b * (p3 ^ c * p4 ^ d)) := by ring
    nlinarith [show (2 : ℕ) ^ 18 = 262144 by decide]
  have hb : b ≤ 14 := by
    by_contra! hgt
    have h1 : 3 ^ 14 ≤ p2 ^ b := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp2 b)
    have hrest : 1 ≤ p1 ^ a * (p3 ^ c * p4 ^ d) := Nat.mul_pos h1p (Nat.mul_pos h3p h4p)
    have : p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d = p2 ^ b * (p1 ^ a * (p3 ^ c * p4 ^ d)) := by ring
    nlinarith [show (3 : ℕ) ^ 14 = 4782969 by decide]
  have hc : c ≤ 10 := by
    by_contra! hgt
    have h1 : 5 ^ 10 ≤ p3 ^ c := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp3 c)
    have hrest : 1 ≤ p1 ^ a * (p2 ^ b * p4 ^ d) := Nat.mul_pos h1p (Nat.mul_pos h2p h4p)
    have : p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d = p3 ^ c * (p1 ^ a * (p2 ^ b * p4 ^ d)) := by ring
    nlinarith [show (5 : ℕ) ^ 10 = 9765625 by decide]
  have hd : d ≤ 8 := by
    by_contra! hgt
    have h1 : 7 ^ 8 ≤ p4 ^ d := le_trans (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_left hp4 d)
    have hrest : 1 ≤ p1 ^ a * (p2 ^ b * p3 ^ c) := Nat.mul_pos h1p (Nat.mul_pos h2p h3p)
    have : p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d = p4 ^ d * (p1 ^ a * (p2 ^ b * p3 ^ c)) := by ring
    nlinarith [show (7 : ℕ) ^ 8 = 5764801 by decide]
  suffices gen : ∀ (a0 fuel pw1 g1 : ℕ),
      checkLoop1 p1 p2 p3 p4 fuel pw1 g1 = true →
      ∀ (k : ℕ), k < fuel → pw1 = p1 ^ a0 → g1 = geomSum p1 a0 →
      p1 ^ (a0 + k) * p2 ^ b * p3 ^ c * p4 ^ d < 131072 →
      checkBand (p1 ^ (a0 + k) * p2 ^ b * p3 ^ c * p4 ^ d)
        (geomSum p1 (a0 + k) * geomSum p2 b * geomSum p3 c * geomSum p4 d) = true by
    have hres := gen 1 18 p1 (p1 + 1) h (a - 1) (by omega) (by simp) (by simp [geomSum])
      (by rwa [show 1 + (a - 1) = a by omega])
    rwa [show 1 + (a - 1) = a by omega] at hres
  intro a0 fuel pw1 g1 hloop k
  induction k generalizing a0 fuel pw1 g1 with
  | zero =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm1 : p1 ^ a0 * p2 * p3 * p4 < 131072 := by
        have h2 : p2 ≤ p2 ^ b := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hb1)
        have h3 : p3 ≤ p3 ^ c := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hc1)
        have h4 : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4)
          (by simpa using hm')
      simp only [checkLoop1, hpw, hg] at hloop
      rw [if_pos hm1] at hloop
      have h2 := ((Bool.and_eq_true _ _).mp hloop).1
      exact checkLoop2_sound (by omega) (by omega) (by omega) h2 hb1 hb hc1 hc hd1 hd (by simpa using hm')
  | succ k ih =>
    intro hlt hpw hg hm'
    cases fuel with
    | zero => omega
    | succ f =>
      have hm1 : p1 ^ a0 * p2 * p3 * p4 < 131072 := by
        have h1 : p1 ^ a0 ≤ p1 ^ (a0 + (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : p2 ≤ p2 ^ b := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hb1)
        have h3 : p3 ≤ p3 ^ c := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hc1)
        have h4 : p4 ≤ p4 ^ d := le_trans (by simp) (Nat.pow_le_pow_right (by omega) hd1)
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) hm'
      simp only [checkLoop1, hpw, hg] at hloop
      rw [if_pos hm1] at hloop
      have hnext := ((Bool.and_eq_true _ _).mp hloop).2
      have hres := ih (a0 + 1) f (p1 ^ a0 * p1) (geomSum p1 a0 * p1 + 1) hnext (by omega)
        (by rw [pow_succ]) rfl (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hm')
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hres

private lemma checkBand_implies_robin {m : ℕ} (hm : 5040 < m)
    (hb : checkBand m (σ 1 m) = true) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * (m : ℝ) * log (log (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  simp only [checkBand, show ¬ m ≤ 5040 by omega, ↓reduceIte] at hb
  by_cases h1 : m < 10080
  · simp only [h1, ↓reduceIte, decide_eq_true_eq] at hb
    have hR : (σ 1 m : ℝ) < (3815 : ℝ) / 1000 * (m : ℝ) := by
      have : (σ 1 m : ℝ) * 1000 < 3815 * (m : ℝ) := by exact_mod_cast hb
      linarith
    have hrhs := robin_rhs_gt_5041 hm
    calc (σ 1 m : ℝ) < (3815 : ℝ) / 1000 * (m : ℝ) := hR
      _ < exp eulerMascheroniConstant * log (log m) * (m : ℝ) :=
          mul_lt_mul_of_pos_right hrhs hm_pos
      _ = exp eulerMascheroniConstant * (m : ℝ) * log (log m) := by ring
  · simp only [h1, ↓reduceIte] at hb
    by_cases h2 : m < 25200
    · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hb
      have hR : (σ 1 m : ℝ) < (395 : ℝ) / 100 * (m : ℝ) := by
        have : (σ 1 m : ℝ) * 100 < 395 * (m : ℝ) := by exact_mod_cast hb
        linarith
      have hrhs := robin_rhs_gt_10080 (m := m) (by omega)
      calc (σ 1 m : ℝ) < (395 : ℝ) / 100 * (m : ℝ) := hR
        _ < exp eulerMascheroniConstant * log (log m) * (m : ℝ) :=
            mul_lt_mul_of_pos_right hrhs hm_pos
        _ = exp eulerMascheroniConstant * (m : ℝ) * log (log m) := by ring
    · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hb
      have hR : (σ 1 m : ℝ) < (412 : ℝ) / 100 * (m : ℝ) := by
        have : (σ 1 m : ℝ) * 100 < 412 * (m : ℝ) := by exact_mod_cast hb
        linarith
      have hrhs := robin_rhs_gt_25200 (m := m) (by omega)
      calc (σ 1 m : ℝ) < (412 : ℝ) / 100 * (m : ℝ) := hR
        _ < exp eulerMascheroniConstant * log (log m) * (m : ℝ) :=
            mul_lt_mul_of_pos_right hrhs hm_pos
        _ = exp eulerMascheroniConstant * (m : ℝ) * log (log m) := by ring

private lemma small_primes_check :
    ∀ p : Fin 59, p.val.Prime → 5 < p.val → checkQuad 2 3 5 p.val = true := by
  decide

private lemma quad_23711_ok : checkQuad 2 3 7 11 = true := by
  decide

private lemma robin_of_quad {m p1 p2 p3 p4 : ℕ}
    (hm_lo : 5040 < m) (hm_hi : m < 131072)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp1 : 2 ≤ p1) (hp2 : 3 ≤ p2) (hp3 : 5 ≤ p3) (hp4 : 7 ≤ p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hchk : checkQuad p1 p2 p3 p4 = true) :
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * (m : ℝ) * log (log (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  let a := m.factorization p1
  let b := m.factorization p2
  let c := m.factorization p3
  let d := m.factorization p4
  have hmem1 : p1 ∈ m.primeFactors := by rw [hpf]; simp
  have hmem2 : p2 ∈ m.primeFactors := by rw [hpf]; simp
  have hmem3 : p3 ∈ m.primeFactors := by rw [hpf]; simp
  have hmem4 : p4 ∈ m.primeFactors := by rw [hpf]; simp
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hm_eq : m = p1 ^ a * p2 ^ b * p3 ^ c * p4 ^ d := by
    have hnat : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm0
    rw [← hnat, hpf]
    simp only [Finset.prod_insert (show p1 ∉ ({p2, p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p2 ∉ ({p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p3 ∉ ({p4} : Finset ℕ) by simp; omega),
      Finset.prod_singleton]
    dsimp [a, b, c, d]
    ring
  have hs_eq : σ 1 m = geomSum p1 a * geomSum p2 b * geomSum p3 c * geomSum p4 d := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm0, hpf]
    simp only [Finset.prod_insert (show p1 ∉ ({p2, p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p2 ∉ ({p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p3 ∉ ({p4} : Finset ℕ) by simp; omega),
      Finset.prod_singleton, ← geomSum_eq_sum]
    dsimp [a, b, c, d]
    ring
  have hb_ok := checkQuad_sound hp1 hp2 hp3 hp4 hchk ha1 hb1 hc1 hd1 (hm_eq ▸ hm_hi)
  rw [← hm_eq, ← hs_eq] at hb_ok
  exact checkBand_implies_robin hm_lo hb_ok

end OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1.H1 := by
  intro m hm_lo hm_hi hcard
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let e := m.primeFactors.orderEmbOfFin hcard
  let p1 := e 0
  let p2 := e 1
  let p3 := e 2
  let p4 := e 3
  have h12 : p1 < p2 := e.strictMono (by decide)
  have h23 : p2 < p3 := e.strictMono (by decide)
  have h34 : p3 < p4 := e.strictMono (by decide)
  have hpf : m.primeFactors = {p1, p2, p3, p4} := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      obtain ⟨i, hi⟩ := hmem
      fin_cases i <;> simp [p1, p2, p3, p4, ← hi]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.orderEmbOfFin_mem _ hcard _
  have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hprod_eq : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ((p1 : ℝ) / ((p1 : ℝ) - 1)) * ((p2 : ℝ) / ((p2 : ℝ) - 1)) *
      ((p3 : ℝ) / ((p3 : ℝ) - 1)) * ((p4 : ℝ) / ((p4 : ℝ) - 1)) := by
    rw [hpf]
    simp only [Finset.prod_insert (show p1 ∉ ({p2, p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p2 ∉ ({p3, p4} : Finset ℕ) by simp; omega),
      Finset.prod_insert (show p3 ∉ ({p4} : Finset ℕ) by simp; omega),
      Finset.prod_singleton]
    ring
  have finish_small :
      ((p1 : ℝ) / ((p1 : ℝ) - 1)) * ((p2 : ℝ) / ((p2 : ℝ) - 1)) *
      ((p3 : ℝ) / ((p3 : ℝ) - 1)) * ((p4 : ℝ) / ((p4 : ℝ) - 1)) ≤ (3815 : ℝ) / 1000 →
      (σ 1 m : ℝ) < exp eulerMascheroniConstant * (m : ℝ) * log (log (m : ℝ)) := by
    intro hle
    have hsig := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.sigma_lt_mul_prime_prod hm0
    rw [hprod_eq] at hsig
    have hrhs := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.robin_rhs_gt_5041 hm_lo
    calc (σ 1 m : ℝ) ≤ (m : ℝ) * ((3815 : ℝ) / 1000) :=
          hsig.trans (mul_le_mul_of_nonneg_left hle hm_pos.le)
      _ < (m : ℝ) * (exp eulerMascheroniConstant * log (log (m : ℝ))) :=
          mul_lt_mul_of_pos_left hrhs hm_pos
      _ = exp eulerMascheroniConstant * (m : ℝ) * log (log (m : ℝ)) := by ring
  have h_pos_r : ∀ {p : ℕ}, p.Prime → (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := fun {p} hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have h1_ge2 : 2 ≤ p1 := hp1.two_le
  by_cases h1 : 3 ≤ p1
  · have h2 : 5 ≤ p2 := by
      by_contra! hlt
      have : p2 = 4 := by omega
      exact absurd (this ▸ hp2) (by decide)
    have h3 : 7 ≤ p3 := by
      by_contra! hlt
      have : p3 = 6 := by omega
      exact absurd (this ▸ hp3) (by decide)
    have h4 : 11 ≤ p4 := by
      by_contra! hlt
      interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
    apply finish_small
    have r1 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h1
    have r2 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h2
    have r3 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h3
    have r4 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h4
    have hm12 := mul_le_mul r1 r2 (h_pos_r hp2) (by norm_num)
    have hm123 := mul_le_mul hm12 r3 (h_pos_r hp3) (by norm_num)
    have hm1234 := mul_le_mul hm123 r4 (h_pos_r hp4) (by norm_num)
    linarith
  · have hp1_eq : p1 = 2 := by omega
    by_cases h2 : 5 ≤ p2
    · have h3 : 7 ≤ p3 := by
        by_contra! hlt
        have : p3 = 6 := by omega
        exact absurd (this ▸ hp3) (by decide)
      have h4 : 11 ≤ p4 := by
        by_contra! hlt
        interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
      apply finish_small
      rw [hp1_eq]
      have r2 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h2
      have r3 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h3
      have r4 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h4
      have hm23 := mul_le_mul r2 r3 (h_pos_r hp3) (by norm_num)
      have hm234 := mul_le_mul hm23 r4 (h_pos_r hp4) (by norm_num)
      have : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) = 2 := by norm_num
      rw [this]
      nlinarith
    · have hp2_eq : p2 = 3 := by
        by_contra hne
        have : p2 = 4 := by omega
        exact absurd (this ▸ hp2) (by decide)
      by_cases h3 : 11 ≤ p3
      · have h4 : 13 ≤ p4 := by
          by_contra! hlt
          have : p4 = 12 := by omega
          exact absurd (this ▸ hp4) (by decide)
        apply finish_small
        rw [hp1_eq, hp2_eq]
        have r3 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h3
        have r4 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h4
        have hm34 := mul_le_mul r3 r4 (h_pos_r hp4) (by norm_num)
        have : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) * (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) = 3 := by norm_num
        rw [this]
        nlinarith
      · have hp3_cases : p3 = 5 ∨ p3 = 7 := by
          by_contra hne
          push Not at hne
          interval_cases p3 <;> first | omega | exact absurd hp3 (by decide)
        rcases hp3_cases with hp3_eq | hp3_eq
        · by_cases h4 : 59 ≤ p4
          · apply finish_small
            rw [hp1_eq, hp2_eq, hp3_eq]
            have r4 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h4
            have : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) * (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) *
                (((5 : ℕ) : ℝ) / ((5 : ℕ) - 1)) = 15 / 4 := by norm_num
            rw [this]
            nlinarith
          · have hp4_ge7 : 7 ≤ p4 := by
              by_contra! hlt
              have : p4 = 6 := by omega
              exact absurd (this ▸ hp4) (by decide)
            have hchk : OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.checkQuad 2 3 5 p4 = true :=
              OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.small_primes_check ⟨p4, by omega⟩ hp4
                (show 5 < p4 by omega)
            rw [hp1_eq, hp2_eq, hp3_eq] at hpf
            exact OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.robin_of_quad hm_lo hm_hi
              (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hp4_ge7 hpf hchk
        · by_cases h4 : 13 ≤ p4
          · apply finish_small
            rw [hp1_eq, hp2_eq, hp3_eq]
            have r4 := OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.prime_ratio_antitone (by decide) h4
            have : ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) * (((3 : ℕ) : ℝ) / ((3 : ℕ) - 1)) *
                (((7 : ℕ) : ℝ) / ((7 : ℕ) - 1)) = 7 / 2 := by norm_num
            rw [this]
            nlinarith
          · have hp4_eq : p4 = 11 := by
              by_contra hne
              interval_cases p4 <;> first | omega | exact absurd hp4 (by decide)
            rw [hp1_eq, hp2_eq, hp3_eq, hp4_eq] at hpf
            exact OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.robin_of_quad hm_lo hm_hi
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpf
              OMA.P_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H1.quad_23711_ok
