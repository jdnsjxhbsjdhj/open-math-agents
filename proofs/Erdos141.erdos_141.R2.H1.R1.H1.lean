import OMAReductions.R_Erdos141_erdos_141_R2_H1_R1

/-!
A lower bound for the sieve product. We bound the sum of prime reciprocals by
comparing it to the logarithm of zeta at 1 + 1/log z. The cost of this shift
is controlled by the prime factorization of z!.
-/

open Finset Filter ArithmeticFunction
open scoped Topology

/-- Each prime below z occurs at least z/(2p) times in z!. -/
private lemma weighted_primes (z : ℕ) (hz : 1 < z) :
    ∑ p ∈ (range z).filter Nat.Prime, Real.log p / (p : ℝ) ≤ 2 * Real.log z := by
  have hz0 : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hsub : (range z).filter Nat.Prime ⊆ z.factorial.factorization.support := by
    rw [Nat.support_factorization]
    intro p hp
    obtain ⟨hpz, hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_factorial hprime.pos
      (mem_range.mp hpz).le, Nat.factorial_ne_zero _⟩
  apply le_of_mul_le_mul_left _ hz0
  calc
    _ = ∑ p ∈ (range z).filter Nat.Prime, (z : ℝ) * (Real.log p / (p : ℝ)) :=
      mul_sum _ _ _
    _ ≤ ∑ p ∈ (range z).filter Nat.Prime,
        2 * ((z.factorial.factorization p : ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p hp
      have hprime := (mem_filter.mp hp).2
      have hpos : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hd : z / p ≤ z.factorial.factorization p := by
        rw [Nat.factorization_factorial hprime (show Nat.log p z < Nat.log p z + 2 by omega)]
        simpa using (single_le_sum (f := fun i => z / p ^ i) (fun i _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p z + 2) by simp))
      have h1 := hprime.dvd_iff_one_le_factorization (Nat.factorial_ne_zero z) |>.mp
        (Nat.mem_primeFactors.mp (by rw [← Nat.support_factorization]; exact hsub hp)).2.1
      have hmul : z ≤ p * (2 * z.factorial.factorization p) :=
        (Nat.lt_mul_div_succ z hprime.pos).le.trans (Nat.mul_le_mul_left _ (by omega))
      have hr : (z : ℝ) / p ≤ 2 * z.factorial.factorization p := by
        rw [div_le_iff₀ hpos, mul_comm]
        exact_mod_cast hmul
      rw [← mul_div_assoc, mul_div_right_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (Real.log_natCast_nonneg _)
    _ ≤ 2 * Real.log z.factorial := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, mul_sum]
      exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ 2 * Real.log ((z : ℝ) ^ z) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.factorial_le_pow z
    _ = _ := by rw [Real.log_pow]; ring

/-- The prime terms are a subsum of the nonnegative series for log zeta. -/
private lemma prime_zeta_bound (z : ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ p ∈ (range z).filter Nat.Prime, 1 / (p : ℝ) ^ s ≤
      Real.log (riemannZeta (s : ℂ)).re := by
  let f := fun n : ℕ => vonMangoldt n / ((n : ℝ) ^ s * Real.log n)
  have hnn (n : ℕ) : 0 ≤ f n :=
    div_nonneg vonMangoldt_nonneg (by positivity)
  have hsum : Summable f := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le hnn ?_
    intro n
    unfold f
    by_cases hn : 1 < n
    · have hl := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
      rw [div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right ((div_le_one hl).mpr vonMangoldt_le_log) (by positivity)
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp 
      positivity
  rw [log_riemannZeta_eq hs]
  refine le_trans (b := ∑ p ∈ (range z).filter Nat.Prime, f p) ?_
    (hsum.sum_le_tsum _ (fun p _ => hnn p))
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hl := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hprime.one_lt)
  unfold f
  rw [vonMangoldt_apply_prime hprime, div_mul_eq_div_div_swap, div_self hl.ne']

/-- The residue at one gives a uniform bound along our sequence of exponents. -/
private lemma zeta_near_one :
    ∀ᶠ z : ℕ in atTop,
      (riemannZeta ((1 + (Real.log z)⁻¹ : ℝ) : ℂ)).re ≤ Real.log (↑(z^3 : ℕ) : ℝ) := by
  let s := fun z : ℕ => 1 + (Real.log z)⁻¹
  have hs : Tendsto s atTop (𝓝 1) := by
    have h : Tendsto (fun z : ℕ => (Real.log z)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [s] using h.const_add 1
  have hc : Tendsto (fun z => (s z : ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hs
    · filter_upwards [eventually_gt_atTop 1] with z hz
      have hl := Real.log_pos (show 1 < (z : ℝ) by exact_mod_cast hz)
      have hne : s z ≠ 1 := ne_of_gt (by unfold s; simp [hl])
      simpa using hne
  have ht := (Complex.continuous_re.tendsto 1).comp (riemannZeta_residue_one.comp hc)
  filter_upwards [eventually_gt_atTop 1, ht.eventually (gt_mem_nhds
    (show (1 : ℂ).re < 3 by norm_num))] with z hz h
  have hl := Real.log_pos (show 1 < (z : ℝ) by exact_mod_cast hz)
  change (((s z : ℂ) - 1) * riemannZeta (s z)).re < 3 at h
  rw [show (s z : ℂ) - 1 = ((Real.log z)⁻¹ : ℝ) by simp [s],
    Complex.re_ofReal_mul, inv_mul_lt_iff₀ hl] at h
  rw [Nat.cast_pow, Real.log_pow, mul_comm]
  rw [Nat.cast_ofNat]
  exact h.le

/-- Shifting the exponent above one costs at most two in the prime sum. -/
private lemma prime_reciprocals (z : ℕ) (hz : 1 < z)
    (hζ : (riemannZeta ((1 + (Real.log z)⁻¹ : ℝ) : ℂ)).re ≤ Real.log (↑(z^3 : ℕ) : ℝ)) :
    ∑ p ∈ (range z).filter Nat.Prime, 1 / (p : ℝ) ≤
      Real.log (Real.log (↑(z^3 : ℕ) : ℝ)) + 2 := by
  have hl := Real.log_pos (show 1 < (z : ℝ) by exact_mod_cast hz)
  let t := (Real.log z)⁻¹
  have ht : 0 < t := inv_pos.mpr hl
  have hs : 1 < 1 + t := lt_add_of_pos_right _ ht
  calc
    _ ≤ ∑ p ∈ (range z).filter Nat.Prime,
        (1 / (p : ℝ) ^ (1 + t) + t * (Real.log p / p)) := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      rw [Real.rpow_add hp0, Real.rpow_one, div_mul_eq_div_div_swap, one_div ((p : ℝ) ^ t),
        ← Real.rpow_neg hp0.le, Real.rpow_def_of_pos hp0, ← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ hp0.le
      linarith only [Real.add_one_le_exp (Real.log p * -t)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add
      · exact (prime_zeta_bound z hs).trans (Real.log_le_log
          (riemannZeta_re_pos_of_one_lt hs) hζ)
      · refine (mul_le_mul_of_nonneg_left (weighted_primes z hz) ht.le).trans ?_
        unfold t
        rw [mul_left_comm, inv_mul_cancel₀ hl.ne', mul_one]

/-- For a forbidden residue count a with a ≤ k and a + 1 ≤ p, the quadratic
error in the logarithm is bounded uniformly, even at the small primes. -/
private lemma local_log_bound (a k p : ℝ) (ha : 0 ≤ a) (hak : a ≤ k) (hap : a + 1 ≤ p) :
    0 < 1 - a / p ∧
    -(k * (1 / p)) - (k^2 * (k + 1)) * (1 / p^2) ≤ Real.log (1 - a / p) := by
  have hp : 0 < p := by linarith
  have hpos : 0 < 1 - a / p := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hinv : (1 - a / p)⁻¹ ≤ k + 1 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    field_simp
    nlinarith [mul_nonneg ha (show 0 ≤ p - a - 1 by linarith),
      mul_nonneg (sub_nonneg.mpr hak) (show 0 ≤ p - a by linarith)]
  refine ⟨hpos, ?_⟩
  calc
    _ ≤ -(a / p) - (a / p)^2 * (1 - a / p)⁻¹ := by
      rw [div_pow, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, mul_div_right_comm]
      apply sub_le_sub
      · simpa [div_eq_mul_inv] using (div_le_div_of_nonneg_right hak hp.le)
      · exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hak 2)
          (sq_nonneg p)) hinv (inv_nonneg.mpr hpos.le) (by positivity)
    _ = 1 - (1 - a / p)⁻¹ := by
      generalize a / p = x at hpos ⊢
      field_simp
      ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hpos

/-- The quadratic errors sum to a constant independent of the cutoff. -/
theorem OMA.solution : OMA.R_Erdos141_erdos_141_R2_H1_R1.H1 := by
  intro k hk
  let C := (k : ℝ)^2 * (k + 1)
  let B := ∑' n : ℕ, 1 / (n : ℝ)^2
  refine ⟨Real.exp (-(k * 2 : ℝ) - C * B), Real.exp_pos _, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 1, zeta_near_one] with z hz hζ
  let S := (range z).filter Nat.Prime
  let F := fun p : ℕ => 1 - (↑(if p ≤ k then 1 else k) : ℝ) / p
  have hlocal (p : ℕ) (hp : p ∈ S) :
      0 < F p ∧ -((k : ℝ) * (1 / p)) - C * (1 / (p : ℝ)^2) ≤ Real.log (F p) := by
    have hp2 := (mem_filter.mp hp).2.two_le
    apply local_log_bound _ _ _ (Nat.cast_nonneg _)
    · exact_mod_cast (show (if p ≤ k then 1 else k) ≤ k by split <;> omega)
    · exact_mod_cast (show (if p ≤ k then 1 else k) + 1 ≤ p by split <;> omega)
  have hprod : 0 < ∏ p ∈ S, F p := prod_pos (fun p hp => (hlocal p hp).1)
  have hl : 0 < Real.log (↑(z^3 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast one_lt_pow₀ hz (by decide : (3 : ℕ) ≠ 0))
  have hB : ∑ p ∈ S, 1 / (p : ℝ)^2 ≤ B :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum S
      (fun _ _ => by positivity)
  apply (Real.log_le_log_iff (by positivity) hprod).mp
  rw [Real.log_div (Real.exp_pos _).ne' (pow_pos hl k).ne', Real.log_exp,
    Real.log_pow, Real.log_prod (fun p hp => (hlocal p hp).1.ne')]
  refine le_trans ?_ (sum_le_sum fun p hp => (hlocal p hp).2)
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum]
  have hC : 0 ≤ C := by unfold C; positivity
  linarith only [mul_le_mul_of_nonneg_left (prime_reciprocals z hz hζ) (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hB hC]
