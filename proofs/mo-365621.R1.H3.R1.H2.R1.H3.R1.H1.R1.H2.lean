import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @MonMothma1ABY (absolute tail estimate and decay)
-- Credit: @chikchikchak
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/proofs/Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2.lean#L27-L420 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/proofs/Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2.lean#L60-L115 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c0cfa41d60611970fae0745a00494164f989a57/proofs/Green65.green_65.variants.prime_minus_one.R1.H2.R1.H2.R1.H2.R1.H2.lean#L230-L260 (via LTS Wiki)

/-!
# The secondary Ramanujan sum tail

The divisor and Fourier estimates in Cor64 come from @chikchikchak,
#301904, in the proof of Green's Corollary 6.4 (arXiv:2206.08001).
We modify the series estimate to put the norm inside the outer sum.
This keeps the sum over common divisors visible before interchanging
the order of summation. On the secondary interval we save an extra
factor 1/φ(q) uniformly using m^(1/16) ≤ q, where m = 2n.
-/

open Real Finset
open scoped FourierTransform ArithmeticFunction.Moebius

namespace Cor64


/-- `a + 1 ≤ M 2^(a ε)` with `M = max 1 (1/(ε log 2))`. -/
lemma succ_le_two_rpow (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    (a : ℝ) + 1 ≤ max 1 (1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hx : 0 < ε * log 2 := mul_pos hε hl
  have h2 : (2 : ℝ) ^ ((a : ℝ) * ε) = exp ((a : ℝ) * (ε * log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have hexp : 1 + (a : ℝ) * (ε * log 2) ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := by
    rw [h2]; linarith [Real.add_one_le_exp ((a : ℝ) * (ε * log 2))]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  rcases le_or_gt (ε * log 2) 1 with h | h
  · have hM : max 1 (1 / (ε * log 2)) = 1 / (ε * log 2) :=
      max_eq_right (by rw [le_div_iff₀ hx]; linarith)
    rw [hM]
    calc (a : ℝ) + 1 ≤ 1 / (ε * log 2) * (1 + (a : ℝ) * (ε * log 2)) := by
          have e : 1 / (ε * log 2) * (1 + (a : ℝ) * (ε * log 2)) = 1 / (ε * log 2) + a := by
            field_simp
          have : 1 ≤ 1 / (ε * log 2) := by rw [le_div_iff₀ hx]; linarith
          linarith
      _ ≤ 1 / (ε * log 2) * (2 : ℝ) ^ ((a : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  · calc (a : ℝ) + 1 ≤ 1 + (a : ℝ) * (ε * log 2) := by nlinarith
      _ ≤ (2 : ℝ) ^ ((a : ℝ) * ε) := hexp
      _ ≤ max 1 (1 / (ε * log 2)) * (2 : ℝ) ^ ((a : ℝ) * ε) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- The divisor bound `τ(n) ≤ C_ε n^ε`. -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set M : ℝ := max 1 (1 / (ε * log 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hB
  refine ⟨M ^ B, one_le_pow₀ hM1, fun n hn => ?_⟩
  rw [Nat.card_divisors hn]
  push_cast
  -- n^ε as a product over prime factors
  have hnε : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ((n.factorization p : ℝ) * ε)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, ← Real.finsetProd_rpow]
    · refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    · intro p _; positivity
  set f : ℕ → ℝ := fun p => if p < B then M else 1 with hf
  have hpt : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      f p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set a := n.factorization p
    by_cases hpB : p < B
    · simp only [hf, hpB, if_true]
      refine (succ_le_two_rpow ε hε a).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    · simp only [hf, hpB, if_false, one_mul]
      have hBp : (2 : ℝ) ^ (1 / ε) ≤ p := by
        have := Nat.le_ceil ((2 : ℝ) ^ (1 / ε)); rw [← hB] at this
        have : (B : ℝ) ≤ p := by exact_mod_cast not_lt.mp hpB
        linarith
      have hpε : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hBp hε.le
      calc (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
            have := Nat.lt_two_pow_self (n := a)
            exact_mod_cast this
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by norm_num) hpε a
        _ = (p : ℝ) ^ ((a : ℝ) * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hprod : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := by
    rw [hnε, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hpt
  have hfprod : ∏ p ∈ n.primeFactors, f p ≤ M ^ B := by
    have hsplit : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors.filter (· < B), M := by
      rw [Finset.prod_filter]
    rw [hsplit, Finset.prod_const]
    apply pow_le_pow_right₀ hM1
    calc #(n.primeFactors.filter (· < B)) ≤ #(Finset.range B) := by
          apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter] at hp; exact Finset.mem_range.mpr hp.2
      _ = B := Finset.card_range B
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ≤
      (∏ p ∈ n.primeFactors, f p) * (n : ℝ) ^ ε := hprod
    _ ≤ M ^ B * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hfprod (by positivity)

/-- `n / φ(n) ≤ τ(n)`. -/
theorem div_totient_le_card_divisors (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) / (Nat.totient n : ℝ) ≤ #n.divisors := by
  have hφ : 0 < Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hφr : (0 : ℝ) < Nat.totient n := by exact_mod_cast hφ
  have key := Nat.totient_mul_prod_primeFactors n
  have hsub : ∀ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := fun p hp =>
    by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have keyR : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) key
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this, Finset.prod_congr rfl hsub]
  have hpos : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have h1 : (n : ℝ) / Nat.totient n = (∏ p ∈ n.primeFactors, (p : ℝ)) /
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [div_eq_div_iff hφr.ne' hpos.ne']
    linear_combination -keyR
  rw [h1, div_le_iff₀ hpos, Nat.card_divisors hn]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    positivity) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have ha : (1 : ℝ) ≤ n.factorization p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
  nlinarith



/-- `e(x) = 1` exactly at the integers. -/
lemma e_eq_one_iff (x : ℝ) : (𝐞 x : ℂ) = 1 ↔ ∃ n : ℤ, x = n := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((2 * π * x : ℝ) : ℂ) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hn]; push_cast; ring
    have h3 := Complex.ofReal_injective h2
    have h4 : (2 * π) * x = (2 * π) * (n : ℝ) := by linarith
    exact mul_left_cancel₀ hπ h4
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The sum of `e(b m / k)` over `b < k` is `k` if `k ∣ m` and `0` otherwise. -/
lemma sum_e_range (k m : ℕ) (hk : 0 < k) :
    ∑ b ∈ range k, (𝐞 ((b : ℝ) * m / k) : ℂ) = if k ∣ m then (k : ℂ) else 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set ζ : ℂ := (𝐞 ((m : ℝ) / k) : ℂ) with hζ
  have hpow : ∀ b : ℕ, (𝐞 ((b : ℝ) * m / k) : ℂ) = ζ ^ b := by
    intro b
    rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_assoc]
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨j, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ, e_eq_one_iff]
      exact ⟨j, by rw [Nat.cast_mul, mul_div_cancel_left₀ _ hk']; norm_cast⟩
    rw [hζ1]; simp
  · have hζk : ζ ^ k = 1 := by
      rw [hζ, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_div_cancel₀ _ hk',
        e_eq_one_iff]
      exact ⟨m, by norm_cast⟩
    have hζne : ζ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (e_eq_one_iff _).mp h
      apply hdvd
      have hm : (m : ℝ) = n * k := by rw [← hn]; field_simp
      have hmZ : (m : ℤ) = n * k := by exact_mod_cast hm
      have : (k : ℤ) ∣ (m : ℤ) := ⟨n, by rw [hmZ]; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq hζne, hζk, sub_self, zero_div]

/-- Coprimality as a Möbius sum over common divisors. -/
lemma coprime_indicator (a q : ℕ) :
    (if a.Coprime q then (1 : ℂ) else 0) = ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f (Nat.gcd a q))
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [h]

/-- Reindexing the multiples of `d` below `q`. -/
lemma sum_filter_dvd_range (q d : ℕ) (hd : 0 < d) (hdq : d ∣ q) (g : ℕ → ℂ) :
    ∑ a ∈ (range q).filter (d ∣ ·), g a = ∑ b ∈ range (q / d), g (d * b) := by
  symm
  refine Finset.sum_nbij' (fun b => d * b) (fun a => a / d) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
    refine ⟨?_, dvd_mul_right d b⟩
    obtain ⟨k, rfl⟩ := hdq
    rw [Nat.mul_div_cancel_left _ hd] at hb
    exact Nat.mul_lt_mul_of_pos_left hb hd
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact Nat.div_lt_div_of_lt_of_dvd hdq ha.1
  · intro b _
    simp [Nat.mul_div_cancel_left _ hd]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    exact Nat.mul_div_cancel' ha.2
  · intro b _; rfl

/-- The Ramanujan sum as a Möbius sum. -/
lemma ramanujan_eq (q m : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0) := by
  rw [Finset.sum_filter]
  have h1 : ∀ a ∈ range q, (if a.Coprime q then (𝐞 ((a : ℝ) * m / q) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd a q).divisors, (μ d : ℂ) * (𝐞 ((a : ℝ) * m / q) : ℂ) := by
    intro a _
    rw [← Finset.sum_mul, ← coprime_indicator]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (d ∣ ·))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.mul_sum, sum_filter_dvd_range q d hd0 hdq]
    have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hre : ∀ b : ℕ, (𝐞 (((d * b : ℕ) : ℝ) * m / q) : ℂ) = (𝐞 ((b : ℝ) * m / ((q / d : ℕ) : ℝ)) : ℂ) := by
      intro b
      congr 2
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [Nat.cast_div hdq hd', Nat.cast_mul]
      field_simp
    simp_rw [hre]
    rw [sum_e_range (q / d) m hqd]
  · intro a d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hd1, -⟩
      exact ⟨⟨ha, hd1.trans (Nat.gcd_dvd_left a q)⟩, hd1.trans (Nat.gcd_dvd_right a q), hq.ne'⟩
    · rintro ⟨⟨ha, hda⟩, hdq, -⟩
      exact ⟨ha, Nat.dvd_gcd hda hdq, (Nat.gcd_pos_of_pos_right a hq).ne'⟩

/-- `|c_q(m)| ≤ ∑_{e | gcd(q, m)} e`. -/
theorem norm_ramanujan_le (q m : ℕ) (hq : 0 < q) :
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) := by
  rw [ramanujan_eq q m hq]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d ∈ q.divisors, ‖(μ d : ℂ) * (if q / d ∣ m then ((q / d : ℕ) : ℂ) else 0)‖ ≤
      (if q / d ∣ m then ((q / d : ℕ) : ℝ) else 0) := by
    intro d _
    rw [norm_mul]
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    split_ifs
    · rw [Complex.norm_natCast]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hμ
    · simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Nat.sum_div_divisors q (fun e => if e ∣ m then (e : ℝ) else 0), Finset.sum_filter]


/-- Sum over multiples of `e` in `[1, Q]`, reindexed. -/
lemma sum_mult_le (Q e : ℕ) (he : 0 < e) :
    ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) ≤
      (e : ℝ) / (Nat.totient e : ℝ) * ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) := by
  have hre : ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) =
      ∑ k ∈ (Icc 1 Q).filter (fun k => e * k ≤ Q), (e : ℝ) / (Nat.totient (e * k) : ℝ) := by
    refine Finset.sum_nbij' (fun q => q / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hq
      rw [Nat.mul_div_cancel_left _ he]
      refine ⟨⟨?_, ?_⟩, h2⟩
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; simp at h1
        · exact hk
      · exact le_trans (Nat.le_mul_of_pos_left k he) h2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨Nat.mul_pos he hk.1.1, hk.2⟩, dvd_mul_right e k⟩
    · intro q hq
      simp only [Finset.mem_filter] at hq
      exact Nat.mul_div_cancel' hq.2
    · intro k _
      simp [Nat.mul_div_cancel_left _ he]
    · intro q hq
      simp only [Finset.mem_filter] at hq
      rw [Nat.mul_div_cancel' hq.2]
  rw [hre, Finset.mul_sum]
  have hsub : (Icc 1 Q).filter (fun k => e * k ≤ Q) ⊆ Icc 1 Q := Finset.filter_subset _ _
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun k _ _ => ?_)
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hφe : (0 : ℝ) < Nat.totient e := by exact_mod_cast Nat.totient_pos.mpr he
    have hφk : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hsup : (Nat.totient e : ℝ) * Nat.totient k ≤ Nat.totient (e * k) := by
      exact_mod_cast Nat.totient_super_multiplicative e k
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    rw [mul_one_div, div_div]
    exact div_le_div_of_nonneg_left he0 (mul_pos hφe hφk) hsup
  · have : (0 : ℝ) ≤ e / Nat.totient e := by positivity
    positivity

/-- Adapted from `ramanujan_series_le` in #301904, with absolute values inside. -/
theorem absolute_series_le (Q m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hS : S ⊆ Icc 1 Q)
    (v : ℕ → ℂ) (hv : ∀ q ∈ S, ‖v q‖ ≤ 1 / (Nat.totient q : ℝ)) :
    ∑ q ∈ S, ‖v q * ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) * ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) := by
  have hpos : ∀ q ∈ Icc 1 Q, 0 < q := fun q hq => (Finset.mem_Icc.mp hq).1
  -- termwise
  have h1 : ∀ q ∈ S, ‖v q * ∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖ ≤
      ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) / (Nat.totient q : ℝ) := by
    intro q hq
    rw [norm_mul, ← Finset.sum_div]
    have hr := norm_ramanujan_le q m (hpos q (hS hq))
    calc ‖v q‖ * ‖∑ a ∈ (range q).filter (fun a => a.Coprime q), (𝐞 ((a : ℝ) * m / q) : ℂ)‖
        ≤ 1 / (Nat.totient q : ℝ) * ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) :=
          mul_le_mul (hv q hq) hr (norm_nonneg _) (by positivity)
      _ = (∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ)) / (Nat.totient q : ℝ) := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  -- extend to all of [1, Q]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS fun q _ _ => by positivity).trans ?_
  -- swap
  have hswap : ∑ q ∈ Icc 1 Q, ∑ e ∈ q.divisors.filter (· ∣ m), (e : ℝ) / (Nat.totient q : ℝ) =
      ∑ e ∈ m.divisors, ∑ q ∈ (Icc 1 Q).filter (e ∣ ·), (e : ℝ) / (Nat.totient q : ℝ) := by
    refine Finset.sum_comm' fun q e => ?_
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, ⟨heq, _⟩, hem⟩
      exact ⟨⟨⟨hq1, hq2⟩, heq⟩, hem, hm.ne'⟩
    · rintro ⟨⟨⟨hq1, hq2⟩, heq⟩, hem, _⟩
      exact ⟨⟨hq1, hq2⟩, ⟨heq, by omega⟩, hem⟩
  rw [hswap]
  exact Finset.sum_le_sum fun e he => sum_mult_le Q e (Nat.pos_of_mem_divisors he)


/-- `∑_{k ≤ Q} 1/φ(k) ≤ C Q^(2δ)`. -/
theorem sum_inv_totient_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ, 1 ≤ Q → ∑ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) ≤ C * (Q : ℝ) ^ (2 * δ) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_le_rpow δ hδ
  refine ⟨C * (1 + 1 / δ), by positivity, fun Q hQ => ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQδ : 1 ≤ (Q : ℝ) ^ δ := Real.one_le_rpow hQ1 hδ.le
  -- termwise: 1/φ(k) ≤ C Q^δ / k
  have h1 : ∀ k ∈ Icc 1 Q, 1 / (Nat.totient k : ℝ) ≤ C * (Q : ℝ) ^ δ * (1 / (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkQ : k ≤ Q := (Finset.mem_Icc.mp hk).2
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hdiv := div_totient_le_card_divisors k (by omega)
    have hτ := hC k (by omega)
    have hkδ : (k : ℝ) ^ δ ≤ (Q : ℝ) ^ δ :=
      Real.rpow_le_rpow hk0.le (by exact_mod_cast hkQ) hδ.le
    calc 1 / (Nat.totient k : ℝ) = (k : ℝ) / Nat.totient k * (1 / (k : ℝ)) := by
          field_simp
      _ ≤ C * (Q : ℝ) ^ δ * (1 / (k : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (k : ℝ) / Nat.totient k ≤ #k.divisors := hdiv
            _ ≤ C * (k : ℝ) ^ δ := hτ
            _ ≤ C * (Q : ℝ) ^ δ := mul_le_mul_of_nonneg_left hkδ (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  -- harmonic sum
  have hH : ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) ≤ 1 + (Q : ℝ) ^ δ / δ := by
    have e1 : ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) = ((harmonic Q : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    rw [e1]
    refine (harmonic_le_one_add_log Q).trans ?_
    have := Real.log_le_rpow_div hQ0.le hδ
    linarith
  have hfin : 1 + (Q : ℝ) ^ δ / δ ≤ (1 + 1 / δ) * (Q : ℝ) ^ δ := by
    rw [add_mul, one_mul, div_eq_mul_one_div, mul_comm ((Q : ℝ) ^ δ)]
    linarith
  calc C * (Q : ℝ) ^ δ * ∑ k ∈ Icc 1 Q, 1 / (k : ℝ) ≤ C * (Q : ℝ) ^ δ * ((1 + 1 / δ) * (Q : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (hH.trans hfin) (by positivity)
    _ = C * (1 + 1 / δ) * ((Q : ℝ) ^ δ * (Q : ℝ) ^ δ) := by ring
    _ = C * (1 + 1 / δ) * (Q : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hQ0]; ring_nf

/-- `∑_{e | m} e/φ(e) ≤ C m^(2δ)`. -/
theorem sum_divisors_div_totient_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∑ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) ≤
      C * (m : ℝ) ^ (2 * δ) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_le_rpow δ hδ
  refine ⟨C * C, by positivity, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ∀ e ∈ m.divisors, (e : ℝ) / (Nat.totient e : ℝ) ≤ C * (m : ℝ) ^ δ := by
    intro e he
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    have hem : (e : ℝ) ≤ m := by exact_mod_cast Nat.divisor_le he
    refine (div_totient_le_card_divisors e he0).trans ((hC e he0).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg e) hem hδ.le) (by linarith)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (#m.divisors : ℝ) * (C * (m : ℝ) ^ δ) ≤ (C * (m : ℝ) ^ δ) * (C * (m : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_right (hC m (by omega)) (by positivity)
    _ = C * C * ((m : ℝ) ^ δ * (m : ℝ) ^ δ) := by ring
    _ = C * C * (m : ℝ) ^ (2 * δ) := by rw [← Real.rpow_add hm0]; ring_nf

end Cor64

namespace RCut

theorem limits (m q : ℕ)
    (h : q ∈ Finset.Icc (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) + 1)
      (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) :
    (1 ≤ q ∧ q ≤ m) ∧ (m : ℝ) ^ ((1:ℝ)/16) ≤ (q:ℝ) := by
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp h
  refine ⟨⟨by omega, hi.trans ((Nat.sqrt_le_self _).trans
    ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)))⟩, ?_⟩
  have lt : (m : ℝ) ≤ (q : ℝ)^16 := by
    have h₁ := Nat.sqrt_lt.mp (Nat.lt_of_succ_le lo)
    have h₂ := Nat.sqrt_lt.mp h₁
    have h₃ := Nat.sqrt_lt.mp h₂
    have h₄ := Nat.sqrt_lt.mp h₃
    have hm : m ≤ q^16 := h₄.le.trans_eq (by ring)
    exact_mod_cast hm
  calc
    _ ≤ ((q : ℝ)^16) ^ ((1:ℝ)/16) := Real.rpow_le_rpow (by positivity) lt (by norm_num)
    _ = q := by
      rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (q:ℝ))]
      norm_num

end RCut

namespace RCos

theorem bound (q m : ℕ) :
    |∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      Real.cos (2 * Real.pi * (a : ℝ) * (m : ℝ) / (q : ℝ))| ≤
    ‖∑ a ∈ (range q).filter (fun a => a.Coprime q),
      (𝐞 ((a : ℝ) * m / q) : ℂ)‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.re_sum]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro a _
  rw [Real.fourierChar_apply,Complex.exp_re]
  simp
  ring_nf

end RCos

open Filter
open scoped Topology

namespace SecondaryTail

def window (m : ℕ) :=
  Icc (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) + 1)
    (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))

noncomputable def tail (m : ℕ) : ℝ :=
  ∑ q ∈ window m, ((μ q : ℝ)^2 / (Nat.totient q : ℝ)^2) *
    |∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      Real.cos (2 * Real.pi * (a : ℝ) * (m : ℝ) / (q : ℝ))|

/-- One factor 1/φ(q) already decays uniformly on the window. -/
theorem decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ q ∈ window m,
      1 / (Nat.totient q : ℝ) ≤ C * (m : ℝ)^((-7:ℝ)/128) := by
  obtain ⟨C,hC,hτ⟩ := Cor64.card_divisors_le_rpow (1/128) (by norm_num)
  refine ⟨C, by linarith, ?_⟩
  intro m hm q hq
  obtain ⟨⟨hq1,hqm⟩,lo⟩ := RCut.limits m q hq
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have qp : (0:ℝ) < q := by exact_mod_cast hq1
  have h := (Cor64.div_totient_le_card_divisors q (by omega)).trans (hτ q (by omega))
  calc
    _ = ((q:ℝ) / Nat.totient q) / q := by field_simp
    _ ≤ (C * (m:ℝ) ^ ((1:ℝ)/128)) / ((m:ℝ)^((1:ℝ)/16)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) lo
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow qp.le (by exact_mod_cast hqm) (by norm_num)) (by linarith))
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub mp]; norm_num

theorem term (m q : ℕ) :
    ((μ q : ℝ)^2 / (Nat.totient q : ℝ)^2) *
      |∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        Real.cos (2 * Real.pi * (a : ℝ) * (m : ℝ) / (q : ℝ))| ≤
    1 / (Nat.totient q : ℝ) *
      ‖(1 / (Nat.totient q : ℂ)) * ∑ a ∈ (range q).filter (fun a => a.Coprime q),
        (𝐞 ((a : ℝ) * m / q) : ℂ)‖ := by
  have mu : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have mu2 : (μ q : ℝ)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) mu 2
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, ← mul_assoc, ← sq]
  apply mul_le_mul _ (RCos.bound q m) (abs_nonneg _) (by positivity)
  rw [div_pow, one_pow]
  exact div_le_div_of_nonneg_right mu2 (by positivity)
end SecondaryTail

namespace SecondaryTail

/-- There are three small losses. They cost 1/128, 2/128 and 2/128,
    while the lower cutoff saves 8/128. -/
theorem estimate : ∃ B : ℝ, ∀ m : ℕ, 0 < m → tail m ≤ B * (m : ℝ)^(-((3:ℝ)/128)) := by
  obtain ⟨C,hC,dec⟩ := decay
  obtain ⟨D,hD,hd⟩ := Cor64.sum_divisors_div_totient_le (1/128) (by norm_num)
  obtain ⟨K,hK,hk⟩ := Cor64.sum_inv_totient_le (1/128) (by norm_num)
  refine ⟨C * (D * K), fun m hm => ?_⟩
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have sub : window m ⊆ Icc 1 m := fun q hq => mem_Icc.mpr (RCut.limits m q hq).1
  let v := fun q : ℕ => 1 / (Nat.totient q : ℂ)
  have hv : ∀ q ∈ window m, ‖v q‖ ≤ 1 / (Nat.totient q : ℝ) := by
    intro q _
    simp [v]
  have ser := Cor64.absolute_series_le m m hm (window m) sub v hv
  rw [← Finset.sum_mul] at ser
  have rhs := ser.trans (mul_le_mul (hd m hm) (hk m hm) (by positivity) (by positivity))
  calc
    tail m ≤ (C * (m:ℝ)^((-7:ℝ)/128)) *
        ∑ q ∈ window m, ‖v q * ∑ a ∈ (range q).filter (fun a => a.Coprime q),
          (𝐞 ((a : ℝ) * m / q) : ℂ)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq =>
        (term m q).trans (mul_le_mul_of_nonneg_right (dec m hm q hq) (norm_nonneg _))
    _ ≤ (C * (m:ℝ)^((-7:ℝ)/128)) *
        ((D * (m:ℝ)^(2 * ((1:ℝ)/128))) * (K * (m:ℝ)^(2 * ((1:ℝ)/128)))) :=
      mul_le_mul_of_nonneg_left rhs (by positivity)
    _ = _ := by
      rw [show -((3:ℝ)/128) = (-7:ℝ)/128 + (2*(1/128) + 2*(1/128)) by norm_num,
        Real.rpow_add mp, Real.rpow_add mp]
      ring

end SecondaryTail

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  change Tendsto (fun n : ℕ => SecondaryTail.tail (2*n)) atTop (𝓝 0)
  obtain ⟨B,hB⟩ := SecondaryTail.estimate
  have ht : Tendsto (fun n : ℕ => ((2*n:ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  have ub : Tendsto (fun n : ℕ => B * ((2*n:ℕ):ℝ)^(-((3:ℝ)/128))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : 0 < (3:ℝ)/128)).comp ht).const_mul B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub ?_ ?_
  · exact Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hB (2*n) (by omega)
