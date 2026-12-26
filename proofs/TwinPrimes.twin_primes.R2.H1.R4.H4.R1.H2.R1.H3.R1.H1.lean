import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1
import Mathlib

/- Exact inclusion-exclusion with a fixed odd primorial at the lower endpoint. -/

open Filter Finset Real
open scoped BigOperators Classical Topology

namespace H1LowerEndpoint

noncomputable section

private def shell (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

private def scale (x : ℝ) : ℝ := x/(log x)^2

private def marks (x : ℝ) : Finset ℕ :=
  ((Icc 0 ⌊2*x+2⌋₊).filter (fun q : ℕ =>
    q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2)).filter (fun q => (q:ℝ)^3 ≤ 2*x)

private def sift (x : ℝ) (q M : ℕ) : ℝ :=
  ∑ p ∈ (shell x).filter (fun p => q ∣ p+2),
    if ((p+2)/q).Coprime M then 1 else 0

private def countDvd (x : ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ shell x, if (p+2)%d=0 then 1 else 0

private def discrepancy (x : ℝ) (d : ℕ) : ℝ :=
  countDvd x d - (shell x).card/(d.totient:ℝ)

private def moduli (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x^(49/100:ℝ)⌋₊).filter (fun d => d.Coprime 2)

private def fixedBV : Prop :=
  ∀ r > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ,
    (∀ n, |w n| ≤ 1) → |∑ d ∈ moduli x, w d * discrepancy x d| ≤ r * scale x

private def primePrefix : Prop :=
  Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)

private def cutoffPrimes (N : ℕ) : Finset ℕ := (Ioc 0 N).filter Nat.Prime

private def oddPrimes (N : ℕ) : Finset ℕ := (cutoffPrimes N).erase 2

private def productData : Prop :=
  ∃ B K : ℝ, 0 < K ∧ ∀ n ≥ 2,
    |(∑ p ∈ cutoffPrimes n, (1:ℝ)/p)-(log (log n)+B)| ≤ K/log n ∧
    ∃ E : ℝ, |E| ≤ K/log n ∧ (∏ p ∈ cutoffPrimes n, (1-(1:ℝ)/p)) =
      exp (-eulerMascheroniConstant)*exp E/log n

private def μ (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

private theorem mu_abs_le (d : ℕ) : |μ d| ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> norm_num [μ, h]

private theorem sift_mono {x : ℝ} {q M N : ℕ} (hMN : M ∣ N) :
    sift x q N ≤ sift x q M := by
  unfold sift
  apply sum_le_sum
  intro p _
  by_cases hc : ((p+2)/q).Coprime N
  · rw [if_pos hc, if_pos (hc.of_dvd_right hMN)]
  · rw [if_neg hc]
    split <;> norm_num

private theorem coprime_weight {M : ℕ} (hM : M ≠ 0) (n : ℕ) :
    (if n.Coprime M then (1:ℝ) else 0) =
      ∑ d ∈ M.divisors, if d ∣ n then μ d else 0 := by
  rw [← sum_filter]
  have hg : n.gcd M ≠ 0 := by
    intro h
    have hdiv := Nat.gcd_dvd_right n M
    rw [h, Nat.zero_dvd] at hdiv
    exact hM hdiv
  have hset : M.divisors.filter (· ∣ n) = (n.gcd M).divisors := by
    ext d
    simp [mem_filter, Nat.mem_divisors, hM, hg, Nat.dvd_gcd_iff, and_comm]
  rw [hset]
  change (if n.gcd M = 1 then (1:ℝ) else 0) = ∑ d ∈ (n.gcd M).divisors, μ d
  rw [show (∑ d ∈ (n.gcd M).divisors, μ d) =
    ((∑ d ∈ (n.gcd M).divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) by push_cast; rfl]
  rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  split_ifs <;> norm_num

private theorem sift_formula {M : ℕ} (hM : M ≠ 0) (x : ℝ) (q : ℕ) :
    sift x q M = ∑ d ∈ M.divisors, μ d * countDvd x (q*d) := by
  unfold sift countDvd
  simp_rw [coprime_weight hM]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hq : q ∣ p+2
  · have he : d ∣ (p+2)/q ↔ q*d ∣ p+2 := by
      rw [Nat.dvd_div_iff_mul_dvd hq, mul_comm]
    simp [hq, he, ← Nat.dvd_iff_mod_eq_zero, mul_ite]
  · have hn : ¬ q*d ∣ p+2 := fun h => hq ((dvd_mul_right q d).trans h)
    simp [hq, hn, ← Nat.dvd_iff_mod_eq_zero]

private def muPhi : ArithmeticFunction ℝ :=
  ⟨fun d => μ d/(d.totient:ℝ), by simp [μ]⟩

private theorem muPhi_multiplicative : muPhi.IsMultiplicative := by
  constructor
  · simp [muPhi, μ]
  · intro m n h
    change (ArithmeticFunction.moebius (m*n):ℝ)/(Nat.totient (m*n):ℝ) =
      ((ArithmeticFunction.moebius m:ℝ)/(m.totient:ℝ)) *
        ((ArithmeticFunction.moebius n:ℝ)/(n.totient:ℝ))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
    push_cast
    ring

private theorem density_formula {B : Finset ℕ} (hp : ∀ p ∈ B, p.Prime) :
    (∑ d ∈ (B.prod id).divisors, μ d/(d.totient:ℝ)) =
      ∏ p ∈ B, (1-1/((p:ℝ)-1)) := by
  have hsf : Squarefree (B.prod id) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hpB q hqB hpq => ?_) (fun p hpB => (hp p hpB).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hpB) (hp q hqB)).mpr hpq)
  change (∑ d ∈ (B.prod id).divisors, muPhi d) = _
  have hpf : (B.prod id).primeFactors = B := Nat.primeFactors_prod hp
  rw [← muPhi_multiplicative.prodPrimeFactors_one_add_of_squarefree hsf, hpf]
  refine prod_congr rfl fun p hpB => ?_
  have hp' := hp p hpB
  change 1 + (ArithmeticFunction.moebius p:ℝ)/(p.totient:ℝ) = _
  rw [ArithmeticFunction.moebius_apply_prime hp', Nat.totient_prime hp', Nat.cast_sub hp'.one_le]
  push_cast
  ring

private theorem product_to_zero (h : productData) :
    Tendsto (fun n : ℕ => ∏ p ∈ cutoffPrimes n, (1-(1:ℝ)/p)) atTop (𝓝 0) := by
  obtain ⟨_, K, _, hK⟩ := h
  have hchoose (n : ℕ) : ∃ e : ℝ, 2 ≤ n →
      |e| ≤ K/log n ∧ (∏ p ∈ cutoffPrimes n, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp e/log n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨e, he, hv⟩ := (hK n hn).2
      exact ⟨e, fun _ => ⟨he, hv⟩⟩
    · exact ⟨0, fun h' => (hn h').elim⟩
  choose e he using hchoose
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he0 : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog :
      Tendsto (fun n : ℕ => K/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (he n hn).1
  have hnum : Tendsto (fun n : ℕ => exp (-eulerMascheroniConstant)*exp (e n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      (((continuous_exp.tendsto 0).comp he0).const_mul (exp (-eulerMascheroniConstant)))
  refine (hnum.div_atTop hlog).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (he n hn).2.symm

private theorem odd_primes_spec {N p : ℕ} (hp : p ∈ oddPrimes N) :
    p.Prime ∧ 2 < p ∧ p ≤ N := by
  obtain ⟨hne, hmem⟩ := mem_erase.mp hp
  exact ⟨(mem_filter.mp hmem).2,
    lt_of_le_of_ne (mem_filter.mp hmem).2.two_le hne.symm, (mem_Ioc.mp (mem_filter.mp hmem).1).2⟩

private theorem small_density (h : productData) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, (∏ p ∈ oddPrimes N, (1-1/((p:ℝ)-1))) < a := by
  have h := (product_to_zero h).eventually_lt_const (show (0:ℝ) < a/2 by positivity)
  obtain ⟨N, hsmall, hN⟩ := (h.and (eventually_ge_atTop (2:ℕ))).exists
  change (∏ p ∈ cutoffPrimes N, (1-(1:ℝ)/p)) < a/2 at hsmall
  have htwo : 2 ∈ cutoffPrimes N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide, hN⟩, Nat.prime_two⟩
  have hcompare : (∏ p ∈ oddPrimes N, (1-1/((p:ℝ)-1))) ≤
      ∏ p ∈ oddPrimes N, (1-1/(p:ℝ)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp' : (2:ℝ) < p := by exact_mod_cast (odd_primes_spec hp).2.1
      apply sub_nonneg.mpr
      exact (div_le_one (by linarith : (0:ℝ) < (p:ℝ)-1)).mpr (by linarith)
    · intro p hp
      have hp' : (2:ℝ) < p := by exact_mod_cast (odd_primes_spec hp).2.1
      exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _
  refine ⟨N, hcompare.trans_lt ?_⟩
  change (∏ p ∈ (cutoffPrimes N).erase 2, (1-1/(p:ℝ))) < a
  rw [← mul_prod_erase (cutoffPrimes N) (fun p : ℕ => (1:ℝ)-1/(p:ℝ)) htwo] at hsmall
  rw [show (1-(1:ℝ)/(2:ℕ)) = 1/2 by norm_num] at hsmall
  linarith only [hsmall]

private theorem shell_card_bound (hpnt : primePrefix) :
    ∀ᶠ y : ℝ in atTop, ((shell y).card:ℝ) ≤ 4*y/log y := by
  have hdouble : Tendsto (fun y : ℝ => 2*y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hlim := (hpnt.comp hdouble).eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  filter_upwards [hlim, eventually_gt_atTop (1:ℝ)] with y hy hpos
  change (Nat.primeCounting ⌊2*y⌋₊:ℝ) * log (2*y)/(2*y) < 2 at hy
  have hl : 0 < log y := log_pos hpos
  have hlog : log y ≤ log (2*y) := log_le_log (by linarith) (by linarith)
  have hcount : (Nat.primeCounting ⌊2*y⌋₊:ℝ) ≤ 4*y/log (2*y) := by
    apply (le_div_iff₀ (hl.trans_le hlog)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*y)).mp hy
    linarith
  have hsub : shell y ⊆ Nat.primesLE ⌊2*y⌋₊ := by
    intro p hp
    obtain ⟨hI, hprime⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hI).2, hprime⟩
  calc
    _ ≤ (Nat.primeCounting ⌊2*y⌋₊:ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card hsub
    _ ≤ _ := hcount
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl hlog

private theorem marks_bounds {x : ℝ} (hx : 0 < x) {q : ℕ} (hq : q ∈ marks x) :
    q.Prime ∧ x^(1/3:ℝ) < (q:ℝ) ∧ (q:ℝ) ≤ 2*x^(1/3:ℝ) := by
  obtain ⟨hq', hqhi⟩ := mem_filter.mp hq
  obtain ⟨_, hprime, hqlo, _⟩ := mem_filter.mp hq'
  have hcube : (x^(1/3:ℝ))^3 = x := by
    rw [← rpow_natCast, ← rpow_mul hx.le]
    norm_num
  have hy : 0 ≤ x^(1/3:ℝ) := rpow_nonneg hx.le _
  refine ⟨hprime, ?_, ?_⟩
  · by_contra! h
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg q) h 3
    linarith
  · by_contra! h
    have h' := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    nlinarith only [h', hqhi, hcube, hx]

private theorem totient_mass {x : ℝ} (hx : 1 < x) (hy : 2 ≤ x^(1/3:ℝ))
    (hcard : ((shell (x^(1/3:ℝ))).card:ℝ) ≤ 4*x^(1/3:ℝ)/log (x^(1/3:ℝ))) :
    (∑ q ∈ marks x, 1/(q.totient:ℝ)) ≤ 24/log x := by
  let y := x^(1/3:ℝ)
  have hy0 : 0 < y := by linarith
  have hlog : 0 < log y := log_pos (by linarith)
  have hsubset : marks x ⊆ shell y := by
    intro q hq
    obtain ⟨hp, hlo, hhi⟩ := marks_bounds (by linarith : 0 < x) hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hy0.le).mpr hlo, Nat.le_floor hhi⟩, hp⟩
  calc
    _ ≤ ∑ _ ∈ marks x, 2/y := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp, hlo, _⟩ := marks_bounds (by linarith : 0 < x) hq
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      have hq' : 0 < (q:ℝ)-1 := by linarith
      exact (div_le_div_iff₀ hq' hy0).mpr (by linarith)
    _ = ((marks x).card:ℝ)*(2/y) := by simp
    _ ≤ (4*y/log y)*(2/y) := mul_le_mul_of_nonneg_right
      ((by exact_mod_cast card_le_card hsubset : ((marks x).card:ℝ) ≤ (shell y).card).trans hcard)
      (by positivity)
    _ = 24/log x := by
      have he : log y = log x * (1/3:ℝ) := by
        change log (x^(1/3:ℝ)) = _
        rw [log_rpow (by linarith : 0 < x)]
        ring
      rw [he]
      field_simp
      <;> ring

private theorem fixed_discrepancy {x r : ℝ} {S : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hmod : ∀ q ∈ S, q*d ∈ moduli x)
    (hb : ∀ w : ArithmeticFunction ℝ, (∀ n, |w n| ≤ 1) →
      |∑ m ∈ moduli x, w m * discrepancy x m| ≤ r * scale x) :
    |∑ q ∈ S, discrepancy x (q*d)| ≤ r * scale x := by
  let U := S.image (fun q => q*d)
  have hU : U ⊆ moduli x := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hm
    exact hmod q hq
  have hzero : 0 ∉ U := by
    intro h
    have hz := (mem_Icc.mp (mem_filter.mp (hU h)).1).1
    omega
  let w : ArithmeticFunction ℝ := ⟨fun n => if n ∈ U then 1 else 0, by simp [hzero]⟩
  have hw (n : ℕ) : |w n| ≤ 1 := by
    change |if n ∈ U then (1:ℝ) else 0| ≤ 1
    split <;> norm_num
  have hfilter : (moduli x).filter (· ∈ U) = U := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hU h, h⟩⟩
  have hsum : (∑ n ∈ moduli x, w n*discrepancy x n) = ∑ n ∈ U, discrepancy x n := by
    simp only [w, ArithmeticFunction.coe_mk, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, hfilter]
  have hi : (∑ n ∈ U, discrepancy x n) = ∑ q ∈ S, discrepancy x (q*d) := by
    apply sum_image
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hd hab
  simpa only [hsum, hi] using hb w hw

private theorem sift_sum_formula {x : ℝ} {S : Finset ℕ} {M : ℕ} (hM : M ≠ 0)
    (hcop : ∀ q ∈ S, q.Coprime M) :
    (∑ q ∈ S, sift x q M) =
      (((shell x).card:ℝ)*(∑ q ∈ S, 1/(q.totient:ℝ))) *
        (∑ d ∈ M.divisors, μ d/(d.totient:ℝ)) +
      ∑ d ∈ M.divisors, μ d*(∑ q ∈ S, discrepancy x (q*d)) := by
  let A := ((shell x).card:ℝ)*(∑ q ∈ S, 1/(q.totient:ℝ))
  have hc d (hd : d ∈ M.divisors) : ∑ q ∈ S, countDvd x (q*d) =
      A/(d.totient:ℝ) + ∑ q ∈ S, discrepancy x (q*d) := by
    dsimp [A]
    rw [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hqd := (hcop q hq).of_dvd_right (Nat.dvd_of_mem_divisors hd)
    rw [discrepancy, Nat.totient_mul hqd, Nat.cast_mul]
    ring
  simp_rw [sift_formula hM]
  rw [sum_comm]
  calc
    _ = ∑ d ∈ M.divisors, μ d*(A/(d.totient:ℝ) + ∑ q ∈ S, discrepancy x (q*d)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum, hc d hd]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      ring

private def growPrimes (x : ℝ) : Finset ℕ :=
  (range (⌊x^(1/10:ℝ)⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p ∧ (p:ℝ) < x^(1/10:ℝ))

set_option maxHeartbeats 800000 in
private theorem fixed_cutoff_bound (hpnt : primePrefix) (hprod : productData) (hbv : fixedBV)
    {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop,
    (∑ q ∈ marks x, sift x q ((growPrimes x).prod id)) ≤ a * scale x := by
  obtain ⟨N, hN⟩ := small_density hprod (show 0 < a/192 by positivity)
  let B := oddPrimes N
  let M := B.prod id
  have hp (p : ℕ) (hpB : p ∈ B) := odd_primes_spec hpB
  have hM : M ≠ 0 := prod_ne_zero_iff.mpr (fun p hpB => (hp p hpB).1.ne_zero)
  have hModd : M.Coprime 2 := by
    apply Nat.Coprime.symm
    exact Nat.coprime_prod_right_iff.mpr (fun p hpB =>
      (Nat.coprime_primes Nat.prime_two (hp p hpB).1).mpr (ne_of_lt (hp p hpB).2.1))
  let δ := a/(2*((M.divisors.card:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsum : (M.divisors.card:ℝ)*δ ≤ a/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [ha]
  have hthird : Tendsto (fun x : ℝ => x^(1/3:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hshell := shell_card_bound hpnt
  have hsmall := hthird.eventually hshell
  have hwide := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 49/100-1/3)).eventually_ge_atTop (2*(M:ℝ))
  have hcut := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_gt_atTop (N:ℝ)
  filter_upwards [eventually_gt_atTop (1:ℝ), hbv δ hδ, hshell, hsmall,
    hthird.eventually_ge_atTop (max (2:ℝ) N), hwide, hcut] with x hx hb hs hs' hy hwide' hcut'
  let y := x^(1/3:ℝ)
  let S := marks x
  have hx0 : 0 < x := by linarith
  have hlog := log_pos hx
  have hy2 : 2 ≤ y := le_max_left _ _ |>.trans hy
  have hyN : (N:ℝ) ≤ y := le_max_right _ _ |>.trans hy
  have hsc : 0 ≤ scale x := by dsimp [scale]; positivity
  have hcop : ∀ q ∈ S, q.Coprime M := by
    intro q hq
    have hq' := marks_bounds hx0 hq
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpB
    have hpn : (p:ℝ) ≤ N := by exact_mod_cast (hp p hpB).2.2
    have hpq : p < q := by exact_mod_cast hpn.trans_lt (hyN.trans_lt hq'.2.1)
    exact (Nat.coprime_primes hq'.1 (hp p hpB).1).mpr (ne_of_gt hpq)
  have hgrow : B ⊆ growPrimes x := by
    intro p hpB
    obtain ⟨hpp, hp2, hpN⟩ := hp p hpB
    have hpx : (p:ℝ) < x^(1/10:ℝ) :=
      (by exact_mod_cast hpN : (p:ℝ) ≤ N).trans_lt hcut'
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpx.le)), hpp, hp2, hpx⟩
  have hmod d (hd : d ∈ M.divisors) : ∀ q ∈ S, q*d ∈ moduli x := by
    intro q hq
    obtain ⟨hqp, hqlo, hqhi⟩ := marks_bounds hx0 hq
    have hd0 := Nat.pos_of_mem_divisors hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdM : (d:ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
    have hq2 : 2 < q := by exact_mod_cast hy2.trans_lt hqlo
    have hord := (Nat.coprime_primes hqp Nat.prime_two).mpr (ne_of_gt hq2)
    have hqd : (q*d:ℕ) ≤ ⌊x^(49/100:ℝ)⌋₊ := Nat.le_floor (by
      rw [Nat.cast_mul]
      calc
        _ ≤ (2*y)*(M:ℝ) := mul_le_mul hqhi hdM (by positivity) (by positivity)
        _ = y*(2*(M:ℝ)) := by ring
        _ ≤ y*x^(49/100-1/3:ℝ) := mul_le_mul_of_nonneg_left hwide' (by positivity)
        _ = _ := by dsimp [y]; rw [← rpow_add hx0]; congr 1; ring)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mul_pos hqp.pos hd0, hqd⟩,
      hord.mul_left (hModd.coprime_dvd_left hdvd)⟩
  have hmove : ∀ d ∈ M.divisors, |∑ q ∈ S, discrepancy x (q*d)| ≤ δ*scale x :=
    fun d hd => fixed_discrepancy (Nat.pos_of_mem_divisors hd) (hmod d hd) hb
  let A := ((shell x).card:ℝ)*(∑ q ∈ S, 1/(q.totient:ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAhi : A ≤ 96*scale x := by
    calc
      _ ≤ (4*x/log x)*(24/log x) :=
        mul_le_mul hs (totient_mass hx hy2 hs') (by positivity) (by positivity)
      _ = _ := by dsimp [scale]; ring
  have hmain : A * (∑ d ∈ M.divisors, μ d/(d.totient:ℝ)) ≤ a/2*scale x := by
    rw [density_formula (fun p hpB => (hp p hpB).1)]
    calc
      _ ≤ A*(a/192) := mul_le_mul_of_nonneg_left hN.le hA
      _ ≤ (96*scale x)*(a/192) := mul_le_mul_of_nonneg_right hAhi (by positivity)
      _ = _ := by ring
  have herr : (∑ d ∈ M.divisors, μ d*(∑ q ∈ S, discrepancy x (q*d))) ≤ a/2*scale x := by
    calc
      _ ≤ ∑ _ ∈ M.divisors, δ*scale x := by
        apply sum_le_sum
        intro d hd
        calc
          _ ≤ |μ d*(∑ q ∈ S, discrepancy x (q*d))| := le_abs_self _
          _ ≤ δ*scale x := by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (mu_abs_le d) (hmove d hd)
              (abs_nonneg _) (by positivity : 0 ≤ (1:ℝ))
      _ = ((M.divisors.card:ℝ)*δ)*scale x := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδsum hsc
  calc
    _ ≤ ∑ q ∈ S, sift x q M := sum_le_sum (fun _ _ => sift_mono (prod_dvd_prod_of_subset _ _ id hgrow))
    _ = _ := sift_sum_formula hM hcop
    _ ≤ a/2*scale x+a/2*scale x := add_le_add hmain herr
    _ = _ := by ring

theorem lower_endpoint : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1.H1 := by
  intro hgeometry _ hdistribution
  have hbudget := mul_pos hgeometry.2.2.1 (by norm_num : (0:ℝ) < 1e-6)
  have h := fixed_cutoff_bound hgeometry.1 hgeometry.2.1 hdistribution hbudget
  filter_upwards [h] with x hx
  dsimp only
  simp only [sift, marks, shell, growPrimes, scale, Finset.filter_filter] at hx ⊢
  convert hx using 1 <;> congr!

end

end H1LowerEndpoint

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1.H1 :=
  H1LowerEndpoint.lower_endpoint
