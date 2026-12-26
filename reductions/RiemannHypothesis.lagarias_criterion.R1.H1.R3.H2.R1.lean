import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 of RiemannHypothesis.lagarias_criterion.R1.H1.R3.H2.

Splits the unconditional intermediate Robin range `131072 ≤ n`, `log n < 74500` at `log n = 5000`:
* For `131072 ≤ n` with `log n < 5000`, proves unconditionally the colossally abundant extremal
  reduction (including the witness-55440 exclusion of `m ≤ 5040`, the `ω(m) ≤ 3` bound, and the
  sharp prime-factor cutoff `∀ p ∈ m.primeFactors, p < 5000`), leaving `H1`.
* For `5000 ≤ log n < 74500`, proves unconditionally the prime-benchmark exponent-proxy reduction
  to the finite prime-sum inequality on `[5000, 74500)`, leaving `H2`.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H2_R1

open Real Finset Filter
open scoped Topology ArithmeticFunction.sigma

/-- Unconditional Robin inequality at colossally abundant extremal integers `m > 5040`
with `ω(m) ≥ 4`, exponent `e ∈ ((5000 * log 5000)⁻¹, 1 / 28]`, and all prime factors `< 5000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → 4 ≤ m.primeFactors.card →
    (∀ p ∈ m.primeFactors, p < 5000) →
    (∃ e : ℝ, (5000 * log 5000)⁻¹ < e ∧ e ≤ (1 : ℝ) / 28 ∧
      ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

/-- Unconditional finite prime-benchmark proxy inequality on `5000 ≤ H < 74500`. -/
def H2 : Prop :=
  ∀ H : ℝ, 5000 ≤ H → H < 74500 →
    ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) +
        H / (H * log H) -
        (∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2)) <
        eulerMascheroniConstant + log (log H)

section Witness55440

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    (n.primeFactorsList.dedup.map fun p =>
      ∑ j ∈ range (n.primeFactorsList.count p + 1), p ^ j).prod

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [sigmaFast, h]
  · have same : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
      change n.primeFactorsList.dedup.toFinset = n.primeFactorsList.toFinset
      ext p
      simp only [List.mem_toFinset, List.mem_dedup]
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors h, ← same]
    rw [List.prod_toFinset _ (List.nodup_dedup _)]
    simp only [sigmaFast, if_neg h, Nat.primeFactorsList_count_eq]

private def bounds (start length : ℕ) : Bool :=
  (List.range' start length).all fun n =>
    decide ((sigmaFast n * 55440) ^ 28 * 55440 < (232128 * n) ^ 28 * n)

set_option maxRecDepth 20000 in
private theorem refSigma : σ 1 55440 = 232128 := by
  rw [← sigmaFast_eq]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem blocks (block : Fin 45) : bounds (1 + 112 * block.val) 112 = true := by
  fin_cases block <;> decide +kernel

private theorem witness_small : ∀ n : ℕ, n ≠ 0 → n ≤ 5040 →
    (σ 1 n * 55440) ^ 28 * 55440 < (σ 1 55440 * n) ^ 28 * n := by
  intro n positive upper
  let block : Fin 45 := ⟨(n - 1) / 112, by omega⟩
  have member : n ∈ List.range' (1 + 112 * block.val) 112 := by
    apply List.mem_range'_1.mpr
    dsimp [block]
    constructor <;> omega
  have comparison := of_decide_eq_true (List.all_eq_true.mp (blocks block) n member)
  simpa only [sigmaFast_eq, refSigma] using comparison

end Witness55440

section ColossallyAbundant

private lemma exp_rat_lt {k d : ℕ} {x : ℝ} (hd : d ≠ 0) (hx : 0 ≤ x)
    (test : (2.7183 : ℝ) ^ k < x ^ d) : exp ((k : ℝ) / d) < x := by
  by_contra h
  push Not at h
  have hpow := pow_le_pow_left₀ hx h d
  rw [← exp_nat_mul] at hpow
  have ident : (d : ℝ) * ((k : ℝ) / d) = k := by field_simp
  rw [ident, show exp (k : ℝ) = exp 1 ^ k by simp] at hpow
  have he : exp 1 ≤ 2.7183 := by linarith [exp_one_lt_d9]
  exact (not_lt_of_ge (hpow.trans (pow_le_pow_left₀ (exp_pos _).le he k))) test

private lemma threshold {n : ℕ} (hn : 5040 < n) :
    (15 : ℝ) / 4 < exp eulerMascheroniConstant * log (log (n : ℝ)) := by
  have hr : (5 : ℚ) < harmonic 83 := by norm_num
  have hreal : (5 : ℝ) < (harmonic 83 : ℝ) := by exact_mod_cast hr
  have hγ : (harmonic 83 : ℝ) - log 84 < eulerMascheroniConstant := by
    simpa only [eulerMascheroniSeq, Nat.cast_ofNat, show (83 : ℝ) + 1 = 84 by norm_num] using
      eulerMascheroniSeq_lt_eulerMascheroniConstant 83
  have he := exp_lt_exp.mpr ((sub_lt_sub_right hreal (log 84)).trans hγ)
  rw [exp_sub, exp_log (by norm_num : (0 : ℝ) < 84)] at he
  have hpow : (2.718 : ℝ) ^ 5 ≤ exp 5 := by
    rw [show exp 5 = exp 1 ^ 5 by simp]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 5
  have gamma : (44 : ℝ) / 25 < exp eulerMascheroniConstant := by norm_num at hpow; linarith
  have h₁ : exp ((32 : ℝ) / 15) < 17 / 2 :=
    exp_rat_lt (k := 32) (d := 15) (by decide) (by norm_num) (by norm_num)
  have h₂ : exp ((17 : ℝ) / 2) < 5040 :=
    exp_rat_lt (k := 17) (d := 2) (by decide) (by norm_num) (by norm_num)
  have hn' : (5040 : ℝ) < n := by exact_mod_cast hn
  have hlog : (17 : ℝ) / 2 < log (n : ℝ) := (lt_log_iff_exp_lt (by positivity)).mpr (h₂.trans hn')
  have ll : (32 : ℝ) / 15 < log (log (n : ℝ)) :=
    (lt_log_iff_exp_lt (by linarith)).mpr (h₁.trans hlog)
  have prod := mul_lt_mul'' gamma ll (by norm_num) (by norm_num)
  linarith

private lemma extra_prod_le (s : Finset ℕ) (q : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    ∏ p ∈ s, (if p = q then c else 1) ≤ c := by
  classical
  have e : (∏ p ∈ s, (if p = q then c else 1)) = if q ∈ s then c else 1 := by
    by_cases h : q ∈ s
    · rw [if_pos h]
      exact (Finset.prod_eq_single_of_mem q h (fun b _ hb => by simp [hb])).trans (by simp)
    · rw [if_neg h]
      exact Finset.prod_eq_one fun b hb => by
        simp [show b ≠ q from fun eq => h (eq ▸ hb)]
  rw [e]; split <;> simp_all

private lemma sigma_support_three {n : ℕ} (hn : n ≠ 0) (hs : n.primeFactors.card ≤ 3) :
    (σ 1 n : ℝ) ≤ n * (15 / 4) := by
  classical
  let A (p : ℕ) := if p = 2 then (8 / 5 : ℝ) else 1
  let B (p : ℕ) := if p = 3 then (6 / 5 : ℝ) else 1
  have factor (p : ℕ) (hp : p.Prime) (k : ℕ) :
      (∑ i ∈ range (k + 1), (p : ℝ) ^ i) ≤ (p : ℝ) ^ k * (5 / 4) * A p * B p := by
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have ratio : (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 * A p * B p := by
      by_cases h₂ : p = 2
      · subst p; norm_num [A, B]
      by_cases h₃ : p = 3
      · subst p; norm_num [A, B]
      have h₄ : p ≠ 4 := by rintro rfl; norm_num at hp
      have h₅ : 5 ≤ p := by have := hp.two_le; omega
      have h₅' : (5 : ℝ) ≤ p := by exact_mod_cast h₅
      rw [div_le_iff₀ (by linarith)]
      simp [A, B, h₂, h₃]
      linarith
    have geom : (∑ i ∈ range (k + 1), (p : ℝ) ^ i) ≤ (p : ℝ) ^ k * (p / ((p : ℝ) - 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
      linarith
    exact geom.trans ((mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by ring))
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hpA : 0 ≤ ∏ p ∈ n.primeFactors, A p := Finset.prod_nonneg fun p _ => by
    dsimp [A]; split <;> norm_num
  have hpB : 0 ≤ ∏ p ∈ n.primeFactors, B p := Finset.prod_nonneg fun p _ => by
    dsimp [B]; split <;> norm_num
  have hA : (∏ p ∈ n.primeFactors, A p) ≤ 8 / 5 := extra_prod_le _ _ (by norm_num)
  have hB : (∏ p ∈ n.primeFactors, B p) ≤ 6 / 5 := extra_prod_le _ _ (by norm_num)
  have hpow : (5 / 4 : ℝ) ^ n.primeFactors.card ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hs
  calc
    (σ 1 n : ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℝ) ^ i := by
      simp only [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p * (5 / 4) * A p * B p) :=
      prod_le_prod (fun _ _ => by positivity) (fun p hp => factor p (Nat.prime_of_mem_primeFactors hp) _)
    _ = (n : ℝ) * ((5 / 4) ^ n.primeFactors.card * (∏ p ∈ n.primeFactors, A p) * ∏ p ∈ n.primeFactors, B p) := by
      simp only [prod_mul_distrib, prod_const, hprod]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := mul_le_mul (mul_le_mul hpow hA hpA (by norm_num)) hB hpB (by norm_num)
      norm_num at hh ⊢
      linarith

private lemma robin_le_three {n : ℕ} (hn : 5040 < n) (hs : n.primeFactors.card ≤ 3) :
    (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n) := by
  have h := sigma_support_three (n := n) (by omega) hs
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ (n : ℝ) * (15 / 4) := h
    _ < (n : ℝ) * (exp eulerMascheroniConstant * log (log n)) :=
      mul_lt_mul_of_pos_left (threshold hn) hpos
    _ = _ := by ring

private lemma abundance_bound {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℝ) / n ≤ 1 + log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_trans _ (harmonic_le_one_add_log n)
  apply (div_le_iff₀ hn').mpr
  rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_mul]
  simp only [pow_one, Rat.cast_inv, Rat.cast_natCast]
  calc
    (∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ)) =
        ∑ d ∈ n.divisors, (d : ℝ)⁻¹ * n := by
          apply sum_congr rfl
          intro d hd
          rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
          ring
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun d hd =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩)
      (fun d _ _ => by positivity)

private lemma exists_max_weight {e : ℝ} (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, 0 < k → ((σ 1 k : ℝ) / (k : ℝ) / (k : ℝ) ^ e) ≤ ((σ 1 m : ℝ) / (m : ℝ) / (m : ℝ) ^ e) := by
  have hlog := (isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop he)
  have lim : Tendsto (fun x : ℝ => (1 + log x) / x ^ e) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def, add_mul] using hinv.add hlog
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((lim.comp tendsto_natCast_atTop_atTop).eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  have one : 1 ∈ Icc 1 (max N 1) := mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image (Icc 1 (max N 1)) (fun k : ℕ => (σ 1 k : ℝ) / k / (k : ℝ) ^ e) ⟨1, one⟩
  refine ⟨m, (mem_Icc.mp hm).1, ?_⟩
  intro k hk
  by_cases h : k ≤ max N 1
  · exact hmax _ (mem_Icc.mpr ⟨hk, h⟩)
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    calc
      ((σ 1 k : ℝ) / (k : ℝ) / (k : ℝ) ^ e) ≤ (1 + log k) / (k : ℝ) ^ e :=
        div_le_div_of_nonneg_right (abundance_bound hk) (rpow_pos_of_pos hk' e).le
      _ ≤ 1 := (hN k (by omega)).le
      _ = ((σ 1 1 : ℝ) / (1 : ℝ) / (1 : ℝ) ^ e) := by simp
      _ ≤ ((σ 1 m : ℝ) / (m : ℝ) / (m : ℝ) ^ e) := by simpa using hmax 1 one

private lemma log_tangent {u v : ℝ} (hu : 1 < u) (hv : 1 < v) :
    log (log v) - log (log u) ≤ (v - u) / (u * log u) := by
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have hlogu := log_pos hu
  have hlogv := log_pos hv
  have h₁ := log_le_sub_one_of_pos (div_pos hlogv hlogu)
  rw [log_div hlogv.ne' hlogu.ne'] at h₁
  have h₂ := log_le_sub_one_of_pos (div_pos pv pu)
  rw [log_div pv.ne' pu.ne'] at h₂
  apply h₁.trans
  apply (le_div_iff₀ (mul_pos pu hlogu)).mpr
  have half := (le_div_iff₀ pu).mp (show log v - log u + 1 ≤ v / u by linarith)
  field_simp [hlogu.ne']
  nlinarith

private lemma tangent_ratios {n m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (un : 1 < log n) (um : 1 < log m) :
    log (log m) / m ^ ((log n * log (log n))⁻¹) ≤
    log (log n) / n ^ ((log n * log (log n))⁻¹) := by
  have h₁ := log_pos un
  have h₂ := log_pos um
  apply (log_le_log_iff (div_pos h₂ (rpow_pos_of_pos hm _)) (div_pos h₁ (rpow_pos_of_pos hn _))).mp
  rw [log_div h₂.ne' (rpow_pos_of_pos hm _).ne', log_div h₁.ne' (rpow_pos_of_pos hn _).ne',
      log_rpow hm, log_rpow hn]
  have ht := log_tangent un um
  rw [div_eq_mul_inv, sub_mul] at ht
  linarith only [ht]

private lemma witness_beats
    {m : ℕ} (hm : 0 < m) (hm' : m ≤ 5040) {e : ℝ} (he : e ≤ (28 : ℝ)⁻¹) :
    ((σ 1 m : ℝ) / (m : ℝ) / (m : ℝ) ^ e) < ((σ 1 55440 : ℝ) / (55440 : ℝ) / (55440 : ℝ) ^ e) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have bound : (m : ℝ) ≤ 5040 := by exact_mod_cast hm'
  have bound' : (m : ℝ) / 55440 ≤ 1 := by linarith
  let w : ℝ := σ 1 55440
  have wp : 0 < w := by
    dsimp [w]
    exact_mod_cast ArithmeticFunction.sigma_pos 1 55440 (by decide)
  have cmp : ((σ 1 m : ℝ) * 55440) ^ 28 * 55440 < (w * (m : ℝ)) ^ 28 * m := by
    change _ < ((σ 1 55440 : ℝ) * (m : ℝ)) ^ 28 * m
    exact_mod_cast witness_small m hm.ne' hm'
  let a : ℝ := (σ 1 m : ℝ) * 55440 / (w * m)
  have apos : 0 ≤ a := by dsimp [a]; positivity
  have pow_bound : a ^ (28 : ℕ) < (m : ℝ) / 55440 := by
    rw [show a ^ (28 : ℕ) = ((σ 1 m : ℝ) * 55440) ^ 28 / (w * (m : ℝ)) ^ 28 by simp [a, div_pow]]
    exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by simpa only [mul_comm] using cmp)
  have root : a < ((m : ℝ) / 55440) ^ (28 : ℝ)⁻¹ := by
    apply (Real.lt_rpow_inv_iff_of_pos apos (by positivity) (by norm_num)).mpr
    simpa only [show (28 : ℝ) = (↑(28 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using pow_bound
  have h := root.trans_le (Real.rpow_le_rpow_of_exponent_ge (by positivity) bound' he)
  rw [Real.div_rpow mp.le (by norm_num)] at h
  dsimp [a] at h
  have cross := (div_lt_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 55440) e)).mp h
  change _ < w / 55440 / (55440 : ℝ) ^ e
  rw [div_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (σ 1 m : ℝ) * (55440 * (55440 : ℝ) ^ e) <
    w * ((m : ℝ) * (m : ℝ) ^ e) by simpa only [mul_assoc, mul_left_comm, mul_comm] using cross]

private lemma log_large {n : ℕ} (hn : 5040 < n) : 1 < log (n : ℝ) := by
  have h : (5040 : ℝ) < n := by exact_mod_cast hn
  apply (lt_log_iff_exp_lt (by linarith)).mpr
  linarith [exp_one_lt_d9]

private lemma epsilon_small {n : ℕ} (hn : 131072 ≤ n) :
    (log (n : ℝ) * log (log n))⁻¹ ≤ (28 : ℝ)⁻¹ := by
  have h : (131072 : ℝ) ≤ n := by exact_mod_cast hn
  have e₁ : exp ((35 : ℝ) / 3) < 131072 :=
    exp_rat_lt (k := 35) (d := 3) (by decide) (by norm_num) (by norm_num)
  have e₂ : exp ((12 : ℝ) / 5) < 35 / 3 :=
    exp_rat_lt (k := 12) (d := 5) (by decide) (by norm_num) (by norm_num)
  have u : (35 : ℝ) / 3 < log (n : ℝ) := (lt_log_iff_exp_lt (by linarith)).mpr (e₁.trans_le h)
  have v : (12 : ℝ) / 5 < log (log (n : ℝ)) := (lt_log_iff_exp_lt (by linarith)).mpr (e₂.trans u)
  exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr (by nlinarith [mul_lt_mul'' u v (by norm_num) (by norm_num)])

private lemma prime_factor_lt_5000 {m : ℕ} (hm : 0 < m) {e : ℝ}
    (he : (5000 * log 5000)⁻¹ < e)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e)
    {p : ℕ} (hp : p ∈ m.primeFactors) : p < 5000 := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hm0 : m ≠ 0 := hm.ne'
  have ha_pos : 0 < m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))
  let a := m.factorization p
  let r := m / p ^ a
  have hdvd : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hmr : p ^ a * r = m := Nat.mul_div_cancel' hdvd
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by rw [hr0, mul_zero] at hmr; exact hm0 hmr.symm)
  have hcop : Nat.Coprime (p ^ a) r := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hprime]
    intro hpr
    have hpow : p ^ (a + 1) ∣ m := by
      rw [← hmr, pow_succ]
      exact mul_dvd_mul_left (p ^ a) hpr
    have hle := (hprime.pow_dvd_iff_le_factorization hm0).mp hpow
    omega
  let k := p ^ (a - 1) * r
  have hk_pos : 0 < k := mul_pos (pow_pos hprime.pos _) hr_pos
  have hmk : k * p = m := by
    dsimp [k]
    calc p ^ (a - 1) * r * p = (p ^ (a - 1) * p) * r := by ring
      _ = p ^ a * r := by rw [← pow_succ, Nat.sub_add_cancel ha_pos]
      _ = m := hmr
  have hcop_k : Nat.Coprime (p ^ (a - 1)) r :=
    Nat.Coprime.pow_left (a - 1) (Nat.Coprime.coprime_dvd_left (dvd_pow_self p ha_pos.ne') hcop)
  have hsig_m : σ 1 m = σ 1 (p ^ a) * σ 1 r := by
    rw [← hmr]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have hsig_k : σ 1 k = σ 1 (p ^ (a - 1)) * σ 1 r := by
    dsimp [k]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_k
  have hsig_rec : σ 1 (p ^ a) = 1 + p * σ 1 (p ^ (a - 1)) := by
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply,
      Nat.divisors_prime_pow hprime, Nat.divisors_prime_pow hprime,
      Finset.sum_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have ha' : a - 1 + 1 = a := Nat.sub_add_cancel ha_pos
    rw [ha', Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring
  have hsr_pos : (0 : ℝ) < σ 1 r := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 r hr_pos.ne'
  have hsk_pos : (0 : ℝ) < σ 1 (p ^ (a - 1)) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 (p ^ (a - 1)) (pow_pos hprime.pos _).ne'
  have hsk_ge1 : (1 : ℝ) ≤ σ 1 (p ^ (a - 1)) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 (p ^ (a - 1)) (pow_pos hprime.pos _).ne'
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm
  have hstep := hmax k hk_pos
  have hmR : (m : ℝ) = (k : ℝ) * (p : ℝ) := by exact_mod_cast hmk.symm
  have hme : (m : ℝ) ^ e = (k : ℝ) ^ e * (p : ℝ) ^ e := by
    rw [hmR, Real.mul_rpow hk_posR.le hp_pos.le]
  have hpe_le : (p : ℝ) ^ e ≤ 1 + 1 / (p : ℝ) := by
    have h1 : (σ 1 k : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 m : ℝ) := by
      rw [hme, hmR] at hstep
      have hke : 0 < (k : ℝ) ^ e := rpow_pos_of_pos hk_posR e
      have hpe : 0 < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at hstep
      have hfac : 0 < (k : ℝ) * (k : ℝ) ^ e := by positivity
      nlinarith [hstep]
    have h2 : (σ 1 m : ℝ) ≤ (σ 1 k : ℝ) * ((p : ℝ) + 1) := by
      have hsig_mR : (σ 1 m : ℝ) = (σ 1 (p ^ a) : ℝ) * (σ 1 r : ℝ) := by exact_mod_cast hsig_m
      have hsig_kR : (σ 1 k : ℝ) = (σ 1 (p ^ (a - 1)) : ℝ) * (σ 1 r : ℝ) := by exact_mod_cast hsig_k
      have hrecR : (σ 1 (p ^ a) : ℝ) = 1 + (p : ℝ) * (σ 1 (p ^ (a - 1)) : ℝ) := by exact_mod_cast hsig_rec
      rw [hsig_mR, hsig_kR, hrecR]
      nlinarith
    have h3 : (σ 1 k : ℝ) * (p : ℝ) * (p : ℝ) ^ e ≤ (σ 1 k : ℝ) * ((p : ℝ) + 1) := h1.trans h2
    have hsigk_pos : (0 : ℝ) < σ 1 k := by exact_mod_cast ArithmeticFunction.sigma_pos 1 k hk_pos.ne'
    have h4 : (p : ℝ) * (p : ℝ) ^ e ≤ (p : ℝ) + 1 := by nlinarith
    rw [le_iff_lt_or_eq] at h4
    have h5 : (p : ℝ) ^ e ≤ ((p : ℝ) + 1) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; nlinarith
    have h6 : ((p : ℝ) + 1) / (p : ℝ) = 1 + 1 / (p : ℝ) := by field_simp
    linarith
  have hlog_le : e * log (p : ℝ) ≤ log (1 + 1 / (p : ℝ)) := by
    have h := Real.log_le_log (rpow_pos_of_pos hp_pos e) hpe_le
    rwa [Real.log_rpow hp_pos] at h
  have hlog_lt : log (1 + 1 / (p : ℝ)) < 1 / (p : ℝ) := by
    have hne : (1 : ℝ) + 1 / (p : ℝ) ≠ 1 := by
      have hp1 : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      linarith
    have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (p : ℝ)) hne
    linarith
  have hprod_lt : e * ((p : ℝ) * log (p : ℝ)) < 1 := by
    have hlt : e * log (p : ℝ) < 1 / (p : ℝ) := hlog_le.trans_lt hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    rw [mul_one_div_cancel hp_pos.ne'] at hmul
    linarith
  have h5000_pos : 0 < (5000 : ℝ) * log 5000 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hplog_pos : 0 < (p : ℝ) * log (p : ℝ) := mul_pos hp_pos (Real.log_pos hp_gt1)
  have hplog_lt : (p : ℝ) * log (p : ℝ) < 5000 * log 5000 := by
    have h1 := mul_lt_mul_of_pos_right he hplog_pos
    have h2 : (5000 * log 5000)⁻¹ * ((p : ℝ) * log (p : ℝ)) < 1 := h1.trans hprod_lt
    have h3 := mul_lt_mul_of_pos_left h2 h5000_pos
    rw [← mul_assoc, mul_inv_cancel₀ h5000_pos.ne', one_mul, mul_one] at h3
    exact h3
  by_contra hge
  push Not at hge
  have hgeR : (5000 : ℝ) ≤ p := by exact_mod_cast hge
  have hlog_ge : log 5000 ≤ log (p : ℝ) := Real.log_le_log (by norm_num) hgeR
  have hmul_ge : (5000 : ℝ) * log 5000 ≤ (p : ℝ) * log (p : ℝ) :=
    mul_le_mul hgeR hlog_ge (Real.log_pos (by norm_num)).le (by positivity)
  linarith

end ColossallyAbundant

section PrimeProxy

private lemma robin_prime_reference_atom_sign {u v : ℝ} (hu : 1 < u) (hv : 1 < v) :
    (u ≤ v → 0 ≤ 1 / u - Real.log u / (v * Real.log v)) ∧
      (v ≤ u → 1 / u - Real.log u / (v * Real.log v) ≤ 0) := by
  have huPos : 0 < u := by linarith
  have hvPos : 0 < v := by linarith
  have hLogU := Real.log_pos hu
  have hLogV := Real.log_pos hv
  have hFactor : 0 < u * (v * Real.log v) := by positivity
  have hEq : (1 / u - Real.log u / (v * Real.log v)) *
      (u * (v * Real.log v)) = v * Real.log v - u * Real.log u := by field_simp
  constructor
  · intro h
    have hLog := Real.log_le_log huPos h
    have hMul : u * Real.log u ≤ v * Real.log v := by gcongr
    nlinarith
  · intro h
    have hLog := Real.log_le_log hvPos h
    have hMul : v * Real.log v ≤ u * Real.log u := by gcongr
    nlinarith

private lemma robin_absent_prime_cost {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (hpH : p ≤ H / 2) :
    p⁻¹ ^ 2 ≤ 1 / p - Real.log p / (H * Real.log H) := by
  have hHPos : 0 < H := by linarith
  have hpPos : 0 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogH := Real.log_pos hHOne
  have hLog : Real.log p ≤ Real.log H := Real.log_le_log hpPos (by linarith)
  have hSmall : Real.log p / (H * Real.log H) ≤ 1 / H := by
    have h := div_le_div_of_nonneg_right hLog (mul_nonneg hHPos.le hLogH.le)
    have hEq : Real.log H / (H * Real.log H) = 1 / H := by field_simp
    exact h.trans_eq hEq
  have hInv : 1 / H ≤ 1 / (2 * p) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hLast : p⁻¹ ^ 2 ≤ 1 / p - 1 / (2 * p) := by
    have hInvP : 0 < p⁻¹ := inv_pos.mpr hpPos
    have hInvLe : p⁻¹ ≤ (1 / 2 : ℝ) := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    have hEq : 1 / p - 1 / (2 * p) = (1 / 2 : ℝ) * p⁻¹ := by ring
    rw [hEq]
    nlinarith
  linarith

private lemma robin_exponent_proxy_plus_cost_le_benchmark
    {H p : ℝ} (hH : 2 ≤ H) (hp : 2 ≤ p) (a : ℕ) :
    (if a = 0 then 0 else 1 / p - (a : ℝ) * log p / (H * log H) - p⁻¹ ^ (a + 1)) +
        (if p ≤ H / 2 then min (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2) else 0) ≤
      (if p ≤ H then 1 / p - Real.log p / (H * Real.log H) else 0) := by
  have hpOne : 1 < p := by linarith
  have hHOne : 1 < H := by linarith
  have hLogP := Real.log_pos hpOne
  have hLogH := Real.log_pos hHOne
  have hCost : 0 ≤ Real.log p / (H * Real.log H) := by positivity
  have hPow : 0 ≤ p⁻¹ ^ (a + 1) := by positivity
  have hSigns := robin_prime_reference_atom_sign hpOne hHOne
  by_cases ha : a = 0
  · subst a
    rw [if_pos rfl, zero_add]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      exact (min_le_right _ _).trans (robin_absent_prime_cost hH hp hpHalf)
    · rw [if_neg hpHalf]
      split_ifs with hpFull
      · exact hSigns.1 hpFull
      · exact le_rfl
  · have haOne : 1 ≤ a := by omega
    have haReal : (1 : ℝ) ≤ a := by exact_mod_cast haOne
    rw [if_neg ha]
    have hMul : (a : ℝ) * Real.log p / (H * Real.log H) =
        (a : ℝ) * (Real.log p / (H * Real.log H)) := by ring
    rw [hMul]
    by_cases hpHalf : p ≤ H / 2
    · have hpFull : p ≤ H := by linarith
      rw [if_pos hpHalf, if_pos hpFull]
      by_cases haEq : a = 1
      · subst a
        norm_num
        linarith [min_le_right (Real.log p / (H * Real.log H)) (p ^ 2)⁻¹]
      · have haTwo : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        have hMin := min_le_left (Real.log p / (H * Real.log H)) (p⁻¹ ^ 2)
        nlinarith
    · rw [if_neg hpHalf, add_zero]
      by_cases hpFull : p ≤ H
      · rw [if_pos hpFull]; nlinarith
      · rw [if_neg hpFull]
        have hNeg := hSigns.2 (le_of_lt (lt_of_not_ge hpFull))
        nlinarith

private lemma robin_complete_exponent_proxy_bound
    {H : ℝ} (hH : 2 ≤ H) (a : ℕ → ℕ) (S : Finset ℕ)
    (hPrime : ∀ p ∈ S, Nat.Prime p)
    (hContains : ∀ p ∈ Nat.primesLE ⌊H⌋₊, p ∈ S) :
    (∑ p ∈ S, if a p = 0 then 0 else 1 / (p : ℝ) - (a p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (a p + 1)) +
        (∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log p / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2)) ≤
      ∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - Real.log p / (H * Real.log H)) := by
  classical
  have hHNonneg : 0 ≤ H := by linarith
  have hHalfNonneg : 0 ≤ H / 2 := by linarith
  have hSubset : Nat.primesLE ⌊H⌋₊ ⊆ S := hContains
  have hHalfSubset : Nat.primesLE ⌊H / 2⌋₊ ⊆ S :=
    (Nat.primesLE_mono (Nat.floor_mono (by linarith : H / 2 ≤ H))).trans hSubset
  have hSum := Finset.sum_le_sum (s := S) (fun p hp =>
    robin_exponent_proxy_plus_cost_le_benchmark (p := (p : ℝ)) hH
      (by exact_mod_cast (hPrime p hp).two_le) (a p))
  rw [Finset.sum_add_distrib] at hSum
  have hFilter (y : ℝ) (hy : 0 ≤ y) (hSub : Nat.primesLE ⌊y⌋₊ ⊆ S) :
      S.filter (fun p : ℕ => (p : ℝ) ≤ y) = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · intro hp; exact ⟨Nat.le_floor hp.2, hPrime p hp.1⟩
    · intro hp; exact ⟨hSub (Nat.mem_primesLE.mpr hp), (Nat.le_floor_iff hy).mp hp.1⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter,
    hFilter (H / 2) hHalfNonneg hHalfSubset, hFilter H hHNonneg hSubset] at hSum
  exact hSum

private lemma one_sub_prime_zpow_neg_pos {p : ℕ} (hp : 1 < (p : ℝ)) {j : ℕ} (hj : 0 < j) :
    0 < 1 - (p : ℝ) ^ (-(j : ℤ)) := by
  have hp_nonneg : 0 ≤ (p : ℝ) := le_of_lt (lt_trans zero_lt_one hp)
  have hpow_gt_one : 1 < (p : ℝ) ^ j := (one_lt_pow_iff_of_nonneg hp_nonneg hj.ne').mpr hp
  have hinv_lt_one : ((p : ℝ) ^ j)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt_one
  rw [zpow_neg, zpow_natCast]
  exact sub_pos.mpr hinv_lt_one

private lemma primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow
    {p k : ℕ} (hp : 1 < (p : ℝ)) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
      Real.log (((Finset.range (k + 1)).sum (fun i => (p : ℝ) ^ i)) / ((p : ℝ) ^ k)) := by
  have hA : 0 < 1 - (p : ℝ) ^ (-(k + 1 : ℤ)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hp (j := k + 1) (Nat.succ_pos k)
  have hB : 0 < 1 - (p : ℝ) ^ (-(1 : ℤ)) := by
    simpa using one_sub_prime_zpow_neg_pos (p := p) hp (j := 1) (by norm_num : 0 < 1)
  have hlog :
      (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ)))) =
        Real.log (((1 - (p : ℝ) ^ (-(k + 1 : ℤ))) / (1 - (p : ℝ) ^ (-(1 : ℤ))))) := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB)]; ring
  rw [hlog]
  apply congrArg Real.log
  have hp_pos : 0 < (p : ℝ) := lt_trans zero_lt_one hp
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hp1 : (p : ℝ) ≠ 1 := ne_of_gt hp
  have hz : (p : ℝ) ^ ((k : ℤ) + 1) = (p : ℝ) ^ (k + 1) := by simpa using zpow_natCast (p : ℝ) (k + 1)
  rw [geom_sum_eq hp1, zpow_neg, zpow_neg, hz]
  norm_num
  field_simp [hp0, hp1]
  ring

private lemma factorization_primeTowerTopCorrection_sum_eq_log_abundancy {n : ℕ} (hn : n ≠ 0) :
    n.factorization.sum
        (fun p k =>
          (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
      Real.log ((σ 1 n : ℝ) / n) := by
  classical
  let localGain : ℕ → ℝ := fun p =>
    ((Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i)) / ((p : ℝ) ^ n.factorization p)
  have hsum :
      n.factorization.sum
          (fun p k =>
            (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(k + 1 : ℤ))))) =
        ∑ p ∈ n.factorization.support, Real.log (localGain p) := by
    rw [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    exact primeTowerTopCorrection_zero_sub_eq_log_geom_div_pow (p := p) (k := n.factorization p)
      (by exact_mod_cast hpPrime.one_lt)
  have hlocal_ne : ∀ p ∈ n.factorization.support, localGain p ≠ 0 := by
    intro p hp
    have hpPrime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hpPrime.pos
    have hden : (p : ℝ) ^ n.factorization p ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
    have hnum_pos : 0 < (Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i) :=
      Finset.sum_pos (fun i _ => pow_pos hp_pos i) ⟨0, by simp⟩
    dsimp [localGain]
    exact div_ne_zero (ne_of_gt hnum_pos) hden
  rw [hsum, (Real.log_prod hlocal_ne).symm]
  apply congrArg Real.log
  have hsigma :
      (σ 1 n : ℝ) =
        ∏ p ∈ n.factorization.support,
          (Finset.range (n.factorization p + 1)).sum (fun i => (p : ℝ) ^ i) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (n := n) hn]
    simp [Nat.support_factorization]
  have hnprod : (n : ℝ) = ∏ p ∈ n.factorization.support, (p : ℝ) ^ n.factorization p := by
    have hNat : (∏ p ∈ n.factorization.support, p ^ n.factorization p) = n := by
      simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
    exact_mod_cast hNat.symm
  rw [hsigma, hnprod]
  dsimp [localGain]
  rw [Finset.prod_div_distrib]

private lemma robin_prime_factor_gain_le {p : ℕ} (hp : Nat.Prime p) (a : ℕ) :
    (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) - (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) ≤
      1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (a + 1) - (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
  have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hPow : (p : ℝ) ^ (-(a + 1 : ℤ)) = (p : ℝ)⁻¹ ^ (a + 1) := by
    rw [zpow_neg, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by omega, zpow_natCast, ← inv_pow]
  have hNext : 0 < 1 - (p : ℝ)⁻¹ ^ (a + 1) := by
    rw [← hPow]; exact one_sub_prime_zpow_neg_pos hpOne (by omega : 0 < a + 1)
  have hLog := Real.log_le_sub_one_of_pos hNext
  have hTop : (-Real.log (1 - (p : ℝ) ^ (-(a + 1 : ℤ)))) = -Real.log (1 - (p : ℝ)⁻¹ ^ (a + 1)) := by rw [hPow]
  have hZero : (-Real.log (1 - (p : ℝ) ^ (-(0 + 1 : ℤ)))) = -Real.log (1 - 1 / (p : ℝ)) := by norm_num [one_div]
  rw [hZero, hTop]
  linarith

private lemma robin_log_abundancy_le_actual_proxy {n : ℕ} (hn : n ≠ 0) (H : ℝ) :
    Real.log ((σ 1 n : ℝ) / n) ≤
      (∑ p ∈ n.factorization.support, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      (∑ p ∈ n.factorization.support,
        if n.factorization p = 0 then 0
        else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) +
      Real.log (n : ℝ) / (H * Real.log H) := by
  classical
  have hPrime (p : ℕ) (hp : p ∈ n.factorization.support) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
  have hGain := Finset.sum_le_sum (s := n.factorization.support)
    (fun p hp => robin_prime_factor_gain_le (hPrime p hp) (n.factorization p))
  have hGainEq := factorization_primeTowerTopCorrection_sum_eq_log_abundancy hn
  rw [Finsupp.sum] at hGainEq
  rw [hGainEq, Finset.sum_sub_distrib] at hGain
  rw [Finset.sum_neg_distrib]
  have hHeight : (∑ p ∈ n.factorization.support,
      (n.factorization p : ℝ) * Real.log p / (H * Real.log H)) =
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← Finset.sum_div, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  have hProxy : (∑ p ∈ n.factorization.support,
      if n.factorization p = 0 then 0
      else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) =
      (∑ p ∈ n.factorization.support, (1 / (p : ℝ) - (p : ℝ)⁻¹ ^ (n.factorization p + 1))) -
        Real.log (n : ℝ) / (H * Real.log H) := by
    rw [← hHeight, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hNe : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [if_neg hNe]
    ring
  linarith

end PrimeProxy

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3.H2 := by
  intro hCA hMid n hn h74500
  have h5040 : 5040 < n := by omega
  by_cases h5000 : log (n : ℝ) < 5000
  · by_cases hs : n.primeFactors.card ≤ 3
    · exact robin_le_three h5040 hs
    have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let e := (log (n : ℝ) * log (log n))⁻¹
    have lu := log_large h5040
    have pe : 0 < e := inv_pos.mpr (mul_pos (by linarith) (log_pos lu))
    have se : e ≤ (28 : ℝ)⁻¹ := epsilon_small hn
    have hlow_e : (5000 * log 5000)⁻¹ < e := by
      apply inv_strictAnti₀ (mul_pos (by linarith) (log_pos lu))
      exact mul_lt_mul h5000 (Real.log_lt_log (by linarith) h5000).le (log_pos lu) (by norm_num)
    obtain ⟨m, hm, hmax⟩ := exists_max_weight pe
    have hm' : 5040 < m := by
      by_contra small
      push Not at small
      exact (witness_beats hm small se).not_ge (hmax 55440 (by decide))
    have pm : (0 : ℝ) < m := by exact_mod_cast hm
    have rm : (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m) := by
      by_cases ms : m.primeFactors.card ≤ 3
      · exact robin_le_three hm' ms
      · exact hCA m hm' (by omega) (fun p hp => prime_factor_lt_5000 hm hlow_e hmax hp)
          ⟨e, hlow_e, by simpa only [one_div] using se, hmax⟩
    have lift : ((σ 1 n : ℝ) / (n : ℝ) / (n : ℝ) ^ e) < exp eulerMascheroniConstant * (log (log n) / (n : ℝ) ^ e) := calc
      ((σ 1 n : ℝ) / (n : ℝ) / (n : ℝ) ^ e) ≤ ((σ 1 m : ℝ) / (m : ℝ) / (m : ℝ) ^ e) := hmax n (by omega)
      _ < exp eulerMascheroniConstant * (log (log m) / (m : ℝ) ^ e) := by
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (rpow_pos_of_pos pm _), div_lt_iff₀ pm]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (tangent_ratios pn pm lu (log_large hm')) (exp_pos _).le
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (rpow_pos_of_pos pn _), div_lt_iff₀ pn] at lift
    linarith
  · push Not at h5000
    let H := log (n : ℝ)
    have hh : 2 ≤ H := by linarith
    let S := n.factorization.support ∪ Nat.primesLE ⌊H⌋₊
    have primes (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
      Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    have sp (p : ℕ) (hp : p ∈ S) : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h
      · exact primes p h
      · exact Nat.prime_of_mem_primesLE h
    have inc : n.factorization.support ⊆ S := Finset.subset_union_left
    have hproxy := robin_complete_exponent_proxy_bound hh n.factorization S sp
      (fun _ => Finset.mem_union_right _)
    have heq :
        (∑ p ∈ n.factorization.support,
          if n.factorization p = 0 then 0
          else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1)) =
        ∑ p ∈ S,
          if n.factorization p = 0 then 0
          else 1 / (p : ℝ) - (n.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (n.factorization p + 1) := by
      apply Finset.sum_subset inc
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, if_pos rfl]
    rw [← heq] at hproxy
    have ha := robin_log_abundancy_le_actual_proxy (n := n) (by omega) H
    have hmid := hMid H h5000 h74500 _ primes
    have hlog_lt : log ((σ 1 n : ℝ) / n) < eulerMascheroniConstant + log (log H) := by
      change _ ≤ _ + _ + H / (H * log H) at ha
      linarith only [ha, hproxy, hmid]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hσpos : (0 : ℝ) < σ 1 n := by
      have : 0 < σ 1 n := by rw [ArithmeticFunction.sigma_pos_iff]; omega
      exact_mod_cast this
    have hlog1 : 1 < log (n : ℝ) := by linarith
    have hlt := exp_lt_exp.mpr hlog_lt
    rw [exp_log (div_pos hσpos hn0), exp_add, exp_log (log_pos hlog1)] at hlt
    rw [div_lt_iff₀ hn0] at hlt
    simpa only [mul_assoc, mul_comm (log (log n)) (n : ℝ)] using hlt

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R3_H2_R1
