import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 of RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1.R1.H3.

Splits the bounded colossally abundant Robin regime `5040 < m`, `log m ≤ exp 30` at `log m = 1000000`:
* Below `1000000`: unconditional finite colossally abundant range (`H1`).
* From `1000000` to `exp 30`: proves unconditionally inside this file the prime-benchmark
  exponent-proxy reduction, the explicit scalar lower bound at separation constant `12 / 5`,
  the prime-sum split at `s = sqrt (2 * H)`, and the finite Abel-summation tail split for the
  second Chebyshev theta weight, leaving:
  - `H2`: conditional upper estimate for the finite prime benchmark for `1000000 ≤ H` with constant `12 / 5`;
  - `H3`: conditional lower tail estimate for the second theta weight for `366 ≤ s`;
  - `H4`: conditional upper tail estimate for the second theta weight for `2 ≤ b`.

Portions adapted under Apache-2.0 from kimihiro64/Robin1984 (e3697139babfe0f6cc7a76a08bf41a92aa7a2978)
and existing OMA formalizations.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1

open Real Finset MeasureTheory Set
open scoped ArithmeticFunction.sigma

/-- Unconditional Robin inequality at colossally abundant extremal integers `5040 < m` with `log m < 1000000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → log (m : ℝ) < 1000000 →
    4 ≤ m.primeFactors.card →
    (∃ e : ℝ, 0 < e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

/-- Conditional upper estimate for the finite prime benchmark for `1000000 ≤ H` with constant `12 / 5`. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 1000000 ≤ H →
    ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) →
      (∑ p ∈ T, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) +
        H / (H * log H) <
        eulerMascheroniConstant + log (log H) +
          (12 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

/-- Lower tail estimate for the second theta weight under RH for `366 ≤ s`. -/
def H3 : Prop :=
  RiemannHypothesis → ∀ s : ℝ, 366 ≤ s →
    2 * s ^ (-(1 : ℝ)) * (log s)⁻¹ - s ^ (-(1 : ℝ)) * ((log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (log s)⁻¹ -
      log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (log s)⁻¹ ≤
      (∫ t in Set.Ioi s, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t)

/-- Upper tail estimate for the second theta weight under RH for `2 ≤ b`. -/
def H4 : Prop :=
  RiemannHypothesis → ∀ b : ℝ, 2 ≤ b →
    (∫ t in Set.Ioi b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) ≤
      2 * b ^ (-(1 : ℝ)) * (log b)⁻¹ +
        (Real.eulerMascheroniConstant + 2 - log (4 * Real.pi)) *
          (b ^ ((1 / 2 : ℝ) - 2) * (log b)⁻¹ * (2 + (log b)⁻¹ + 4 / (3 * (log b) ^ 2)))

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

section ScalarBound

private lemma q1 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma q2 : (253 / 100 : ℝ) ≤ Real.log (4 * Real.pi) := by
  have hSmall := Real.sum_range_le_log_div (x := (57 / 257 : ℝ)) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hSmall
  have hArg : (8 : ℝ) * (157 / 100) ≤ 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 8 * (157 / 100)) hArg
  rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by norm_num : (157 / 100 : ℝ) ≠ 0)] at hLog
  have hEight : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  rw [hEight] at hLog
  linarith [q1]

set_option maxRecDepth 2048 in
private lemma q3 : (harmonic 256 : ℝ) ≤ (15311 / 2500 : ℝ) := by
  have hRat : harmonic 256 ≤ (15311 / 2500 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hCast : (harmonic 256 : ℝ) ≤ ((15311 / 2500 : ℚ) : ℝ) := Rat.cast_mono hRat
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hCast
  exact hCast

private lemma q4 :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) ≤ (1 / 20 : ℝ) := by
  have hGamma := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  change Real.eulerMascheroniConstant < (harmonic 256 : ℝ) - Real.log (256 : ℝ) at hGamma
  have hLog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  rw [hLog256] at hGamma
  linarith [q3, q1, q2]

private lemma q5 : Real.log 2 ≤ (69315 / 100000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma log_ten_lower : (23025 / 10000 : ℝ) ≤ Real.log 10 := by
  have hLow := Real.sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hLow
  have hTen : Real.log (10 : ℝ) = 3 * Real.log 2 + Real.log (5 / 4) := by
    rw [show (10 : ℝ) = 2 ^ 3 * (5 / 4) by norm_num,
      Real.log_mul (by norm_num : (2 : ℝ) ^ 3 ≠ 0) (by norm_num : (5 / 4 : ℝ) ≠ 0), Real.log_pow]
    norm_num
  linarith [q1]

private lemma log_1e6_lower : (2763 / 200 : ℝ) ≤ Real.log 1000000 := by
  have hEq : Real.log (1000000 : ℝ) = 6 * Real.log 10 := by
    rw [show (1000000 : ℝ) = 10 ^ 6 by norm_num, Real.log_pow]
    norm_num
  linarith [log_ten_lower]

private lemma q6 : Real.log (2 * Real.pi) ≤ (46 / 25 : ℝ) := by
  have hSeries := Real.log_div_le_sum_range_add (x := (1651 / 2276 : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hSeries
  have hArg : 2 * Real.pi ≤ (3927 / 625 : ℝ) := by linarith [Real.pi_lt_d4]
  have hLog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hArg
  linarith

private lemma q7 {x b : ℝ} {a d : ℕ} (hx : 0 < x) (hb : 0 ≤ b) (hd : 0 < d)
    (h : 1 ≤ b ^ d * x ^ a) : x ^ (-((a : ℝ) / (d : ℝ))) ≤ b := by
  have hdPos : (0 : ℝ) < d := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le _) hb hdPos).mp
  rw [← Real.rpow_mul hx.le]
  have hExp : (-((a : ℝ) / (d : ℝ))) * (d : ℝ) = -(a : ℝ) := by field_simp
  rw [hExp, Real.rpow_neg hx.le, Real.rpow_natCast, Real.rpow_natCast]
  have hPos := pow_pos hx a
  have hCancel : (x ^ a)⁻¹ * x ^ a = 1 := by field_simp
  nlinarith

private lemma q10 {H : ℝ} (hH : 1000000 ≤ H) :
    (2763 / 200 : ℝ) ≤ Real.log H ∧
      H ^ (-(1 / 4 : ℝ)) ≤ (317 / 10000 : ℝ) ∧
      H ^ (-(1 / 2 : ℝ)) ≤ (1 / 1000 : ℝ) := by
  have hHPos : 0 < H := by linarith
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 1000000) hH
  have hQuarter := q7 (a := 1) (d := 4) (b := (317 / 10000 : ℝ))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  have hHalf := q7 (a := 1) (d := 2) (b := (1 / 1000 : ℝ))
    hHPos (by norm_num) (by omega) (by norm_num; linarith)
  norm_num at hQuarter hHalf
  exact ⟨log_1e6_lower.trans hLog, hQuarter, hHalf⟩

private lemma q11 : (7071 / 5000 : ℝ) ≤ Real.sqrt 2 := by
  have hSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hNonneg := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

private lemma q12 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (119 / 100 : ℝ) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [Real.rpow_natCast]

private noncomputable def q13 (n : ℕ) (x : ℝ) : ℝ :=
  (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
    (x ^ ((1 / 2 : ℝ) - (n : ℝ)) * (Real.log x)⁻¹ *
      ((n : ℝ) + (Real.log x)⁻¹ +
        4 * (((2 * n - 1 : ℕ) : ℝ) * (Real.log x) ^ 2)⁻¹))

private lemma q14 {H : ℝ} (hH : 1000000 ≤ H) :
    (952 / 1000 : ℝ) ≤ Real.log H / (Real.log H + Real.log 2) ∧
      Real.log H / (Real.log H + Real.log 2) ≤ 1 ∧
      (Real.log H + Real.log 2)⁻¹ ≤ (69 / 1000 : ℝ) ∧
      Real.log H / (Real.log H - Real.log 2) ≤ (1053 / 1000 : ℝ) := by
  have hL := (q10 hH).1
  have hTwoLower : (69314 / 100000 : ℝ) ≤ Real.log 2 := q1
  have hTwoUpper : Real.log 2 ≤ (69315 / 100000 : ℝ) := q5
  have hPlus : 0 < Real.log H + Real.log 2 := by linarith
  have hMinus : 0 < Real.log H - Real.log 2 := by linarith
  have hUeq : (Real.log H / (Real.log H + Real.log 2)) * (Real.log H + Real.log 2) = Real.log H := by field_simp
  have hWeq : (Real.log H / (Real.log H - Real.log 2)) * (Real.log H - Real.log 2) = Real.log H := by field_simp
  have hUlo : (952 / 1000 : ℝ) ≤ Real.log H / (Real.log H + Real.log 2) := by nlinarith
  have hUhi : Real.log H / (Real.log H + Real.log 2) ≤ 1 := (div_le_one hPlus).mpr (by linarith)
  have hV := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000 / 69)
    (show (1000 / 69 : ℝ) ≤ Real.log H + Real.log 2 by linarith)
  norm_num only [one_div, inv_div, inv_inv] at hV
  have hW : Real.log H / (Real.log H - Real.log 2) ≤ (1053 / 1000 : ℝ) := by nlinarith
  exact ⟨hUlo, hUhi, hV, hW⟩

private noncomputable def q16 (H : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
      (1 - (Real.log H + Real.log 2)⁻¹) -
    (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * H ^ (-(1 / 4 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    Real.log (2 * Real.pi) * H ^ (-(1 / 2 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) -
    4 * H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) -
    (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) *
      (Real.log H / (Real.log H - Real.log 2)) *
      (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2)

private lemma q17 {H : ℝ} (hH : 1000000 ≤ H) : (12 / 5 : ℝ) ≤ q16 H := by
  have hHPos : 0 < H := by linarith
  have hData := q10 hH
  have hRatios := q14 hH
  have hLogTwoPos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hLogHPos : 0 < Real.log H := by linarith [hData.1]
  have hU : 0 ≤ Real.log H / (Real.log H + Real.log 2) := by positivity
  have hW : 0 ≤ Real.log H / (Real.log H - Real.log 2) := by
    have hMinus : 0 < Real.log H - Real.log 2 := by linarith [hData.1, q5]
    positivity
  have hMain : 2 * (7071 / 5000 : ℝ) * (952 / 1000 : ℝ) * (1 - (69 / 1000 : ℝ)) ≤
      2 * Real.sqrt 2 * (Real.log H / (Real.log H + Real.log 2)) *
        (1 - (Real.log H + Real.log 2)⁻¹) := by
    have hOne := mul_le_mul_of_nonneg_left q11 (by norm_num : (0 : ℝ) ≤ 2)
    have hTwo := mul_le_mul hOne hRatios.1 (by norm_num : (0 : ℝ) ≤ 952 / 1000)
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
    exact mul_le_mul hTwo (sub_le_sub_left hRatios.2.2.1 1)
      (by norm_num : (0 : ℝ) ≤ 1 - 69 / 1000) (by positivity)
  have hQ_u : H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (317 / 10000 : ℝ) := by
    calc _ ≤ (317 / 10000 : ℝ) * 1 := mul_le_mul hData.2.1 hRatios.2.1 hU (by norm_num)
      _ = _ := by ring
  have hH_u : H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2)) ≤ (1 / 1000 : ℝ) := by
    calc _ ≤ (1 / 1000 : ℝ) * 1 := mul_le_mul hData.2.2 hRatios.2.1 hU (by norm_num)
      _ = _ := by ring
  have hH_w : H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) ≤ (1053 / 1000000 : ℝ) := by
    calc _ ≤ (1 / 1000 : ℝ) * (1053 / 1000 : ℝ) := mul_le_mul hData.2.2 hRatios.2.2.2 hW (by norm_num)
      _ = _ := by norm_num
  have hRoot : (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) * H ^ (-(1 / 4 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) ≤
        (9 / 4 : ℝ) * (119 / 100 : ℝ) * (317 / 10000 : ℝ) := by
    calc _ = (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
          (H ^ (-(1 / 4 : ℝ)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ ≤ _ := by
        have hCoeff : (9 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (9 / 4 : ℝ) * (119 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left q12 (by norm_num)
        exact mul_le_mul hCoeff hQ_u (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU) (by positivity)
  have hPi : Real.log (2 * Real.pi) * H ^ (-(1 / 2 : ℝ)) *
      (Real.log H / (Real.log H + Real.log 2)) ≤ (46 / 25 : ℝ) * (1 / 1000 : ℝ) := by
    calc _ = Real.log (2 * Real.pi) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H + Real.log 2))) := by ring
      _ ≤ _ := mul_le_mul q6 hH_u (mul_nonneg (Real.rpow_nonneg hHPos.le _) hU) (by norm_num)
  have hFar : 4 * H ^ (-(1 / 2 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) ≤
      4 * (1053 / 1000000 : ℝ) := by nlinarith [hH_w]
  have hSqrtUpper : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    have hSquare := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hNonneg := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hInvH : H ^ (-(1 : ℝ)) ≤ (1 / 1000000 : ℝ) := by
    rw [Real.rpow_neg_one]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000) hH
  have hQMinus : (Real.log H - Real.log 2)⁻¹ ≤ (1 / 13 : ℝ) := by
    have hDen : (13 : ℝ) ≤ Real.log H - Real.log 2 := by nlinarith [hData.1, q5]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 13) hDen
    norm_num only [one_div, inv_div, inv_inv] at h
    exact h
  have hQMinusNonneg : 0 ≤ (Real.log H - Real.log 2)⁻¹ := inv_nonneg.mpr (by nlinarith [hData.1, q5])
  have hQMinusSq : ((Real.log H - Real.log 2)⁻¹) ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by
    nlinarith [mul_self_le_mul_self hQMinusNonneg hQMinus]
  have hTailPoly : 2 + (Real.log H - Real.log 2)⁻¹ +
      (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2 ≤ (211 / 100 : ℝ) := by nlinarith
  have hTailPolyNonneg : 0 ≤ 2 + (Real.log H - Real.log 2)⁻¹ +
      (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2 := by positivity
  have hInvHNonneg : 0 ≤ H ^ (-(1 : ℝ)) := Real.rpow_nonneg hHPos.le (-(1 : ℝ))
  have hTail :
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) * (Real.log H / (Real.log H - Real.log 2)) *
        (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2) ≤
          (1 / 10000 : ℝ) := by
    have hFirst := mul_le_mul_of_nonneg_right q4
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2) hInvHNonneg) hW) hTailPolyNonneg)
    have hSqrtFactor : (1 / 20 : ℝ) * (2 * Real.sqrt 2) ≤ (1 / 20 : ℝ) * (2 * (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtUpper (by norm_num)) (by norm_num)
    have hWithH := mul_le_mul hSqrtFactor hInvH hInvHNonneg (by positivity)
    have hWithW := mul_le_mul hWithH hRatios.2.2.2 hW (by positivity)
    have hWithPoly := mul_le_mul hWithW hTailPoly hTailPolyNonneg (by positivity)
    calc _ ≤ (1 / 20 : ℝ) * (2 * Real.sqrt 2) * H ^ (-(1 : ℝ)) *
          (Real.log H / (Real.log H - Real.log 2)) *
          (2 + (Real.log H - Real.log 2)⁻¹ + (4 / 3 : ℝ) * ((Real.log H - Real.log 2)⁻¹) ^ 2) := by
            simpa only [mul_assoc] using hFirst
      _ ≤ (1 / 20 : ℝ) * (2 * (3 / 2 : ℝ)) * (1 / 1000000 : ℝ) * (1053 / 1000 : ℝ) * (211 / 100 : ℝ) := hWithPoly
      _ ≤ _ := by norm_num
  unfold q16
  nlinarith

private lemma q18 {H : ℝ} (hH : 1000000 ≤ H) :
    (let s := Real.sqrt (2 * H)
     let b := H / 2
     2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
       s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
       (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
       Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
       2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ -
       q13 2 b) =
      (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) * q16 H := by
  have hHPos : 0 < H := by linarith
  have hLogHPos : 0 < Real.log H := Real.log_pos (by linarith)
  have hPlus : Real.log H + Real.log 2 ≠ 0 := by positivity
  have hMinus : Real.log H - Real.log 2 ≠ 0 := by
    have hL := (q10 hH).1
    have hU := q5
    linarith
  have hRootPow (r : ℝ) : (Real.sqrt (2 * H)) ^ r = (2 : ℝ) ^ (r / 2) * H ^ (r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ 2 * H by linarith),
      show (1 / 2 : ℝ) * r = r / 2 by ring, Real.mul_rpow (by norm_num) hHPos.le]
  have hHalfTwo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp
    nlinarith
  have hQuarterTwo : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) / 2 := by
    have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (1 / 4 : ℝ) (-1 : ℝ)
    norm_num at h
    linarith
  have hThreeQuarter : H ^ (-(3 / 4 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hFull : H ^ (-(1 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hThreeFull : H ^ (-(3 / 2 : ℝ)) = H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hHPos]; norm_num
  have hOne : (Real.sqrt (2 * H)) ^ (-(1 : ℝ)) = (Real.sqrt 2 / 2) * H ^ (-(1 / 2 : ℝ)) := by
    have h := hRootPow (-1)
    rw [show (-1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, hHalfTwo] at h
    exact h
  have hThree : (Real.sqrt (2 * H)) ^ (-(3 / 2 : ℝ)) =
      ((2 : ℝ) ^ (1 / 4 : ℝ) / 2) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 4 : ℝ))) := by
    have h := hRootPow (-(3 / 2 : ℝ))
    rw [show (-(3 / 2 : ℝ)) / 2 = -(3 / 4 : ℝ) by norm_num, hQuarterTwo, hThreeQuarter] at h
    exact h
  have hTwo : (Real.sqrt (2 * H)) ^ (-(2 : ℝ)) = (1 / 2 : ℝ) * H ^ (-(1 : ℝ)) := by
    have h := hRootPow (-2)
    norm_num at h
    norm_num
    exact h
  have hB : (H / 2) ^ (-(1 : ℝ)) = 2 * H ^ (-(1 : ℝ)) := by
    rw [Real.div_rpow hHPos.le (by norm_num)]; norm_num; ring
  have hTwoScaled : (Real.sqrt (2 * H)) ^ (-(2 : ℝ)) =
      (1 / 2 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ))) := by rw [hTwo, hFull]
  have hBScaled : (H / 2) ^ (-(1 : ℝ)) =
      2 * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ))) := by rw [hB, hFull]
  have hTwoThree : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt 2 / 4 := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2 : ℝ) + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), hHalfTwo]
    norm_num; ring
  have hBThree : (H / 2) ^ (-(3 / 2 : ℝ)) =
      (2 * Real.sqrt 2) * (H ^ (-(1 / 2 : ℝ)) * H ^ (-(1 : ℝ))) := by
    rw [Real.div_rpow hHPos.le (by norm_num), hTwoThree, hThreeFull]
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hPos := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp
    nlinarith
  have hLogS : Real.log (Real.sqrt (2 * H)) = (1 / 2 : ℝ) * (Real.log H + Real.log 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (show 0 < 2 * H by linarith),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hHPos.ne']
    ring
  have hLogB : Real.log (H / 2) = Real.log H - Real.log 2 := Real.log_div hHPos.ne' (by norm_num)
  have hScalar : q13 2 (H / 2) =
      (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
        ((H / 2) ^ (-(3 / 2 : ℝ)) * (Real.log (H / 2))⁻¹ *
          (2 + (Real.log (H / 2))⁻¹ + 4 * (3 * (Real.log (H / 2)) ^ 2)⁻¹)) := by
    unfold q13; norm_num
  dsimp only
  rw [hScalar, hOne, hThree, hTwoScaled, hBScaled, hBThree, hLogS, hLogB]
  unfold q16
  field_simp [hLogHPos.ne', hPlus, hMinus]
  ring

private lemma scalar_lower {H : ℝ} (hH : 1000000 ≤ H) :
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
    let L := 2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
      s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err
    (12 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤ L := by
  have hpos : 0 < H := by linarith
  have hlog : 0 < log H := log_pos (by linarith)
  have hscale : 0 ≤ H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹ := by positivity
  have h := mul_le_mul_of_nonneg_right (q17 hH) hscale
  have norm := q18 hH
  dsimp only at norm
  rw [mul_comm (q16 H), ← norm] at h
  simpa only [q13, Nat.cast_ofNat, Nat.reduceMul, Nat.reduceSub, Nat.cast_one, div_eq_mul_inv] using h

end ScalarBound

section PrimeSplitAndAbel

private lemma prime_min_split {H s b : ℝ} (hH : 1 < H) (hs : 1 < s) (hsb : s ≤ b)
    (hD : H * log H ≤ s ^ 2 * log s) :
    Chebyshev.theta s / (s ^ 2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊b⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2) := by
  have hS := Real.log_pos hs
  have key (p : ℕ) (hp : p.Prime) : log p / (s ^ 2 * log s) ≤ log p / (H * log H) ∧
      ((p : ℝ) ≤ s → log p / (s ^ 2 * log s) ≤ (p : ℝ)⁻¹ ^ 2) ∧
      (s ≤ p → (p : ℝ)⁻¹ ^ 2 ≤ log p / (s ^ 2 * log s)) := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hl := Real.log_pos h1
    refine ⟨div_le_div_of_nonneg_left hl.le (mul_pos (by linarith) (Real.log_pos hH)) hD,
      fun h => ?_, fun h => ?_⟩
    · rw [div_le_iff₀ (by positivity), inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) h 2) (Real.log_le_log (by linarith) h)
        hl.le (by positivity)]
    · rw [le_div_iff₀ (by positivity), inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul (pow_le_pow_left₀ (by linarith) h 2) (Real.log_le_log (by linarith) h)
        hS.le (by positivity)]
  rw [Chebyshev.theta_eq_sum_primesLE, sum_div,
    ← sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hsb))]
  have hI : Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊s⌋₊ = (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime <;> simp [Nat.mem_primesLE, hp] <;> omega
  rw [hI]
  refine (add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => ?_)).trans (add_comm _ _).le
  · have hp' := Nat.prime_of_mem_primesLE hp
    exact le_min (key p hp').1
      ((key p hp').2.1 ((Nat.le_floor_iff (by linarith)).1 (Nat.le_of_mem_primesLE hp)))
  · obtain ⟨hp, hp'⟩ := mem_filter.1 hp
    exact le_min (((key p hp').2.2 ((Nat.floor_lt (by linarith)).1 (mem_Ioc.1 hp).1).le).trans
      (key p hp').1) le_rfl

private lemma abel_identity {s b : ℝ} (hs : 1 < s) (hsb : s ≤ b) :
    Chebyshev.theta s / (s ^ 2 * log s) +
      (∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2) =
    Chebyshev.theta b / (b ^ 2 * log b) +
      (∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (t ^ 2 * log t)⁻¹)
        (-((2 * log t + 1) / (t ^ 3 * (log t) ^ 2))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * log t) (2 * t * log t + t ^ 2 * t⁻¹) t :=
      ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht0)).congr_deriv (by norm_num)
    have h2 := h1.inv (mul_ne_zero (pow_ne_zero 2 ht0) hl)
    refine h2.congr_deriv ?_
    field_simp
  have hdiff : ∀ t ∈ Set.Icc s b, DifferentiableAt ℝ (fun t : ℝ => (t ^ 2 * log t)⁻¹) t :=
    fun t ht => (hderiv t (lt_of_lt_of_le hs ht.1)).differentiableAt
  have hcont : ContinuousOn (fun t : ℝ => -((2 * log t + 1) / (t ^ 3 * (log t) ^ 2))) (Set.Icc s b) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hs ht.1
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht1).ne'
    have : t ^ 3 * (log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht0) (pow_ne_zero 2 hl)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hint : IntegrableOn (deriv fun t : ℝ => (t ^ 2 * log t)⁻¹) (Set.Icc s b) := by
    refine (hcont.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact (hderiv t (lt_of_lt_of_le hs ht.1)).deriv.symm
  have key := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ => if n.Prime then log (n : ℝ) else 0) hs0 hsb hdiff hint
  have hθ : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then log (k : ℝ) else 0) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp only [hθ] at key
  have hsum : ∑ k ∈ Finset.Ioc ⌊s⌋₊ ⌊b⌋₊, ((k : ℝ) ^ 2 * log (k : ℝ))⁻¹ * (if k.Prime then log (k : ℝ) else 0)
      = ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
      have hl : log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
    · simp
  rw [hsum] at key
  have hI : ∫ t in Set.Ioc s b, deriv (fun t : ℝ => (t ^ 2 * log t)⁻¹) t * Chebyshev.theta t
      = -∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := (hderiv t (lt_trans hs ht.1)).deriv
    simp only [this]
    ring
  rw [hI] at key
  rw [key]
  simp only [div_eq_mul_inv]
  ring

private lemma tail_split {s b : ℝ} (hs : 366 ≤ s) (hsb : s ≤ b) :
    (∫ t in Set.Ioi s, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioi b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) =
      (∫ t in Set.Ioc s b, ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t) := by
  let f (t : ℝ) := ((2 * log t + 1) / (t ^ 3 * (log t) ^ 2)) * Chebyshev.theta t
  have bound := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := s) (by linarith)
  have hf : IntegrableOn f (Set.Ioi s) := by
    apply (bound.const_mul (3 * log 4)).mono'
    · have htheta := Chebyshev.theta_mono.measurable
      have hm : Measurable f := by dsimp [f]; fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ts : s < t := ht
      have ht0 : 0 < t := by linarith
      have hl : 1 ≤ log t := by
        rw [Real.le_log_iff_exp_le ht0]
        linarith [Real.exp_one_lt_d9]
      have hθ := Chebyshev.theta_le_log4_mul_x ht0.le
      have hθ0 := Chebyshev.theta_nonneg t
      have hK : 0 ≤ (2 * log t + 1) / (t ^ 3 * (log t) ^ 2) := div_nonneg (by linarith) (by positivity)
      have hK' : (2 * log t + 1) / (t ^ 3 * (log t) ^ 2) ≤ 3 / t ^ 3 := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_nonneg (show 0 ≤ t ^ 3 by positivity)
          (show 0 ≤ 3 * (log t) ^ 2 - (2 * log t + 1) by nlinarith [sq_nonneg (log t - 1)])]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK hθ0)]
      calc _ ≤ (3 / t ^ 3) * (log 4 * t) := mul_le_mul hK' hθ hθ0 (by positivity)
           _ = (3 * log 4) * t ^ (-2 : ℝ) := by
             rw [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [Real.rpow_neg ht0.le]; norm_num]
             field_simp
  simpa only [intervalIntegral.integral_of_le hsb] using intervalIntegral.integral_Ioi_sub_Ioi hf hsb

end PrimeSplitAndAbel

theorem main : H1 → H2 → H3 → H4 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1.H3 := by
  intro hSmall hUpper hLo hHi hRH m hm5040 _hlogle hcard hCA
  by_cases hcut : log (m : ℝ) < 1000000
  · exact hSmall m hm5040 hcut hcard hCA
  · push Not at hcut
    let H := log (m : ℝ)
    have hH : 1000000 ≤ H := hcut
    have hh : 2 ≤ H := by linarith
    have hs := Real.sq_sqrt (show 0 ≤ 2 * H by linarith)
    have hnon := Real.sqrt_nonneg (2 * H)
    have hlower_s : 366 ≤ Real.sqrt (2 * H) := by nlinarith
    have hupper_s : Real.sqrt (2 * H) ≤ H / 2 := by
      nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 8 by linarith)]
    have hlog_s : log (Real.sqrt (2 * H)) = (log 2 + log H) / 2 := by
      rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have hden : H * log H ≤ Real.sqrt (2 * H) ^ 2 * log (Real.sqrt (2 * H)) := by
      rw [hs, hlog_s]
      nlinarith [mul_nonneg (show 0 ≤ H by linarith) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    have hThetaPos : 0 ≤ Chebyshev.theta (H / 2) / ((H / 2) ^ 2 * log (H / 2)) :=
      div_nonneg (Chebyshev.theta_nonneg _) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith)))
    have hAnalytic :
        (let s := Real.sqrt (2 * H)
         let b := H / 2
         let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
           (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
             (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
         2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
           s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
           (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
           Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
           2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err) ≤
          Chebyshev.theta (Real.sqrt (2 * H)) / (Real.sqrt (2 * H) ^ 2 * Real.log (Real.sqrt (2 * H))) +
            ∑ p ∈ (Finset.Ioc ⌊Real.sqrt (2 * H)⌋₊ ⌊H / 2⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 := by
      dsimp only
      rw [abel_identity (by linarith) hupper_s, ← tail_split hlower_s hupper_s]
      linarith only [hThetaPos, hLo hRH _ hlower_s, hHi hRH (H / 2) (by linarith)]
    have hLower :
        (12 / 5 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹) ≤
          ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (log p / (H * log H)) ((p : ℝ)⁻¹ ^ 2) :=
      (scalar_lower hH).trans (hAnalytic.trans (prime_min_split (by linarith) (by linarith) hupper_s hden))
    let S := m.factorization.support ∪ Nat.primesLE ⌊H⌋₊
    have primes (p : ℕ) (hp : p ∈ m.factorization.support) : p.Prime :=
      Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    have sp (p : ℕ) (hp : p ∈ S) : p.Prime := by
      rcases Finset.mem_union.mp hp with h | h
      · exact primes p h
      · exact Nat.prime_of_mem_primesLE h
    have inc : m.factorization.support ⊆ S := Finset.subset_union_left
    have hproxy := robin_complete_exponent_proxy_bound hh m.factorization S sp
      (fun _ => Finset.mem_union_right _)
    have heq :
        (∑ p ∈ m.factorization.support,
          if m.factorization p = 0 then 0
          else 1 / (p : ℝ) - (m.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (m.factorization p + 1)) =
        ∑ p ∈ S,
          if m.factorization p = 0 then 0
          else 1 / (p : ℝ) - (m.factorization p : ℝ) * log p / (H * log H) - (p : ℝ)⁻¹ ^ (m.factorization p + 1) := by
      apply Finset.sum_subset inc
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, if_pos rfl]
    rw [← heq] at hproxy
    have ha := robin_log_abundancy_le_actual_proxy (n := m) (by omega) H
    have hm := hUpper hRH H hH _ primes
    have hlog_lt : log ((σ 1 m : ℝ) / m) < eulerMascheroniConstant + log (log H) := by
      change _ ≤ _ + _ + H / (H * log H) at ha
      linarith only [ha, hproxy, hm, hLower]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hσpos : (0 : ℝ) < σ 1 m := by
      have : 0 < σ 1 m := by rw [ArithmeticFunction.sigma_pos_iff]; omega
      exact_mod_cast this
    have hlog1 : 1 < log (m : ℝ) := by linarith
    have hlt := exp_lt_exp.mpr hlog_lt
    rw [exp_log (div_pos hσpos hm0), exp_add, exp_log (log_pos hlog1)] at hlt
    rw [div_lt_iff₀ hm0] at hlt
    simpa only [mul_assoc, mul_comm (log (log m)) (m : ℝ)] using hlt

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1
