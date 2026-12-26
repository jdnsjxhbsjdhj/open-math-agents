import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-!
Return from a uniform von Mangoldt prefix bound to prime counts.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)
private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)
private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]
private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp
private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]
private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem fouvryTau_pow_pointwise (k r : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) :
    (fouvryTau k n : ℝ) ^ r ≤
      (n : ℝ) * (1 + Real.log n) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, (fouvryTau k m : ℝ) ^ r :=
      single_le_sum (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_pow_le_real (r := r) hk (show (1 : ℝ) ≤ n by exact_mod_cast hn)
theorem eventually_divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := 2 ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ (K + r)) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (K + r : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K * 5 ^ r)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧
      2 ^ K * 5 ^ r * Real.log x ^ (K + r) ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * 5 ^ r * Real.log x ^ (K + r)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hm := fouvryTau_pow_pointwise 2 r (by norm_num) (by omega : 0 < n)
  rw [fouvryTau_two] at hm
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    ((n.divisors.card : ℝ) * (3 + 2 * Real.log n)) ^ r
      ≤ ((n : ℝ) * (1 + Real.log n) ^ K) * (3 + 2 * Real.log n) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ((n : ℝ) * (2 * Real.log n) ^ K) * (5 * Real.log n) ^ r := by
      gcongr <;> linarith
    _ = (n : ℝ) * (2 ^ K * 5 ^ r * Real.log n ^ (K + r)) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]
theorem divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (eventually_divisors_completion_loss hε))
  let C : ℝ := 1 + (N : ℝ) * (3 + 2 * N)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
    have hdiv : (n.divisors.card : ℝ) ≤ N :=
      (by exact_mod_cast Nat.card_divisors_le_self n : (n.divisors.card : ℝ) ≤ n).trans hnN
    have hlog : Real.log n ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    calc
      _ ≤ (N : ℝ) * (3 + 2 * N) := by
        gcongr
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1BTypeIIIAbelBoxes -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem complex_box_abel {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ) :
    (∑ n ∈ Ioc R Q, F n*W n) =
      (∑ n ∈ Ioc R Q, F n)*W Q +
        ∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ, sum_Ioc_succ_top hRQ, ih]
    ring
theorem complex_box_abel_norm_le {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ Icc R Q, ‖∑ n ∈ Ioc R k, F n‖ ≤ B) :
    ‖∑ n ∈ Ioc R Q, F n*W n‖ ≤
      B*(‖W Q‖ + ∑ k ∈ Ico R Q, ‖W k-W (k+1)‖) := by
  rw [complex_box_abel hRQ]
  calc
    _ ≤ ‖(∑ n ∈ Ioc R Q, F n)*W Q‖ +
        ‖∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1))‖ := norm_add_le _ _
    _ ≤ B*‖W Q‖ + ∑ k ∈ Ico R Q, B*‖W k-W (k+1)‖ := by
      simp only [norm_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h Q (mem_Icc.mpr ⟨hRQ, le_rfl⟩)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        obtain ⟨hkR,hkQ⟩ := mem_Ico.mp hk
        exact mul_le_mul_of_nonneg_right (h k (mem_Icc.mpr ⟨hkR,hkQ.le⟩)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]
end H1Tail.TypeIII
end
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x : ℝ) : ℝ := x / (log x)^2
theorem mem_shell_interval {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]
end
end H1ShellCounts
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- BombieriVinogradov.Definitions.WeightedBombieriVinogradov -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.Definitions -/
section
namespace BombieriVinogradov.PrimeCountingConversion
noncomputable def thetaGlobalNat (N : Nat) : Real :=
  Finset.sum (Finset.Icc 1 N) (fun n => if n.Prime then Real.log (n : Real) else 0)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerError -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem psiGlobal_eq_chebyshevPsi (N : Nat) :
    WeightedBombieriVinogradov.psiGlobal N = Chebyshev.psi (N : Real) := by
  unfold WeightedBombieriVinogradov.psiGlobal Chebyshev.psi
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem thetaGlobalNat_eq_chebyshevTheta (N : Nat) :
    thetaGlobalNat N = Chebyshev.theta (N : Real) := by
  unfold thetaGlobalNat Chebyshev.theta
  simp only [Nat.floor_natCast, Finset.sum_filter]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.GlobalPrimePowerError -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem global_primePower_error_bounds {N : Nat} (hN : 1 <= N) :
    And (0 <= WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N)
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N <=
        2 * Real.sqrt (N : Real) * Real.log (N : Real)) := by
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta]
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact And.intro (sub_nonneg.mpr (Chebyshev.theta_le_psi (N : Real)))
    (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
theorem mem_shellPrimes {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ shellPrimes x ↔ (x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x) ∧ p.Prime := by
  rw [shellPrimes, mem_filter, mem_shell_interval hx]
end
end H1Transfer
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
theorem rpow_chenAngle {x u : ℝ} {p : ℕ} (hx : 1 < x) (hu : 0 < u) (hp : 0 < p) :
    x^(u*chenAngle x u p) = (p : ℝ) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : log x*(u*chenAngle x u p) = log (p : ℝ) := by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
end
end H1AWu
end
/- H1RoughSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def shellPrimeDiscrepancy (x : ℝ) (d : ℕ) : ℝ :=
  (∑ p ∈ shellPrimes x, if (p+2) % d = 0 then (1 : ℝ) else 0) -
    (shellPrimes x).card / (d.totient : ℝ)
end
end H1Transfer
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
/- H1WuRootMarks -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
def bottom (x a : ℝ) := max (x^a) ((2*x)^(1/3 : ℝ))
theorem box_interval {x a b : ℝ} (hx : 1 < x) (hb : b ≤ 2/5) :
    box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime := by
  have hx₀ := zero_lt_one.trans hx
  have hbot : 0 ≤ bottom x a := le_max_of_le_left (rpow_nonneg hx₀.le _)
  have ht : 0 < (2*x)^(1/3 : ℝ) := by positivity
  have he : ((2*x)^(1/3 : ℝ))^3 = 2*x := by
    rw [← rpow_natCast,← rpow_mul (by positivity : 0 ≤ 2*x)]
    norm_num
  have hxb : x^b ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (by linarith : b ≤ 1)
  have h5 : (x^b)^5 ≤ x^2 := by
    rw [← rpow_natCast,← rpow_mul hx₀.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le hx.le (by push_cast; linarith)
  have htq {q : ℕ} (hq : q.Prime) : x^(markTime x q) = (q : ℝ) := by
    simpa only [one_mul,markTime] using rpow_chenAngle hx zero_lt_one hq.pos
  ext q
  rw [box,mem_filter,mem_filter,mem_Ioc,Nat.floor_lt hbot,Nat.le_floor_iff (rpow_nonneg hx₀.le _)]
  constructor
  · rintro ⟨hQ,ha,hb'⟩
    obtain ⟨hh,h₃,_⟩ := mem_filter.mp hQ
    have hq := (mem_filter.mp hh).2.1
    refine ⟨⟨max_lt ?_ ?_,?_⟩,hq⟩
    · exact (rpow_lt_rpow_of_exponent_lt hx ha).trans_eq (htq hq)
    · apply lt_of_not_ge
      intro h
      have h' := pow_le_pow_left₀ (Nat.cast_nonneg q) h 3
      linarith only [h',he,h₃]
    · exact (htq hq).symm.le.trans (rpow_le_rpow_of_exponent_le hx.le hb')
  · rintro ⟨⟨hlo,hhi⟩,hq⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hlo
    have h₃ : 2*x < (q : ℝ)^3 := he.symm.trans_lt (pow_lt_pow_left₀ h₂ ht.le (by decide))
    have h₅ := (pow_le_pow_left₀ (Nat.cast_nonneg q) hhi 5).trans h5
    have hN : q ≤ ⌊2*x+2⌋₊ := Nat.le_floor ((hhi.trans hxb).trans (by linarith))
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hN⟩,hq,
      by linarith only [h₃,hx₀],h₅.trans (pow_le_pow_left₀ hx₀.le (by linarith) _)⟩,h₃,h₅⟩,
      (rpow_lt_rpow_left_iff hx).mp (h₁.trans_eq (htq hq).symm),
      (rpow_le_rpow_left_iff hx).mp ((htq hq).le.trans hhi)⟩
end H1Tail.Uniform
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
end
end
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def OddSupport (f : ArithmeticFunction ℝ) : Prop :=
  ∃ P : Finset ℕ, 2 ∉ P ∧ PrimeSupported P f
theorem OddSupport.coprime {f : ArithmeticFunction ℝ} (h : OddSupport f) {n : ℕ}
    (hn : f n ≠ 0) : n.Coprime 2 := by
  obtain ⟨P,hP,hf⟩ := h
  have hn₀ : n ≠ 0 := fun he => hn (by simp [he])
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => hP
    (hf n hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn₀⟩))).symm
end H1Tail.Flow
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
def roughCoprimeWeight (P n : ℕ) : ℝ :=
  if n.Coprime P then 1 else 0
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBAdapter -/
section
noncomputable section
open Finset Filter
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
structure HardHBOriginalLogBox (Tag Short : Type*) where
  lo : Fin 3 → ℕ
  hi : Fin 3 → ℕ
  weak : Finset (Fin 3 × Fin 3)
  strict : Finset (Fin 3 × Fin 3)
  logAxis : Fin 3
  tags : Finset Tag
  mark : Tag → ℕ
  extra : Tag → ℕ
  sieve : Tag → ℕ
  sieveWeight : Tag → ℂ
  shorts : Finset Short
  shortProduct : Short → ℕ
  shortWeight : Short → ℂ
variable {Tag Short : Type*}
abbrev HardHBOrderSixShort (order : Fin 4) :=
  (Fin (order.val+3) → ℕ) × (Fin order.val → ℕ)
def hardHBOrderSixShortProduct {order : Fin 4} (a : HardHBOrderSixShort order) : ℕ :=
  (∏ k : Fin (order.val+3), a.1 k) * (∏ k : Fin order.val, a.2 k)
def hardHBOrderSixCoefficient (j : ℕ) : ℂ :=
  (-1 : ℂ)^(j-1) * (Nat.choose 6 j : ℂ)
def hardHBOrderSixShortWeight (y : ℕ) {order : Fin 4} (a : HardHBOrderSixShort order) : ℂ :=
  hardHBOrderSixCoefficient (order.val+3) *
    ∏ k : Fin (order.val+3), if a.1 k ≤ y then (ArithmeticFunction.moebius (a.1 k) : ℂ) else 0
def HardHBOriginalLogBox.modulusPair (B : HardHBOriginalLogBox Tag Short) (t : Tag) :
    ℕ × ℕ :=
  (B.mark t, B.extra t * B.sieve t)
def HardHBOriginalLogBox.tailTags (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset Tag :=
  B.tags.filter (fun t => B.mark t ∈ H1Tail.tailPrimeBand x)
def HardHBOriginalLogBox.modulusPairs (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset (ℕ × ℕ) :=
  (B.tailTags x).image B.modulusPair
def HardHBOriginalLogBox.modulusCoefficient (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (qr : ℕ × ℕ) : ℂ :=
  ∑ t ∈ (B.tailTags x).filter (fun t => B.modulusPair t = qr), B.sieveWeight t
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
theorem hardHBCofactorDyadicIndex_mem {s : ℕ} (hs : 0 < s) :
    s ∈ Ico (2^hardHBCofactorDyadicIndex s) (2*2^hardHBCofactorDyadicIndex s) := by
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hs.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
abbrev HardHBOriginalMarkedSieveTag (k : ℕ) :=
  ℕ × List ℕ × (Fin k → ℕ) × ℕ
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardSchwartzBoundaryReturn -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators
namespace H1Tail.TypeIII
private theorem hardSchwartzBoundary_pair_mem_divisors
    {n : ℕ} (hn : n ≠ 0) (qr : ℕ × ℕ) (hqr : qr.1*qr.2 ∣ n) :
    qr ∈ n.divisors.product n.divisors := by
  have hq : qr.1 ∣ qr.1*qr.2 := ⟨qr.2,rfl⟩
  have hr : qr.2 ∣ qr.1*qr.2 := ⟨qr.1,Nat.mul_comm _ _⟩
  exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq.trans hqr,hn⟩,
    Nat.mem_divisors.mpr ⟨hr.trans hqr,hn⟩⟩
def hardSchwartzBoundary_totientMass (W : Finset (ℕ × ℕ)) (d : ℕ) : ℝ :=
  ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^d*((qr.1*qr.2).totient : ℝ)⁻¹
private theorem hardSchwartzBoundary_productPair_card_le (W : Finset (ℕ × ℕ))
    {u : ℕ} (hu : u ≠ 0) :
    (W.filter (fun qr => qr.1*qr.2 = u)).card ≤ u.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro qr hqr
    have he := (Finset.mem_filter.mp hqr).2
    have hd : qr.1*qr.2 ∣ u := ⟨1,by simpa only [mul_one] using he.symm⟩
    exact (Finset.mem_product.mp (hardSchwartzBoundary_pair_mem_divisors hu qr hd)).1
  · rintro ⟨q,r⟩ hqr ⟨q',r'⟩ hqr' hq
    change q = q' at hq
    subst q'
    have he : q*r = u := (Finset.mem_filter.mp hqr).2
    have he' : q*r' = u := (Finset.mem_filter.mp hqr').2
    have hq₀ : q ≠ 0 := by
      intro hh
      rw [hh,zero_mul] at he
      exact hu he.symm
    exact Prod.ext rfl (mul_left_cancel₀ hq₀ (he.trans he'.symm))
theorem hardSchwartzBoundary_totientMass_le
    (W : Finset (ℕ × ℕ)) (d : ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    hardSchwartzBoundary_totientMass W d ≤ (1+Real.log X)^(2^(d+2)) := by
  classical
  let w (qr : ℕ × ℕ) := qr.1*qr.2
  let U := W.image w
  let P (u : ℕ) : ℝ := (u.divisors.card : ℝ)^(d+1)/(u : ℝ)
  have hU (u : ℕ) (hu : u ∈ U) : 0 < u ∧ (u : ℝ) ≤ X := by
    obtain ⟨qr,hqr,rfl⟩ := Finset.mem_image.mp hu
    exact hW qr hqr
  have hpoint (qr : ℕ × ℕ) (hqr : qr ∈ W) :
      ((qr.1*qr.2).divisors.card : ℝ)^d*((qr.1*qr.2).totient : ℝ)⁻¹ ≤ P (w qr) := by
    have hw₀ := (hW qr hqr).1.ne'
    have ht : ((qr.1*qr.2).totient : ℝ)⁻¹ ≤
        ((qr.1*qr.2).divisors.card : ℝ)/((qr.1*qr.2 : ℕ) : ℝ) := by
      simpa only [fouvryTau_order_one hw₀,Nat.cast_one,mul_one,fouvryTau_two,one_div] using
        fouvryTau_div_totient_le 1 (qr.1*qr.2)
    calc
      _ ≤ ((qr.1*qr.2).divisors.card : ℝ)^d*
          (((qr.1*qr.2).divisors.card : ℝ)/((qr.1*qr.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by simp only [P,w,pow_succ,div_eq_mul_inv,mul_assoc]
  calc
    _ ≤ ∑ qr ∈ W, P (w qr) := Finset.sum_le_sum hpoint
    _ = ∑ u ∈ U, ∑ qr ∈ W.filter (fun qr => w qr = u), P u :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ hqr => Finset.mem_image_of_mem w hqr) P).symm
    _ = ∑ u ∈ U, ((W.filter fun qr => w qr = u).card : ℝ)*P u := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, (u.divisors.card : ℝ)^(d+2)/(u : ℝ) := by
      apply Finset.sum_le_sum
      intro u hu
      have hc : ((W.filter fun qr => w qr = u).card : ℝ) ≤ (u.divisors.card : ℝ) := by
        exact_mod_cast hardSchwartzBoundary_productPair_card_le W (hU u hu).1.ne'
      calc
        _ ≤ (u.divisors.card : ℝ)*P u :=
          mul_le_mul_of_nonneg_right hc (by dsimp only [P]; positivity)
        _ = _ := by
          rw [show d+2 = 1+(d+1) by omega,pow_add,pow_one]
          simp only [P,mul_div_assoc]
    _ ≤ ∑ u ∈ Finset.Ioc 0 ⌊X⌋₊, (fouvryTau (2^(d+2)) u : ℝ)/(u : ℝ) := by
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu => Finset.mem_Ioc.mpr ⟨(hU u hu).1,Nat.le_floor (hU u hu).2⟩)
        (fun _ _ _ => by positivity))
      apply Finset.sum_le_sum
      intro u hu
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 (d+2) (hU u hu).1.ne'
    _ ≤ _ := sum_fouvryTau_div_le_real _ hX
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrimeWeightAudit -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
theorem hardHBPrime_markedQuotient_iff (n q r h : ℕ) :
    ((q*r) ∣ n+2 ∧ h ∣ (n+2)/(q*r)) ↔ q*(r*h) ∣ n+2 := by
  rw [← Nat.mul_assoc]
  constructor
  · rintro ⟨hk,hh⟩
    exact (Nat.dvd_div_iff_mul_dvd hk).mp hh
  · intro hh
    have hk : q*r ∣ n+2 := (dvd_mul_right _ _).trans hh
    exact ⟨hk,(Nat.dvd_div_iff_mul_dvd hk).mpr hh⟩
def hardHBPrimeDensityCorrection (q r h : ℕ) : ℝ :=
  (((q*(r*h)).totient : ℕ) : ℝ)⁻¹ -
    ((q*r).totient : ℝ)⁻¹ * (h.totient : ℝ)⁻¹
theorem hardHBPrime_quotientMainTerm (n q r h : ℕ) :
    ((if (q*r) ∣ n+2 ∧ h ∣ (n+2)/(q*r) then (1 : ℝ) else 0) -
      ((q*r).totient : ℝ)⁻¹*(h.totient : ℝ)⁻¹) =
    ((if q*(r*h) ∣ n+2 then (1 : ℝ) else 0) -
      ((q*(r*h)).totient : ℝ)⁻¹) + hardHBPrimeDensityCorrection q r h := by
  simp only [hardHBPrime_markedQuotient_iff]
  unfold hardHBPrimeDensityCorrection
  ring
theorem hardHBPrime_coprime_roughSiftingPrimeProduct {p : ℕ} {Z : ℝ}
    (hp : p.Prime) (hZ : Z ≤ (p : ℝ)) :
    p.Coprime (roughSiftingPrimeProduct Z) := by
  have hP : 0 < roughSiftingPrimeProduct Z := by
    unfold roughSiftingPrimeProduct
    exact prod_pos fun q hq =>
      (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hq).1).1.pos
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hP.ne'⟩
  rw [roughSiftingPrimeProduct_primeFactors] at hm
  exact (mem_filter.mp hm).2.not_ge hZ
def hardHBPrimeDiscrepancy (w n : ℕ) : ℝ :=
  (if w ∣ n+2 then 1 else 0) - (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0)
theorem hardHBPrimeDiscrepancy_at_prime {n w : ℕ} (hp : n.Prime)
    (hw : 0 < w) (hwn : w < n) :
    hardHBPrimeDiscrepancy w n =
      (if w ∣ n+2 then 1 else 0) - (w.totient : ℝ)⁻¹ := by
  have hc : n.Coprime w :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hwn) (Nat.le_of_dvd hw hd))
  simp [hardHBPrimeDiscrepancy,hc]
def hardHBPrimeKernel (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (G : ℕ → ℕ → Prop) (n : ℕ) : ℂ :=
  ∑ qr ∈ W, if G n qr.1 then c qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0
def hardHBPrimeLambdaWeight (P n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * roughCoprimeWeight P n
def hardHBPrimeThetaWeight (P n : ℕ) : ℝ :=
  (if n.Prime then Real.log (n : ℝ) else 0) * roughCoprimeWeight P n
def hardHBPrimeWeightedError (S : Finset ℕ) (a : ℕ → ℝ) (W : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop) : ℂ :=
  ∑ n ∈ S, (a n : ℂ)*hardHBPrimeKernel W c G n
def hardHBPrimeCountingError (S : Finset ℕ) (W : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop) : ℂ :=
  ∑ n ∈ S.filter Nat.Prime, ∑ qr ∈ W, if G n qr.1 then
    c qr*(((if qr.1*qr.2 ∣ n+2 then (1 : ℝ) else 0) -
      ((qr.1*qr.2).totient : ℝ)⁻¹) : ℂ) else 0
theorem hardHBPrimeCountingError_eq_theta_div_log
    (S : Finset ℕ) (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop)
    (Z : ℝ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ Z ≤ (n : ℝ))
    (hW : ∀ n ∈ S, ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ qr.1*qr.2 < n) :
    hardHBPrimeCountingError S W c G =
      ∑ n ∈ S,
        ((hardHBPrimeThetaWeight (roughSiftingPrimeProduct Z) n : ℂ) *
          hardHBPrimeKernel W c G n) * ((Real.log (n : ℝ))⁻¹ : ℂ) := by
  unfold hardHBPrimeCountingError
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · have htwo := (hS n hn).1
    have hn₁ : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlogR : 0 < Real.log (n : ℝ) := Real.log_pos hn₁
    have hlog : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogR.ne'
    have hc := hardHBPrime_coprime_roughSiftingPrimeProduct hp (hS n hn).2
    rw [if_pos hp,hardHBPrimeThetaWeight,if_pos hp,roughCoprimeWeight,if_pos hc,mul_one]
    have hCancel (u : ℂ) : (Real.log (n : ℝ) : ℂ)*u*(Real.log (n : ℝ) : ℂ)⁻¹ = u := by
      field_simp [hlog] <;> ring
    rw [hCancel,hardHBPrimeKernel]
    apply sum_congr rfl
    intro qr hqr
    simp only [hardHBPrimeDiscrepancy_at_prime hp (hW n hn qr hqr).1 (hW n hn qr hqr).2,
      Complex.ofReal_sub,Complex.ofReal_inv]
  · simp [hp,hardHBPrimeThetaWeight]
private theorem hardHBPrime_inverseLogAbel {R N : ℕ} (hR : 2 ≤ R) (hRN : R ≤ N)
    (F : ℕ → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (hPrefix : ∀ u ∈ Icc R N, ‖∑ n ∈ Ioc R u, F n‖ ≤ D) :
    ‖∑ n ∈ Ioc R N, F n * ((Real.log (n : ℝ))⁻¹ : ℂ)‖ ≤
      D/(Real.log (R : ℝ)) := by
  have hPos (u : ℕ) (hu : R ≤ u) : 0 < Real.log (u : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  have hVar :
      (∑ u ∈ Ico R N,
        ‖((Real.log (u : ℝ))⁻¹ : ℂ)-((Real.log ((u+1 : ℕ) : ℝ))⁻¹ : ℂ)‖) =
      (Real.log (R : ℝ))⁻¹-(Real.log (N : ℝ))⁻¹ := by
    calc
      _ = ∑ u ∈ Ico R N,
          ((Real.log (u : ℝ))⁻¹-(Real.log ((u+1 : ℕ) : ℝ))⁻¹) := by
        apply sum_congr rfl
        intro u hu
        have huR := (mem_Ico.mp hu).1
        have hu₁ : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (show 1 < u by omega)
        have hmono : Real.log (u : ℝ) ≤ Real.log ((u+1 : ℕ) : ℝ) :=
          Real.log_le_log (zero_lt_one.trans hu₁)
            (by exact_mod_cast Nat.le_succ u)
        have hinv : (Real.log ((u+1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (u : ℝ))⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le (hPos u huR) hmono
        rw [← Complex.ofReal_inv (Real.log (u : ℝ)),
          ← Complex.ofReal_inv (Real.log ((u+1 : ℕ) : ℝ)),
          ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hinv)]
      _ = _ := by
        induction N, hRN using Nat.le_induction with
        | base => simp
        | succ N hRN ih =>
          have hSub : Icc R N ⊆ Icc R (N+1) := fun _ hu =>
            mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans (Nat.le_succ N)⟩
          rw [sum_Ico_succ_top hRN,ih (fun u hu => hPrefix u (hSub hu))]
          ring
  have hAbel := complex_box_abel_norm_le hRN F
    (fun n => ((Real.log (n : ℝ))⁻¹ : ℂ)) D hD hPrefix
  rw [hVar,← Complex.ofReal_inv (Real.log (N : ℝ)),
    Complex.norm_of_nonneg (inv_nonneg.mpr (hPos N hRN).le)] at hAbel
  refine hAbel.trans_eq ?_
  rw [div_eq_mul_inv]
  ring
theorem hardHBPrimeCountingError_norm_le_of_thetaPrefixes {R N : ℕ}
    (hR : 2 ≤ R) (hRN : R ≤ N)
    (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop)
    (Z : ℝ) (hZ : Z ≤ (R : ℝ))
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ qr.1*qr.2 ≤ R) {D : ℝ} (hD : 0 ≤ D)
    (hPrefix : ∀ u ∈ Icc R N, ‖hardHBPrimeWeightedError (Ioc R u)
      (hardHBPrimeThetaWeight (roughSiftingPrimeProduct Z)) W c G‖ ≤ D) :
    ‖hardHBPrimeCountingError (Ioc R N) W c G‖ ≤ D/(Real.log (R : ℝ)) := by
  rw [hardHBPrimeCountingError_eq_theta_div_log _ W c G Z
    (fun n hn => ⟨hR.trans (mem_Ioc.mp hn).1.le,
      hZ.trans (by exact_mod_cast (mem_Ioc.mp hn).1.le)⟩)
    (fun n hn qr hqr => ⟨(hW qr hqr).1,(hW qr hqr).2.trans_lt (mem_Ioc.mp hn).1⟩)]
  exact hardHBPrime_inverseLogAbel hR hRN _ hD hPrefix
def hardHBHigherPrimePower (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n - (if n.Prime then Real.log (n : ℝ) else 0)
private theorem hardHBHigherPrimePower_nonneg (n : ℕ) : 0 ≤ hardHBHigherPrimePower n := by
  by_cases hp : n.Prime
  · simp [hardHBHigherPrimePower,hp,ArithmeticFunction.vonMangoldt_apply_prime]
  · simpa only [hardHBHigherPrimePower,if_neg hp,sub_zero] using
      (ArithmeticFunction.vonMangoldt_nonneg (n := n))
private theorem hardHBHigherPrimePower_sum_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, hardHBHigherPrimePower n) ≤
      2*Real.sqrt (N : ℝ)*Real.log (N : ℝ) := by
  have he : (∑ n ∈ Icc 1 N, hardHBHigherPrimePower n) = psiGlobal N-thetaGlobalNat N := by
    simp only [hardHBHigherPrimePower,sum_sub_distrib,psiGlobal,thetaGlobalNat]
  rw [he]
  exact (global_primePower_error_bounds hN).2
theorem hardHBPrimeWeightedError_lambda_sub_theta (S : Finset ℕ) (P : ℕ)
    (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop) :
    hardHBPrimeWeightedError S (hardHBPrimeLambdaWeight P) W c G -
      hardHBPrimeWeightedError S (hardHBPrimeThetaWeight P) W c G =
    ∑ n ∈ S, ((hardHBHigherPrimePower n * roughCoprimeWeight P n : ℝ) : ℂ) *
      hardHBPrimeKernel W c G n := by
  simp only [hardHBPrimeWeightedError,← sum_sub_distrib,← sub_mul,← Complex.ofReal_sub]
  apply sum_congr rfl
  intro n hn
  have he : hardHBPrimeLambdaWeight P n-hardHBPrimeThetaWeight P n =
      hardHBHigherPrimePower n*roughCoprimeWeight P n := by
    simp only [hardHBPrimeLambdaWeight,hardHBPrimeThetaWeight,hardHBHigherPrimePower]
    ring
  rw [he]
private theorem hardHBPrime_residueMass_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, if qr.1*qr.2 ∣ n+2 then ((qr.1*qr.2).divisors.card : ℝ)^b else 0) ≤
      ((n+2).divisors.card : ℝ)^(b+2) := by
  let U := W.filter (fun qr => qr.1*qr.2 ∣ n+2)
  let V := (n+2).divisors ×ˢ (n+2).divisors
  have hn : n+2 ≠ 0 := by omega
  have hU : U ⊆ V := by
    intro qr hqr
    have hd := (mem_filter.mp hqr).2
    have h₀ : qr.1 ∣ qr.1*qr.2 := ⟨qr.2,rfl⟩
    have h₁ : qr.2 ∣ qr.1*qr.2 := ⟨qr.1,Nat.mul_comm _ _⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₀.trans hd,hn⟩,
      Nat.mem_divisors.mpr ⟨h₁.trans hd,hn⟩⟩
  have hCard : (U.card : ℝ) ≤ ((n+2).divisors.card : ℝ)^2 := by
    have hh := card_le_card hU
    simp only [V,card_product,← pow_two] at hh
    exact_mod_cast hh
  calc
    _ = ∑ qr ∈ U, ((qr.1*qr.2).divisors.card : ℝ)^b := by simp only [U,sum_filter]
    _ ≤ ∑ _qr ∈ U, ((n+2).divisors.card : ℝ)^b := by
      apply sum_le_sum
      intro qr hqr
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      have hsub : (qr.1*qr.2).divisors ⊆ (n+2).divisors := fun t ht =>
        Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ht).1.trans (mem_filter.mp hqr).2,hn⟩
      exact_mod_cast card_le_card hsub
    _ = (U.card : ℝ)*((n+2).divisors.card : ℝ)^b := by simp [nsmul_eq_mul]
    _ ≤ ((n+2).divisors.card : ℝ)^2*((n+2).divisors.card : ℝ)^b :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [← pow_add,add_comm b 2]
private theorem hardHBPrimeKernel_norm_le (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (G : ℕ → ℕ → Prop) (b n : ℕ) {C X : ℝ} (hC : 0 ≤ C) (hX : 1 ≤ X)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X)
    (hCoeff : ∀ qr ∈ W, ‖c qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b) :
    ‖hardHBPrimeKernel W c G n‖ ≤ C*
      (((n+2).divisors.card : ℝ)^(b+2) + (1+Real.log X)^(2^(b+2))) := by
  let A (qr : ℕ × ℕ) : ℝ :=
    if qr.1*qr.2 ∣ n+2 then ((qr.1*qr.2).divisors.card : ℝ)^b else 0
  let B (qr : ℕ × ℕ) : ℝ :=
    ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹
  have hPoint (qr : ℕ × ℕ) (hqr : qr ∈ W) :
      ‖if G n qr.1 then c qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0‖ ≤
      C*(A qr+B qr) := by
    let w := qr.1*qr.2
    let u : ℝ := if w ∣ n+2 then 1 else 0
    let v : ℝ := if n.Coprime w then (w.totient : ℝ)⁻¹ else 0
    have hu : 0 ≤ u := by dsimp [u]; split_ifs <;> positivity
    have hv : 0 ≤ v := by dsimp [v]; split_ifs <;> positivity
    have hv' : v ≤ (w.totient : ℝ)⁻¹ := by
      dsimp [v]
      split_ifs
      · exact le_rfl
      · positivity
    have hA : (w.divisors.card : ℝ)^b*u = A qr := by dsimp [A,u,w]; split_ifs <;> simp
    by_cases hg : G n qr.1
    · rw [if_pos hg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      change ‖c qr‖*|u-v| ≤ _
      have ha : |u-v| ≤ u+(w.totient : ℝ)⁻¹ := by
        refine (abs_sub u v).trans ?_
        rw [abs_of_nonneg hu,abs_of_nonneg hv]
        exact add_le_add le_rfl hv'
      calc
        _ ≤ (C*(w.divisors.card : ℝ)^b)*(u+(w.totient : ℝ)⁻¹) :=
          mul_le_mul (hCoeff qr hqr) ha (abs_nonneg _) (by positivity)
        _ = C*((w.divisors.card : ℝ)^b*u+B qr) := by dsimp only [B,w]; ring
        _ = _ := by rw [hA]
    · rw [if_neg hg,norm_zero]
      have hAn : 0 ≤ A qr := by rw [← hA]; positivity
      exact mul_nonneg hC (add_nonneg hAn (by dsimp [B]; positivity))
  unfold hardHBPrimeKernel
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ qr ∈ W, C*(A qr+B qr) := sum_le_sum hPoint
    _ = C*((∑ qr ∈ W, A qr)+hardSchwartzBoundary_totientMass W b) := by
      simp only [hardSchwartzBoundary_totientMass,B,mul_add,sum_add_distrib,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hardHBPrime_residueMass_le W n b)
        (hardSchwartzBoundary_totientMass_le W b hX hW)) hC
theorem hardHBPrimeWeightedError_primePower_norm_le {N : ℕ} (hN : 1 ≤ N)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (P : ℕ)
    (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop)
    {D : ℝ} (hD : 0 ≤ D) (hKernel : ∀ n ∈ S, ‖hardHBPrimeKernel W c G n‖ ≤ D) :
    ‖hardHBPrimeWeightedError S (hardHBPrimeLambdaWeight P) W c G -
      hardHBPrimeWeightedError S (hardHBPrimeThetaWeight P) W c G‖ ≤
      (2*Real.sqrt (N : ℝ)*Real.log (N : ℝ))*D := by
  rw [hardHBPrimeWeightedError_lambda_sub_theta]
  have hPoint (n : ℕ) (hn : n ∈ S) :
      ‖((hardHBHigherPrimePower n * roughCoprimeWeight P n : ℝ) : ℂ)*
          hardHBPrimeKernel W c G n‖ ≤ hardHBHigherPrimePower n*D := by
    have hp := hardHBHigherPrimePower_nonneg n
    by_cases hc : n.Coprime P
    · rw [roughCoprimeWeight,if_pos hc,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hKernel n hn) hp
    · simp [roughCoprimeWeight,hc,mul_nonneg hp hD]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, hardHBHigherPrimePower n*D := sum_le_sum hPoint
    _ ≤ ∑ n ∈ Icc 1 N, hardHBHigherPrimePower n*D :=
      sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => mul_nonneg (hardHBHigherPrimePower_nonneg n) hD)
    _ = (∑ n ∈ Icc 1 N, hardHBHigherPrimePower n)*D := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hardHBHigherPrimePower_sum_le hN) hD
private theorem hardHBPrime_tauPower (b : ℕ) :
    ∃ E > 0, ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ)^(b+2) ≤ E*(n : ℝ)^(1/8 : ℝ) := by
  let k : ℝ := ((b+2 : ℕ) : ℝ)
  let e : ℝ := 1/(8*k)
  have hk : 0 < k := by dsimp [k]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨C,hC,hDiv⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss (ε := e) he
  refine ⟨C^(b+2),pow_pos hC _,?_⟩
  intro n hn
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hτ : (n.divisors.card : ℝ) ≤ C*(n : ℝ)^e := calc
    _ ≤ (n.divisors.card : ℝ)*(3+2*Real.log (n : ℝ)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.log_nonneg hn₁])
    _ ≤ _ := hDiv n (by omega)
  have hek : e*k = 1/8 := by
    dsimp only [e]
    field_simp [hk.ne'] <;> ring
  calc
    _ ≤ (C*(n : ℝ)^e)^(b+2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ _
    _ = C^(b+2)*(((n : ℝ)^e)^(b+2)) := mul_pow _ _ _
    _ = _ := by
      rw [← Real.rpow_natCast ((n : ℝ)^e) (b+2),← Real.rpow_mul (Nat.cast_nonneg n)]
      change C^(b+2)*(n : ℝ)^(e*k) = _
      rw [hek]
private theorem hardHBPrime_logPower (b : ℕ) :
    ∃ E > 0, ∀ X : ℝ, 1 ≤ X → (1+Real.log X)^b ≤ E*X^(1/8 : ℝ) := by
  obtain ⟨E,hE,h⟩ := powerSaving_absorbs_logLoss (by norm_num : (0 : ℝ) < 1/8) 0 b
  refine ⟨E,hE,?_⟩
  intro X hX
  have hx := zero_lt_one.trans_le hX
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx (1-1/8))).mp
  calc
    _ ≤ E*X := by simpa only [pow_zero,div_one] using h hX
    _ = X^(1-1/8 : ℝ)*(E*X^(1/8 : ℝ)) := by
      have hr : X^(1-1/8 : ℝ)*X^(1/8 : ℝ) = X := by
        rw [← Real.rpow_add hx,show (1-1/8 : ℝ)+1/8 = 1 by norm_num,Real.rpow_one]
      calc
        E*X = E*(X^(1-1/8 : ℝ)*X^(1/8 : ℝ)) := by rw [hr]
        _ = _ := by ring
theorem hardHBPrimeWeightedError_primePower_threeQuarters (b : ℕ) :
    ∃ K > 0, ∀ (X : ℝ), 1 ≤ X →
    ∀ (S : Finset ℕ) (P : ℕ) (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop)
      (C : ℝ), 0 ≤ C → S ⊆ Icc 1 ⌊X⌋₊ →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) →
      (∀ qr ∈ W, ‖c qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖hardHBPrimeWeightedError S (hardHBPrimeLambdaWeight P) W c G -
        hardHBPrimeWeightedError S (hardHBPrimeThetaWeight P) W c G‖ ≤
        K*C*X^(3/4 : ℝ) := by
  obtain ⟨E,hE,hTau⟩ := hardHBPrime_tauPower b
  obtain ⟨F,hF,hTot⟩ := hardHBPrime_logPower (2^(b+2))
  obtain ⟨L,hL,hLog⟩ := hardHBPrime_logPower 1
  refine ⟨2*L*(3*E+F),by positivity,?_⟩
  intro X hX S P W c G C hC hS hW hCoeff
  let N := ⌊X⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hX)
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX₀.le
  let D := C*(3*E+F)*X^(1/8 : ℝ)
  have hKernel (n : ℕ) (hn : n ∈ S) : ‖hardHBPrimeKernel W c G n‖ ≤ D := by
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp (hS hn)).2).trans hNX
    have hTau' : ((n+2).divisors.card : ℝ)^(b+2) ≤ 3*E*X^(1/8 : ℝ) := calc
      _ ≤ E*((n+2 : ℕ) : ℝ)^(1/8 : ℝ) := hTau _ (by omega)
      _ ≤ E*(3*X)^(1/8 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hE.le
        apply Real.rpow_le_rpow (Nat.cast_nonneg _)
        · push_cast; linarith
        · norm_num
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hX₀.le]
        have h3 : (3 : ℝ)^(1/8 : ℝ) ≤ 3 := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1/8 : ℝ) ≤ 1)
        calc
          _ ≤ E*(3*X^(1/8 : ℝ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX₀.le _)) hE.le
          _ = _ := by ring
    calc
      _ ≤ C*(((n+2).divisors.card : ℝ)^(b+2)+(1+Real.log X)^(2^(b+2))) :=
        hardHBPrimeKernel_norm_le W c G b n hC hX hW hCoeff
      _ ≤ C*(3*E*X^(1/8 : ℝ)+F*X^(1/8 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hTau' (hTot X hX)) hC
      _ = D := by dsimp only [D]; ring
  have hlog : Real.log X ≤ L*X^(1/8 : ℝ) := by
    have h := hLog X hX
    rw [pow_one] at h
    linarith
  have hmass : 2*Real.sqrt (N : ℝ)*Real.log (N : ℝ) ≤ 2*Real.sqrt X*(L*X^(1/8 : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNX) (by norm_num))
      ((Real.log_le_log (zero_lt_one.trans_le hNR) hNX).trans hlog)
      (Real.log_nonneg hNR) (by positivity)
  calc
    _ ≤ (2*Real.sqrt (N : ℝ)*Real.log (N : ℝ))*D :=
      hardHBPrimeWeightedError_primePower_norm_le hN S hS P W c G
        (by dsimp only [D]; positivity) hKernel
    _ ≤ (2*Real.sqrt X*(L*X^(1/8 : ℝ)))*D :=
      mul_le_mul_of_nonneg_right hmass (by dsimp only [D]; positivity)
    _ = _ := by
      have hr : Real.sqrt X*X^(1/8 : ℝ)*X^(1/8 : ℝ) = X^(3/4 : ℝ) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_add hX₀,← Real.rpow_add hX₀]
        norm_num
      dsimp only [D]
      calc
        _ = (2*L*(3*E+F))*C*(Real.sqrt X*X^(1/8 : ℝ)*X^(1/8 : ℝ)) := by ring
        _ = _ := by rw [hr]
theorem hardHBPrimeCountingError_norm_le_of_lambdaPrefixes (b : ℕ) :
    ∃ K > 0, ∀ {R N : ℕ}, 2 ≤ R → R ≤ N →
      ∀ (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (G : ℕ → ℕ → Prop)
        (Z C D : ℝ), Z ≤ (R : ℝ) → 0 ≤ C → 0 ≤ D →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ qr.1*qr.2 ≤ R) →
      (∀ qr ∈ W, ‖c qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b) →
      (∀ u ∈ Icc R N, ‖hardHBPrimeWeightedError (Ioc R u)
        (hardHBPrimeLambdaWeight (roughSiftingPrimeProduct Z)) W c G‖ ≤ D) →
      ‖hardHBPrimeCountingError (Ioc R N) W c G‖ ≤
        (D+K*C*(N : ℝ)^(3/4 : ℝ))/Real.log (R : ℝ) := by
  obtain ⟨K,hK,hPow⟩ := hardHBPrimeWeightedError_primePower_threeQuarters b
  refine ⟨K,hK,?_⟩
  intro R N hR hRN W c G Z C D hZ hC hD hW hCoeff hPrefix
  let P := roughSiftingPrimeProduct Z
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hW' (qr : ℕ × ℕ) (hqr : qr ∈ W) :
      0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ (N : ℝ) :=
    ⟨(hW qr hqr).1,by exact_mod_cast ((hW qr hqr).2.trans hRN)⟩
  apply hardHBPrimeCountingError_norm_le_of_thetaPrefixes hR hRN W c G Z hZ hW
    (by positivity : 0 ≤ D+K*C*(N : ℝ)^(3/4 : ℝ))
  intro u hu
  let S := Ioc R u
  have hS : S ⊆ Icc 1 ⌊(N : ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    intro n hn
    obtain ⟨hnR,hnu⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,hnu.trans (mem_Icc.mp hu).2⟩
  let Eψ := hardHBPrimeWeightedError S (hardHBPrimeLambdaWeight P) W c G
  let Eθ := hardHBPrimeWeightedError S (hardHBPrimeThetaWeight P) W c G
  change ‖Eθ‖ ≤ _
  calc
    ‖Eθ‖ = ‖Eψ-(Eψ-Eθ)‖ := by congr 1; ring
    _ ≤ ‖Eψ‖+‖Eψ-Eθ‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hPrefix u hu) (hPow (N : ℝ) hN S P W c G C hC hS hW' hCoeff)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBSiftedReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
def hardHBSiftedMarkGate (n q : ℕ) : Prop :=
  q^5 ≤ n^2 ∧ n < q^3
def hardHBSiftedMergedError (x : ℝ) (S : Finset ℕ)
    (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) : ℂ :=
  ∑ t ∈ B.tailTags x, B.sieveWeight t *
    ∑ n ∈ S.filter Nat.Prime, if G n (B.mark t) then
      (((if B.mark t*(B.extra t*B.sieve t) ∣ n+2 then (1 : ℝ) else 0) -
        ((B.mark t*(B.extra t*B.sieve t)).totient : ℝ)⁻¹) : ℂ) else 0
def hardHBSiftedQuotientError (x : ℝ) (S : Finset ℕ)
    (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) : ℂ :=
  ∑ t ∈ B.tailTags x, B.sieveWeight t *
    ∑ n ∈ S.filter Nat.Prime, if G n (B.mark t) then
      (((if B.mark t*B.extra t ∣ n+2 ∧ B.sieve t ∣ (n+2)/(B.mark t*B.extra t)
          then (1 : ℝ) else 0) -
        ((B.mark t*B.extra t).totient : ℝ)⁻¹ * ((B.sieve t).totient : ℝ)⁻¹) : ℂ) else 0
def hardHBSiftedDensityCorrection (x : ℝ) (S : Finset ℕ)
    (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) : ℂ :=
  ∑ t ∈ B.tailTags x, B.sieveWeight t *
    ∑ n ∈ S.filter Nat.Prime, if G n (B.mark t) then
      (hardHBPrimeDensityCorrection (B.mark t) (B.extra t) (B.sieve t) : ℂ) else 0
theorem hardHBSiftedQuotientError_eq_merged_add_correction (x : ℝ) (S : Finset ℕ)
    (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) :
    hardHBSiftedQuotientError x S B G =
      hardHBSiftedMergedError x S B G + hardHBSiftedDensityCorrection x S B G := by
  unfold hardHBSiftedQuotientError hardHBSiftedMergedError hardHBSiftedDensityCorrection
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [← mul_add,← sum_add_distrib]
  apply congrArg (fun z : ℂ => B.sieveWeight t*z)
  apply sum_congr rfl
  intro n hn
  by_cases hg : G n (B.mark t)
  · simp only [if_pos hg]
    simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul] using congrArg Complex.ofReal
      (hardHBPrime_quotientMainTerm n (B.mark t) (B.extra t) (B.sieve t))
  · simp [hg]
private theorem hardHBSifted_tagFibres
    (T : Finset Tag) (p : Tag → ℕ × ℕ) (c : Tag → ℂ) (F : ℕ × ℕ → ℂ) :
    (∑ t ∈ T, c t*F (p t)) =
      ∑ qr ∈ T.image p, (∑ t ∈ T.filter (fun t => p t = qr), c t)*F qr := by
  classical
  calc
    _ = ∑ t ∈ T, ∑ qr ∈ T.image p, if p t = qr then c t*F qr else 0 := by
      apply sum_congr rfl
      intro t ht
      simp [Finset.sum_ite_eq,mem_image_of_mem p ht]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro qr hqr
      rw [sum_mul,sum_filter]
theorem hardHBSiftedMergedError_eq_primeCountingError (x : ℝ) (S : Finset ℕ)
    (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) :
    hardHBSiftedMergedError x S B G =
      hardHBPrimeCountingError S (B.modulusPairs x) (B.modulusCoefficient x) G := by
  let F (qr : ℕ × ℕ) : ℂ :=
    ∑ n ∈ S.filter Nat.Prime, if G n qr.1 then
      (((if qr.1*qr.2 ∣ n+2 then (1 : ℝ) else 0) -
        ((qr.1*qr.2).totient : ℝ)⁻¹) : ℂ) else 0
  calc
    _ = ∑ t ∈ B.tailTags x, B.sieveWeight t*F (B.modulusPair t) := rfl
    _ = ∑ qr ∈ B.modulusPairs x, B.modulusCoefficient x qr*F qr :=
      hardHBSifted_tagFibres (B.tailTags x) B.modulusPair B.sieveWeight F
    _ = _ := by
      unfold hardHBPrimeCountingError
      rw [sum_comm]
      apply sum_congr rfl
      intro qr hqr
      dsimp only [F]
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      by_cases h : G n qr.1 <;> simp [h]
def hardHBSiftedLambda (x y : ℝ) (B : HardHBOriginalLogBox Tag Short) : ℂ :=
  hardHBPrimeWeightedError (Ioc ⌊x⌋₊ ⌊y⌋₊)
    (hardHBPrimeLambdaWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)))
    (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate
theorem hardHBSiftedPrimeReturn_of_lambdaPrefixes (b : ℕ) :
    ∃ K > 0, ∀ (x Y : ℝ), 2 ≤ x → x ≤ Y →
      ∀ (B : HardHBOriginalLogBox Tag Short) (C D : ℝ),
      let R := ⌊x⌋₊
      let N := ⌊Y⌋₊
      roughSiftingThreshold x ≤ (R : ℝ) → 0 ≤ C → 0 ≤ D →
      (∀ qr ∈ B.modulusPairs x, 0 < qr.1*qr.2 ∧ qr.1*qr.2 ≤ R) →
      (∀ qr ∈ B.modulusPairs x,
        ‖B.modulusCoefficient x qr‖ ≤ C*((qr.1*qr.2).divisors.card : ℝ)^b) →
      (∀ y ∈ Set.Icc x Y, ‖hardHBSiftedLambda x y B‖ ≤ D) →
      ‖hardHBSiftedMergedError x (Ioc R N) B hardHBSiftedMarkGate‖ ≤
        (D+K*C*(N : ℝ)^(3/4 : ℝ))/Real.log (R : ℝ) ∧
      hardHBSiftedQuotientError x (Ioc R N) B hardHBSiftedMarkGate =
        hardHBSiftedMergedError x (Ioc R N) B hardHBSiftedMarkGate +
          hardHBSiftedDensityCorrection x (Ioc R N) B hardHBSiftedMarkGate := by
  obtain ⟨K,hK,hReturn⟩ := hardHBPrimeCountingError_norm_le_of_lambdaPrefixes b
  refine ⟨K,hK,?_⟩
  intro x Y hx hY B C D
  let R := ⌊x⌋₊
  let N := ⌊Y⌋₊
  dsimp only
  intro hZ hC hD hW hCoeff hLambda
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hx)
  have hRN : R ≤ N := Nat.floor_mono hY
  refine ⟨?_,hardHBSiftedQuotientError_eq_merged_add_correction x (Ioc R N) B hardHBSiftedMarkGate⟩
  rw [hardHBSiftedMergedError_eq_primeCountingError]
  apply hReturn hR hRN (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate
    (roughSiftingThreshold x) C D hZ hC hD hW hCoeff
  intro u hu
  by_cases hh : R < u
  · have hx₀ : 0 ≤ x := by linarith
    have hY₀ : 0 ≤ Y := hx₀.trans hY
    have hxu : x ≤ (u : ℝ) := ((Nat.floor_lt hx₀).mp hh).le
    have huY : (u : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (Nat.floor_le hY₀)
    simpa only [hardHBSiftedLambda,Nat.floor_natCast] using hLambda (u : ℝ) ⟨hxu,huY⟩
  · have huR : u = R := le_antisymm (not_lt.mp hh) (mem_Icc.mp hu).1
    subst u
    have hEmpty : Ioc R R = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨n,hn⟩
      exact (not_lt_of_ge (mem_Ioc.mp hn).2) (mem_Ioc.mp hn).1
    rw [hEmpty,hardHBPrimeWeightedError,sum_empty,norm_zero]
    exact hD
end H1Tail.TypeIII
end
end
/- H1WuFoldSum -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def pairing (D : ℝ) (f : ArithmeticFunction ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊D⌋₊, f n * g n
def firstSum (A : Band) (x : ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ q ∈ Uniform.box x A.a A.b, pairing (x^(Uniform.level A.a)) f
    (fun n => shellPrimeDiscrepancy x (q*n))
end H1Tail.Flow
end
end
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
theorem hardHBSiftedMergedError_split_gate {Tag Short : Type*}
    (x : ℝ) (S : Finset ℕ) (B : HardHBOriginalLogBox Tag Short) (G : ℕ → ℕ → Prop) :
    hardHBSiftedMergedError x S B (fun _ _ => True) =
      hardHBSiftedMergedError x S B G + hardHBSiftedMergedError x S B (fun n q => ¬G n q) := by
  unfold hardHBSiftedMergedError
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [← mul_add,← sum_add_distrib]
  apply congrArg (fun z : ℂ => B.sieveWeight t*z)
  apply sum_congr rfl
  intro n hn
  by_cases h : G n (B.mark t) <;> simp [h]
def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
theorem hardHBWuInteriorMark_hardGate {x : ℝ} {n q : ℕ} (hx : 0 ≤ x)
    (hn : n ∈ H1Transfer.shellPrimes x) (hq : hardHBWuInteriorMark x q) :
    hardHBSiftedMarkGate n q := by
  have hs := ((H1Transfer.mem_shellPrimes hx).mp hn).1
  have h5 : (q : ℝ)^5 ≤ (n : ℝ)^2 := hq.1.trans (pow_le_pow_left₀ hx hs.1.le _)
  have h3 : (n : ℝ) < (q : ℝ)^3 := hs.2.trans_lt hq.2
  exact ⟨by exact_mod_cast h5,by exact_mod_cast h3⟩
theorem hardHBWu_endpoint_zero_of_interior {Tag Short : Type*} {x : ℝ} (hx : 0 ≤ x)
    (B : HardHBOriginalLogBox Tag Short)
    (hInterior : ∀ t ∈ B.tailTags x, hardHBWuInteriorMark x (B.mark t)) :
    hardHBSiftedMergedError x (Ioc ⌊x⌋₊ ⌊2*x⌋₊) B
      (fun n q => ¬hardHBSiftedMarkGate n q) = 0 := by
  unfold hardHBSiftedMergedError
  apply sum_eq_zero
  intro t ht
  apply mul_eq_zero.mpr
  right
  apply sum_eq_zero
  intro n hn
  have hn' : n ∈ H1Transfer.shellPrimes x := hn
  have h := hardHBWuInteriorMark_hardGate hx hn' (hInterior t ht)
  exact if_neg (not_not_intro h)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
def hardHBWuFirstDyadicRange (x : ℝ) : Finset ℕ :=
  range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)
theorem hardHBWuFirstDyadicRange_card_le {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    ((hardHBWuFirstDyadicRange x).card : ℝ) ≤ (3+1/Real.log 2)*Real.log x := by
  let N := ⌊2*x+2⌋₊-1
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : 0 < N := by
    have hfloor : 2 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx])
    change 0 < ⌊2*x+2⌋₊-1
    omega
  have hUp : (N : ℝ) ≤ 4*x := calc
    _ ≤ (⌊2*x+2⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ 2*x+2 := Nat.floor_le (by positivity)
    _ ≤ 4*x := by linarith
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N)) (hpow.trans hUp)
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hLog : (Nat.log 2 N : ℝ)*Real.log 2 ≤ 2*Real.log 2+Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      hx₀.ne',hlog4] using h
  change ((range (Nat.log 2 N+1)).card : ℝ) ≤ _
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hidx : (Nat.log 2 N : ℝ) ≤ 2+Real.log x/Real.log 2 := calc
    _ ≤ (2*Real.log 2+Real.log x)/Real.log 2 := (le_div_iff₀ hlog2).mpr hLog
    _ = _ := by field_simp [hlog2.ne'] <;> ring
  calc
    _ ≤ 3+Real.log x/Real.log 2 := (add_le_add hidx (le_refl 1)).trans_eq (by ring)
    _ = 3+Real.log x*(Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 3*Real.log x+Real.log x*(Real.log 2)⁻¹ := add_le_add (by linarith only [hlog]) (le_refl _)
    _ = _ := by rw [one_div]; ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBOrderedPrefixReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBOrderShortCoordinates (x κ : ℝ) (o : Fin 4) : Finset (HardHBOrderSixShort o) :=
  (Fintype.piFinset (fun _ : Fin (o.val+3) => Icc 1 ⌊x^κ⌋₊)) ×ˢ
    (Fintype.piFinset (fun _ : Fin o.val => Icc 1 ⌊x^κ⌋₊))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBDistinctMarkedReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
theorem eventually_hardHBWuInteriorPrimeBound_le_countScale
    {C K ε δ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ) :
    let D := 3+1/Real.log (2 : ℝ)
    ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, 0 ≤ R → R ≤ (δ/(4*D))*countScale x →
      D*Real.log x *
        (((C*x/(Real.log x)^3+R)+K*Real.exp (8*(ε⁻¹)^3)*(⌊2*x⌋₊ : ℝ)^(3/4 : ℝ)) /
          Real.log (⌊x⌋₊ : ℝ)) ≤ δ*countScale x := by
  let D : ℝ := 3+1/Real.log 2
  let E := Real.exp (8*(ε⁻¹)^3)
  have hD : 0 < D := by
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    dsimp only [D]
    positivity
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨P,hP,hPow⟩ := powerSaving_absorbs_logLoss (σ := 1/4) (by norm_num) 3 0
  let M := C+2*K*E*P
  have hM : 0 ≤ M := add_nonneg hC (by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*D*M/δ)] with x hx hLogGrow
  intro R hR hRbound
  let L := Real.log x
  let F := Real.log (⌊x⌋₊ : ℝ)
  let V := K*E*(⌊2*x⌋₊ : ℝ)^(3/4 : ℝ)
  change D*L*((C*x/L^3+R+V)/F) ≤ δ*countScale x
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hL : 0 < L := Real.log_pos (by linarith)
  have hFloor : x-1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hSqrt : Real.sqrt x ≤ (⌊x⌋₊ : ℝ) :=
    ((Real.sqrt_le_left (by linarith : 0 ≤ x-1)).mpr (by nlinarith [sq_nonneg (x-4)])).trans hFloor
  have hhalf : L/2 ≤ F := by
    have h := Real.log_le_log (Real.sqrt_pos_of_pos hx₀) hSqrt
    rw [Real.sqrt_eq_rpow,Real.log_rpow hx₀] at h
    change (1/2 : ℝ)*L ≤ F at h
    linarith only [h]
  have hF : 0 < F := lt_of_lt_of_le (half_pos hL) hhalf
  have hRatio : L/F ≤ 2 := (div_le_iff₀ hF).mpr (by linarith)
  have hPX : x^(3/4 : ℝ) ≤ P*x/L^3 := by
    have h := hPow hx₁
    simp only [pow_zero,mul_one,show (1 : ℝ)-1/4 = 3/4 by norm_num] at h
    have hle : L^3 ≤ (1+L)^3 := pow_le_pow_left₀ hL.le (by linarith) _
    exact h.trans (div_le_div_of_nonneg_left (mul_nonneg hP.le hx₀.le) (pow_pos hL _) hle)
  have hPowFloor : (⌊2*x⌋₊ : ℝ)^(3/4 : ℝ) ≤ 2*(P*x/L^3) := calc
    _ ≤ (2*x)^(3/4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity))
      (by norm_num)
    _ = (2 : ℝ)^(3/4 : ℝ)*x^(3/4 : ℝ) := Real.mul_rpow (by norm_num) hx₀.le
    _ ≤ (2 : ℝ)^(1 : ℝ)*x^(3/4 : ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) (Real.rpow_nonneg hx₀.le _)
    _ ≤ _ := by rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hPX (by norm_num)
  have hV : V ≤ (2*K*E*P)*x/L^3 := by
    calc
      _ ≤ K*E*(2*(P*x/L^3)) := mul_le_mul_of_nonneg_left hPowFloor (mul_nonneg hK hE.le)
      _ = _ := by ring
  have hN : C*x/L^3+R+V ≤ M*x/L^3+R := calc
    _ ≤ C*x/L^3+R+(2*K*E*P)*x/L^3 := add_le_add le_rfl hV
    _ = _ := by dsimp only [M]; ring
  have hN₀ : 0 ≤ M*x/L^3+R := add_nonneg (div_nonneg (mul_nonneg hM hx₀.le) (pow_nonneg hL.le _)) hR
  have hMdiv : M/L ≤ δ/(4*D) := (div_le_div_iff₀ hL (mul_pos (by norm_num) hD)).mpr (by
    calc
      _ = δ*(4*D*M/δ) := by field_simp [hδ.ne'] <;> ring
      _ ≤ δ*L := mul_le_mul_of_nonneg_left hLogGrow hδ.le)
  have hMain : M*x/L^3 ≤ (δ/(4*D))*countScale x := calc
    _ = (M/L)*countScale x := by
      change M*x/L^3 = (M/L)*(x/L^2)
      field_simp [hL.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hMdiv (div_nonneg hx₀.le (sq_nonneg L))
  calc
    _ = (D*(L/F))*(C*x/L^3+R+V) := by ring
    _ ≤ (2*D)*(M*x/L^3+R) := by
      have hD' : D*(L/F) ≤ 2*D := by
        simpa only [mul_comm 2 D] using mul_le_mul_of_nonneg_left hRatio hD.le
      exact (mul_le_mul_of_nonneg_left hN (by positivity)).trans
        (mul_le_mul_of_nonneg_right hD' hN₀)
    _ ≤ (2*D)*((δ/(4*D))*countScale x+(δ/(4*D))*countScale x) :=
      mul_le_mul_of_nonneg_left (add_le_add hMain hRbound) (by positivity)
    _ = _ := by field_simp [hD.ne'] <;> ring
end H1Tail.TypeIII
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ : ℝ := 1/2000000
def cutoff (x : ℝ) (j : ℕ) := min (2/5) (wuTailBoxExponent x (2^j)+κ/50)
def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
def residual (A : Band) (x : ℝ) :=
  (Icc 1 ⌊x^(Uniform.level A.a)⌋₊).filter (fun d => d.Coprime 2)
def pairs (A : Band) (x : ℝ) (j : ℕ) := marks A x j ×ˢ residual A x
def code : (ℕ × ℕ) ↪ HardHBOriginalMarkedSieveTag 0 where
  toFun p := (p.1,[],fun _ => 1,p.2)
  inj' := by
    intro a b h
    exact congrArg (fun p : HardHBOriginalMarkedSieveTag 0 => (p.1,p.2.2.2)) h
def block (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag 0) (HardHBOrderSixShort o) where
  lo := fun _ => ⌊x^(1-2*cutoff x j)⌋₊
  hi := fun _ => ⌊2*x⌋₊
  weak := ∅
  strict := ∅
  logAxis := 2
  tags := (pairs A x j).map code
  mark := Prod.fst
  extra := fun _ => 1
  sieve := fun p => p.2.2.2
  sieveWeight := fun p => (f p.2.2.2 : ℂ)
  shorts := (hardHBOrderShortCoordinates x κ o).filter
    (fun s => hardHBOrderSixShortProduct s ∈ Icc 1 ⌊x^κ⌋₊)
  shortProduct := hardHBOrderSixShortProduct
  shortWeight := hardHBOrderSixShortWeight ⌊(2*x)^(1/6 : ℝ)⌋₊
variable {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
theorem mark_data {q : ℕ} (h : q ∈ marks A x j) :
    q ∈ tailPrimeBand x ∧ hardHBWuInteriorMark x q ∧
    q ∈ Ioc (2^j) (2*2^j) ∧ A.a < wuMarkExponent x q ∧ wuMarkExponent x q ≤ A.b := by
  obtain ⟨hq,he⟩ := mem_filter.mp h
  obtain ⟨hin,hl,hr⟩ := mem_filter.mp hq
  obtain ⟨ht,h₃,h₅⟩ := mem_filter.mp hin
  have hp := (mem_filter.mp ht).2.1
  refine ⟨ht,⟨h₅,h₃⟩,he ▸ hardHBWuFirstDyadicIndex_mem hp.two_le,?_,?_⟩
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hl
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hr
theorem tag_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).tailTags x = (pairs A x j).map code := by
  refine filter_eq_self.mpr ?_
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hp
  exact (mark_data (mem_product.mp hr).1).1
theorem decode (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) (p : ℕ × ℕ) :
    (block A x j f o).modulusPair (code p) = p := by
  change (p.1,1*p.2) = p
  simp
theorem pair_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).modulusPairs x = pairs A x j := by
  rw [HardHBOriginalLogBox.modulusPairs,tag_set]
  ext p
  constructor
  · intro hp
    obtain ⟨_,h,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := mem_map.mp h
    rwa [decode]
  exact fun hp => mem_image.mpr ⟨code p,mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
theorem coefficient {p : ℕ × ℕ} (hp : p ∈ (block A x j f o).modulusPairs x) :
    (block A x j f o).modulusCoefficient x p = (f p.2 : ℂ) := by
  rw [pair_set] at hp
  rw [HardHBOriginalLogBox.modulusCoefficient,tag_set]
  have he : ((pairs A x j).map code).filter
      (fun t => (block A x j f o).modulusPair t = p) = {code p} := by
    ext t
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ht,he⟩
      obtain ⟨r,hr,rfl⟩ := mem_map.mp ht
      rw [decode] at he
      rw [he]
    · rintro rfl
      exact ⟨mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
  rw [he,sum_singleton]
  rfl
theorem coefficient_le_one (hf : BoundedOne f) {p : ℕ × ℕ}
    (hp : p ∈ (block A x j f o).modulusPairs x) :
    ‖(block A x j f o).modulusCoefficient x p‖ ≤ 1 := by
  rw [coefficient hp,Complex.norm_real,Real.norm_eq_abs]
  exact hf _
end H1Tail.Flow.PrimeBox
end
end
/- H1WuPrimeReturn -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2 H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def merged (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :=
  hardHBSiftedMergedError x (Ioc ⌊x⌋₊ ⌊2*x⌋₊) (block A x j f 0) hardHBSiftedMarkGate
theorem shell_identity (x : ℝ) (w : ℕ) :
    (∑ n ∈ shellPrimes x,
        (((if w ∣ n+2 then (1 : ℝ) else 0) - (w.totient : ℝ)⁻¹) : ℂ)) =
      (shellPrimeDiscrepancy x w : ℂ) := by
  simp [shellPrimeDiscrepancy,Complex.ofReal_sum,Finset.sum_sub_distrib,
    Nat.dvd_iff_mod_eq_zero,div_eq_mul_inv,nsmul_eq_mul]
  simp only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
theorem merged_eq {x : ℝ} (hx : 0 ≤ x) (A : Band) (j : ℕ)
    {f : ArithmeticFunction ℝ} (hf : OddSupport f) :
    merged A x j f = ((∑ q ∈ marks A x j, pairing (x^(Uniform.level A.a)) f
      (fun u => shellPrimeDiscrepancy x (q*u)) : ℝ) : ℂ) := by
  let B := block A x j f 0
  have hI (p : HardHBOriginalMarkedSieveTag 0) (hp : p ∈ B.tailTags x) :
      hardHBWuInteriorMark x (B.mark p) := by
    rw [show B = block A x j f 0 from rfl,tag_set] at hp
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hp
    exact (mark_data (mem_product.mp hr).1).2.1
  have he := hardHBSiftedMergedError_split_gate x (Ioc ⌊x⌋₊ ⌊2*x⌋₊) B hardHBSiftedMarkGate
  rw [hardHBWu_endpoint_zero_of_interior hx B hI,add_zero] at he
  change hardHBSiftedMergedError x _ B _ = _
  rw [← he,hardHBSiftedMergedError,show B = block A x j f 0 from rfl,tag_set,sum_map]
  simp only [if_true]
  change (∑ p ∈ pairs A x j, (f p.2 : ℂ) *
    ∑ n ∈ shellPrimes x, (((if p.1*(1*p.2) ∣ n+2 then (1 : ℝ) else 0) -
      ((p.1*(1*p.2)).totient : ℝ)⁻¹) : ℂ)) = _
  simp only [one_mul,shell_identity,pairs,sum_product,Complex.ofReal_sum]
  apply sum_congr rfl
  intro q hq
  rw [pairing,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  apply sum_subset (filter_subset _ _)
  intro u hu hnot
  have hz : f u = 0 := by
    by_contra h
    exact hnot (mem_filter.mpr ⟨hu,hf.coprime h⟩)
  simp [hz]
theorem first_eq {x : ℝ} (hx : 0 ≤ x) (A : Band)
    {f : ArithmeticFunction ℝ} (hf : OddSupport f) :
    (firstSum A x f : ℂ) = ∑ j ∈ hardHBWuFirstDyadicRange x, merged A x j f := by
  have hmap (q : ℕ) (hq : q ∈ Uniform.box x A.a A.b) :
      hardHBWuFirstDyadicIndex q ∈ hardHBWuFirstDyadicRange x := by
    have ht : q ∈ tailPrimeBand x := (mem_filter.mp (mem_filter.mp hq).1).1
    have hle : q ≤ ⌊2*x+2⌋₊ := (mem_Icc.mp (mem_filter.mp ht).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le_sub_right hle 1)))
  rw [firstSum,← sum_fiberwise_of_maps_to hmap,Complex.ofReal_sum]
  exact sum_congr rfl (fun j _ => (merged_eq hx A j hf).symm)
theorem modulus_range {x : ℝ} (hx : 1 ≤ x) (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ)
    (p : ℕ × ℕ) (hp : p ∈ (block A x j f 0).modulusPairs x) :
    0 < p.1*p.2 ∧ p.1*p.2 ≤ ⌊x⌋₊ := by
  rw [pair_set] at hp
  obtain ⟨hq,hr⟩ := mem_product.mp hp
  have hq₀ := (mem_filter.mp (mark_data hq).1).2.1.pos
  have hd := mem_Icc.mp (mem_filter.mp hr).1
  refine ⟨Nat.mul_pos hq₀ hd.1,Nat.le_floor ?_⟩
  obtain ⟨_,_,_,_,ht⟩ := mark_data hq
  have hx₀ := zero_lt_one.trans_le hx
  have hu : (p.2 : ℝ) ≤ x^(Uniform.level A.a) :=
    (Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp hd.2
  have hq' := (mem_filter.mp (mark_data hq).1).2.2.1
  have hx' : 1 < x := by
    rcases hx.eq_or_lt with he | he
    · subst x
      have h₅ := (mark_data hq).2.1.1
      have hpr := (mem_filter.mp (mark_data hq).1).2.1.two_le
      have hl : (2 : ℝ) ≤ p.1 := by exact_mod_cast hpr
      linarith only [h₅,pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hl 5]
    exact he
  have hq'' : (p.1 : ℝ) ≤ x^A.b := by
    have h := (mem_filter.mp hq).1
    rw [Uniform.box_interval hx' A.hi,mem_filter,mem_Ioc] at h
    exact (Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp h.1.2
  rw [Nat.cast_mul]
  refine (mul_le_mul hq'' hu (Nat.cast_nonneg _) (rpow_nonneg hx₀.le _)).trans ?_
  rw [← rpow_add hx₀]
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx
    (show A.b+Uniform.level A.a ≤ 1 by unfold Uniform.level; linarith only [A.hi,A.lo])
theorem threshold :
    ∀ᶠ x : ℝ in atTop, roughSiftingThreshold x ≤ (⌊x⌋₊ : ℝ) := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (4 : ℝ)] with x hll hx
  change 2 ≤ log (log x) at hll
  have hPower : 1/log (log x) ≤ (1/2 : ℝ) :=
    (div_le_iff₀ (by linarith : 0 < log (log x))).mpr (by linarith)
  calc
    _ ≤ x^(1/2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) hPower
    _ = Real.sqrt x := (Real.sqrt_eq_rpow _).symm
    _ ≤ x-1 := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith [sq_nonneg (x-4)])
    _ ≤ _ := by linarith [Nat.lt_floor_add_one x]
end H1Tail.Flow.PrimeBox
end
end

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailLambdaReturn


private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

private def kernel (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) : ℝ :=
  ∑ q ∈ marks A x j, if hardHBSiftedMarkGate k q then
    ∑ d ∈ residual A x, f d*hardHBPrimeDiscrepancy (q*d) k else 0

private def prefixValue (A : Band) (x y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ k ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k => k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))),
    ArithmeticFunction.vonMangoldt k*kernel A x j f k

private theorem kernel_eq (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    hardHBPrimeKernel ((block A x j f 0).modulusPairs x) ((block A x j f 0).modulusCoefficient x)
      hardHBSiftedMarkGate k = (kernel A x j f k : ℂ) := by
  rw [hardHBPrimeKernel,pair_set,pairs,Finset.sum_product,kernel,Complex.ofReal_sum]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : hardHBSiftedMarkGate k q
  · rw [if_pos h,Complex.ofReal_sum]
    refine sum_congr rfl fun d hd => ?_
    have hm : (q,d) ∈ (block A x j f 0).modulusPairs x := by
      rw [pair_set,pairs]
      exact mem_product.mpr ⟨hq,hd⟩
    rw [if_pos h,coefficient hm,Complex.ofReal_mul]
  · rw [if_neg h,Complex.ofReal_zero]
    exact sum_eq_zero fun _ _ => if_neg h

private theorem prefix_eq (A : Band) (x y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :
    hardHBSiftedLambda x y (block A x j f 0) = (prefixValue A x y j f : ℂ) := by
  rw [hardHBSiftedLambda,hardHBPrimeWeightedError,prefixValue,Complex.ofReal_sum,Finset.sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))
  · simp only [if_pos h,hardHBPrimeLambdaWeight,roughCoprimeWeight,one_mul,mul_one,
      kernel_eq,Complex.ofReal_mul]
  · simp only [if_neg h,hardHBPrimeLambdaWeight,roughCoprimeWeight,mul_zero,Complex.ofReal_zero,zero_mul]

private theorem rough_product_eq (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  apply Finset.prod_congr
  · ext p
    simp only [mem_filter]
    tauto
  · intro p _
    rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem physicalReturn : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  obtain ⟨D,hD,hD'⟩ := hardHBSiftedPrimeReturn_of_lambdaPrefixes
    (Tag := HardHBOriginalMarkedSieveTag 0) (Short := HardHBOrderSixShort 0) 0
  refine ⟨D,hD.le,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),threshold] with x hx₂ ht
  dsimp only
  intro a b ha hab he hn w hw hodd j E hE hPrefix
  let A : Band := ⟨a,b,ha,hab,he.trans (by norm_num),hn⟩
  have hx : 1≤x := by linarith
  have hx₀ : 0≤x := zero_le_one.trans hx
  have hpiece : ‖merged A x j w‖≤
      (E+D*1*(⌊2*x⌋₊:ℝ)^(3/4:ℝ))/log (⌊x⌋₊:ℝ) := by
    refine (hD' x (2*x) hx₂ (by linarith) (block A x j w 0) 1 E ht zero_le_one hE
      (modulus_range hx A j w) ?_ ?_).1
    · intro p hp
      rw [pow_zero,one_mul]
      exact coefficient_le_one hw hp
    · intro y hy
      rw [prefix_eq,Complex.norm_real,Real.norm_eq_abs]
      have hp := hPrefix y hy
      simp only [prefixValue,kernel,marks,box_data,H1Tail.Flow.PrimeBox.residual,Uniform.level,A,
        rough_product_eq,roughSiftingThreshold,hardHBWuFirstDyadicIndex,
        hardHBSiftedMarkGate,hardHBPrimeDiscrepancy,Finset.filter_filter] at hp ⊢
      refine (le_of_eq ?_).trans hp
      apply congrArg abs
      refine sum_congr rfl fun k _ => ?_
      apply congrArg (fun weight : ℝ => ArithmeticFunction.vonMangoldt k * weight)
      refine sum_congr rfl fun q _ => ?_
      refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
      refine sum_congr rfl fun d _ => ?_
      apply congrArg (fun value : ℝ => w d * value)
      exact congrArg₂ (fun left right : ℝ => left - right)
        (ite_cond_congr rfl) (ite_cond_congr rfl)
  rw [merged_eq hx₀ A j hodd,Complex.norm_real,Real.norm_eq_abs] at hpiece
  rw [marks,box_data x A.a A.b] at hpiece
  simpa only [hardHBWuFirstDyadicIndex,pairing,Uniform.level,
    H1Transfer.shellPrimeDiscrepancy,H1Transfer.shellPrimes,A,mul_one] using hpiece

end TailLambdaReturn

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1.H2 := TailLambdaReturn.physicalReturn

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
