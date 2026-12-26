import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1
import Mathlib
/-!
Restoration of the original distribution sum from the two physical estimates.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.Nat.DivisorHyperbolaPairs -/
section
namespace BombieriVinogradov
theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)
theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.DivisorReciprocal -/
section
namespace BombieriVinogradov
theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorHarmonicBound -/
section
namespace BombieriVinogradov
theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.TotientDivisorBound -/
section
namespace BombieriVinogradov
theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalTotient -/
section
namespace BombieriVinogradov
theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum -/
section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q
theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring
end BombieriVinogradov
end
/- H2CommonGcdWeight -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
end TwinH2.Linnik
end
end
/- H1BFIPrimePowers -/
section
open ArithmeticFunction Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion
namespace H1Transfer
noncomputable section
theorem bfiResidue_iff_dvd (d n : ℕ) : (-2 : ZMod d) = (n : ZMod d) ↔ d ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    calc
      (-2 : ZMod d) = ((n : ZMod d)+2)-2 := by rw [h]; ring
      _ = _ := by ring
end
end H1Transfer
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
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]
private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']
private theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → (1+Real.log x)^B ≤ C*x^δ := by
  obtain ⟨C,hC,hbound⟩ := powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow : x^(1-δ)*(C*x^δ) = C*x := calc
    _ = C*(x^(1-δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, show 1-δ+δ = 1 by ring, Real.rpow_one]
  have hb : x^(1-δ)*(1+Real.log x)^B ≤ C*x := by
    simpa only [pow_zero, div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := by
  let δ := ε/(d+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩ := fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L, by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hbound : (fouvryTau k n : ℝ)^A ≤ (C*K^δ)*x^(d*δ) := calc
    _ ≤ C*(n : ℝ)^δ := hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, mul_assoc]
  have htotal : d*δ+δ = ε := calc
    _ = δ*(d+1) := by ring
    _ = ε := div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln : 0 ≤ (1+Real.log x)^B := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ) := mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, htotal]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIExceptionalWeights -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private theorem shifted_divisor_power_moment_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (d k : ℕ) (hN : 1 ≤ N+d) :
    (∑ n ∈ S, (fouvryTau 2 (n+d) : ℝ)^k) ≤
      (N+d : ℝ)*(1+Real.log (N+d))^(2^k-1) := by
  let e : ℕ ↪ ℕ := ⟨fun n => n+d, fun _ _ h => Nat.add_right_cancel h⟩
  have hmap : S.map e ⊆ Ioc 0 (N+d) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp (hS hm)
    exact mem_Ioc.mpr ⟨hm0.trans_le (Nat.le_add_right m d),
      Nat.add_le_add_right hmN d⟩
  have hR : (1 : ℝ) ≤ ((N+d : ℕ) : ℝ) := by exact_mod_cast hN
  calc
    _ = ∑ n ∈ S.map e, (fouvryTau 2 n : ℝ)^k := (sum_map S e _).symm
    _ ≤ ∑ n ∈ Ioc 0 (N+d), (fouvryTau 2 n : ℝ)^k :=
      sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hb := sum_fouvryTau_pow_le_real (by norm_num : 1 ≤ (2 : ℕ)) k hR
      rw [Nat.floor_natCast] at hb
      simpa only [Nat.cast_pow, Nat.cast_add] using hb
theorem markedDivisorWeights_exceptional_set_sq_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (a b : ℕ) :
    let K := max (2^(4*a)-1) (2^(4*b)-1)
    (∑ n ∈ S, (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)^2 ≤
      (S.card : ℝ) * ((N : ℝ)+2) * (1+Real.log ((N : ℝ)+2))^K := by
  let K := max (2^(4*a)-1) (2^(4*b)-1)
  let F (n : ℕ) := (fouvryTau 2 n : ℝ)^a*(fouvryTau 2 (n+2) : ℝ)^b
  let L := 1+Real.log ((N : ℝ)+2)
  have hN : 1 ≤ N+2 := by omega
  have hnR : (1 : ℝ) ≤ (N : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hL : 1 ≤ L := by
    change 1 ≤ 1+Real.log ((N : ℝ)+2)
    linarith [Real.log_nonneg hnR]
  have hS' : S ⊆ Ioc 0 (N+2) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hS hn)).1,
      (mem_Ioc.mp (hS hn)).2.trans (Nat.le_add_right _ _)⟩
  have hL₁ : (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS' 0 (4*a) (by simpa only [add_zero] using hN)
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_left (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_ofNat, add_zero, L] using ha :
      (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^(2^(4*a)-1)).trans hb
  have hL₂ : (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS 2 (4*b) hN
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_right (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_ofNat] using ha :
      (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^(2^(4*b)-1)).trans hb
  have hFn (n : ℕ) : F n^2 ≤
      ((fouvryTau 2 n : ℝ)^(4*a)+(fouvryTau 2 (n+2) : ℝ)^(4*b))/2 := by
    have hpow (x : ℝ) (c : ℕ) : x^(4*c) = ((x^c)^2)^2 := by
      simp only [← pow_mul]
      congr 1
      omega
    rw [hpow, hpow]
    dsimp only [F]
    nlinarith [sq_nonneg (((fouvryTau 2 n : ℝ)^a)^2 - ((fouvryTau 2 (n+2) : ℝ)^b)^2)]
  have hMass : (∑ n ∈ S, F n^2) ≤ ((N : ℝ)+2)*L^K := by
    refine (sum_le_sum (fun n _ => hFn n)).trans ?_
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    linarith only [hL₁, hL₂]
  have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) F
  change _ ≤ (S.card : ℝ)*((N : ℝ)+2)*L^K
  simp only [← fouvryTau_two]
  change (∑ n ∈ S, F n)^2 ≤ _
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  calc
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, F n^2 := hCS
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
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
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
def roughShortTupleProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 * v.2.1 * v.2.2.1 * v.2.2.2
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
/- H1BTypeIIIHardRectanglePartition -/
section
noncomputable section
open Finset
open scoped Classical
namespace H1Tail.TypeIII
abbrev HardOriginalAtom := (ℕ × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
def hardOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) : ℕ :=
  roughShortTupleProduct v * (k.1*k.2.1*k.2.2)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardAssembly -/
section
noncomputable section
open Finset Filter
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
def hardAssemblyAtomProduct (z : HardOriginalAtom) : ℕ :=
  hardOriginalProduct z.2.1 z.2.2
private theorem hardAssembly_product_pair_fiber_card_le
    (T : Finset HardOriginalAtom) (qr : ℕ × ℕ) {n : ℕ} (hn : n ≠ 0) :
    (T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)).card ≤
      n.divisors.card^7 := by
  let V := n.divisors
  let R := (V ×ˢ (V ×ˢ (V ×ˢ V))) ×ˢ (V ×ˢ (V ×ˢ V))
  let U := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  have hMaps : Set.MapsTo Prod.snd (↑U : Set HardOriginalAtom) (↑R : Set _) := by
    intro z hz
    change z ∈ U at hz
    have hprod := (mem_filter.mp hz).2.2
    obtain ⟨w,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
    have he : m*d₀*d₁*d₂*(k₀*k₁*k₂) = n := hprod
    have hm : m ∣ n := ⟨d₀*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₀ : d₀ ∣ n := ⟨m*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₁ : d₁ ∣ n := ⟨m*d₀*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₂ : d₂ ∣ n := ⟨m*d₀*d₁*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₀ : k₀ ∣ n := ⟨m*d₀*d₁*d₂*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₁ : k₁ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₂, by rw [← he]; ac_rfl⟩
    have hk₂ : k₂ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₁, by rw [← he]; ac_rfl⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm,hn⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁,hn⟩,Nat.mem_divisors.mpr ⟨hd₂,hn⟩⟩⟩⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₁,hn⟩,Nat.mem_divisors.mpr ⟨hk₂,hn⟩⟩⟩⟩
  have hInjective : Set.InjOn Prod.snd (↑U : Set HardOriginalAtom) := by
    intro z hz z' hz' he
    change z ∈ U at hz
    change z' ∈ U at hz'
    exact Prod.ext ((mem_filter.mp hz).2.1.trans (mem_filter.mp hz').2.1.symm) he
  calc
    _ ≤ R.card := card_le_card_of_injOn Prod.snd hMaps hInjective
    _ = _ := by simp only [R,V,card_product]; ring
private theorem hardAssembly_residue_negTwo_iff (w n : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := by ring
      _ = _ := by rw [h,zero_sub]
private theorem hardAssembly_divisorCard_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.divisors.card ≤ n.divisors.card :=
  card_le_card fun _ he => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans hd,hn⟩
private theorem hardAssembly_residuePair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandResidueWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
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
    have h := card_le_card hU
    simp only [V,card_product,← pow_two] at h
    exact_mod_cast h
  calc
    _ = ∑ qr ∈ U, ((qr.1*qr.2).divisors.card : ℝ)^b := by
      simp only [U,sum_filter,hardBandResidueWeight,hardAssembly_residue_negTwo_iff]
      apply sum_congr rfl
      intro qr hqr
      split_ifs <;> simp
    _ ≤ ∑ _qr ∈ U, ((n+2).divisors.card : ℝ)^b := by
      apply sum_le_sum
      intro qr hqr
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast hardAssembly_divisorCard_le_of_dvd hn (mem_filter.mp hqr).2
    _ = (U.card : ℝ)*((n+2).divisors.card : ℝ)^b := by simp
    _ ≤ ((n+2).divisors.card : ℝ)^2*((n+2).divisors.card : ℝ)^b :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [pow_add]; ring
private theorem hardAssembly_principalPair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandPrincipalWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
      ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹ := by
  apply sum_le_sum
  intro qr hqr
  unfold hardBandPrincipalWeight
  split_ifs
  · exact le_of_eq (mul_comm _ _)
  · simp only [zero_mul]
    positivity
theorem hardAssemblyOriginalProduct_fiber_le
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ C*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*(n.divisors.card : ℝ)^(a+7) *
        (((n+2).divisors.card : ℝ)^(b+2) +
          ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) := by
  let U := T.filter (fun z => hardAssemblyAtomProduct z = n)
  let V (qr : ℕ × ℕ) := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  let g (qr : ℕ × ℕ) := ((qr.1*qr.2).divisors.card : ℝ)^b *
    (hardBandResidueWeight qr n + hardBandPrincipalWeight qr n)
  let H := C*(n.divisors.card : ℝ)^a
  let H' := C*(n.divisors.card : ℝ)^(a+7)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hH' : 0 ≤ H' := by dsimp only [H']; positivity
  have hg (qr : ℕ × ℕ) : 0 ≤ g qr := by
    have h₀ : 0 ≤ hardBandResidueWeight qr n := by
      unfold hardBandResidueWeight
      split_ifs <;> norm_num
    have h₁ : 0 ≤ hardBandPrincipalWeight qr n := by
      unfold hardBandPrincipalWeight
      split_ifs <;> positivity
    exact mul_nonneg (by positivity) (add_nonneg h₀ h₁)
  have hSplit : (∑ z ∈ U, ‖F z‖) = ∑ qr ∈ W, ∑ z ∈ V qr, ‖F z‖ := by
    calc
      _ = ∑ z ∈ U, ∑ qr ∈ W, if z.1 = qr then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        have hzW := hW z (mem_filter.mp hz).1
        simp [Finset.sum_ite_eq, hzW]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro qr hqr
        rw [← sum_filter]
        congr 1
        ext z
        simp only [U,V,mem_filter]
        tauto
  have hV (qr : ℕ × ℕ) :
      (∑ z ∈ V qr, ‖F z‖) ≤ H' * g qr := by
    have hCard : ((V qr).card : ℝ) ≤ (n.divisors.card : ℝ)^7 := by
      exact_mod_cast hardAssembly_product_pair_fiber_card_le T qr hn
    calc
      _ ≤ ∑ _z ∈ V qr, H*g qr := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hzT,hqr,he⟩ := mem_filter.mp hz
        have hh := hF z hzT
        rw [hqr,he] at hh
        simpa only [H,g,mul_assoc] using hh
      _ = ((V qr).card : ℝ)*(H*g qr) := by simp
      _ ≤ (n.divisors.card : ℝ)^7*(H*g qr) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hH (hg qr))
      _ = _ := by simp only [H,H',pow_add]; ring
  calc
    _ = _ := hSplit
    _ ≤ ∑ qr ∈ W, H'*g qr := sum_le_sum fun qr _ => hV qr
    _ = H'*((∑ qr ∈ W, hardBandResidueWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b) +
        (∑ qr ∈ W, hardBandPrincipalWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b)) := by
      rw [← mul_sum, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro qr hqr
      dsimp only [g]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hardAssembly_residuePair_weight_le W n b)
        (hardAssembly_principalPair_weight_le W n b)) hH'
private theorem hardAssembly_pairTotient_harmonic_le (W : Finset (ℕ × ℕ)) (b : ℕ)
    {X : ℝ} (hX : 1 ≤ X)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) ≤
      (1+Real.log X)^(2^(b+3)) := by
  exact (by
      let w (qr : ℕ × ℕ) := qr.1*qr.2
      let V := W.image w
      let p (u : ℕ) := (u.divisors.card : ℝ)^(b+1)/(u : ℝ)
      have hV (u : ℕ) (hu : u ∈ V) : 0 < u ∧ (u : ℝ) ≤ X := by
        obtain ⟨qr,hqr,rfl⟩ := mem_image.mp hu
        exact hW qr hqr
      have hCard (u : ℕ) (hu : u ∈ V) :
          ((W.filter fun qr => w qr = u).card : ℝ) ≤ (u.divisors.card : ℝ)^2 := by
        have hsub : (W.filter fun qr => w qr = u) ⊆ u.divisors ×ˢ u.divisors := by
          intro qr hqr
          have he : qr.1*qr.2 = u := (mem_filter.mp hqr).2
          have hd₀ : qr.1 ∣ u := ⟨qr.2,he.symm⟩
          have hd₁ : qr.2 ∣ u := ⟨qr.1,by rw [← he,Nat.mul_comm]⟩
          exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,(hV u hu).1.ne'⟩,
            Nat.mem_divisors.mpr ⟨hd₁,(hV u hu).1.ne'⟩⟩
        have hh := card_le_card hsub
        rw [card_product,← pow_two] at hh
        exact_mod_cast hh
      calc
        _ ≤ ∑ qr ∈ W, p (w qr) := by
          apply sum_le_sum
          intro qr hqr
          let u := w qr
          have hu : u ≠ 0 := (hW qr hqr).1.ne'
          have hphi : (u.totient : ℝ)⁻¹ ≤ (u.divisors.card : ℝ)/(u : ℝ) := by
            simpa only [fouvryTau_order_one hu,Nat.cast_one,mul_one,fouvryTau_two,one_div] using
              fouvryTau_div_totient_le 1 u
          calc
            _ ≤ (u.divisors.card : ℝ)^b*((u.divisors.card : ℝ)/(u : ℝ)) :=
              mul_le_mul_of_nonneg_left hphi (by positivity)
            _ = _ := by simp only [p,u,w,pow_succ,div_eq_mul_inv,mul_assoc]
        _ = ∑ u ∈ V, ∑ qr ∈ W.filter (fun qr => w qr = u), p u :=
          (sum_fiberwise_of_maps_to' (fun _ hqr => mem_image_of_mem w hqr) p).symm
        _ = ∑ u ∈ V, ((W.filter fun qr => w qr = u).card : ℝ)*p u := by
          simp only [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ V, (u.divisors.card : ℝ)^(b+3)/(u : ℝ) := by
          apply sum_le_sum
          intro u hu
          calc
            _ ≤ (u.divisors.card : ℝ)^2*p u :=
              mul_le_mul_of_nonneg_right (hCard u hu) (by dsimp only [p]; positivity)
            _ = _ := by rw [show b+3 = 2+(b+1) by omega,pow_add]; simp [p,div_eq_mul_inv,mul_assoc]
        _ ≤ ∑ u ∈ Ioc 0 ⌊X⌋₊, (fouvryTau (2^(b+3)) u : ℝ)/(u : ℝ) := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg
            (fun u hu => mem_Ioc.mpr ⟨(hV u hu).1,Nat.le_floor (hV u hu).2⟩)
            (fun _ _ _ => by positivity))
          apply sum_le_sum
          intro u hu
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          rw [← fouvryTau_two]
          exact_mod_cast fouvryTau_pow_le 2 (b+3) (hV u hu).1.ne'
        _ ≤ _ := sum_fouvryTau_div_le_real _ hX)
theorem hardAssemblyOriginalProduct_fiber_logEnvelope
    {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hMod : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ (C*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      (C*(1+(2+Real.log 4)^(2^(b+3)))*(Real.log x)^(k+2^(b+3))) *
        ((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) := by
  let L := Real.log x
  let P := 2^(b+3)
  let D := 2+Real.log (4 : ℝ)
  let W₀ := (n.divisors.card : ℝ)^(a+7)
  let W₁ := ((n+2).divisors.card : ℝ)^(b+2)
  have hLP : 1 ≤ L^P := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog P
  have hW₁ : 1 ≤ W₁ := by
    have hd : (1 : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩ :
        0 < (n+2).divisors.card)
    simpa only [one_pow,W₁] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd (b+2)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hx₀ := zero_lt_one.trans_le hx
  have hU : 0 ≤ 1+Real.log (4*x) := by linarith [Real.log_nonneg (show 1 ≤ 4*x by linarith)]
  have hLUpper : 1+Real.log (4*x) ≤ D*L := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [hh]
  have hHarm : (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*
        ((qr.1*qr.2).totient : ℝ)⁻¹) ≤ D^P*L^P := by
    refine (hardAssembly_pairTotient_harmonic_le W b (by linarith : 1 ≤ 4*x) hMod).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hU hLUpper P
  have hf := hardAssemblyOriginalProduct_fiber_le T W F a b
    (show 0 ≤ C*L^k by positivity) hW hF hn
  calc
    _ ≤ (C*L^k)*W₀*(W₁+(∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b *
          ((qr.1*qr.2).totient : ℝ)⁻¹)) := hf
    _ ≤ (C*L^k)*W₀*(W₁+D^P*L^P) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hHarm) (by dsimp only [W₀]; positivity)
    _ ≤ (C*L^k)*W₀*(W₁*L^P+W₁*(D^P*L^P)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [W₀]; positivity)
      exact add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLP (by positivity : 0 ≤ W₁))
        (by
          have hh := mul_le_mul_of_nonneg_right hW₁ (by positivity : 0 ≤ D^P*L^P)
          simpa only [one_mul] using hh)
    _ = _ := by simp only [L,D,P,W₀,W₁,pow_add]; ring
private theorem hardAssembly_projected_sum_sq_le
    (T : Finset HardOriginalAtom) (E : Finset ℕ) {X : ℕ} (hE : E ⊆ Ioc 0 X)
    (F : HardOriginalAtom → ℂ) (a b : ℕ) {C : ℝ}
    (hMaps : ∀ z ∈ T, hardAssemblyAtomProduct z ∈ E)
    (hFiber : ∀ n ∈ E, (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*((n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)) :
    ‖∑ z ∈ T, F z‖^2 ≤
      C^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^(max (2^(4*a)-1) (2^(4*b)-1)) := by
  let g (n : ℕ) := (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b
  have hNorm : ‖∑ z ∈ T, F z‖ ≤ C*∑ n ∈ E, g n := by
    calc
      _ ≤ ∑ z ∈ T, ‖F z‖ := norm_sum_le _ _
      _ = ∑ z ∈ T, ∑ n ∈ E, if hardAssemblyAtomProduct z = n then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        simp [Finset.sum_ite_eq,hMaps z hz]
      _ = ∑ n ∈ E, ∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖ := by
        rw [sum_comm]
        simp only [sum_filter]
      _ ≤ ∑ n ∈ E, C*g n := sum_le_sum hFiber
      _ = _ := (mul_sum ..).symm
  calc
    _ ≤ (C*∑ n ∈ E, g n)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm _
    _ = C^2*(∑ n ∈ E, g n)^2 := by ring
    _ ≤ C^2*((E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^
          (max (2^(4*a)-1) (2^(4*b)-1))) :=
      mul_le_mul_of_nonneg_left (markedDivisorWeights_exceptional_set_sq_le E hE a b) (sq_nonneg C)
    _ = _ := by ring
def hardAssemblyFixedSavingDepth (A a b k : ℕ) : ℕ :=
  A*2+((k+2^(b+3))*2 + max (2^(4*(a+7))-1) (2^(4*(b+2))-1))
theorem hardAssemblyProjectedAtoms_logSaving (A a b k : ℕ) {C₀ CE : ℝ}
    (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → 1 ≤ Real.log x →
      ∀ (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom) (E : Finset ℕ)
        (F : HardOriginalAtom → ℂ),
      E ⊆ Ioc 0 ⌊2*x⌋₊ →
      (E.card : ℝ) ≤ CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A a b k) →
      (∀ z ∈ T, z.1 ∈ W) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, hardAssemblyAtomProduct z ∈ E) →
      (∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖∑ z ∈ T, F z‖ ≤ C*x/(Real.log x)^A := by
  let P := 2^(b+3)
  let k₁ := k+P
  let K := max (2^(4*(a+7))-1) (2^(4*(b+2))-1)
  let J := hardAssemblyFixedSavingDepth A a b k
  let D := 2+Real.log (4 : ℝ)
  let C₁ := C₀*(1+D^P)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let C := Real.sqrt (4*(C₁^2+1)*(CE+1)*D^K)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx hlog W T E F hE hSize hW hMod hMaps hF
  let L := Real.log x
  let X := ⌊2*x⌋₊
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hX : (X : ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hX₂ : (X : ℝ)+2 ≤ 4*x := by linarith
  have hlog₀ : 0 ≤ 1+Real.log ((X:ℝ)+2) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ (X:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) X])]
  have hlog₁ : 1+Real.log ((X:ℝ)+2) ≤ D*L := by
    have h := Real.log_le_log (show 0 < (X:ℝ)+2 by positivity) hX₂
    rw [Real.log_mul (by norm_num) hx₀.ne'] at h
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [h,hh]
  have hFiber (n : ℕ) (hn : n ∈ E) :
      (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
        (C₁*L^k₁)*((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) :=
    hardAssemblyOriginalProduct_fiber_logEnvelope hx hlog T W F a b k hC₀ hW hMod hF
      (mem_Ioc.mp (hE hn)).1.ne'
  have hSq : ‖∑ z ∈ T, F z‖^2 ≤
      (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K :=
    hardAssembly_projected_sum_sq_le T E hE F (a+7) (b+2) hMaps hFiber
  have hPow : (L^k₁)^2*L^K*(L^A)^2 = L^J := by
    have hExp : k₁*2+K+A*2 = J := by
      dsimp only [J,hardAssemblyFixedSavingDepth,k₁,P,K]
      omega
    rw [← pow_mul L k₁ 2, ← pow_mul L A 2, ← pow_add, ← pow_add, hExp]
  have hConst : 4*C₁^2*CE*D^K ≤ C^2 := by
    have hC₁plus : 0 ≤ C₁^2+1 := add_nonneg (sq_nonneg _) zero_le_one
    have hCEplus : 0 ≤ CE+1 := add_nonneg hCE zero_le_one
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hDK := pow_nonneg hD.le K
    dsimp only [C]
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg h4 hC₁plus) hCEplus) hDK)]
    have h₁ : 4*C₁^2 ≤ 4*(C₁^2+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h4
    have h₂ : 4*C₁^2*CE ≤ 4*(C₁^2+1)*(CE+1) :=
      mul_le_mul h₁ (le_add_of_nonneg_right zero_le_one) hCE (mul_nonneg h4 hC₁plus)
    exact mul_le_mul_of_nonneg_right h₂ hDK
  have hTarget : 0 ≤ C*x/L^A := div_nonneg (mul_nonneg hC.le hx₀.le) (pow_nonneg hL.le A)
  have hSized : 0 ≤ CE*x/L^J := div_nonneg (mul_nonneg hCE hx₀.le) (pow_nonneg hL.le J)
  have hMainTerm : 0 ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hSized) (mul_nonneg (by norm_num) hx₀.le)
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hTarget ?_
  calc
    _ ≤ (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K := hSq
    _ ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x)*(D*L)^K :=
       mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSize (sq_nonneg _)) hX₂
           (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (sq_nonneg _) hSized))
         (pow_le_pow_left₀ hlog₀ hlog₁ K) (pow_nonneg hlog₀ K) hMainTerm
    _ = (4*C₁^2*CE*D^K)*(x/L^A)^2 := by
      rw [hPow.symm,mul_pow C₁,mul_pow D,div_pow]
      field_simp [hL.ne']
    _ ≤ C^2*(x/L^A)^2 := mul_le_mul_of_nonneg_right hConst (sq_nonneg _)
    _ = _ := by ring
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
def hardHBPrimeDiscrepancy (w n : ℕ) : ℝ :=
  (if w ∣ n+2 then 1 else 0) - (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0)
theorem hardHBPrimeDiscrepancy_eq_negTwo (w n : ℕ) :
    hardHBPrimeDiscrepancy w n =
      (if (n : ZMod w) = -2 then 1 else 0) -
        (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0) := by
  have h : (n : ZMod w) = -2 ↔ w ∣ n+2 :=
    eq_comm.trans (H1Transfer.bfiResidue_iff_dvd w n)
  simp only [hardHBPrimeDiscrepancy,h]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughSiftingThreshold_le_prime_of_coprime {z : ℝ} {n p : ℕ}
    (hn : n.Coprime (roughSiftingPrimeProduct z)) (hp : p.Prime) (hd : p ∣ n) :
    z ≤ (p : ℝ) := by
  by_contra! h
  have hmem : p ∈ (roughSiftingPrimeProduct z).primeFactors := by
    rw [roughSiftingPrimeProduct_primeFactors]
    exact mem_filter.mpr
      ⟨AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hp, Nat.le_floor h.le⟩, h⟩
  have hg := Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (roughSiftingPrimeProduct z) = 1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughCutoff -/
section
noncomputable section
open Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem eventually_roughOrdered_integerCutoff (B : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let z := ⌈roughSiftingThreshold x⌉₊-1
      1 ≤ z ∧ (Real.log x)^B ≤ (z : ℝ) ∧
      (∀ N : ℝ, 1 ≤ N → N ≤ x → 2*Real.exp (Real.sqrt (Real.log N)) ≤ (z : ℝ)) ∧
      ∀ p : ℕ, z < p ↔ roughSiftingThreshold x ≤ (p : ℝ) := by
  have hlarge : Tendsto (fun x : ℝ => (Real.log x)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
    hlarge.eventually_ge_atTop (4*((B : ℝ)+4))] with x hx hL hu
  let L := Real.log x
  let u := L^(1/4 : ℝ)
  let Z := roughSiftingThreshold x
  let z := ⌈Z⌉₊-1
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by positivity
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hBu : 4*(B : ℝ)+16 ≤ u := by linarith only [hu]
  have hu₁ : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hlogL : Real.log L ≤ 4*u := by
    have h := Real.log_le_sub_one_of_pos hu₀
    dsimp only [u] at h
    rw [Real.log_rpow hL₀] at h
    linarith
  have hu₂ : u^2 = Real.sqrt L := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hu₄ : u^4 = L := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hlogZ : Real.log Z = L/Real.log L := by
    dsimp only [Z, roughSiftingThreshold, L]
    rw [Real.log_rpow hx₀]
    ring
  have hroot : 2*u^2 ≤ Real.log Z := by
    rw [hlogZ, le_div_iff₀ (Real.log_pos hL), ← hu₄]
    calc
      _ ≤ 2*u^2*(4*u) := mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = u^3*8 := by ring
      _ ≤ u^3*u := by
        refine mul_le_mul_of_nonneg_left (show 8 ≤ u by linarith [Nat.cast_nonneg (α := ℝ) B])
          (by positivity)
      _ = _ := by ring
  have hBlog : (B : ℝ)*Real.log L ≤ u^2 := calc
    _ ≤ (B : ℝ)*(4*u) := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)
    _ = (4*(B : ℝ))*u := by ring
    _ ≤ u*u := mul_le_mul_of_nonneg_right (by linarith only [hBu]) hu₀.le
    _ = _ := by ring
  have h4 : Real.log 4 ≤ u^2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have hu₄' : 4 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
    nlinarith only [h,hu₄',mul_nonneg hu₀.le (sub_nonneg.mpr hu₁)]
  have hZ₀ : 0 < Z := Real.rpow_pos_of_pos hx₀ _
  have hlogCut : 2*L^B ≤ Z := by
    apply (Real.log_le_log_iff (by positivity) hZ₀).mp
    rw [Real.log_mul (by norm_num) (pow_pos hL₀ _).ne',Real.log_pow]
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 4 by norm_num)
    linarith only [hroot,hBlog,h4,h2]
  have hZ2 : 2 ≤ Z := by nlinarith only [hlogCut,one_le_pow₀ hL.le (n := B)]
  have hceil : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil _
  have hceil₁ : 1 ≤ ⌈Z⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈Z⌉₊ : ℝ) by linarith)
  have hz : Z/2 ≤ (z : ℝ) := by
    dsimp only [z]
    rw [Nat.cast_sub hceil₁, Nat.cast_one]
    linarith
  refine ⟨?_,by linarith only [hlogCut,hz],?_,?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith)
  · intro N hN hNx
    have hNs : Real.sqrt (Real.log N) ≤ u^2 := by
      rw [hu₂]
      exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNx)
    have hExp : 4*Real.exp (Real.sqrt (Real.log N)) ≤ Z := by
      apply (Real.log_le_log_iff (by positivity) hZ₀).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith only [hroot,hNs,h4]
    linarith only [hExp,hz]
  · intro p
    change ⌈Z⌉₊-1 < p ↔ Z ≤ (p : ℝ)
    rw [← Nat.ceil_le]
    omega
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
def fullLevelHBWeight (x : ℝ) : ℝ :=
  ((1+Real.log (2*x))*(Real.log x)^2)^12
end H1LowTail
end
end
/- H1BTypeIIFullLevelSquarefree -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem roughShort_not_squarefree_card_le (N Z : ℕ) (hZ : 1 ≤ Z) (hZN : Z ≤ N)
    (P : Finset ℕ) (hP : P ⊆ Ioc 0 N)
    (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z < p) :
    ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ (N : ℝ)/Z := by
  let U := Ico Z N
  let E (d : ℕ) := (Ioc 0 N).filter (fun n => (d+1)*(d+1) ∣ n)
  have hsub : P.filter (fun n => ¬Squarefree n) ⊆ U.biUnion E := by
    intro n hn
    have hPn := (mem_filter.mp hn).1
    have hnN := mem_Ioc.mp (hP hPn)
    have hs := (mem_filter.mp hn).2
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hpp⟩ := hs
    have hpd : p ∣ n := (dvd_mul_right p p).trans hpp
    have hpN := (Nat.le_of_dvd hnN.1 hpd).trans hnN.2
    have hpZ := hrough n hPn p hp hpd
    let d := p-1
    have hdp : d+1 = p := by dsimp only [d]; omega
    refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hP hPn, ?_⟩⟩
    rw [hdp]
    exact hpp
  have hc : ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ ∑ d ∈ U, ((E d).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := U) (t := E))
  have hpoint (d : ℕ) (hd : d ∈ U) :
      ((E d).card : ℝ) ≤ (N : ℝ)*(1/(d : ℝ)-1/((d : ℝ)+1)) := by
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (hZ.trans (mem_Ico.mp hd).1)
    have hstep : 0 < (d : ℝ)+1 := by positivity
    dsimp only [E]
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    calc
      _ ≤ (N : ℝ) / (((d+1)*(d+1) : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ)*(1/((d : ℝ)+1)^2) := by push_cast; ring
      _ ≤ (N : ℝ)*(1/((d : ℝ)*((d : ℝ)+1))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hd₀ hstep)
        nlinarith only [hstep]
      _ = _ := by field_simp; ring
  have hsum : (∑ d ∈ U, (1/(d : ℝ)-1/((d : ℝ)+1))) = 1/(Z : ℝ)-1/(N : ℝ) := by
    have he := sum_Ico_sub (fun k : ℕ => -(1/(k : ℝ))) hZN
    simpa only [U, Nat.cast_add, Nat.cast_one, neg_sub_neg] using he
  calc
    _ ≤ ∑ d ∈ U, (N : ℝ)*(1/(d : ℝ)-1/((d : ℝ)+1)) := hc.trans (sum_le_sum hpoint)
    _ = (N : ℝ)*(1/(Z : ℝ)-1/(N : ℝ)) := by rw [← mul_sum, hsum]
    _ ≤ _ := by
      calc
        _ ≤ (N : ℝ)*(1/(Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ 1/(N : ℝ)))
            (Nat.cast_nonneg _)
        _ = _ := mul_one_div _ _
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuOrderedSaving -/
section
noncomputable section
open Finset Filter H1Transfer H1LowTail
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem fullLevelHBWeight_le_logPower {x : ℝ} (hx : 1 < x) (hlog : 1 ≤ Real.log x) :
    fullLevelHBWeight x ≤ (3 : ℝ)^12*(Real.log x)^36 := by
  have hTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hBase : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hx).ne']
    linarith only [hTwo,hlog]
  have hBase₀ : 0 ≤ 1+Real.log (2*x) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx]))
  unfold fullLevelHBWeight
  calc
    _ ≤ ((3*Real.log x)*(Real.log x)^2)^12 :=
      pow_le_pow_left₀ (mul_nonneg hBase₀ (sq_nonneg _)) (mul_le_mul_of_nonneg_right hBase (sq_nonneg _)) _
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1WuTwoFactor -/
section
noncomputable section
open Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Two
def discrepancy (T P : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :=
  if Int.gcd (-2) d = 1 then bilinearDiscrepancy T P α β (-2) d else 0
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRough -/
section
noncomputable section
open Finset Real Filter H1AWu H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open scoped Classical Topology
namespace H1Tail
def ChenRough (Y : ℝ) (g : ArithmeticFunction ℝ) : Prop :=
  ∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCompanion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenPrimeFactors_card {r : ℕ} (hr : 0 < r) :
    r.primeFactors.card ≤ r.divisors.card := by
  exact card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hr.ne'⟩)
theorem chenCommonPrime {r s : ℕ} (hr : 0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors, p ∣ s := by
  have hn : r.gcd s ≠ 1 := h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchOverlapScale -/
section
noncomputable section
open Finset Real H1AWu H1Transfer Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail
theorem eventually_chenRow_cap {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, 1+log (x^2) ≤ x^a ∧
      ∀ n : ℕ, (n:ℝ) ≤ x^2 → (n.divisors.card:ℝ) ≤ x^a := by
  obtain ⟨C,hC,hτ⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A := 1)
    (K := 1) (d := 2) (by norm_num) (half_pos ha) (by norm_num) (by norm_num)
  have hlog := (isLittleO_log_rpow_rpow_atTop (1:ℝ) ha).bound (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),hlog,(tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (half_pos ha)).eventually_ge_atTop C] with x hx hl h₂ h₁
  have hx₀ := zero_lt_one.trans_le hx
  constructor
  · rw [rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hx),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] at hl
    rw [log_pow]
    push_cast
    linarith only [hl,h₂]
  · intro n hn
    by_cases hz : n = 0
    · simp only [hz,Nat.divisors_zero,card_empty,Nat.cast_zero]
      positivity
    have hn' : (n:ℝ) ≤ 1*x^(2:ℝ) := by rw [one_mul,rpow_two]; exact hn
    have h : (n.divisors.card:ℝ) ≤ C*x^(a/2) := by
      simpa only [fouvryTau_two,rpow_one,pow_zero,mul_one] using hτ hx (Nat.pos_of_ne_zero hz) hn'
    exact h.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ x^(a/2))).trans_eq
      (by rw [← rpow_add hx₀,add_halves]))
end H1Tail
end
end
/- H1WuWideAtoms -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem expand_bilinear (T U : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :
    (∑ m ∈ T, ∑ n ∈ U, α m*β n*hardHBPrimeDiscrepancy d (m*n)) =
      bilinearDiscrepancy T U α β (-2) d := by
  have hAtom (m n : ℕ) : α m*β n*hardHBPrimeDiscrepancy d (m*n) =
      (if Int.ModEq d ((m : ℤ)*n) (-2) then α m*β n else 0) -
        (if (m*n).Coprime d then α m*β n else 0)/(d.totient : ℝ) := by
    have hCong : Int.ModEq d ((m : ℤ)*n) (-2) ↔ d ∣ m*n+2 := by
      constructor
      · intro h
        have h' : (d : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by
          simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
            dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
        exact_mod_cast h'
      · intro h
        have h' : (d : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by exact_mod_cast h
        apply Int.modEq_iff_dvd.mpr
        apply dvd_neg.mp
        simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
    rw [hardHBPrimeDiscrepancy]
    simp only [div_eq_mul_inv]
    by_cases h : Int.ModEq d ((m : ℤ)*n) (-2)
    · rw [if_pos h,if_pos (hCong.mp h)]
      split_ifs <;> ring
    · rw [if_neg h,if_neg (fun h' => h (hCong.mpr h'))]
      split_ifs <;> ring
  unfold bilinearDiscrepancy
  simp_rw [hAtom,sum_sub_distrib,← sum_div]
def grid (V U T P : Finset ℕ) := (V ×ˢ U) ×ˢ (T ×ˢ P)
def pack (p : (ℕ × ℕ) × (ℕ × ℕ)) : HardOriginalAtom :=
  (p.1, (p.2.1, 1, 1, 1), (p.2.2, 1, 1))
theorem packed_product (p : (ℕ × ℕ) × (ℕ × ℕ)) :
    hardAssemblyAtomProduct (pack p) = p.2.1*p.2.2 := by
  simp only [pack,hardAssemblyAtomProduct,hardOriginalProduct,roughShortTupleProduct,mul_one]
def blockSum (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) :=
  ∑ q ∈ V, ∑ i ∈ U, w q*g i*discrepancy T P α β (q*i)
def packedWeight (w g α β : ℕ → ℝ) (z : HardOriginalAtom) : ℂ :=
  let d := z.1.1*z.1.2
  if Int.gcd (-2) d = 1 then
    ((w z.1.1*g z.1.2*(α z.2.1.1*β z.2.2.1*hardHBPrimeDiscrepancy d (hardAssemblyAtomProduct z)):ℝ) : ℂ)
  else 0
theorem packed_eq (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) :
    (blockSum V U T P w g α β : ℂ) =
      ∑ z ∈ (grid V U T P).image pack, packedWeight w g α β z := by
  have hinj : Function.Injective pack := by
    rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨e,f⟩,h,i⟩ he
    simpa only [pack,Prod.mk.injEq,and_true] using he
  rw [sum_image hinj.injOn,grid,sum_product]
  simp only [blockSum,Complex.ofReal_sum,sum_product]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  rw [discrepancy]
  by_cases hd : Int.gcd (-2) ((q*i:ℕ):ℤ) = 1
  · rw [if_pos hd,← expand_bilinear]
    simp only [packedWeight,packed_product,show ∀ m n, (pack ((q,i),m,n)).1 = (q,i) from
      fun _ _ => rfl,if_pos hd,mul_sum,Complex.ofReal_sum]
    rfl
  · rw [if_neg hd,mul_zero,Complex.ofReal_zero]
    symm
    refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
    exact if_neg hd
theorem packed_le (w g α β : ℕ → ℝ) {z : HardOriginalAtom} {A B : ℝ}
    (hw : |w z.1.1| ≤ 1) (hg : |g z.1.2| ≤ 1)
    (hα : |α z.2.1.1| ≤ A) (hβ : |β z.2.2.1| ≤ B) :
    ‖packedWeight w g α β z‖ ≤ A*B*(hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
      hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
  let n := hardAssemblyAtomProduct z
  have hh : |hardHBPrimeDiscrepancy (z.1.1*z.1.2) n| ≤
      hardBandResidueWeight z.1 n + hardBandPrincipalWeight z.1 n := by
    rw [hardHBPrimeDiscrepancy_eq_negTwo]
    unfold hardBandResidueWeight hardBandPrincipalWeight
    refine (abs_sub _ _).trans_eq ?_
    congr 1 <;> apply abs_of_nonneg <;> split_ifs <;> positivity
  have hA := (abs_nonneg _).trans hα
  have hB := (abs_nonneg _).trans hβ
  have hpos := (abs_nonneg _).trans hh
  unfold packedWeight
  dsimp only
  split
  · simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have h₁ := mul_le_mul hw hg (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul hα hβ (abs_nonneg _) hA
    simpa only [one_mul] using mul_le_mul h₁ (mul_le_mul h₂ hh (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hA hB) hpos
theorem split_block (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) (a : ℕ → Prop) :
    blockSum V U T P w g α β =
      blockSum V U T (P.filter a) w g α β + blockSum V U T (P.filter fun n => ¬a n) w g α β := by
  unfold blockSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [discrepancy,← expand_bilinear,← mul_add]
  split_ifs
  · rw [← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun m _ => (sum_filter_add_sum_filter_not P a _).symm)
  · rw [add_zero]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCenter -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open BombieriVinogradov.LargeSieve
open scoped Classical
namespace H1Tail
def chenUnitAverage (r n : ℕ) : ℝ := (if n.Coprime r then 1 else 0)/(r.totient:ℝ)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDensity -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenProper_rough {Y : ℝ} (hY : 0 < Y) {d r : ℕ} (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) (hd : d ∣ r) (hne : d ≠ r) :
    (d:ℝ) ≤ (r:ℝ)/Y := by
  have hx : r/d ≠ 1 := by
    intro h
    exact hne (by simpa only [h,mul_one] using Nat.mul_div_cancel' hd)
  obtain ⟨p,hp,hdp⟩ := Nat.exists_prime_and_dvd hx
  have hpr : p ∣ r := hdp.trans (Nat.div_dvd_of_dvd hd)
  have hle := (hy p (Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hr hd)
      (Nat.pos_of_dvd_of_pos hd hr)) hdp))
  apply (le_div_iff₀ hY).mpr
  exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans_eq
    (by exact_mod_cast Nat.mul_div_cancel' hd)
theorem chenTotient_rough {Y : ℝ} (hY : 0 < Y) {r : ℕ} (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) :
    (r:ℝ)-r.totient ≤ (r.divisors.card:ℝ)*(r/Y) := by
  have hid : (r:ℝ) = ∑ d ∈ r.divisors, (d.totient:ℝ) := by exact_mod_cast (Nat.sum_totient r).symm
  have hr' := Nat.mem_divisors.mpr (show r ∣ r ∧ r ≠ 0 from ⟨dvd_refl _,hr.ne'⟩)
  have hsum : (r:ℝ)-r.totient = ∑ d ∈ r.divisors.erase r, (d.totient:ℝ) := by
    rw [sub_eq_iff_eq_add,Finset.sum_erase_add _ _ hr']
    exact hid
  rw [hsum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (erase_subset r r.divisors))) (by positivity : 0 ≤ (r:ℝ)/Y))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro d hd
  obtain ⟨hne,hmem⟩ := mem_erase.mp hd
  exact (Nat.cast_le.mpr (Nat.totient_le d)).trans
    (chenProper_rough hY hr hy (Nat.dvd_of_mem_divisors hmem) hne)
theorem chenUnitAverage_rough {Y : ℝ} (hY : 0 < Y) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hy : ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ)) :
    |chenUnitAverage r n-1/(r:ℝ)| ≤
      (r.divisors.card:ℝ)/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0 := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hφ : (0:ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  rw [chenUnitAverage]
  by_cases hc : n.Coprime r
  · rw [if_pos hc,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hφ
      (Nat.cast_le.mpr (Nat.totient_le r))))]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
    calc
      _ = ((r:ℝ)-r.totient)/(r*r.totient:ℝ) := by field_simp
      _ ≤ ((r.divisors.card:ℝ)*(r/Y))/(r*r.totient:ℝ) :=
        div_le_div_of_nonneg_right (chenTotient_rough hY hr hy) (by positivity)
      _ = _ := by field_simp
  · obtain ⟨p,hp,hpr⟩ := chenCommonPrime hn hc
    have hp' := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpr,hr.ne'⟩
    rw [if_neg hc,zero_div,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 1/(r:ℝ))]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (single_le_sum (f := fun p : ℕ =>
      if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) (fun _ _ => by split_ifs <;> positivity) hp)
    rw [if_pos ⟨hy p hp',hpr⟩]
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchDensitySum -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace H1Tail
theorem chenPrimeAverage {Y : ℝ} (hY : 0 < Y) {X : ℕ} {S : Finset ℕ}
    (hs : S ⊆ Icc 1 X) {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ S, ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) ≤
      (n.divisors.card:ℝ)*(commonHarmonic X/Y) := by
  have hX := commonHarmonic_nonneg X
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (chenPrimeFactors_card hn))
    (by positivity : 0 ≤ commonHarmonic X/Y))
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  by_cases hpy : Y ≤ (p:ℝ)
  · have hp₀ := (Nat.prime_of_mem_primeFactors hp).pos
    simp only [hpy,true_and]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
    exact (sum_one_div_multiples_le X p hp₀).trans (div_le_div_of_nonneg_left hX hY hpy)
  · simp only [hpy,false_and,if_false,sum_const_zero]
    positivity
theorem chenDensity_sum {Y T : ℝ} (hY : 0 < Y) (hT : 1 ≤ T) {X : ℕ}
    (hlog : 1+log X ≤ T) (hX : 1 ≤ X) (hτ : ∀ m ≤ X, (m.divisors.card:ℝ) ≤ T)
    {S : Finset ℕ} (hs : S ⊆ Icc 1 X) {n : ℕ} (hn : 0 < n) (hnX : n ≤ X)
    {g : ArithmeticFunction ℝ} (hg : BoundedOne g) (hy : ChenRough Y g) :
    (∑ r ∈ S, |g r| * |chenUnitAverage r n-1/(r:ℝ)|) ≤ 2*T^3/Y := by
  have ht := zero_le_one.trans hT
  have hh : commonHarmonic X ≤ T :=
    (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log X).trans hlog
  have hφ : (∑ r ∈ S, 1/(r.totient:ℝ)) ≤ T^2 := by
    have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hX
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₀)) hlog _)
  calc
    _ ≤ ∑ r ∈ S, (T/Y*(1/(r.totient:ℝ))+
        ∑ p ∈ n.primeFactors, if Y ≤ (p:ℝ) ∧ p ∣ r then 1/(r:ℝ) else 0) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hr₀,hrx⟩ := mem_Icc.mp (hs hr)
      by_cases hgr : g r = 0
      · rw [hgr,abs_zero,zero_mul]
        exact add_nonneg (by positivity) (sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      refine (mul_le_of_le_one_left (abs_nonneg _) (hg r)).trans ?_
      refine (chenUnitAverage_rough hY hn hr₀ (hy r hgr)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hτ _ hrx) hY.le) (by positivity)) le_rfl
    _ ≤ T/Y*T^2+T*(T^2/Y) := by
      rw [sum_add_distrib,← mul_sum]
      have hhh : commonHarmonic X ≤ T^2 := hh.trans (by nlinarith only [hT])
      exact add_le_add (mul_le_mul_of_nonneg_left hφ (by positivity))
        ((chenPrimeAverage hY hs hn).trans (mul_le_mul (hτ _ hnX)
          (div_le_div_of_nonneg_right hhh hY.le) (div_nonneg (commonHarmonic_nonneg _) hY.le) ht))
    _ = _ := by ring
end H1Tail
end
end
/- H1WuEqualKernel -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def hit (q y : ℕ) : ℝ := if q ∣ y+2 then 1 else 0
def plain (q r n y : ℕ) : ℝ :=
  hit (q*r) y-(if n.Coprime r then 1/(r:ℝ) else 0)*hit q y
theorem hit_total (V : Finset ℕ) (y : ℕ) :
    (∑ q ∈ V, |hit q y|) ≤ ((y+2).divisors.card:ℝ) := by
  have h : V.filter (fun q => q ∣ y+2) ⊆ (y+2).divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,by omega⟩
  have he (q : ℕ) : |hit q y| = if q ∣ y+2 then (1:ℝ) else 0 := by
    unfold hit
    split_ifs <;> simp
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card h)
theorem totient_cap (q r : ℕ) : (q*r).totient ≤ q.totient*r := by
  rw [Nat.totient_eq_card_coprime]
  have hsub : (range (q*r)).filter (fun m => (q*r).Coprime m) ⊆
      (range (q*r)).filter (fun m => q.Coprime m) := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hm,(Nat.coprime_mul_iff_left.mp hc).1⟩
  refine (card_le_card hsub).trans ?_
  clear hsub
  induction r with
  | zero => simp
  | succ r ih =>
    have hu : range (q*r+q) = range (q*r) ∪ Ico (q*r) (q*r+q) := by
      ext m
      simp only [mem_range,mem_union,mem_Ico]
      omega
    rw [Nat.mul_succ,hu,filter_union,Nat.mul_succ]
    refine (card_union_le _ _).trans (Nat.add_le_add ih ?_)
    exact (Nat.filter_coprime_Ico_eq_totient q (q*r)).le
theorem unit_cap {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (y : ℕ) :
    |chenUnitAverage q y/(r:ℝ)-chenUnitAverage (q*r) y| ≤
      1/(q.totient:ℝ)*|chenUnitAverage r y-1/(r:ℝ)| := by
  have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hp' : (0:ℝ) < r.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)
  have hu : (0:ℝ) < (q*r).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos hq hr))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  unfold chenUnitAverage
  by_cases hq' : y.Coprime q
  case neg =>
    have h : ¬y.Coprime (q*r) := fun h => hq' (Nat.coprime_mul_iff_right.mp h).1
    rw [if_neg hq',if_neg h,zero_div,zero_div,zero_div,sub_zero,abs_zero]
    positivity
  by_cases hc : y.Coprime r
  case neg =>
    have h : ¬y.Coprime (q*r) := fun h => hc (Nat.coprime_mul_iff_right.mp h).2
    rw [if_pos hq',if_neg h,if_neg hc,zero_div,zero_div,sub_zero,zero_sub,abs_neg,
      abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact le_of_eq (by ring)
  rw [if_pos hq',if_pos (Nat.coprime_mul_iff_right.mpr ⟨hq',hc⟩),if_pos hc,
    show 1/(q.totient:ℝ)/r = 1/((q.totient:ℝ)*r) by ring]
  have hl : (q.totient:ℝ)*r.totient ≤ (q*r).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q r
  have hh : ((q*r).totient:ℝ) ≤ (q.totient:ℝ)*r := by exact_mod_cast totient_cap q r
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hu hh)),
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp' (Nat.cast_le.mpr (Nat.totient_le r))))]
  refine (sub_le_sub (one_div_le_one_div_of_le (mul_pos hp hp') hl) le_rfl).trans_eq ?_
  ring
theorem discrepancy_hit (q y : ℕ) : hardHBPrimeDiscrepancy q y = hit q y-chenUnitAverage q y := by
  unfold hardHBPrimeDiscrepancy hit chenUnitAverage
  split_ifs <;> simp only [zero_div,one_div]
theorem plain_error {q r n y : ℕ} (hq : 0 < q) (hr : 0 < r) (hn : n ∣ y) :
    |hardHBPrimeDiscrepancy (q*r) y-plain q r n y-hardHBPrimeDiscrepancy q y/(r:ℝ)| ≤
      (1/(q.totient:ℝ)+|hit q y|)*|chenUnitAverage r y-1/(r:ℝ)| := by
  have he : hardHBPrimeDiscrepancy (q*r) y-plain q r n y-hardHBPrimeDiscrepancy q y/(r:ℝ) =
      chenUnitAverage q y/(r:ℝ)-chenUnitAverage (q*r) y+
      hit q y*((if n.Coprime r then 1/(r:ℝ) else 0)-1/(r:ℝ)) := by
    rw [discrepancy_hit,discrepancy_hit,plain]
    ring
  rw [he,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (unit_cap hq hr y) ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hc : n.Coprime r
  · rw [if_pos hc,sub_self,abs_zero]; exact abs_nonneg _
  have hy : ¬y.Coprime r := fun h => hc (h.of_dvd_left hn)
  rw [if_neg hc,chenUnitAverage,if_neg hy,zero_div]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualDensity -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def densityError (V U : Finset ℕ) (w g : ℕ → ℝ) (n y : ℕ) : ℝ :=
  ∑ q ∈ V, ∑ r ∈ U, w q*g r*(hardHBPrimeDiscrepancy (q*r) y-plain q r n y-
    hardHBPrimeDiscrepancy q y/(r:ℝ))
theorem density_error_bound {Y T : ℝ} (hY : 0 < Y) (hT : 1 ≤ T) {X : ℕ}
    (hlog : 1+log X ≤ T) (hX : 1 ≤ X) (hτ : ∀ m ≤ X, (m.divisors.card:ℝ) ≤ T)
    {V U : Finset ℕ} (hV : V ⊆ Icc 1 X) (hU : U ⊆ Icc 1 X)
    {w g : ℕ → ℝ} (hw : ∀ q ∈ V, |w q| ≤ 1) (hg : ∀ r ∈ U, |g r| ≤ 1)
    (hy : ∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, Y ≤ (p:ℝ))
    {n y : ℕ} (hn : n ∣ y) (hy₀ : 0 < y) (hyX : y+2 ≤ X) :
    |densityError V U w g n y| ≤ 4*T^5/Y := by
  have ht := zero_le_one.trans hT
  have hφ : (∑ q ∈ V, 1/(q.totient:ℝ)) ≤ T^2 := by
    have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hX
    refine (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by positivity)).trans ?_
    exact (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq X).trans
      (pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg h₀)) hlog _)
  have h₁ : (∑ q ∈ V, (1/(q.totient:ℝ)+|hit q y|)) ≤ 2*T^2 := by
    rw [sum_add_distrib]
    have hhit := (hit_total V y).trans (hτ _ hyX)
    nlinarith only [hhit,hφ,hT]
  have hz : 0 ∉ U := by
    intro h
    have := (mem_Icc.mp (hU h)).1
    omega
  let f : ArithmeticFunction ℝ := ⟨fun r => if r ∈ U then g r else 0, if_neg hz⟩
  have he (r : ℕ) (hr : r ∈ U) : f r = g r := if_pos hr
  have he' (r : ℕ) (hr : r ∉ U) : f r = 0 := if_neg hr
  have hf : BoundedOne f := by
    intro r
    by_cases hr : r ∈ U
    · exact (congrArg abs (he _ hr)).trans_le (hg _ hr)
    · rw [he' _ hr,abs_zero]; exact zero_le_one
  have hr : ChenRough Y f := by
    intro r hr
    have hm : r ∈ U := Classical.byContradiction fun h => hr (he' _ h)
    exact hy r (fun h => hr ((he _ hm).trans h))
  have h₂ := chenDensity_sum hY hT hlog hX hτ hU hy₀ (by omega) hf hr
  refine le_trans ?_ ((mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => by positivity))
    (by positivity)).trans_eq (by ring))
  rw [sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hq₀ := (mem_Icc.mp (hV hq)).1
  have hr₀ := (mem_Icc.mp (hU hr)).1
  rw [he _ hr,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hw _ hq))
    (plain_error hq₀ hr₀ hn) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  ring
theorem eventually_density_error {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (V U : Finset ℕ) (w g : ℕ → ℝ),
    (∀ q ∈ V, 0 < q ∧ (q:ℝ) ≤ x) → (∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x) →
    (∀ q ∈ V, |w q| ≤ 1) → (∀ r ∈ U, |g r| ≤ 1) →
    (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    ∀ (n y : ℕ), n ∣ y → 0 < y → (y:ℝ) ≤ 4*x →
    |densityError V U w g n y| ≤ 4/x^(η/2) := by
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_chenRow_cap
    (show 0 < η/10 by positivity)] with x hx hcap
  intro V U w g hV hU hw hg hy n y hn hy₀ hyX
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hX : 1 ≤ ⌊x^2⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ hx₁ : 1 ≤ x^2))
  have hX' : (1:ℝ) ≤ ⌊x^2⌋₊ := by exact_mod_cast hX
  have hlog := (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX')
    (Nat.floor_le (sq_nonneg x)))).trans hcap.1
  have hτ (m : ℕ) (hm : m ≤ ⌊x^2⌋₊) :=
    hcap.2 m ((Nat.cast_le.mpr hm).trans (Nat.floor_le (sq_nonneg x)))
  have ht : 1 ≤ x^(η/10) := one_le_rpow hx₁ (by positivity)
  have hsub {S : Finset ℕ} (hS : ∀ d ∈ S, 0 < d ∧ (d:ℝ) ≤ x) : S ⊆ Icc 1 ⌊x^2⌋₊ :=
    fun d hd => mem_Icc.mpr ⟨(hS _ hd).1,Nat.le_floor ((hS _ hd).2.trans (by nlinarith only [hx]))⟩
  have hy' : y+2 ≤ ⌊x^2⌋₊ := Nat.le_floor (by push_cast; nlinarith only [hyX,hx])
  refine (density_error_bound (rpow_pos_of_pos hx₀ η) ht hlog hX hτ (hsub hV) (hsub hU)
    hw hg hy hn hy₀ hy').trans_eq ?_
  rw [← rpow_natCast _ 5,← rpow_mul hx₀.le,show (η/10)*((5:ℕ):ℝ) = η/2 by push_cast; ring,
    show x^η = x^(η/2)*x^(η/2) by rw [← rpow_add hx₀,add_halves]]
  field_simp
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSplit -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def oddPart (V : Finset ℕ) := V.filter fun q => (2:ℕ).Coprime q
def active (U : Finset ℕ) (g : ℕ → ℝ) := (oddPart U).filter fun r => g r ≠ 0
def plainSum (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) : ℝ :=
  ∑ m ∈ T, ∑ n ∈ P, α m*β n*(∑ q ∈ V, ∑ r ∈ U, w q*g r*plain q r n (m*n))
def remainder (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) : ℝ :=
  ∑ m ∈ T, ∑ n ∈ P, α m*β n*densityError V U w g n (m*n)
def outerTerm (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) : ℝ :=
  (∑ q ∈ V, w q*bilinearDiscrepancy T P α β (-2) q)*(∑ r ∈ U, g r/(r:ℝ))
theorem block_odd (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) :
    blockSum V U T P w g α β = ∑ q ∈ oddPart V, ∑ r ∈ active U g,
      w q*g r*bilinearDiscrepancy T P α β (-2) (q*r) := by
  unfold blockSum active oddPart
  rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  have he (r : ℕ) : Int.gcd (-2) ((q*r:ℕ):ℤ) = 1 ↔ (2:ℕ).Coprime q ∧ (2:ℕ).Coprime r :=
    Nat.coprime_mul_iff_right
  by_cases hc : (2:ℕ).Coprime q
  · rw [if_pos hc,sum_filter,sum_filter]
    apply sum_congr rfl
    intro r hr
    by_cases h : g r = 0
    · simp only [h,mul_zero,zero_mul,ne_eq,not_true_eq_false,if_false,ite_self]
    by_cases hr' : (2:ℕ).Coprime r
    · rw [discrepancy,if_pos ((he r).mpr ⟨hc,hr'⟩),if_pos hr',if_pos h]
    · rw [discrepancy,if_neg (fun h => hr' ((he r).mp h).2),if_neg hr',mul_zero]
  · rw [if_neg hc]
    exact sum_eq_zero fun r _ => by rw [discrepancy,if_neg (fun h => hc ((he r).mp h).1),mul_zero]
theorem exchange_four (V U T P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ m ∈ T, ∑ n ∈ P, ∑ q ∈ V, ∑ r ∈ U, F q r m n) =
      ∑ q ∈ V, ∑ r ∈ U, ∑ m ∈ T, ∑ n ∈ P, F q r m n := by
  simpa only [sum_product] using
    (sum_comm (s := T ×ˢ P) (t := V ×ˢ U) (f := fun a b => F b.1 b.2 a.1 a.2))
theorem block_recover (V U T P : Finset ℕ) (w g α β : ℕ → ℝ) :
    blockSum V U T P w g α β = plainSum (oddPart V) (active U g) T P w g α β +
      outerTerm (oddPart V) (active U g) T P w g α β +
      remainder (oddPart V) (active U g) T P w g α β := by
  rw [block_odd,add_right_comm]
  unfold plainSum outerTerm remainder densityError
  rw [sum_mul_sum]
  simp only [mul_sum]
  rw [exchange_four (oddPart V) (active U g) T P,exchange_four (oddPart V) (active U g) T P]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  rw [← expand_bilinear,← expand_bilinear]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S : Finset ℕ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hS : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ Z) : (S.card:ℝ) ≤ Z := by
  have hsub : S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs : S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
theorem eventually_remainder {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (ν : ℝ) (V U T P : Finset ℕ) (w g α β : ℕ → ℝ),
    (∀ q ∈ V, 0 < q ∧ (q:ℝ) ≤ x) → (∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x) →
    (∀ q ∈ V, |w q| ≤ 1) → (∀ r ∈ U, |g r| ≤ 1) →
    (∀ r, g r ≠ 0 → ∀ p ∈ r.primeFactors, x^η ≤ (p:ℝ)) →
    (∀ m ∈ T, 0 < m ∧ (m:ℝ) ≤ 2*x^(1-ν)) →
    (∀ n ∈ P, 0 < n ∧ (n:ℝ) ≤ 2*x^ν) →
    (∀ m ∈ T, |α m| ≤ fullLevelHBWeight x) →
    (∀ n ∈ P, |β n| ≤ fullLevelHBWeight x) →
    |remainder V U T P w g α β| ≤ 16*(3:ℝ)^24*x/(log x)^N := by
  have hLog := (isLittleO_log_rpow_rpow_atTop ((N+72:ℕ):ℝ) (half_pos hη)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_density_error hη,hLog,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x herr hpow hx hl
  intro ν V U T P w g α β hV hU hw hg hy hT hP hα hβ
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hlog : (log x)^(N+72) ≤ x^(η/2) := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl₀.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _),one_mul] using hpow
  have hp : 2*x^(1-ν)*(2*x^ν) = 4*x := by
    rw [mul_mul_mul_comm,← rpow_add hx₀,sub_add_cancel,rpow_one]
    ring
  have hc := (mul_le_mul (card_scale (by positivity) hT) (card_scale (by positivity) hP)
    (Nat.cast_nonneg _) (by positivity)).trans_eq hp
  have hW := fullLevelHBWeight_le_logPower hx hl
  let W := 3^12*(log x)^36
  have hW₀ : 0 ≤ W := by unfold W; positivity
  calc
    _ ≤ ∑ _m ∈ T, ∑ _n ∈ P, W*W*(4/x^(η/2)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      have he := herr V U w g hV hU hw hg hy n (m*n) (dvd_mul_left _ _)
        (Nat.mul_pos (hT _ hm).1 (hP _ hn).1) (by
          rw [Nat.cast_mul]
          exact (mul_le_mul (hT _ hm).2 (hP _ hn).2 (Nat.cast_nonneg _) (by positivity)).trans_eq hp)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul ((hα _ hm).trans hW) ((hβ _ hn).trans hW)
        (abs_nonneg _) hW₀) he (abs_nonneg _) (by positivity)
    _ = (T.card:ℝ)*P.card*(W*W*(4/x^(η/2))) := by simp only [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ 4*x*(W*W*(4/x^(η/2))) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ 4*x*(W*W*(4/(log x)^(N+72))) := by gcongr
    _ = _ := by unfold W; rw [pow_add]; field_simp; ring
theorem harmonic_inner {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x)
    {U : Finset ℕ} {g : ℕ → ℝ} (hU : ∀ r ∈ U, 0 < r ∧ (r:ℝ) ≤ x)
    (hg : ∀ r ∈ U, |g r| ≤ 1) :
    |∑ r ∈ U, g r/(r:ℝ)| ≤ 2*log x := by
  have hX : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
  have hX' : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hX
  have hs : U ⊆ Icc 1 ⌊x⌋₊ := fun r hr => mem_Icc.mpr ⟨(hU r hr).1,Nat.le_floor (hU r hr).2⟩
  calc
    _ ≤ ∑ r ∈ U, 1/(r:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      exact div_le_div_of_nonneg_right (hg _ hr) (Nat.cast_nonneg _)
    _ ≤ ∑ r ∈ Icc 1 ⌊x⌋₊, 1/(r:ℝ) := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ 1+log ⌊x⌋₊ := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
    _ ≤ _ := by linarith only [hl,log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_lt_one.trans hx).le)]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFactor -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem sum_conv {f outer inner : ArithmeticFunction ℝ} {L Q₁ Q₂ : ℝ}
    (hf : SupportedAt f L) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hL : L ≤ Q₁*Q₂)
    (hOuterQ : SupportedAt outer Q₁) (hInnerQ : SupportedAt inner Q₂)
    (hFactor : f = outer*inner) :
    ∀ (mark : ℕ) (F : ℕ → ℝ),
        (∑ d ∈ Icc 1 ⌊L⌋₊, f d*F (mark*d)) =
          ∑ i ∈ Icc 1 ⌊Q₁⌋₊, ∑ j ∈ Icc 1 ⌊Q₂⌋₊, outer i*inner j*F ((mark*i)*j) := by
  intro mark F
  let L' := Q₁*Q₂
  have hQ : Q₁*Q₂ = L' := rfl
  have hlift : (∑ d ∈ Icc 1 ⌊L⌋₊, f d*F (mark*d)) = ∑ d ∈ Icc 1 ⌊L'⌋₊, f d*F (mark*d) := by
    apply sum_subset (Icc_subset_Icc le_rfl (Nat.floor_mono hL))
    intro d hd hnot
    have he : f d = 0 := by
      by_contra h
      exact hnot (mem_Icc.mpr ⟨(mem_Icc.mp hd).1,Nat.le_floor (hf d h)⟩)
    rw [he,zero_mul]
  rw [hlift]
  let S := Icc 1 ⌊Q₁⌋₊ ×ˢ Icc 1 ⌊Q₂⌋₊
  let D := Icc 1 ⌊L'⌋₊
  let prod (p : ℕ × ℕ) := p.1*p.2
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : prod p ∈ D := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hi₀ hj₀,Nat.le_floor (by
      change ((p.1*p.2 : ℕ) : ℝ) ≤ L'
      rw [Nat.cast_mul,← hQ]
      exact mul_le_mul ((Nat.cast_le.mpr hi₁).trans (Nat.floor_le (by linarith only [hQ₁])))
        ((Nat.cast_le.mpr hj₁).trans (Nat.floor_le (by linarith only [hQ₂])))
        (Nat.cast_nonneg _) (by linarith only [hQ₁]))⟩
  rw [hFactor]
  calc
    _ = ∑ d ∈ D, ∑ p ∈ d.divisorsAntidiagonal, outer p.1*inner p.2*F (mark*d) := by
      simp only [D,ArithmeticFunction.mul_apply,sum_mul]
    _ = ∑ d ∈ D, ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*prod p) := by
      apply sum_congr rfl
      intro d hd
      have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hd).1
      have hpSub : S.filter (fun p => prod p = d) ⊆ d.divisorsAntidiagonal := fun p hp =>
        Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,hd₀⟩
      calc
        _ = ∑ p ∈ S.filter (fun p => prod p = d), outer p.1*inner p.2*F (mark*d) := by
          symm
          apply sum_subset hpSub
          intro p hp hOut
          obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          by_cases ho : outer p.1 = 0
          · simp [ho]
          by_cases hi : inner p.2 = 0
          · simp [hi]
          have hpos := mul_ne_zero_iff.mp (he.symm ▸ hd₀ : p.1*p.2 ≠ 0)
          exact (hOut (mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.1,Nat.le_floor (hOuterQ _ ho)⟩,
              mem_Icc.mpr ⟨Nat.pos_of_ne_zero hpos.2,Nat.le_floor (hInnerQ _ hi)⟩⟩,he⟩)).elim
        _ = _ := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ S, outer p.1*inner p.2*F (mark*prod p) :=
      sum_fiberwise_of_maps_to hMap (fun p => outer p.1*inner p.2*F (mark*prod p))
    _ = _ := by simp only [S,sum_product,prod,Nat.mul_assoc]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideProjection -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def thinDepth (N : ℕ) := hardAssemblyFixedSavingDepth N 0 0 72
theorem thin (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → 1 ≤ log x →
    ∀ (V U T P : Finset ℕ) (w g α β : ℕ → ℝ),
      (∀ q ∈ V, ∀ i ∈ U, 0 < q*i ∧ ((q*i:ℕ):ℝ) ≤ 8*x) →
      (∀ m ∈ T, ∀ n ∈ P, 0 < m*n ∧ ((m*n:ℕ):ℝ) ≤ 4*x) →
      (T.card:ℝ)*P.card ≤ 4*x/(log x)^(thinDepth N) →
      (∀ q ∈ V, |w q| ≤ 1) → (∀ i ∈ U, |g i| ≤ 1) →
      (∀ m ∈ T, |α m| ≤ fullLevelHBWeight x) → (∀ n ∈ P, |β n| ≤ fullLevelHBWeight x) →
      |blockSum V U T P w g α β| ≤ C*x/(log x)^N := by
  let K := thinDepth N
  obtain ⟨C,hC,hproj⟩ := hardAssemblyProjectedAtoms_logSaving N 0 0 72
    (C₀ := (3:ℝ)^24) (CE := 2*2^K) (by positivity) (by positivity)
  refine ⟨2*C,by positivity,?_⟩
  intro x hx hl V U T P w g α β hMod hProd hCard hw hg hα hβ
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hl₀ := log_pos hx₁
  have hl₂ : log x ≤ log (2*x) := log_le_log hx₀ (by linarith only [hx])
  have hl₃ : log (2*x) ≤ 2*log x := by
    rw [log_mul (by norm_num) hx₀.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) hx]
  let E := (T ×ˢ P).image fun p => p.1*p.2
  let G := (grid V U T P).image pack
  let W := V ×ˢ U
  have hE : E ⊆ Ioc 0 ⌊2*(2*x)⌋₊ := by
    intro n hn
    obtain ⟨⟨m,k⟩,h,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hk⟩ := mem_product.mp h
    obtain ⟨hp,hp'⟩ := hProd m hm k hk
    exact mem_Ioc.mpr ⟨hp,Nat.le_floor (hp'.trans_eq (by ring))⟩
  have hc : (E.card:ℝ) ≤ (2*2^K)*(2*x)/(log (2*x))^K := by
    have hi : E.card ≤ T.card*P.card := card_image_le.trans_eq (card_product _ _)
    calc
      _ ≤ (T.card:ℝ)*P.card := by exact_mod_cast hi
      _ ≤ 4*x/(log x)^K := hCard
      _ = (2*2^K)*(2*x)/(2*log x)^K := by rw [mul_pow]; field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (hl₀.trans_le hl₂) _)
        (pow_le_pow_left₀ (hl₀.trans_le hl₂).le hl₃ _)
  have hm (z : HardOriginalAtom) (hz : z ∈ G) :
      z.1 ∈ W ∧ z.2.1.1 ∈ T ∧ z.2.2.1 ∈ P ∧ hardAssemblyAtomProduct z ∈ E := by
    obtain ⟨p,h,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact ⟨h₁,(mem_product.mp h₂).1,(mem_product.mp h₂).2,
      mem_image.mpr ⟨p.2,h₂,(packed_product p).symm⟩⟩
  have hw' := fullLevelHBWeight_le_logPower hx₁ hl
  have hW : 0 ≤ fullLevelHBWeight x := by unfold fullLevelHBWeight; positivity
  have hh : fullLevelHBWeight x*fullLevelHBWeight x ≤ (3:ℝ)^24*log (2*x)^72 := by
    calc
      _ ≤ (3^12*(log x)^36)*(3^12*(log x)^36) := mul_le_mul hw' hw' hW (by positivity)
      _ = (3:ℝ)^24*log x^72 := by ring
      _ ≤ _ := by gcongr
  rw [← Real.norm_eq_abs,← Complex.norm_real,packed_eq]
  refine (hproj (x := 2*x) (by linarith only [hx]) (hl.trans hl₂) W G E
    (packedWeight w g α β) hE hc (fun z hz => (hm z hz).1) ?_ (fun z hz => (hm z hz).2.2.2) ?_).trans ?_
  · intro p hp
    obtain ⟨hq,hi⟩ := mem_product.mp hp
    exact ⟨(hMod _ hq _ hi).1,(hMod _ hq _ hi).2.trans_eq (by ring)⟩
  · intro z hz
    obtain ⟨h,h₁,h₂,_⟩ := hm z hz
    obtain ⟨hq,hi⟩ := mem_product.mp h
    simp only [pow_zero,mul_one]
    refine (packed_le w g α β (z := z) (hw _ hq) (hg _ hi) (hα _ h₁) (hβ _ h₂)).trans ?_
    apply mul_le_mul_of_nonneg_right hh
    unfold hardBandResidueWeight hardBandPrincipalWeight
    split_ifs <;> positivity
  · rw [show C*(2*x) = 2*C*x by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl₀.le hl₂ _)
theorem eventually_few (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, 1/3 ≤ v →
      let P := fullLevelShortSupport x v
      ((P.filter fun n => ¬Squarefree n).card : ℝ) ≤ 2*x^v/(log x)^A := by
  have hLogs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_roughOrdered_integerCutoff A,eventually_gt_atTop (1 : ℝ),
    hLogs.eventually_ge_atTop 3] with x hCut hx hloglog
  intro v hv P
  let N := ⌊2*x^v⌋₊
  let Z := ⌈roughSiftingThreshold x⌉₊-1
  obtain ⟨hZ,hZpow,_,hCutIff⟩ := hCut
  have hx₀ := zero_lt_one.trans hx
  have hlog₀ := Real.log_pos hx
  change 3 ≤ Real.log (Real.log x) at hloglog
  have hZlt : (Z : ℝ) < roughSiftingThreshold x := lt_of_not_ge (fun hh =>
    (lt_irrefl Z) ((hCutIff Z).mpr hh))
  have hZle : Z ≤ N := by
    apply Nat.le_floor
    refine hZlt.le.trans ?_
    have hZx : roughSiftingThreshold x ≤ x^v := Real.rpow_le_rpow_of_exponent_le hx.le
      ((div_le_iff₀ (show 0 < Real.log (Real.log x) by linarith only [hloglog])).mpr
        (by nlinarith only [hv,hloglog,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hloglog)]))
    linarith only [hZx,Real.rpow_nonneg hx₀.le v]
  have hP : P ⊆ Ioc 0 N := by
    intro n hn
    have h := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨h.1,h.2⟩
  have hRough (n : ℕ) (hn : n ∈ P) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : Z < p :=
    (hCutIff p).mpr (roughSiftingThreshold_le_prime_of_coprime (mem_filter.mp hn).2.2.2 hp hd)
  exact (roughShort_not_squarefree_card_le N Z hZ hZle P hP hRough).trans
    (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (pow_pos hlog₀ _) hZpow)
theorem eventually_wide_squarefree (N : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ (v : ℝ) (V U T : Finset ℕ) (w g α β : ℕ → ℝ),
      1/3 ≤ v → (∀ q ∈ V, ∀ i ∈ U, 0 < q*i ∧ ((q*i:ℕ):ℝ) ≤ 8*x) →
      (∀ m ∈ T, 0 < m ∧ (m:ℝ) ≤ 2*x^(1-v)) →
      (∀ q ∈ V, |w q| ≤ 1) → (∀ i ∈ U, |g i| ≤ 1) →
      (∀ m ∈ T, |α m| ≤ fullLevelHBWeight x) →
      let P := fullLevelShortSupport x v
      (∀ n ∈ P, |β n| ≤ fullLevelHBWeight x) →
      |blockSum V U T P w g α β - blockSum V U T (P.filter Squarefree) w g α β| ≤
        C*x/(log x)^N := by
  obtain ⟨C,hC,h⟩ := thin N
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_few (thinDepth N),eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hFew hx hl
  intro v V U T w g α β hv hMod hT hw hg hα P hβ
  have hx₀ : 0 < x := by linarith only [hx]
  have hl₀ := zero_lt_one.trans_le hl
  let E := P.filter fun n => ¬Squarefree n
  have hE (n : ℕ) (hn : n ∈ E) : 0 < n ∧ (n:ℝ) ≤ 2*x^v := by
    obtain ⟨hi,_,hu,_⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact ⟨(mem_Icc.mp hi).1,hu⟩
  have hmul : 2*x^(1-v)*(2*x^v) = 4*x := by
    rw [mul_mul_mul_comm,← rpow_add hx₀,sub_add_cancel,rpow_one]
    ring
  have hcard : (T.card:ℝ) ≤ 2*x^(1-v) := by
    have hsub : T ⊆ Icc 1 ⌊2*x^(1-v)⌋₊ := fun m hm =>
      mem_Icc.mpr ⟨(hT m hm).1,Nat.le_floor (hT m hm).2⟩
    have hs : T.card ≤ ⌊2*x^(1-v)⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity))
  have hsplit : blockSum V U T P w g α β =
      blockSum V U T (P.filter Squarefree) w g α β + blockSum V U T E w g α β := by
    rw [split_block V U T P w g α β Squarefree]
    congr 2 <;> ext n <;> simp [E]
  rw [hsplit,add_sub_cancel_left]
  refine h x hx hl V U T E w g α β hMod ?_ ?_ hw hg hα (fun n hn => hβ n (mem_filter.mp hn).1)
  · intro m hm n hn
    rw [Nat.cast_mul]
    exact ⟨Nat.mul_pos (hT m hm).1 (hE n hn).1,
      (mul_le_mul (hT m hm).2 (hE n hn).2 (Nat.cast_nonneg _) (by positivity)).trans_eq hmul⟩
  · refine (mul_le_mul hcard (hFew v hv) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_div_assoc,hmul]
end H1Tail.Flow.PrimeBox.Two
end
end

open Finset Filter Real H1LowTail H1Tail.Flow.PrimeBox.Two
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1.H3 := by
  intro η hη k
  dsimp only
  obtain ⟨J,hJ,hj⟩ := eventually_wide_squarefree k
  refine ⟨J+16*3^24,by positivity,?_⟩
  filter_upwards [hj,eventually_remainder hη k,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hj hr hx hl
  intro ν hv hv' w f g hw hf hg hy he T α β hT ha hb C D hD houter hplain
  let t:ℝ:=4/7-1/50000
  let l:ℝ:=ν-1/2000000000
  let u:ℝ:=t-ν+1/2000000000+1/2000000000
  let V:=Icc 1 ⌊x^l⌋₊
  let U:=Icc 1 ⌊x^u⌋₊
  let N:=fullLevelShortSupport x ν
  let S:=N.filter Squarefree
  let Q:=oddPart V
  let R:=active U g
  have hx₀:=zero_lt_one.trans hx
  have hl₀:=log_pos hx
  have hL:0 ≤ l ∧ l ≤ 1 := by unfold l; constructor <;> linarith only [hv,hv']
  have hU:0 ≤ u ∧ u ≤ 1 := by unfold u t; constructor <;> linarith only [hv,hv']
  have hu:l+u ≤ 1 := by unfold u t l; linarith
  have hmid:t ≤ l+u := by unfold u l; linarith
  have leX {z : ℝ} (hz : z ≤ 1) : x^z ≤ x :=
    (rpow_le_rpow_of_exponent_le hx.le hz).trans_eq (rpow_one x)
  have bound {a : ℝ} {n : ℕ} (hn : n ∈ Icc 1 ⌊x^a⌋₊) : 0<n ∧ (n:ℝ) ≤ x^a :=
    ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))⟩
  have hm (m : ℕ) (h : m ∈ T) : 0 < m ∧ (m:ℝ) ≤ 2*x^(1-ν) :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hT m h).1),(hT m h).2⟩
  have hn (n : ℕ) (h : n ∈ S) : 0 < n ∧ (n:ℝ) ≤ 2*x^ν := by
    obtain ⟨hi,_,h₁,_⟩ := mem_filter.mp (mem_filter.mp h).1
    exact ⟨(mem_Icc.mp hi).1,h₁⟩
  have hq (q : ℕ) (h : q ∈ Q) : 0 < q ∧ (q:ℝ) ≤ x := by
    obtain ⟨h₀,h₁⟩ := bound (a := l) (mem_filter.mp h).1
    exact ⟨h₀,h₁.trans (leX hL.2)⟩
  have hi (i : ℕ) (h : i ∈ R) : 0 < i ∧ (i:ℝ) ≤ x := by
    obtain ⟨h₀,h₁⟩ := bound (a := u) (mem_filter.mp (mem_filter.mp h).1).1
    exact ⟨h₀,h₁.trans (leX hU.2)⟩
  have hmod (q : ℕ) (hq' : q ∈ V) (i : ℕ) (hi' : i ∈ U) :
      0 < q*i ∧ ((q*i:ℕ):ℝ) ≤ 8*x := by
    obtain ⟨hq₀,hq₁⟩ := bound (a := l) hq'
    obtain ⟨hi₀,hi₁⟩ := bound (a := u) hi'
    refine ⟨Nat.mul_pos hq₀ hi₀,?_⟩
    rw [Nat.cast_mul]
    refine (mul_le_mul hq₁ hi₁ (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← rpow_add hx₀]
    exact (leX hu).trans (by linarith only [hx₀])
  have hsq := hj ν V U T f g α β (by linarith only [hv]) hmod hm
    (fun q _ => hf.1 q) (fun i _ => hg.1 i) ha hb
  have hrem := hr ν Q R T S f g α β hq hi (fun q _ => hf.1 q)
    (fun i _ => hg.1 i) hy hm hn ha (fun n h => hb n (mem_filter.mp h).1)
  have hop : |outerTerm Q R T S f g α β| ≤ 2*D*x/(log x)^k := by
    rw [outerTerm,abs_mul]
    refine (mul_le_mul houter (harmonic_inner (g := g) hx hl hi (fun i _ => hg.1 i))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have hpp : |plainSum Q R T S f g α β| ≤ C*x/(log x)^k := hplain
  have hfull := sum_conv (f:=w) (outer:=f) (inner:=g) (L:=x^t)
    hw.2 (one_le_rpow hx.le hL.1) (one_le_rpow hx.le hU.1)
    (by rw [← rpow_add hx₀]; exact rpow_le_rpow_of_exponent_le hx.le hmid)
    hf.2 hg.2 he 1 (discrepancy T N α β)
  simp only [one_mul] at hfull
  change |∑ d∈Icc 1 ⌊x^t⌋₊, w d * discrepancy T N α β d| ≤ _
  rw [hfull]
  change |blockSum V U T N f g α β| ≤ _
  have hrec : |blockSum V U T S f g α β| ≤
      C*x/(log x)^k + 2*D*x/(log x)^k + 16*3^24*x/(log x)^k := by
    rw [block_recover]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hpp hop)) hrem)
  have htri (a b : ℝ) : |a| ≤ |a-b|+|b| :=
    (show |a| = |a-b+b| by rw [sub_add_cancel]).trans_le (abs_add_le _ _)
  exact (htri _ _).trans ((add_le_add hsq hrec).trans_eq (by ring))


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
