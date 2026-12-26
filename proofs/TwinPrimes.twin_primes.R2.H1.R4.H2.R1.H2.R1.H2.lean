import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1
import Mathlib
/-!
Signed dispersion from the finite coprime remainder and a small-character estimate.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.LargeSieve
end AnalyticNumberTheory.LargeSieve
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.VaughanMeanValue
end BombieriVinogradov.VaughanMeanValue
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.FiniteGain
end H1Tail.FiniteGain
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.Front
end H1Tail.Flow.Front
namespace H1Tail.Flow.Front.Tariff
end H1Tail.Flow.Front.Tariff
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.FreePair
end H1Tail.TypeIII.FreePair
namespace H1Tail.TypeIII.Unmarked
end H1Tail.TypeIII.Unmarked
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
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
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
theorem scaledDyadicCutoff_poisson_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M D : ℝ, 0 < M → 0 < D → ∀ b : ℝ,
      ‖(∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
          (M / D) • (𝓕 dyadicCutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  refine ⟨C, hC, fun M D hM hD b ↦ ?_⟩
  rw [scaledDyadicCutoff_poisson_mainTerm hM hD]
  exact (hbound (M / D) (div_pos hM hD) (b / D)).2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def progressionMass (N : Finset ℕ) (β : ℕ → ℝ) (a : ℤ) (q m : ℕ) : ℝ :=
  ∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then β n else 0
def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0
def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q
def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0
def principalRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * coprimeMass N β q / (q.totient : ℝ) else 0
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
theorem progressionMass_eq_zero_of_not_coprime
    (N : Finset ℕ) (β : ℕ → ℝ) {a : ℤ} {q m : ℕ}
    (ha : Int.gcd a q = 1) (hm : ¬m.Coprime q) :
    progressionMass N β a q m = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  exact if_neg (fun h => hm (coprime_of_product_congruent ha h).1)
theorem sum_coprime_product_factor (N : Finset ℕ) (α β : ℕ → ℝ) (m q : ℕ) :
    (∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) =
      if m.Coprime q then α m * coprimeMass N β q else 0 := by
  by_cases hm : m.Coprime q
  · simp only [Nat.coprime_mul_iff_left, Nat.Coprime, hm, true_and, ite_true,
      coprimeMass, Finset.mul_sum, mul_ite, mul_zero]
  · simp [Nat.coprime_mul_iff_left, hm]
theorem bilinearDiscrepancy_eq_rows
    (M N : Finset ℕ) (α β : ℕ → ℝ) {a : ℤ} {q : ℕ}
    (ha : Int.gcd a q = 1) :
    bilinearDiscrepancy M N α β a q =
      ∑ m ∈ M, α m * (if m.Coprime q then
        progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ)
        else 0) := by
  have hp (m : ℕ) :
      (∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) =
        α m * progressionMass N β a q m := by
    simp [progressionMass, Finset.mul_sum, mul_ite]
  simp_rw [bilinearDiscrepancy, hp, sum_coprime_product_factor]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
    ring
  · simp [hm, progressionMass_eq_zero_of_not_coprime N β ha hm]
theorem signedError_eq_rows
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a =
      ∑ m ∈ M, α m * (progressionRow N Q β c a m - principalRow N Q β c a m) := by
  calc
    _ = ∑ q ∈ reducedModuli Q a, ∑ m ∈ M, α m *
        (if m.Coprime q then c q *
          (progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ))
          else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [bilinearDiscrepancy_eq_rows M N α β (Finset.mem_filter.mp hq).2,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold progressionRow principalRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, sub_self]
def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2
def dispersionV (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m * principalRow N Q β c a m
def dispersionU (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * principalRow N Q β c a m ^ 2
theorem dispersion_identity
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    (∑ m ∈ S, w m * (progressionRow N Q β c a m - principalRow N Q β c a m) ^ 2) =
      dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
        dispersionU S N Q w β c a := by
  unfold dispersionW dispersionV dispersionU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring
theorem signedError_sq_le_dispersion
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW M N Q (fun _ => 1) β c a -
          2 * dispersionV M N Q (fun _ => 1) β c a +
          dispersionU M N Q (fun _ => 1) β c a) := by
  rw [signedError_eq_rows, ← dispersion_identity]
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq M α
    (fun m => progressionRow N Q β c a m - principalRow N Q β c a m)
theorem signedError_sq_le_smoothed_dispersion
    (M S N Q : Finset ℕ) (α β c w : ℕ → ℝ) (a : ℤ)
    (hMS : M ⊆ S) (hw : ∀ m ∈ S, 0 ≤ w m) (hmajor : ∀ m ∈ M, 1 ≤ w m) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
          dispersionU S N Q w β c a) := by
  apply (signedError_sq_le_dispersion M N Q α β c a).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← dispersion_identity, ← dispersion_identity]
  apply (Finset.sum_le_sum (s := M) (fun m hm =>
    mul_le_mul_of_nonneg_right (hmajor m hm) (sq_nonneg _))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hMS
    (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
theorem coprime_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    (∑ m ∈ S, if m.Coprime q then w m else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m then w m else 0 := by
  calc
    _ = ∑ m ∈ S,
        (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          w m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← coprime_indicator_eq_moebius hq]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
private theorem weighted_row_product
    (S Q : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℕ → ℝ) :
    (∑ m ∈ S, w m * (∑ q ∈ Q, F q m) * (∑ r ∈ Q, G r m)) =
      ∑ q ∈ Q, ∑ r ∈ Q, ∑ m ∈ S, w m * F q m * G r m := by
  simp_rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem dispersionU_eq_double_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionU S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
          coprimeMass N β q * coprimeMass N β r *
            ∑ m ∈ S, if m.Coprime (q * r) then w m else 0 := by
  unfold dispersionU principalRow
  simp_rw [pow_two, ← mul_assoc]
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.coprime_mul_iff_right]
  by_cases hq : m.Coprime q <;> by_cases hr : m.Coprime r
  all_goals
    simp only [Nat.Coprime] at hq hr ⊢
    simp [hq, hr, div_eq_mul_inv, mul_inv_rev]
    <;> ring
theorem dispersionV_eq_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionV S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          ∑ n ∈ N, β n * ∑ m ∈ S,
            if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
              then w m else 0 := by
  unfold dispersionV progressionRow principalRow
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  have ha : Int.gcd a q = 1 := (Finset.mem_filter.mp hq).2
  calc
    _ = ∑ m ∈ S, ∑ n ∈ N,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          (β n * (if n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a then w m else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · rw [if_pos hm]
        unfold progressionMass
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hmn : Int.ModEq q ((m : ℤ) * n) a
        · have hn : n.Coprime q := (coprime_of_product_congruent ha hmn).2
          by_cases hr : m.Coprime r
          · have hc : n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a := ⟨hn, hr, hmn⟩
            simp only [if_pos hmn, if_pos hr, if_pos hc]
            ring
          · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a) := fun h => hr h.2.1
            simp only [if_pos hmn, if_neg hr, if_neg hc, mul_zero]
        · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a) := fun h => hmn h.2.2
          simp only [if_neg hmn, if_neg hc, mul_zero, zero_mul]
      · rw [if_neg hm, mul_zero, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro n _
        have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
            Int.ModEq q ((m : ℤ) * n) a) :=
          fun h => hm (coprime_of_product_congruent ha h.2.2).1
        simp only [if_neg hc, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum, Finset.mul_sum]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0
theorem coprimePrefix_eq_divisor_sum (H : ℕ) {q : ℕ} (hq : q ≠ 0) :
    coprimePrefix H q =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (H / d : ℕ) := by
  rw [coprimePrefix, coprime_weight_eq_moebius (Ioc 0 H) (fun _ => 1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]
theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
theorem moebius_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  rw [← coprimePrefix_period, coprimePrefix_eq_divisor_sum q hq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp
def uModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
    coprimeMass N β q * coprimeMass N β r
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
theorem scaledDyadicCutoff_finset_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |(∑ m ∈ S, if Int.ModEq q (m : ℤ) a then scaledDyadicCutoff M m else 0) -
          (M / q) * dyadicCutoffMass| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_poisson_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq a ↦ ?_⟩
  have h := hbound M q hM (by exact_mod_cast hq) a
  rw [← scaledDyadicCutoff_finset_progression_eq_tsum hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dyadicCutoffMass]
theorem scaledDyadicCutoff_finset_multiples_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ d : ℕ, 0 < d →
      |(∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0
theorem scaledDyadicCutoff_finset_coprime_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
          (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ C * q.divisors.card := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_multiples_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq ↦ ?_⟩
  calc
    _ = |∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := by
      rw [coprime_weight_eq_moebius S _ hq, mul_div_assoc, ← moebius_density hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]
theorem exists_progression_for_divisor_congruence {q d n : ℕ}
    (hd : d.Coprime q) (hn : n.Coprime q) (a : ℤ) :
    ∃ b : ℤ, ∀ m : ℕ,
      (d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a) ↔ Int.ModEq (q * d : ℕ) (m : ℤ) b := by
  obtain ⟨y, hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd, hn⟩)
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  let b : ℤ := d * y * a
  have hb : Int.ModEq q (b * n) a := by
    simpa only [b, Nat.cast_mul, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]
      using hy.mul_right a
  have hb0 : Int.ModEq d b 0 := Int.modEq_zero_iff_dvd.mpr ⟨y * a, by dsimp [b]; ring⟩
  refine ⟨b, fun m ↦ ?_⟩
  have hc : Int.ModEq q ((m : ℤ) * n) a ↔ Int.ModEq q (m : ℤ) b := by
    constructor
    · intro h
      have h' := (h.trans hb.symm).mul_right v
      have hm' : Int.ModEq q ((m : ℤ) * n * v) m := by
        simpa only [mul_assoc, mul_one] using hv.mul_left (m : ℤ)
      have hb' : Int.ModEq q (b * n * v) b := by
        simpa only [mul_assoc, mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd' : d ∣ m ↔ Int.ModEq d (m : ℤ) b := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm, fun h ↦ h.trans hb0⟩
  rw [hc, hd', and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)
theorem scaledDyadicCutoff_finset_divisor_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q d n : ℕ, 0 < q → 0 < d → d.Coprime q → n.Coprime q → ∀ a : ℤ,
      |(∑ m ∈ S,
          if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) / d| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_progression_for_divisor_congruence hdq hn a
  have h := hbound M hM S hS (q * d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he : (M * dyadicCutoffMass / q) / d = M / (q * d : ℕ) * dyadicCutoffMass := by
    push_cast
    ring
  rw [he]
  exact h
theorem coprime_product_progression_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n : ℕ} (hr : r ≠ 0)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) =
      ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
  classical
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
      simp only [ite_and]
      exact coprime_weight_eq_moebius S
        (fun m ↦ if Int.ModEq q ((m : ℤ) * n) a then w m else 0) hr
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq : d.Coprime q
      · simp only [if_pos hdq]
      · rw [if_neg hdq]
        have hz : (∑ m ∈ S,
            if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply if_neg
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (coprime_of_product_congruent ha hm.2).1)
        rw [hz, mul_zero]
theorem scaledDyadicCutoff_finset_coprime_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ C * r.divisors.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_divisor_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _ = |∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| := by
      rw [coprime_product_progression_weight_eq_moebius S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ d.Coprime q), C := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr, hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = C * (r.divisors.filter (fun d ↦ d.Coprime q)).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- BombieriVinogradov.Proof.LargeSieve.AdditiveOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def additiveTransform {q : Nat} [NeZero q] (f : ZMod q -> Complex)
    (a : ZMod q) : Complex :=
  ∑ x, f x * ZMod.stdAddChar (x * a)
theorem additiveParseval {q : Nat} [NeZero q] (f : ZMod q -> Complex) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : Complex) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have rearrange (a x y : ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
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
/- AnalyticNumberTheory.LargeSieve.Additive -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem complexCauchySchwarz {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * star (y i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  calc
    ‖∑ i ∈ s, x i * star (y i)‖ ≤ ∑ i ∈ s, ‖x i * star (y i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)
theorem largeSieveDuality_primalToDual {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hPrimal : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro b
  let bStar : κ → ℂ := fun j => ∑ i ∈ s, star (A i j) * b i
  let AAb : ι → ℂ := fun i => ∑ j ∈ t, A i j * bStar j
  have hsquare : (∑ j ∈ t, ‖bStar j‖ ^ 2) =
      ‖∑ i ∈ s, b i * star (AAb i)‖ := by
    have hnonneg : 0 ≤ (∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i ∈ s, b i * star (AAb i)‖
          = ‖∑ i ∈ s, ∑ j ∈ t, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i * star (∑ j ∈ t, A i j * bStar j)
                  = b i * (∑ j ∈ t, star (A i j) * star (bStar j)) := by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j * bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _ = ∑ j ∈ t, b i * (star (A i j) * star (bStar j)) := by
                    rw [Finset.mul_sum]
              _ = ∑ j ∈ t, b i * star (A i j) * star (bStar j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _ = ‖∑ j ∈ t, ∑ i ∈ s, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, b i * star (A i j)) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, star (A i j) * b i) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _ = ‖∑ j ∈ t, bStar j * star (bStar j)‖ := rfl
      _ = ‖((∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcs : ‖∑ i ∈ s, b i * star (AAb i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := by
    exact complexCauchySchwarz s b AAb
  have hnorm : (∑ i ∈ s, ‖AAb i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
    simpa [AAb] using hPrimal bStar
  have hchain : (∑ j ∈ t, ‖bStar j‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
    calc
      (∑ j ∈ t, ‖bStar j‖ ^ 2) = ‖∑ i ∈ s, b i * star (AAb i)‖ := hsquare
      _ ≤
          Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0 : (∑ j ∈ t, ‖bStar j‖ ^ 2) = 0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos : 0 < (∑ j ∈ t, ‖bStar j‖ ^ 2) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD : 0 ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 :=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))
    have hsq2 := pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hCD] at hsq2
    nlinarith
theorem largeSieveDuality {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  constructor
  · exact largeSieveDuality_primalToDual s t A hC
  · intro hDual a
    have hPrim := largeSieveDuality_primalToDual (s := t) (t := s)
      (A := fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.GeomSum -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x
theorem fract_lt_one (x : ℝ) : Int.fract x < 1 :=
  Int.fract_lt_one x
noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  dsimp [distToInt]
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · have h' : 1 - Int.fract x ≤ 1 / 2 := by linarith
    exact le_trans (min_le_right _ _) h'
noncomputable def charReal (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℂ)) * Complex.I)
private lemma norm_charReal (x : ℝ) : ‖charReal x‖ = 1 := by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
theorem charReal_nat_mul (n : ℕ) (x : ℝ) : charReal (n * x) = (charReal x) ^ n := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((n * x : ℝ) : ℂ)) * Complex.I =
      n • ((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]
theorem charReal_add (a b : ℝ) : charReal (a + b) = charReal a * charReal b := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((a + b : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (a : ℂ)) * Complex.I + (2 * Real.pi * (b : ℂ)) * Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]
theorem mul_charReal_arg (c : ℂ) :
    (2 * Real.pi * c) * Complex.I = c * (2 * Real.pi * Complex.I) := by
  ring
theorem charReal_eq_charReal_fract (x : ℝ) : charReal x = charReal (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [charReal_add]
  have he : charReal ((⌊x⌋ : ℝ)) = 1 := by
    dsimp [charReal]
    rw [show (2 * Real.pi * (⌊x⌋ : ℂ)) * Complex.I =
        (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I) by
          exact mul_charReal_arg (⌊x⌋ : ℂ)]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]
theorem geomSum_exp_eq_geomSeries (N : ℕ) {x : ℝ} (hz : charReal x ≠ 1) :
    (∑ n ∈ Finset.range N, charReal (n * x)) = (charReal (N * x) - 1) / (charReal x - 1) := by
  rw [Finset.sum_congr rfl (fun n hn => charReal_nat_mul n x)]
  rw [charReal_nat_mul N x]
  exact geom_sum_eq hz N
theorem geomSum_exp_bound_trivial (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ N := by
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ ∑ n ∈ Finset.range N, ‖charReal (n * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp only [norm_charReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
theorem abs_charReal_sub_one (x : ℝ) :
    ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : charReal x = (Complex.exp (Real.pi * (x : ℂ) * Complex.I)) ^ 2 := by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    simp
  have hsq : charReal x - 1 = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))) := by
    rw [h1, h2]
    ring
  have hsub : Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi * (x : ℂ) * Complex.I) = -(Real.pi * (x : ℂ)) * Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
        (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)))‖ := by rw [hsq]
    _ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I)‖ *
          ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
            Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))‖ := by rw [norm_mul]
    _ = 1 * ‖2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi * x)
    _ = 2 * |Real.sin (Real.pi * x)| := by
          have hsin : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
            have harg : Real.pi * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul, norm_mul, Complex.norm_I, hsin, Complex.norm_real]
          norm_num
theorem abs_sin_pi_mul_ge_two_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by
  have hsmall (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
      2 * u ≤ Real.sin (Real.pi * u) := by
    have hangle0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hangle1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have hreflect : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)
theorem charReal_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    charReal x ≠ 1 := by
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hpos : 0 < ‖charReal x - 1‖ := by
    rw [charReal_eq_charReal_fract, abs_charReal_sub_one]
    have ht0 : 0 < Int.fract x := lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs : 0 < Real.sin (Real.pi * Int.fract x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x, Real.pi_pos])
    have hsinabs : 0 < |Real.sin (Real.pi * Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero : ‖charReal x - 1‖ = 0 := by simp [h]
  exact (ne_of_gt hpos) hzero
theorem geomSum_exp_bound_far (N : ℕ) {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hz : charReal x ≠ 1 := charReal_ne_one_of_not_int hx
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hd : 0 < 2 * distToInt x := by
    have hd0 : 0 < distToInt x := by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * Int.fract x)| := by
    dsimp [distToInt]
    exact abs_sin_pi_mul_ge_two_min (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs : 0 < |Real.sin (Real.pi * Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖
        = ‖(charReal (N * x) - 1) / (charReal x - 1)‖ := by
          rw [geomSum_exp_eq_geomSeries N hz]
    _ = ‖charReal (N * x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖charReal x - 1‖ := by
          have htop : ‖charReal (N * x) - 1‖ ≤ 2 := by
            simpa only [norm_charReal, norm_one, one_add_one_eq_two] using
              norm_sub_le (charReal (N * x)) (1 : ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ = 1 / |Real.sin (Real.pi * Int.fract x)| := by
          have hz1' : ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * Int.fract x)| := by
            rw [charReal_eq_charReal_fract x, abs_charReal_sub_one]
          rw [hz1']
          field_simp [hs]
    _ ≤ 1 / (2 * distToInt x) := by
          exact one_div_le_one_div_of_le hd hsin
theorem charReal_neg (x : ℝ) : charReal (-x) = star (charReal x) := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((-x : ℝ) : ℂ)) * Complex.I =
      -((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring
theorem charReal_sub (a b : ℝ) : charReal (a - b) = charReal a * star (charReal b) := by
  rw [sub_eq_add_neg, charReal_add, charReal_neg]
noncomputable def charRealSubIcc (M : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x)
lemma charRealSubIcc_succ (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M (N + 1) x =
      charRealSubIcc M N x + charReal (((M + N + 1 : ℤ) : ℝ) * x) := by
  dsimp [charRealSubIcc]
  have hIcc : Finset.Icc (M + 1) (M + (N + 1) : ℤ) =
      insert (M + N + 1) (Finset.Icc (M + 1) (M + N)) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : M + N + 1 ∉ Finset.Icc (M + 1) (M + N) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hmem]
  simp [add_comm]
theorem charRealSubIcc_eq_shift (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M N x =
      charReal (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ Finset.range N, charReal ((k : ℝ) * x) := by
  induction N with
  | zero =>
      dsimp [charRealSubIcc]
      simp
  | succ N ih =>
      rw [charRealSubIcc_succ, ih]
      rw [Finset.sum_range_succ]
      have htop : charReal (((M + N + 1 : ℤ) : ℝ) * x) =
          charReal (((M + 1 : ℤ) : ℝ) * x) * charReal ((N : ℝ) * x) := by
        have hz : (((M + N + 1 : ℤ) : ℝ) * x) =
            (((M + 1 : ℤ) : ℝ) * x) + ((N : ℝ) * x) := by
          have hzℤ : (M + N + 1 : ℤ) = (M + 1) + (N : ℤ) := by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz, charReal_add]
      rw [htop]
      ring
theorem geomSum_exp_bound_Icc_trivial (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_trivial N x
theorem geomSum_exp_bound_Icc_far (M : ℤ) (N : ℕ) {x : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x) := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_far N hx
theorem geomSum_exp_bound_Icc (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N ∧
      ((¬ ∃ k : ℤ, (k : ℝ) = x) →
        ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x)) := by
  constructor
  · exact geomSum_exp_bound_Icc_trivial M N x
  · intro hx
    exact geomSum_exp_bound_Icc_far M N hx
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.Duality -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem normSq_sum_eq_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * star (c y) := by
  have hcast : (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ((‖∑ x ∈ s, c x‖ ^ 2 : ℝ) : ℂ) :=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x ∈ s, c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, c x) * star (∑ x ∈ s, c x) = _
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
theorem dualExpansion {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (φ : ι → κ → ℂ) (b : κ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
  let f : ι → κ → κ → ℂ := fun n x y => b x * star (b y) * (star (φ n x) * φ n y)
  calc
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2)
        = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, (star (φ n x) * b x) * star (star (φ n y) * b y) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [normSq_sum_eq_sum_mul_star]
    _ = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y := by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst : star (star (φ n y) * b y) = star (b y) * φ n y := by
            rw [star_mul, star_star]
          rw [hst]
          simp [f]
          ring
    _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
          calc
            (∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y)
                = ∑ x ∈ t, ∑ n ∈ s, ∑ y ∈ t, f n x y := by
                  rw [Finset.sum_comm]
            _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _ = ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]
theorem charReal_cross (n : ℤ) (x y : ℝ) :
    star (charReal ((n : ℝ) * x)) * charReal ((n : ℝ) * y) =
      star (charReal ((n : ℝ) * (x - y))) := by
  rw [mul_sub, charReal_sub, star_mul, star_star, mul_comm]
theorem dualQuadraticIdentity (s : Finset ℤ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ s, star (charReal ((n : ℝ) * (x - y)))) := by
  simpa only [charReal_cross] using
    dualExpansion s t (fun n x => charReal ((n : ℝ) * x)) b
theorem dualQuadraticIdentity_Icc (M : ℤ) (N : ℕ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) :=
  dualQuadraticIdentity (Finset.Icc (M + 1) (M + N)) t b
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.WellSpaced -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
def wellSpacedReal (X : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃y : ℝ⦄, y ∈ X → x ≠ y → δ ≤ distToInt (x - y)
theorem distToInt_le_sub (z : ℝ) (k : ℤ) : distToInt z ≤ |z - (k : ℝ)| := by
  dsimp [distToInt]
  by_cases hk : (k : ℝ) ≤ ⌊z⌋
  · have hnonneg : 0 ≤ z - (k : ℝ) := by
      have hz : (k : ℝ) ≤ z := le_trans hk (Int.floor_le z)
      linarith
    have hz : z - (k : ℝ) = Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_of_nonneg hnonneg, hz]
    have h1 : Int.fract z ≤ Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by linarith
    exact le_trans (min_le_left _ _) h1
  · have hklt : ⌊z⌋ < (k : ℝ) := lt_of_not_ge hk
    have hkz : ⌊z⌋ < k := by exact_mod_cast hklt
    have hk1 : ⌊z⌋ + 1 ≤ k := by omega
    have hk1r : (⌊z⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnonneg : 0 ≤ (k : ℝ) - z := by
      have hzlt : z < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one z) hk1r
      linarith
    have hz : (k : ℝ) - z = ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hz]
    have h1 : 1 - Int.fract z ≤ ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      have hkdiff : 1 ≤ (k : ℝ) - (⌊z⌋ : ℝ) := by linarith
      linarith [Int.fract_lt_one z]
    exact le_trans (min_le_right _ _) h1
theorem distToInt_le_fract (a b : ℝ) :
    distToInt (a - b) ≤ |Int.fract a - Int.fract b| := by
  have hsub : a - b - ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) = Int.fract a - Int.fract b := by
    rw [← Int.self_sub_floor a, ← Int.self_sub_floor b]
    ring
  have hd := distToInt_le_sub (a - b) (⌊a⌋ - ⌊b⌋)
  simpa [hsub] using hd
theorem distToInt_neg (w : ℝ) : distToInt (-w) = distToInt w := by
  unfold distToInt
  by_cases hw : Int.fract w = 0
  · rw [Int.fract_neg_eq_zero.mpr hw, hw]
  · rw [Int.fract_neg hw, sub_sub_cancel, min_comm]
theorem distToInt_sub_comm (a b : ℝ) : distToInt (a - b) = distToInt (b - a) := by
  simpa only [neg_sub] using distToInt_neg (b - a)
theorem distToInt_eq_zero_iff (z : ℝ) : distToInt z = 0 ↔ ∃ k : ℤ, (k : ℝ) = z := by
  have hfract : distToInt z = 0 ↔ Int.fract z = 0 := by
    unfold distToInt
    rw [min_eq_iff]
    have hright : 0 < 1 - Int.fract z := sub_pos.mpr (Int.fract_lt_one z)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h, h.le.trans hright.le⟩
  exact hfract.trans Int.fract_eq_zero_iff
theorem sepCard_le_interval (a L : ℝ) {δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (S : Finset ℝ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  have hmain : ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, a ≤ x ∧ x ≤ a + L) →
      (∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) →
      (S.card : ℝ) ≤ L / δ + 1 := by
    intro n
    induction n with
    | zero =>
        intro S hcard L' hL' hS' hsep'
        have h0 : (S.card : ℝ) = 0 := by simp [hcard]
        rw [h0]
        have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
        nlinarith
    | succ n ih =>
        intro S hcard L' hL' hS' hsep'
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let m : ℝ := S.max' hne
        let S' : Finset ℝ := S.erase m
        have hm : m ∈ S := S.max'_mem hne
        have hcard' : S'.card + 1 = S.card := by
          dsimp [S']
          exact Finset.card_erase_add_one hm
        have hcardS' : S'.card = n := by omega
        have hS'' : ∀ x ∈ S', a ≤ x ∧ x ≤ m - δ := by
          intro x hx
          have hxS : x ∈ S := (Finset.erase_subset m S) hx
          have hxm : x ≤ m := by
            dsimp [m]
            exact S.le_max' x hxS
          have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
          have hδx : δ ≤ m - x := by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm)] using hsep' hm hxS hxne.symm
          exact ⟨(hS' x hxS).1, by linarith⟩
        have hsep'' : ∀ ⦃x : ℝ⦄, x ∈ S' → ∀ ⦃y : ℝ⦄, y ∈ S' → x ≠ y → δ ≤ |x - y| := by
          intro x hx y hy hxy
          exact hsep' (Finset.erase_subset m S hx) (Finset.erase_subset m S hy) hxy
        by_cases hS'empty : S' = ∅
        · have hS'card0 : S'.card = 0 := by
            simpa using congrArg Finset.card hS'empty
          have hcardS : S.card = 1 := by omega
          have hc1 : (S.card : ℝ) = 1 := by exact_mod_cast hcardS
          rw [hc1]
          have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
          nlinarith
        · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
          rcases hS'ne with ⟨w, hw⟩
          have hw1 : a ≤ w := (hS'' w hw).1
          have hw2 : w ≤ m - δ := (hS'' w hw).2
          have hL'' : 0 ≤ m - δ - a := by linarith
          have hIH := ih S' hcardS' (m - δ - a) hL''
            (by
              intro x hx
              have hx' := hS'' x hx
              exact ⟨hx'.1, by linarith [hx'.2]⟩) hsep''
          have hmle : m ≤ a + L' := (hS' m hm).2
          calc
            (S.card : ℝ) = (S'.card : ℝ) + 1 := by
              exact_mod_cast hcard'.symm
            _ ≤ ((m - δ - a) / δ + 1) + 1 := by linarith [hIH]
            _ = (m - a) / δ + 1 := by
              field_simp [hδ.ne']
              ring
            _ ≤ L' / δ + 1 := by
              have hma : m - a ≤ L' := by linarith
              have hd : (m - a) / δ ≤ L' / δ := div_le_div_of_nonneg_right hma (le_of_lt hδ)
              linarith
  exact hmain S.card S rfl L hL hS hsep
private lemma distToInt_sub_le_fract_sub (x y z : ℝ) :
    distToInt (y - z) ≤ |Int.fract (x - y) - Int.fract (x - z)| := by
  have h := distToInt_le_fract (x - y) (x - z)
  rw [show (x - y) - (x - z) = -(y - z) by ring, distToInt_neg] at h
  exact h
theorem wellSpaced_fract_left_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ r := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    exact ⟨Int.fract_nonneg (x - y), (Finset.mem_filter.mp hy).2⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval 0 r hδ hr T (by simpa using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_fract_right_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => 1 - Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 1 - r ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    have hyr : 1 - Int.fract (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    exact ⟨by linarith, le_of_lt (Int.fract_lt_one (x - y))⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval (1 - r) r hδ hr T (by simpa [sub_add_cancel] using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_ball_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1 / 2) :
    ((X.filter fun y => distToInt (x - y) ≤ r).card : ℝ) ≤ 2 * r / δ + 2 := by
  let B : Finset ℝ := X.filter fun y => distToInt (x - y) ≤ r
  let L : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let R : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  have hsub : B ⊆ L ∪ R := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hyB : distToInt (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    have hmin : min (Int.fract (x - y)) (1 - Int.fract (x - y)) ≤ r := by
      dsimp [distToInt] at hyB
      exact hyB
    rcases (min_le_iff.mp hmin) with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hyX, hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyX, hf⟩))
  have hB : B.card ≤ L.card + R.card := by
    have h1 : B.card ≤ (L ∪ R).card := Finset.card_le_card hsub
    exact le_trans h1 (Finset.card_union_le L R)
  have hL : (L.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_left_card_le X hδ hws x hr0
  have hR : (R.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_right_card_le X hδ hws x hr0
  calc
    (B.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hB
    _ ≤ (r / δ + 1) + (r / δ + 1) := by linarith
    _ = 2 * r / δ + 2 := by ring
theorem charReal_zero : charReal 0 = 1 := by
  dsimp [charReal]
  simp
theorem charRealSubIcc_zero (M : ℤ) (N : ℕ) : charRealSubIcc M N 0 = (N : ℂ) := by
  simp [charRealSubIcc_eq_shift, charReal_zero]
theorem charRealSubIcc_neg (M : ℤ) (N : ℕ) (z : ℝ) :
    charRealSubIcc M N (-z) = star (charRealSubIcc M N z) := by
  simp only [charRealSubIcc, mul_neg, charReal_neg, star_sum]
theorem charRealSubIcc_norm_sym (M : ℤ) (N : ℕ) (x y : ℝ) :
    ‖charRealSubIcc M N (x - y)‖ = ‖charRealSubIcc M N (y - x)‖ := by
  rw [show y - x = -(x - y) from (neg_sub x y).symm, charRealSubIcc_neg, norm_star]
theorem shell_geom_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {J : ℕ}
    (hJ : (1 / 2 : ℝ) ^ J < ρ) :
    1 / (2 * ρ) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
  let p : ℕ → Prop := fun j => (1 / 2 : ℝ) ^ j < ρ
  have hp : ∃ j, p j := ⟨J, hJ⟩
  let k : ℕ := Nat.find hp
  have hk : p k := Nat.find_spec hp
  have hkmin : ∀ j < k, ¬p j := by
    intro j hj hj'
    have hle : Nat.find hp ≤ j := Nat.find_min' hp hj'
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1
    · have : (1 : ℝ) < ρ := by simpa [p, hk0] using hk
      linarith
    · have : (1 / 2 : ℝ) < ρ := by simpa [p, hk1] using hk
      linarith
  have hkJ : k ≤ J := by
    by_contra h
    have hJk : J < k := lt_of_not_ge h
    have hnp : ¬p J := hkmin J hJk
    exact hnp hJ
  have hρk : (1 / 2 : ℝ) ^ k < ρ := hk
  have h2ρ : (1 / 2 : ℝ) ^ (k - 1) < 2 * ρ := by
    have hmul : 2 * ((1 / 2 : ℝ) ^ k) < 2 * ρ := by
      exact mul_lt_mul_of_pos_left hρk (by norm_num : 0 < (2 : ℝ))
    have hred : 2 * ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k - 1) := by
      have hkform : k = (k - 1) + 1 := by omega
      nth_rewrite 1 [hkform]
      rw [pow_succ']
      ring_nf
    rwa [hred] at hmul
  have hbound : 1 / (2 * ρ) < (2 : ℝ) ^ (k - 1) := by
    have hpos1 : 0 < (1 / 2 : ℝ) ^ (k - 1) := pow_pos (by norm_num) (k - 1)
    have hpos2 : 0 < 2 * ρ := by nlinarith [hρ0]
    have h1 : 1 / (2 * ρ) < 1 / ((1 / 2 : ℝ) ^ (k - 1)) :=
      one_div_lt_one_div_of_lt hpos1 h2ρ
    have h2 : 1 / ((1 / 2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) := by
      rw [one_div_pow]
      field_simp
    simpa [h2] using h1
  have hind : ∀ j ∈ Finset.Icc 2 k, ρ ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
    have hj1 : j - 1 < k := by omega
    have hnp : ¬p (j - 1) := hkmin (j - 1) hj1
    dsimp [p] at hnp
    exact le_of_not_gt hnp
  have hcong : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) =
      ∑ j ∈ Finset.Icc 2 k,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (hind j hj)]
    ring
  have hsub : Finset.Icc 2 k ⊆ Finset.Icc 2 J := Finset.Icc_subset_Icc (by norm_num) hkJ
  have hnonneg : ∀ j ∈ Finset.Icc 2 J, j ∉ Finset.Icc 2 k →
      0 ≤ (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    intro j hj hjn
    by_cases hc : ρ ≤ (1 / 2 : ℝ) ^ (j - 1)
    · rw [if_pos hc]
      positivity
    · rw [if_neg hc]
      positivity
  have hsum_low : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    calc
      (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1))
          = ∑ j ∈ Finset.Icc 2 k,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := hcong
      _ ≤ ∑ j ∈ Finset.Icc 2 J,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hlast : (2 : ℝ) ^ (k - 1) ≤ ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1) := by
    have hnon : ∀ j ∈ Finset.Icc 2 k, 0 ≤ (2 : ℝ) ^ (j - 1) := by
      intro j hj
      positivity
    have hk2mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    exact Finset.single_le_sum hnon hk2mem
  exact le_of_lt (lt_of_lt_of_le hbound (le_trans hlast hsum_low))
theorem half_pow_mul_two_pow (m : ℕ) : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [one_div_pow]
  exact div_mul_cancel₀ (1 : ℝ) (pow_ne_zero m (by norm_num))
theorem half_pow_le_half {m : ℕ} (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
  rw [one_div_pow]
  have h2m : 2 ≤ (2 : ℝ) ^ m := by
    have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using hpow1
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  exact one_div_le_one_div_of_le (by norm_num : 0 < (2 : ℝ)) h2m
noncomputable def largeSieveBound (N : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) + (2 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 12) / δ
theorem largeSieveBound_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ largeSieveBound N δ := by
  unfold largeSieveBound
  positivity
theorem log2_ceil_half_lt {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1) < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log 2 <
      (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 1 := by
    have hle := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
    linarith
  have hlog := (div_lt_iff₀ hlog2).mp hceil
  apply (Real.log_lt_log_iff (pow_pos (by norm_num) _) hδ).mp
  rw [Real.log_pow]
  simp only [Nat.cast_add, Nat.cast_one, one_div, Real.log_inv] at hlog ⊢
  nlinarith
theorem log2_ceil_two_pow_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ Nat.ceil (Real.log (1 / δ) / Real.log 2) < 2 / δ := by
  let a : ℝ := Real.log (1 / δ) / Real.log 2
  let K : ℕ := Nat.ceil a
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have h1d : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1d
    exact div_nonneg hlog (le_of_lt hlog2pos)
  have hK : (K : ℝ) < a + 1 := by
    dsimp [K]
    exact Nat.ceil_lt_add_one ha0
  have hmono : (2 : ℝ) ^ (K : ℝ) < (2 : ℝ) ^ (a + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hK
  have hmono' : (2 : ℝ) ^ K < (2 : ℝ) ^ (a + 1) := by
    simpa [Real.rpow_natCast] using hmono
  have h2a : (2 : ℝ) ^ a = 1 / δ := by
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    have harg : Real.log 2 * (Real.log (1 / δ) / Real.log 2) = Real.log (1 / δ) := by
      field_simp [hlog2pos.ne']
    have hpos : 0 < 1 / δ := by positivity
    calc
      Real.exp (Real.log 2 * (Real.log (1 / δ) / Real.log 2))
          = Real.exp (Real.log (1 / δ)) := by rw [harg]
      _ = 1 / δ := Real.exp_log hpos
  have h2 : (2 : ℝ) ^ (a + 1) = 2 / δ := by
    calc
      (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ 1 := Real.rpow_add (by norm_num) a 1
      _ = (1 / δ) * 2 := by
        rw [h2a]
        norm_num
      _ = 2 / δ := by ring
  exact lt_of_lt_of_eq hmono' h2
theorem wellSpacedRowSum (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ)
    (hws : wellSpacedReal X δ) (x : ℝ) (hx : x ∈ X) :
    (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) ≤ largeSieveBound N δ := by
  by_cases hδhalf : δ ≤ 1 / 2
  · let K : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
    let J : ℕ := K + 1
    have hδle1 : δ ≤ 1 := le_trans hδhalf (by norm_num)
    have hJδ : (1 / 2 : ℝ) ^ J < δ := by
      dsimp [J, K]
      exact log2_ceil_half_lt hδ hδle1
    have hsplit : (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) =
        (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
      calc
        (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
            = ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ + ‖charRealSubIcc M N (x - x)‖ := by
              exact (Finset.sum_erase_add X (fun y => ‖charRealSubIcc M N (x - y)‖) hx).symm
        _ = ‖charRealSubIcc M N (x - x)‖ + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              rw [add_comm]
        _ = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              have hz : charRealSubIcc M N 0 = (N : ℂ) := charRealSubIcc_zero M N
              rw [show x - x = 0 by ring, hz]
              norm_num
    have hfar : (∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖) ≤
        ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hnotint : ¬ ∃ k : ℤ, (k : ℝ) = x - y := by
        intro hk
        have h0 : distToInt (x - y) = 0 := (distToInt_eq_zero_iff (x - y)).mpr hk
        linarith
      exact (geomSum_exp_bound_Icc M N (x - y)).2 hnotint
    have hpt : ∀ y ∈ X.erase x,
        1 / (2 * distToInt (x - y)) ≤
          ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hρ0 : 0 < distToInt (x - y) := lt_of_lt_of_le hδ hδy
      have hρ : distToInt (x - y) ≤ 1 / 2 := distToInt_le_half (x - y)
      have hJρ : (1 / 2 : ℝ) ^ J < distToInt (x - y) := lt_of_lt_of_le hJδ hδy
      exact shell_geom_bound hρ0 hρ hJρ
    have hshell : (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y))) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
      calc
        (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)))
            ≤ ∑ y ∈ X.erase x,
                ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  exact Finset.sum_le_sum hpt
        _ = ∑ j ∈ Finset.Icc 2 J,
                ∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
        _ ≤ ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
              ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hle : (∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) ≤
                  (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x X)
                  (by intro y hy hyneg; positivity)
              have hb : (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) =
                  (2 : ℝ) ^ (j - 1) *
                    ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_boole (fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)) X
              rw [← hb]
              exact hle
    have hballs : ∀ j ∈ Finset.Icc 2 J,
        ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) ≤
          2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2 := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm1 : 1 ≤ j - 1 := by omega
      have hjr : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 / 2 := half_pow_le_half hjm1
      have hjr0 : 0 ≤ (1 / 2 : ℝ) ^ (j - 1) := by positivity
      exact wellSpaced_ball_card_le X hδ hws x hjr0 hjr
    have hshell2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hballs j hj) (pow_nonneg (by norm_num) (j - 1))
    have hterm : ∀ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) =
          (2 : ℝ) / δ + (2 : ℝ) ^ j := by
      intro j hj
      have hcancel : (1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1) = 1 :=
        half_pow_mul_two_pow (j - 1)
      have h1 : (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) = (2 : ℝ) / δ := by
        calc
          (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ)
              = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 * ((1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 / δ := by rw [hcancel]; ring
      have h2 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        have hjj : j - 1 + 1 = j := by omega
        nth_rewrite 2 [← hjj]
        rw [pow_succ]
      calc
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)
            = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) + (2 : ℝ) ^ (j - 1) * 2 := by ring
        _ = (2 : ℝ) / δ + (2 : ℝ) ^ j := by rw [h1, h2]
    have hshell3 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) := by
      have hcong : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
          ∑ j ∈ Finset.Icc 2 J, ((2 : ℝ) / δ + (2 : ℝ) ^ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j hj
      rw [hcong, Finset.sum_add_distrib]
    have hcardJ : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) + 1 := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hc : (Finset.Icc 2 J).card ≤ (Finset.range (J + 1)).card := Finset.card_le_card hsub
      have hcr : (Finset.range (J + 1)).card = J + 1 := by simp
      have hc' : (Finset.Icc 2 J).card ≤ J + 1 := by
        rw [hcr] at hc
        exact hc
      exact_mod_cast hc'
    have hsum2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) ≤ (2 * (K : ℝ) + 4) / δ := by
      have hsc : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) =
          (2 / δ) * ((Finset.Icc 2 J).card : ℝ) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hsc]
      have hpos : 0 ≤ 2 / δ := by positivity
      have hm : (2 / δ) * ((Finset.Icc 2 J).card : ℝ) ≤ (2 / δ) * ((J : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcardJ hpos
      have hcalc : (2 / δ) * ((J : ℝ) + 1) = (2 * (K : ℝ) + 4) / δ := by
        have hJ : (J : ℝ) = (K : ℝ) + 1 := by
          simp [J]
        rw [hJ]
        ring
      exact le_trans hm (le_of_eq hcalc)
    have hsumj : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (J + 1) := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hle : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => by positivity)
      have hgeom : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
        have hg := geom_sum_mul (2 : ℝ) (J + 1)
        have htwo : (2 : ℝ) - 1 = 1 := by norm_num
        rw [htwo] at hg
        simpa using hg
      calc
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := hle
        _ = (2 : ℝ) ^ (J + 1) - 1 := hgeom
        _ ≤ (2 : ℝ) ^ (J + 1) := by linarith
    have hpowK : (2 : ℝ) ^ (K + 2) ≤ 8 / δ := by
      have hK : (2 : ℝ) ^ K < 2 / δ := log2_ceil_two_pow_lt hδ hδle1
      calc
        (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ K * (2 : ℝ) ^ 2 := by
          rw [pow_add]
        _ ≤ (2 / δ) * 4 := by nlinarith [hK]
        _ = 8 / δ := by ring
    have hpowJ : (2 : ℝ) ^ (J + 1) ≤ 8 / δ := by
      dsimp [J]
      simpa [Nat.add_assoc] using hpowK
    calc
      (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
          = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := hsplit
      _ ≤ (N : ℝ) + ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hfar
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J,
            (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell2
      _ = (N : ℝ) + ((∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j)) := by
            rw [hshell3]
      _ ≤ (N : ℝ) + ((2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) (add_le_add hsum2 hsumj)
      _ ≤ (N : ℝ) + (2 * (K : ℝ) + 12) / δ := by
            have h1 : (2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1) ≤ (2 * (K : ℝ) + 4) / δ + 8 / δ := by
              exact add_le_add (le_rfl : (2 * (K : ℝ) + 4) / δ ≤ (2 * (K : ℝ) + 4) / δ) hpowJ
            have h2 : (2 * (K : ℝ) + 4) / δ + 8 / δ = (2 * (K : ℝ) + 12) / δ := by ring
            linarith
      _ = largeSieveBound N δ := by
            dsimp [largeSieveBound, K]
  ·
    have hX : X = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, ?_⟩
      intro y hy
      by_contra hyx
      have hsep := hws hy hx hyx
      have hhalf := distToInt_le_half (y - x)
      linarith
    have hbound : (N : ℝ) ≤ largeSieveBound N δ := by
      unfold largeSieveBound
      exact le_add_of_nonneg_right (by positivity)
    simpa [hX, charRealSubIcc_zero] using hbound
theorem quadraticFormBound {ι : Type*} (s : Finset ι) (K : ι → ι → ℂ) (b : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsym : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ = ‖K y x‖)
    (hrow : ∀ x ∈ s, (∑ y ∈ s, ‖K x y‖) ≤ C) :
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖ ≤ C * ∑ x ∈ s, ‖b x‖ ^ 2 := by
  let u : ι × ι → ℝ := fun p => ‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)
  let v : ι × ι → ℝ := fun p => ‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)
  have htri : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ‖∑ y ∈ s, b x * star (b y) * K x y‖ :=
            norm_sum_le s (fun x => ∑ y ∈ s, b x * star (b y) * K x y)
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x * star (b y) * K x y‖ := by
            apply Finset.sum_le_sum
            intro x hx
            exact norm_sum_le s (fun y => b x * star (b y) * K x y)
      _ = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [norm_mul, norm_mul, norm_star]
  have hsumU : (∑ p ∈ s ×ˢ s, u p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ x ∈ s, ‖b x‖ ^ 2 * (∑ y ∈ s, ‖K x y‖) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, ‖b x‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hsumV : (∑ p ∈ s ×ˢ s, v p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b y‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ y ∈ s, ‖b y‖ ^ 2 * (∑ x ∈ s, ‖K x y‖) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
      _ ≤ ∑ y ∈ s, ‖b y‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro y hy
            have hxy : (∑ x ∈ s, ‖K x y‖) = ∑ x ∈ s, ‖K y x‖ := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsym x hx y hy
            have hle : (∑ x ∈ s, ‖K y x‖) ≤ C := hrow y hy
            rw [hxy]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hcs : (∑ p ∈ s ×ˢ s, u p * v p) ≤
      Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) u v
  have htri2 : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ p ∈ s ×ˢ s, u p * v p := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := htri
      _ = ∑ p ∈ s ×ˢ s, ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖ := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ s ×ˢ s, u p * v p := by
            apply Finset.sum_congr rfl
            intro p hp
            dsimp [u, v]
            have hsq : Real.sqrt (‖K p.1 p.2‖) * Real.sqrt (‖K p.1 p.2‖) = ‖K p.1 p.2‖ := by
              rw [← pow_two, Real.sq_sqrt (norm_nonneg _)]
            calc
              ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖
                  = (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) *
                      (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) := by
                    conv_lhs =>
                      rw [hsq.symm]
                    ring
              _ = u p * v p := rfl
  have hS : 0 ≤ ∑ x ∈ s, ‖b x‖ ^ 2 := Finset.sum_nonneg (fun x hx => sq_nonneg _)
  have hCS : 0 ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := mul_nonneg hC hS
  calc
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖
        ≤ ∑ p ∈ s ×ˢ s, u p * v p := htri2
    _ ≤ Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) := hcs
    _ ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
          have hU : Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumU
          have hV : Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumV
          calc
            Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2)
                ≤ Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) * Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
                  mul_le_mul hU hV (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
                  rw [← pow_two, Real.sq_sqrt hCS]
theorem largeSieveDual_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := by
  let S : ℝ := ∑ n ∈ Finset.Icc (M + 1) (M + N),
    ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hnorm : S = ‖(S : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hS]
  have hdq := dualQuadraticIdentity_Icc M N X b
  have hinner : ∀ x y : ℝ,
      (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) =
        star (charRealSubIcc M N (x - y)) := by
    intro x y
    have hm1 := star_sum (s := Finset.Icc (M + 1) (M + N))
      (fun n : ℤ => charReal ((n : ℝ) * (x - y)))
    exact hm1.symm
  have hqb := quadraticFormBound X (fun x y => star (charRealSubIcc M N (x - y))) b
    (largeSieveBound_nonneg N hδ)
    (by
      intro x hx y hy
      rw [norm_star, norm_star, charRealSubIcc_norm_sym])
    (by
      intro x hx
      simpa [norm_star] using wellSpacedRowSum M N hδ X hws x hx)
  have hchain : (↑(∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) := by
    rw [hdq]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hinner x y]
  calc
    S = ‖(S : ℂ)‖ := hnorm
    _ = ‖(∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) : ℂ)‖ := by
          rw [hchain]
    _ ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := hqb
theorem largeSievePrimal_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (a : ℤ → ℂ) :
    (∑ x ∈ X, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), (charReal ((n : ℝ) * x) : ℂ) * a n‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) := by
  have hdual := largeSieveDual_wellSpaced M N hδ X hws
  exact (largeSieveDuality (s := X) (t := Finset.Icc (M + 1) (M + N))
    (A := fun x n => (charReal ((n : ℝ) * x) : ℂ)) (largeSieveBound_nonneg N hδ)).2 hdual a
end
end AnalyticNumberTheory.LargeSieve
end
/- BombieriVinogradov.Definitions.CharacterSums -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
def intervalCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi (n : ZMod q)
def unitCharacterSum {q : Nat} (a : (ZMod q)ˣ -> Complex)
    (chi : DirichletCharacter Complex q) : Complex := by
  letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * chi (x : ZMod q)
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Definitions.VaughanMeanValue -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
def positiveIntervalCoefficients (a : Nat -> Complex) (n : Int) : Complex :=
  a n.toNat
def positiveCharacterSum (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  intervalCharacterSum (positiveIntervalCoefficients a) 0 M q chi
def bilinearCharacterProduct (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  positiveCharacterSum a M q chi * positiveCharacterSum b N q chi
end BombieriVinogradov.VaughanMeanValue
end
end
/- BombieriVinogradov.Proof.LargeSieve.CharacterOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem primitiveSum_le_all (q : Nat) (f : DirichletCharacter Complex q -> Real)
    (hf : ∀ chi, 0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q, f chi <= ∑ chi, f chi := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := primitiveCharacters q) hf
theorem star_character_apply_unit {q : Nat} (chi : DirichletCharacter Complex q)
    (x : (ZMod q)ˣ) :
    star (chi (x : ZMod q)) = chi ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem characterOrthogonalityOnUnits {q : Nat} [NeZero q]
    (x y : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter Complex q,
        star (chi (x : ZMod q)) * chi (y : ZMod q)) =
      if x = y then (q.totient : Complex) else 0 := by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex)
      x.isUnit (y : ZMod q))
theorem characterParseval {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient : Complex) * ∑ x, star (a x) * a x := by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (chi : DirichletCharacter Complex q) (x y : (ZMod q)ˣ) :
      star (chi (x : ZMod q)) * star (a x) *
          (a y * chi (y : ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x : ZMod q)) * chi (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem characterParseval_normSq {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using
    (characterParseval a)
theorem primitiveCharacterParseval_le {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ <= ∑ chi : DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.GaussSum -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem dirichletCharacterEnergy {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : Complex) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter Complex q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q : Complex) * (q.totient : Complex) := by
  calc
    _ = ∑ a : ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : Complex) * ∑ x : ZMod q, star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q : Complex) := by
  have htotient : (q.totient : Complex) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : Complex) * (q.totient : Complex) := gaussSumShiftParseval chi
    _ = (q.totient : Complex) * (q : Complex) := by ring
theorem normSq_gaussSum_stdAddChar {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q : Real) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
theorem norm_gaussSum_stdAddChar_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q : Real) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.Farey -/
section
namespace BombieriVinogradov.LargeSieve
def unitFraction {q : Nat} (a : (ZMod q)ˣ) : Rat :=
  (a.val.val : Rat) / (q : Rat)
theorem unitFraction_coprime {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    Nat.Coprime a.val.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
theorem unitFraction_den {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).den = q := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden : ((unitFraction a).den : Int) = (q : Int) := by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem unitFraction_num {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val : Int) := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
abbrev FareyIndex (Q : Nat) :=
  Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ
def fareyValue {Q : Nat} (i : FareyIndex Q) : Rat :=
  unitFraction i.2
theorem fareyValue_den {Q : Nat} (i : FareyIndex Q) :
    (fareyValue i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2
theorem fareyValue_injective (Q : Nat) :
    Function.Injective (fareyValue (Q := Q)) := by
  intro x y hxy
  have hxpos : 0 < x.1.1 := (Finset.mem_Icc.mp x.1.2).1
  have hypos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1 := ⟨hxpos.ne'⟩
  let _ : NeZero y.1.1 := ⟨hypos.ne'⟩
  have hq : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (fareyValue x).den := (fareyValue_den x).symm
      _ = (fareyValue y).den := congrArg Rat.den hxy
      _ = y.1.1 := fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr : q = r := Subtype.ext hq
          subst r
          have hnum : (a.val.val : Int) = (b.val.val : Int) := by
            calc
              (a.val.val : Int) = (unitFraction a).num := (unitFraction_num a).symm
              _ = (unitFraction b).num := congrArg Rat.num hxy
              _ = (b.val.val : Int) := unitFraction_num b
          have habNat : a.val.val = b.val.val := Int.ofNat_inj.mp hnum
          have habZMod : a.val = b.val := ZMod.val_injective q.1 habNat
          have hab : a = b := Units.ext habZMod
          subst b
          rfl
end BombieriVinogradov.LargeSieve
end
/- BombieriVinogradov.Proof.LargeSieve.Fejer -/
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def additivePhase (x : Real) : Complex :=
  circleMap 0 1 (2 * Real.pi * x)
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.FareyRow -/
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def fareyIndices (Q : Nat) : Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.CharacterReduction -/
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem additivePhase_int_unitFraction {q : Nat} [NeZero q]
    (n : Int) (u : (ZMod q)ˣ) :
    additivePhase ((n : Real) * (unitFraction u : Real)) =
      ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
  rw [show (n : ZMod q) * (u : ZMod q) =
    (n * u.val.val : Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
theorem sum_units_eq_sum_residues {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (f : ZMod q -> Complex) :
    ∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u =
      ∑ x : ZMod q, chi x * f x := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hunits : (∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u) =
      ∑ x ∈ s, chi x * f x := by
    apply Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (t := s) (fun u hu => (u : ZMod q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit : IsUnit x := by simpa [s] using hx
      exact ⟨hxunit.unit, Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x := by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit, zero_mul]
def intervalAdditiveResidueSum (a : Int -> Complex) (M : Int) (N q : Nat)
    [NeZero q] (u : (ZMod q)ˣ) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)),
    a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
theorem gauss_mul_intervalCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n : Int) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) =
        chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n : ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n : ZMod q)) =
        a n * (chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
      rw [hshift n]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem q_mul_norm_intervalCharacterSum_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2 := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
theorem sum_primitive_inv (q : Nat) (f : DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q, f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q, f chi := by
  classical
  apply Finset.sum_bij (s := primitiveCharacters q) (t := primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hinv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive : DirichletCharacter.IsPrimitive psi := by
        simpa [primitiveCharacters] using hpsi
      have hinv : DirichletCharacter.IsPrimitive psi⁻¹ := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
theorem weightedPrimitiveCharacterSum_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := intervalAdditiveResidueSum a M N q
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp
theorem sum_fareyIndices_eq_sum_attach {Q : Nat} (f : FareyIndex Q -> Real) :
    ∑ i ∈ fareyIndices Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩ := by
  unfold fareyIndices
  rw [Finset.sum_sigma]
def modulusAdditiveEnergy (a : Int -> Complex) (M : Int) (N q : Nat) : Real :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2
theorem modulusAdditiveEnergy_eq {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  simp [modulusAdditiveEnergy, NeZero.ne q]
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- BombieriVinogradov.Helpers.DirichletCharacter.ConductorFacts -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.NonprincipalCard -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveNonprincipalCard -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_primitive_nonprincipal_le_totient {N : Nat} [NeZero N] :
    ((LargeSieve.primitiveCharacters N).erase 1).card <= N.totient := by
  calc
    ((LargeSieve.primitiveCharacters N).erase 1).card <=
        (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card :=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.primitiveCharacters N)))
    _ <= (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 :=
      Nat.le_succ _
    _ = N.totient := card_nonprincipal_add_one_eq_totient
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveLiftUniqueness -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end BombieriVinogradov.DirichletCharacter
end
/- H2CharacterBilinear -/
section
noncomputable section
open Finset Real
open scoped BigOperators
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def coprimeMask (a : ℕ → ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  if n.Coprime k then a n else 0
end TwinH2.CharacterBilinear
end
end
/- H2ConductorMasks -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
theorem changeLevel_nat_mask (q k n : ℕ) (chi : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (dvd_mul_right q k) chi (n : ZMod (q * k)) =
      if n.Coprime k then chi (n : ZMod q) else 0 := by
  by_cases hnk : n.Coprime k
  · rw [if_pos hnk]
    by_cases hnq : n.Coprime q
    · have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
        (dvd_mul_right q k) (Nat.isCoprime_iff_coprime.mpr (hnq.mul_right hnk))
      simpa only [Int.cast_natCast] using hh
    · have hqzero : chi (n : ZMod q) = 0 :=
        chi.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
      have hfull : ¬ n.Coprime (q * k) := fun h => hnq (h.of_dvd_right (dvd_mul_right q k))
      rw [hqzero]
      exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
        (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
  · rw [if_neg hnk]
    have hfull : ¬ n.Coprime (q * k) := fun h => hnk (h.of_dvd_right (dvd_mul_left k q))
    exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
theorem positive_sum_changeLevel_mask (a : ℕ → ℂ) (M q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    positiveCharacterSum a M (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      positiveCharacterSum (coprimeMask a k) M q chi := by
  unfold positiveCharacterSum intervalCharacterSum positiveIntervalCoefficients
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 ≤ n := le_of_lt (mem_Ioc.mp hn).1
  have hcast (d : ℕ) : (n.toNat : ZMod d) = (n : ZMod d) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  rw [← hcast (q * k), ← hcast q, changeLevel_nat_mask]
  unfold coprimeMask
  split_ifs <;> simp
theorem bilinear_changeLevel_mask (a b : ℕ → ℂ) (M N q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi := by
  unfold bilinearCharacterProduct
  rw [positive_sum_changeLevel_mask, positive_sum_changeLevel_mask]
theorem bilinear_changeLevel_mask_of_dvd (a b : ℕ → ℂ) (M N : ℕ)
    {d q : ℕ} (hd : d ∣ q) (hq : 0 < q) (chi : DirichletCharacter ℂ d) :
    bilinearCharacterProduct a b M N q (DirichletCharacter.changeLevel hd chi) =
      bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
        M N d chi := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨k, rfl⟩ := hd
  simpa only [Nat.mul_div_cancel_left _ hdpos] using
    bilinear_changeLevel_mask a b M N d k chi
theorem nonprincipal_bilinear_conductor_eq (a b : ℕ → ℂ) (M N q : ℕ)
    (hq : 0 < q) :
    (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖) =
      ∑ d ∈ q.divisors, ∑ chi ∈ (primitiveCharacters d).erase 1,
        ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
          M N d chi‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let F := fun (d : ℕ) (chi : DirichletCharacter ℂ d) =>
    ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
      M N d chi‖
  calc
    _ = ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        F chi.conductor chi.primitiveCharacter := by
      refine sum_congr (by ext χ; simp only [mem_erase]) ?_
      intro chi hchi
      dsimp only [F]
      rw [← bilinear_changeLevel_mask_of_dvd a b M N chi.conductor_dvd_level hq,
        chi.changeLevel_primitiveCharacter]
    _ = _ := BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F
end TwinH2.CharacterBilinear
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem product_congruences_compatible {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a m : ℤ} (ha : Int.gcd a q = 1)
    (h₁ : Int.ModEq q (m * n₁) a) (h₂ : Int.ModEq r (m * n₂) a) :
    Nat.ModEq (q.gcd r) n₁ n₂ := by
  have hdq : (q.gcd r : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr : (q.gcd r : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
  have hag : Int.gcd a (q.gcd r) = 1 :=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross : Int.ModEq (q.gcd r) (a * n₁) (a * n₂) := by
    have hleft := (h₂.of_dvd hdr).mul_right (n₁ : ℤ)
    have hright := (h₁.of_dvd hdq).mul_right (n₂ : ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hright)
  have hgpos : (0 : ℤ) < q.gcd r := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r : ℤ) a, hag, Nat.cast_one, Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0
theorem productProgressionWeight_eq_zero_of_incompatible
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : Int.gcd a q = 1) (hc : ¬Nat.ModEq (q.gcd r) n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  exact if_neg fun h ↦ hc (product_congruences_compatible hq ha h.1 h.2)
private theorem progressionRow_eq_unrestricted (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) :
    progressionRow N Q β c a m =
      ∑ q ∈ reducedModuli Q a, c q * progressionMass N β a q m := by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
  · rw [if_neg hm, progressionMass_eq_zero_of_not_coprime N β
      (Finset.mem_filter.mp hq).2 hm, mul_zero]
theorem dispersionW_eq_product_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if n₁.Coprime q ∧ n₂.Coprime r then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  unfold dispersionW
  simp_rw [progressionRow_eq_unrestricted, pow_two, Finset.sum_mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [progressionMass, mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hn : n₁.Coprime q ∧ n₂.Coprime r
  · rw [if_pos hn]
    unfold productProgressionWeight
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
    ring
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m _
    have hc : ¬(Int.ModEq q ((m : ℤ) * n₁) a ∧
        Int.ModEq r ((m : ℤ) * n₂) a) := fun h ↦ hn
      ⟨(coprime_of_product_congruent (Finset.mem_filter.mp hq).2 h.1).2,
        (coprime_of_product_congruent (Finset.mem_filter.mp hr).2 h.2).2⟩
    split_ifs <;> simp_all
def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem dispersionW_eq_compatible_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  classical
  rw [dispersionW_eq_product_progression_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
  · simp only [WCompatible, hc, and_true]
  · rw [productProgressionWeight_eq_zero_of_incompatible S w
      (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
      (Finset.mem_filter.mp hq).2 hc]
    simp [WCompatible, hc]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
def smoothWMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  (M * dyadicCutoffMass) *
    ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      (c q * c r / (q.lcm r : ℝ)) *
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
def smoothWNonzeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then
        (c q * c r * β n₁ * β n₂) * (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re
      else 0
theorem smoothWMain_eq_compatible_sum
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWMain M N Q β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * ((M / (q.lcm r)) * dyadicCutoffMass)
          else 0 := by
  classical
  unfold smoothWMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  split_ifs <;> ring
theorem dispersionW_eq_smoothWMain_add_nonzeroMode
    {M : ℝ} (hM : 0 < M) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW (dyadicCutoffNatSupport M) N Q
        (fun m ↦ scaledDyadicCutoff M m) β c a =
      smoothWMain M N Q β c a + smoothWNonzeroMode M N Q β c a := by
  classical
  rw [dispersionW_eq_compatible_sum _ _ _ _ _ _ _ hQ,
    smoothWMain_eq_compatible_sum]
  unfold smoothWNonzeroMode
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : WCompatible q r n₁ n₂
  · simp only [if_pos hc]
    rw [productProgressionWeight_eq_main_add_fourier hM a
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1) hc]
    ring
  · simp only [if_neg hc, add_zero]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private theorem totient_real_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h
theorem restricted_moebius_density_prod (q : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) =
        ∏ p ∈ r.primeFactors.filter (fun p ↦ p.Coprime q), (1 - (p : ℝ)⁻¹) := by
  let t := r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k := ∏ p ∈ t, p
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr : k ∣ r :=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq : k.Coprime q :=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub : k.divisors ⊆ r.divisors.filter (fun d ↦ d.Coprime q) := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr, hr⟩, hkq.of_dvd_left hdk⟩
  have hsum :
      (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) / d) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf : ¬Squarefree d := by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum, moebius_density hk, totient_real_prod, Nat.primeFactors_prod ht]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR
theorem restricted_moebius_density {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) / q =
        ((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ)) := by
  have hfilter : r.primeFactors.filter (fun p ↦ p.Coprime q) =
      r.primeFactors \ q.primeFactors := by
    ext p
    by_cases hp : p ∈ r.primeFactors
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq, Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ (q * r).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqrR : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [restricted_moebius_density_prod q hr, hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [totient_real_prod q, totient_real_prod (q * r)]
  calc
    _ = ((q : ℝ) * (q * r : ℕ)) *
        ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
    _ = _ := by rw [hprod]; ring
def smoothUMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    uModulusCoefficient N β c q r *
      ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ))
def vModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / (r.totient : ℝ)) * coprimeMass N β r
def smoothVZeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    vModulusCoefficient N β c q r *
      (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
        ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
          (ArithmeticFunction.moebius d : ℝ) / d))
theorem smoothVZeroMode_eq_smoothUMain
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothVZeroMode M N Q β c a = smoothUMain M N Q β c a := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hd :
      (M * dyadicCutoffMass / q) *
          (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d) =
        (M * dyadicCutoffMass) *
          (((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ))) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, restricted_moebius_density
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
  rw [hd]
  simp only [vModulusCoefficient, uModulusCoefficient, div_eq_mul_inv, mul_inv_rev]
  ring
def smoothUErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |uModulusCoefficient N β c q r| * ((q * r).divisors.card : ℝ)
def smoothVErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |vModulusCoefficient N β c q r| *
      coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)
theorem smoothUErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothUErrorEnvelope N Q β c a := by
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
theorem smoothVErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothVErrorEnvelope N Q β c a := by
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
theorem dispersionU_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionU S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothUErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionU_eq_double_sum]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ∑ m ∈ S, if m.Coprime (q * r) then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ)))| ≤ _
  conv_rhs => simp only [smoothUErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |uModulusCoefficient N β c q r| * (C * ((q * r).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (hbound M hM S hS (q * r)
          (mul_ne_zero (hQ q (Finset.mem_filter.mp hq).1)
            (hQ r (Finset.mem_filter.mp hr).1))) (abs_nonneg _)
    _ = _ := by ring
theorem dispersionV_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionV S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothVErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionV_eq_progression_sum, ← smoothVZeroMode_eq_smoothUMain M N Q β c a hQ]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        ∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d)))| ≤ _
  conv_rhs => simp only [smoothVErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  let z := (M * dyadicCutoffMass / q) *
    ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) / d
  have hinner :
      |(∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - coprimeMass N β q * z| ≤
        C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ) := by
    unfold coprimeMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ N, |β n *
          (∑ m ∈ S, if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (if n.Coprime q then β n else 0) * z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ N, C * (if n.Coprime q then |β n| else 0) * (r.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n.Coprime q
        · simp only [Nat.Coprime] at hn ⊢
          simp only [hn, true_and, if_true]
          rw [← mul_sub, abs_mul]
          calc
            _ ≤ |β n| * (C * (r.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (hbound M hM S hS q r n
                  (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
                  (hQ r (Finset.mem_filter.mp hr).1) hn a (Finset.mem_filter.mp hq).2)
                (abs_nonneg _)
            _ = _ := by ring
        · simp only [Nat.Coprime] at hn ⊢
          simp [hn]
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ |vModulusCoefficient N β c q r| *
        (C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = _ := by ring
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCovariance -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def betaReducedResidues (δ : ℕ) : Finset ℕ :=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)
theorem betaReducedResidues_card (δ : ℕ) :
    (betaReducedResidues δ).card = δ.totient := by
  simp only [betaReducedResidues, Nat.totient_eq_card_coprime, Nat.coprime_comm]
def betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q ∧ Nat.ModEq δ n b then β n else 0
private theorem sum_betaReducedResidues_indicator {δ n : ℕ}
    (hδ : 0 < δ) (hn : n.Coprime δ) (z : ℝ) :
    (∑ b ∈ betaReducedResidues δ, if Nat.ModEq δ n b then z else 0) = z := by
  have hm : n % δ ∈ betaReducedResidues δ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ = 1
    rw [(Nat.mod_modEq n δ).gcd_eq, hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he' : n % δ = b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim
theorem sum_betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ : ℕ} (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ, betaResidueMass N β q δ b) =
      coprimeMass N β q := by
  unfold betaResidueMass coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hn' := hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn, true_and, if_true]
    exact sum_betaReducedResidues_indicator hδ (hn'.of_dvd_right hdq) _
  · simp [hn]
private theorem beta_pair_indicator {q r n₁ n₂ : ℕ}
    (hq : 0 < q) (z₁ z₂ : ℝ) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      (if n₁.Coprime q ∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0) *
      (if n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0)) =
        if WCompatible q r n₁ n₂ then z₁ * z₂ else 0 := by
  classical
  by_cases h₁ : n₁.Coprime q
  · by_cases h₂ : n₂.Coprime r
    · have h₁' := h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible, Nat.Coprime, h₁, h₂, true_and]
      by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b : ℕ) :
            Nat.ModEq (q.gcd r) n₁ b ↔ Nat.ModEq (q.gcd r) n₂ b :=
          ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite, mul_zero]
        exact sum_betaReducedResidues_indicator (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq (q.gcd r) n₁ b
        · have hb' : ¬Nat.ModEq (q.gcd r) n₂ b :=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂, WCompatible]
  · simp [h₁, WCompatible]
theorem compatible_beta_sum_eq_residue_products
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0) =
        ∑ b ∈ betaReducedResidues (q.gcd r),
          betaResidueMass N β q (q.gcd r) b *
          betaResidueMass N β r (q.gcd r) b := by
  classical
  simp only [betaResidueMass, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (beta_pair_indicator hq (β n₁) (β n₂)).symm
def betaCovariance (N : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues (q.gcd r),
    (betaResidueMass N β q (q.gcd r) b -
      coprimeMass N β q / ((q.gcd r).totient : ℝ)) *
    (betaResidueMass N β r (q.gcd r) b -
      coprimeMass N β r / ((q.gcd r).totient : ℝ))
theorem beta_covariance_identity
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      betaResidueMass N β q (q.gcd r) b *
      betaResidueMass N β r (q.gcd r) b) -
        coprimeMass N β q * coprimeMass N β r / ((q.gcd r).totient : ℝ) =
      betaCovariance N β q r := by
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hφ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold betaCovariance
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaReducedResidues_card,
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_left q r),
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring
theorem totient_pair_density_eq_lcm {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q * r).totient : ℝ) /
        ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ)) =
      1 / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ)) := by
  have hφq : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl : (q.lcm r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht : ((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ) =
      (q.totient : ℝ) * (r.totient : ℝ) * (q.gcd r : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q * r : ℕ) := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _ = (((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ)) * (q.lcm r : ℝ) := by ring
    _ = _ := by rw [ht, mul_assoc _ (q.gcd r : ℝ), hlcm, one_mul]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H2LinnikMainMode -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def principalZeroMode (M : ℝ) (d1 d2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))
def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
theorem coprime_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ)) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring
def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end
/- H2QCommonSpacing -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
private theorem le_distToInt_of_all_int (z δ : ℝ)
    (h : ∀ k : ℤ, δ ≤ |z-(k:ℝ)|) : δ ≤ distToInt z := by
  unfold distToInt
  apply le_min
  · have he : z-(⌊z⌋:ℝ) = Int.fract z := rfl
    simpa only [he,abs_of_nonneg (Int.fract_nonneg z)] using h ⌊z⌋
  · have he : z-((⌊z⌋+1:ℤ):ℝ) = -(1-Int.fract z) := by
      push_cast
      unfold Int.fract
      ring
    simpa only [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one z).le)]
      using h (⌊z⌋+1)
theorem common_fraction_spacing {u V v₁ v₂ a₁ a₂ : ℕ}
    (hu : 0 < u) (hV : 0 < V) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁V : v₁ ≤ V) (hv₂V : v₂ ≤ V)
    (ha₁ : a₁ < u*v₁) (ha₂ : a₂ < u*v₂)
    (hne : (a₁:ℝ)/((u:ℝ)*v₁) ≠ (a₂:ℝ)/((u:ℝ)*v₂)) :
    1/((u:ℝ)*(V:ℝ)^2) ≤
      distToInt ((a₁:ℝ)/((u:ℝ)*v₁)-(a₂:ℝ)/((u:ℝ)*v₂)) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hv₁R : 0 < (v₁:ℝ) := by exact_mod_cast hv₁
  have hv₂R : 0 < (v₂:ℝ) := by exact_mod_cast hv₂
  let x : ℝ := (a₁:ℝ)/((u:ℝ)*v₁)
  let y : ℝ := (a₂:ℝ)/((u:ℝ)*v₂)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hx1 : x < 1 := by
    apply (div_lt_one (mul_pos huR hv₁R)).2
    exact_mod_cast ha₁
  have hy1 : y < 1 := by
    apply (div_lt_one (mul_pos huR hv₂R)).2
    exact_mod_cast ha₂
  change 1/((u:ℝ)*(V:ℝ)^2) ≤ distToInt (x-y)
  apply le_distToInt_of_all_int
  intro k
  let z : ℤ := (a₁:ℤ)*v₂-(a₂:ℤ)*v₁-k*u*v₁*v₂
  have he : (x-y-(k:ℝ))*((u:ℝ)*v₁*v₂) = (z:ℝ) := by
    dsimp [x,y,z]
    push_cast
    field_simp [huR.ne',hv₁R.ne',hv₂R.ne'] <;> ring
  have hz : z ≠ 0 := by
    intro hz
    have hxyk : x-y = (k:ℝ) := by
      rw [hz,Int.cast_zero] at he
      have hd : (u:ℝ)*v₁*v₂ ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    have hklo : (-1:ℝ) < (k:ℝ) := by linarith
    have hkhi : (k:ℝ) < 1 := by linarith
    have hkloI : (-1:ℤ) < k := by exact_mod_cast hklo
    have hkhiI : k < (1:ℤ) := by exact_mod_cast hkhi
    have hk : k = 0 := by omega
    apply hne
    change x = y
    rw [hk,Int.cast_zero] at hxyk
    exact sub_eq_zero.mp hxyk
  have hzabs : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hd : 0 < (u:ℝ)*v₁*v₂ := by positivity
  have hden : (u:ℝ)*v₁*v₂ ≤ (u:ℝ)*(V:ℝ)^2 := by
    have hh₁ : (v₁:ℝ) ≤ V := by exact_mod_cast hv₁V
    have hh₂ : (v₂:ℝ) ≤ V := by exact_mod_cast hv₂V
    calc
      _ = (u:ℝ)*((v₁:ℝ)*v₂) := by ring
      _ ≤ (u:ℝ)*((V:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hh₁ hh₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) huR.le
      _ = _ := by ring
  calc
    _ ≤ 1/((u:ℝ)*v₁*v₂) := one_div_le_one_div_of_le hd hden
    _ ≤ |x-y-(k:ℝ)| := by
      apply (div_le_iff₀ hd).2
      rw [← abs_of_pos hd,← abs_mul,he]
      exact hzabs
noncomputable def commonIndices (u V : ℕ) : Finset (FareyIndex (u*V)) :=
  (fareyIndices (u*V)).filter (fun i => u ∣ i.1.1)
noncomputable def commonPoints (u V : ℕ) : Finset ℝ :=
  (commonIndices u V).image (fun i => (fareyValue i:ℝ))
theorem commonPoints_wellSpaced {u V : ℕ} (hu : 0 < u) (hV : 0 < V) :
    wellSpacedReal (commonPoints u V) (1/((u:ℝ)*(V:ℝ)^2)) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨v₁,hv₁⟩ := (mem_filter.mp hi).2
  obtain ⟨v₂,hv₂⟩ := (mem_filter.mp hj).2
  have hipos : 0 < i.1.1 := (mem_Icc.mp i.1.2).1
  have hjpos : 0 < j.1.1 := (mem_Icc.mp j.1.2).1
  letI : NeZero i.1.1 := ⟨hipos.ne'⟩
  letI : NeZero j.1.1 := ⟨hjpos.ne'⟩
  have hv₁pos : 0 < v₁ := by
    have h := hipos
    rw [hv₁] at h
    by_contra! hn
    have hz : v₁ = 0 := by omega
    simp [hz] at h
  have hv₂pos : 0 < v₂ := by
    have h := hjpos
    rw [hv₂] at h
    by_contra! hn
    have hz : v₂ = 0 := by omega
    simp [hz] at h
  have hv₁V : v₁ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hiV := (mem_Icc.mp i.1.2).2
    rw [hv₁] at hiV
    omega
  have hv₂V : v₂ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hjV := (mem_Icc.mp j.1.2).2
    rw [hv₂] at hjV
    omega
  have hiEq : (fareyValue i:ℝ) = (i.2.val.val:ℝ)/((u:ℝ)*v₁) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₁
  have hjEq : (fareyValue j:ℝ) = (j.2.val.val:ℝ)/((u:ℝ)*v₂) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₂
  have hai : i.2.val.val < u*v₁ := by rw [← hv₁]; exact ZMod.val_lt _
  have haj : j.2.val.val < u*v₂ := by rw [← hv₂]; exact ZMod.val_lt _
  rw [hiEq,hjEq] at hxy ⊢
  exact common_fraction_spacing hu hV hv₁pos hv₂pos hv₁V hv₂V hai haj hxy
theorem common_additive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ x ∈ commonPoints u V,
      ‖∑ n ∈ Icc (M+1) (M+N), charReal ((n:ℝ)*x)*a n‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Icc (M+1) (M+N), ‖a n‖^2 := by
  apply largeSievePrimal_wellSpaced M N (by positivity)
  exact commonPoints_wellSpaced hu hV
end TwinH2.CommonModulusLS
end
/- H2QCommonPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem common_charReal_eq_additivePhase (x : ℝ) :
    charReal x = additivePhase x := by
  simp only [charReal,additivePhase,circleMap_zero,one_mul]
    <;> congr 1 <;> push_cast <;> ring
noncomputable def commonDirectSample (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    {Q : ℕ} (i : FareyIndex Q) : ℂ :=
  ∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*(fareyValue i:ℝ))*a n
theorem interval_residue_eq_common_sample {Q q : ℕ} [NeZero q]
    (hq : q ∈ Icc 1 Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (z : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q z =
      commonDirectSample a M N (⟨⟨q,hq⟩,z⟩ : FareyIndex Q) := by
  unfold intervalAdditiveResidueSum commonDirectSample fareyValue
  apply sum_congr rfl
  intro n hn
  rw [← additivePhase_int_unitFraction n z,← common_charReal_eq_additivePhase]
  ring
theorem common_modulus_energy_eq (u V : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q), modulusAdditiveEnergy a M N q) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
  simp only [commonIndices,sum_filter]
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 (u*V))
    (fun q => if u ∣ q then modulusAdditiveEnergy a M N q else 0)]
  apply sum_congr rfl
  intro q hq
  letI : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  by_cases hd : u ∣ q.1
  · simp only [hd,if_true]
    rw [modulusAdditiveEnergy_eq]
    apply sum_congr rfl
    intro z hz
    rw [interval_residue_eq_common_sample q.2 a M N z]
  · simp [hd]
theorem common_direct_additive_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have h := common_additive_large_sieve hu hV M N a
  have hi : Icc (M+1) (M+(N:ℤ)) = Ioc M (M+(N:ℤ)) := by
    ext n
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi] at h
  have he :
      (∑ x ∈ commonPoints u V,
        ‖∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*x)*a n‖^2) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
    unfold commonPoints commonDirectSample
    apply Finset.sum_image
    intro i hi j hj hij
    apply fareyValue_injective (u*V)
    have hij' : (fareyValue i:ℝ) = (fareyValue j:ℝ) := hij
    exact_mod_cast hij'
  rwa [he] at h
theorem common_primitive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
      ((q:ℝ)/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  calc
    _ ≤ ∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
        modulusAdditiveEnergy a M N q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1⟩
      rw [modulusAdditiveEnergy_eq]
      exact weightedPrimitiveCharacterSum_le_additive a M N
    _ = _ := common_modulus_energy_eq u V a M N
    _ ≤ _ := common_direct_additive_sieve hu hV a M N
theorem common_primitive_dyadic_block {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (1/((u:ℝ)*V)) * (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
  have huV : 0 < (u:ℝ)*V := by exact_mod_cast Nat.mul_pos hu hV
  have hsub : (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q) ⊆
      (Icc 1 (u*(2*V))).filter (fun q => u ∣ q) := by
    intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hV).ne').trans (mem_Icc.mp hq).1,
        (mem_Icc.mp hq).2⟩,hdiv⟩
  have hmajor (q : ℕ)
      (hq : q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q)) :
      1/(q.totient:ℝ) ≤ (1/((u:ℝ)*V))*((q:ℝ)/(q.totient:ℝ)) := by
    have hlo : (u:ℝ)*V ≤ (q:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have hone : (1:ℝ) ≤ (q:ℝ)/((u:ℝ)*V) :=
      (le_div_iff₀ huV).2 (by simpa using hlo)
    calc
      _ ≤ ((q:ℝ)/((u:ℝ)*V))/(q.totient:ℝ) :=
        div_le_div_of_nonneg_right hone (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
        (1/((u:ℝ)*V))*(((q:ℝ)/(q.totient:ℝ)) *
          ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) := by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)).trans_eq (by ring)
    _ = (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 :=
      (mul_sum _ _ _).symm
    _ ≤ (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc 1 (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := common_primitive_large_sieve hu (show 0 < 2*V by omega) a M N
      have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/((u:ℝ)*V))
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
end TwinH2.CommonModulusLS
end
/- H2QCommonPrimitiveBounds -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem largeSieveBound_reciprocal_log (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    largeSieveBound N (1/T) ≤
      (N:ℝ)+(2*(Real.log T/Real.log 2)+14)*T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hlog : 0 ≤ Real.log T/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hc := (Nat.ceil_lt_add_one hlog).le
  rw [largeSieveBound,one_div_one_div,div_div_eq_mul_div,div_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hT0.le)
theorem common_primitive_dyadic_block_log {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hbound := largeSieveBound_reciprocal_log N hT
  calc
    _ ≤ (1/((u:ℝ)*V)) *
        (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) :=
      common_primitive_dyadic_block hu hV a M N
    _ ≤ (1/((u:ℝ)*V)) *
        (((N:ℝ)+(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)*
          ((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _ = _ := by
      field_simp [huR.ne',hVR.ne']
      <;> ring
theorem common_primitive_dyadic_unit_bound {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (N:ℝ)^2/((u:ℝ)*V) +
        4*(N:ℝ)*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hlog : 0 ≤ Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hmass : (∑ n ∈ Ioc M (M+N), ‖a n‖^2) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc M (M+N), (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        nlinarith [ha n hn,norm_nonneg (a n)]
      _ = _ := by simp
  calc
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 :=
      common_primitive_dyadic_block_log hu hV a M N
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) * (N:ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TwinH2.CommonModulusLS
end
/- H2QCommonConductor -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem common_inv_totient_sum_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ t ∈ Icc 1 R, 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
  have h := sum_fouvryTau_div_totient_le_real 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi : Ioc 0 R = Icc 1 R := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he : (∑ t ∈ Icc 1 R, (fouvryTau 1 t:ℝ)/(t.totient:ℝ)) =
      ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) := by
    apply sum_congr rfl
    intro t ht
    rw [fouvryTau_order_one (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h
end TwinH2.CommonModulusLS
end
/- H2QCommonDyadic -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
noncomputable def commonDyadicCell (R k : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun v => Nat.log2 v = k)
theorem common_dyadic_index {R v : ℕ} (hv : v ∈ Icc 1 R) :
    Nat.log2 v < Nat.log2 R+1 := by
  have h := Nat.log_mono_right (b:=2) (mem_Icc.mp hv).2
  simp only [← Nat.log2_eq_log_two] at h
  omega
theorem common_dyadic_bounds {R k v : ℕ} (hv : v ∈ commonDyadicCell R k) :
    2^k ≤ v ∧ v ≤ 2*(2^k) ∧ 2^k ≤ R := by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hlo : 2^k ≤ v := by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi : v < 2^(k+1) := by rw [← hk]; exact Nat.lt_log2_self
  have he : 2^(k+1) = 2*(2^k) := by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩
theorem common_dyadic_sum_eq (R : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (Nat.log2 R+1), ∑ v ∈ commonDyadicCell R k, F v) =
      ∑ v ∈ Icc 1 R, F v := by
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hidx := common_dyadic_index hv
  simp only [sum_ite_eq,mem_range,if_pos hidx]
theorem common_dyadic_image_subset {u R k : ℕ} (hu : 0 < u) :
    (commonDyadicCell R k).image (fun v => u*v) ⊆
      (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q) := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨hlo,hhi,hR⟩ := common_dyadic_bounds hv
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_le_mul_left u hlo,Nat.mul_le_mul_left u hhi⟩,dvd_mul_right u v⟩
theorem common_dyadic_cell_le (u R k : ℕ) (hu : 0 < u)
    (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ v ∈ commonDyadicCell R k, F (u*v)) ≤
      ∑ q ∈ (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q), F q := by
  have hi : ∀ v ∈ commonDyadicCell R k, ∀ w ∈ commonDyadicCell R k,
      u*v = u*w → v = w :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hu he
  calc
    _ = ∑ q ∈ (commonDyadicCell R k).image (fun v => u*v), F q :=
      (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (common_dyadic_image_subset hu)
      (fun q _ _ => hF q)
noncomputable def commonLogCost (u R : ℕ) : ℝ :=
  2*(Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2)+14
theorem commonLogCost_nonneg {u R : ℕ} (hu : 0 < u) (hR : 0 < R) :
    0 ≤ commonLogCost u R := by
  have ht : 1 ≤ (u:ℝ)*(2*(R:ℝ))^2 := by
    exact_mod_cast (Nat.mul_pos hu (pow_pos (by omega : 0 < 2*R) 2))
  have hl : 0 ≤ Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ht) (Real.log_pos (by norm_num)).le
  unfold commonLogCost
  positivity
theorem commonLogCost_mono {u U v V : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huU : u ≤ U) (hvV : v ≤ V) :
    commonLogCost u v ≤ commonLogCost U V := by
  have hmul : (u:ℝ)*(2*(v:ℝ))^2 ≤ (U:ℝ)*(2*(V:ℝ))^2 := by
    exact_mod_cast Nat.mul_le_mul huU
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hvV) 2)
  have hl := Real.log_le_log (by positivity : 0 < (u:ℝ)*(2*(v:ℝ))^2) hmul
  have hd := div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold commonLogCost
  linarith
end TwinH2.CommonModulusLS
end
/- H2SplitDistributionBFIAtom -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
theorem reduced_gcd_eq_iff {t j s : ℕ} (ht : 0<t) :
    (t*j).gcd (t*s)=t ↔ j.Coprime s := by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t ↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩
end TwinH2.Linnik
end
end
/- H2SplitBFIBoxSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ
def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
end TwinH2.Linnik
end
end
/- H2SplitDistributionBFIGcdRows -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
def reducedGcdAxis (t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (t ∣ ·)).image (·/t)
theorem mem_reducedGcdAxis {t j : ℕ} (ht : 0<t) (U : Finset ℕ) :
    j∈reducedGcdAxis t U ↔ t*j∈U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩
theorem reducedGcdAxis_subset_Icc_div {t S : ℕ} (ht : 0<t) {U : Finset ℕ}
    (hU : U⊆Icc 1 S) : reducedGcdAxis t U ⊆ Icc 1 (S/t) := by
  intro j hj
  obtain ⟨hl,hh⟩ := mem_Icc.mp (hU ((mem_reducedGcdAxis ht U).mp hj))
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,(Nat.le_div_iff_mul_le ht).mpr
    ((Nat.mul_comm j t).le.trans hh)⟩
private theorem sum_divisible_to_axis (t : ℕ) (_ht : 0<t) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ U, if t∣i then f i else 0) = ∑ j ∈ reducedGcdAxis t U, f (t*j) := by
  let T := U.filter (t∣·)
  have hinj : Set.InjOn (fun i : ℕ => i/t) T := by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold reducedGcdAxis
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]
theorem sum_gcd_fiber_to_axes (t : ℕ) (ht : 0<t) (U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then F i b else 0) =
    ∑ j ∈ reducedGcdAxis t U, ∑ s ∈ reducedGcdAxis t U,
      if j.Coprime s then F (t*j) (t*s) else 0 := by
  calc
    _ = ∑ i ∈ U, if t∣i then
        ∑ b ∈ U, if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb : t∣b
        · rw [if_pos hb]
        · have hne : i.gcd b ≠ t := fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne : i.gcd b ≠ t := fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _ = _ := by
      simp_rw [sum_divisible_to_axis t ht U,reduced_gcd_eq_iff ht]
end TwinH2.Linnik
end
end
/- H2CenteredResidues -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem abs_centered_product_le (x e1 e2 : ℝ) :
    |(x-e1)*(x-e2)| ≤ 2*x^2+e1^2+e2^2 := by
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (x+e1), sq_nonneg (x+e2),
      sq_nonneg ((x-e1)+(x-e2)), sq_nonneg ((x-e1)-(x-e2))]
end TwinH2.Linnik
end
end
/- H2PrimeResidueParseval -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem nat_character_pair_orthogonality {q : ℕ} [NeZero q] (n1 n2 : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (n1 : ZMod q)) * χ (n2 : ZMod q)) =
      if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
  by_cases hn1 : n1.Coprime q
  · let u : (ZMod q)ˣ := ZMod.unitOfCoprime n1 hn1
    have hu : (u : ZMod q) = (n1 : ZMod q) := rfl
    have hs (χ : DirichletCharacter ℂ q) :
        star (χ (n1 : ZMod q)) = χ ((n1 : ZMod q)⁻¹) := by
      simpa only [hu] using star_character_apply_unit χ u
    simp_rw [hs]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      ((ZMod.isUnit_iff_coprime n1 q).mpr hn1)]
    have he : WCompatible q q n1 n2 ↔ (n1 : ZMod q) = (n2 : ZMod q) := by
      constructor
      · intro h
        apply (ZMod.natCast_eq_natCast_iff n1 n2 q).mpr
        simpa only [Nat.gcd_self] using h.2.2
      · intro h
        have hn2 : n2.Coprime q := (ZMod.isUnit_iff_coprime n2 q).mp
          (h ▸ (ZMod.isUnit_iff_coprime n1 q).mpr hn1)
        exact ⟨hn1, hn2, by
          simpa only [Nat.gcd_self] using (ZMod.natCast_eq_natCast_iff n1 n2 q).mp h⟩
    simp only [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ (n1 : ZMod q) = 0 :=
      χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn1)
    have hc : ¬WCompatible q q n1 n2 := fun h => hn1 h.1
    simp only [hz, star_zero, zero_mul, sum_const_zero, if_neg hc]
end TwinH2.Linnik
end
end
/- H2LinnikZeroCovariance -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem unitCenteredZeroMode_expand (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    unitCenteredZeroMode M d1 d2 n1 n2 =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
       (if n1.Coprime d1 then (1 : ℝ) else 0)*
         (if n2.Coprime d2 then (1 : ℝ) else 0)/((d1.gcd d2).totient : ℝ)) := by
  unfold unitCenteredZeroMode centeredZeroMode WCompatible
  by_cases h1 : n1.Coprime d1 <;> by_cases h2 : n2.Coprime d2 <;>
    by_cases h3 : Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
end TwinH2.Linnik
end
end
/- H2QCommonHighPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
noncomputable def commonPrimitiveEnergy (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2
theorem commonPrimitiveEnergy_nonneg (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonPrimitiveEnergy a M N q := by
  unfold commonPrimitiveEnergy
  positivity
noncomputable def commonHighPrimitiveEnergy (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if H < (q:ℝ) then commonPrimitiveEnergy a M N q else 0
theorem commonHighPrimitiveEnergy_nonneg (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonHighPrimitiveEnergy H a M N q := by
  unfold commonHighPrimitiveEnergy
  split_ifs
  · exact commonPrimitiveEnergy_nonneg a M N q
  · rfl
noncomputable def commonHighCost (u R N : ℕ) (H : ℝ) : ℝ :=
  2*(N:ℝ)^2/H + 4*(N:ℝ)*(R:ℝ)*commonLogCost u R
theorem commonHighCost_nonneg {u R N : ℕ} {H : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) :
    0 ≤ commonHighCost u R N H := by
  have hlog := commonLogCost_nonneg hu hR
  unfold commonHighCost
  positivity
theorem common_high_dyadic_cell {u R : ℕ} (hu : 0 < u) (hR : 0 < R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N k : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ commonDyadicCell R k,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      commonHighCost u R N H := by
  let V : ℕ := 2^k
  have hV : 0 < V := pow_pos (by norm_num) _
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  by_cases hhas : ∃ v ∈ commonDyadicCell R k, H < ((u*v:ℕ):ℝ)
  · obtain ⟨v,hv,hHv⟩ := hhas
    have hb := common_dyadic_bounds hv
    have hVleR : V ≤ R := hb.2.2
    have hVleRR : (V:ℝ) ≤ R := by exact_mod_cast hVleR
    have hvupper : (v:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hb.2.1
    have hHden : H ≤ 2*((u:ℝ)*V) := by
      have hmul := mul_le_mul_of_nonneg_left hvupper huR.le
      push_cast at hHv
      nlinarith
    have hfirst : (N:ℝ)^2/((u:ℝ)*V) ≤ 2*(N:ℝ)^2/H := by
      apply (div_le_div_iff₀ (mul_pos huR hVR) hH).2
      nlinarith [mul_le_mul_of_nonneg_left hHden (sq_nonneg (N:ℝ))]
    have hlog := commonLogCost_mono hu hV le_rfl hVleR
    have hlog0 := commonLogCost_nonneg hu hV
    have hsecond : 4*(N:ℝ)*(V:ℝ)*commonLogCost u V ≤
        4*(N:ℝ)*(R:ℝ)*commonLogCost u R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hVleRR (by positivity))
        hlog hlog0 (by positivity)
    calc
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ) :=
        common_dyadic_cell_le u R k hu
          (fun q => commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ))
          (fun q => div_nonneg (commonHighPrimitiveEnergy_nonneg H a M N q)
            (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          (1/(q.totient:ℝ))*commonPrimitiveEnergy a M N q := by
        apply sum_le_sum
        intro q hq
        unfold commonHighPrimitiveEnergy
        split_ifs
        · exact le_of_eq (by ring)
        · simp only [zero_div]
          exact mul_nonneg (by positivity) (commonPrimitiveEnergy_nonneg a M N q)
      _ ≤ (N:ℝ)^2/((u:ℝ)*V) + 4*(N:ℝ)*(V:ℝ)*commonLogCost u V := by
        simpa only [commonPrimitiveEnergy,commonLogCost] using
          common_primitive_dyadic_unit_bound hu hV a M N ha
      _ ≤ _ := by
        unfold commonHighCost
        exact add_le_add hfirst hsecond
  · have hzero : (∑ v ∈ commonDyadicCell R k,
        commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hn : ¬ H < ((u*v:ℕ):ℝ) := fun h => hhas ⟨v,hv,h⟩
      simp only [commonHighPrimitiveEnergy,if_neg hn,zero_div]
    rw [hzero]
    exact commonHighCost_nonneg hu hR hH
theorem common_primitive_high_conductor_bound {u R : ℕ}
    (hu : 0 < u) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost u R N H := by
  rw [← common_dyadic_sum_eq R
    (fun v => commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ))]
  calc
    _ ≤ ∑ k ∈ range (Nat.log2 R+1), commonHighCost u R N H :=
      sum_le_sum (fun k hk => common_high_dyadic_cell hu hR H hH a M N k ha)
    _ = _ := by simp
end TwinH2.CommonModulusLS
end
/- H2QCommonLowPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
noncomputable def commonLowEnergy (H : ℝ) (E : ℕ → ℝ) (d : ℕ) : ℝ :=
  if (d:ℝ) ≤ H then E d else 0
theorem common_low_divisor_sum_le (G : ℕ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (∑ d ∈ G.divisors, commonLowEnergy H E d) ≤ H^2*K := by
  have hsub : G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H) ⊆ Icc 1 ⌊H⌋₊ := by
    intro d hd
    obtain ⟨hd,hHd⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _ = ∑ d ∈ G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H), E d := by
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ Icc 1 ⌊H⌋₊, E d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _ ≤ ∑ _d ∈ Icc 1 ⌊H⌋₊, H*K := by
      apply sum_le_sum
      intro d hd
      have hdH : (d:ℝ) ≤ H :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _ = (⌊H⌋₊:ℝ)*(H*K) := by simp
    _ ≤ H*(H*K) := mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _ = _ := by ring
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.CommonModulusLS
end
/- H1CZeroModeExact -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedZeroMode_eq_covariance (P : Finset ℕ) (β : ℕ → ℝ) (M : ℝ)
    {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂) =
      (M*dyadicCutoffMass/(q.lcm r : ℝ)) * betaCovariance P β q r := by
  let L := M*dyadicCutoffMass/(q.lcm r : ℝ)
  let h := ((q.gcd r).totient : ℝ)
  let U : ℕ → ℝ := fun n => if n.Coprime q then β n else 0
  let V : ℕ → ℝ := fun n => if n.Coprime r then β n else 0
  let C : ℕ → ℕ → ℝ := fun n₁ n₂ => if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
  have hpoint (n₁ n₂ : ℕ) :
      β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂ =
        L * (C n₁ n₂ - U n₁ * V n₂ / h) := by
    rw [unitCenteredZeroMode_expand]
    unfold L C U V h
    split_ifs <;> ring
  simp_rw [hpoint]
  calc
    _ = L * ((∑ n₁ ∈ P, ∑ n₂ ∈ P, C n₁ n₂) -
          (∑ n₁ ∈ P, U n₁)*(∑ n₂ ∈ P, V n₂)/h) := by
      simp only [← mul_sum, sum_sub_distrib, ← sum_div, ← sum_mul]
    _ = _ := by
      unfold C U V h
      rw [compatible_beta_sum_eq_residue_products P β (r := r) hq]
      exact congrArg (fun z : ℝ => L*z) (beta_covariance_identity P β (r := r) hq)
end H1LowTail
end
end
/- H1CFourierSquare -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
def smoothShortCovariance (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ d₁ ∈ reducedModuli D a, ∑ d₂ ∈ reducedModuli D a,
    c d₁*c d₂*((M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ))*betaCovariance P β d₁ d₂)
theorem smoothWMain_sub_smoothUMain_eq_covariance (M : ℝ) (P D : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    smoothWMain M P D β c a - smoothUMain M P D β c a =
      smoothShortCovariance M P D β c a := by
  rw [smoothWMain_eq_compatible_sum]
  unfold smoothUMain smoothShortCovariance
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro d₁ hd₁
  apply sum_congr rfl
  intro d₂ hd₂
  have h₁ := hD d₁ (mem_filter.mp hd₁).1
  have h₂ := hD d₂ (mem_filter.mp hd₂).1
  rw [← weightedZeroMode_eq_covariance P β M h₁, mul_sum]
  simp only [mul_sum]
  let A := c d₁*c d₂
  let B := M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ)
  let φ := ((d₁.gcd d₂).totient : ℝ)
  have hPrincipal : uModulusCoefficient P β c d₁ d₂ *
        ((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ)) =
      A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) := calc
    _ = A*coprimeMass P β d₁*coprimeMass P β d₂*
        (((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ))/
          ((d₁.totient : ℝ)*(d₂.totient : ℝ))) := by
      unfold A uModulusCoefficient
      ring
    _ = _ := by
      rw [coprime_zero_density h₁ h₂ M]
      unfold B φ principalZeroMode
      ring
  have hMass : A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) =
      ∑ n₁ ∈ P, ∑ n₂ ∈ P, A*B*
        ((if n₁.Coprime d₁ then β n₁ else 0)*(if n₂.Coprime d₂ then β n₂ else 0)/φ) := by
    unfold coprimeMass
    rw [sum_mul_sum]
    simp only [sum_div, mul_sum]
  rw [hPrincipal, hMass]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  rw [unitCenteredZeroMode_expand]
  unfold A B φ
  split_ifs <;> ring
def lowTailSmoothSquare (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
    (progressionRow P D β c a m - principalRow P D β c a m)^2
theorem lowTailSmoothSquare_eq_fourier_covariance {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    let T := dyadicCutoffNatSupport M
    let w := fun m : ℕ => scaledDyadicCutoff M m
    let U₀ := smoothUMain M P D β c a
    lowTailSmoothSquare M P D β c a =
      smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a +
        (dispersionU T P D w β c a - U₀) - 2*(dispersionV T P D w β c a - U₀) := by
  dsimp only
  rw [lowTailSmoothSquare, dispersion_identity,
    dispersionW_eq_smoothWMain_add_nonzeroMode hM P D β c a (fun d hd => (hD d hd).ne'),
    ← smoothWMain_sub_smoothUMain_eq_covariance M P D β c a hD]
  ring
theorem lowTailSignedError_sq_le_commonSmoothSquare (M : ℝ)
    (V T P U : Finset ℕ) (ρ α β f : ℕ → ℝ) (a : ℤ)
    (hT : T ⊆ dyadicCutoffNatSupport M)
    (hW : ∀ m ∈ dyadicCutoffNatSupport M, 0 ≤ scaledDyadicCutoff M m)
    (hmajor : ∀ m ∈ T, 1 ≤ scaledDyadicCutoff M m) :
    (∑ s ∈ V, ρ s * signedError T P (U.image (s*·)) α β (fun d => f (d/s)) a)^2 ≤
      ((∑ s ∈ V, (ρ s)^2)*(∑ m ∈ T, (α m)^2))*
        ∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a := by
  apply (sum_mul_sq_le_sq_mul_sq V ρ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  have h := signedError_sq_le_smoothed_dispersion T (dyadicCutoffNatSupport M)
    P (U.image (s*·)) α β (fun d => f (d/s)) (fun m => scaledDyadicCutoff M m) a hT hW hmajor
  rw [← dispersion_identity] at h
  simpa only [lowTailSmoothSquare] using h
private theorem reducedModuli_common_eq_image (U : Finset ℕ) (s : ℕ) (a : ℤ)
    (h : ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    reducedModuli (U.image (s*·)) a = U.image (s*·) := by
  apply filter_eq_self.mpr
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  exact h j hj
theorem lowTailSmoothWNonzero_common_eq_physical (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothWNonzeroMode M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      (bfiCellSum P U V fun s i j n₁ n₂ =>
        if WCompatible (s*i) (s*j) n₁ n₂ then
          (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
            ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
        else 0).re := by
  simp only [bfiCellSum, Complex.re_sum]
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothWNonzeroMode, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases h : WCompatible (s*i) (s*j) n₁ n₂
  · simp only [if_pos h, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    <;> ring
  · simp only [if_neg h, Complex.zero_re]
theorem lowTailSmoothCovariance_common_eq_zero (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s) (hU : ∀ j ∈ U, 0 < j)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothShortCovariance M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      ∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
        ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂ := by
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothShortCovariance, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [weightedZeroMode_eq_covariance P β M (r := s*j) (Nat.mul_pos (hV s hs) (hU i hi))]
theorem lowTailCommonSmoothSquare_le_fourier_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ (P U V : Finset ℕ) (β f : ℕ → ℝ) (a : ℤ),
      (∀ s ∈ V, 0 < s) → (∀ j ∈ U, 0 < j) →
      (∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) →
      (∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a) ≤
        (bfiCellSum P U V fun s i j n₁ n₂ =>
          if WCompatible (s*i) (s*j) n₁ n₂ then
            (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
              ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
          else 0).re +
        (∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
          ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂) +
        C*(∑ s ∈ V, (smoothUErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a +
          2*smoothVErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a)) := by
  obtain ⟨CU,hCU,hUE⟩ := dispersionU_smooth_uniform_error
  obtain ⟨CV,hCV,hVE⟩ := dispersionV_smooth_uniform_error
  refine ⟨CU+CV, add_pos hCU hCV, ?_⟩
  intro M hM P U V β f a hV hU ha
  rw [← lowTailSmoothWNonzero_common_eq_physical M P U V β f a hV ha,
    ← lowTailSmoothCovariance_common_eq_zero M P U V β f a hV hU ha,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  let D := U.image (s*·)
  let c : ℕ → ℝ := fun d => f (d/s)
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact Nat.mul_pos (hV s hs) (hU j hj)
  let T := dyadicCutoffNatSupport M
  let w : ℕ → ℝ := fun m => scaledDyadicCutoff M m
  let u := dispersionU T P D w β c a - smoothUMain M P D β c a
  let v := dispersionV T P D w β c a - smoothUMain M P D β c a
  let eu := smoothUErrorEnvelope P D β c a
  let ev := smoothVErrorEnvelope P D β c a
  have hu : u ≤ CU*eu := (le_abs_self _).trans
    (hUE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hv : -v ≤ CV*ev := (neg_le_abs _).trans
    (hVE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hu' : CU*eu ≤ (CU+CV)*eu := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le)
    (smoothUErrorEnvelope_nonneg P D β c a)
  have hv' : CV*ev ≤ (CU+CV)*ev := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le)
    (smoothVErrorEnvelope_nonneg P D β c a)
  change lowTailSmoothSquare M P D β c a ≤
    smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a + (CU+CV)*(eu+2*ev)
  rw [lowTailSmoothSquare_eq_fourier_covariance hM P D β c a hD]
  change _ + _ + u - 2*v ≤ _ + _ + (CU+CV)*(eu+2*ev)
  rw [show (CU+CV)*(eu+2*ev) = (CU+CV)*eu+2*((CU+CV)*ev) by ring]
  linarith only [hu, hv, hu', hv']
end H1LowTail
end
end
/- H1CFourierSigned -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
def lowTailPoissonBoxKernel (M : ℝ) (β f : ℕ → ℝ) : BoxKernel :=
  fun q i j n₁ n₂ =>
    if WCompatible (q*i) (q*j) n₁ n₂ then
      (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
        ∑' h : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n₁ n₂ h
    else 0
end H1LowTail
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
/- H1BTypeIIFullLevelResidual -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem real_card_le_of_pos_le (S : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ b) : (S.card : ℝ) ≤ b := by
  have hSub : S ⊆ Icc 1 ⌊b⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have hc : (S.card : ℝ) ≤ (⌊b⌋₊ : ℕ) := by
    exact_mod_cast (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
  exact hc.trans (Nat.floor_le hb)
end H1LowTail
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
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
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
/- H1BTypeIIOrderedBox -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBBoxFactor (P : ℕ) (F : ArithmeticFunction ℝ) (B : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ B ∧ n.Coprime P then F n else 0, by
    split_ifs <;> simp⟩
def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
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
/- H1CZeroCrude -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem residueFiber_card_le (N q b : ℕ) :
    ((Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b).card ≤ N/q+1 := by
  let F := (Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b
  have hm : Set.MapsTo (fun n : ℕ => n/q) (F : Set ℕ) (range (N/q+1) : Set ℕ) := by
    intro n hn
    have hn' : n ∈ F := hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn').1).2))
  have hi : (F : Set ℕ).InjOn (fun n : ℕ => n/q) := by
    intro n hn m hm heq
    change n/q = m/q at heq
    have hn' : n ∈ F := hn
    have hm' : m ∈ F := hm
    have hmod : n % q = m % q :=
      (mem_filter.mp hn').2.2.trans (mem_filter.mp hm').2.2.symm
    calc
      n = n % q + q*(n/q) := (Nat.mod_add_div n q).symm
      _ = m % q + q*(m/q) := by rw [hmod,heq]
      _ = m := Nat.mod_add_div m q
  simpa only [card_range] using card_le_card_of_injOn (fun n : ℕ => n/q) hm hi
theorem shortVariance_nonneg (N q : ℕ) (β : ℕ → ℝ) :
    0 ≤ betaCovariance (Icc 1 N) β q q := by
  unfold betaCovariance
  exact sum_nonneg (fun b _ => mul_self_nonneg _)
theorem shortVariance_le_pointwise (N q : ℕ) (hq : 0 < q) (β : ℕ → ℝ) :
    betaCovariance (Icc 1 N) β q q ≤
      (((N/q:ℕ):ℝ)+1) * coprimeMass (Icc 1 N) (fun n => (β n)^2) q := by
  have hme :=
    beta_covariance_identity (Icc 1 N) β (q := q) (r := q) hq
  simp only [Nat.gcd_self, ← pow_two] at hme
  rw [← hme]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues q, (betaResidueMass (Icc 1 N) β q q b)^2 :=
      sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ ∑ b ∈ betaReducedResidues q,
        (((N/q:ℕ):ℝ)+1) * betaResidueMass (Icc 1 N) (fun n => (β n)^2) q q b := by
      apply sum_le_sum
      intro b _
      let F := (Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b
      have hF : (F.card : ℝ) ≤ ((N/q:ℕ):ℝ)+1 := by
        exact_mod_cast residueFiber_card_le N q b
      have hcs : (∑ n ∈ F, β n)^2 ≤ (F.card : ℝ) * ∑ n ∈ F, (β n)^2 := by
        simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
          (sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) β)
      simp only [betaResidueMass, ← sum_filter]
      exact hcs.trans (mul_le_mul_of_nonneg_right hF (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by
      rw [← mul_sum, sum_betaResidueMass _ _ hq (dvd_refl q)]
theorem shortVariance_le_pointwise_uniform (N q : ℕ) (hq : 0 < q) (β : ℕ → ℝ) {B : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B) :
    betaCovariance (Icc 1 N) β q q ≤ (((N/q:ℕ):ℝ)+1) * (N:ℝ)*B^2 := by
  calc
    _ ≤ (((N/q:ℕ):ℝ)+1) * coprimeMass (Icc 1 N) (fun n => (β n)^2) q :=
      shortVariance_le_pointwise N q hq β
    _ ≤ (((N/q:ℕ):ℝ)+1) * ((N:ℝ)*B^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold coprimeMass
      calc
        _ ≤ ∑ n ∈ Icc 1 N, B^2 := by
          apply sum_le_sum
          intro n hn
          split_ifs
          · change (β n)^2 ≤ B^2
            rw [← sq_abs (β n)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hβ n hn) 2
          · exact sq_nonneg _
        _ = _ := by simp
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroMask -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem primeFactorCount_le_log2 {j Q : ℕ} (hj : 0 < j) (hjQ : j ≤ Q) :
    j.primeFactors.card ≤ Q.log2 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    2^j.primeFactors.card = ∏ p ∈ j.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ j.primeFactors, p :=
      prod_le_prod' (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
    _ ≤ Q := hjQ
def removedShortCoefficient (β : ℕ → ℝ) (j n : ℕ) : ℝ :=
  if n.Coprime j then 0 else β n
theorem shortResidueMass_sub_mask_eq (P : Finset ℕ) (β : ℕ → ℝ) (S j b : ℕ) :
    betaResidueMass P β S S b - betaResidueMass P β (S*j) S b =
      betaResidueMass P (removedShortCoefficient β j) S S b := by
  unfold betaResidueMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [removedShortCoefficient,Nat.coprime_mul_iff_right]
  simp only [Nat.Coprime]
  by_cases h1 : n.gcd S = 1 <;> by_cases h2 : n.gcd j = 1 <;> by_cases h3 : Nat.ModEq S n b <;>
    simp [h1,h2,h3]
private theorem roughMasked_card_le (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0) (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    (P.filter fun n => ¬ n.Coprime j).card ≤ j.primeFactors.card * (N/Z) := by
  let J := j.primeFactors.filter (fun p => Z ≤ p)
  let multiples := fun p : ℕ => (range (N+1)).filter (fun n => n ≠ 0 ∧ p ∣ n)
  have hsub : P.filter (fun n => ¬ n.Coprime j) ⊆ J.biUnion multiples := by
    intro n hn
    obtain ⟨hnP,hnj⟩ := mem_filter.mp hn
    have hnN := mem_Icc.mp (hP hnP)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd j ≠ 1 from hnj)
    have hpn := hpd.trans (Nat.gcd_dvd_left n j)
    have hpj := hpd.trans (Nat.gcd_dvd_right n j)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpj,hj⟩,
      hrough n hnP p hp hpn⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnN.2),
        Nat.ne_of_gt hnN.1,hpn⟩⟩
  calc
    _ ≤ (J.biUnion multiples).card := card_le_card hsub
    _ ≤ J.card*(N/Z) := by
      apply card_biUnion_le_card_mul
      intro p hp
      rw [show (multiples p).card = N/p from Nat.card_multiples' N p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 hZ
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
theorem roughShortCoprimeMask_l1 (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0)
    (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (β : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ P, |β n| ≤ B) :
    (∑ n ∈ P, if n.Coprime j then 0 else |β n|) ≤
      B * (j.primeFactors.card : ℝ) * ((N/Z:ℕ):ℝ) := by
  have hf :
      (∑ n ∈ P, if n.Coprime j then 0 else |β n|) =
        ∑ n ∈ P.filter (fun n => ¬ n.Coprime j), |β n| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime j <;> simp [h]
  rw [hf]
  calc
    _ ≤ ∑ n ∈ P.filter (fun n => ¬ n.Coprime j), B :=
      sum_le_sum (fun n hn => hβ n (mem_filter.mp hn).1)
    _ = ((P.filter (fun n => ¬ n.Coprime j)).card : ℝ)*B := by simp
    _ ≤ ((j.primeFactors.card : ℝ)*((N/Z:ℕ):ℝ))*B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast roughMasked_card_le N Z j hZ hj P hP hrough
    _ = _ := by ring
theorem roughShortCharacterMask_loss (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0) (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (β : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ P, |β n| ≤ B)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ P, (β n:ℂ)*χ (n : ZMod q)) -
      ∑ n ∈ P.filter (fun n => n.Coprime j), (β n:ℂ)*χ (n : ZMod q)‖ ≤
      B * (j.primeFactors.card : ℝ) * ((N/Z:ℕ):ℝ) := by
  rw [sum_filter, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (roughShortCoprimeMask_l1 N Z j hZ hj P hP hrough β hB hβ)
  intro n _
  by_cases hnj : n.Coprime j
  · simp only [if_pos hnj, sub_self,norm_zero,le_rfl]
  · simp only [if_neg hnj,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod q)) (abs_nonneg (β n))
end H1LowTail
end
end
/- H1CZeroMaskedCovariance -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem centeredShortMask_eq (P : Finset ℕ) (β : ℕ → ℝ)
    {S : ℕ} (hS : 0 < S) (j b : ℕ) :
    betaResidueMass P β (S*j) S b - coprimeMass P β (S*j)/(S.totient:ℝ) =
      (betaResidueMass P β S S b - coprimeMass P β S/(S.totient:ℝ)) -
        (betaResidueMass P (removedShortCoefficient β j) S S b -
          coprimeMass P (removedShortCoefficient β j) S/(S.totient:ℝ)) := by
  have ht : coprimeMass P β S - coprimeMass P β (S*j) =
      coprimeMass P (removedShortCoefficient β j) S := by
    rw [← sum_betaResidueMass P β hS (dvd_refl S),
      ← sum_betaResidueMass P β hS (dvd_mul_right S j),
      ← sum_betaResidueMass P (removedShortCoefficient β j) hS (dvd_refl S),
      ← sum_sub_distrib]
    exact sum_congr rfl (fun u _ => shortResidueMass_sub_mask_eq P β S j u)
  rw [← shortResidueMass_sub_mask_eq P β S j b, ← ht]
  ring
theorem shortCovariance_le_commonVariance (P : Finset ℕ) (β : ℕ → ℝ)
    {S j₁ j₂ : ℕ} (hS : 0 < S) (hj : j₁.Coprime j₂) :
    |betaCovariance P β (S*j₁) (S*j₂)| ≤ 2*betaCovariance P β S S +
      betaCovariance P (removedShortCoefficient β j₁) S S +
      betaCovariance P (removedShortCoefficient β j₂) S S := by
  let X (b : ℕ) := betaResidueMass P β S S b - coprimeMass P β S/(S.totient:ℝ)
  let E (j b : ℕ) := betaResidueMass P (removedShortCoefficient β j) S S b -
    coprimeMass P (removedShortCoefficient β j) S/(S.totient:ℝ)
  have hG : (S*j₁).gcd (S*j₂) = S := by rw [Nat.gcd_mul_left,hj.gcd_eq_one,mul_one]
  have hC : betaCovariance P β (S*j₁) (S*j₂) =
      ∑ b ∈ betaReducedResidues S, (X b - E j₁ b)*(X b - E j₂ b) := by
    simp only [betaCovariance,hG,X,E,centeredShortMask_eq P β hS j₁,centeredShortMask_eq P β hS j₂]
  rw [hC]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues S, |(X b - E j₁ b)*(X b - E j₂ b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ betaReducedResidues S, (2*(X b)^2 + (E j₁ b)^2 + (E j₂ b)^2) :=
      sum_le_sum (fun b _ => abs_centered_product_le (X b) (E j₁ b) (E j₂ b))
    _ = _ := by
      simp only [X,E,betaCovariance,Nat.gcd_self,pow_two,sum_add_distrib,mul_sum]
private theorem shortRemovedVariance_le (N Z j S : ℕ) (β : ℕ → ℝ)
    (hZ : 0 < Z) (hj : j ≠ 0) (hS : 0 < S) {B : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    betaCovariance (Icc 1 N) (removedShortCoefficient β j) S S ≤
      (((N/S:ℕ):ℝ)+1)*(B^2*(j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ)) := by
  let I := Icc 1 N
  let P := I.filter (fun n => β n ≠ 0)
  let f : ℕ → ℝ := fun n => if n.Coprime j then 0 else |(β n)^2|
  have hP : P ⊆ I := filter_subset _ _
  have he : (∑ n ∈ P, f n) = ∑ n ∈ I, f n := by
    apply sum_subset hP
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm : coprimeMass I (fun n => (removedShortCoefficient β j n)^2) S ≤
      ∑ n ∈ I, f n := by
    unfold coprimeMass
    apply sum_le_sum
    intro n _
    simp only [removedShortCoefficient,f,Nat.Coprime]
    by_cases h1 : n.gcd S = 1 <;> by_cases h2 : n.gcd j = 1 <;>
      simp [h1,h2,sq_nonneg]
  have hf := roughShortCoprimeMask_l1 N Z j hZ hj P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    (fun n => (β n)^2) (sq_nonneg B)
    (fun n hn => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (β n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ n (hP hn)) 2)
  change (∑ n ∈ P, f n) ≤ _ at hf
  rw [he] at hf
  exact (shortVariance_le_pointwise N S hS (removedShortCoefficient β j)).trans
    (mul_le_mul_of_nonneg_left (hm.trans hf) (by positivity))
theorem roughShortCovariance_le_commonVariance (N Z S j₁ j₂ : ℕ) (β : ℕ → ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
    (hj : j₁.Coprime j₂) {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    |betaCovariance (Icc 1 N) β (S*j₁) (S*j₂)| ≤
      2*betaCovariance (Icc 1 N) β S S +
      (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ)) := by
  refine (shortCovariance_le_commonVariance (Icc 1 N) β hS hj).trans ?_
  have hh1 := shortRemovedVariance_le N Z j₁ S β hZ h₁ hS hβ hrough
  have hh2 := shortRemovedVariance_le N Z j₂ S β hZ h₂ hS hβ hrough
  calc
    _ ≤ 2*betaCovariance (Icc 1 N) β S S + _ + _ :=
      add_le_add (add_le_add le_rfl hh1) hh2
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroCenteredSum -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_le (N Z S j₁ j₂ : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (h₁ : 0 < j₁) (h₂ : 0 < j₂)
    (hj : j₁.Coprime j₂) {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    |∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
      β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂| ≤
      |M*dyadicCutoffMass/((S*j₁).lcm (S*j₂):ℝ)| *
        (2*betaCovariance (Icc 1 N) β S S +
          (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ))) := by
  rw [weightedZeroMode_eq_covariance (Icc 1 N) β M (Nat.mul_pos hS h₁),abs_mul]
  exact mul_le_mul_of_nonneg_left
    (roughShortCovariance_le_commonVariance N Z S j₁ j₂ β hZ hS h₁.ne' h₂.ne' hj hβ hrough)
    (abs_nonneg _)
end H1LowTail
end
end
/- H1CZeroModuliAverage -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_moduli_le (N Z S Q : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (J₁ J₂ : Finset ℕ)
    (hJ₁ : J₁ ⊆ Icc 1 Q) (hJ₂ : J₂ ⊆ Icc 1 Q)
    (weight₁ weight₂ : ℕ → ℝ) (hweight₁ : ∀ j ∈ J₁, |weight₁ j| ≤ 1) (hweight₂ : ∀ j ∈ J₂, |weight₂ j| ≤ 1)
    {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    (∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂.filter (fun j => j₁.Coprime j),
      |weight₁ j₁*weight₂ j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂)|) ≤
      (1+Real.log Q)^2 * (|M*dyadicCutoffMass|/(S:ℝ) *
        (2*betaCovariance (Icc 1 N) β S S +
          (((N/S:ℕ):ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))) := by
  classical
  let V := betaCovariance (Icc 1 N) β S S
  let L := |M*dyadicCutoffMass|
  let E (x : ℝ) := (((N/S:ℕ):ℝ)+1)*(B^2*x*((N/Z:ℕ):ℝ))
  let D := L/(S:ℝ)*(2*V+E (2*(Nat.log2 Q:ℝ)))
  let row (j₁ j₂ : ℕ) := ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
    β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂
  have hV : 0 ≤ V := shortVariance_nonneg N S β
  have hD : 0 ≤ D := by positivity
  have hE {x y : ℝ} (h : x ≤ y) : E x ≤ E y := by
    unfold E
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg B))
        (Nat.cast_nonneg _)) (by positivity)
  have hrow (j₁ j₂ : ℕ) (h₁ : j₁ ∈ J₁) (h₂ : j₂ ∈ J₂.filter (fun j => j₁.Coprime j)) :
      |weight₁ j₁*weight₂ j₂*row j₁ j₂| ≤ ((1/(j₁:ℝ))*(1/(j₂:ℝ)))*D := by
    obtain ⟨h₂J,hcop⟩ := mem_filter.mp h₂
    have ha := mem_Icc.mp (hJ₁ h₁)
    have hb := mem_Icc.mp (hJ₂ h₂J)
    have hsumcard : (j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ) ≤
        2*(Nat.log2 Q:ℝ) := by
      have h₁c : (j₁.primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
        exact_mod_cast primeFactorCount_le_log2 ha.1 ha.2
      have h₂c : (j₂.primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
        exact_mod_cast primeFactorCount_le_log2 hb.1 hb.2
      linarith
    have hlcm : (S*j₁).lcm (S*j₂) = S*(j₁*j₂) := by
      apply Nat.eq_of_mul_eq_mul_left hS
      calc
        _ = (S*j₁)*(S*j₂) := by
          simpa only [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] using
            Nat.gcd_mul_lcm (S*j₁) (S*j₂)
        _ = _ := by ac_rfl
    have hcov := weightedRoughZeroMode_le N Z S j₁ j₂ β M hZ hS ha.1 hb.1 hcop hβ hrough
    change |row j₁ j₂| ≤ |M*dyadicCutoffMass/((S*j₁).lcm (S*j₂):ℝ)| *
      (2*V+E ((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))) at hcov
    have habs : |((S*(j₁*j₂):ℕ):ℝ)| = ((S*(j₁*j₂):ℕ):ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hlcm, abs_div, habs] at hcov
    calc
      _ = |weight₁ j₁| * |weight₂ j₂| * |row j₁ j₂| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |row j₁ j₂| := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using
          mul_le_mul (hweight₁ j₁ h₁) (hweight₂ j₂ h₂J) (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _ = |row j₁ j₂| := one_mul _
      _ ≤ (L/((S*(j₁*j₂):ℕ):ℝ))*(2*V+E (2*(Nat.log2 Q:ℝ))) :=
        hcov.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE hsumcard)) (by positivity))
      _ = _ := by
        simp only [D, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
        ring
  let F (j : ℕ) := 1/(j:ℝ)
  let I := Icc 1 Q
  have hF (j : ℕ) : 0 ≤ F j := by positivity
  calc
    _ ≤ ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂.filter (fun j => j₁.Coprime j), (F j₁*F j₂)*D :=
      sum_le_sum (fun j₁ hj₁ => sum_le_sum (fun j₂ hj₂ => hrow j₁ j₂ hj₁ hj₂))
    _ ≤ ∑ j₁ ∈ J₁, ∑ j₂ ∈ I, (F j₁*F j₂)*D := by
      apply sum_le_sum
      intro j₁ _
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hJ₂)
        (fun j₂ _ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD)
    _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, (F j₁*F j₂)*D :=
      sum_le_sum_of_subset_of_nonneg hJ₁ (fun j₁ _ _ =>
        sum_nonneg (fun j₂ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD))
    _ = (∑ j ∈ I, F j)^2*D := by
      calc
        _ = ∑ j₁ ∈ I, (F j₁ * (∑ j ∈ I, F j)) * D := by
          refine sum_congr rfl ?_
          intro j _
          rw [← sum_mul, ← mul_sum]
        _ = ((∑ j₁ ∈ I, F j₁) * (∑ j ∈ I, F j)) * D := by
          rw [← sum_mul, ← sum_mul]
        _ = _ := by rw [pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun j _ => hF j)) (common_harmonic_sum_le Q) 2) hD
end H1LowTail
end
end
/- H1CZeroGCDAverage -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem shortVariance_commonBlockAverage_le (β : ℕ → ℝ) (N R Q G : ℕ)
    (hR : 1 ≤ R) (hG : 1 ≤ G) {B U : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hU : (∑ q ∈ Icc 1 (2*R*G), betaCovariance (Icc 1 N) β q q) ≤ U) :
    (∑ g ∈ Icc 1 Q, (1/(g:ℝ)) *
      ∑ s ∈ Icc R (2*R), betaCovariance (Icc 1 N) β (s*g) (s*g)) ≤
      (1+Real.log G)*U + (1+Real.log Q) *
        ((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2)) := by
  classical
  let F (q : ℕ) := betaCovariance (Icc 1 N) β q q
  let S := Icc R (2*R)
  let I := Icc 1 Q
  let D := ((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2
  have hF (q : ℕ) : 0 ≤ F q := shortVariance_nonneg N q β
  have hU0 : 0 ≤ U := (sum_nonneg (fun q _ => hF q)).trans hU
  have hD : 0 ≤ D := by positivity
  have hsmall (g : ℕ) (hg : 0 < g) (hgG : g ≤ G) : (∑ s ∈ S, F (s*g)) ≤ U := by
    have hinj : Set.InjOn (fun s : ℕ => s*g) (S : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hg h
    have hsub : S.image (fun s => s*g) ⊆ Icc 1 (2*R*G) := by
      intro q hq
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
      have hS := mem_Icc.mp hs
      exact mem_Icc.mpr ⟨Nat.mul_pos (hR.trans hS.1) hg,Nat.mul_le_mul hS.2 hgG⟩
    have hi : (∑ s ∈ S, F (s*g)) = ∑ q ∈ S.image (fun s => s*g), F q := by
      rw [sum_image hinj]
    exact hi.le.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hF q)).trans hU)
  have hcard : (S.card:ℝ) ≤ 2*(R:ℝ) := by
    have hn : S.card ≤ 2*R := by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hn
  have hRr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
  have hGr : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G from hG)
  have hbig (g : ℕ) (hgG : G ≤ g) : (∑ s ∈ S, F (s*g)) ≤ (2*(R:ℝ))*D := by
    calc
      _ ≤ ∑ _s ∈ S, D := by
        apply sum_le_sum
        intro s hs
        have hsPos : 0 < s := hR.trans (mem_Icc.mp hs).1
        have hgPos : 0 < g := hG.trans hgG
        have hprod : (R:ℝ)*G ≤ ((s*g:ℕ):ℝ) := by
          exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hs).1 hgG
        have hdiv : ((N/(s*g):ℕ):ℝ) ≤ (N:ℝ)/((R:ℝ)*G) := by
          refine Nat.cast_div_le.trans ?_
          simpa only [Nat.cast_mul] using
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hRr hGr) hprod
        refine (shortVariance_le_pointwise_uniform N (s*g) (Nat.mul_pos hsPos hgPos) β hβ).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (Nat.cast_nonneg N)) (sq_nonneg B)
      _ = (S.card:ℝ)*D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hD
  let W (g : ℕ) := (1/(g:ℝ))*∑ s ∈ S, F (s*g)
  have hsplit : (∑ g ∈ I, W g) =
      (∑ g ∈ I.filter (fun g => g≤G), W g) +
        ∑ g ∈ I.filter (fun g => ¬g≤G), W g := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : g≤G <;> simp [hg]
  have hfirst : (∑ g ∈ I.filter (fun g => g≤G), W g) ≤ (1+Real.log G)*U := by
    have hsub : I.filter (fun g => g≤G) ⊆ Icc 1 G := by
      intro g hg
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩
    calc
      _ ≤ ∑ g ∈ I.filter (fun g => g≤G), (1/(g:ℝ))*U := by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hsmall g (mem_Icc.mp (hsub hg)).1 (mem_filter.mp hg).2)
          (by positivity)
      _ ≤ ∑ g ∈ Icc 1 G, (1/(g:ℝ))*U :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) hU0)
      _ = (∑ g ∈ Icc 1 G, 1/(g:ℝ))*U := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (common_harmonic_sum_le G) hU0
  have hsecond : (∑ g ∈ I.filter (fun g => ¬g≤G), W g) ≤ (1+Real.log Q)*((2*(R:ℝ))*D) := by
    have hD' : 0 ≤ (2*(R:ℝ))*D := by positivity
    calc
      _ ≤ ∑ g ∈ I.filter (fun g => ¬g≤G), (1/(g:ℝ))*((2*(R:ℝ))*D) := by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hbig g (le_of_lt (lt_of_not_ge (mem_filter.mp hg).2)))
          (by positivity)
      _ ≤ ∑ g ∈ I, (1/(g:ℝ))*((2*(R:ℝ))*D) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hD')
      _ = (∑ g ∈ I, 1/(g:ℝ))*((2*(R:ℝ))*D) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (common_harmonic_sum_le Q) hD'
  change (∑ g ∈ I, W g) ≤ _
  rw [hsplit]
  exact add_le_add hfirst hsecond
end H1LowTail
end
end
/- H1CZeroParseval -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
open TwinH2.Linnik
def shortCharacterSum (P : Finset ℕ) (β : ℕ → ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ P, (β n : ℂ) * χ (n : ZMod q)
theorem shortCharacterSum_principal (P : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) :
    shortCharacterSum P β q 1 = (coprimeMass P β q : ℂ) := by
  unfold shortCharacterSum coprimeMass
  push_cast
  apply sum_congr rfl
  intro n _
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp
theorem shortCharacterSum_parseval (P : Finset ℕ) (β : ℕ → ℝ) {q : ℕ} [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖shortCharacterSum P β q χ‖^2) =
      (q.totient : ℝ) * ∑ b ∈ betaReducedResidues q, (betaResidueMass P β q q b)^2 := by
  have hC :
      (∑ χ : DirichletCharacter ℂ q,
        star (shortCharacterSum P β q χ) * shortCharacterSum P β q χ) =
      (q.totient : ℂ) * ∑ b ∈ betaReducedResidues q, (betaResidueMass P β q q b : ℂ)^2 := by
    calc
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ P, (β n₁ : ℂ) * (β n₂ : ℂ) *
          ∑ χ : DirichletCharacter ℂ q, star (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q) := by
        simp only [shortCharacterSum, star_sum, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n₁ _
        rw [sum_comm]
        apply sum_congr rfl
        intro n₂ _
        rw [mul_sum]
        apply sum_congr rfl
        intro χ _
        simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
        ring
      _ = (q.totient : ℂ) * ∑ n₁ ∈ P, ∑ n₂ ∈ P,
          if WCompatible q q n₁ n₂ then (β n₁ : ℂ) * (β n₂ : ℂ) else 0 := by
        simp_rw [nat_character_pair_orthogonality, mul_sum]
        apply sum_congr rfl
        intro n₁ _
        apply sum_congr rfl
        intro n₂ _
        split_ifs <;> ring
      _ = _ := by
        congr 1
        have hr := compatible_beta_sum_eq_residue_products P β (q := q) (r := q) (NeZero.pos q)
        have hrC := congrArg Complex.ofReal hr
        push_cast at hrC
        simpa only [Nat.gcd_self, pow_two, apply_ite, Complex.ofReal_zero,
          Complex.ofReal_mul] using hrC
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using hC
theorem shortVariance_eq_nonprincipal (P : Finset ℕ) (β : ℕ → ℝ)
    {q : ℕ} [NeZero q] :
    betaCovariance P β q q = (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖shortCharacterSum P β q χ‖^2) / (q.totient : ℝ) := by
  have h₁ : ‖shortCharacterSum P β q 1‖^2 = (coprimeMass P β q)^2 := by
    rw [shortCharacterSum_principal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs := sum_erase_add (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ‖shortCharacterSum P β q χ‖^2) (mem_univ (1 : DirichletCharacter ℂ q))
  rw [h₁, shortCharacterSum_parseval] at hs
  have hid := beta_covariance_identity P β (q := q) (r := q) (NeZero.pos q)
  simp only [Nat.gcd_self, ← pow_two] at hid
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← hid]
  apply (eq_div_iff hφ).mpr
  field_simp
  simpa only [mul_comm] using (eq_sub_of_add_eq hs).symm
end H1LowTail
end
end
/- H1CZeroHigh -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.CommonModulusLS
namespace H1LowTail
private theorem bounded_divisor_sum_reindex {A : Type*} [AddCommMonoid A]
    (Q : ℕ) (F : ℕ → ℕ → A) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, F (q/d) d) =
      ∑ k ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/k), F k d := by
  let I := Icc 1 Q
  let pairs := I ×ˢ I
  have hanti (q : ℕ) (hq : q ∈ I) : q.divisorsAntidiagonal =
      pairs.filter (fun e : ℕ × ℕ => e.1 * e.2 = q) := by
    ext ⟨k,d⟩
    have hq' : 1 ≤ q ∧ q ≤ Q := mem_Icc.mp hq
    simp only [pairs, I, Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨h,hq0⟩
      have hk : 0 < k := Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,zero_mul] using h.symm))
      have hd : 0 < d := Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,mul_zero] using h.symm))
      have hkQ : k ≤ Q := (Nat.le_of_dvd hq'.1 ⟨d,h.symm⟩).trans hq'.2
      have hdQ : d ≤ Q := (Nat.le_of_dvd hq'.1 ⟨k,by simpa only [Nat.mul_comm] using h.symm⟩).trans hq'.2
      exact ⟨⟨⟨hk,hkQ⟩,⟨hd,hdQ⟩⟩,h⟩
    · rintro ⟨_,h⟩
      exact ⟨h,Nat.ne_of_gt hq'.1⟩
  have hinner (k : ℕ) (hk : k ∈ I) :
      I.filter (fun d => k*d ∈ I) = Icc 1 (Q/k) := by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    ext d
    simp only [I, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,_,hprod⟩
      exact ⟨hd,(Nat.le_div_iff_mul_le hk0).mpr (by simpa only [Nat.mul_comm] using hprod)⟩
    · rintro ⟨hd,hdQ⟩
      have hprod : k*d ≤ Q := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk0).mp hdQ
      have hdle : d ≤ k*d := by
        have hk1 : 1 ≤ k := hk0
        simpa only [one_mul] using Nat.mul_le_mul_right d hk1
      exact ⟨⟨hd,hdle.trans hprod⟩,Nat.mul_pos hk0 hd,hprod⟩
  change (∑ q ∈ I, ∑ d ∈ q.divisors, F (q/d) d) = ∑ k ∈ I, ∑ d ∈ Icc 1 (Q/k), F k d
  calc
    _ = ∑ q ∈ I, ∑ e ∈ pairs, if e.1 * e.2 = q then F e.1 e.2 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, ← hanti q hq, ← Nat.map_div_left_divisors, sum_map]
      rfl
    _ = ∑ e ∈ pairs, if e.1 * e.2 ∈ I then F e.1 e.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp only [sum_ite_eq]
    _ = _ := by
      rw [show pairs = I ×ˢ I from rfl, sum_product]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, hinner k hk]
theorem shortHighConductor_bound (a : ℕ → ℤ → ℂ) (M : ℤ) (N Q : ℕ)
    (hQ : 1 ≤ Q) {T : ℝ} (hT : 0 < T)
    (ha : ∀ k ∈ Icc 1 Q, ∀ n ∈ Ioc M (M+N), ‖a k n‖ ≤ 1) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors,
      commonHighPrimitiveEnergy T (a (q/d)) M N d / (q.totient : ℝ)) ≤
      (1+Real.log Q)^2 * ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T := by
  let E (k d : ℕ) := commonHighPrimitiveEnergy T (a k) M N d
  let B := ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T
  have hE (k d : ℕ) : 0 ≤ E k d := commonHighPrimitiveEnergy_nonneg T (a k) M N d
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (commonHighCost_nonneg (by norm_num) hQ hT)
  have hbound (k : ℕ) (hk : k ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 (Q/k), E k d/(d.totient:ℝ)) ≤ B := by
    have hk' := mem_Icc.mp hk
    have hR : 0 < Q/k := Nat.div_pos hk'.2 hk'.1
    have hRQ : Q/k ≤ Q := Nat.div_le_self Q k
    have hlog : ((Nat.log2 (Q/k)+1:ℕ):ℝ) ≤ ((Nat.log2 Q+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add_right (by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) hRQ)) 1
    have hcost : commonHighCost 1 (Q/k) N T ≤ commonHighCost 1 Q N T := by
      unfold commonHighCost
      have hL := commonLogCost_mono (u := 1) (U := 1) (v := Q/k) (V := Q)
        (by norm_num) hR le_rfl hRQ
      have hL0 := commonLogCost_nonneg (u := 1) (R := Q/k) (by norm_num) hR
      gcongr
    calc
      _ ≤ ((Nat.log2 (Q/k)+1:ℕ):ℝ) * commonHighCost 1 (Q/k) N T := by
        simpa only [one_mul, E] using
          common_primitive_high_conductor_bound (u := 1) (by norm_num) hR T hT (a k) M N (ha k hk)
      _ ≤ B := mul_le_mul hlog hcost (commonHighCost_nonneg (by norm_num) hR hT) (Nat.cast_nonneg _)
  change (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, E (q/d) d/(q.totient:ℝ)) ≤ _
  calc
    _ = ∑ k ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/k), E k d/((d*k).totient:ℝ) := by
      rw [← bounded_divisor_sum_reindex Q (fun k d => E k d/((d*k).totient:ℝ))]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ ≤ ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ))*B := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ d ∈ Icc 1 (Q/k), (1/(k.totient:ℝ)) * (E k d/(d.totient:ℝ)) := by
          apply sum_le_sum
          intro d hd
          have hdφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
          have hkφ : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
          have hsuper : (d.totient:ℝ)*k.totient ≤ ((d*k).totient:ℝ) := by
            exact_mod_cast Nat.totient_super_multiplicative d k
          have hφ : 1/((d*k).totient:ℝ) ≤ (1/(d.totient:ℝ))*(1/(k.totient:ℝ)) := by
            calc
              _ ≤ 1/((d.totient:ℝ)*(k.totient:ℝ)) :=
                one_div_le_one_div_of_le (mul_pos hdφ hkφ) hsuper
              _ = _ := by ring
          calc
            _ = E k d * (1/((d*k).totient:ℝ)) := by ring
            _ ≤ E k d * ((1/(d.totient:ℝ))*(1/(k.totient:ℝ))) :=
              mul_le_mul_of_nonneg_left hφ (hE k d)
            _ = _ := by ring
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
    _ = (∑ k ∈ Icc 1 Q, 1/(k.totient:ℝ))*B := (sum_mul _ _ _).symm
    _ ≤ _ := by
      simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_right (common_inv_totient_sum_le Q hQ) hB
end H1LowTail
end
end
/- H1CZeroVariance -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open TwinH2.CharacterBilinear TwinH2.CommonModulusLS
namespace H1LowTail
theorem shortCharacterSum_Icc (β : ℕ → ℝ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    shortCharacterSum (Icc 1 N) β q χ = positiveCharacterSum (fun n => (β n : ℂ)) N q χ := by
  unfold shortCharacterSum positiveCharacterSum intervalCharacterSum
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := mem_Icc.mp hn
    apply mem_Ioc.mpr
    constructor
    · exact_mod_cast hn'.1
    · simpa only [zero_add] using (Int.ofNat_le.mpr hn'.2)
  · intro n _ m _ h
    exact_mod_cast h
  · intro n hn
    have hn' := mem_Ioc.mp hn
    have hn0 : 0 ≤ n := le_of_lt hn'.1
    refine ⟨n.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hn0⟩
    · have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
      omega
    · exact Int.toNat_le.mpr (by simpa only [zero_add] using hn'.2)
  · intro n _
    simp [positiveIntervalCoefficients]
def shortPrimitiveNonprincipal (a : ℕ → ℂ) (N k d : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖positiveCharacterSum (coprimeMask a k) N d χ‖^2
theorem shortVariance_eq_maskedConductor (β : ℕ → ℝ) (N q : ℕ) [NeZero q] :
    betaCovariance (Icc 1 N) β q q =
      (∑ d ∈ q.divisors, shortPrimitiveNonprincipal (fun n => (β n : ℂ)) N (q/d) d) /
        (q.totient : ℝ) := by
  rw [shortVariance_eq_nonprincipal]
  simp_rw [shortCharacterSum_Icc]
  have he := nonprincipal_bilinear_conductor_eq (fun n => (β n : ℂ)) (fun n => (β n : ℂ))
    N N q (NeZero.pos q)
  have herase : @Finset.erase (DirichletCharacter ℂ q)
      (fun a b => Classical.propDecidable (a = b)) univ 1 =
      (univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
    ext χ
    simp only [mem_erase]
  simp only [bilinearCharacterProduct, ← pow_two, norm_pow, herase] at he
  simpa only [shortPrimitiveNonprincipal] using congrArg (fun z : ℝ => z / (q.totient:ℝ)) he
private theorem short_primitive_small_le (a : ℕ → ℂ) (N q : ℕ) (hq : q ≠ 0)
    {T U : ℝ} (hT : 0 < T)
    (hSW : ∀ d ∈ q.divisors, (d:ℝ) ≤ T → ∀ χ ∈ (primitiveCharacters d).erase 1,
      ‖positiveCharacterSum (coprimeMask a (q/d)) N d χ‖ ≤ U) :
    (∑ d ∈ q.divisors, if (d:ℝ) ≤ T then shortPrimitiveNonprincipal a N (q/d) d else 0) ≤ T^2*U^2 := by
  let E (d : ℕ) := if d ∣ q then shortPrimitiveNonprincipal a N (q/d) d else 0
  have hE (d : ℕ) : 0 ≤ E d := by
    unfold E shortPrimitiveNonprincipal
    split_ifs <;> positivity
  have hpoint (d : ℕ) (hd : 0 < d) (hdT : (d:ℝ) ≤ T) : E d ≤ (d:ℝ)*U^2 := by
    by_cases hdq : d ∈ q.divisors
    · have hc : (((primitiveCharacters d).erase 1).card:ℝ) ≤ d := by
        letI : NeZero d := ⟨hd.ne'⟩
        have hcard := (BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient
          (N:=d)).trans (Nat.totient_le d)
        have herase : @Finset.erase (DirichletCharacter ℂ d)
            (fun x y => Classical.propDecidable (x = y)) (primitiveCharacters d) 1 =
            (primitiveCharacters d).erase 1 := by
          ext χ
          simp only [mem_erase]
        rw [herase]
        exact_mod_cast hcard
      rw [show E d = shortPrimitiveNonprincipal a N (q/d) d from if_pos (Nat.dvd_of_mem_divisors hdq)]
      calc
        _ ≤ ∑ χ ∈ (primitiveCharacters d).erase 1, U^2 :=
          sum_le_sum (fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hSW d hdq hdT χ hχ) 2)
        _ = (((primitiveCharacters d).erase 1).card:ℝ)*U^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg U)
    · have hnot : ¬ d ∣ q := fun hm => hdq (Nat.mem_divisors.mpr ⟨hm,hq⟩)
      simp only [E, if_neg hnot]
      positivity
  have hb := common_low_divisor_sum_le q hT.le (sq_nonneg U) E hE hpoint
  refine le_trans (le_of_eq ?_) hb
  apply sum_congr rfl
  intro d hd
  simp only [commonLowEnergy, E, if_pos (Nat.dvd_of_mem_divisors hd)]
theorem shortVariance_sum_le (β : ℕ → ℝ) (N Q : ℕ) (hQ : 1 ≤ Q)
    (levels : Finset ℕ) (hlevels : levels ⊆ Icc 1 Q)
    (hβ : ∀ n, |β n| ≤ 1) {T U : ℝ} (hT : 0 < T)
    (hSW : ∀ q ∈ levels, ∀ d ∈ q.divisors, (d:ℝ) ≤ T →
      ∀ χ ∈ (primitiveCharacters d).erase 1,
        ‖positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) (q/d)) N d χ‖ ≤ U) :
    (∑ q ∈ levels, betaCovariance (Icc 1 N) β q q) ≤
      (1+Real.log Q)^2 * (((Nat.log2 Q+1:ℕ):ℝ)*commonHighCost 1 Q N T + T^2*U^2) := by
  let a : ℕ → ℂ := fun n => (β n : ℂ)
  let A : ℕ → ℤ → ℂ := fun k => positiveIntervalCoefficients (coprimeMask a k)
  let F (q d : ℕ) := commonHighPrimitiveEnergy T (A (q/d)) 0 N d
  have hA (k : ℕ) (_ : k ∈ Icc 1 Q) (n : ℤ) (_ : n ∈ Ioc (0:ℤ) (0+(N:ℤ))) : ‖A k n‖ ≤ 1 := by
    unfold A positiveIntervalCoefficients coprimeMask
    split_ifs
    · simpa only [a, Complex.norm_real, Real.norm_eq_abs] using hβ n.toNat
    · simp
  have hterm (q : ℕ) (hq : q ∈ levels) : betaCovariance (Icc 1 N) β q q ≤
      (∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) + T^2*U^2/(q.totient:ℝ) := by
    letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (hlevels hq)).1⟩
    rw [shortVariance_eq_maskedConductor, ← sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ d ∈ q.divisors,
          (F q d + (if (d:ℝ) ≤ T then shortPrimitiveNonprincipal a N (q/d) d else 0)) := by
        apply sum_le_sum
        intro d _
        by_cases hd : (d:ℝ) ≤ T
        · simp only [F, commonHighPrimitiveEnergy, if_neg (not_lt.mpr hd), if_pos hd, zero_add,a] <;>
            exact le_rfl
        · simp only [F, commonHighPrimitiveEnergy, if_pos (lt_of_not_ge hd), if_neg hd, add_zero]
          unfold commonPrimitiveEnergy shortPrimitiveNonprincipal
          apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
          intro χ _ _
          exact sq_nonneg _
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add le_rfl (short_primitive_small_le a N q (NeZero.ne q) hT (hSW q hq))
  calc
    _ ≤ ∑ q ∈ levels, ((∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) + T^2*U^2/(q.totient:ℝ)) :=
      sum_le_sum hterm
    _ = (∑ q ∈ levels, ∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) +
          T^2*U^2*(∑ q ∈ levels, 1/(q.totient:ℝ)) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (1+Real.log Q)^2 * ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T +
          T^2*U^2*((1+Real.log Q)^2) := by
      apply add_le_add
      · refine (sum_le_sum_of_subset_of_nonneg hlevels (fun q _ _ => sum_nonneg (fun d _ => ?_))).trans
          (shortHighConductor_bound A 0 N Q hQ hT hA)
        exact div_nonneg (commonHighPrimitiveEnergy_nonneg T (A (q/d)) 0 N d) (Nat.cast_nonneg _)
      · have hm := sum_le_sum_of_subset_of_nonneg hlevels (f := fun q => 1/(q.totient:ℝ))
          (fun _ _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left (hm.trans (common_inv_totient_sum_le Q hQ)) (by positivity)
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroSW -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.CharacterBilinear TwinH2.PrimeConditions TwinH2.CommonModulusLS
open BombieriVinogradov.VaughanMeanValue
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem positiveCharacterSum_eq_maskedFinite (β : ℕ → ℝ) (N k q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) k) N q χ =
       ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime k), (β n:ℂ)*χ (n : ZMod q) := by
  let B : ℕ → ℝ := fun n => if n.Coprime k then β n else 0
  have hB : (fun n => (B n:ℂ)) = coprimeMask (fun n => (β n:ℂ)) k := by
    funext n
    unfold B coprimeMask
    split_ifs <;> simp
  have hch : shortCharacterSum (Icc 1 N) B q χ =
      ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime k), (β n:ℂ)*χ (n : ZMod q) := by
    unfold shortCharacterSum
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold B
    split_ifs <;> simp
  rw [← hB, ← shortCharacterSum_Icc B N q χ,hch]
theorem maskedRoughShortCharacterSW (β : ℕ → ℝ) (N Z k q : ℕ)
    (hZ : 0 < Z) (hk : 0 < k) (hq : 0 < q)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (χ : DirichletCharacter ℂ q) {U : ℝ}
    (hun : ‖∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n : ZMod q)‖ ≤ U) :
    ‖positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) k) N q χ‖ ≤
      U + B*(k.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let I := Icc 1 N
  let P := I.filter (fun n => β n ≠ 0)
  let f : ℕ → ℂ := fun n => (β n:ℂ)*χ (n : ZMod q)
  have hP : P ⊆ I := filter_subset _ _
  have hunmasked : (∑ n ∈ P, f n) = ∑ n ∈ I, f n := by
    apply sum_subset hP
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm : P.filter (fun n => n.Coprime k) ⊆ I.filter (fun n => n.Coprime k) := by
    intro n hn
    exact mem_filter.mpr ⟨hP (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hmasked : (∑ n ∈ P.filter (fun n => n.Coprime k), f n) =
      ∑ n ∈ I.filter (fun n => n.Coprime k), f n := by
    apply sum_subset hm
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr
        ⟨mem_filter.mpr ⟨(mem_filter.mp hn).1,h⟩,(mem_filter.mp hn).2⟩)
    simp [f,hz]
  have hd := roughShortCharacterMask_loss N Z k hZ hk.ne' P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    β hB (fun n hn => hβ n (hP hn)) χ
  change ‖(∑ n ∈ P, f n) - ∑ n ∈ P.filter (fun n => n.Coprime k), f n‖ ≤ _ at hd
  rw [hunmasked,hmasked] at hd
  have hu : ‖∑ n ∈ I, f n‖ ≤ U := hun
  rw [positiveCharacterSum_eq_maskedFinite]
  change ‖∑ n ∈ I.filter (fun n => n.Coprime k), f n‖ ≤ _
  calc
    _ = ‖(∑ n ∈ I, f n) - ((∑ n ∈ I, f n) - ∑ n ∈ I.filter (fun n => n.Coprime k), f n)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖∑ n ∈ I, f n‖ +
        ‖(∑ n ∈ I, f n) - ∑ n ∈ I.filter (fun n => n.Coprime k), f n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hu hd
theorem roughShortVariance_sum_le_of_characterSW (β : ℕ → ℝ) (N Z Q : ℕ)
    (hZ : 0 < Z) (hQ : 1 ≤ Q) (levels : Finset ℕ) (hlevels : levels ⊆ Icc 1 Q)
    (hβ : ∀ n, |β n| ≤ 1)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {T U : ℝ} (hT : 0 < T)
    (hChar : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 N, (β n : ℂ) * χ (n : ZMod d)‖ ≤ U) :
    (∑ q ∈ levels, betaCovariance (Icc 1 N) β q q) ≤
      (1+Real.log Q)^2 * (((Nat.log2 Q+1:ℕ):ℝ)*commonHighCost 1 Q N T +
        T^2*(U+(Nat.log2 Q:ℝ)*((N/Z:ℕ):ℝ))^2) := by
  apply shortVariance_sum_le β N Q hQ levels hlevels hβ hT
  intro q hq d hd hdT χ hχ
  have hq' := mem_Icc.mp (hlevels hq)
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hk : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq'.1 hdvd) hd0
  have hkQ : q/d ≤ Q := (Nat.div_le_self q d).trans hq'.2
  have hχ' := (mem_erase.mp hχ).1
  refine (maskedRoughShortCharacterSW β N Z (q/d) d hZ hk hd0 hrough
    (by norm_num) (fun n _ => hβ n) χ (hChar d hd0 hdT χ hχ')).trans ?_
  have hcard : ((q/d).primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
    exact_mod_cast primeFactorCount_le_log2 hk hkQ
  exact add_le_add le_rfl (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) (N/Z)))
end H1LowTail
end
end
/- H1CZeroCommonBlock -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_commonBlock_le (N Z R Q : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hR : 1 ≤ R) (J₁ J₂ : ℕ → ℕ → Finset ℕ)
    (weight₁ weight₂ : ℕ → ℕ → ℕ → ℝ)
    (hJ₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₁ g s ⊆ Icc 1 Q)
    (hJ₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₂ g s ⊆ Icc 1 Q)
    (hweight₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₁ g s, |weight₁ g s j| ≤ 1)
    (hweight₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₂ g s, |weight₂ g s j| ≤ 1)
    {B U : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (hVAvg : (∑ g ∈ Icc 1 Q, (1/(g:ℝ)) *
      ∑ s ∈ Icc R (2*R), betaCovariance (Icc 1 N) β (s*g) (s*g)) ≤ U) :
    (∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|) ≤
      ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))) *
        (2*U+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*(1+Real.log Q)) := by
  classical
  let I := Icc 1 Q
  let S := Icc R (2*R)
  let V (s g : ℕ) := betaCovariance (Icc 1 N) β (s*g) (s*g)
  let F (g : ℕ) := 1/(g:ℝ)
  let H := (1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))
  let L := B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)
  let E := ((N:ℝ)/(R:ℝ)+1)*L
  let Row (g s : ℕ) := ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|
  have hH : 0 ≤ H := by positivity
  have hE : 0 ≤ E := by positivity
  have hcard : (S.card:ℝ) ≤ 2*(R:ℝ) := by
    have hNcard : S.card ≤ 2*R := by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hNcard
  have hrow (g : ℕ) (hg : g ∈ I) (s : ℕ) (hs : s ∈ S) :
      Row g s ≤ H*F g*(2*V s g+E) := by
    have hg0 : 0 < g := (mem_Icc.mp hg).1
    have hs0 : 0 < s := hR.trans (mem_Icc.mp hs).1
    have hRr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
    have hgr : 0 < (g:ℝ) := by exact_mod_cast hg0
    have hV : 0 ≤ V s g := shortVariance_nonneg N (s*g) β
    have hsg : (R:ℝ)*(g:ℝ) ≤ ((s*g:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right g (mem_Icc.mp hs).1
    have hrsg : (R:ℝ) ≤ ((s*g:ℕ):ℝ) := by
      have h : R*1 ≤ s*g := Nat.mul_le_mul (mem_Icc.mp hs).1 (mem_Icc.mp hg).1
      exact_mod_cast (show R ≤ s*g by simpa only [mul_one] using h)
    have hdiv : ((N/(s*g):ℕ):ℝ) ≤ (N:ℝ)/(R:ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hRr hrsg)
    have hEsg : (((N/(s*g):ℕ):ℝ)+1)*L ≤ E :=
      mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (by positivity)
    have hscale : |M*dyadicCutoffMass|/((s*g:ℕ):ℝ) ≤
        |M*dyadicCutoffMass|/((R:ℝ)*(g:ℝ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hRr hgr) hsg
    have h := weightedRoughZeroMode_moduli_le N Z (s*g) Q β M hZ (Nat.mul_pos hs0 hg0)
      (J₁ g s) (J₂ g s) (hJ₁ g hg s hs) (hJ₂ g hg s hs)
      (weight₁ g s) (weight₂ g s) (hweight₁ g hg s hs) (hweight₂ g hg s hs) hβ hrough
    change Row g s ≤ (1+Real.log Q)^2 *
      (|M*dyadicCutoffMass|/((s*g:ℕ):ℝ)*(2*V s g+(((N/(s*g):ℕ):ℝ)+1)*L)) at h
    calc
      _ ≤ _ := h
      _ ≤ (1+Real.log Q)^2 * (|M*dyadicCutoffMass|/((R:ℝ)*(g:ℝ))*(2*V s g+E)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hscale (add_le_add le_rfl hEsg) (by positivity) (by positivity)
      _ = _ := by
        simp only [H,F,div_eq_mul_inv,mul_inv_rev]
        ring
  have hSsum (g : ℕ) :
      (∑ s ∈ S, H*F g*(2*V s g+E)) =
        H*F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E) := by
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    simp
  have hGsum : (∑ g ∈ I, ∑ s ∈ S, H*F g*(2*V s g+E)) =
      H*(2*(∑ g ∈ I, F g*(∑ s ∈ S, V s g))+
        ((S.card:ℝ)*E)*(∑ g ∈ I, F g)) := by
    calc
      _ = ∑ g ∈ I, H*(F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E)) := by
        exact sum_congr rfl (fun g _ => by simpa only [mul_assoc] using hSsum g)
      _ = H*(∑ g ∈ I, F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E)) := (mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        simp only [mul_add,sum_add_distrib]
        congr 1
        · calc
            _ = ∑ g ∈ I, (2:ℝ) * (F g * (∑ s ∈ S, V s g)) :=
              sum_congr rfl (fun _ _ => by ring)
            _ = _ := (mul_sum _ _ _).symm
        · calc
            _ = ∑ g ∈ I, ((S.card:ℝ)*E) * F g :=
              sum_congr rfl (fun _ _ => by ring)
            _ = _ := (mul_sum _ _ _).symm
  have hsumF : 0 ≤ ∑ g ∈ I, F g := sum_nonneg (fun _ _ => by positivity)
  have hrowcount : ((S.card:ℝ)*E)*(∑ g ∈ I, F g) ≤ (2*(R:ℝ))*E*(1+Real.log Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcard hE) (common_harmonic_sum_le Q)
      hsumF (by positivity)
  change (∑ g ∈ I, ∑ s ∈ S, Row g s) ≤ _
  calc
    _ ≤ ∑ g ∈ I, ∑ s ∈ S, H*F g*(2*V s g+E) :=
      sum_le_sum (fun g hg => sum_le_sum (hrow g hg))
    _ = _ := hGsum
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hVAvg (by norm_num)) hrowcount) hH
theorem weightedRoughZeroMode_commonBlock_le_of_characterSW
    (N Z R Q G : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hR : 1 ≤ R) (hG : 1 ≤ G) (J₁ J₂ : ℕ → ℕ → Finset ℕ)
    (weight₁ weight₂ : ℕ → ℕ → ℕ → ℝ)
    (hJ₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₁ g s ⊆ Icc 1 Q)
    (hJ₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₂ g s ⊆ Icc 1 Q)
    (hweight₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₁ g s, |weight₁ g s j| ≤ 1)
    (hweight₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₂ g s, |weight₂ g s j| ≤ 1)
    (hβ : ∀ n, |β n| ≤ 1)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {T U : ℝ} (hT : 0 < T)
    (hChar : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n:ZMod d)‖ ≤ U) :
    (∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|) ≤
      (let D := 2*R*G
       let V := (1+Real.log D)^2 * (((Nat.log2 D+1:ℕ):ℝ)*commonHighCost 1 D N T +
         T^2*(U+(Nat.log2 D:ℝ)*((N/Z:ℕ):ℝ))^2)
       let W := (1+Real.log G)*V +
         (1+Real.log Q)*((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)))
       ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))) *
         (2*W+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*((2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*
           (1+Real.log Q))) := by
  let D := 2*R*G
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) hR) hG
  have hVar := roughShortVariance_sum_le_of_characterSW β N Z D hZ hD (Icc 1 D)
    (fun _ hm => hm) hβ hrough hT hChar
  have hAverage := shortVariance_commonBlockAverage_le β N R Q G hR hG
    (fun n _ => hβ n) hVar
  simpa only [one_pow, one_mul, mul_one] using
    weightedRoughZeroMode_commonBlock_le N Z R Q β M hZ hR J₁ J₂ weight₁ weight₂
      hJ₁ hJ₂ hweight₁ hweight₂ (fun n _ => hβ n) hrough hAverage
end H1LowTail
end
end
/- H1CZeroOriginalBox -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik
open scoped BigOperators Classical
namespace H1LowTail
private theorem real_sum_gcd_fiber_to_axes (g : ℕ) (hg : 0 < g) (U : Finset ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then F i j else 0) =
      ∑ a ∈ reducedGcdAxis g U, ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        F (g*a) (g*b) := by
  simp only [sum_filter]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero] using
    sum_gcd_fiber_to_axes g hg U (fun i j => (F i j:ℂ))
private theorem signedZero_sum_moduli_reindex {Q : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Icc 1 Q) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, F i j) =
      ∑ g ∈ Icc 1 Q, ∑ a ∈ reducedGcdAxis g U,
        ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j), F (g*a) (g*b) := by
  let gcdOf (p : ℕ × ℕ) := p.1.gcd p.2
  have hMaps (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) : gcdOf p ∈ Icc 1 Q := by
    have hi := mem_Icc.mp (hU (mem_product.mp hp).1)
    have hi₀ : 0 < p.1 := hi.1
    have hg₀ : 0 < gcdOf p := Nat.gcd_pos_of_pos_left p.2 hi₀
    have hgQ : gcdOf p ≤ Q := (Nat.le_of_dvd hi₀ (Nat.gcd_dvd_left _ _)).trans hi.2
    exact mem_Icc.mpr ⟨hg₀,hgQ⟩
  calc
    _ = ∑ p ∈ U ×ˢ U, F p.1 p.2 := (sum_product _ _ _).symm
    _ = ∑ g ∈ Icc 1 Q, ∑ p ∈ (U ×ˢ U).filter (fun p => gcdOf p = g), F p.1 p.2 :=
      (sum_fiberwise_of_maps_to hMaps (fun p => F p.1 p.2)).symm
    _ = ∑ g ∈ Icc 1 Q, ∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then F i j else 0 :=
      sum_congr rfl (fun _ _ => by rw [sum_filter, sum_product])
    _ = _ := sum_congr rfl
      (fun g hg => real_sum_gcd_fiber_to_axes g (mem_Icc.mp hg).1 U F)
theorem originalLowTailZero_le_commonRows (M : ℝ) (N R Q : ℕ) (P U V : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hU : U ⊆ Icc 1 Q) (hV : V ⊆ Icc R (2*R))
    (β f : ℕ → ℝ) :
    let padded (n : ℕ) := if n ∈ P then β n else 0
    (∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j *
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂)) ≤
    ∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ a ∈ reducedGcdAxis g U, ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
          padded n₁*padded n₂*unitCenteredZeroMode M ((s*g)*a) ((s*g)*b) n₁ n₂)| := by
  let padded (n : ℕ) : ℝ := if n ∈ P then β n else 0
  let Z (q r : ℕ) := ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
    padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂
  have hpad (q r : ℕ) :
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M q r n₁ n₂) = Z q r := by
    calc
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ P,
          padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂ :=
        sum_congr rfl (fun n₁ h₁ => sum_congr rfl (fun n₂ h₂ => by simp only [padded,h₁,h₂,if_pos]))
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ Icc 1 N,
          padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂ :=
        sum_congr rfl (fun n₁ _ => sum_subset hP (fun n₂ _ hn₂ => by simp [padded,hn₂]))
      _ = Z q r := sum_subset hP (fun n₁ _ hn₁ => by simp [padded,hn₁])
  let Row (g s : ℕ) := ∑ a ∈ reducedGcdAxis g U,
      ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)|
  simp_rw [hpad]
  calc
    _ ≤ ∑ s ∈ V, ∑ g ∈ Icc 1 Q, Row g s := by
      refine sum_le_sum (fun s _ => ?_)
      rw [signedZero_sum_moduli_reindex hU (fun i j => f i*f j*Z (s*i) (s*j))]
      exact sum_le_sum (fun g _ => sum_le_sum (fun a _ => sum_le_sum (fun b _ => by
        simpa only [Row,mul_assoc] using le_abs_self (f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)))))
    _ = ∑ g ∈ Icc 1 Q, ∑ s ∈ V, Row g s := sum_comm
    _ ≤ _ := sum_le_sum (fun g _ => sum_le_sum_of_subset_of_nonneg hV (fun s _ _ =>
      sum_nonneg (fun a _ => sum_nonneg (fun b _ => abs_nonneg _))))
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroMode -/
section
noncomputable section
open Finset TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
namespace H1LowTail
def fullLevelZeroModeCost (N R Q G Z : ℕ) (M T S : ℝ) : ℝ :=
  let D := 2*R*G
  let V := (1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
    T^2*(S+(Nat.log2 D : ℝ)*((N/Z : ℕ) : ℝ))^2)
  let A := (1+Real.log G)*V +
    (1+Real.log Q)*((2*(R : ℝ))*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ)))
  ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R : ℝ))) *
    (2*A+(2*(R : ℝ))*(((N : ℝ)/(R : ℝ)+1)*((2*(Nat.log2 Q : ℝ))*((N/Z : ℕ) : ℝ)))*
      (1+Real.log Q))
theorem originalLowTailZero_le_characterSW
    (M : ℝ) (N R Q G Z : ℕ) (hR : 1 ≤ R) (hG : 1 ≤ G) (hZ : 0 < Z)
    (P U V : Finset ℕ) (hP : P ⊆ Icc 1 N) (hU : U ⊆ Icc 1 Q) (hV : V ⊆ Icc R (2*R))
    (β f : ℕ → ℝ) {W T S : ℝ} (hW : 0 < W) (hT : 0 < T)
    (hβ : ∀ n ∈ P, |β n| ≤ W) (hf : ∀ i ∈ U, |f i| ≤ 1)
    (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (hChar : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d)‖ ≤ W*S) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
      ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) ≤
      W^2 * fullLevelZeroModeCost N R Q G Z M T S := by
  let b (n : ℕ) : ℝ := if n ∈ P then β n/W else 0
  have hb (n : ℕ) : |b n| ≤ 1 := by
    by_cases hn : n ∈ P
    · change |if n ∈ P then β n/W else 0| ≤ 1
      rw [if_pos hn, abs_div, abs_of_pos hW, div_le_iff₀ hW, one_mul]
      exact hβ n hn
    · simp [b, hn]
  have hbmem {n : ℕ} (hn : b n ≠ 0) : n ∈ P := by
    by_contra h
    exact hn (by simp [b,h])
  have hbc {n : ℕ} (hn : n ∈ P) : β n = W*b n := by
    simp only [b, if_pos hn]
    field_simp
  have hpad (n : ℕ) : (if n ∈ P then b n else 0) = b n := by
    by_cases hn : n ∈ P <;> simp [b, hn]
  have hCharB (d : ℕ) (hd : 0 < d) (hdT : (d : ℝ) ≤ T)
      (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
      ‖∑ n ∈ Icc 1 N, (b n : ℂ)*χ (n : ZMod d)‖ ≤ S := by
    have heq : (∑ n ∈ Icc 1 N, (b n : ℂ)*χ (n : ZMod d)) =
        (∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d))/(W : ℂ) := by
      calc
        _ = ∑ n ∈ P, (b n : ℂ)*χ (n : ZMod d) :=
          (sum_subset hP (fun n _ hn => by simp [b,hn])).symm
        _ = _ := by
          rw [sum_div]
          apply sum_congr rfl
          intro n hn
          simp only [b, if_pos hn, Complex.ofReal_div]
          ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le, div_le_iff₀ hW, mul_comm]
    exact hChar d hd hdT χ hχ
  have hAxis {g : ℕ} (hg : g ∈ Icc 1 Q) : reducedGcdAxis g U ⊆ Icc 1 Q :=
    (reducedGcdAxis_subset_Icc_div (mem_Icc.mp hg).1 hU).trans
      (Icc_subset_Icc_right (Nat.div_le_self Q g))
  have hWeight {g i : ℕ} (hg : g ∈ Icc 1 Q) (hi : i ∈ reducedGcdAxis g U) :
      |f (g*i)| ≤ 1 :=
    hf _ ((mem_reducedGcdAxis (mem_Icc.mp hg).1 U).mp hi)
  have hrows := weightedRoughZeroMode_commonBlock_le_of_characterSW
    N Z R Q G b M hZ hR hG (fun g _ => reducedGcdAxis g U) (fun g _ => reducedGcdAxis g U)
    (fun g _ i => f (g*i)) (fun g _ i => f (g*i))
    (fun _ hg _ _ => hAxis hg) (fun _ hg _ _ => hAxis hg)
    (fun _ hg _ _ _ hi => hWeight hg hi) (fun _ hg _ _ _ hi => hWeight hg hi) hb
    (fun n _ hn => hrough n (hbmem hn)) hT hCharB
  have hsum := originalLowTailZero_le_commonRows M N R Q P U V hP hU hV b f
  dsimp only at hsum
  simp_rw [hpad] at hsum
  have hnorm := hsum.trans (show _ ≤ fullLevelZeroModeCost N R Q G Z M T S by
    simpa only [fullLevelZeroModeCost] using hrows)
  have hscale (q i j : ℕ) :
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) =
      W^2 * ∑ n₁ ∈ P, ∑ n₂ ∈ P, b n₁*b n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n₁ hn₁
    rw [mul_sum]
    apply sum_congr rfl
    intro n₂ hn₂
    rw [hbc hn₁, hbc hn₂]
    ring
  calc
    _ = W^2 * (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
          ∑ n₁ ∈ P, ∑ n₂ ∈ P, b n₁*b n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hscale]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sq_nonneg W)
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroScale -/
section
noncomputable section
open TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem fullLevelZeroModeCost_le (N R Q G Z : ℕ) (M T S E J : ℝ)
    (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hE : 1 ≤ E) (hJ : 1 ≤ J)
    (hT : J ≤ T) (hG : J ≤ (G : ℝ)) (hZ : T*E*J ≤ Z)
    (hS : 0 ≤ S) (hSmall : T*S ≤ (N : ℝ)/J)
    (hLogQ : 1+Real.log Q ≤ E) (hLog₂Q : (Nat.log2 Q : ℝ) ≤ E)
    (hLogG : 1+Real.log G ≤ E) :
    let D := 2*R*G
    (D : ℝ)*J ≤ N → 1+Real.log D ≤ E → ((Nat.log2 D+1 : ℕ) : ℝ) ≤ E →
    commonLogCost 1 D ≤ E →
    fullLevelZeroModeCost N R Q G Z M T S ≤
      36*E^7*(|M*dyadicCutoffMass|/(R : ℝ))*((N : ℝ)^2/J) := by
  intro D hD hLogD hLog₂D hCost
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hT₀ : 0 < T := hJ₀.trans_le hT
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hR)
  have hG₁ : (1 : ℝ) ≤ G := hJ.trans hG
  have hG₀ : 0 < (G : ℝ) := zero_lt_one.trans_le hG₁
  have hD₁ : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) (zero_lt_one.trans_le hR))
    (Nat.cast_pos.mp hG₀)
  have hLogD₀ : 0 ≤ 1+Real.log D := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hD₁)]
  have hLogQ₀ : 0 ≤ 1+Real.log Q := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hQ)]
  have hLog₂D' : (Nat.log2 D : ℝ) ≤ E := (by exact_mod_cast Nat.le_succ (Nat.log2 D) :
    (Nat.log2 D : ℝ) ≤ ((Nat.log2 D+1 : ℕ) : ℝ)).trans hLog₂D
  have hDcut : (D : ℝ) ≤ (N : ℝ)/J := (le_div_iff₀ hJ₀).2 hD
  have hRcut : (R : ℝ) ≤ (N : ℝ)/J := by
    apply le_trans _ hDcut
    dsimp only [D]
    push_cast
    nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hG₁)]
  have hRN : (R : ℝ) ≤ N := hRcut.trans (div_le_self (Nat.cast_nonneg N) hJ)
  let K : ℝ := (N : ℝ)^2/J
  let F : ℝ := ((N/Z : ℕ) : ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hTE : 1 ≤ T*E := one_le_mul_of_one_le_of_one_le (hJ.trans hT) hE
  have hTJ : 0 < T*E*J := by positivity
  have hFcut : F ≤ (N : ℝ)/(T*E*J) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTJ hZ)
  have hFJ : F ≤ (N : ℝ)/J := hFcut.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hJ₀ (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hTE hJ₀.le))
  have hConductor : T*(S+(Nat.log2 D : ℝ)*F) ≤ 2*((N : ℝ)/J) := by
    have hMask : T*((Nat.log2 D : ℝ)*F) ≤ (N : ℝ)/J := calc
      _ ≤ T*(E*((N : ℝ)/(T*E*J))) := by gcongr
      _ = _ := by field_simp [hT₀.ne', hE₀.ne']
    rw [mul_add]
    linarith only [hSmall,hMask]
  have hSmallCost : T^2*(S+(Nat.log2 D : ℝ)*F)^2 ≤ 4*K := calc
    _ = (T*(S+(Nat.log2 D : ℝ)*F))^2 := by ring
    _ ≤ (2*((N : ℝ)/J))^2 := pow_le_pow_left₀ (by positivity) hConductor 2
    _ = 4*(K/J) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self hK hJ) (by norm_num)
  have hHigh : commonHighCost 1 D N T ≤ 6*E*K := by
    unfold commonHighCost
    have h₁ : 2*(N : ℝ)^2/T ≤ 2*K := by
      dsimp only [K]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hT)
        (by norm_num)
    have h₂ : 4*(N : ℝ)*(D : ℝ)*commonLogCost 1 D ≤ 4*E*K := calc
      _ ≤ 4*(N : ℝ)*((N : ℝ)/J)*E := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hDcut (by positivity)) hCost
          (commonLogCost_nonneg (by decide) hD₁) (by positivity)
      _ = _ := by dsimp only [K]; ring
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hE) hK]
  have hV : (1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
      T^2*(S+(Nat.log2 D : ℝ)*F)^2) ≤ 10*E^4*K := calc
    _ ≤ E^2*(E*(6*E*K)+4*K) := by
      have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
      gcongr
    _ = 6*E^4*K + 4*E^2*K := by ring
    _ ≤ _ := by
      have hp : E^2 ≤ E^4 := pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
  have hLargeG : 2*(R : ℝ)*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ)) ≤ 4*K := calc
    _ = 2*((N : ℝ)^2/G) + 2*(R : ℝ)*(N : ℝ) := by field_simp [hR₀.ne',hG₀.ne']
    _ ≤ 2*K+2*((N : ℝ)/J)*(N : ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hG) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRcut (by norm_num)) (by positivity))
    _ = _ := by dsimp only [K]; ring
  have hA : (1+Real.log G) *
        ((1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
          T^2*(S+(Nat.log2 D : ℝ)*F)^2)) +
      (1+Real.log Q)*(2*(R : ℝ)*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ))) ≤ 14*E^5*K := calc
    _ ≤ E*(10*E^4*K) + E*(4*K) := by
      apply add_le_add
      · have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
        exact mul_le_mul hLogG hV (by positivity) hE₀.le
      · exact mul_le_mul hLogQ hLargeG (by positivity) hE₀.le
    _ ≤ _ := by
      have hp : E^1 ≤ E^5 := pow_le_pow_right₀ hE (by decide)
      rw [pow_one] at hp
      nlinarith only [mul_le_mul_of_nonneg_right hp hK]
  have hMask : (2*(R : ℝ))*(((N : ℝ)/(R : ℝ)+1)*
      ((2*(Nat.log2 Q : ℝ))*F))*(1+Real.log Q) ≤ 8*E^2*K := calc
    _ = (2*((N : ℝ)+R))*((2*(Nat.log2 Q : ℝ))*F)*(1+Real.log Q) := by field_simp [hR₀.ne']
    _ ≤ (4*(N : ℝ))*(2*E*((N : ℝ)/J))*E := by
      have h : 2*((N : ℝ)+R) ≤ 4*(N : ℝ) := by linarith
      gcongr
    _ = _ := by dsimp only [K]; ring
  calc
    _ ≤ E^2*(|M*dyadicCutoffMass|/(R : ℝ))*(2*(14*E^5*K)+8*E^2*K) := by
      dsimp only [fullLevelZeroModeCost]
      have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
      gcongr
    _ ≤ E^2*(|M*dyadicCutoffMass|/(R : ℝ))*(36*E^5*K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp : E^2 ≤ E^5 := pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
    _ = _ := by dsimp only [K]; ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroSeparation -/
section
noncomputable section
open Filter Real
open scoped Topology
namespace H1LowTail
theorem eventually_fullLevelZeroGcd_scale (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (v s : ℝ) (N R : ℕ),
      s+η ≤ v → (R : ℝ) ≤ x^s → x^v ≤ (N : ℝ) →
      let J := (Real.log x)^B
      let G := ⌈J⌉₊
      1 ≤ J ∧ J ≤ (G : ℝ) ∧ ((2*R*G : ℕ) : ℝ)*J ≤ (N : ℝ) := by
  let cost (x : ℝ) := 4*(Real.log x)^(2*B)/x^η
  have hsmall : Tendsto cost atTop (𝓝 0) := by
    simpa only [cost, Real.rpow_natCast, mul_div_assoc, mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((2*B : ℕ) : ℝ) hη).tendsto_div_nhds_zero).const_mul 4
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with x hx hL hcost
  intro v s N R hvs hR hN
  let J := (Real.log x)^B
  let G := ⌈J⌉₊
  have hx₀ : 0 < x := by linarith
  have hJ : 1 ≤ J := one_le_pow₀ hL
  have hG : (G : ℝ) ≤ 2*J := (Nat.ceil_lt_add_one (zero_le_one.trans hJ)).le.trans (by linarith)
  have hcost' : 4*J^2 ≤ x^η := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ η)).mp hcost
    change 4*(Real.log x)^(2*B) < 1*x^η at h
    rw [one_mul, Nat.mul_comm 2 B, pow_mul] at h
    exact h.le
  refine ⟨hJ,Nat.le_ceil _,?_⟩
  change ((2*R*G : ℕ) : ℝ)*J ≤ (N : ℝ)
  push_cast
  calc
    _ ≤ (2*x^s*(2*J))*J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hG (Nat.cast_nonneg _) (by positivity))
        (zero_le_one.trans hJ)
    _ = x^s*(4*J^2) := by ring
    _ ≤ x^s*x^η := mul_le_mul_of_nonneg_left hcost' (by positivity)
    _ = x^(s+η) := (Real.rpow_add hx₀ _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx.le hvs).trans hN
end H1LowTail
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
end H1LowTail
end
end
/- H1WuRectangle -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def array (x : ℝ) (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
    (hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j) b
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCompanion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenCommonPrime {r s : ℕ} (hr : 0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors, p ∣ s := by
  have hn : r.gcd s ≠ 1 := h
  obtain ⟨p,hp,hg⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
/- H1WuEqualSpacing -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem hit_iff (q m n : ℕ) :
    Int.ModEq q ((m : ℤ)*n) (-2) ↔ q ∣ m*n+2 := by
  constructor
  · intro h
    have h' : (q : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
    exact_mod_cast h'
  · intro h
    have h' : (q : ℤ) ∣ ((m*n+2 : ℕ) : ℤ) := by exact_mod_cast h
    apply Int.modEq_iff_dvd.mpr
    apply dvd_neg.mp
    simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
theorem spaced_card {V : Finset ℕ} {A L D : ℕ} (hD : 0 < D)
    (hV : ∀ k ∈ V, A ≤ k ∧ k ≤ A+L)
    (hp : ∀ k ∈ V, ∀ j ∈ V, k ≤ j → D ∣ j-k) :
    (V.card:ℝ) ≤ (L:ℝ)/D+1 := by
  let f (k : ℕ) := (k-A)/D
  have he (k : ℕ) (hk : k ∈ V) (j : ℕ) (hj : j ∈ V) (hkj : k ≤ j)
      (hf : f k = f j) : k = j := by
    have h₁ := (hV _ hk).1
    have h₂ := (hV _ hj).1
    have h : k-A ≡ j-A [MOD D] := by
      apply (Nat.modEq_iff_dvd' (Nat.sub_le_sub_right hkj A)).mpr
      rw [show j-A-(k-A) = j-k by omega]
      exact hp k hk j hj hkj
    have hm : (k-A)%D+D*((k-A)/D) = (j-A)%D+D*((j-A)/D) := by
      rw [show (k-A)%D = (j-A)%D from h,show (k-A)/D = (j-A)/D from hf]
    rw [Nat.mod_add_div,Nat.mod_add_div] at hm
    omega
  have hi : Set.InjOn f V := by
    intro k hk j hj hf
    rcases le_total k j with h|h
    · exact he _ hk _ hj h hf
    · exact (he _ hj _ hk h hf.symm).symm
  have hsub : V.image f ⊆ range (L/D+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have hk' := hV k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : k-A ≤ L)))
  have hcard : V.card ≤ L/D+1 := (card_image_iff.mpr hi).symm.trans_le
    ((card_le_card hsub).trans_eq (card_range _))
  have hdiv : ((L/D:ℕ):ℝ) ≤ (L:ℝ)/D := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast Nat.div_mul_le_self L D
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; gcongr)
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
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T : ℝ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T Q N M : ℝ} {v g : ℕ → ℝ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {v g : ℕ → ℝ} {Q M P X E : ℝ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^η := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu H1Transfer
namespace H1Joint
end H1Joint
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {M P Q : ℝ} {d e q r s n k : ℕ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open MeasureTheory
open scoped FourierTransform
variable {M P x ν t L : ℝ} {q r s n k l : ℕ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {x ν L t M P : ℝ} {q r s n k : ℕ} {f h : ℤ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu H1Transfer
namespace H1Joint
end H1Joint
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {v g : ℕ → ℝ} {M N Q P C : ℝ} {q n : ℕ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {q r s d e n k l : ℕ} {M P Q : ℝ}
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1AWu H1Transfer
namespace H1Joint
end H1Joint
end
end
/- H1BoxMasked -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Tail.TypeIII.LowBV
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.Unmarked H1Tail.Flow.PrimeBox
open H1Tail.TypeIII.FreePair
open TwinH2.CharacterBilinear
section
theorem omega_bound {d : ℕ} {x : ℝ} (hd : 0 < d) (hx : (d:ℝ) ≤ x) (hl : 1 ≤ log x) :
    (d.primeFactors.card:ℝ)+1 ≤ 3*log x := by
  have hp : (2:ℕ)^d.primeFactors.card ≤ d := by
    rw [← prod_const]
    exact (prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
  have hh := log_le_log (by positivity : (0:ℝ) < 2^d.primeFactors.card)
    ((show (2:ℝ)^d.primeFactors.card ≤ (d:ℝ) by exact_mod_cast hp).trans hx)
  rw [log_pow] at hh
  have he := mul_le_mul_of_nonneg_left (by linarith only [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
    (Nat.cast_nonneg d.primeFactors.card)
  linarith only [he,hh,hl]
end
section
end
section
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
end
end H1Tail.TypeIII.LowBV
end
end
/- H1CommonShort -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Tail.TypeIII.CommonShort
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.Unmarked H1Tail.Flow.PrimeBox
open H1Tail.TypeIII.FreePair
open TwinH2.CharacterBilinear TwinH2.Linnik
def τ (n : ℕ) : ℝ := n.divisors.card
theorem τ_nn (n : ℕ) : 0 ≤ τ n := Nat.cast_nonneg _
theorem τ_dvd {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) : τ m ≤ τ n :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd))
def Bad (q n k : ℕ) : Prop :=
  ¬n.Coprime k ∧ n.Coprime q ∧ k.Coprime q ∧ Nat.ModEq q n k
theorem Bad.symm {q n k : ℕ} (h : Bad q n k) : Bad q k n :=
  ⟨fun h' => h.1 h'.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩
theorem bad_of_compatible {q i j n k : ℕ} (hn : ¬n.Coprime k)
    (h : WCompatible (q*i) (q*j) n k) : Bad q n k :=
  ⟨hn,h.1.of_dvd_right (dvd_mul_right _ _),h.2.1.of_dvd_right (dvd_mul_right _ _),
    h.2.2.of_dvd (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))⟩
theorem bad_count {P : Finset ℕ} {N Z Q : ℝ} {n q : ℕ}
    (hN : 0 ≤ N) (hZ : 0 < Z) (hQ : 0 < Q) (hq : Q ≤ q) (hn : 0 < n)
    (hp : ∀ k ∈ P, (k:ℝ) ≤ N) (hr : ∀ p ∈ n.primeFactors, Z ≤ (p:ℝ)) :
    ((P.filter (Bad q n)).card:ℝ) ≤ (n.primeFactors.card:ℝ)*(N/(Q*Z)+1) := by
  let F (p : ℕ) := (P.filter (Bad q n)).filter (p ∣ ·)
  have hs : P.filter (Bad q n) ⊆ n.primeFactors.biUnion F := by
    intro k hk
    obtain ⟨p,hp,hpk⟩ := chenCommonPrime hn (mem_filter.mp hk).2.1
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hk,hpk⟩⟩
  have hF (p : ℕ) (h : p ∈ n.primeFactors) : ((F p).card:ℝ) ≤ N/(Q*Z)+1 := by
    have hq₀ : 0 < q := Nat.cast_pos.mp (hQ.trans_le hq)
    have hh (k : ℕ) (hk : k ∈ F p) : k ∈ P ∧ Bad q n k ∧ p ∣ k :=
      ⟨(mem_filter.mp (mem_filter.mp hk).1).1,(mem_filter.mp (mem_filter.mp hk).1).2,
        (mem_filter.mp hk).2⟩
    refine (spaced_card (V := F p) (A := 0) (L := ⌊N⌋₊)
      (Nat.mul_pos hq₀ (Nat.prime_of_mem_primeFactors h).pos)
      (fun k hk => ⟨Nat.zero_le _, by rw [zero_add]; exact Nat.le_floor (hp k (hh k hk).1)⟩) ?_).trans ?_
    · intro k hk j hj hkj
      obtain ⟨_,hk',hpk⟩ := hh k hk
      obtain ⟨_,hj',hpj⟩ := hh j hj
      have hc := (hk'.2.2.1.of_dvd_left hpk).symm
      exact hc.mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' hkj).mp (hk'.2.2.2.symm.trans hj'.2.2.2))
        (Nat.dvd_sub hpj hpk)
    · rw [Nat.cast_mul]
      exact add_le_add (div_le_div₀ hN (Nat.floor_le hN) (by positivity)
        (mul_le_mul hq (hr p h) hZ.le (Nat.cast_nonneg _))) le_rfl
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  calc
    _ ≤ ∑ p ∈ n.primeFactors, ((F p).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := n.primeFactors) (t := F))
    _ ≤ ∑ _p ∈ n.primeFactors, (N/(Q*Z)+1) := sum_le_sum hF
    _ = _ := by rw [sum_const,nsmul_eq_mul]
theorem lcm_cost {U : Finset ℕ} {X : ℝ} (hx : 1 ≤ X)
    (hu : ∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ X) :
    (∑ i ∈ U, ∑ j ∈ U, τ i*τ j/(i.lcm j:ℝ)) ≤ (1+log (X^2))^16 := by
  let key (p : ℕ × ℕ) := Nat.lcm p.1 p.2
  let fee (p : ℕ × ℕ) := τ p.1*τ p.2/(key p:ℝ)
  let I := Ioc 0 ⌊X^2⌋₊
  have hkey (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) : key p ∈ I := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi₀,hi'⟩ := hu _ hi
    obtain ⟨hj₀,hj'⟩ := hu _ hj
    refine mem_Ioc.mpr ⟨Nat.lcm_pos hi₀ hj₀,Nat.le_floor ?_⟩
    refine (Nat.cast_le.mpr (Nat.lcm_le_mul hi₀ hj₀)).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hi' hj' (Nat.cast_nonneg _) (zero_le_one.trans hx)
  have hf (l : ℕ) (hl : l ∈ I) :
      (∑ p ∈ (U ×ˢ U).filter (fun p => key p = l), fee p) ≤ (fouvryTau 16 l:ℝ)/l := by
    let F := (U ×ˢ U).filter (fun p => key p = l)
    have hl₀ := (mem_Ioc.mp hl).1
    have hs : F ⊆ l.divisors ×ˢ l.divisors := by
      intro p hp
      have he := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left _ _,hl₀.ne'⟩,
        Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right _ _,hl₀.ne'⟩⟩
    have hb : (F.card:ℝ) ≤ τ l^2 := by
      have h := card_le_card hs
      rw [card_product,← sq] at h
      unfold τ
      exact_mod_cast h
    have hpow : τ l^4 ≤ (fouvryTau 16 l:ℝ) := by
      unfold τ
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 4 hl₀.ne'
    calc
      _ ≤ ∑ _p ∈ F, τ l^2/(l:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hi,hj⟩ := mem_product.mp (hs hp)
        unfold fee
        rw [(mem_filter.mp hp).2,sq]
        exact div_le_div_of_nonneg_right (mul_le_mul
          (τ_dvd hl₀ (Nat.mem_divisors.mp hi).1) (τ_dvd hl₀ (Nat.mem_divisors.mp hj).1)
          (τ_nn _) (τ_nn _)) (Nat.cast_nonneg _)
      _ ≤ τ l^2*(τ l^2/(l:ℝ)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ = τ l^4/(l:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  rw [← sum_product']
  change (∑ p ∈ U ×ˢ U, fee p) ≤ _
  rw [← sum_fiberwise_of_maps_to hkey]
  exact (sum_le_sum hf).trans (sum_fouvryTau_div_le_real 16 (one_le_pow₀ hx))
def hitWeight (q i y : ℕ) : ℝ := if q*i ∣ y then τ i else 0
def total (U : Finset ℕ) (q y : ℕ) : ℝ := ∑ i ∈ U, hitWeight q i y
theorem hit_nn (q i y : ℕ) : 0 ≤ hitWeight q i y := by
  unfold hitWeight
  split
  · exact τ_nn _
  · exact le_rfl
theorem total_sq (U V : Finset ℕ) {y : ℕ} (hy : 0 < y) :
    (∑ q ∈ V, total U q y ^ 2) ≤ τ y ^ 5 := by
  let D := V.filter (· ∣ y)
  have hD : D ⊆ y.divisors := fun q h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hy.ne'⟩
  have hq (q : ℕ) : total U q y ≤ τ y ^ 2 := by
    let I := U.filter (fun i => q*i ∣ y)
    have hs : I ⊆ y.divisors := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (mem_filter.mp hi).2,hy.ne'⟩
    unfold total hitWeight
    rw [← sum_filter]
    calc
      _ ≤ ∑ _i ∈ I, τ y := sum_le_sum fun i hi => τ_dvd hy (Nat.mem_divisors.mp (hs hi)).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (τ_nn y)
  have he : (∑ q ∈ D, total U q y ^ 2) = ∑ q ∈ V, total U q y ^ 2 := by
    apply sum_subset (filter_subset _ _)
    intro q hq hqn
    have hz : total U q y = 0 := by
      refine sum_eq_zero fun i _ => if_neg fun hi => ?_
      exact hqn (mem_filter.mpr ⟨hq,(dvd_mul_right _ _).trans hi⟩)
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)]
  rw [← he]
  calc
    _ ≤ ∑ _q ∈ D, (τ y ^ 2)^2 :=
      sum_le_sum fun q _ => pow_le_pow_left₀ (sum_nonneg (fun i _ => hit_nn q i y)) (hq q) _
    _ ≤ τ y * (τ y ^ 2)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hD)) (sq_nonneg _)
    _ = _ := by ring
theorem shifted_sum {S P : Finset ℕ} {Y : ℝ} (hy : 1 ≤ Y)
    (hs : ∀ m ∈ S, 0 < m) (hp : ∀ n ∈ P, 0 < n)
    (hh : ∀ m ∈ S, ∀ n ∈ P, (m:ℝ)*n+2 ≤ Y) :
    (∑ m ∈ S, ∑ n ∈ P, τ (m*n+2)^5) ≤ 2*(Y*(1+log Y)^63) := by
  let key (p : ℕ × ℕ) := p.1*p.2
  let A := (S ×ˢ P).image key
  let I := Ioc 0 ⌊Y⌋₊
  have hA (y : ℕ) (hy' : y ∈ A) : 0 < y ∧ y+2 ≤ ⌊Y⌋₊ := by
    obtain ⟨⟨m,n⟩,hmn,rfl⟩ := mem_image.mp hy'
    obtain ⟨hm,hn⟩ := mem_product.mp hmn
    exact ⟨Nat.mul_pos (hs m hm) (hp n hn),Nat.le_floor (by simpa [key] using hh m hm n hn)⟩
  have hcard (y : ℕ) (hy' : y ∈ A) :
      (((S ×ˢ P).filter (fun p => key p = y)).card:ℝ) ≤ τ y := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (Prod.fst : ℕ × ℕ → ℕ)
    · intro p h
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2 ▸ dvd_mul_right _ _,(hA _ hy').1.ne'⟩
    · rintro ⟨m,n⟩ h ⟨m',n'⟩ h' hm
      change m = m' at hm
      subst m'
      have hm₀ := hs m (mem_product.mp (mem_filter.mp h).1).1
      have he : m*n = m*n' := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      rw [mul_left_cancel₀ hm₀.ne' he]
  have hmoment : (∑ y ∈ I, τ y^6) ≤ Y*(1+log Y)^63 := by
    simpa only [I,τ,fouvryTau_two,show (2:ℕ)^6-1 = 63 by decide] using sum_fouvryTau_pow_le_real (k := 2) (by decide) 6 hy
  have hpart (g : ℕ → ℕ) (hg : Function.Injective g) (hgi : ∀ y ∈ A, g y ∈ I) :
      (∑ y ∈ A, τ (g y)^6) ≤ Y*(1+log Y)^63 := by
    rw [← sum_image hg.injOn (f := fun z => τ z^6)]
    apply le_trans _ hmoment
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hi
    exact hgi _ hy'
  have h₁ := hpart id Function.injective_id (fun y hy' => mem_Ioc.mpr
    ⟨(hA y hy').1,(Nat.le_add_right _ _).trans (hA y hy').2⟩)
  have h₂ := hpart (·+2) (fun _ _ h => Nat.add_right_cancel h)
    (fun y hy' => mem_Ioc.mpr ⟨by simp,(hA y hy').2⟩)
  have hkey (p : ℕ × ℕ) (hp : p ∈ S ×ˢ P) : key p ∈ A := mem_image_of_mem _ hp
  rw [← sum_product']
  change (∑ p ∈ S ×ˢ P, τ (key p+2)^5) ≤ _
  rw [← sum_fiberwise_of_maps_to' hkey (fun y => τ (y+2)^5)]
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun y hy' => ?_
  rw [sum_const,nsmul_eq_mul]
  change _ ≤ τ y^6 + τ (y+2)^6
  refine (mul_le_mul_of_nonneg_right (hcard y hy') (pow_nonneg (τ_nn _) _)).trans ?_
  rcases le_total (τ y) (τ (y+2)) with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg (τ_nn _) _)).trans_eq (by ring)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (τ_nn _) h 5) (τ_nn _)).trans_eq (by ring)
theorem pair_sum {P : Finset ℕ} {q : ℕ} {C : ℝ}
    (hc : ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C) (g : ℕ → ℝ) :
    (∑ n ∈ P, ∑ k ∈ P, if Bad q n k then g n*g k else 0) ≤
      C * ∑ n ∈ P, (g n)^2 := by
  let B (n k : ℕ) : ℝ := if Bad q n k then (g n)^2 else 0
  have hmain : (∑ n ∈ P, ∑ k ∈ P, B n k) ≤ C * ∑ n ∈ P, (g n)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    unfold B
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc n hn) (sq_nonneg _)
  have hswap : (∑ n ∈ P, ∑ k ∈ P, B k n) = ∑ n ∈ P, ∑ k ∈ P, B n k := sum_comm
  have hs : 2*(∑ n ∈ P, ∑ k ∈ P, if Bad q n k then g n*g k else 0) ≤
      (∑ n ∈ P, ∑ k ∈ P, B n k) + (∑ n ∈ P, ∑ k ∈ P, B k n) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun n _ => sum_le_sum fun k _ => ?_
    by_cases h : Bad q n k
    · rw [if_pos h,show B n k = (g n)^2 from if_pos h,
        show B k n = (g k)^2 from if_pos h.symm]
      nlinarith only [sq_nonneg (g n-g k)]
    have h' : ¬ Bad q k n := fun h' => h h'.symm
    simp only [B,if_neg h,if_neg h',mul_zero,zero_add,le_refl]
  rw [hswap] at hs
  linarith only [hs,hmain]
def physical (q i j n k m : ℕ) : ℝ :=
  if Bad q n k then hitWeight q i (m*n+2) * hitWeight q j (m*k+2) else 0
theorem sum_four (U P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, F i j n k) =
      ∑ n ∈ P, ∑ k ∈ P, ∑ i ∈ U, ∑ j ∈ U, F i j n k := by
  simp only [← sum_product' (s := P) (t := P),← sum_product' (s := U) (t := U)]
  exact sum_comm
theorem physical_one {P U : Finset ℕ} {q : ℕ} {C : ℝ}
    (hc : ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C) (m : ℕ) :
    (∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, physical q i j n k m) ≤
      C * ∑ n ∈ P, (total U q (m*n+2))^2 := by
  rw [sum_four]
  refine le_trans (le_of_eq ?_) (pair_sum hc (fun n => total U q (m*n+2)))
  refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  by_cases h : Bad q n k
  · simp only [physical,if_pos h,total,sum_mul_sum]
  · simp only [physical,if_neg h,sum_const_zero]
theorem physical_all {S P U V : Finset ℕ} {Y C : ℝ} (hy : 1 ≤ Y)
    (hs : ∀ m ∈ S, 0 < m) (hp : ∀ n ∈ P, 0 < n)
    (hh : ∀ m ∈ S, ∀ n ∈ P, (m:ℝ)*n+2 ≤ Y)
    (hc₀ : 0 ≤ C) (hc : ∀ q ∈ V, ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, ∑ m ∈ S, physical q i j n k m) ≤
      C * (2*(Y*(1+log Y)^63)) := by
  have he (q : ℕ) : (∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, ∑ m ∈ S, physical q i j n k m) =
      ∑ m ∈ S, ∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, physical q i j n k m := by
    simp only [← sum_product' (s := P) (t := P),← sum_product' (s := U) (t := U)]
    simp only [← sum_product' (s := U ×ˢ U) (t := P ×ˢ P)]
    exact sum_comm
  simp_rw [he]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shifted_sum hy hs hp hh) hc₀)
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  calc
    _ ≤ ∑ q ∈ V, C * ∑ n ∈ P, (total U q (m*n+2))^2 :=
      sum_le_sum fun q hq => physical_one (U := U) (hc q hq) m
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => total_sq U V (by omega)) hc₀
def density (M : ℝ) (q i j n k : ℕ) : ℝ :=
  if Bad q n k then (τ i * τ j/(i.lcm j:ℝ))*(|M*dyadicCutoffMass|/q) else 0
theorem density_all {P U V : Finset ℕ} {X C Q : ℝ} (M : ℝ) (hx : 1 ≤ X)
    (hu : ∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ X) (hq : 0 < Q) (hv : ∀ q ∈ V, Q ≤ q)
    (hvc : (V.card:ℝ) ≤ 2*Q) (hc₀ : 0 ≤ C)
    (hc : ∀ q ∈ V, ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, density M q i j n k) ≤
      C*(2*P.card*|M*dyadicCutoffMass| *(1+log (X^2))^16) := by
  let A := |M*dyadicCutoffMass|
  have ha : 0 ≤ A := abs_nonneg _
  let K := (1+log (X^2))^16
  have hk : 0 ≤ K := by unfold K; positivity
  have hq' (q : ℕ) (hq' : q ∈ V) :
      (∑ i ∈ U, ∑ j ∈ U, ∑ n ∈ P, ∑ k ∈ P, density M q i j n k) ≤
        (P.card:ℝ)*(C*(K*(A/Q))) := by
    rw [sum_four,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun n hn => ?_
    have he : (∑ k ∈ P, ∑ i ∈ U, ∑ j ∈ U, density M q i j n k) =
        ∑ _k ∈ P.filter (Bad q n), ∑ i ∈ U, ∑ j ∈ U, τ i*τ j/(i.lcm j:ℝ)*(A/q) := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hb : Bad q n k <;> simp only [density,A,hb,if_true,if_false,sum_const_zero]
    rw [he,sum_const,nsmul_eq_mul]
    refine mul_le_mul (hc _ hq' _ hn) ?_ ?_ hc₀
    · simp only [← sum_mul]
      exact mul_le_mul (lcm_cost hx hu) (div_le_div_of_nonneg_left ha hq (hv q hq'))
        (by positivity) hk
    · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (mul_nonneg (τ_nn _) (τ_nn _)) (Nat.cast_nonneg _))
          (div_nonneg ha (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _q ∈ V, (P.card:ℝ)*(C*(K*(A/Q))) := sum_le_sum hq'
    _ ≤ 2*Q*((P.card:ℝ)*(C*(K*(A/Q)))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hvc (by positivity)
    _ = _ := by unfold K A; field_simp
def support (M : ℝ) := (dyadicCutoffNatSupport M).erase 0
theorem support_pos {M : ℝ} {m : ℕ} (hm : m ∈ support M) : 0 < m :=
  Nat.pos_of_ne_zero (mem_erase.mp hm).1
theorem support_le {M : ℝ} (hM : 1 ≤ M) {m : ℕ} (hm : m ∈ support M) :
    (m:ℝ) ≤ 4*M := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have h := (mem_Icc.mp (mem_erase.mp hm).2).2
  exact (Nat.cast_le.mpr h).trans
    ((Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*M)).le.trans (by linarith only [hM]))
theorem product_cost {M : ℝ} (hM : 0 < M) {q i j n k : ℕ} (hb : Bad q n k) :
    τ i*τ j*|productProgressionWeight (dyadicCutoffNatSupport M)
      (fun m => scaledDyadicCutoff M m) (-2) (q*i) (q*j) n k| ≤
      ∑ m ∈ support M, physical q i j n k m := by
  let F (m : ℕ) := if Int.ModEq (q*i) ((m:ℤ)*n) (-2) ∧ Int.ModEq (q*j) ((m:ℤ)*k) (-2)
    then scaledDyadicCutoff M m else 0
  have hz : scaledDyadicCutoff M 0 = 0 := by
    by_contra h
    linarith only [hM,(scaledDyadicCutoff_mem_Icc_of_ne_zero hM h).1]
  have he : ∑ m ∈ support M, F m = ∑ m ∈ dyadicCutoffNatSupport M, F m := by
    apply sum_subset (erase_subset _ _)
    intro m hm hn
    have he : m = 0 := Classical.byContradiction fun he => hn (mem_erase.mpr ⟨he,hm⟩)
    simp [F,he,hz]
  change τ i*τ j*|∑ m ∈ dyadicCutoffNatSupport M, F m| ≤ _
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (mul_nonneg (τ_nn _) (τ_nn _))).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  by_cases hc : Int.ModEq (q*i) ((m:ℤ)*n) (-2) ∧ Int.ModEq (q*j) ((m:ℤ)*k) (-2)
  · have hi := (hit_iff _ _ _).mp hc.1
    have hj := (hit_iff _ _ _).mp hc.2
    simp only [F,if_pos hc,physical,if_pos hb,hitWeight,if_pos hi,if_pos hj,
      abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
    exact mul_le_of_le_one_right (mul_nonneg (τ_nn _) (τ_nn _)) (scaledDyadicCutoff_le_one _ _)
  · simp only [F,if_neg hc,abs_zero,mul_zero,physical,if_pos hb]
    exact mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)
def shared (M : ℝ) (β f : ℕ → ℝ) : BoxKernel :=
  fun q i j n k => if n.Coprime k then 0 else lowTailPoissonBoxKernel M β f q i j n k
theorem shared_entry {M W : ℝ} (hM : 0 < M) {q i j n k : ℕ} {β f : ℕ → ℝ}
    (hq : 0 < q) (hi : 0 < i) (hj : 0 < j)
    (hn : |β n| ≤ W) (hk : |β k| ≤ W)
    (hfi : |f i| ≤ τ i) (hfj : |f j| ≤ τ j) :
    |(shared M β f q i j n k).re| ≤
      W^2*((∑ m ∈ support M, physical q i j n k m)+density M q i j n k) := by
  have hcost : 0 ≤ W^2*((∑ m ∈ support M, physical q i j n k m)+density M q i j n k) := by
    have h₁ := τ_nn i
    have h₂ := τ_nn j
    unfold density physical
    by_cases hb : Bad q n k
    · simp only [if_pos hb]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (sum_nonneg fun _ _ =>
        mul_nonneg (hit_nn _ _ _) (hit_nn _ _ _)) (by positivity))
    · simp [hb]
  by_cases hnk : n.Coprime k
  · simpa only [shared,if_pos hnk,Complex.zero_re,abs_zero] using hcost
  by_cases h : WCompatible (q*i) (q*j) n k
  swap
  · simpa only [shared,if_neg hnk,lowTailPoissonBoxKernel,if_neg h,Complex.zero_re,abs_zero] using hcost
  have hb := bad_of_compatible hnk h
  let F := (∑' z : ℤ, wPoissonFrequency M (-2) (q*i) (q*j) n k z).re
  let A := productProgressionWeight (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (-2) (q*i) (q*j) n k
  let B := (M/((q*i).lcm (q*j):ℝ))*dyadicCutoffMass
  have he : A = B+F := productProgressionWeight_eq_main_add_fourier hM (-2)
    (Nat.mul_pos hq hi).ne' (Nat.mul_pos hq hj).ne' h
  have hF : |F| ≤ |A|+|B| := by rw [show F = A-B by linarith only [he] ]; exact abs_sub _ _
  have hB : τ i*τ j*|B| = density M q i j n k := by
    unfold B density
    rw [if_pos hb,Nat.lcm_mul_left,Nat.cast_mul,abs_mul,abs_div,
      abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*i.lcm j),abs_mul]
    ring
  have hw₀ := (abs_nonneg _).trans hn
  have hw : |β n| * |β k| * |f i| * |f j| ≤ W^2*(τ i*τ j) := by
    rw [sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul hn hk (abs_nonneg _) ((abs_nonneg _).trans hn))
      hfi (abs_nonneg _) (by positivity)) hfj (abs_nonneg _) (mul_nonneg (by positivity) (τ_nn _))
  have heq : (shared M β f q i j n k).re = β n*β k*f i*f j*F := by
    simp only [shared,if_neg hnk,lowTailPoissonBoxKernel,if_pos h,Complex.conj_ofReal,
      ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,F]
  rw [heq,abs_mul,abs_mul,abs_mul,abs_mul]
  refine (mul_le_mul hw hF (abs_nonneg _) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (τ_nn _) (τ_nn _)))).trans ?_
  rw [mul_assoc (W^2),mul_add (τ i*τ j),hB]
  exact mul_le_mul_of_nonneg_left (add_le_add (product_cost hM hb) le_rfl) (sq_nonneg _)
theorem shared_bound {P U V : Finset ℕ} {M W X Y C Q : ℝ} {β f : ℕ → ℝ}
    (hm : 1 ≤ M) (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (hp : ∀ n ∈ P, 0 < n ∧ 4*M*n+2 ≤ Y ∧ |β n| ≤ W)
    (hu : ∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ X ∧ |f i| ≤ τ i)
    (hq : 0 < Q) (hv : ∀ q ∈ V, Q ≤ q) (hvc : (V.card:ℝ) ≤ 2*Q)
    (hc₀ : 0 ≤ C) (hc : ∀ q ∈ V, ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C) :
    |(bfiCellSum P U V (shared M β f)).re| ≤
      W^2*(C*(2*(Y*(1+log Y)^63))+C*(2*P.card*|M*dyadicCutoffMass| *(1+log (X^2))^16)) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hphys := physical_all (S := support M) (U := U) hy (fun _ h => support_pos h)
    (fun _ h => (hp _ h).1)
    (fun m hm' n hn => (add_le_add (mul_le_mul_of_nonneg_right (support_le hm hm')
      (Nat.cast_nonneg n)) le_rfl).trans (hp n hn).2.1) hc₀ hc
  have hd := density_all M hx (fun i hi => ⟨(hu i hi).1,(hu i hi).2.1⟩) hq hv hvc hc₀ hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hphys hd) (sq_nonneg W))
  simp only [bfiCellSum,Complex.re_sum,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq' =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)))))
  exact shared_entry hm₀ (Nat.cast_pos.mp (hq.trans_le (hv q hq'))) (hu i hi).1 (hu j hj).1
    (hp n hn).2.2 (hp k hk).2.2 (hu i hi).2.2 (hu j hj).2.2
theorem split (M : ℝ) (P U V : Finset ℕ) (β f : ℕ → ℝ) :
    bfiCellSum P U V (lowTailPoissonBoxKernel M β f) =
      bfiCellSum P U V (fun q i j n k =>
        if n.Coprime k then lowTailPoissonBoxKernel M β f q i j n k else 0) +
      bfiCellSum P U V (shared M β f) := by
  simp only [bfiCellSum,← sum_add_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
  unfold shared
  by_cases h : n.Coprime k
  · rw [if_pos h,if_pos h,add_zero]
  · rw [if_neg h,if_neg h,zero_add]
def LogCost : ℝ := 9*(20*3^63+4*|dyadicCutoffMass| *5^16)
theorem logCost_pos : 0 < LogCost := by unfold LogCost; positivity
theorem scale_payment {x Q M N R : ℝ} (A : ℕ) (hx : 10 ≤ x) (hl : 1 ≤ log x)
    (hq : 0 < Q) (hm : 0 < M) (hn : 0 < N) (he : M*N = x) (hr : 0 ≤ R) (hr' : R ≤ 2*N)
    (hsep : Q*(log x)^(A+64) ≤ N) :
    let C := 3*log x*(2*N/(Q*(log x)^(A+64))+1)
    C*(2*(10*x*(1+log (10*x))^63))+C*(2*R*|M*dyadicCutoffMass| *(1+log ((x^2)^2))^16) ≤
      LogCost*(x*N/Q)/(log x)^A := by
  intro C
  have hx₀ : 0 < x := by linarith only [hx]
  have hl₀ := zero_lt_one.trans_le hl
  have hc : 0 ≤ C := by unfold C; positivity
  have hc' : C ≤ 9*log x*(N/(Q*(log x)^(A+64))) := by
    have h := (one_le_div (by positivity : 0 < Q*(log x)^(A+64))).mpr hsep
    unfold C
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left h hl₀.le]
  have h₁ : 1+log (10*x) ≤ 3*log x := by
    rw [log_mul (by norm_num) hx₀.ne']
    linarith only [hl,log_le_log (by norm_num : (0:ℝ) < 10) hx]
  have h₂ : 1+log ((x^2)^2) ≤ 5*log x := by
    rw [log_pow,log_pow,Nat.cast_ofNat]
    linarith only [hl]
  have h₃ : (1+log ((x^2)^2))^16 ≤ 5^16*(log x)^63 := by
    have h := log_nonneg (one_le_pow₀ (one_le_pow₀ (by linarith only [hx] : 1 ≤ x) (n := 2)) (n := 2))
    exact (pow_le_pow_left₀ (by linarith only [h]) h₂ 16).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) (by positivity))
  have h₄ : (1+log (10*x))^63 ≤ 3^63*(log x)^63 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg (by linarith only [hx]))) h₁ _
  have h₅ : 2*R*|M*dyadicCutoffMass| ≤ 4*x*|dyadicCutoffMass| := by
    rw [abs_mul,abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ M*|dyadicCutoffMass|)).trans_eq (by rw [← he]; ring)
  have h₀ : 0 ≤ 1+log (10*x) := add_nonneg zero_le_one (log_nonneg (by linarith only [hx]))
  have hnn : 0 ≤ 2*(10*x*(1+log (10*x))^63)+2*R*|M*dyadicCutoffMass| *(1+log ((x^2)^2))^16 :=
    add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (pow_nonneg h₀ _)))
      (mul_nonneg (by positivity) (by positivity))
  rw [← mul_add]
  refine (mul_le_mul hc' (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 10*x)) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul h₅ h₃ (by positivity) (by positivity))) hnn (by positivity)).trans_eq ?_
  unfold LogCost
  rw [pow_add]
  field_simp
  ring
theorem eventually_shared (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {ν Q W : ℝ} {P U V : Finset ℕ} {β f : ℕ → ℝ},
      0 ≤ ν → ν ≤ 1/2 → 0 < Q → Q ≤ x^(ν-δ) →
      P ⊆ fullLevelShortSupport x ν → (∀ n ∈ P, |β n| ≤ W) →
      (∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ x^2 ∧ |f i| ≤ τ i) →
      (∀ q ∈ V, Q ≤ q ∧ (q:ℝ) ≤ 2*Q) →
      |(bfiCellSum P U V (shared (x^(1-ν)) β f)).re| ≤
        W^2*(LogCost*(x*x^ν/Q)/(log x)^A) := by
  filter_upwards [eventually_ge_atTop (10:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_roughOrdered_integerCutoff (A+64),eventually_log_pow_le (A+64) hδ]
    with x hx hl hz hd
  intro ν Q W P U V β f hv hv' hq hq' hp hβ hu hV
  let N := x^ν
  let M := x^(1-ν)
  let Z := (log x)^(A+64)
  let C := 3*log x*(2*N/(Q*Z)+1)
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl₀ := zero_lt_one.trans_le hl
  have hn : 0 < N := by unfold N; positivity
  have hm₁ : 1 ≤ M := one_le_rpow hx₁ (by linarith only [hv'])
  have hm := zero_lt_one.trans_le hm₁
  have hZ : 0 < Z := by unfold Z; positivity
  have he : M*N = x := by
    unfold M N
    rw [← rpow_add hx₀,sub_add_cancel,rpow_one]
  have hs : Q*Z ≤ N := (mul_le_mul hq' hd hZ.le (by positivity)).trans_eq (by
    unfold N
    rw [← rpow_add hx₀,sub_add_cancel])
  have hpn (n : ℕ) (h : n ∈ P) : 0 < n ∧ (n:ℝ) ≤ 2*N :=
    ⟨(mem_Icc.mp (mem_filter.mp (hp h)).1).1,(mem_filter.mp (hp h)).2.2.1⟩
  have ht : 2*N ≤ x := by
    have h : 2 ≤ M := calc
      _ = (4:ℝ)^(1/2:ℝ) := by norm_num [← sqrt_eq_rpow]
      _ ≤ x^(1/2:ℝ) := rpow_le_rpow (by norm_num) (by linarith only [hx]) (by norm_num)
      _ ≤ M := rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hv'])
    exact (mul_le_mul_of_nonneg_right h hn.le).trans_eq he
  have hC : ∀ q ∈ V, ∀ n ∈ P, ((P.filter (Bad q n)).card:ℝ) ≤ C := by
    intro q hv n h
    obtain ⟨hn₀,hn'⟩ := hpn n h
    have hw : (n.primeFactors.card:ℝ) ≤ 3*log x := by
      linarith only [LowBV.omega_bound hn₀ (hn'.trans ht) hl]
    refine (bad_count (by positivity : 0 ≤ 2*N) hZ hq (hV _ hv).1 hn₀
      (fun _ h => (hpn _ h).2) ?_).trans (mul_le_mul_of_nonneg_right hw (by positivity))
    intro p hpr
    have hncp := (mem_filter.mp (hp h)).2.2.2
    have hh := roughSiftingThreshold_le_prime_of_coprime hncp
      (Nat.prime_of_mem_primeFactors hpr) (Nat.dvd_of_mem_primeFactors hpr)
    exact hz.2.1.trans (Nat.cast_le.mpr ((hz.2.2.2 p).mpr hh).le)
  have hvc := real_card_le_of_pos_le V (by positivity : 0 ≤ 2*Q)
    (fun q h => ⟨Nat.cast_pos.mp (hq.trans_le (hV _ h).1),(hV _ h).2⟩)
  have hpc := real_card_le_of_pos_le P (by positivity : 0 ≤ 2*N) hpn
  have hpp (n : ℕ) (h : n ∈ P) : 0 < n ∧ 4*M*n+2 ≤ 10*x ∧ |β n| ≤ W := by
    obtain ⟨hn₀,hn'⟩ := hpn n h
    exact ⟨hn₀,by linarith only [mul_le_mul_of_nonneg_left hn' hm.le,he,hx],hβ n h⟩
  exact (shared_bound hm₁ (one_le_pow₀ hx₁) (by linarith only [hx] : 1 ≤ 10*x)
    hpp hu hq (fun q hv => (hV q hv).1) hvc (by unfold C; positivity) hC).trans
    (mul_le_mul_of_nonneg_left (scale_payment A hx hl hq hm hn he (Nat.cast_nonneg _) hpc hs)
      (sq_nonneg W))
def separate (M : ℝ) (β f : ℕ → ℝ) : BoxKernel :=
  fun q i j n k => if n ≠ k ∧ n.Coprime k then lowTailPoissonBoxKernel M β f q i j n k else 0
theorem decomposition {M : ℝ} {P : Finset ℕ} {β f : ℕ → ℝ}
    (hp : ∀ n ∈ P, 1 < n) (U V : Finset ℕ) :
    bfiCellSum P U V (lowTailPoissonBoxKernel M β f) =
      bfiCellSum P U V (separate M β f) + bfiCellSum P U V (shared M β f) := by
  rw [split]
  congr 1
  unfold bfiCellSum separate
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun n hn => sum_congr rfl fun k hk => ?_
  dsimp only
  by_cases h : n.Coprime k
  · have hne : n ≠ k := by
      rintro rfl
      exact (hp _ hn).ne' ((Nat.coprime_self n).mp h)
    rw [if_pos h,if_pos (And.intro hne h)]
  rw [if_neg h,if_neg (fun hc => h hc.2)]
end H1Tail.TypeIII.CommonShort
end
end
/- H1CommonZero -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Tail.TypeIII.CommonShort
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.Unmarked H1Tail.Flow.PrimeBox
open H1Tail.TypeIII.FreePair
open TwinH2.CharacterBilinear TwinH2.Linnik
open TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open LowBV
def coeff (P : Finset ℕ) (β : ℕ → ℝ) (d n : ℕ) :=
  if n ∈ P ∧ n.Coprime d then β n else 0
theorem residue_as_mask {P : Finset ℕ} {N d g : ℕ} (hP : P ⊆ Icc 1 N)
    (hg : g ∣ d) (β : ℕ → ℝ) (b : ℕ) :
    betaResidueMass P β d g b =
      betaResidueMass (Icc 1 N) (coeff P β d) g g b := by
  unfold betaResidueMass
  trans ∑ n ∈ P, if n.Coprime g ∧ Nat.ModEq g n b then coeff P β d n else 0
  · refine sum_congr rfl fun n hn => ?_
    by_cases hc : n.Coprime d
    · have hc' := hc.of_dvd_right hg
      simp only [Nat.Coprime] at hc hc'
      simp only [coeff,Nat.Coprime,hn,hc,hc',true_and,if_true]
    · simp only [coeff,hn,hc,true_and,false_and,if_false,ite_self]
  exact sum_subset hP (fun n _ hn => by simp [coeff,hn])
theorem coprime_as_mask {P : Finset ℕ} {N d g : ℕ} (hP : P ⊆ Icc 1 N)
    (hg : g ∣ d) (β : ℕ → ℝ) :
    coprimeMass P β d = coprimeMass (Icc 1 N) (coeff P β d) g := by
  unfold coprimeMass
  trans ∑ n ∈ P, if n.Coprime g then coeff P β d n else 0
  · refine sum_congr rfl fun n hn => ?_
    by_cases hc : n.Coprime d
    · have hc' := hc.of_dvd_right hg
      simp only [Nat.Coprime] at hc hc'
      simp only [coeff,Nat.Coprime,hn,hc,hc',true_and,if_true]
    · simp only [coeff,hn,hc,true_and,if_false,ite_self]
  exact sum_subset hP (fun n _ hn => by simp [coeff,hn])
def centered (P : Finset ℕ) (β : ℕ → ℝ) (d g b : ℕ) :=
  betaResidueMass P β d g b - coprimeMass P β d/(g.totient:ℝ)
theorem var_bound {P : Finset ℕ} {N d g : ℕ} {W : ℝ} {β : ℕ → ℝ} (hP : P ⊆ Icc 1 N)
    (hg : g ∣ d) (hg₀ : 0 < g) (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) :
    (∑ b ∈ betaReducedResidues g, centered P β d g b ^ 2) ≤
      (((N/g:ℕ):ℝ)+1)*(N:ℝ)*W^2 := by
  have hm (n : ℕ) (hn : n ∈ Icc 1 N) : |coeff P β d n| ≤ W := by
    unfold coeff
    split
    next h => exact hβ _ h.1
    next => rwa [abs_zero]
  have hh := shortVariance_le_pointwise_uniform N g hg₀ _ hm
  simp only [betaCovariance,Nat.gcd_self,← sq] at hh
  simpa only [centered,residue_as_mask hP hg,coprime_as_mask hP hg] using hh
theorem cov_bound {P : Finset ℕ} {N d e q : ℕ} {Q W : ℝ} {β : ℕ → ℝ} (hP : P ⊆ Icc 1 N)
    (hq : 0 < Q) (hr : Q ≤ q) (hd : 0 < d) (hdq : q ∣ d) (heq : q ∣ e)
    (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) :
    |betaCovariance P β d e| ≤ 2*((N:ℝ)/Q+1)*N*W^2 := by
  let g := d.gcd e
  have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hQ : Q ≤ g := hr.trans (Nat.cast_le.mpr (Nat.le_of_dvd hg₀ (Nat.dvd_gcd hdq heq)))
  have hg : ((N/g:ℕ):ℝ) ≤ N/Q :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hq hQ)
  have ha := var_bound hP (Nat.gcd_dvd_left d e) hg₀ hW hβ
  have hb := var_bound hP (Nat.gcd_dvd_right d e) hg₀ hW hβ
  change |∑ b ∈ betaReducedResidues g, centered P β d g b*centered P β e g b| ≤ _
  calc
    _ ≤ ∑ b ∈ betaReducedResidues g,
        (centered P β d g b ^ 2 + centered P β e g b ^ 2) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      have hz (a c : ℝ) : |a*c| ≤ a^2+c^2 := by
        rw [abs_mul]
        nlinarith only [sq_nonneg (|a|-|c|),sq_abs a,sq_abs c,sq_nonneg a,sq_nonneg c]
      exact hz _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine (add_le_add ha hb).trans ?_
      rw [← two_mul]
      simp only [← mul_assoc]
      gcongr
def zeroEntry (M : ℝ) (P : Finset ℕ) (β : ℕ → ℝ) (q i j : ℕ) :=
  ∑ n ∈ P, ∑ k ∈ P, β n*β k*unitCenteredZeroMode M (q*i) (q*j) n k
def zeroPart (M : ℝ) (P U V : Finset ℕ) (β f : ℕ → ℝ) :=
  ∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*zeroEntry M P β q i j
theorem zeroEntry_bound {P : Finset ℕ} {N q i : ℕ} {Q W : ℝ} {β : ℕ → ℝ}
    (hP : P ⊆ Icc 1 N) (hq : 0 < Q) (hr : Q ≤ q) (hi : 0 < i)
    (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) (M : ℝ) (j : ℕ) :
    |zeroEntry M P β q i j| ≤
      (|M*dyadicCutoffMass|/Q*(2*((N:ℝ)/Q+1)*N*W^2))/(i.lcm j:ℝ) := by
  have hd := Nat.mul_pos (Nat.cast_pos.mp (hq.trans_le hr)) hi
  have hcov := cov_bound hP hq hr hd (dvd_mul_right _ _) (dvd_mul_right q j) hW hβ
  rw [zeroEntry,weightedZeroMode_eq_covariance P β M hd,abs_mul,abs_div,Nat.lcm_mul_left,
    Nat.cast_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*i.lcm j),← div_div]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (abs_nonneg _) hq hr) (Nat.cast_nonneg _))
    hcov (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
theorem lcm_square_cost {U : Finset ℕ} {X : ℝ} (hx : 1 ≤ X)
    (hu : ∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ X) :
    (∑ i ∈ U, ∑ j ∈ U, (τ i*τ j)^2/(i.lcm j:ℝ)) ≤ (1+log (X^2))^64 := by
  let key (p : ℕ × ℕ) := Nat.lcm p.1 p.2
  let fee (p : ℕ × ℕ) := (τ p.1*τ p.2)^2/(key p:ℝ)
  let I := Ioc 0 ⌊X^2⌋₊
  have hkey (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) : key p ∈ I := by
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi₀,hi'⟩ := hu _ hi
    obtain ⟨hj₀,hj'⟩ := hu _ hj
    refine mem_Ioc.mpr ⟨Nat.lcm_pos hi₀ hj₀,Nat.le_floor ?_⟩
    refine (Nat.cast_le.mpr (Nat.lcm_le_mul hi₀ hj₀)).trans ?_
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hi' hj' (Nat.cast_nonneg _) (zero_le_one.trans hx)
  have hf (l : ℕ) (hl : l ∈ I) :
      (∑ p ∈ (U ×ˢ U).filter (fun p => key p = l), fee p) ≤ (fouvryTau 64 l:ℝ)/l := by
    let F := (U ×ˢ U).filter (fun p => key p = l)
    have hl₀ := (mem_Ioc.mp hl).1
    have hs : F ⊆ l.divisors ×ˢ l.divisors := by
      intro p hp
      have he := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_left _ _,hl₀.ne'⟩,
        Nat.mem_divisors.mpr ⟨he ▸ Nat.dvd_lcm_right _ _,hl₀.ne'⟩⟩
    have hb : (F.card:ℝ) ≤ τ l^2 := by
      have h := card_le_card hs
      rw [card_product,← sq] at h
      unfold τ
      exact_mod_cast h
    have hpow : τ l^6 ≤ (fouvryTau 64 l:ℝ) := by
      unfold τ
      rw [← fouvryTau_two]
      exact_mod_cast fouvryTau_pow_le 2 6 hl₀.ne'
    calc
      _ ≤ ∑ _p ∈ F, (τ l^2)^2/(l:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hi,hj⟩ := mem_product.mp (hs hp)
        unfold fee
        rw [(mem_filter.mp hp).2,sq (τ l)]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (τ_nn _) (τ_nn _)) (mul_le_mul
          (τ_dvd hl₀ (Nat.mem_divisors.mp hi).1) (τ_dvd hl₀ (Nat.mem_divisors.mp hj).1)
          (τ_nn _) (τ_nn _)) 2) (Nat.cast_nonneg _)
      _ ≤ τ l^2*((τ l^2)^2/(l:ℝ)) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ = τ l^6/(l:ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  rw [← sum_product']
  change (∑ p ∈ U ×ˢ U, fee p) ≤ _
  rw [← sum_fiberwise_of_maps_to hkey]
  exact (sum_le_sum hf).trans (sum_fouvryTau_div_le_real 64 (one_le_pow₀ hx))
def clip (Z : ℝ) (f : ℕ → ℝ) (i : ℕ) := if τ i ≤ Z then f i/Z else 0
theorem clip_bound {Z : ℝ} {f : ℕ → ℝ} {i : ℕ} (hz : 0 < Z) (hf : |f i| ≤ τ i) :
    |clip Z f i| ≤ 1 := by
  unfold clip
  split
  next h =>
    rw [abs_div,abs_of_pos hz,div_le_one hz]
    exact hf.trans h
  next => simp
theorem τ_one {i : ℕ} (hi : 0 < i) : 1 ≤ τ i := by
  exact Nat.one_le_cast.mpr (card_pos.mpr (show i.divisors.Nonempty from
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hi.ne'⟩⟩) : 1 ≤ i.divisors.card)
theorem clip_diff {Z : ℝ} {f : ℕ → ℝ} {i j : ℕ} (hz : 0 < Z) (hi : 0 < i) (hj : 0 < j)
    (hf : |f i| ≤ τ i) (hg : |f j| ≤ τ j) :
    |f i*f j-Z^2*(clip Z f i*clip Z f j)| ≤ (τ i*τ j)^2/Z := by
  by_cases h : τ i ≤ Z ∧ τ j ≤ Z
  · rw [clip,clip,if_pos h.1,if_pos h.2,show f i*f j-Z^2*(f i/Z*(f j/Z)) = 0 by field_simp;ring,
      abs_zero]
    positivity
  have he : clip Z f i*clip Z f j = 0 := by
    unfold clip
    rcases not_and_or.mp h with h|h
    · rw [if_neg h,zero_mul]
    · rw [if_neg h,mul_zero]
  have ht : Z ≤ τ i*τ j := by
    rcases not_and_or.mp h with h|h
    · exact (le_of_not_ge h).trans (le_mul_of_one_le_right (τ_nn _) (τ_one hj))
    · exact (le_of_not_ge h).trans (le_mul_of_one_le_left (τ_nn _) (τ_one hi))
  rw [he,mul_zero,sub_zero,abs_mul]
  refine (mul_le_mul hf hg (abs_nonneg _) (τ_nn _)).trans ?_
  rw [le_div_iff₀ hz,sq]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (τ_nn _) (τ_nn _))
theorem zero_clip {P U V : Finset ℕ} {N : ℕ} {W Q Z X : ℝ} {β f : ℕ → ℝ}
    (M : ℝ) (hP : P ⊆ Icc 1 N) (hx : 1 ≤ X)
    (hU : ∀ i ∈ U, 0 < i ∧ (i:ℝ) ≤ X ∧ |f i| ≤ τ i)
    (hq : 0 < Q) (hv : ∀ q ∈ V, Q ≤ q) (hvc : (V.card:ℝ) ≤ 2*Q)
    (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) (hz : 0 < Z) :
    zeroPart M P U V β f ≤ Z^2 * zeroPart M P U V β (clip Z f) +
      2*Q*((|M*dyadicCutoffMass|/Q*(2*((N:ℝ)/Q+1)*N*W^2))/Z*(1+log (X^2))^64) := by
  let B := |M*dyadicCutoffMass|/Q*(2*((N:ℝ)/Q+1)*N*W^2)
  have hb : 0 ≤ B := by unfold B; positivity
  have hU' (i : ℕ) (hi : i ∈ U) := And.intro (hU i hi).1 (hU i hi).2.1
  have hrow (q : ℕ) (hq' : q ∈ V) (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U) :
      f i * f j * zeroEntry M P β q i j -
        Z^2*(clip Z f i*clip Z f j*zeroEntry M P β q i j) ≤
      B/Z*((τ i*τ j)^2/(i.lcm j:ℝ)) := by
    rw [← mul_assoc (Z^2),← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (clip_diff hz (hU i hi).1 (hU j hj).1 (hU i hi).2.2 (hU j hj).2.2)
      (zeroEntry_bound hP hq (hv _ hq') (hU i hi).1 hW hβ M j) (abs_nonneg _)
      (by positivity)).trans_eq (by unfold B; ring)
  rw [add_comm,← sub_le_iff_le_add]
  unfold zeroPart
  simp only [mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ _q ∈ V, ∑ i ∈ U, ∑ j ∈ U, B/Z*((τ i*τ j)^2/(i.lcm j:ℝ)) :=
      sum_le_sum fun q hq' => sum_le_sum fun i hi => sum_le_sum (hrow q hq' i hi)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      simp only [← mul_sum]
      exact mul_le_mul hvc (mul_le_mul_of_nonneg_left (lcm_square_cost hx hU') (by positivity))
        (by positivity) (by positivity)
theorem log_control {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ log x)
    {m : ℕ} (hm : 1 ≤ m) (hmm : (m:ℝ) ≤ 2*x) :
    1+log m ≤ 40*log x ∧ ((Nat.log2 m+1:ℕ):ℝ) ≤ 40*log x ∧
      commonLogCost 1 m ≤ 40*log x := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have h₂ : 1/2 < log 2 := by linarith only [log_two_gt_d9]
  have ht := log_le_log (by norm_num : (0:ℝ) < 2) hx
  have h₁ : log m ≤ 2*log x := by
    have hh := log_le_log hm₀ hmm
    rw [log_mul (by norm_num) hx₀.ne'] at hh
    linarith only [hh,ht]
  have hpow : (2:ℝ)^(Nat.log2 m) ≤ m := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
  have hlt := (log_le_log (by positivity) hpow).trans h₁
  rw [log_pow] at hlt
  refine ⟨by linarith only [h₁,hl],?_,?_⟩
  · push_cast
    linarith only [hl,hlt,mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (Nat.log2 m))]
  · have h : log ((1:ℝ)*(2*m)^2)/log 2 ≤ 12*log x := by
      rw [div_le_iff₀ (by linarith only [h₂] : 0 < log 2),one_mul,log_pow,log_mul (by norm_num) hm₀.ne',
        Nat.cast_ofNat]
      linarith only [ht,h₁,mul_le_mul_of_nonneg_left h₂.le (by linarith only [hl] : 0 ≤ log x)]
    unfold commonLogCost
    rw [Nat.cast_one]
    linarith only [h,hl]
def SmallChars (x ν : ℝ) (β : ℕ → ℝ) (B : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (log x)^B → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ‖∑ n ∈ fullLevelShortSupport x ν, (β n:ℂ)*χ (n:ZMod q)‖ ≤ x^ν/(log x)^(2*B+1)
section
theorem unit_zero (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {ν M W : ℝ} {Q : ℕ} {U V : Finset ℕ} {f : ℕ → ℝ},
      1/1000 ≤ ν → ν ≤ 1/2 → 1 ≤ Q → (Q:ℝ) ≤ x^(ν-δ) →
      U ⊆ Icc 1 ⌊x⌋₊ → V ⊆ Icc Q (2*Q) → (∀ i ∈ U, |f i| ≤ 1) →
      ∀ β : ℕ → ℝ, SmallChars x ν β (A+7) →
      let P := fullLevelShortSupport x ν
      1 ≤ W → (∀ n ∈ P, |β n| ≤ W) →
      zeroPart M P U V β f ≤ W^2*(144*40^7*(|M*dyadicCutoffMass|/Q)*(x^ν)^2/(log x)^A) := by
  let B := A+7
  let K : ℝ := 1
  have hK : 0 < K := zero_lt_one
  filter_upwards [eventually_fullLevelZeroGcd_scale B hδ,
    eventually_roughOrdered_integerCutoff (2*B+2),eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (40:ℝ),tendsto_log_atTop.eventually_ge_atTop K]
    with x hSep hZ hx hl₄ hk
  intro ν M W Q U V f hν hν' hQ hQ' hU hV hf β hsmall P hW hβ
  let L := log x
  let Y := x^ν
  let J := L^B
  let E := 40*L
  let G := ⌈J⌉₊
  let D := 2*Q*G
  let N := ⌊2*Y⌋₊
  let z := ⌈roughSiftingThreshold x⌉₊-1
  let S := K*Y/L^(2*B+1)
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl : 1 ≤ L := by unfold L; linarith only [hl₄]
  have hl₀ := zero_lt_one.trans_le hl
  have hy : 1 ≤ Y := one_le_rpow hx₁ (by linarith only [hν])
  have hy₀ := zero_lt_one.trans_le hy
  have hy' : Y ≤ x := (rpow_le_rpow_of_exponent_le hx₁
    (by linarith only [hν'] : ν ≤ 1)).trans_eq (rpow_one x)
  have hN : Y ≤ (N:ℝ) := by
    unfold N
    linarith only [Nat.lt_floor_add_one (2*Y),hy]
  have hN' : (N:ℝ) ≤ 2*Y := Nat.floor_le (by positivity)
  obtain ⟨hj,hg,hd⟩ := hSep ν (ν-δ) N Q (by linarith) hQ' hN
  have hj₀ : 0 < J := zero_lt_one.trans_le hj
  have hg₀ : 1 ≤ G := by exact_mod_cast hj.trans hg
  have hd₁ : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) hQ) hg₀
  have hd₂ : (D:ℝ) ≤ 2*x :=
    (le_mul_of_one_le_right (Nat.cast_nonneg D) hj).trans
      (hd.trans (hN'.trans (mul_le_mul_of_nonneg_left hy' (by norm_num))))
  have hg₂ : (G:ℝ) ≤ 2*x := (Nat.cast_le.mpr
    (show G ≤ D by unfold D; exact Nat.le_mul_of_pos_left _ (by omega))).trans hd₂
  have ht : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx₁)
  have ht' : (⌊x⌋₊:ℝ) ≤ 2*x := (Nat.floor_le hx₀.le).trans (by linarith only [hx])
  obtain ⟨hd₃,hd₄,hd₅⟩ := log_control hx hl hd₁ hd₂
  obtain ⟨ht₃,ht₄,_⟩ := log_control hx hl ht ht'
  have hg₃ := (log_control hx hl hg₀ hg₂).1
  have ht₅ : ((Nat.log2 ⌊x⌋₊):ℝ) ≤ E := by
    push_cast at ht₄
    unfold E L
    linarith only [ht₄]
  have he : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by norm_num) hl
  have hcut : J*E*J ≤ (z:ℝ) := by
    calc
      _ ≤ L^B*(L*L)*L^B := by
        unfold J E
        have h : 40 ≤ L := hl₄
        gcongr
      _ = L^(2*B+2) := by rw [pow_add,two_mul,pow_add]; ring
      _ ≤ _ := hZ.2.1
  have hs : J*S ≤ (N:ℝ)/J := by
    rw [le_div_iff₀ hj₀]
    have hp : L^(2*B+1) = J^2*L := by
      unfold J
      rw [pow_succ,two_mul,pow_add,sq]
    unfold S
    rw [hp]
    calc
      _ = K*Y/L := by field_simp
      _ ≤ Y := (div_le_iff₀ hl₀).mpr
        ((mul_le_mul_of_nonneg_right hk hy₀.le).trans_eq (mul_comm _ _))
      _ ≤ _ := hN
  have hP : P ⊆ Icc 1 N := filter_subset _ _
  have hr (n : ℕ) (hn : n ∈ P) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : z ≤ p :=
    ((hZ.2.2.2 p).mpr (roughSiftingThreshold_le_prime_of_coprime
      (mem_filter.mp hn).2.2.2 hp hd)).le
  have hsw (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ J)
      (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
      ‖∑ n ∈ P, (β n:ℂ)*χ (n:ZMod q)‖ ≤ W*S :=
    (show ‖∑ n ∈ P, (β n:ℂ)*χ (n:ZMod q)‖ ≤ S by
      simpa only [S,K,one_mul,Y,L,J,B,P] using hsmall q hq hq' χ hχ).trans
      (le_mul_of_one_le_left (by positivity) hW)
  have hz := originalLowTailZero_le_characterSW M N Q ⌊x⌋₊ G z hQ hg₀ hZ.1 P U V hP hU hV β f
    (zero_lt_one.trans_le hW) hj₀ hβ hf hr hsw
  have hc := fullLevelZeroModeCost_le N Q ⌊x⌋₊ G z M J S E J hQ ht he hj le_rfl hg hcut
    (by unfold S; positivity) hs ht₃ ht₅ hg₃ hd hd₃ hd₄ hd₅
  refine hz.trans (mul_le_mul_of_nonneg_left (hc.trans ?_) (sq_nonneg W))
  calc
    _ ≤ 36*E^7*(|M*dyadicCutoffMass|/(Q:ℝ))*((2*Y)^2/J) := by
      have he₀ := zero_lt_one.trans_le he
      gcongr
    _ = _ := by
      unfold E J B L Y
      rw [pow_add]
      field_simp
      <;> ring
end
def ZeroCost := (144*40^7+24*3^64)*|dyadicCutoffMass|
theorem zeroCost_nn : 0 ≤ ZeroCost := by unfold ZeroCost; positivity
set_option maxRecDepth 5500 in
theorem clip_price {M Y x Q F W : ℝ} (A : ℕ) (hx : 1 ≤ x) (hl : 1 ≤ log x)
    (hm : 0 < M) (hy : 0 < Y) (he : M*Y = x) (hq : 0 < Q) (hqy : Q ≤ Y)
    (hf : 0 ≤ F) (hf' : F ≤ 2*Y) :
    let Z := (log x)^(A+64)
    Z^2*(W^2*(144*40^7*(|M*dyadicCutoffMass|/Q)*Y^2/(log x)^(A+2*(A+64))))+
      2*Q*((|M*dyadicCutoffMass|/Q*(2*(F/Q+1)*F*W^2))/Z*(1+log (x^2))^64) ≤
        W^2*(ZeroCost*(x*Y/Q)/(log x)^A) := by
  intro Z
  have hl₀ := zero_lt_one.trans_le hl
  have hz : 0 < Z := by unfold Z; positivity
  have h₁ : F/Q+1 ≤ 3*Y/Q := by
    rw [show F/Q+1 = (F+Q)/Q by field_simp]
    exact div_le_div_of_nonneg_right (by linarith only [hf',hqy]) hq.le
  have h₂ : 0 ≤ 1+log (x^2) := add_nonneg zero_le_one (log_nonneg (one_le_pow₀ hx))
  have h₃ : 1+log (x^2) ≤ 3*log x := by rw [log_pow,Nat.cast_ofNat]; linarith only [hl]
  calc
    _ ≤ Z^2*(W^2*(144*40^7*(|M*dyadicCutoffMass|/Q)*Y^2/(log x)^(A+2*(A+64))))+
      2*Q*((|M*dyadicCutoffMass|/Q*(2*(3*Y/Q)*(2*Y)*W^2))/Z*(3*log x)^64) := by
      refine add_le_add le_rfl ?_
      gcongr
    _ = _ := by
      rw [abs_mul,abs_of_pos hm,pow_add (log x) A (2*(A+64)),two_mul (A+64),
        pow_add (log x) (A+64) (A+64)]
      change Z^2*(W^2*(144*40^7*(M*|dyadicCutoffMass|/Q)*Y^2/((log x)^A*(Z*Z))))+
        2*Q*((M*|dyadicCutoffMass|/Q*(2*(3*Y/Q)*(2*Y)*W^2))/Z*(3*log x)^64) = _
      unfold Z ZeroCost
      rw [pow_add (log x) A 64]
      rw [show x*Y/Q = M*Y*Y/Q by rw [he] ]
      field_simp
      <;> ring
section
theorem eventually_zero (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {ν W : ℝ} {Q : ℕ} {U V : Finset ℕ} {f : ℕ → ℝ},
      1/1000 ≤ ν → ν ≤ 1/2 → 1 ≤ Q → (Q:ℝ) ≤ x^(ν-δ) →
      U ⊆ Icc 1 ⌊x⌋₊ → V ⊆ Icc Q (2*Q) → (∀ i ∈ U, |f i| ≤ τ i) →
      ∀ β : ℕ → ℝ, SmallChars x ν β (A+2*(A+64)+7) →
      let P := fullLevelShortSupport x ν
      1 ≤ W → (∀ n ∈ P, |β n| ≤ W) →
      zeroPart (x^(1-ν)) P U V β f ≤ W^2*(ZeroCost*(x*x^ν/Q)/(log x)^A) := by
  filter_upwards [unit_zero (A+2*(A+64)) hδ,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hz hx hl
  intro ν W Q U V f hν hν' hQ hQ' hU hV hf β hsmall P hW hβ
  let M := x^(1-ν)
  let Z := (log x)^(A+64)
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hZ : 0 < Z := by unfold Z; positivity
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hm : 0 < M := by unfold M; positivity
  have hq' : (Q:ℝ) ≤ x^ν := hQ'.trans (rpow_le_rpow_of_exponent_le hx.le (by linarith only [hδ]))
  have he : M*x^ν = x := by unfold M; rw [← rpow_add hx₀,sub_add_cancel,rpow_one]
  have hp : P ⊆ Icc 1 ⌊2*x^ν⌋₊ := filter_subset _ _
  have hu (i : ℕ) (hi : i ∈ U) : 0 < i ∧ (i:ℝ) ≤ x ∧ |f i| ≤ τ i := by
    obtain ⟨hi₀,hi'⟩ := mem_Icc.mp (hU hi)
    exact ⟨hi₀,(Nat.cast_le.mpr hi').trans (Nat.floor_le hx₀.le),hf _ hi⟩
  have hv (q : ℕ) (h : q ∈ V) : (Q:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*Q := by
    exact_mod_cast mem_Icc.mp (hV h)
  have hvc := card_scale (by positivity : 0 ≤ 2*(Q:ℝ))
    (fun q h => ⟨Nat.cast_pos.mp (hq.trans_le (hv q h).1),(hv q h).2⟩)
  have h₁ := zero_clip M hp hx.le hu hq (fun _ h => (hv _ h).1)
    hvc (zero_le_one.trans hW) hβ hZ
  have h₂ := hz (M := M) hν hν' hQ hQ' hU hV (fun i h => clip_bound hZ (hf i h))
    β hsmall hW hβ
  exact (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (sq_nonneg Z)) le_rfl)).trans
    (clip_price A hx.le hl hm (rpow_pos_of_pos hx₀ _) he hq hq' (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)))
end
end H1Tail.TypeIII.CommonShort
end
end
/- H1CommonSigned -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Tail.TypeIII.CommonShort
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.Unmarked H1Tail.Flow.PrimeBox
open H1Tail.TypeIII.FreePair
open TwinH2.CharacterBilinear TwinH2.Linnik
open TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open LowBV
theorem mass_bound {P : Finset ℕ} {β : ℕ → ℝ} {W : ℝ}
    (hw : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) (d : ℕ) :
    |coprimeMass P β d| ≤ P.card*W := by
  unfold coprimeMass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun n hn => ?_
  split
  · exact hβ n hn
  · rwa [abs_zero]
theorem totient_inv {d : ℕ} (hd : 0 < d) :
    1/(d.totient:ℝ) ≤ τ d/d := by
  have hh : d ≤ d.totient*d.divisors.card := by
    simpa only [fouvryTau_two] using le_totient_mul_fouvryTau_two d
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)) (Nat.cast_pos.mpr hd),
    one_mul,mul_comm]
  unfold τ
  exact_mod_cast hh
def costUV (P : Finset ℕ) (β a : ℕ → ℝ) (d e : ℕ) :=
  |uModulusCoefficient P β a d e| *τ (d*e) +
    2*(|vModulusCoefficient P β a d e| *coprimeMass P (fun n => |β n|) d*τ e)
theorem costUV_bound {P : Finset ℕ} {β a : ℕ → ℝ} {W K : ℝ} {d e : ℕ}
    (hw : 0 ≤ W) (hk : 0 ≤ K) (hβ : ∀ n ∈ P, |β n| ≤ W)
    (hd : 0 < d) (he : 0 < e)
    (had : |a d| ≤ K) (hae : |a e| ≤ K) (ht : τ e ≤ K) (htu : τ (d*e) ≤ K) :
    costUV P β a d e ≤ (3*K^4*((P.card:ℝ)*W)^2)/e := by
  let A := P.card*W
  have ha : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hw
  have hp : 1/(d.totient:ℝ) ≤ 1 := by
    exact div_le_self zero_le_one (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hd))
  have hq := (totient_inv he).trans (div_le_div_of_nonneg_right ht (Nat.cast_nonneg e))
  have hm (j : ℕ) : |coprimeMass P β j| ≤ A := mass_bound hw hβ j
  have hm' : coprimeMass P (fun n => |β n|) d ≤ A := (le_abs_self _).trans
    (mass_bound hw (fun n h => by simpa only [abs_abs] using hβ _ h) d)
  have hm₀ : 0 ≤ coprimeMass P (fun n => |β n|) d := by
    unfold coprimeMass
    exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hu : |uModulusCoefficient P β a d e| ≤ (K*K*1*(K/e))*A*A := by
    calc
      _ = (|a d| * |a e| *(1/(d.totient:ℝ))*(1/(e.totient:ℝ)))*
          |coprimeMass P β d| * |coprimeMass P β e| := by
        simp only [uModulusCoefficient,abs_mul,abs_div,Nat.abs_cast]
        ring
      _ ≤ _ := by
        have h₁ := hm d
        have h₂ := hm e
        gcongr
  have hv : |vModulusCoefficient P β a d e| ≤ K*K*(K/e)*A := by
    calc
      _ = |a d| * |a e| *(1/(e.totient:ℝ))*|coprimeMass P β e| := by
        simp only [vModulusCoefficient,abs_mul,abs_div,Nat.abs_cast]
        ring
      _ ≤ _ := by
        have h₁ := hm e
        gcongr
  refine (add_le_add (mul_le_mul hu htu (τ_nn _) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hv hm' hm₀ (by positivity)) ht
      (τ_nn _) (by positivity)) zero_le_two)).trans_eq ?_
  unfold A
  ring
def principal (P U : Finset ℕ) (β f : ℕ → ℝ) (q : ℕ) :=
  smoothUErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2) +
    2*smoothVErrorEnvelope P (U.image (q*·)) β (fun d => f (d/q)) (-2)
theorem sum_reciprocal {U : Finset ℕ} {x : ℝ} {q : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    (hu : U ⊆ Icc 1 ⌊x⌋₊) {D : Finset ℕ} (hd : D ⊆ U.image (q*·)) :
    (∑ e ∈ D, 1/(e:ℝ)) ≤ (1+log x)/q := by
  have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hx)
  have hlog := log_le_log (Nat.cast_pos.mpr h : (0:ℝ) < ⌊x⌋₊) (Nat.floor_le (zero_le_one.trans hx))
  have hi : Function.Injective (q*·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h
  calc
    _ ≤ ∑ e ∈ U.image (q*·), 1/(e:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)
    _ = (∑ i ∈ U, 1/(i:ℝ))/q := by
      rw [sum_image hi.injOn,sum_div]
      exact sum_congr rfl fun i _ => by rw [Nat.cast_mul]; ring
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans
        ((common_harmonic_sum_le _).trans (add_le_add le_rfl hlog))
theorem principal_row {P U : Finset ℕ} {β f : ℕ → ℝ} {x K W R Q : ℝ} {q : ℕ}
    (hx : 1 ≤ x) (hk : 0 ≤ K) (hw : 0 ≤ W) (hr : 0 ≤ R) (hq : 0 < Q) (hq' : Q ≤ q)
    (hβ : ∀ n ∈ P, |β n| ≤ W) (hU : U ⊆ Icc 1 ⌊x⌋₊)
    (hu : ∀ i ∈ U, (i:ℝ) ≤ R ∧ (q:ℝ)*i ≤ 2*x ∧ |f i| ≤ τ i)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 4*x^2 → τ n ≤ K) :
    principal P U β f q ≤ R*(3*K^4*((P.card:ℝ)*W)^2*((1+log x)/Q)) := by
  let D := reducedModuli (U.image (q*·)) (-2)
  let a (d : ℕ) := f (d/q)
  have hq₀ := Nat.cast_pos.mp (hq.trans_le hq')
  have hx₀ := zero_lt_one.trans_le hx
  have hxx : 2*x ≤ 4*x^2 := by nlinarith only [hx]
  have hd : D ⊆ U.image (q*·) := filter_subset _ _
  have hD (d : ℕ) (h : d ∈ D) : 0 < d ∧ (d:ℝ) ≤ 2*x ∧ |a d| ≤ K ∧ τ d ≤ K := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hd h)
    have hi₀ := (mem_Icc.mp (hU hi)).1
    have hp := Nat.mul_pos hq₀ hi₀
    have hb : ((q*i:ℕ):ℝ) ≤ 2*x := by rw [Nat.cast_mul]; exact (hu i hi).2.1
    have hτ := ht _ hp (hb.trans hxx)
    refine ⟨hp,hb,?_,hτ⟩
    unfold a
    rw [Nat.mul_div_cancel_left _ hq₀]
    exact (hu _ hi).2.2.trans ((τ_dvd hp (dvd_mul_left _ _)).trans hτ)
  have hcard : (D.card:ℝ) ≤ R := (Nat.cast_le.mpr ((card_le_card hd).trans card_image_le)).trans
    (card_scale hr fun i hi => ⟨(mem_Icc.mp (hU hi)).1,(hu _ hi).1⟩)
  have hrec := (sum_reciprocal hx hq₀ hU hd).trans
    (div_le_div_of_nonneg_left (add_nonneg zero_le_one (log_nonneg hx)) hq hq')
  have hTerm (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      costUV P β a d e ≤ (3*K^4*((P.card:ℝ)*W)^2)*(1/(e:ℝ)) := by
    obtain ⟨hd₀,hd',had,_⟩ := hD d hd
    obtain ⟨he₀,he',hae,hτ⟩ := hD e he
    have hde : ((d*e:ℕ):ℝ) ≤ 4*x^2 := by
      rw [Nat.cast_mul]
      exact (mul_le_mul hd' he' (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    exact (costUV_bound hw hk hβ hd₀ he₀ had hae hτ (ht _ (Nat.mul_pos hd₀ he₀) hde)).trans_eq
      (by ring)
  have he : principal P U β f q = ∑ d ∈ D, ∑ e ∈ D, costUV P β a d e := by
    simp only [principal,smoothUErrorEnvelope,smoothVErrorEnvelope,D,costUV,a,τ,mul_sum,
      sum_add_distrib]
  rw [he]
  calc
    _ ≤ ∑ _d ∈ D, ∑ e ∈ D, (3*K^4*((P.card:ℝ)*W)^2)*(1/(e:ℝ)) :=
       sum_le_sum fun d hd => sum_le_sum (hTerm d hd)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_sum]
      exact mul_le_mul hcard (mul_le_mul_of_nonneg_left hrec (by positivity))
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) hr
theorem principal_all {P U V : Finset ℕ} {β f : ℕ → ℝ} {x K W R Q Y : ℝ}
    (hx : 1 ≤ x) (hk : 0 ≤ K) (hw : 0 ≤ W) (hr : 0 ≤ R) (hq : 0 < Q)
    (hβ : ∀ n ∈ P, |β n| ≤ W) (hp : (P.card:ℝ) ≤ 2*Y) (hU : U ⊆ Icc 1 ⌊x⌋₊)
    (hu : ∀ i ∈ U, (i:ℝ) ≤ R ∧ Q*i ≤ x ∧ |f i| ≤ τ i)
    (hv : ∀ q ∈ V, Q ≤ q ∧ (q:ℝ) ≤ 2*Q)
    (ht : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 4*x^2 → τ n ≤ K) :
    (∑ q ∈ V, principal P U β f q) ≤ 24*W^2*R*Y^2*(K^4*(1+log x)) := by
  have hlog := log_nonneg hx
  have hvc := card_scale (by positivity : 0 ≤ 2*Q)
    (fun q h => ⟨Nat.cast_pos.mp (hq.trans_le (hv q h).1),(hv q h).2⟩)
  calc
    _ ≤ ∑ _q ∈ V, R*(3*K^4*((P.card:ℝ)*W)^2*((1+log x)/Q)) := by
      refine sum_le_sum fun q hq' =>
        principal_row hx hk hw hr hq (hv q hq').1 hβ hU ?_ ht
      intro i hi
      refine ⟨(hu i hi).1,?_,(hu i hi).2.2⟩
      exact (mul_le_mul_of_nonneg_right (hv q hq').2 (Nat.cast_nonneg i)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hu i hi).2.1 zero_le_two)
    _ ≤ 2*Q*(R*(3*K^4*(2*Y*W)^2*((1+log x)/Q))) := by
      rw [sum_const,nsmul_eq_mul]
      gcongr
    _ = _ := by field_simp; ring
theorem divisor_log_room (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ {x : ℝ}, 1 < x → ∃ K > (0:ℝ),
      (∀ n : ℕ, 0 < n → (n:ℝ) ≤ 4*x^2 → τ n ≤ K) ∧
      K^4*(1+log x) ≤ C*x^δ/(log x)^A := by
  obtain ⟨C,hC,h⟩ := fouvryTau_log_rpow_of_cap 2 (A+1) (A := 1) (ε := δ/4)
    (K := 4) (d := 2) zero_lt_one (by positivity) (by norm_num) (by norm_num)
  refine ⟨C^4,by positivity,?_⟩
  intro x hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  let D := (1+log x)^(A+1)
  let K := C*x^(δ/4)/D
  have hd : 0 < D := by unfold D; positivity
  have hd' : 1 ≤ D := one_le_pow₀ (le_add_of_nonneg_right hl.le)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_,?_⟩
  · intro n hn hnx
    rw [show K = C*x^(δ/4)/D from rfl,le_div_iff₀ hd]
    simpa only [τ,D,fouvryTau_two,rpow_one] using h hx.le hn
      (by simpa only [rpow_two] using hnx)
  have hscale : (x^(δ/4))^4 = x^δ := by
    rw [← rpow_mul_natCast hx₀.le,show δ/4*((4:ℕ):ℝ) = δ by push_cast; ring]
  have hp : (1+log x)*(log x)^A ≤ D^4 := by
    refine le_trans ?_ (le_self_pow₀ hd' (by decide : (4:ℕ) ≠ 0))
    unfold D
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
      (le_add_of_nonneg_left zero_le_one) _) (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (log x)^A),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ K^4)).trans_eq ?_
  rw [← mul_pow,show K*D = C*x^(δ/4) from div_mul_cancel₀ _ hd.ne',mul_pow,hscale]
theorem principal_decay (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ {x ν W Q : ℝ} {P U V : Finset ℕ} {β f : ℕ → ℝ},
      1 < x → 0 ≤ ν → 0 < Q → 0 ≤ W →
      (∀ n ∈ P, |β n| ≤ W) → (P.card:ℝ) ≤ 2*x^ν → U ⊆ Icc 1 ⌊x⌋₊ →
      (∀ i ∈ U, Q*i ≤ x^(1-ν-δ) ∧ |f i| ≤ τ i) →
      (∀ q ∈ V, Q ≤ q ∧ (q:ℝ) ≤ 2*Q) →
      (∑ q ∈ V, principal P U β f q) ≤ W^2*(C*(x*x^ν/Q)/(log x)^A) := by
  obtain ⟨C,hC,h⟩ := divisor_log_room A hδ
  refine ⟨24*C,by positivity,?_⟩
  intro x ν W Q P U V β f hx hv hq hw hβ hp hU hu hv'
  obtain ⟨K,hk,ht,hcost⟩ := h hx
  have hx₀ := zero_lt_one.trans hx
  let R := x^(1-ν-δ)/Q
  have hr : 0 < R := by unfold R; positivity
  have hsmall : x^(1-ν-δ) ≤ x := (rpow_le_rpow_of_exponent_le hx.le
    (by linarith only [hv,hδ] : 1-ν-δ ≤ 1)).trans_eq (rpow_one x)
  have hu' (i : ℕ) (hi : i ∈ U) : (i:ℝ) ≤ R ∧ Q*i ≤ x ∧ |f i| ≤ τ i := by
    obtain ⟨hi',hf⟩ := hu i hi
    exact ⟨(le_div_iff₀ hq).mpr ((mul_comm _ _).trans_le hi'),hi'.trans hsmall,hf⟩
  have hstep : x^(1-ν-δ)*x^δ*x^ν = x := by
    rw [← rpow_add hx₀,← rpow_add hx₀,sub_add_cancel,sub_add_cancel,rpow_one]
  refine (principal_all hx.le hk.le hw hr.le hq hβ hp hU hu' hv' ht).trans
    ((mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 24*W^2*R*(x^ν)^2)).trans_eq ?_)
  calc
    _ = W^2*(24*C*((x^(1-ν-δ)*x^δ*x^ν)*x^ν/Q)/(log x)^A) := by unfold R; ring
    _ = _ := by rw [hstep]
section
theorem eventually_energy (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {ν W : ℝ} {Q : ℕ} {U V : Finset ℕ} {f : ℕ → ℝ},
      1/1000 ≤ ν → ν ≤ 1/2 → 1 ≤ Q → (Q:ℝ) ≤ x^(ν-δ) →
      (∀ i ∈ U, 0 < i ∧ (Q:ℝ)*i ≤ x^(1-ν-δ) ∧ |f i| ≤ τ i) →
      V ⊆ Icc Q (2*Q) → (∀ q ∈ V, ∀ i ∈ U, Int.gcd (-2) (q*i) = 1) →
      ∀ β : ℕ → ℝ, SmallChars x ν β (A+2*(A+64)+7) →
      let P := fullLevelShortSupport x ν
      1 ≤ W → (∀ n ∈ P, |β n| ≤ W) →
      (bfiCellSum P U V (separate (x^(1-ν)) β f)).re ≤ W^2*(x*x^ν/Q/(log x)^A) →
      (∑ q ∈ V, lowTailSmoothSquare (x^(1-ν)) P (U.image (q*·)) β (fun d => f (d/q)) (-2)) ≤
        W^2*(C*(x*x^ν/Q)/(log x)^A) := by
  obtain ⟨D,hD,hsq⟩ := lowTailCommonSmoothSquare_le_fourier_zero
  obtain ⟨K,hK,hpr⟩ := principal_decay A hδ
  have hlc := logCost_pos
  have hzc := zeroCost_nn
  refine ⟨1+LogCost+ZeroCost+D*K,by positivity,?_⟩
  filter_upwards [eventually_shared A hδ,eventually_zero A hδ,eventually_gt_atTop (1:ℝ)]
    with x hs hz hx
  intro ν W Q U V f hν hν' hQ hQ' hu hV hred β hsmall P hW hβ hsep
  have hx₀ := zero_lt_one.trans hx
  have hv : 0 ≤ ν := by linarith only [hν]
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hq₁ : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hv' (q : ℕ) (h : q ∈ V) : (Q:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*Q := by
    exact_mod_cast mem_Icc.mp (hV h)
  have hi (i : ℕ) (h : i ∈ U) : (i:ℝ) ≤ x := by
    refine (le_mul_of_one_le_left (Nat.cast_nonneg _) hq₁).trans (((hu i h).2.1).trans ?_)
    exact (rpow_le_rpow_of_exponent_le hx.le
      (by linarith only [hv,hδ] : 1-ν-δ ≤ 1)).trans_eq (rpow_one x)
  have hU : U ⊆ Icc 1 ⌊x⌋₊ := fun i h => mem_Icc.mpr ⟨(hu _ h).1,Nat.le_floor (hi i h)⟩
  have hp (n : ℕ) (hn : n ∈ P) : 1 < n :=
    Nat.one_lt_cast.mp ((one_le_rpow hx.le hv).trans_lt (mem_filter.mp hn).2.1)
  have hpc : (P.card:ℝ) ≤ 2*x^ν := card_scale (by positivity)
    (fun n h => ⟨Nat.zero_lt_of_lt (hp n h),(mem_filter.mp h).2.2.1⟩)
  have h₁ := hs hv hν' hq hQ' (Subset.refl P) hβ
    (V := V) (U := U) (f := f)
    (fun i h => ⟨(hu i h).1,(hi i h).trans (le_self_pow₀ hx.le (by decide)),(hu i h).2.2⟩) hv'
  have h₂ := hz hν hν' hQ hQ' hU hV (fun i h => (hu i h).2.2) β hsmall hW hβ
  have h₃ := hpr hx hv hq (zero_le_one.trans hW) hβ hpc hU (fun i h => (hu i h).2) hv'
  have h := hsq (x^(1-ν)) (by positivity) P U V β f (-2)
    (fun q h => Nat.cast_pos.mp (hq.trans_le (hv' q h).1)) (fun i h => (hu i h).1) hred
  change _ ≤ (bfiCellSum P U V (lowTailPoissonBoxKernel (x^(1-ν)) β f)).re +
    zeroPart (x^(1-ν)) P U V β f + D * ∑ q ∈ V, principal P U β f q at h
  rw [decomposition hp U V,Complex.add_re] at h
  refine h.trans ((add_le_add (add_le_add (add_le_add hsep ((le_abs_self _).trans h₁)) h₂)
    (mul_le_mul_of_nonneg_left h₃ hD.le)).trans_eq ?_)
  ring
end
theorem sq_weight {T : Finset ℕ} {M W : ℝ} {α : ℕ → ℝ} (hm : 0 ≤ M) (hw : 0 ≤ W)
    (ht : ∀ m ∈ T, 0 < m ∧ (m:ℝ) ≤ 2*M) (ha : ∀ m ∈ T, |α m| ≤ W) :
    (∑ m ∈ T, α m^2) ≤ 2*M*W^2 := by
  refine (sum_le_card_nsmul T (fun m => α m^2) (W^2) (fun m h =>
    sq_le_sq.mpr ((ha m h).trans_eq (abs_of_nonneg hw).symm))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_scale (by positivity) ht) (sq_nonneg W)
theorem signed_price (A : ℕ) {x ν W C Q : ℝ}
    (hx : 1 < x) (hq : 0 < Q) :
    (2*Q*(2*x^(1-ν)*W^2))*(W^2*(C*(x*x^ν/Q)/(log x)^(2*A))) ≤
      ((C+1)*W^2*x/(log x)^A)^2 := by
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have he : x^(1-ν)*x^ν = x := by rw [← rpow_add hx₀,sub_add_cancel,rpow_one]
  calc
    _ = 4*C*(W^2*x/(log x)^A)^2 := by
      rw [show 2*A = A*2 by omega,pow_mul]
      calc
        _ = 4*C*W^4*x*(x^(1-ν)*x^ν)/((log x)^A)^2 := by field_simp; ring
        _ = _ := by rw [he]; ring
    _ ≤ (C+1)^2*(W^2*x/(log x)^A)^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (C-1)]) (sq_nonneg _)
    _ = _ := by ring
section
theorem eventually_signed (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {ν W : ℝ} {Q : ℕ} {U V T : Finset ℕ} {f ρ α : ℕ → ℝ},
      1/1000 ≤ ν → ν ≤ 1/2 → 1 ≤ Q → (Q:ℝ) ≤ x^(ν-δ) →
      (∀ i ∈ U, 0 < i ∧ (Q:ℝ)*i ≤ x^(1-ν-δ) ∧ |f i| ≤ τ i) →
      V ⊆ Icc Q (2*Q) → (∀ q ∈ V, ∀ i ∈ U, Int.gcd (-2) (q*i) = 1) →
      (∀ q ∈ V, |ρ q| ≤ 1) →
      (∀ m ∈ T, x^(1-ν) ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*x^(1-ν)) →
      ∀ β : ℕ → ℝ, SmallChars x ν β (2*A+2*(2*A+64)+7) →
      let P := fullLevelShortSupport x ν
      1 ≤ W → (∀ m ∈ T, |α m| ≤ W) → (∀ n ∈ P, |β n| ≤ W) →
      (bfiCellSum P U V (separate (x^(1-ν)) β f)).re ≤ W^2*(x*x^ν/Q/(log x)^(2*A)) →
      |∑ q ∈ V, ρ q*signedError T P (U.image (q*·)) α β (fun d => f (d/q)) (-2)| ≤
        C*W^2*x/(log x)^A := by
  obtain ⟨C,hC,he⟩ := eventually_energy (2*A) hδ
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with x he hx
  intro ν W Q U V T f ρ α hν hν' hQ hQ' hu hV hred hρ hT β hsmall P hW hα hβ hsep
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hm : 0 < x^(1-ν) := by positivity
  have hw := zero_le_one.trans hW
  have ht (m : ℕ) (h : m ∈ T) : scaledDyadicCutoff (x^(1-ν)) m = 1 :=
    scaledDyadicCutoff_eq_one hm (hT m h)
  have hcs := lowTailSignedError_sq_le_commonSmoothSquare (x^(1-ν)) V T P U ρ α β f (-2)
    (fun m h => scaledDyadicCutoff_mem_natSupport hm m (by rw [ht m h]; exact one_ne_zero))
    (fun m _ => scaledDyadicCutoff_nonneg _ _) (fun m h => (ht m h).ge)
  have hv (q : ℕ) (h : q ∈ V) : 0 < q ∧ (q:ℝ) ≤ 2*Q :=
    ⟨hQ.trans (mem_Icc.mp (hV h)).1,by exact_mod_cast (mem_Icc.mp (hV h)).2⟩
  have hrv := sq_weight hq.le zero_le_one hv hρ
  rw [one_pow,mul_one] at hrv
  have hlv := sq_weight hm.le hw (fun m h =>
    ⟨Nat.cast_pos.mp (hm.trans_le (hT m h).1),(hT m h).2⟩) hα
  have henergy := he hν hν' hQ hQ' hu hV hred β hsmall hW hβ hsep
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (C+1)*W^2*x/(log x)^A),sq_abs]
  refine hcs.trans ((mul_le_mul_of_nonneg_left henergy
    (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))).trans ?_)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hrv hlv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by positivity)).trans
    (signed_price A hx hq)
end
end H1Tail.TypeIII.CommonShort
end
end

open Filter Finset Real H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform ComplexConjugate
namespace H1FiniteRemainder
noncomputable section
open H1Tail.TypeIII.CommonShort

def error (M : ℝ) (d e n k : ℕ) : ℝ :=
  if (n ≠ k ∧ n.Coprime k) ∧ n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k then
    (∑ m ∈ Icc 0 ⌈3*M⌉₊, if Int.ModEq d ((m:ℤ)*n) (-2) ∧ Int.ModEq e ((m:ℤ)*k) (-2)
     then dyadicBump (m/M) else 0) -
      M/(d.lcm e:ℝ)*(𝓕 (fun y : ℝ => (dyadicBump y:ℂ)) 0).re
  else 0

theorem mass :
    (𝓕 (fun y : ℝ => (dyadicBump y:ℂ)) 0).re = dyadicCutoffMass := by
  rw [dyadicCutoffMass,SchwartzMap.fourier_coe]
  rfl

theorem entry {M : ℝ} (hm : 0 < M) (β f : ℕ → ℝ) (q i j n k : ℕ)
    (hi : 0 < q*i) (hj : 0 < q*j) :
    (separate M β f q i j n k).re =
      β n*β k*f i*f j*error M (q*i) (q*j) n k := by
  by_cases hu : n ≠ k ∧ n.Coprime k
  · by_cases hv : WCompatible (q*i) (q*j) n k
    · have hv' := hv
      unfold WCompatible at hv'
      have ht := productProgressionWeight_eq_main_add_fourier hm (-2) hi.ne' hj.ne' hv
      rw [separate,if_pos hu,lowTailPoissonBoxKernel,if_pos hv,error,if_pos (And.intro hu hv'),mass]
      simp only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact congrArg (β n*β k*f i*f j*·) (eq_sub_of_add_eq' ht.symm)
    · have hv' := hv
      unfold WCompatible at hv'
      rw [separate,if_pos hu,lowTailPoissonBoxKernel,if_neg hv,error,if_neg,Complex.zero_re,mul_zero]
      exact fun h => hv' h.2
  rw [separate,if_neg hu,error,if_neg,Complex.zero_re,mul_zero]
  exact fun h => hu h.1

set_option maxHeartbeats 1450000 in
theorem cell {M : ℝ} (hm : 0 < M) (β f : ℕ → ℝ) (N I V : Finset ℕ)
    (hi : ∀ i ∈ I, 0 < i) (hv : ∀ q ∈ V, 0 < q) :
    (bfiCellSum N I V (separate M β f)).re =
    ∑ q ∈ V, ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ N, ∑ k ∈ N,
      β n*β k*f i*f j*error M (q*i) (q*j) n k := by
  simp only [bfiCellSum,Complex.re_sum]
  exact sum_congr rfl fun q hq => sum_congr rfl fun i hi' => sum_congr rfl fun j hj =>
    sum_congr rfl fun n _ => sum_congr rfl fun k _ =>
      entry hm β f q i j n k (Nat.mul_pos (hv q hq) (hi i hi')) (Nat.mul_pos (hv q hq) (hi j hj))

end
end H1FiniteRemainder
open H1Tail.TypeIII.CommonShort

open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1.H2 := by
  intro A
  obtain ⟨C,hC,h⟩ := eventually_signed A (δ := 1/1000000) (by norm_num)
  refine ⟨2*A+2*(2*A+64)+7,C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x h hx
  intro ν W hv hv' hW z P N Q I V T f ρ α β hQ hQ' hi hV hred hρ hT hα hβ hχ b c M E hsep
  have hx₀ := zero_lt_one.trans hx
  refine h hv hv' hQ hQ' hi hV hred hρ hT β hχ hW hα hβ ?_
  exact (H1FiniteRemainder.cell (M := x^(1-ν)) (by positivity) β f N I V
    (fun i hi' => (hi i hi').1) (fun q hq => hQ.trans (mem_Icc.mp (hV hq)).1)).trans_le hsep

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
