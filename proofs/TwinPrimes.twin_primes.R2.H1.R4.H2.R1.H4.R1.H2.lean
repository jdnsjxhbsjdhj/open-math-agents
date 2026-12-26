import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H4_R1
import Mathlib

/-!
Both ranges of the original ordered identity with the exact prime gate and discrepancy.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Finset Real
open scoped Classical Topology
structure H1ReturnData : Prop where
  rect : ∀ {q:ℕ} [NeZero q],Odd q→∀ c U V W Z:ℕ,
    let τ:ℝ:=q.divisors.card
    let D(n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
    ‖∑ i∈Ioc U V,∑ j∈Ioc W Z,(D (c*(i*j)):ℂ)‖≤
      4*((2*τ*(1+log q))*(2*((3+2*log q)*(τ*sqrt q))))
  prod : Tendsto (fun n:ℕ=>(∏ p∈(range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant)))
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
namespace H1Tail.Flow.PrimeBox.Two.Mixed
end H1Tail.Flow.PrimeBox.Two.Mixed
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.ThreeLong
end H1Tail.TypeIII.ThreeLong
namespace H1Tail.TypeIII.Unmarked
end H1Tail.TypeIII.Unmarked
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge -/
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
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
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x : ℝ) : ℝ := x / (log x)^2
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
noncomputable def primeProduct (x : ℕ) : ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p : ℝ)
end AnalyticNumberTheory.Mertens
end
/- TwinH2IwaniecProduct -/
section
open Filter Finset Real
open scoped BigOperators Topology
namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens
section
theorem mertens_product_log_tendsto (hEst : H1ReturnData) :
    Tendsto (fun n : ℕ => primeProduct n * log (n : ℝ)) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) :=
  hEst.prod
end
theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z : ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1) := by
  have hlower : Tendsto (fun z : ℝ => 1 - log 4 / log z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop : Tendsto
        (fun z : ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z : ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1 := by
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    have hL : 0 < log z := Real.log_pos (by linarith)
    have hnlo : z / 4 ≤ (⌊z / 2⌋₊ : ℝ) := by
      have hh := Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0 : 0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity : 0 < z / 4).trans_le hnlo
    have hnhi : (⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)
    have hlo := Real.log_le_log (by positivity : 0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi := Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4 := by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
section
theorem mertens_floor_half_log_tendsto (hEst : H1ReturnData) :
    Tendsto (fun z : ℝ => primeProduct ⌊z / 2⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hhalf : Tendsto (fun z : ℝ => z / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hfloor : Tendsto (fun z : ℝ => ⌊z / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hhalf
  have hratio : Tendsto (fun z : ℝ => log z / log (⌊z / 2⌋₊ : ℝ))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      tendsto_log_floor_half_div_log.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h := ((mertens_product_log_tendsto hEst).comp hfloor).mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hfloor.eventually_ge_atTop 2] with z hz
  have hlog : log (⌊z / 2⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊z / 2⌋₊ by omega))).ne'
  dsimp only [Function.comp_def]
  field_simp
end
end TwinH2.Iwaniec
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LinearSieve.FiniteWeights -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
theorem sum_divisors_eq_sum_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  exact LinearSieve.Internal.sum_divisors_eq_sum_primeFactors_powerset hn f
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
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
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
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
end
end H1Transfer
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
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
theorem tendsto_log_div_log_double :
    Tendsto (fun z : ℝ => log z / log (2*z)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun z : ℝ => log 2 / log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hzero) (by norm_num)
  change Tendsto (fun z : ℝ => 1 / (1 + log 2 / log z)) atTop (𝓝 (1 / (1+0))) at h
  simp only [add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos hz
  have hlogs : 0 < log 2 + log z := add_pos (log_pos (by norm_num)) hlog
  rw [log_mul (by norm_num) (by linarith : z ≠ 0)]
  field_simp
  ring
section
theorem mertens_floor_log_tendsto (hEst : H1ReturnData) :
    Tendsto (fun z : ℝ => primeProduct ⌊z⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hd : Tendsto (fun z : ℝ => 2*z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := ((mertens_floor_half_log_tendsto hEst).comp hd).mul tendsto_log_div_log_double
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos (show 1 < 2*z by linarith)
  change primeProduct ⌊2*z/2⌋₊ * log (2*z) * (log z / log (2*z)) = _
  rw [show 2*z/2 = z by ring]
  field_simp
end
end
end TwinH2.Iwaniec
end
/- H1BFIEndpoints -/
section
open ArithmeticFunction Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov
namespace H1Transfer
noncomputable section
def bfiModuli (Q : ℝ) : Finset ℕ := (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)
end
end H1Transfer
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
/- H1BFICounting -/
section
open Filter Finset Real H1ShellCounts
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.PrimeCountingConversion
open TwinH2 TwinH2.Iwaniec
open scoped Topology
namespace H1Transfer
noncomputable section
def bfiPrimeCentered (Q x : ℝ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ bfiModuli Q, w d * shellPrimeDiscrepancy x d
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
theorem divisors_card_rpow_subpower {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ)^A ≤ C*(n : ℝ)^ε := by
  simpa only [fouvryTau_two] using fouvryTau_rpow_subpower 2 hA hε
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
/- H1SmoothTruncation -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace H1Transfer.TwoDivisor
def truncationExceptions (P D N : ℕ) : Finset ℕ :=
  (P.divisors.filter (fun d => D < d)).biUnion
    (fun d => (Ioc 0 N).filter (fun n => d ∣ n))
theorem coprime_indicator_eq_truncated_of_not_exception {P D N n : ℕ}
    (hP : P ≠ 0) (hn : n ∈ Ioc 0 N) (hex : n ∉ truncationExceptions P D N) :
    (if n.Coprime P then (1 : ℝ) else 0) =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  rw [coprime_indicator_eq_moebius hP]
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hcut
  have hdD : D < d := lt_of_not_ge fun h => hcut (mem_filter.mpr ⟨hd, h⟩)
  have hdn : ¬ d ∣ n := fun h => hex (mem_biUnion.mpr
    ⟨d, mem_filter.mpr ⟨hd, hdD⟩, mem_filter.mpr ⟨hn, h⟩⟩)
  rw [if_neg hdn]
private theorem divisor_rpow_euler_product {P : ℕ} (hP : Squarefree P) (s : ℝ) :
    ∑ d ∈ P.divisors, (d : ℝ)^s = ∏ p ∈ P.primeFactors, (1+(p : ℝ)^s) := by
  have hprod (T : Finset ℕ) : ((T.prod id : ℕ) : ℝ)^s = ∏ p ∈ T, (p : ℝ)^s := by
    rw [Nat.cast_prod]
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [prod_insert hp, prod_insert hp,
        Real.mul_rpow (by simp) (by positivity : 0 ≤ ∏ i ∈ T, ((id i : ℕ) : ℝ)), ih]
      rfl
  rw [sum_divisors_eq_sum_powerset hP, prod_one_add]
  exact sum_congr rfl (fun t _ => hprod t)
theorem sum_truncated_divisor_tail_le {P D : ℕ} (hP : Squarefree P) (hD : 0 < D)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ)) ≤
      (D : ℝ)^(-s) * ∏ p ∈ P.primeFactors, (1+(p : ℝ)^(s-1)) := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ d ∈ P.divisors.filter (fun d => D < d), (D : ℝ)^(-s)*(d : ℝ)^(s-1) := by
      apply sum_le_sum
      intro d hd
      have hle : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_filter.mp hd).2.le
      have hdR : 0 < (d : ℝ) := hDR.trans_le hle
      calc
        _ = (d : ℝ)^(-s)*(d : ℝ)^(s-1) := by
          rw [← Real.rpow_add hdR, show -s+(s-1) = -1 by ring, Real.rpow_neg_one, one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hDR hle (neg_nonpos.mpr hs)) (by positivity)
    _ ≤ ∑ d ∈ P.divisors, (D : ℝ)^(-s)*(d : ℝ)^(s-1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← mul_sum, divisor_rpow_euler_product hP]
end H1Transfer.TwoDivisor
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
def roughCoprimeWeight (P n : ℕ) : ℝ :=
  if n.Coprime P then 1 else 0
def roughTruncatedWeight (P D n : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0
private theorem prime_log_div_sum_le {S : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
  have hdiv (p : ℕ) (hp : p ∈ S) : 1 ≤ N / p :=
    (Nat.le_div_iff_mul_le (hS p hp).1.pos).2 (by simpa using (hS p hp).2)
  have hfac (p : ℕ) (hp : p ∈ S) : N / p ≤ N.factorial.factorization p := by
    let b := Nat.log p N + 2
    rw [Nat.factorization_factorial (hS p hp).1 (show Nat.log p N < b by dsimp [b]; omega)]
    have hmem : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl, by dsimp [b]; omega⟩
    simpa only [pow_one] using
      (single_le_sum (fun i _ => Nat.zero_le (N / p^i)) hmem)
  have hS' : S ⊆ N.factorial.factorization.support := by
    intro p hp
    rw [Finsupp.mem_support_iff]
    exact ne_of_gt ((Nat.succ_le_iff.mp (hdiv p hp)).trans_le (hfac p hp))
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (p : ℕ) (hp : p ∈ S) :
      (N : ℝ) / 2 * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.pos
    have hlog := Real.log_nonneg hp1
    have hmod := Nat.mod_add_div N p
    have hrest := Nat.mod_lt N (hS p hp).1.pos
    have hmul : p ≤ p * (N / p) := by simpa using Nat.mul_le_mul_left p (hdiv p hp)
    have hn : N ≤ 2 * p * (N / p) := by
      rw [Nat.mul_assoc]
      omega
    have hnR : (N : ℝ) ≤ 2 * (p : ℝ) * ((N / p : ℕ) : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hp0).2
        nlinarith only [mul_le_mul_of_nonneg_right hnR hlog]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hfac p hp) hlog
  have hlogfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have h := Real.log_le_log (show 0 < (N.factorial : ℝ) by exact_mod_cast Nat.factorial_pos N)
      (show (N.factorial : ℝ) ≤ (N : ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
    simpa only [Real.log_pow] using h
  apply (mul_le_mul_iff_right₀ (show 0 < (N : ℝ) / 2 by positivity)).1
  calc
    _ ≤ ∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum hterm
    _ ≤ ∑ p ∈ N.factorial.factorization.support,
          (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hS' (fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ = Real.log (N.factorial : ℝ) := (Real.log_nat_eq_sum_factorization N.factorial).symm
    _ ≤ _ := hlogfac.trans_eq (by ring)
private theorem rankinEulerFactor_le {K z : ℝ} (hK : 0 ≤ K) (hz : 1 < z)
    {p : ℕ} (hp : p.Prime) (hpz : (p : ℝ) ≤ z) :
    1 + (p : ℝ)^(K / Real.log z - 1) ≤
      (1 - 1 / (p : ℝ))⁻¹ *
        Real.exp ((K * Real.exp K / Real.log z) * (Real.log (p : ℝ) / (p : ℝ))) := by
  let t := K / Real.log z * Real.log (p : ℝ)
  let δ := (K * Real.exp K / Real.log z) * (Real.log (p : ℝ) / (p : ℝ))
  let b := 1 / (p : ℝ)
  have hlogz := Real.log_pos hz
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp := Real.log_nonneg hp1.le
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : 0 < 1 - b := sub_pos.mpr ((div_lt_one hp0).2 hp1)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htK : t ≤ K := by
    calc
      _ ≤ K / Real.log z * Real.log z :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpz) (div_nonneg hK hlogz.le)
      _ = _ := div_mul_cancel₀ _ hlogz.ne'
  have hline : Real.exp t - 1 ≤ t * Real.exp K := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htK) ht0
    nlinarith only [h₁, h₂]
  have hr : (p : ℝ)^(K / Real.log z - 1) = Real.exp t / (p : ℝ) := by
    rw [Real.rpow_sub hp0, Real.rpow_one, Real.rpow_def_of_pos hp0]
    simp only [t, mul_comm]
  have hd : (Real.exp t - 1) / (p : ℝ) ≤ δ := by
    apply (div_le_iff₀ hp0).2
    calc
      _ ≤ t * Real.exp K := hline
      _ = _ := by dsimp [t, δ]; field_simp <;> ring
  have hinv : 1 + b ≤ (1 - b)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hb1).2
    nlinarith only [sq_nonneg b]
  calc
    _ ≤ (1 + b) + δ := by
      rw [hr]
      dsimp [b]
      rw [sub_div] at hd
      linarith
    _ ≤ (1 + b) * (1 + δ) := by nlinarith only [mul_nonneg hb0 hδ0]
    _ ≤ (1 + b) * Real.exp δ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa [add_comm] using Real.add_one_le_exp δ
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
theorem roughDivisorTail_rankin_le {P D : ℕ} (hP : Squarefree P) (hD : 0 < D)
    {z K : ℝ} (hz : 2 ≤ z) (hK : 0 ≤ K)
    (hsmall : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ z) :
    (∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ)) ≤
      (D : ℝ)^(-(K / Real.log z)) * (primeProduct ⌊z⌋₊)⁻¹ *
        Real.exp (2 * K * Real.exp K) := by
  have hz0 : 0 ≤ z := by linarith
  have hz1 : 1 < z := by linarith
  have hlogz := Real.log_pos hz1
  let B (p : ℕ) := (1 - 1 / (p : ℝ))⁻¹
  let c := K * Real.exp K / Real.log z
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hPsub : P.primeFactors ⊆ primesUpTo ⌊z⌋₊ := fun p hp =>
    mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_floor_iff hz0).2 (hsmall p hp)⟩
  have hN : 0 < ⌊z⌋₊ := by
    exact Nat.succ_le_iff.mp ((Nat.le_floor_iff hz0).2 (by push_cast; linarith))
  have hsum := prime_log_div_sum_le hN (fun p hp => mem_primesUpTo.mp (hPsub hp))
  have hsum' : (∑ p ∈ P.primeFactors, c * (Real.log (p : ℝ) / (p : ℝ))) ≤
      2 * K * Real.exp K := by
    rw [← mul_sum]
    calc
      _ ≤ c * (2 * Real.log (⌊z⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hc
      _ ≤ c * (2 * Real.log z) := by
        have hfloor : 0 < (⌊z⌋₊ : ℝ) := by exact_mod_cast hN
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.log_le_log hfloor (Nat.floor_le hz0)) (by norm_num))
          hc
      _ = _ := by dsimp [c]; field_simp <;> ring
  have hB1 (p : ℕ) (hp : p ∈ primesUpTo ⌊z⌋₊) : 1 ≤ B p := by
    have hpp : 1 < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    have hden := sub_pos.mpr ((div_lt_one hp0).2 hpp)
    dsimp [B]
    rw [← one_div]
    exact (le_div_iff₀ hden).2 (by simp)
  have hB :
      (∏ p ∈ P.primeFactors, B p) ≤ (primeProduct ⌊z⌋₊)⁻¹ := by
    rw [show (primeProduct ⌊z⌋₊)⁻¹ = ∏ p ∈ primesUpTo ⌊z⌋₊, B p by
      simp only [primeProduct, Finset.prod_inv_distrib, B]]
    first
    | exact prod_le_prod_of_subset_of_one_le hPsub
        (fun p hp => zero_le_one.trans (hB1 p (hPsub hp))) (fun p hp _ => hB1 p hp)
    | exact prod_le_prod_of_subset_of_one_le hPsub (fun p hp _ => hB1 p hp)
  have hEuler : (∏ p ∈ P.primeFactors, (1 + (p : ℝ)^(K / Real.log z - 1))) ≤
      (primeProduct ⌊z⌋₊)⁻¹ * Real.exp (2 * K * Real.exp K) := by
    calc
      _ ≤ ∏ p ∈ P.primeFactors, B p * Real.exp (c * (Real.log (p : ℝ) / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          positivity
        · intro p hp
          exact rankinEulerFactor_le hK hz1 (Nat.prime_of_mem_primeFactors hp) (hsmall p hp)
      _ = (∏ p ∈ P.primeFactors, B p) *
          Real.exp (∑ p ∈ P.primeFactors, c * (Real.log (p : ℝ) / (p : ℝ))) := by
        rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := mul_le_mul hB (Real.exp_le_exp.mpr hsum')
        (Real.exp_pos _).le
        ((prod_nonneg fun p hp => zero_le_one.trans (hB1 p (hPsub hp))).trans hB)
  calc
    _ ≤ (D : ℝ)^(-(K / Real.log z)) *
        ∏ p ∈ P.primeFactors, (1 + (p : ℝ)^(K / Real.log z - 1)) :=
      sum_truncated_divisor_tail_le hP hD (div_nonneg hK hlogz.le)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hEuler (by positivity)
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
private theorem log_roughSiftingThreshold {x : ℝ} (hx : 0 < x) :
    Real.log (roughSiftingThreshold x) = Real.log x / Real.log (Real.log x) := by
  rw [roughSiftingThreshold, Real.log_rpow hx]
  ring
private theorem tendsto_roughSiftingThreshold : Tendsto roughSiftingThreshold atTop atTop := by
  have hhalf : Tendsto (fun x : ℝ => (Real.log x)^(1/2 : ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
      Real.tendsto_log_atTop).atTop_div_const (by norm_num)
  have hlower : ∀ᶠ x : ℝ in atTop,
      (Real.log x)^(1/2 : ℝ) / 2 ≤ Real.log (roughSiftingThreshold x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ)] with x hx hL
    let L := Real.log x
    have hL0 : 0 < L := by dsimp [L]; linarith
    have hLlog : 0 < Real.log L := Real.log_pos hL
    have hr : 0 < L^(1/2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hlog := Real.log_le_sub_one_of_pos hr
    rw [Real.log_rpow hL0] at hlog
    have hlog' : Real.log L ≤ 2 * L^(1/2 : ℝ) := by linarith
    have hsq : L^(1/2 : ℝ) * L^(1/2 : ℝ) = L := by
      rw [← Real.rpow_add hL0, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    rw [log_roughSiftingThreshold (by linarith : 0 < x)]
    change L^(1/2 : ℝ) / 2 ≤ L / Real.log L
    exact (le_div_iff₀ hLlog).2 (by
      have h := mul_le_mul_of_nonneg_left hlog' hr.le
      nlinarith only [h, hsq])
  have hlog : Tendsto (fun x : ℝ => Real.log (roughSiftingThreshold x)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_atTop.1 hhalf) B, hlower] with x hx hy
    exact hx.trans hy
  refine (Real.tendsto_exp_atTop.comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact Real.exp_log (Real.rpow_pos_of_pos (by linarith : 0 < x) _)
section
private theorem eventually_inv_primeProduct_le (hEst : H1ReturnData) :
    ∀ᶠ z : ℝ in atTop, (primeProduct ⌊z⌋₊)⁻¹ ≤
      (2 / Real.exp (-Real.eulerMascheroniConstant)) * Real.log z := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := Real.exp_pos _
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (TwinH2.Iwaniec.mertens_floor_log_tendsto hEst).eventually_const_lt
      (show c / 2 < c by linarith)] with z hz hM
  have hzlog := Real.log_pos hz
  have hproduct : 0 < primeProduct ⌊z⌋₊ := by
    by_contra! h
    have hle := mul_nonpos_of_nonpos_of_nonneg h hzlog.le
    change c / 2 < primeProduct ⌊z⌋₊ * Real.log z at hM
    linarith
  rw [← one_div (primeProduct ⌊z⌋₊)]
  apply (div_le_iff₀ hproduct).2
  change 1 ≤ (2 / c * Real.log z) * primeProduct ⌊z⌋₊
  have hbound : c / 2 ≤ primeProduct ⌊z⌋₊ * Real.log z := hM.le
  apply (mul_le_mul_iff_right₀ hc).1
  calc
    c * 1 = 2 * (c / 2) := by ring
    _ ≤ 2 * (primeProduct ⌊z⌋₊ * Real.log z) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = c * ((2 / c * Real.log z) * primeProduct ⌊z⌋₊) := by
      field_simp [hc.ne'] <;> ring
end
section
theorem eventually_roughDivisorTail_logSaving (hEst : H1ReturnData) (η A : ℝ) (hη : 0 < η) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ P : ℕ, Squarefree P →
      (∀ p ∈ P.primeFactors, (p : ℝ) < roughSiftingThreshold x) →
      (∑ d ∈ P.divisors.filter (fun d => ⌊x^η⌋₊ < d), 1/(d : ℝ)) ≤
        C * (Real.log x)^(-A) := by
  let K := (A+1)/η
  let C₀ := 2 / Real.exp (-Real.eulerMascheroniConstant)
  have hK : 0 < K := div_pos (by linarith) hη
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨(2:ℝ)^K * C₀ * Real.exp (2*K*Real.exp K), by positivity, ?_⟩
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
    hloglog.eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hη).eventually_ge_atTop (2 : ℝ),
    tendsto_roughSiftingThreshold.eventually_ge_atTop (max (2 : ℝ) (Real.exp 1)),
    tendsto_roughSiftingThreshold.eventually (eventually_inv_primeProduct_le (hEst := hEst))]
    with x hx hL hlogL hpowX hZ hM P hP hsmall
  let L := Real.log x
  let z := roughSiftingThreshold x
  let D := ⌊x^η⌋₊
  let s := K / Real.log z
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hLL : 0 < Real.log L := by dsimp [L]; linarith
  have hlogz : Real.log z = L / Real.log L := log_roughSiftingThreshold hx0
  have hZ₂ : 2 ≤ z := (le_max_left _ _).trans hZ
  have hZ₀ : 0 < z := by linarith
  have hlogz₁ : 1 ≤ Real.log z := by
    have hh := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hZ)
    simpa only [Real.log_exp] using hh
  have hlogz₀ : 0 < Real.log z := by linarith
  have hlogzL : Real.log z ≤ L := by
    rw [hlogz]
    exact (div_le_iff₀ hLL).2 (by
      simpa using mul_le_mul_of_nonneg_left hlogL hL0.le)
  have hs₀ : 0 ≤ s := div_nonneg hK.le hlogz₀.le
  have hsK : s ≤ K := (div_le_iff₀ hlogz₀).2
    (by simpa using mul_le_mul_of_nonneg_left hlogz₁ hK.le)
  have hDhalf : x^η/2 ≤ (D : ℝ) := by
    have hf : x^η < (D : ℝ) + 1 := Nat.lt_floor_add_one (x^η)
    linarith
  have hD : 0 < D := by
    exact_mod_cast (show 0 < (D : ℝ) by linarith)
  have hpidentity : (x^η)^(-s) = L^(-(A+1)) := by
    rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 η), Real.log_rpow hx0,
      Real.rpow_def_of_pos hL0]
    have ht : η * Real.log x * -s = Real.log L * (-(A+1)) := by
      change η * L * -(K / Real.log z) = _
      rw [hlogz]
      dsimp [K]
      field_simp [hL0.ne', hLL.ne', hη.ne'] <;> ring
    rw [ht]
  have hDpow : (D : ℝ)^(-s) ≤ (2 : ℝ)^K * L^(-(A+1)) := by
    calc
      _ ≤ (x^η/2)^(-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hDhalf (neg_nonpos.mpr hs₀)
      _ = (2 : ℝ)^s * (x^η)^(-s) := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      _ ≤ _ := by
        rw [hpidentity]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsK) (by positivity)
  have hMint : 0 ≤ (primeProduct ⌊z⌋₊)⁻¹ := by
    apply inv_nonneg.mpr
    unfold primeProduct
    apply prod_nonneg
    intro p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).1.pos
    exact sub_nonneg.mpr ((div_le_one hp0).2 hp1)
  have hM' : (primeProduct ⌊z⌋₊)⁻¹ ≤ C₀ * L :=
    hM.trans (mul_le_mul_of_nonneg_left hlogzL hC₀.le)
  have hLast : L^(-(A+1)) * L = L^(-A) := by
    calc
      _ = L^(-(A+1))*L^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0, show -(A+1)+1 = -A by ring]
  calc
    _ ≤ (D : ℝ)^(-s) * (primeProduct ⌊z⌋₊)⁻¹ * Real.exp (2*K*Real.exp K) :=
      roughDivisorTail_rankin_le hP hD hZ₂ hK.le (fun p hp => (hsmall p hp).le)
    _ ≤ ((2:ℝ)^K * L^(-(A+1))) * (C₀ * L) * Real.exp (2*K*Real.exp K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hDpow hM' hMint (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [show ((2:ℝ)^K * L^(-(A+1))) * (C₀*L) * Real.exp (2*K*Real.exp K) =
        ((2:ℝ)^K * C₀ * Real.exp (2*K*Real.exp K)) * (L^(-(A+1))*L) by ring, hLast]
end
theorem roughTruncatedWeight_abs_le {P D n : ℕ} (hn : n ≠ 0) :
    |roughTruncatedWeight P D n| ≤ (n.divisors.card : ℝ) := by
  let S := (P.divisors.filter (fun d => d ≤ D)).filter (fun d => d ∣ n)
  have hS : S ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
  rw [show roughTruncatedWeight P D n = ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) by
    rw [roughTruncatedWeight]
    simp only [S, sum_filter]]
  calc
    _ ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le S (fun d => (ArithmeticFunction.moebius d : ℝ)))
    _ ≤ ∑ _d ∈ S, (1 : ℝ) :=
      sum_le_sum (fun d _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hS
def originalTypeIIIHardShell (x Y : ℝ) (n q : ℕ) : Prop :=
  x < (n : ℝ) ∧ (n : ℝ) ≤ Y ∧ q^5 ≤ n^2 ∧ n < q^3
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
theorem truncationExceptions_card_le_roughDivisorTail {P D N : ℕ} (hD : 0 < D) :
    ((truncationExceptions P D N).card : ℝ) ≤
      (N : ℝ) * ∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ) := by
  let E := P.divisors.filter (fun d => D < d)
  have hcard : (truncationExceptions P D N).card ≤ ∑ d ∈ E, N/d := by
    simpa only [truncationExceptions, Nat.Ioc_filter_dvd_card_eq_div, E] using
      (card_biUnion_le (s := E) (t := fun d => (Ioc 0 N).filter (fun n => d ∣ n)))
  calc
    _ ≤ ∑ d ∈ E, ((N/d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ E, (N : ℝ)*(1/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdR : 0 < (d : ℝ) := by exact_mod_cast (hD.trans (mem_filter.mp hd).2)
      rw [mul_one_div]
      apply (le_div_iff₀ hdR).2
      exact_mod_cast Nat.div_mul_le_self N d
    _ = _ := by rw [← mul_sum]
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
theorem roughSiftingPrimeProduct_squarefree (z : ℝ) :
    Squarefree (roughSiftingPrimeProduct z) := by
  have hsf (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hpP := hS p (mem_insert_self _ _)
      have hSP : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hSq := ih hSP
      rw [prod_insert hp]
      refine Nat.squarefree_mul_iff.mpr ⟨hpP.coprime_iff_not_dvd.mpr ?_, hpP.squarefree, hSq⟩
      intro hd
      have hmem := Nat.mem_primeFactors.mpr ⟨hpP, hd, hSq.ne_zero⟩
      exact hp (Nat.primeFactors_prod hSP ▸ hmem)
  exact hsf _ (fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1)
section
theorem eventually_roughSiftingPrimeProduct_exceptions_logSaving (hEst : H1ReturnData)
    (η A : ℝ) (hη : 0 < η) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ N : ℕ,
      ((truncationExceptions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        ⌊x^η⌋₊ N).card : ℝ) ≤ C * (N : ℝ) * (Real.log x)^(-A) := by
  obtain ⟨C, hC, hTail⟩ := (eventually_roughDivisorTail_logSaving (hEst := hEst)) η A hη hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hTail, (tendsto_rpow_atTop hη).eventually_ge_atTop (1 : ℝ)]
    with x hx hxpow N
  let z := roughSiftingThreshold x
  let P := roughSiftingPrimeProduct z
  have hD : 0 < ⌊x^η⌋₊ := by
    exact Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hxpow))
  have hTail' := hx P (roughSiftingPrimeProduct_squarefree z) (by
    intro p hp
    rw [roughSiftingPrimeProduct_primeFactors z] at hp
    exact (mem_filter.mp hp).2)
  calc
    _ ≤ (N : ℝ) * ∑ d ∈ P.divisors.filter (fun d => ⌊x^η⌋₊ < d), 1/(d : ℝ) :=
      truncationExceptions_card_le_roughDivisorTail hD
    _ ≤ (N : ℝ) * (C * (Real.log x)^(-A)) := mul_le_mul_of_nonneg_left hTail' (Nat.cast_nonneg _)
    _ = _ := by ring
end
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
def originalLogCellIndex (h : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / Real.log (1+h)⌋₊
def hardOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) : ℕ :=
  roughShortTupleProduct v * (k.1*k.2.1*k.2.2)
def hardOriginalCellAxis (h : ℝ) (L : Finset ℕ) (j : ℕ) : Finset ℕ :=
  L.filter fun n => originalLogCellIndex h n = j
theorem originalLogCellIndex_mono {h : ℝ} (hh : 0 < h) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    originalLogCellIndex h m ≤ originalLogCellIndex h n := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hm) (by exact_mod_cast hmn))
    (Real.log_pos (by linarith)).le
theorem originalLogCellIndex_same_relative {h : ℝ} (hh : 0 < h)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : originalLogCellIndex h m = originalLogCellIndex h n) :
    (m : ℝ) ≤ (1+h)*(n : ℝ) ∧ (n : ℝ) ≤ (1+h)*(m : ℝ) := by
  let a := Real.log (1+h)
  have ha : 0 < a := Real.log_pos (by linarith)
  have hBase : 0 < 1+h := by linarith
  have both {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
      (huv : originalLogCellIndex h u = originalLogCellIndex h v) :
      (u : ℝ) ≤ (1+h)*(v : ℝ) := by
    have hlower : (originalLogCellIndex h v : ℝ) ≤ Real.log (v : ℝ)/a :=
      Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) ha.le)
    have hupper : Real.log (u : ℝ)/a < (originalLogCellIndex h u : ℝ)+1 :=
      Nat.lt_floor_add_one _
    have hl := (le_div_iff₀ ha).1 hlower
    have hr := (div_lt_iff₀ ha).1 hupper
    rw [huv] at hr
    have hlog : Real.log (u : ℝ) ≤ Real.log (v : ℝ) + a := by nlinarith only [hl, hr]
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (Nat.cast_pos.mpr hu), Real.exp_add,
      Real.exp_log (Nat.cast_pos.mpr hv)] at hexp
    simpa only [a, Real.exp_log hBase, mul_comm] using hexp
  exact ⟨both hm hn he, both hn hm he.symm⟩
theorem hardOriginalCellAxis_interval {h : ℝ} (hh : 0 < h) (a b j : ℕ)
    (hne : (hardOriginalCellAxis h (Ioc a b) j).Nonempty) :
    ∃ l u, hardOriginalCellAxis h (Ioc a b) j = Icc l u := by
  let C := hardOriginalCellAxis h (Ioc a b) j
  let l := C.min' hne
  let u := C.max' hne
  have hl : l ∈ C := min'_mem C hne
  have hu : u ∈ C := max'_mem C hne
  have hlo := (mem_Ioc.mp (mem_filter.mp hl).1).1
  have hhi := (mem_Ioc.mp (mem_filter.mp hu).1).2
  have hlj := (mem_filter.mp hl).2
  have huj := (mem_filter.mp hu).2
  refine ⟨l,u,?_⟩
  ext n
  change n ∈ C ↔ n ∈ Icc l u
  constructor
  · intro hn
    exact mem_Icc.mpr ⟨min'_le C n hn, le_max' C n hn⟩
  · intro hn
    obtain ⟨hnl, hnu⟩ := mem_Icc.mp hn
    have hlpos : 0 < l := (Nat.zero_le a).trans_lt hlo
    have hnpos : 0 < n := hlpos.trans_le hnl
    have h₁ := originalLogCellIndex_mono hh hlpos hnl
    have h₂ := originalLogCellIndex_mono hh hnpos hnu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo.trans_le hnl, hnu.trans hhi⟩,
      le_antisymm (h₂.trans_eq huj) (hlj.symm.trans_le h₁)⟩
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
/- H1BTypeIIISmoothWeightedLogSaving -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
namespace H1Tail.TypeIII
theorem actualSmoothWeighted_unshift_log {x C U : ℝ} (hx : 1 < x) (hC : 0 ≤ C) (A : ℕ)
    (hU : U ≤ C*x/(1+Real.log x)^A) : U ≤ C*x/(Real.log x)^A := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpow : (Real.log x)^A ≤ (1+Real.log x)^A :=
    pow_le_pow_left₀ hl.le (by linarith) A
  exact hU.trans (div_le_div_of_nonneg_left (mul_nonneg hC (zero_lt_one.trans hx).le)
    (pow_pos hl _) hpow)
end H1Tail.TypeIII
end
end
/- H1HeathBrown -/
section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1HeathBrown
noncomputable section
private def remainderBase (y : ℕ) : ArithmeticFunction ℝ := 1 - ζ * moebiusHead y
private theorem remainderBase_eq_zero {y n : ℕ} (hn : n < y+1) :
    remainderBase y n = 0 := by
  have he : remainderBase y = (ζ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) - moebiusHead y) := by
    rw [mul_sub, coe_zeta_mul_coe_moebius]
    rfl
  rw [he, mul_apply]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have hdvd : d.2 ∣ n := ⟨d.1, by simpa only [Nat.mul_comm] using hprod.symm⟩
  have hle : d.2 ≤ y := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans (by omega)
  have hz : ((μ : ArithmeticFunction ℝ) - moebiusHead y) d.2 = 0 := by
    change (μ : ArithmeticFunction ℝ) d.2 - (moebiusHead y) d.2 = 0
    rw [moebiusHead, truncateLE_apply, if_pos hle, sub_self]
  rw [hz, mul_zero]
private theorem mul_eq_zero_of_lower_support {f g : ArithmeticFunction ℝ} {b c n : ℕ}
    (hf : ∀ m < b, f m = 0) (hg : ∀ m < c, g m = 0) (hn : n < b*c) :
    (f*g) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun d hd => ?_
  by_cases h : d.1 < b
  · rw [hf _ h, zero_mul]
  by_cases h' : d.2 < c
  · rw [hg _ h', mul_zero]
  have hp : b*c ≤ n := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1]
    exact Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt h')
  exact (hn.not_ge hp).elim
private theorem remainder_pow_eq_zero (y k : ℕ) :
    ∀ n < (y+1)^k, (remainderBase y ^ k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by simpa using hn
    subst n
    simp
  | succ k ih =>
    intro n hn
    rw [pow_succ]
    exact mul_eq_zero_of_lower_support ih (fun _ h => remainderBase_eq_zero h)
      (by simpa only [pow_succ] using hn)
private theorem remainder_term_eq_zero {y n k : ℕ} (hn : n < (y+1)^k) :
    (Λ * remainderBase y ^ k) n = 0 := by
  have hL : ∀ m < (1 : ℕ), Λ m = 0 := by
    intro m hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  exact mul_eq_zero_of_lower_support hL (remainder_pow_eq_zero y k) (by simpa using hn)
def sixthOrder (y : ℕ) : ArithmeticFunction ℝ :=
  6 * moebiusHead y * log - 15 * moebiusHead y ^ 2 * ζ * log +
    20 * moebiusHead y ^ 3 * ζ ^ 2 * log - 15 * moebiusHead y ^ 4 * ζ ^ 3 * log +
    6 * moebiusHead y ^ 5 * ζ ^ 4 * log - moebiusHead y ^ 6 * ζ ^ 5 * log
theorem vonMangoldt_eq_sixthOrder {y n : ℕ} (hn : n < (y+1)^6) :
    Λ n = sixthOrder y n := by
  have h : Λ = Λ * remainderBase y ^ 6 + sixthOrder y := by
    unfold remainderBase sixthOrder
    rw [← vonMangoldt_mul_zeta]
    ring
  calc
    Λ n = ((Λ * remainderBase y ^ 6) + sixthOrder y) n :=
      congrArg (fun f : ArithmeticFunction ℝ => f n) h
    _ = _ := by simp [remainder_term_eq_zero hn]
end
end H1HeathBrown
end
/- H1BTypeIIIOriginalHardLogTypeIII -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
theorem originalHardHBLog_sixthOrder_range {x Y : ℝ} {n : ℕ} (hY : Y ≤ 2*x)
    (hn : (n : ℝ) ≤ Y) :
    n < (⌊(2*x)^(1/6 : ℝ)⌋₊+1)^6 := by
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hroot : (n : ℝ)^(1/6 : ℝ) ≤ (2*x)^(1/6 : ℝ) :=
    Real.rpow_le_rpow hn₀ (hn.trans hY) (by norm_num)
  have hy : (2*x)^(1/6 : ℝ) < (y : ℝ)+1 := Nat.lt_floor_add_one _
  have he := Real.rpow_lt_rpow (Real.rpow_nonneg hn₀ _) (hroot.trans_lt hy)
    (by norm_num : (0 : ℝ) < 6)
  have hcalc : ((n : ℝ)^(1/6 : ℝ))^(6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul hn₀,show (1/6 : ℝ)*6 = 1 by norm_num,Real.rpow_one]
  have hr : ((y : ℝ)+1)^(6 : ℝ) = ((y : ℝ)+1)^(6 : ℕ) :=
    Real.rpow_natCast _ 6
  have hu : (n : ℝ) < ((y : ℝ)+1)^(6 : ℕ) := calc
    _ = ((n : ℝ)^(1/6 : ℝ))^(6 : ℝ) := hcalc.symm
    _ < ((y : ℝ)+1)^(6 : ℝ) := he
    _ = _ := hr
  change n < (y+1)^6
  exact_mod_cast hu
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
theorem hardHBPrimeDiscrepancy_eq_negTwo (w n : ℕ) :
    hardHBPrimeDiscrepancy w n =
      (if (n : ZMod w) = -2 then 1 else 0) -
        (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0) := by
  have h : (n : ZMod w) = -2 ↔ w ∣ n+2 :=
    eq_comm.trans (H1Transfer.bfiResidue_iff_dvd w n)
  simp only [hardHBPrimeDiscrepancy,h]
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
theorem hardHBPrime_mem_shell_floor_iff {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) {n : ℕ} :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ Y := by
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hY]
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
theorem hardHBSiftedMarkGate_eq_hardShell {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (n q : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ hardHBSiftedMarkGate n q ↔ originalTypeIIIHardShell x Y n q := by
  rw [hardHBPrime_mem_shell_floor_iff hx hY]
  simp [hardHBSiftedMarkGate,originalTypeIIIHardShell,and_assoc]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem hardHBOrderedFactors_pairwiseDisjoint (j n : ℕ) :
    (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1)) := by
  intro ab hab cd hcd hne
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁ := (mem_hardHBOrderedFactors_iff.mp hv).2.2
  have hp₂ := (mem_hardHBOrderedFactors_iff.mp hu).2.2
  have hp₂' : v.prod = cd.2 := by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))
theorem hardHBOrderedConvolution_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n =
      ∑ a ∈ hardHBOrderedFactors fs.length n, hardHBOrderedValue fs a := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [List.prod_nil,hardHBOrderedFactors,hardHBOrderedValue,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,hardHBOrderedFactors,
        sum_biUnion (hardHBOrderedFactors_pairwiseDisjoint fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
private theorem hardHBOrdered_natCast_mul_apply
    (c : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    ((c : ArithmeticFunction ℝ)*f) n = (c : ℝ)*f n := by
  induction c with
  | zero => simp
  | succ c ih =>
      simp only [Nat.cast_succ,add_mul,one_mul,ArithmeticFunction.add_apply,ih]
theorem hardHBOrderedSixthOrder_eq_sum_products (y n : ℕ) :
    H1HeathBrown.sixthOrder y n =
      ∑ j : Fin 6, hardHBOrderedSign j * (hardHBOrderedFunctions y j).prod n := by
  let M := moebiusHead y
  let Z := (ζ : ArithmeticFunction ℝ)
  let L := ArithmeticFunction.log
  have hFunctions (j : Fin 6) :
      (hardHBOrderedFunctions y j).prod = M^(j.val+1)*(Z^j.val*L) := by
    simp only [hardHBOrderedFunctions,M,Z,L,List.prod_append,List.prod_replicate,
      List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  have hSum (f : Fin 6 → ℝ) :
      (∑ j : Fin 6, hardHBOrderedSign j*f j) =
        6*f 0 - 15*f 1 + 20*f 2 - 15*f 3 + 6*f 4 - f 5 := by
    simp [hardHBOrderedSign,Fin.sum_univ_succ] <;> ring
  have h6 (F : ArithmeticFunction ℝ) : ((6 : ArithmeticFunction ℝ)*F) n = (6 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 6 F n
  have h15 (F : ArithmeticFunction ℝ) : ((15 : ArithmeticFunction ℝ)*F) n = (15 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 15 F n
  have h20 (F : ArithmeticFunction ℝ) : ((20 : ArithmeticFunction ℝ)*F) n = (20 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 20 F n
  rw [hSum]
  simp only [H1HeathBrown.sixthOrder,sub_eq_add_neg,ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply,mul_assoc,h6,h15,h20]
  norm_num [hFunctions,M,Z,L]
theorem hardHBOrderedSixthOrder_apply (y n : ℕ) :
    H1HeathBrown.sixthOrder y n =
      ∑ j : Fin 6, ∑ a ∈ hardHBOrderedOrderSupport n j, hardHBOrderedCoeff y j a := by
  rw [hardHBOrderedSixthOrder_eq_sum_products]
  apply sum_congr rfl
  intro j hj
  rw [hardHBOrderedConvolution_apply,hardHBOrderedFunctions_length,mul_sum]
  rfl
structure HardHBTriageCuts where
  long : ℕ
  short : ℕ
  balanceLower : ℕ
  balanceUpper : ℕ
def hardHBTriageCuts (x a κ : ℝ) (n : ℕ) : HardHBTriageCuts :=
  ⟨⌊(n : ℝ)^(1-2*a)⌋₊,⌊x^κ⌋₊,⌈(n : ℝ)^a⌉₊,⌊(n : ℝ)^(1-a)⌋₊⟩
def hardHBFactorAt (l : List ℕ) (i : ℕ) : ℕ := l[i]!
def hardHBIndexedProduct (l : List ℕ) (I : Finset ℕ) : ℕ :=
  ∏ i ∈ I, hardHBFactorAt l i
theorem hardHBTriage_long_iff (x a κ : ℝ) (n v : ℕ) :
    (hardHBTriageCuts x a κ n).long < v ↔ (n : ℝ)^(1-2*a) < (v : ℝ) :=
  Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)
theorem hardHBTriage_balanced_iff (x a κ : ℝ) (n v : ℕ) :
    ((hardHBTriageCuts x a κ n).balanceLower ≤ v ∧
      v ≤ (hardHBTriageCuts x a κ n).balanceUpper) ↔
    (n : ℝ)^a ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ)^(1-a) := by
  change (⌈(n : ℝ)^a⌉₊ ≤ v ∧ v ≤ ⌊(n : ℝ)^(1-a)⌋₊) ↔ _
  rw [Nat.ceil_le,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
def hardHBTypeIIBalancedSubsets (D : HardHBTriageCuts) (l : List ℕ) :
    Finset (Finset ℕ) :=
  (range l.length).powerset.filter (fun I =>
    D.balanceLower ≤ hardHBIndexedProduct l I ∧ hardHBIndexedProduct l I ≤ D.balanceUpper)
def hardHBTypeIDominant (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  ∃ i ∈ range l.length, D.balanceUpper < hardHBFactorAt l i
def hardHBLongIndices (D : HardHBTriageCuts) (l : List ℕ) : Finset ℕ :=
  (range l.length).filter (fun i => D.long < hardHBFactorAt l i)
def hardHBShortProduct (D : HardHBTriageCuts) (l : List ℕ) : ℕ :=
  hardHBIndexedProduct l (range l.length \ hardHBLongIndices D l)
def hardHBThreeLongFree (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  (hardHBLongIndices D l).card = 3 ∧
    ∀ i ∈ hardHBLongIndices D l, j.val+1 ≤ i
def hardHBThreeLongTypeIII (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ hardHBShortProduct D l ∈ Icc 1 D.short
def hardHBThreeLongAboveShortCut (D : HardHBTriageCuts) (j : Fin 6) (l : List ℕ) : Prop :=
  ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ ¬hardHBTypeIDominant D l ∧
    hardHBThreeLongFree D j l ∧ D.short < hardHBShortProduct D l
theorem hardHBIndexedProduct_range (l : List ℕ) :
    hardHBIndexedProduct l (range l.length) = l.prod := by
  induction l with
  | nil => simp [hardHBIndexedProduct]
  | cons a l ih =>
      simp only [hardHBIndexedProduct,hardHBFactorAt] at ih ⊢
      rw [List.length_cons,prod_range_succ']
      simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,List.prod_cons,ih,mul_comm]
theorem hardHBShortMul_longProduct (D : HardHBTriageCuts) {n : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) :
    hardHBShortProduct D l*hardHBIndexedProduct l (hardHBLongIndices D l) = n := by
  have hp : l.prod = n := (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hShort :
      range l.length \ hardHBLongIndices D l =
        (range l.length).filter (fun i => ¬D.long < hardHBFactorAt l i) := by
    ext i
    simp only [Finset.mem_sdiff,hardHBLongIndices,mem_filter]
    tauto
  unfold hardHBShortProduct
  rw [hShort,hardHBLongIndices,mul_comm]
  unfold hardHBIndexedProduct
  rw [prod_filter_mul_prod_filter_not]
  change hardHBIndexedProduct l (range l.length) = n
  exact (hardHBIndexedProduct_range l).trans hp
theorem hardHBOrderedFactor_pos {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {i : ℕ} (hi : i ∈ range l.length) :
    0 < hardHBFactorAt l i := by
  obtain ⟨hn,_,hp⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hp] at hd
  exact Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
private theorem hardHB_smallGreedy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (u : ι → ℝ) {a b : ℝ} (hb : b < a) :
    (∀ i ∈ S, u i ≤ 1-2*a) → a ≤ b+∑ i ∈ S, u i →
      ∃ U ⊆ S, a ≤ b+∑ i ∈ U, u i ∧ b+∑ i ∈ U, u i ≤ 1-a := by
  induction S using Finset.induction_on with
  | empty =>
      intro _ h
      simp only [sum_empty,add_zero] at h
      exact (not_le_of_gt hb h).elim
  | insert i S hi ih =>
      intro hSmall hTotal
      by_cases hS : a ≤ b+∑ i ∈ S, u i
      · obtain ⟨U,hU,hlo,hhi⟩ := ih
          (fun j hj => hSmall j (mem_insert_of_mem hj)) hS
        exact ⟨U,hU.trans (subset_insert _ _),hlo,hhi⟩
      · refine ⟨insert i S,Subset.rfl,hTotal,?_⟩
        rw [sum_insert hi]
        have hiSmall := hSmall i (mem_insert_self _ _)
        linarith only [hiSmall,lt_of_not_ge hS]
private theorem hardHB_pair_subset {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) : ({i,j} : Finset ι) ⊆ S :=
  insert_subset hi (singleton_subset_iff.mpr hj)
private theorem hardHB_sum_pair {ι : Type*} [DecidableEq ι] (u : ι → ℝ)
    {i j : ι} (hij : i ≠ j) : (∑ t ∈ ({i,j} : Finset ι), u t) = u i+u j := by
  simp [hij]
theorem hardHB_threeLong_of_noBalanced_noDominant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : ι → ℝ) {a : ℝ} (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNonneg : ∀ i ∈ S, 0 ≤ u i) (hTotal : (∑ i ∈ S, u i) = 1)
    (hNo : ∀ T ⊆ S, ¬(a ≤ (∑ i ∈ T, u i) ∧ (∑ i ∈ T, u i) ≤ 1-a))
    (hDom : ∀ i ∈ S, u i ≤ 1-a) :
    (S.filter (fun i => 1-2*a < u i)).card = 3 := by
  let L := S.filter (fun i => 1-2*a < u i)
  let K := S.filter (fun i => ¬(1-2*a < u i))
  have hLS : L ⊆ S := filter_subset _ _
  have hKS : K ⊆ S := filter_subset _ _
  have ha₀ : 0 < a := by linarith
  have hEach (i : ι) (hi : i ∈ S) : u i < a := by
    by_contra! hh
    exact hNo {i} (singleton_subset_iff.mpr hi) (by simpa using And.intro hh (hDom i hi))
  have hKsmall (i : ι) (hi : i ∈ K) : u i ≤ 1-2*a :=
    le_of_not_gt (mem_filter.mp hi).2
  have hSmall : (∑ i ∈ K, u i) < a := by
    by_contra! hh
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u ha₀ hKsmall (by simpa only [zero_add] using hh)
    exact hNo U (hU.trans hKS) (by simpa only [zero_add] using And.intro hlo hhi)
  have hSplit : (∑ i ∈ L, u i)+(∑ i ∈ K, u i) = 1 :=
    (sum_filter_add_sum_filter_not (s := S) (fun i => 1-2*a < u i) u).trans hTotal
  have hLtwo : 1 < L.card := by
    by_contra! h
    have hc : (L.card : ℝ) ≤ 1 := by exact_mod_cast h
    have hLa : (∑ i ∈ L, u i) ≤ a := calc
      _ ≤ ∑ _i ∈ L, a := sum_le_sum (fun i hi => (hEach i (hLS hi)).le)
      _ = (L.card : ℝ)*a := by simp [nsmul_eq_mul]
      _ ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc ha₀.le
    linarith only [hLa,hSplit,hSmall,ha']
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hLtwo
  have hAtLeast : 3 ≤ L.card := by
    by_contra! hlt
    have hPair : ({i,j} : Finset ι) = L :=
      eq_of_subset_of_card_le (hardHB_pair_subset hi hj)
        (by simp [hij]; omega)
    have hSumL : (∑ k ∈ L, u k) = u i+u j := by
      rw [← hPair,hardHB_sum_pair u hij]
    have hTotalK : a ≤ u i+∑ k ∈ K, u k := by
      rw [hSumL] at hSplit
      linarith only [hSplit,hEach j (hLS hj),ha']
    obtain ⟨U,hU,hlo,hhi⟩ := hardHB_smallGreedy K u (hEach i (hLS hi)) hKsmall hTotalK
    have hiU : i ∉ U := fun h => (mem_filter.mp (hU h)).2 (mem_filter.mp hi).2
    exact hNo (insert i U) (insert_subset (hLS hi) (hU.trans hKS))
      (by simpa only [sum_insert hiU] using And.intro hlo hhi)
  have hTwo (u₀ v₀ : ι) (hu₀ : u₀ ∈ L) (hv₀ : v₀ ∈ L) (hne : u₀ ≠ v₀) :
      1-a < u u₀+u v₀ := by
    have hval₁ := (mem_filter.mp hu₀).2
    have hval₂ := (mem_filter.mp hv₀).2
    by_contra! hh
    apply hNo {u₀,v₀} (hardHB_pair_subset (hLS hu₀) (hLS hv₀))
    rw [hardHB_sum_pair u hne]
    exact ⟨by linarith only [ha',hval₁,hval₂],hh⟩
  have hAtMost : L.card ≤ 3 := by
    by_contra! hgt
    let V := (L.erase i).erase j
    have hj' : j ∈ L.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hVcard : V.card = L.card-1-1 := by
      dsimp only [V]
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
    have hVtwo : 1 < V.card := by omega
    obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hVtwo
    have hVL : V ⊆ L := (erase_subset _ _).trans (erase_subset _ _)
    have hVsum : u k+u l ≤ ∑ z ∈ V, u z := by
      rw [← hardHB_sum_pair u hkl]
      exact sum_le_sum_of_subset_of_nonneg (hardHB_pair_subset hk hl)
        (fun z hz _ => hNonneg z (hLS (hVL hz)))
    have hLsum : (∑ z ∈ V, u z)+u j+u i = ∑ z ∈ L, u z := calc
      _ = (∑ z ∈ L.erase i, u z)+u i := by
        dsimp only [V]
        rw [sum_erase_add _ _ hj']
      _ = _ := sum_erase_add _ _ hi
    have hLle : (∑ z ∈ L, u z) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hLS (fun z hz _ => hNonneg z hz)).trans_eq hTotal
    linarith only [hLsum,hLle,hVsum,hTwo i j hi hj hij,hTwo k l (hVL hk) (hVL hl) hkl,ha']
  exact le_antisymm hAtMost hAtLeast
theorem hardHBThreeLongFree_of_noBalanced_noDominant
    {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : 1 < n)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (ha : 1/3 ≤ a) (ha' : a ≤ 2/5)
    (hNo : ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty)
    (hDom : ¬hardHBTypeIDominant (hardHBTriageCuts x a κ n) l)
    (hMu : ∀ i ∈ range l.length, i < j.val+1 →
      hardHBFactorAt l i ≤ (hardHBTriageCuts x a κ n).long) :
    hardHBThreeLongFree (hardHBTriageCuts x a κ n) j l := by
  let S := range l.length
  let D := hardHBTriageCuts x a κ n
  let L := Real.log (n : ℝ)
  let u (i : ℕ) := Real.log (hardHBFactorAt l i : ℝ)/L
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans hn)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hFactor (i : ℕ) (hi : i ∈ S) : 0 < (hardHBFactorAt l i : ℝ) := by
    exact_mod_cast hardHBOrderedFactor_pos hl hi
  have hNonneg (i : ℕ) (hi : i ∈ S) : 0 ≤ u i :=
    div_nonneg (Real.log_natCast_nonneg _) hL.le
  have hProd (U : Finset ℕ) (hU : U ⊆ S) : 0 < hardHBIndexedProduct l U :=
    prod_pos (fun i hi => hardHBOrderedFactor_pos hl (hU hi))
  have hLogSum (U : Finset ℕ) (hU : U ⊆ S) :
      (∑ i ∈ U, u i) = Real.log (hardHBIndexedProduct l U : ℝ)/L := by
    have hh : Real.log (hardHBIndexedProduct l U : ℝ) =
        ∑ i ∈ U, Real.log (hardHBFactorAt l i : ℝ) := by
      simp only [hardHBIndexedProduct,Nat.cast_prod]
      exact Real.log_prod (fun i hi => (hFactor i (hU hi)).ne')
    rw [hh,sum_div]
  have hAll : (∑ i ∈ S,u i) = 1 := by
    have hp : hardHBIndexedProduct l S = n :=
      (hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2
    rw [hLogSum S Subset.rfl,hp]
    exact div_self hL.ne'
  have hNoReal (U : Finset ℕ) (hU : U ⊆ S) :
      ¬(a ≤ (∑ i ∈ U,u i) ∧ (∑ i ∈ U,u i) ≤ 1-a) := by
    rintro ⟨haU,hUa⟩
    rw [hLogSum U hU] at haU hUa
    have hp : 0 < (hardHBIndexedProduct l U : ℝ) := by exact_mod_cast hProd U hU
    have hLo := (Real.log_le_log_iff (Real.rpow_pos_of_pos hn₀ a) hp).mp (by
      rw [Real.log_rpow hn₀]
      exact (le_div_iff₀ hL).mp haU)
    have hHi := (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hn₀ (1-a))).mp (by
      rw [Real.log_rpow hn₀]
      exact (div_le_iff₀ hL).mp hUa)
    exact hNo ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hU,
      (hardHBTriage_balanced_iff x a κ n (hardHBIndexedProduct l U)).mpr ⟨hLo,hHi⟩⟩⟩
  have hDomReal (i : ℕ) (hi : i ∈ S) : u i ≤ 1-a := by
    have hni : hardHBFactorAt l i ≤ D.balanceUpper :=
      le_of_not_gt (fun hs => hDom ⟨i,hi,hs⟩)
    have hiR : (hardHBFactorAt l i : ℝ) ≤ (n : ℝ)^(1-a) :=
      (Nat.cast_le.mpr hni).trans (Nat.floor_le (Real.rpow_nonneg hn₀.le _))
    apply (div_le_iff₀ hL).mpr
    rw [← Real.log_rpow hn₀]
    exact Real.log_le_log (hFactor i hi) hiR
  have hAxes : S.filter (fun i => 1-2*a < u i) = hardHBLongIndices D l := by
    ext i
    simp only [hardHBLongIndices,mem_filter]
    constructor
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      apply (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mpr
      apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn₀ _) (hFactor i hi)).mp
      rw [Real.log_rpow hn₀]
      exact (lt_div_iff₀ hL).mp hh
    · rintro ⟨hi,hh⟩
      refine ⟨hi,?_⟩
      have he := (hardHBTriage_long_iff x a κ n (hardHBFactorAt l i)).mp hh
      apply (lt_div_iff₀ hL).mpr
      rw [← Real.log_rpow hn₀]
      exact Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) he
  refine ⟨?_,?_⟩
  · rw [← hAxes]
    exact hardHB_threeLong_of_noBalanced_noDominant S u ha ha' hNonneg hAll hNoReal hDomReal
  · intro i hi
    obtain ⟨his,hLong⟩ := mem_filter.mp hi
    exact le_of_not_gt (fun h => (not_le_of_gt hLong) (hMu i his h))
private theorem hardHBOrderedValue_replicate_zero (f : ArithmeticFunction ℝ)
    (F : List (ArithmeticFunction ℝ)) (i k : ℕ) (l : List ℕ)
    (hik : i < k) (hil : i < l.length) (hz : f (hardHBFactorAt l i) = 0) :
    hardHBOrderedValue (List.replicate k f ++ F) l = 0 := by
  induction i generalizing k l with
  | zero =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              have h : f a = 0 := by simpa [hardHBFactorAt] using hz
              rw [h,zero_mul]
  | succ i ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              rw [ih k l (by omega) (by simp only [List.length_cons] at hil; omega)
                (by simpa [hardHBFactorAt] using hz),mul_zero]
theorem hardHBOrderedCoeff_moebius_support {y : ℕ} {j : Fin 6} {l : List ℕ}
    (h : hardHBOrderedCoeff y j l ≠ 0) {i : ℕ} (hi : i < j.val+1)
    (hil : i < l.length) : hardHBFactorAt l i ≤ y := by
  by_contra! hn
  have h₀ : moebiusHead y (hardHBFactorAt l i) = 0 := by
    rw [moebiusHead,truncateLE_apply,if_neg (not_le_of_gt hn)]
  have hV : hardHBOrderedValue (hardHBOrderedFunctions y j) l = 0 := by
    unfold hardHBOrderedFunctions
    rw [List.append_assoc]
    exact hardHBOrderedValue_replicate_zero _ _ i _ _ hi hil h₀
  exact h (by simp [hardHBOrderedCoeff,hV])
private theorem hardHB_sixthRoot_le_longFloor {x a : ℝ} (hx : 32 ≤ x) (ha : a ≤ 2/5)
    {n : ℕ} (hxn : x < (n : ℝ)) :
    ⌊(2*x)^(1/6 : ℝ)⌋₊ ≤ ⌊(n : ℝ)^(1-2*a)⌋₊ := by
  have hx₀ : 0 < x := by linarith
  have hn₀ : 0 < (n : ℝ) := hx₀.trans hxn
  have hA : 0 ≤ 1-2*a := by linarith
  have hLog2 : 5*Real.log 2 ≤ Real.log x := by
    have hx' : (2 : ℝ)^5 ≤ x := calc
      _ = 32 := by norm_num
      _ ≤ _ := hx
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^5) hx'
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  apply Nat.floor_mono
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hn₀ _)).mp
  have hTwoX : 0 < 2*x := by positivity
  rw [Real.log_rpow hTwoX,Real.log_mul (by norm_num) hx₀.ne',Real.log_rpow hn₀]
  calc
    _ ≤ (1/5 : ℝ)*Real.log x := by linarith only [hLog2]
    _ ≤ (1-2*a)*Real.log x := mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (by linarith))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log hx₀ hxn.le) hA
theorem hardHBOrdered_nonzero_trichotomy {x a κ : ℝ} (hx : 32 ≤ x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) {n : ℕ}
    (hxn : x < (n : ℝ)) {j : Fin 6} {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x a κ n
    (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
      hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l := by
  let D := hardHBTriageCuts x a κ n
  change (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l ∨
    hardHBThreeLongTypeIII D j l ∨ hardHBThreeLongAboveShortCut D j l
  by_cases hII : (hardHBTypeIIBalancedSubsets D l).Nonempty
  · exact Or.inl hII
  by_cases hI : hardHBTypeIDominant D l
  · exact Or.inr (Or.inl hI)
  have hn : 1 < n := by exact_mod_cast (show (1 : ℝ) < (n : ℝ) by linarith)
  have hMu (i : ℕ) (his : i ∈ range l.length) (hi : i < j.val+1) :
      hardHBFactorAt l i ≤ D.long :=
    (hardHBOrderedCoeff_moebius_support hCoeff hi (mem_range.mp his)).trans
      (hardHB_sixthRoot_le_longFloor hx ha' hxn)
  have hThree := hardHBThreeLongFree_of_noBalanced_noDominant hn hl ha ha' hII hI hMu
  have hPos : 0 < hardHBShortProduct D l :=
    Nat.pos_of_dvd_of_pos ⟨_,(hardHBShortMul_longProduct D hl).symm⟩
      (zero_lt_one.trans hn)
  by_cases hCut : hardHBShortProduct D l ≤ D.short
  · exact Or.inr (Or.inr (Or.inl ⟨hII,hI,hThree,mem_Icc.mpr ⟨hPos,hCut⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hII,hI,hThree,lt_of_not_ge hCut⟩))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeICoefficient -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le
    (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L) :
    ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        rw [← Nat.map_div_right_divisors, card_map]
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ m.divisorsAntidiagonal, L * (L * (m.divisors.card : ℝ))^fs.length := by
          apply sum_le_sum
          intro v hv
          have hleft := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr : 0 < v.2 := Nat.pos_of_dvd_of_pos hright hm
          have hsub : v.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow : (L * (v.2.divisors.card : ℝ))^fs.length ≤
              (L * (m.divisors.card : ℝ))^fs.length :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound := ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, List.length_cons, pow_succ]
          ring
theorem hardHBOrderedFunction_norm_le (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X) :
    ‖f d‖ ≤ 1 + Real.log X := by
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  simp only [hardHBOrderedFunctions, List.mem_append, List.mem_replicate,
    List.mem_singleton, or_assoc] at hf
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead, truncateLE_apply]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one, norm_one] using hL
  · rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
theorem hardHBTypeI_freeFunction (y : ℕ) (j : Fin 6) {i : ℕ}
    (hi : i < 2*(j.val+1)) (hfree : j.val+1 ≤ i) :
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    L = (ζ : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log := by
  simp only [hardHBOrderedFunctions, List.append_assoc]
  have hm : (List.replicate (j.val+1) (moebiusHead y)).length ≤ i := by
    simpa only [List.length_replicate] using hfree
  simp only [List.getElem_append_right hm, List.length_replicate]
  by_cases h : i-(j.val+1) < j.val
  · left
    have hz : i-(j.val+1) < (List.replicate j.val (ζ : ArithmeticFunction ℝ)).length := by
      simpa only [List.length_replicate] using h
    rw [List.getElem_append_left hz, List.getElem_replicate]
  · right
    have hz : (List.replicate j.val (ζ : ArithmeticFunction ℝ)).length ≤ i-(j.val+1) := by
      simpa only [List.length_replicate] using Nat.le_of_not_lt h
    rw [List.getElem_append_right hz]
    simp only [List.length_replicate]
    have he : i-(j.val+1)-j.val = 0 := by omega
    simp [he]
theorem hardHBTypeI_shortCoefficient_norm_le {x : ℝ} (hx : 1 ≤ x)
    (P : ℕ) (j : Fin 6) {i : ℕ} (hi : i < 2*(j.val+1))
    {m : ℕ} (hm : 0 < m) (hmX : (m : ℝ) ≤ 2*x) :
    let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
    ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤ 20*((1+Real.log (2*x))*(m.divisors.card : ℝ))^11 := by
  dsimp only
  let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
  let gs := fs.take i ++ fs.drop (i+1)
  let L := 1+Real.log (2*x)
  have hX : 1 ≤ 2*x := by linarith
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hX]
  have hcard : 1 ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩⟩
  have hbase : 1 ≤ L*(m.divisors.card : ℝ) := one_le_mul_of_one_le_of_one_le hL hcard
  have hlen : gs.length ≤ 11 := by
    simp only [gs, List.length_append, List.length_take, List.length_drop,
      fs, hardHBOrderedFunctions_length]
    have hj := j.isLt
    omega
  have hprod : ‖gs.prod m‖ ≤ (L*(m.divisors.card : ℝ))^11 := by
    refine (hardHBArithmeticProduct_norm_le gs hm (zero_le_one.trans hL) ?_).trans
      (pow_le_pow_right₀ hbase hlen)
    intro f hf d hd
    have hf' : f ∈ fs := by
      rcases List.mem_append.mp hf with ht | hd'
      · exact List.mem_of_mem_take ht
      · exact List.mem_of_mem_drop hd'
    have hd₀ := Nat.pos_of_dvd_of_pos hd hm
    exact hardHBOrderedFunction_norm_le _ j hf' hX hd₀
      ((Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hmX)
  have hsign : ‖hardHBOrderedSign j‖ ≤ 20 := by
    fin_cases j <;> norm_num [hardHBOrderedSign, Real.norm_eq_abs]
  have hrough : ‖roughCoprimeWeight P m‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> norm_num
  change ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
      roughCoprimeWeight P m‖ ≤ _
  rw [← List.prod_append, norm_mul, norm_mul]
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul hsign hprod (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 20)) hrough
    (norm_nonneg _) (by positivity)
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
private theorem roughWeight_prod_cast_rpow (P : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    (∏ p ∈ P, ((f p : ℕ) : ℝ)^a) = ((∏ p ∈ P, f p : ℕ) : ℝ)^a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem roughOrdered_divisors_le_log_sq {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    {n : ℕ} (hn : n ≠ 0) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p : ℝ)) :
    (n.divisors.card : ℝ) ≤ (Real.log x)^2 := by
  let a := Real.log (Real.log x) / Real.log x
  have hx₀ : 0 < x := by linarith
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans hlog
  have hll₀ : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have ha : 0 ≤ a := div_nonneg hll₀.le hlog₀.le
  have hz : (roughSiftingThreshold x)^a = Real.exp 1 := by
    rw [roughSiftingThreshold, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow : x^a = Real.log x := by
    have heq : Real.log x * a = Real.log (Real.log x) := by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀, heq, Real.exp_log hlog₀]
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ)+1 ≤ ((p^n.factorization p : ℕ) : ℝ)^a := by
    have hp₂ : (2 : ℝ) ≤ (p : ℝ)^a := calc
      _ ≤ Real.exp 1 := by simpa only [add_comm, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      _ ≤ _ := hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m := n.factorization p
    change (m : ℝ)+1 ≤ ((p^m : ℕ) : ℝ)^a
    have htwo (k : ℕ) : (k : ℝ)+1 ≤ (2 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (2 : ℝ)^m := htwo m
      _ ≤ ((p : ℝ)^a)^m := pow_le_pow_left₀ (by norm_num) hp₂ m
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ) : ℝ)^a :=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _ = (n : ℝ)^a := by rw [roughWeight_prod_cast_rpow, hprod]
    _ ≤ (x*x)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _ = _ := by rw [Real.mul_rpow hx₀.le hx₀.le, hxpow, pow_two]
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
private theorem mem_hardHBBoxFunctions (P : ℕ) (F : ArithmeticFunction ℝ)
    (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ))
    (hF : F ∈ hardHBBoxFunctions P fs boxes) :
    ∃ f ∈ fs, ∃ B ∈ boxes, F = hardHBBoxFactor P f B := by
  change F ∈ fs.zipWith (hardHBBoxFactor P) boxes at hF
  induction fs generalizing boxes with
  | nil => simp at hF
  | cons f fs ih =>
    cases boxes with
    | nil => simp at hF
    | cons B boxes =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨f,List.mem_cons_self,B,List.mem_cons_self,rfl⟩
      · obtain ⟨g,hg,C,hC,hFC⟩ := ih boxes hF
        exact ⟨g,List.mem_cons_of_mem _ hg,C,List.mem_cons_of_mem _ hC,hFC⟩
private theorem mem_hardHBBoxAxisFactor {fs : List (ArithmeticFunction ℝ)} {labels : List Bool}
    {b : Bool} {F : ArithmeticFunction ℝ}
    (hF : F ∈ ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst) : F ∈ fs := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
  exact (List.of_mem_zip (List.mem_of_mem_filter hp)).1
private theorem hardHBBoxAxis_mul (fs : List (ArithmeticFunction ℝ)) (labels : List Bool)
    (hlen : labels.length = fs.length) :
    hardHBBoxAxis fs labels true * hardHBBoxAxis fs labels false = fs.prod := by
  induction fs generalizing labels with
  | nil =>
      cases labels with
      | nil => simp [hardHBBoxAxis]
      | cons _ _ => simp at hlen
  | cons F fs ih =>
      cases labels with
      | nil => simp at hlen
      | cons label labels =>
          have h := ih labels (by simpa only [List.length_cons,Nat.succ.injEq] using hlen)
          cases label <;> simp [hardHBBoxAxis] at h ⊢
          · rw [← h]; ac_rfl
          · rw [← h]; ac_rfl
private theorem hardHBBoxFunctions_value (P : ℕ) (fs : List (ArithmeticFunction ℝ))
    (boxes : List (Finset ℕ)) (l : List ℕ) (hbox : boxes.length = fs.length)
    (hl : l.length = fs.length) :
    hardHBOrderedValue (hardHBBoxFunctions P fs boxes) l =
      if List.Forall₂ (fun S n => n ∈ S) boxes l then
        hardHBOrderedValue fs l * roughCoprimeWeight P l.prod else 0 := by
  induction fs generalizing boxes l with
  | nil =>
      cases boxes with
      | cons _ _ => simp at hbox
      | nil =>
          cases l with
          | cons _ _ => simp at hl
          | nil => simp [hardHBBoxFunctions,hardHBOrderedValue,roughCoprimeWeight]
  | cons F fs ih =>
      cases boxes with
      | nil => simp at hbox
      | cons S boxes =>
          cases l with
          | nil => simp at hl
          | cons n l =>
              have h := ih boxes l (by simpa only [List.length_cons,Nat.succ.injEq] using hbox)
                (by simpa only [List.length_cons,Nat.succ.injEq] using hl)
              change (if n ∈ S ∧ n.Coprime P then F n else 0)*
                hardHBOrderedValue (hardHBBoxFunctions P fs boxes) l = _
              rw [h]
              by_cases hs : n ∈ S <;> by_cases hb : List.Forall₂ (fun S n => n ∈ S) boxes l <;>
                by_cases hc : n.Coprime P <;> by_cases hd : l.prod.Coprime P <;>
                simp [hs,hb,hc,hd,hardHBOrderedValue,roughCoprimeWeight,Nat.coprime_mul_iff_left] <;>
                rw [if_pos hd,if_pos hc,if_pos (And.intro hc hd)]
theorem hardHBOrderedBox_eq_twoAxis {P y n : ℕ} (j : Fin 6)
    (boxes : List (Finset ℕ)) (labels : List Bool)
    (hboxes : boxes.length = 2*(j.val+1)) (hlabels : labels.length = 2*(j.val+1)) :
    let F := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    (∑ l ∈ (hardHBOrderedOrderSupport n j).filter (List.Forall₂ (fun S u => u ∈ S) boxes),
      hardHBOrderedCoeff y j l * roughCoprimeWeight P n) =
      hardHBOrderedSign j * ∑ u ∈ n.divisorsAntidiagonal,
        hardHBBoxAxis F labels true u.1 * hardHBBoxAxis F labels false u.2 := by
  let fs := hardHBOrderedFunctions y j
  let F := hardHBBoxFunctions P fs boxes
  have hfs : fs.length = 2*(j.val+1) := hardHBOrderedFunctions_length y j
  have hF : F.length = 2*(j.val+1) := by
    simp [F,hardHBBoxFunctions,hfs,hboxes]
  change _ = hardHBOrderedSign j * ∑ u ∈ n.divisorsAntidiagonal,
    hardHBBoxAxis F labels true u.1 * hardHBBoxAxis F labels false u.2
  rw [← ArithmeticFunction.mul_apply,hardHBBoxAxis_mul F labels (hlabels.trans hF.symm),
    hardHBOrderedConvolution_apply,hF,mul_sum,sum_filter]
  apply sum_congr rfl
  intro l hl
  obtain ⟨_,hlen,hprod⟩ := mem_hardHBOrderedFactors_iff.mp hl
  rw [hardHBBoxFunctions_value P fs boxes l (hboxes.trans hfs.symm) (hlen.trans hfs.symm),hprod]
  by_cases h : List.Forall₂ (fun S u => u ∈ S) boxes l
  · simp only [if_pos h,hardHBOrderedCoeff,fs,mul_assoc]
  · simp only [if_neg h,mul_zero]
theorem hardHBBoxAxis_norm_le {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) :
    ‖hardHBBoxAxis (hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12 := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions y j
  let gs := hardHBBoxFunctions P fs boxes
  let axis := ((gs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
  let L := 1+Real.log (2*x)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hdiv : (n.divisors.card : ℝ) ≤ (Real.log x)^2 :=
    roughOrdered_divisors_le_log_sq hx hlog hn.ne' hnx (fun p hp =>
      roughSiftingThreshold_le_prime_of_coprime hrough (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have hlen : axis.length ≤ 12 := by
    have hs : axis.length ≤ gs.length := by
      dsimp only [axis]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
    have ht : gs.length ≤ fs.length := by
      simp only [gs,hardHBBoxFunctions,List.length_zipWith]
      exact min_le_left _ _
    exact hs.trans (ht.trans (by
      dsimp only [fs]
      rw [hardHBOrderedFunctions_length]
      have hj := j.isLt
      omega))
  have hf (F : ArithmeticFunction ℝ) (hF : F ∈ axis) (d : ℕ) (hd : d ∣ n) : ‖F d‖ ≤ L := by
    obtain ⟨f,hf,B,_,rfl⟩ := mem_hardHBBoxFunctions P F fs boxes (mem_hardHBBoxAxisFactor hF)
    have hd₀ := Nat.pos_of_dvd_of_pos hd hn
    have hdX : (d : ℝ) ≤ 2*x := (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    change ‖if d ∈ B ∧ d.Coprime P then f d else 0‖ ≤ L
    split_ifs
    · exact hardHBOrderedFunction_norm_le y j hf (by linarith) hd₀ hdX
    · simpa only [norm_zero] using (zero_le_one.trans hL)
  change ‖axis.prod n‖ ≤ (L*(Real.log x)^2)^12
  calc
    _ ≤ (L*(n.divisors.card : ℝ))^axis.length :=
      hardHBArithmeticProduct_norm_le axis hn (zero_le_one.trans hL) hf
    _ ≤ (L*(Real.log x)^2)^axis.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hL)) _
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL
      (one_le_pow₀ hlog.le)) hlen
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
end H1LowTail
end
end
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBMovingAxisBoundary -/
section
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
private theorem card_positive_integer_band (S : Finset ℕ) {c H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hS : ∀ n ∈ S, 0 < n ∧ |(n : ℝ)-c| ≤ H) :
    (S.card : ℝ) ≤ 2*H+2 := by
  let a := ⌊c-H-1⌋₊
  let b := ⌊c+H⌋₊
  have hSub : S ⊆ Ioc a b := by
    intro n hn
    obtain ⟨hn₀,he⟩ := hS n hn
    obtain ⟨hl,hu⟩ := abs_le.mp he
    refine mem_Ioc.mpr ⟨?_,Nat.le_floor (by linarith)⟩
    by_cases h : 0 ≤ c-H-1
    · have he : (a : ℝ) < (n : ℝ) := (Nat.floor_le h).trans_lt (by linarith)
      exact_mod_cast he
    · have he : a = 0 := Nat.floor_of_nonpos (le_of_not_ge h)
      simpa only [he] using hn₀
  have hAB : a ≤ b := Nat.floor_mono (by linarith)
  have ha : c-H-1 < (a : ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (b : ℝ) ≤ c+H := Nat.floor_le (add_nonneg hc hH)
  calc
    _ ≤ ((Ioc a b).card : ℝ) := by exact_mod_cast card_le_card hSub
    _ = (b : ℝ)-(a : ℝ) := by rw [Nat.card_Ioc,Nat.cast_sub hAB]
    _ ≤ _ := by linarith
private def hardHBMovingAxisFiber (N v : ℕ) (c H : ℝ) : Finset ℕ :=
  (Ioc 0 N).filter (fun n => v ∣ n ∧ |(n : ℝ)-c| ≤ H)
private theorem hardHBMovingAxisFiber_card (N : ℕ) {v : ℕ} (hv : 0 < v)
    {c H : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) :
    ((hardHBMovingAxisFiber N v c H).card : ℝ) ≤ 2*H*(v : ℝ)⁻¹+2 := by
  let T := hardHBMovingAxisFiber N v c H
  let U := T.image (fun n => n/v)
  have hV : (0 : ℝ) < v := by exact_mod_cast hv
  have hMem (n : ℕ) (hn : n ∈ T) : 0 < n ∧ v ∣ n ∧ |(n : ℝ)-c| ≤ H := by
    obtain ⟨hI,hD,hBand⟩ := mem_filter.mp hn
    exact ⟨(mem_Ioc.mp hI).1,hD,hBand⟩
  have hCard : U.card = T.card := card_image_iff.mpr (by
    intro a ha b hb he
    have h := congrArg (fun j : ℕ => j*v) he
    simpa only [Nat.div_mul_cancel (hMem a ha).2.1,Nat.div_mul_cancel (hMem b hb).2.1] using h)
  have hShape (a : ℕ) (ha : a ∈ U) : 0 < a ∧ |(a : ℝ)-c/(v : ℝ)| ≤ H/(v : ℝ) := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
    obtain ⟨hn₀,hDiv,hBand⟩ := hMem n hn
    have hMul := Nat.div_mul_cancel hDiv
    have hPos : 0 < n/v := Nat.pos_of_ne_zero (fun he =>
      hn₀.ne' (by simpa only [he,zero_mul] using hMul.symm))
    have hEq : ((n/v : ℕ) : ℝ) = (n : ℝ)/(v : ℝ) := by
      apply (eq_div_iff hV.ne').mpr
      exact_mod_cast hMul
    refine ⟨hPos,?_⟩
    rw [hEq,← sub_div,abs_div,abs_of_pos hV]
    exact div_le_div_of_nonneg_right hBand hV.le
  have h := card_positive_integer_band U (div_nonneg hc hV.le) (div_nonneg hH hV.le) hShape
  rw [hCard] at h
  simpa only [T,div_eq_mul_inv,mul_assoc] using h
def hardHBMovingAxisBadProducts (N V : ℕ) (c : ℕ → ℝ) (H : ℝ) : Finset ℕ :=
  (Icc 1 V).biUnion (fun v => hardHBMovingAxisFiber N v (c v) H)
theorem hardHBMovingAxisBadProducts_mem {N V n : ℕ} {c : ℕ → ℝ} {H : ℝ} :
    n ∈ hardHBMovingAxisBadProducts N V c H ↔
      n ∈ Ioc 0 N ∧ ∃ v ∈ Icc 1 V, v ∣ n ∧ |(n : ℝ)-c v| ≤ H := by
  constructor
  · intro h
    obtain ⟨v,hv,hn⟩ := mem_biUnion.mp h
    exact ⟨(mem_filter.mp hn).1,v,hv,(mem_filter.mp hn).2⟩
  · rintro ⟨hn,v,hv,hDiv,hBand⟩
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hn,hDiv,hBand⟩⟩
theorem hardHBMovingAxisBadProducts_card (N V : ℕ) (c : ℕ → ℝ) {H : ℝ}
    (hc : ∀ v ∈ Icc 1 V, 0 ≤ c v) (hH : 0 ≤ H) :
    ((hardHBMovingAxisBadProducts N V c H).card : ℝ) ≤
      2*H*(1+Real.log (V : ℝ))+2*(V : ℝ) := by
  have hHarm : (∑ v ∈ Icc 1 V, (v : ℝ)⁻¹) ≤ 1+Real.log (V : ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log V
  calc
    _ ≤ ∑ v ∈ Icc 1 V, ((hardHBMovingAxisFiber N v (c v) H).card : ℝ) := by
      exact_mod_cast (card_biUnion_le :
        (hardHBMovingAxisBadProducts N V c H).card ≤
          ∑ v ∈ Icc 1 V, (hardHBMovingAxisFiber N v (c v) H).card)
    _ ≤ ∑ v ∈ Icc 1 V, (2*H*(v : ℝ)⁻¹+2) :=
      sum_le_sum (fun v hv => hardHBMovingAxisFiber_card N
        (Nat.succ_le_iff.mp (mem_Icc.mp hv).1) (hc v hv) hH)
    _ = 2*H*(∑ v ∈ Icc 1 V, (v : ℝ)⁻¹)+2*(V : ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm (V : ℝ) (2 : ℝ)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hHarm
      (mul_nonneg (by norm_num) hH)) le_rfl
theorem hardHBMovingAxis_inverse_band {x R α : ℝ} {n v : ℕ}
    (hx : 1 ≤ x) (hn : (n : ℝ) ≤ 2*x) (hR : 1 ≤ R) (hR' : R ≤ 2)
    (hα : 1/5 ≤ α) (hα' : α ≤ 2/5)
    (hl : (n : ℝ)^α ≤ R*(v : ℝ)) (hu : (v : ℝ) ≤ R*(n : ℝ)^α) :
    (v : ℝ) ≤ 4*x^(2/5 : ℝ) ∧
      |(n : ℝ)-(v : ℝ)^(1/α : ℝ)| ≤ 62*(R-1)*x := by
  have hα₀ : 0 < α := by linarith
  have hβ : 0 ≤ 1/α := by positivity
  have hβ' : 1/α ≤ 5 := (div_le_iff₀ hα₀).mpr (by linarith)
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv₀ : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hInv : ((n : ℝ)^α)^(1/α : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul hn₀,show α*(1/α) = 1 by field_simp [hα₀.ne'],Real.rpow_one]
  have hRpow : R^(1/α : ℝ) ≤ R^5 :=
    (Real.rpow_le_rpow_of_exponent_le hR hβ').trans_eq (Real.rpow_natCast R 5)
  let c := (v : ℝ)^(1/α : ℝ)
  have hc : 0 ≤ c := Real.rpow_nonneg hv₀ _
  have hC : c ≤ R^5*(n : ℝ) := calc
    _ ≤ (R*(n : ℝ)^α)^(1/α : ℝ) := Real.rpow_le_rpow hv₀ hu hβ
    _ = R^(1/α : ℝ)*(n : ℝ) := by rw [Real.mul_rpow hR₀ (Real.rpow_nonneg hn₀ _),hInv]
    _ ≤ _ := mul_le_mul_of_nonneg_right hRpow hn₀
  have hN : (n : ℝ) ≤ R^5*c := calc
    _ = ((n : ℝ)^α)^(1/α : ℝ) := hInv.symm
    _ ≤ (R*(v : ℝ))^(1/α : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hn₀ _) hl hβ
    _ = R^(1/α : ℝ)*c := Real.mul_rpow hR₀ hv₀
    _ ≤ _ := mul_le_mul_of_nonneg_right hRpow hc
  have hRdiff : R^5-1 ≤ 31*(R-1) := by
    have h2 : R^2 ≤ (2 : ℝ)^2 := pow_le_pow_left₀ hR₀ hR' _
    have h3 : R^3 ≤ (2 : ℝ)^3 := pow_le_pow_left₀ hR₀ hR' _
    have h4 : R^4 ≤ (2 : ℝ)^4 := pow_le_pow_left₀ hR₀ hR' _
    norm_num at h2 h3 h4
    calc
      _ = (R-1)*(1+R+R^2+R^3+R^4) := by ring
      _ ≤ (R-1)*31 := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hR)
      _ = _ := mul_comm _ _
  have hRdiff₀ : 0 ≤ R^5-1 := sub_nonneg.mpr (by
    simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 5)
  have hSmall : (R^5-1)*(n : ℝ) ≤ 62*(R-1)*x := by
    calc
      _ ≤ (31*(R-1))*(2*x) := mul_le_mul hRdiff hn hn₀
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hR))
      _ = _ := by ring
  constructor
  · have hTwo : (2 : ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show α ≤ 1 by linarith))
    calc
      _ ≤ R*(n : ℝ)^α := hu
      _ ≤ 2*(2*x)^α :=
        mul_le_mul hR' (Real.rpow_le_rpow hn₀ hn hα₀.le) (Real.rpow_nonneg hn₀ _) (by norm_num)
      _ = 2*(2^α*x^α) := by rw [Real.mul_rpow (by norm_num) hx₀]
      _ ≤ 2*(2*x^α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hx₀ _))
          (by norm_num)
      _ = 4*x^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hα') (by norm_num)
  · change |(n : ℝ)-c| ≤ 62*(R-1)*x
    apply abs_le.mpr
    constructor
    · nlinarith only [hSmall,hC]
    · by_cases h : c ≤ (n : ℝ)
      · have h' := (mul_le_mul_of_nonneg_left h hRdiff₀).trans hSmall
        nlinarith only [h',hN]
      · have hWidth : 0 ≤ 62*(R-1)*x := by positivity
        linarith only [lt_of_not_ge h,hWidth]
private theorem hardHB_ratioBand_of_changed_strict {R a a' b b' : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha₁ : a ≤ R*a') (ha₂ : a' ≤ R*a) (hb₁ : b ≤ R*b') (hb₂ : b' ≤ R*b)
    (hChange : ¬(a < b ↔ a' < b')) :
    a ≤ R^2*b ∧ b ≤ R^2*a := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hR₂ : (1 : ℝ) ≤ R^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR 2
  by_cases h : a < b
  · have h' : b' ≤ a' := le_of_not_gt (fun h' => hChange (iff_of_true h h'))
    refine ⟨h.le.trans (le_mul_of_one_le_left hb hR₂),?_⟩
    calc
      _ ≤ R*b' := hb₁
      _ ≤ R*a' := mul_le_mul_of_nonneg_left h' hR₀
      _ ≤ R*(R*a) := mul_le_mul_of_nonneg_left ha₂ hR₀
      _ = _ := by ring
  · have h' : a' < b' := by
      by_contra! hh
      exact hChange (iff_of_false h (not_lt_of_ge hh))
    refine ⟨?_,(le_of_not_gt h).trans (le_mul_of_one_le_left ha hR₂)⟩
    calc
      _ ≤ R*a' := ha₁
      _ ≤ R*b' := mul_le_mul_of_nonneg_left h'.le hR₀
      _ ≤ R*(R*b) := mul_le_mul_of_nonneg_left hb₂ hR₀
      _ = _ := by ring
private theorem hardHB_power_comparable {R n n' α : ℝ} (hR : 1 ≤ R) (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (hα : 0 ≤ α) (hα' : α ≤ 1) (h : n ≤ R*n') :
    n^α ≤ R*n'^α := calc
  _ ≤ (R*n')^α := Real.rpow_le_rpow hn h hα
  _ = R^α*n'^α := Real.mul_rpow (zero_le_one.trans hR) hn'
  _ ≤ _ := mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le hR hα').trans_eq (Real.rpow_one R))
    (Real.rpow_nonneg hn' _)
theorem hardHBMovingAxis_changed_mem_ratioBand {R n n' v v' α : ℝ}
    (hR : 1 ≤ R) (hn : 0 ≤ n) (hn' : 0 ≤ n') (hv : 0 ≤ v)
    (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hn₁ : n ≤ R*n') (hn₂ : n' ≤ R*n) (hv₁ : v ≤ R*v') (hv₂ : v' ≤ R*v)
    (hChange : ¬(n^α < v ↔ n'^α < v') ∨ ¬(v < n^α ↔ v' < n'^α)) :
    n^α ≤ R^2*v ∧ v ≤ R^2*n^α := by
  have h₁ := hardHB_power_comparable hR hn hn' hα hα' hn₁
  have h₂ := hardHB_power_comparable hR hn' hn hα hα' hn₂
  have ha := Real.rpow_nonneg hn α
  rcases hChange with h | h
  · exact hardHB_ratioBand_of_changed_strict hR ha hv h₁ h₂ hv₁ hv₂ h
  · exact (hardHB_ratioBand_of_changed_strict hR hv ha hv₁ hv₂ h₁ h₂ h).symm
theorem eventually_hardHBMovingAxis_products_logSaving (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (R α : ℝ) (E : Finset ℕ),
      1 ≤ R → R ≤ 2 → R-1 ≤ ((Real.log x)^(A+1))⁻¹ →
      1/5 ≤ α → α ≤ 2/5 →
      (∀ n ∈ E, n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ∧ ∃ v : ℕ, v ∣ n ∧
        (n : ℝ)^α ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*(n : ℝ)^α) →
      (E.card : ℝ) ≤ 628*x/(Real.log x)^A := by
  obtain ⟨W,hW,hPow⟩ := powerSaving_absorbs_logLoss
    (by norm_num : (0 : ℝ) < 3/5) (A+1) 0
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop W] with x hx hlog hlogW
  intro R α E hR hR' hMesh hα hα' hBad
  let L := Real.log x
  let H := 62*x/L^(A+1)
  let V := ⌊4*x^(2/5 : ℝ)⌋₊
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hH : 0 ≤ H := div_nonneg (mul_nonneg (by norm_num) hx₀.le) (pow_nonneg hL.le _)
  have hV : (V : ℝ) ≤ 4*x^(2/5 : ℝ) := Nat.floor_le (by positivity)
  have hV₀ : 1 ≤ V := Nat.le_floor (calc
    _ ≤ 4*(1 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hx (by norm_num)) (by norm_num))
  have hLogV : 1+Real.log (V : ℝ) ≤ 5*L := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hV₀)) hV
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx₀ _).ne',Real.log_rpow hx₀] at h
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))
    dsimp only [L]
    linarith only [h,h4,hlog]
  have hScale : x^(2/5 : ℝ) ≤ x/L^A := by
    have hInitial : x^(2/5 : ℝ) ≤ W*x/(1+L)^(A+1) := by
      simpa only [L,show (1 : ℝ)-3/5 = 2/5 by norm_num,pow_zero,mul_one] using hPow (x := x) hx
    refine hInitial.trans ?_
    have hPos : 0 < 1+L := by linarith
    apply (div_le_div_iff₀ (pow_pos hPos _) (pow_pos hL _)).mpr
    have hW' : W ≤ 1+L := by dsimp only [L]; linarith
    have hLogPow : L^A ≤ (1+L)^A := pow_le_pow_left₀ hL.le (by linarith) _
    calc
      W*x*L^A = x*(W*L^A) := by ring
      _ ≤ x*((1+L)*(1+L)^A) := mul_le_mul_of_nonneg_left
        (mul_le_mul hW' hLogPow (pow_nonneg hL.le _) hPos.le) hx₀.le
      _ = _ := by rw [pow_succ]; ring
  have hSub : E ⊆ hardHBMovingAxisBadProducts ⌊2*x⌋₊ V (fun v => (v : ℝ)^(1/α : ℝ)) H := by
    intro n hn
    obtain ⟨hnI,v,hDiv,hLo,hHi⟩ := hBad n hn
    have hn₀ : 0 < n := (Nat.zero_le _).trans_lt (mem_Ioc.mp hnI).1
    have hn₂ : (n : ℝ) ≤ 2*x :=
      (Nat.cast_le.mpr (mem_Ioc.mp hnI).2).trans (Nat.floor_le (by positivity))
    obtain ⟨hUpper,hBand⟩ := hardHBMovingAxis_inverse_band hx hn₂ hR hR' hα hα' hLo hHi
    have hWidth : 62*(R-1)*x ≤ H := by
      calc
        _ = (62*x)*(R-1) := by ring
        _ ≤ (62*x)*(L^(A+1))⁻¹ := mul_le_mul_of_nonneg_left hMesh (by positivity)
        _ = _ := by simp only [H, div_eq_mul_inv]
    exact hardHBMovingAxisBadProducts_mem.mpr ⟨mem_Ioc.mpr ⟨hn₀,(mem_Ioc.mp hnI).2⟩,
      v,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hDiv hn₀,Nat.le_floor hUpper⟩,hDiv,hBand.trans hWidth⟩
  have hMass := hardHBMovingAxisBadProducts_card ⌊2*x⌋₊ V
    (fun v => (v : ℝ)^(1/α : ℝ))
    (fun v _ => Real.rpow_nonneg (Nat.cast_nonneg v) _) hH
  change (E.card : ℝ) ≤ 628*x/L^A
  calc
    _ ≤ ((hardHBMovingAxisBadProducts ⌊2*x⌋₊ V (fun v => (v : ℝ)^(1/α : ℝ)) H).card : ℝ) := by
      exact_mod_cast card_le_card hSub
    _ ≤ 2*H*(1+Real.log (V : ℝ))+2*(V : ℝ) := hMass
    _ ≤ 2*H*(5*L)+2*(4*x^(2/5 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLogV (by positivity))
        (mul_le_mul_of_nonneg_left hV (by norm_num))
    _ ≤ 2*H*(5*L)+2*(4*(x/L^A)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hScale (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by
      dsimp only [H]
      rw [pow_succ]
      field_simp [hL.ne'] <;> ring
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
/- H1ATypeI -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Head
noncomputable section
def typeIClassDefect (q r n : ℕ) : ℝ :=
  (if n % q = r % q then 1 else 0) -
    (if n.Coprime q then (1 : ℝ) / q.totient else 0)
private theorem typeIClassDefect_periodic (q r : ℕ) :
    Function.Periodic (typeIClassDefect q r) q := by
  intro n
  simp only [typeIClassDefect, Nat.add_mod_right, Nat.Coprime, Nat.gcd_add_self_left]
private theorem classIndicator_period {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (∑ n ∈ Ioc 0 q, if n % q = r % q then (1 : ℝ) else 0) = 1 := by
  classical
  let a := if r % q = 0 then q else r % q
  have ha : a ∈ Ioc 0 q := by
    have hmod := Nat.mod_lt r hq
    by_cases hr : r % q = 0
    · simp [a, hr, hq]
    · exact mem_Ioc.mpr ⟨by simpa [a, hr] using Nat.pos_of_ne_zero hr,
        by simpa [a, hr] using hmod.le⟩
  have hm : a % q = r % q := by
    by_cases hr : r % q = 0 <;> simp [a, hr]
  have hf : ((Ioc 0 q).filter (fun n => n % q = r % q)) = {a} := by
    ext n
    simp only [mem_filter, mem_singleton]
    refine ⟨fun hn => ?_, fun h => h ▸ ⟨ha, hm⟩⟩
    obtain ⟨hn0,hnq⟩ := mem_Ioc.mp hn.1
    have heq := hn.2
    by_cases hn : n = q
    · subst n
      have hr : r % q = 0 := by simpa using heq.symm
      simp [a, hr]
    · have hnq' : n < q := lt_of_le_of_ne hnq hn
      rw [Nat.mod_eq_of_lt hnq'] at heq
      have hr : r % q ≠ 0 := by omega
      simpa [a, hr] using heq
  rw [← sum_filter, hf, sum_singleton]
private theorem unitIndicator_prefix (q N : ℕ) :
    (∑ n ∈ Ioc 0 N, if n.Coprime q then (1 : ℝ) / q.totient else 0) =
      coprimePrefix N q / q.totient := by
  rw [coprimePrefix, sum_div]
  exact sum_congr rfl (fun n _ => by
    split_ifs with hn <;> simp [one_div])
private theorem prefix_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) = ∑ i ∈ range N, f (1+i) := by
  have he : Ioc 0 N = Ico 1 (1+N) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  simp [he, sum_Ico_eq_sum_range, Nat.add_comm]
private theorem abs_typeIDefect_prefix_le {q : ℕ} (hq : 0 < q) (r N : ℕ) :
    |∑ n ∈ Ioc 0 N, typeIClassDefect q r n| ≤ 1 := by
  classical
  let f : ℕ → ℝ := fun n => typeIClassDefect q r (1+n)
  have hp (n : ℕ) : f (n+q) = f n := by
    dsimp [f]
    rw [← Nat.add_assoc, typeIClassDefect_periodic q r (1+n)]
  have hqφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hzero : ∑ i ∈ range q, f i = 0 := by
    rw [show (∑ i ∈ range q, f i) = ∑ n ∈ Ioc 0 q, typeIClassDefect q r n from
      (prefix_eq_sum_range (typeIClassDefect q r) q).symm]
    unfold typeIClassDefect
    rw [sum_sub_distrib, classIndicator_period hq, unitIndicator_prefix,
      coprimePrefix_period, div_self hqφ, sub_self]
  have hper (d i : ℕ) : f (d*q+i) = f i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, hp, ih]
  have hblocks (d : ℕ) : ∑ i ∈ range (d*q), f i = 0 := by
    induction d with
    | zero => simp
    | succ d ih => simp only [Nat.succ_mul, sum_range_add, ih, hper, hzero, zero_add]
  have hsplit : N / q * q + N % q = N := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [prefix_eq_sum_range]
  change |∑ i ∈ range N, f i| ≤ _
  conv_lhs => rw [← hsplit, sum_range_add, hblocks, zero_add]
  simp_rw [hper]
  change |∑ i ∈ range (N % q), typeIClassDefect q r (1+i)| ≤ _
  rw [← prefix_eq_sum_range]
  unfold typeIClassDefect
  rw [sum_sub_distrib, unitIndicator_prefix]
  have hsub : Ioc 0 (N % q) ⊆ Ioc 0 q :=
    Ioc_subset_Ioc_right (Nat.mod_lt N hq).le
  have hclassle : (∑ n ∈ Ioc 0 (N % q), if n % q = r % q then (1 : ℝ) else 0) ≤ 1 := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 q, if n % q = r % q then (1 : ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by split_ifs <;> norm_num)
      _ = 1 := classIndicator_period hq r
  have hcop0 : 0 ≤ coprimePrefix (N % q) q := by
    exact sum_nonneg (fun n _ => by split_ifs <;> norm_num)
  have hcopq : coprimePrefix (N % q) q ≤ (q.totient : ℝ) := by
    rw [← coprimePrefix_period q]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by split_ifs <;> norm_num)
  have hclass0 : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 (N % q), if n % q = r % q then 1 else 0 :=
    sum_nonneg (fun n _ => by split_ifs <;> norm_num)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu0 : 0 ≤ coprimePrefix (N % q) q / (q.totient : ℝ) := div_nonneg hcop0 hφ.le
  have hu1 : coprimePrefix (N % q) q / (q.totient : ℝ) ≤ 1 := (div_le_one hφ).2 hcopq
  apply abs_le.mpr
  constructor <;> linarith only [hclass0,hclassle,hu0,hu1]
theorem abs_typeIClassDefect_interval_le {q : ℕ} (hq : 0 < q) (r A B : ℕ) :
    |∑ n ∈ Ioc A B, typeIClassDefect q r n| ≤ 2 := by
  by_cases hAB : A ≤ B
  · have hsub : Ioc 0 A ⊆ Ioc 0 B := Ioc_subset_Ioc_right hAB
    have he : Ioc 0 B \ Ioc 0 A = Ioc A B := by
      ext n
      simp only [mem_sdiff, mem_Ioc]
      omega
    rw [← he, sum_sdiff_eq_sub hsub]
    have h := add_le_add (abs_typeIDefect_prefix_le hq r B) (abs_typeIDefect_prefix_le hq r A)
    exact (abs_sub _ _).trans (by convert h using 1 <;> norm_num)
  · have he : Ioc A B = ∅ := Ioc_eq_empty_of_le (by omega)
    simp [he]
theorem abs_typeIClassDefect_mul_interval_le {q r m : ℕ} (hq : 0 < q)
    (hr : r.Coprime q) (A B : ℕ) :
    |∑ n ∈ Ioc A B, typeIClassDefect q r (m*n)| ≤ 2 := by
  classical
  by_cases hm : m.Coprime q
  · letI : NeZero q := ⟨hq.ne'⟩
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime m hm
    let v : ZMod q := (↑u⁻¹ : ZMod q) * (r : ZMod q)
    have hu : (u : ZMod q) = (m : ZMod q) := ZMod.coe_unitOfCoprime m hm
    have hres (n : ℕ) : (m*n) % q = r % q ↔ n % q = v.val % q := by
      rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
        Nat.cast_mul, ZMod.natCast_zmod_val, ← hu]
      constructor
      · intro h
        have hk := congrArg (fun y : ZMod q => (↑u⁻¹ : ZMod q) * y) h
        simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul, v] using hk
      · intro h
        rw [h]
        dsimp only [v]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have he (n : ℕ) : typeIClassDefect q r (m*n) = typeIClassDefect q v.val n := by
      have hcop : (m*n).Coprime q ↔ n.Coprime q :=
        ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2,
          fun h => Nat.coprime_mul_iff_left.mpr ⟨hm,h⟩⟩
      simp only [typeIClassDefect,hres n,hcop]
    simp_rw [he]
    exact abs_typeIClassDefect_interval_le hq v.val A B
  · have hzero (n : ℕ) : typeIClassDefect q r (m*n) = 0 := by
      have hcop : ¬ (m*n).Coprime q := by
        rw [Nat.coprime_mul_iff_left]
        exact fun h => hm h.1
      have hres : (m*n) % q ≠ r % q := by
        intro he
        apply hcop
        change (m*n).gcd q = 1
        calc
          _ = q.gcd (m*n) := Nat.gcd_comm _ _
          _ = ((m*n)%q).gcd q := Nat.gcd_rec _ _
          _ = (r%q).gcd q := by rw [he]
          _ = q.gcd r := (Nat.gcd_rec _ _).symm
          _ = r.gcd q := Nat.gcd_comm _ _
          _ = 1 := hr
      simp [typeIClassDefect, hcop, hres]
    simp_rw [hzero]
    simp
end
end H1Head
end
/- H1BTypeIIIHardHBTypeIReturn -/
section
noncomputable section
open Finset
open Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBTypeIShortProduct (l : List ℕ) (i : ℕ) : ℕ :=
  hardHBIndexedProduct l ((range l.length).erase i)
theorem hardHBTypeIShortProduct_mul {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length) :
    hardHBTypeIShortProduct l i * hardHBFactorAt l i = n := by
  have h := prod_erase_mul (range l.length) (hardHBFactorAt l) hi
  exact h.trans ((hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2)
theorem hardHBTypeIDominantSlot_iff_short_lt {x a κ : ℝ} {n i : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length) :
    (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i ↔
      (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1)
  have hv : 0 < (hardHBFactorAt l i : ℝ) := Nat.cast_pos.mpr (hardHBOrderedFactor_pos hl hi)
  have hProd : (hardHBTypeIShortProduct l i : ℝ)*(hardHBFactorAt l i : ℝ) = n := by
    exact_mod_cast hardHBTypeIShortProduct_mul hl hi
  have hPow : 0 < (n : ℝ)^a := Real.rpow_pos_of_pos hn _
  have hUpper : (n : ℝ)^(1-a) = (n : ℝ)/(n : ℝ)^a := by
    apply (eq_div_iff hPow.ne').mpr
    rw [← Real.rpow_add hn,show 1-a+a = (1 : ℝ) by ring,Real.rpow_one]
  change ⌊(n : ℝ)^(1-a)⌋₊ < hardHBFactorAt l i ↔ _
  rw [Nat.floor_lt (Real.rpow_nonneg hn.le _),hUpper,div_lt_iff₀ hPow]
  calc
    _ ↔ (hardHBTypeIShortProduct l i : ℝ)*(hardHBFactorAt l i : ℝ) <
        (n : ℝ)^a*(hardHBFactorAt l i : ℝ) := by rw [hProd,mul_comm ((n : ℝ)^a)]
    _ ↔ _ := mul_lt_mul_iff_left₀ hv
private theorem hardHBTypeI_factor_le_short_of_ne {n i u : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hu : u ∈ range l.length) (hne : u ≠ i) :
    hardHBFactorAt l u ≤ hardHBTypeIShortProduct l i := by
  have hProd := hardHBTypeIShortProduct_mul hl hi
  have hm : 0 < hardHBTypeIShortProduct l i :=
    Nat.pos_of_dvd_of_pos ⟨_,hProd.symm⟩ (Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1)
  exact Nat.le_of_dvd hm (dvd_prod_of_mem (hardHBFactorAt l) (mem_erase.mpr ⟨hne,hu⟩))
theorem hardHBTypeI_noBalanced_of_slot {x a κ : ℝ} {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hDom : (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i) :
    ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty := by
  let m := hardHBTypeIShortProduct l i
  have hProd := hardHBTypeIShortProduct_mul hl hi
  have hn : 0 < n := Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1
  have hm : 0 < m := Nat.pos_of_dvd_of_pos ⟨_,hProd.symm⟩ hn
  have hSmall : (m : ℝ) < (n : ℝ)^a :=
    (hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom
  have hLarge : (n : ℝ)^(1-a) < (hardHBFactorAt l i : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hDom
  rintro ⟨T,hT⟩
  have hT' := mem_filter.mp hT
  have hS := mem_powerset.mp hT'.1
  have hB := (hardHBTriage_balanced_iff x a κ n _).mp hT'.2
  by_cases hIn : i ∈ T
  · have hv : hardHBFactorAt l i ∣ hardHBIndexedProduct l T :=
      dvd_prod_of_mem (hardHBFactorAt l) hIn
    have hPos : 0 < hardHBIndexedProduct l T :=
      prod_pos (fun v hv => hardHBOrderedFactor_pos hl (hS hv))
    exact (not_le_of_gt (hLarge.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hPos hv)))) hB.2
  · have hSub : T ⊆ (range l.length).erase i :=
      fun v hv => mem_erase.mpr ⟨fun he => hIn (he ▸ hv),hS hv⟩
    have hDvd : hardHBIndexedProduct l T ∣ m :=
      prod_dvd_prod_of_subset _ _ (hardHBFactorAt l) hSub
    exact (not_le_of_gt ((Nat.cast_le.mpr (Nat.le_of_dvd hm hDvd)).trans_lt hSmall)) hB.1
theorem hardHBTypeIDominantSlot_free {x a κ : ℝ} {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hDom : (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    j.val+1 ≤ i := by
  by_contra! hif
  have hx₀ : 0 ≤ x := by linarith
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have h2x : 2*x ≤ x^2 := by nlinarith [mul_nonneg hx₀ (show 0 ≤ x-2 by linarith)]
  have hY : (2*x)^(1/6 : ℝ) ≤ (n : ℝ)^(1-a) := calc
    _ ≤ (x^2)^(1/6 : ℝ) := Real.rpow_le_rpow (by positivity) h2x (by norm_num)
    _ = x^(1/3 : ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx₀]
      norm_num
    _ ≤ (n : ℝ)^(1/3 : ℝ) := Real.rpow_le_rpow hx₀ hxn.le (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hCut := hardHBOrderedCoeff_moebius_support hCoeff hif (mem_range.mp hi)
  exact (not_lt_of_ge (hCut.trans (Nat.floor_mono hY))) hDom
theorem hardHBTypeI_priority_iff_unique_free {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5)
    (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x a κ n
    (¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l) ↔
      ∃! i, i ∈ range l.length ∧ j.val+1 ≤ i ∧ (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a := by
  let D := hardHBTriageCuts x a κ n
  constructor
  · rintro ⟨_,i,hi,hDom⟩
    refine ⟨i,⟨hi,hardHBTypeIDominantSlot_free hx hxn ha hl hi hDom hCoeff,
      (hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom⟩,?_⟩
    rintro u ⟨hu,_,hSmall⟩
    by_contra hne
    have hOther := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl hu).mpr hSmall
    have hOther' := (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hOther
    have hLess : (hardHBFactorAt l u : ℝ) < (n : ℝ)^a :=
      (Nat.cast_le.mpr (hardHBTypeI_factor_le_short_of_ne hl hi hu hne)).trans_lt
        ((hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom)
    have hPower : (n : ℝ)^a ≤ (n : ℝ)^(1-a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (not_lt_of_ge (hLess.le.trans hPower)) hOther'
  · rintro ⟨i,⟨hi,_,hSmall⟩,_⟩
    have hDom := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl hi).mpr hSmall
    exact ⟨hardHBTypeI_noBalanced_of_slot hl hi hDom,⟨i,hi,hDom⟩⟩
def hardHBTypeIAxisDomain (x Y a : ℝ) (q m e : ℕ) : Finset ℕ :=
  (Icc 1 ⌊2*x⌋₊).filter (fun k =>
    let n := m*(e*k)
    originalTypeIIIHardShell x Y n q ∧ (m : ℝ) < (n : ℝ)^a)
theorem hardHBTypeIAxisDomain_isInterval {x Y a : ℝ} (ha : 0 ≤ a)
    (q m e : ℕ) :
    ∃ A B : ℕ, B ≤ ⌊2*x⌋₊ ∧ hardHBTypeIAxisDomain x Y a q m e = Ioc A B := by
  let S := hardHBTypeIAxisDomain x Y a q m e
  have hConv (k u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (huk : u ≤ k) (hkv : k ≤ v) : k ∈ S := by
    obtain ⟨huI,huS,huD⟩ := mem_filter.mp hu
    obtain ⟨hvI,hvS,_⟩ := mem_filter.mp hv
    have hU := Nat.mul_le_mul_left m (Nat.mul_le_mul_left e huk)
    have hV := Nat.mul_le_mul_left m (Nat.mul_le_mul_left e hkv)
    have hUR : ((m*(e*u) : ℕ) : ℝ) ≤ (m*(e*k) : ℕ) := Nat.cast_le.mpr hU
    have hVR : ((m*(e*k) : ℕ) : ℝ) ≤ (m*(e*v) : ℕ) := Nat.cast_le.mpr hV
    have hSq := Nat.pow_le_pow_left hU 2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp huI).1.trans huk,hkv.trans (mem_Icc.mp hvI).2⟩,
      ⟨huS.1.trans_le hUR,hVR.trans hvS.2.1,huS.2.2.1.trans hSq,hV.trans_lt hvS.2.2.2⟩,
      huD.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _) hUR ha)⟩
  by_cases hS : S.Nonempty
  · let A := S.min' hS
    let B := S.max' hS
    have hA : A ∈ S := min'_mem _ _
    have hB : B ∈ S := max'_mem _ _
    have hA₁ := (mem_Icc.mp (mem_filter.mp hA).1).1
    refine ⟨A-1,B,(mem_Icc.mp (mem_filter.mp hB).1).2,?_⟩
    ext k
    rw [mem_Ioc]
    exact ⟨fun hk => ⟨by have := min'_le S k hk; omega,le_max' S k hk⟩,
      fun hk => hConv k A B hA hB (by omega) hk.2⟩
  · refine ⟨0,0,Nat.zero_le _,?_⟩
    change S = Ioc 0 0
    rw [not_nonempty_iff_eq_empty.mp hS]
    simp
theorem hardHBTypeI_exists_unit_residue {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w) :
    ∃ r, r.Coprime w ∧ ∀ n, hardHBPrimeDiscrepancy w n = H1Head.typeIClassDefect w r n := by
  letI : NeZero w := ⟨hw.ne'⟩
  have hTwo : IsUnit (2 : ZMod w) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 w).mpr hOdd
  obtain ⟨u,hu⟩ := hTwo.neg
  let r := (u : ZMod w).val
  have hr : (r : ZMod w) = -2 := (ZMod.natCast_zmod_val _).trans hu
  refine ⟨r,ZMod.val_coe_unit_coprime u,?_⟩
  intro n
  have hCong : n % w = r % w ↔ (n : ZMod w) = -2 := by
    rw [← ZMod.natCast_eq_natCast_iff',hr]
  rw [hardHBPrimeDiscrepancy_eq_negTwo]
  simp only [H1Head.typeIClassDefect,hCong,one_div]
theorem hardHBTypeIPrimeDefect_interval_le {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w)
    (m A B : ℕ) :
    ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy w (m*k) : ℂ)‖ ≤ 2 := by
  obtain ⟨r,hr,hEq⟩ := hardHBTypeI_exists_unit_residue hw hOdd
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  simpa only [hEq] using H1Head.abs_typeIClassDefect_mul_interval_le (m := m) hw hr A B
private theorem hardHBTypeI_natLog_monotone (e : ℕ) :
    Monotone (fun k : ℕ => Real.log ((e*k : ℕ) : ℝ)) := by
  intro k l hkl
  by_cases hk : e*k = 0
  · simp only [hk,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left e hkl))
theorem hardHBTypeIPrimeDefect_log_interval_le {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w)
    (m e A B : ℕ) :
    ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy w ((m*e)*k) : ℂ) *
      (Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤ 4*Real.log ((e*B : ℕ) : ℝ) := by
  let g (k : ℕ) := Real.log ((e*k : ℕ) : ℝ)
  have hMono := hardHBTypeI_natLog_monotone e
  by_cases hAB : A ≤ B
  · have hVar : (∑ u ∈ Ico A B, ‖(g u : ℂ)-(g (u+1) : ℂ)‖) = g B-g A := by
      calc
        _ = ∑ u ∈ Ico A B, (g (u+1)-g u) := by
          apply sum_congr rfl
          intro u hu
          rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (hMono (Nat.le_succ u))),neg_sub]
        _ = _ := by
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ B hAB ih => rw [sum_Ico_succ_top hAB,ih]; ring
    have h := complex_box_abel_norm_le hAB
      (fun k => (hardHBPrimeDiscrepancy w ((m*e)*k) : ℂ)) (fun k => (g k : ℂ))
      2 (by norm_num) (fun u _ => hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A u)
    have hgA : 0 ≤ g A := Real.log_natCast_nonneg _
    have hgB : 0 ≤ g B := Real.log_natCast_nonneg _
    rw [Complex.norm_of_nonneg hgB,hVar] at h
    exact h.trans (by change _ ≤ 4*g B; linarith)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hAB),sum_empty,norm_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
private theorem hardHBTypeI_firstFactor_dvd (z : HardOriginalAtom) :
    z.2.2.1 ∣ hardAssemblyAtomProduct z := by
  refine ⟨roughShortTupleProduct z.2.1*z.2.2.2.1*z.2.2.2.2,?_⟩
  simp only [hardAssemblyAtomProduct,hardOriginalProduct]
  ac_rfl
private theorem hardHBTypeI_firstFactor_rough_eq {P D N : ℕ} {z : HardOriginalAtom}
    (hP : P ≠ 0) (hn : hardAssemblyAtomProduct z ∈ Ioc 0 N)
    (he : hardAssemblyAtomProduct z ∉ H1Transfer.TwoDivisor.truncationExceptions P D N) :
    roughCoprimeWeight P z.2.2.1 = roughTruncatedWeight P D z.2.2.1 := by
  let d := z.2.2.1
  let n := hardAssemblyAtomProduct z
  have hDvd : d ∣ n := hardHBTypeI_firstFactor_dvd z
  have hn₀ : 0 < n := (mem_Ioc.mp hn).1
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hDvd hn₀
  have hdN : d ≤ N := (Nat.le_of_dvd hn₀ hDvd).trans (mem_Ioc.mp hn).2
  have hEx : d ∉ H1Transfer.TwoDivisor.truncationExceptions P D N := by
    intro h
    obtain ⟨e,heP,hed⟩ := mem_biUnion.mp h
    exact he (mem_biUnion.mpr ⟨e,heP,mem_filter.mpr ⟨hn,(mem_filter.mp hed).2.trans hDvd⟩⟩)
  exact H1Transfer.TwoDivisor.coprime_indicator_eq_truncated_of_not_exception hP
    (mem_Ioc.mpr ⟨hd₀,hdN⟩) hEx
private theorem hardHBTypeI_firstFactor_rough_norm_le (P D : ℕ) (z : HardOriginalAtom)
    (hn : 0 < hardAssemblyAtomProduct z) :
    ‖(roughCoprimeWeight P z.2.2.1 : ℂ)-(roughTruncatedWeight P D z.2.2.1 : ℂ)‖ ≤
      2*(hardAssemblyAtomProduct z).divisors.card := by
  let n := hardAssemblyAtomProduct z
  let d := z.2.2.1
  have hDvd : d ∣ n := hardHBTypeI_firstFactor_dvd z
  have hd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hDvd hn).ne'
  have hC : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩ :
      0 < n.divisors.card)
  have hDN : (d.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (show d.divisors ⊆ n.divisors from fun u hu =>
      Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hu).1.trans hDvd,hn.ne'⟩)
  have hρ : ‖(roughCoprimeWeight P d : ℂ)‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> norm_num
  have hμ : ‖(roughTruncatedWeight P D d : ℂ)‖ ≤ (d.divisors.card : ℝ) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using roughTruncatedWeight_abs_le (P := P) (D := D) hd
  exact (norm_sub_le _ _).trans ((add_le_add hρ (hμ.trans hDN)).trans (by linarith))
section
theorem eventually_hardHBTypeI_firstFactor_rough_logSaving (hEst : H1ReturnData)
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom) (F : HardOriginalAtom → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      (∀ z ∈ T, z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ Ioc 0 ⌊2*x⌋₊) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z)+
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖∑ z ∈ T, F z*((roughCoprimeWeight P z.2.2.1 : ℂ)-
        (roughTruncatedWeight P D z.2.2.1 : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  let J := hardAssemblyFixedSavingDepth A (a+1) b k
  obtain ⟨C₁,hC₁,hExc⟩ := (eventually_roughSiftingPrimeProduct_exceptions_logSaving (hEst := hEst))
    η (J : ℝ) hη (Nat.cast_nonneg _)
  obtain ⟨C,hC,hCore⟩ := hardAssemblyProjectedAtoms_logSaving A (a+1) b k
    (C₀ := 2*C₀) (CE := 2*C₁) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hExc,Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hExcX hx hlog
  intro W T F
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let N := ⌊2*x⌋₊
  let E := H1Transfer.TwoDivisor.truncationExceptions P D N
  let U := T.filter (fun z => hardAssemblyAtomProduct z ∈ E)
  let G (z : HardOriginalAtom) := F z*((roughCoprimeWeight P z.2.2.1 : ℂ)-
    (roughTruncatedWeight P D z.2.2.1 : ℂ))
  dsimp only
  intro hT hW hF
  have hP : P ≠ 0 := by
    apply ne_of_gt
    unfold P roughSiftingPrimeProduct
    exact prod_pos fun p hp => (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
  have hE : E ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨_,_,hnD⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hnD).1
  have hCount : (E.card : ℝ) ≤ (2*C₁)*x/(Real.log x)^J := calc
    _ ≤ C₁*(N : ℝ)*(Real.log x)^(-(J : ℝ)) := hExcX N
    _ ≤ _ := by
      rw [Real.rpow_neg (zero_le_one.trans hlog),Real.rpow_natCast,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ 2*x by positivity)) hC₁.le
      convert hh using 1 <;> ring
  have hIdent : (∑ z ∈ T, G z) = ∑ z ∈ U, G z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hU
    have he : hardAssemblyAtomProduct z ∉ E := fun h => hU (mem_filter.mpr ⟨hz,h⟩)
    dsimp only [G]
    rw [hardHBTypeI_firstFactor_rough_eq hP (hT z hz).2 he,sub_self,mul_zero]
  change ‖∑ z ∈ T, G z‖ ≤ _
  rw [hIdent]
  refine hCore hx hlog W U E G hE hCount
    (fun z hz => (hT z (mem_filter.mp hz).1).1) hW (fun z hz => (mem_filter.mp hz).2) ?_
  intro z hz
  let n := hardAssemblyAtomProduct z
  let K := hardBandResidueWeight z.1 n+hardBandPrincipalWeight z.1 n
  have hn : 0 < n := (mem_Ioc.mp (hT z (mem_filter.mp hz).1).2).1
  have hD := hardHBTypeI_firstFactor_rough_norm_le P D z hn
  have hFK := hF z (mem_filter.mp hz).1
  change ‖G z‖ ≤ _
  dsimp only [G]
  rw [norm_mul]
  refine (mul_le_mul hFK hD (norm_nonneg _) ?_).trans_eq ?_
  · exact (norm_nonneg _).trans hFK
  · simp only [pow_succ,n,K]
    ring
end
theorem hardHBTypeIAxisDomain_image_dvd {x Y a : ℝ} (hY : Y ≤ 2*x)
    (q : ℕ) {m e : ℕ} (hm : 0 < m) (he : 0 < e) :
    (hardHBTypeIAxisDomain x Y a q m e).image (fun k => e*k) =
      (hardHBTypeIAxisDomain x Y a q m 1).filter (fun d => e ∣ d) := by
  ext d
  constructor
  · intro hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    obtain ⟨hkI,hkShell,hkD⟩ := mem_filter.mp hk
    have hk₀ : 0 < k := (mem_Icc.mp hkI).1
    have hle : e*k ≤ m*(e*k) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (e*k) (show 1 ≤ m from hm)
    have hHi : e*k ≤ ⌊2*x⌋₊ :=
      Nat.le_floor ((Nat.cast_le.mpr hle).trans (hkShell.2.1.trans hY))
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (Nat.mul_pos he hk₀),hHi⟩,?_,?_⟩,dvd_mul_right _ _⟩
    · simpa only [one_mul] using hkShell
    · simpa only [one_mul] using hkD
  · intro hd
    obtain ⟨hd,hDiv⟩ := mem_filter.mp hd
    obtain ⟨k,rfl⟩ := hDiv
    obtain ⟨hkI,hkShell,hkD⟩ := mem_filter.mp hd
    have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun hz => by
      have h := (mem_Icc.mp hkI).1
      simp [hz] at h)
    have hle : k ≤ e*k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ e from he)
    refine mem_image.mpr ⟨k,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_le_iff.mpr hk₀,hle.trans (mem_Icc.mp hkI).2⟩,?_,?_⟩,rfl⟩
    · simpa only [one_mul] using hkShell
    · simpa only [one_mul] using hkD
theorem hardHBTypeI_truncatedAxis_expand {x Y a : ℝ} (hY : Y ≤ 2*x)
    (q P D : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0) (F : ℕ → ℂ) :
    (∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1, (roughTruncatedWeight P D d : ℂ)*F d) =
      ∑ e ∈ P.divisors.filter (fun e => e ≤ D), (ArithmeticFunction.moebius e : ℂ)*
        ∑ k ∈ hardHBTypeIAxisDomain x Y a q m e, F (e*k) := by
  let V := P.divisors.filter (fun e => e ≤ D)
  let T := hardHBTypeIAxisDomain x Y a q m 1
  calc
    _ = ∑ d ∈ T, ∑ e ∈ V, if e ∣ d then (ArithmeticFunction.moebius e : ℂ)*F d else 0 := by
      apply sum_congr rfl
      intro d hd
      simp only [roughTruncatedWeight,Complex.ofReal_sum,sum_mul,V]
      apply sum_congr rfl
      intro e he
      split_ifs <;> simp
    _ = ∑ e ∈ V, ∑ d ∈ T, if e ∣ d then (ArithmeticFunction.moebius e : ℂ)*F d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      have he₀ : 0 < e := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (mem_filter.mp he).1).1 (Nat.pos_of_ne_zero hP)
      rw [← sum_filter,← hardHBTypeIAxisDomain_image_dvd hY q hm he₀,
        sum_image (fun _ _ _ _ h => mul_left_cancel₀ he₀.ne' h),mul_sum]
theorem hardHBTypeI_ordered_slot_sum {x a κ : ℝ} {n : ℕ} (j : Fin 6)
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5) (F : List ℕ → ℂ) :
    let D := hardHBTriageCuts x a κ n
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    let S := hardHBOrderedOrderSupport n j
    (∑ l ∈ S.filter (fun l => ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l),
      (hardHBOrderedCoeff y j l : ℂ)*F l) =
      ∑ i ∈ Ico (j.val+1) (2*(j.val+1)),
        ∑ l ∈ S.filter (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a),
          (hardHBOrderedCoeff y j l : ℂ)*F l := by
  let D := hardHBTriageCuts x a κ n
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let S := hardHBOrderedOrderSupport n j
  let I := Ico (j.val+1) (2*(j.val+1))
  let P (l : List ℕ) := ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l
  let Q (l : List ℕ) (i : ℕ) := (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a
  let G (l : List ℕ) := (hardHBOrderedCoeff y j l : ℂ)*F l
  change (∑ l ∈ S.filter P, G l) = ∑ i ∈ I, ∑ l ∈ S.filter (fun l => Q l i), G l
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have hLen : l.length = 2*(j.val+1) := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  by_cases hCoeff : hardHBOrderedCoeff y j l = 0
  · simp [G,hCoeff]
  · have hSlot : P l ↔ ∃! i, i ∈ range l.length ∧ j.val+1 ≤ i ∧ Q l i :=
      hardHBTypeI_priority_iff_unique_free (κ := κ) hx hxn ha hl hCoeff
    by_cases hSel : P l
    · obtain ⟨u,⟨hu,hFree,hSmall⟩,hUnique⟩ := hSlot.mp hSel
      have hU : I.filter (Q l) = {u} := by
        ext i
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hi,hi'⟩
          exact hUnique i ⟨mem_range.mpr (hLen.symm ▸ (mem_Ico.mp hi).2),(mem_Ico.mp hi).1,hi'⟩
        · rintro rfl
          exact ⟨mem_Ico.mpr ⟨hFree,hLen ▸ mem_range.mp hu⟩,hSmall⟩
      rw [if_pos hSel,← sum_filter,hU,sum_singleton]
    · rw [if_neg hSel]
      symm
      apply sum_eq_zero
      intro i hi
      apply if_neg
      intro hSmall
      have hDom := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl
        (mem_range.mpr ((mem_Ico.mp hi).2.trans_eq hLen.symm))).mpr hSmall
      have hr : i ∈ range l.length := mem_range.mpr ((mem_Ico.mp hi).2.trans_eq hLen.symm)
      exact hSel ⟨hardHBTypeI_noBalanced_of_slot hl hr hDom,⟨i,hr,hDom⟩⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIITypeIConvolution -/
section
open Finset
namespace H1Tail.TypeIII
variable {R : Type*} [CommSemiring R]
def markedLongFactor (n : ℕ) (long : ArithmeticFunction R) (K : ℕ → ℕ → R) :
    ArithmeticFunction R :=
  ⟨fun d => long d * K (n/d) d, by simp⟩
theorem markedLongFactor_ordered_value (n d : ℕ)
    (pre post : List (ArithmeticFunction R)) (p s : List ℕ)
    (long : ArithmeticFunction R) (K : ℕ → ℕ → R) (hLen : pre.length = p.length) :
    ((pre ++ markedLongFactor n long K :: post).zipWith (fun f v => f v) (p ++ d :: s)).prod =
      ((pre ++ long :: post).zipWith (fun f v => f v) (p ++ d :: s)).prod * K (n/d) d := by
  induction pre generalizing p with
  | nil =>
    have hp : p = [] := List.length_eq_zero_iff.mp hLen.symm
    subst p
    change (long d * K (n/d) d) * (post.zipWith (fun f v => f v) s).prod = _
    simpa only [List.nil_append, List.zipWith_cons_cons, List.prod_cons] using
      (mul_right_comm (long d) (K (n/d) d) (post.zipWith (fun f v => f v) s).prod)
  | cons f pre ih =>
    cases p with
    | nil => simp at hLen
    | cons v p =>
      have hp : pre.length = p.length := by simpa only [List.length_cons, Nat.succ.injEq] using hLen
      simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons, ih p hp, mul_assoc]
theorem markedLongFactor_convolution (n : ℕ) (pre post : List (ArithmeticFunction R))
    (long : ArithmeticFunction R) (K : ℕ → ℕ → R) :
    (pre ++ markedLongFactor n long K :: post).prod n =
      ∑ md ∈ n.divisorsAntidiagonal, (pre.prod * post.prod) md.1 * long md.2 * K md.1 md.2 := by
  rw [List.prod_append, List.prod_cons, show
    pre.prod * (markedLongFactor n long K * post.prod) =
      (pre.prod * post.prod) * markedLongFactor n long K by ac_rfl, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro md hmd
  obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hmd
  have hd : 0 < md.2 := Nat.pos_of_dvd_of_pos ⟨md.1, by rw [← hprod, mul_comm]⟩ (Nat.pos_of_ne_zero hn)
  have hm : n/md.2 = md.1 := hprod ▸ Nat.mul_div_cancel _ hd
  change (pre.prod * post.prod) md.1 * (long md.2 * K (n/md.2) md.2) = _
  rw [hm, mul_assoc]
theorem sum_divisor_pairs_eq_sum_short_long (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 N, ∑ md ∈ n.divisorsAntidiagonal, F md.1 md.2) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => m*d ≤ N), F m d := by
  classical
  let U := Icc 1 N
  have hDisj : (↑U : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ k _ hne
    refine disjoint_left.mpr fun md hn hk => hne ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hn).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hk).1
  have hUnion : U.biUnion Nat.divisorsAntidiagonal =
      (U ×ˢ U).filter (fun md => md.1*md.2 ≤ N) := by
    ext md
    simp only [mem_biUnion, mem_filter, mem_product]
    constructor
    · rintro ⟨n, hn, hmd⟩
      obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hmd
      have hnData := mem_Icc.mp hn
      have hnPos : 0 < n := hnData.1
      have hmDvd : md.1 ∣ n := ⟨md.2, he.symm⟩
      have hdDvd : md.2 ∣ n := ⟨md.1, by rw [← he, mul_comm]⟩
      exact ⟨⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hmDvd hnPos, (Nat.le_of_dvd hnPos hmDvd).trans hnData.2⟩,
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdDvd hnPos, (Nat.le_of_dvd hnPos hdDvd).trans hnData.2⟩⟩,
        he.symm ▸ hnData.2⟩
    · rintro ⟨⟨hm, hd⟩, hN⟩
      have hpos : 0 < md.1*md.2 := Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hd).1
      exact ⟨md.1*md.2, mem_Icc.mpr ⟨hpos, hN⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩
  calc
    _ = ∑ md ∈ U.biUnion Nat.divisorsAntidiagonal, F md.1 md.2 := (sum_biUnion hDisj).symm
    _ = ∑ md ∈ U ×ˢ U, if md.1*md.2 ≤ N then F md.1 md.2 else 0 := by rw [hUnion, sum_filter]
    _ = _ := by rw [sum_product]; simp only [U, sum_filter]
end H1Tail.TypeIII
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
theorem κ_max : κ ≤ 1/1000 := by norm_num [κ]
variable {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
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
theorem shell_identity (x : ℝ) (w : ℕ) :
    (∑ n ∈ shellPrimes x,
        (((if w ∣ n+2 then (1 : ℝ) else 0) - (w.totient : ℝ)⁻¹) : ℂ)) =
      (shellPrimeDiscrepancy x w : ℂ) := by
  simp [shellPrimeDiscrepancy,Complex.ofReal_sum,Finset.sum_sub_distrib,
    Nat.dvd_iff_mod_eq_zero,div_eq_mul_inv,nsmul_eq_mul]
  simp only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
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
/- H1BTypeIIFullLevelWuRectangleReturn -/
section
noncomputable section
open Finset H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
namespace H1Tail.TypeIII
private theorem sum_hardHBPrimeDiscrepancy_eq_bilinear (T U : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :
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
theorem hardHBOrderedRectangle_discrepancy_eq_bilinear {P y : ℕ} (j : Fin 6)
    (boxes : List (Finset ℕ)) (labels : List Bool)
    (hBoxes : boxes.length = 2*(j.val+1)) (hLabels : labels.length = 2*(j.val+1))
    (S T U : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (d : ℕ) :
    let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    let α := hardHBBoxAxis fs labels true
    let β := hardHBBoxAxis fs labels false
    (∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ U)) →
    (∑ s ∈ S, (∑ l ∈ (hardHBOrderedOrderSupport s j).filter
      (List.Forall₂ (fun B n => n ∈ B) boxes), hardHBOrderedCoeff y j l*roughCoprimeWeight P s) *
      hardHBPrimeDiscrepancy d s) =
      hardHBOrderedSign j*bilinearDiscrepancy T U α β (-2) d := by
  intro fs α β hSupp
  let K (p : ℕ × ℕ) := α p.1*β p.2*hardHBPrimeDiscrepancy d (p.1*p.2)
  let R := T ×ˢ U
  let V := R.filter (fun p => p.1*p.2 ∈ S)
  have hMap (p : ℕ × ℕ) (hp : p ∈ V) : p.1*p.2 ∈ S := (mem_filter.mp hp).2
  have hFiber (s : ℕ) (hs : s ∈ S) : V.filter (fun p => p.1*p.2 = s) ⊆ s.divisorsAntidiagonal := by
    intro p hp
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,(hS s hs).ne'⟩
  have hTerm (s : ℕ) (hs : s ∈ S) :
      (∑ p ∈ s.divisorsAntidiagonal, α p.1*β p.2)*hardHBPrimeDiscrepancy d s =
        ∑ p ∈ V.filter (fun p => p.1*p.2 = s), K p := by
    rw [sum_mul]
    have hCong (p : ℕ × ℕ) (hp : p ∈ s.divisorsAntidiagonal) :
        α p.1*β p.2*hardHBPrimeDiscrepancy d s = K p := by
      dsimp only [K]
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    calc
      _ = ∑ p ∈ s.divisorsAntidiagonal, K p := sum_congr rfl hCong
      _ = _ := by
        symm
        apply sum_subset (hFiber s hs)
        intro p hp hpOut
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hZero : α p.1*β p.2 = 0 := by
          by_contra hn
          have hPair := (hSupp p.1 p.2 hn).mp (he.symm ▸ hs)
          exact hpOut (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr hPair,he.symm ▸ hs⟩,he⟩)
        simp only [K,hZero,zero_mul]
  have hAll : (∑ p ∈ V, K p) = ∑ p ∈ R, K p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hpOut
    have hZero : α p.1*β p.2 = 0 := by
      by_contra hn
      exact hpOut (mem_filter.mpr ⟨hp,(hSupp p.1 p.2 hn).mpr (mem_product.mp hp)⟩)
    simp only [K,hZero,zero_mul]
  calc
    _ = ∑ s ∈ S, hardHBOrderedSign j*(∑ p ∈ s.divisorsAntidiagonal, α p.1*β p.2)*
        hardHBPrimeDiscrepancy d s := by
      apply sum_congr rfl
      intro s hs
      rw [hardHBOrderedBox_eq_twoAxis j boxes labels hBoxes hLabels]
    _ = hardHBOrderedSign j*(∑ s ∈ S, ∑ p ∈ V.filter (fun p => p.1*p.2 = s), K p) := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => by rw [mul_assoc,hTerm s hs]
    _ = hardHBOrderedSign j*(∑ p ∈ V, K p) :=
      congrArg (hardHBOrderedSign j*·) (sum_fiberwise_of_maps_to hMap K)
    _ = _ := by
      rw [hAll]
      simp only [R,sum_product,K,sum_hardHBPrimeDiscrepancy_eq_bilinear]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuMovingSelector -/
section
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem hardHBIndexedProduct_mul_complement {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {I : Finset ℕ} (hI : I ⊆ range l.length) :
    hardHBIndexedProduct l I*hardHBIndexedProduct l (range l.length \ I) = n := by
  rw [mul_comm]
  exact (prod_sdiff (f := hardHBFactorAt l) hI).trans
    ((hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2)
theorem hardHBTypeIIBalancedSubset_mem_iff_products {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {I : Finset ℕ} (hI : I ⊆ range l.length) :
    I ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l ↔
      (n : ℝ)^a ≤ (hardHBIndexedProduct l I : ℝ) ∧
        (n : ℝ)^a ≤ (hardHBIndexedProduct l (range l.length \ I) : ℝ) := by
  let p := hardHBIndexedProduct l I
  let q := hardHBIndexedProduct l (range l.length \ I)
  have hn : 0 < n := Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1
  have hpq : p*q = n := hardHBIndexedProduct_mul_complement hl hI
  have hpq' : (p : ℝ)*(q : ℝ) = (n : ℝ) := by exact_mod_cast hpq
  have hna : (0 : ℝ) < (n : ℝ)^a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hPow : (n : ℝ)^a*(n : ℝ)^(1-a) = (n : ℝ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn),show a+(1-a) = (1 : ℝ) by ring,Real.rpow_one]
  have hUpper : (p : ℝ) ≤ (n : ℝ)^(1-a) ↔ (n : ℝ)^a ≤ (q : ℝ) := by
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mul_ne_zero_iff.mp (hpq.symm ▸ hn.ne' : p*q ≠ 0)).1)
    calc
      _ ↔ (n : ℝ)^a*(p : ℝ) ≤ (n : ℝ)^a*(n : ℝ)^(1-a) := (mul_le_mul_iff_of_pos_left hna).symm
      _ ↔ (p : ℝ)*(n : ℝ)^a ≤ (p : ℝ)*(q : ℝ) := by rw [hPow,hpq',mul_comm ((n : ℝ)^a) (p : ℝ)]
      _ ↔ _ := mul_le_mul_iff_of_pos_left hp
  rw [hardHBTypeIIBalancedSubsets,mem_filter,mem_powerset,hardHBTriage_balanced_iff]
  change (I ⊆ range l.length ∧ (n : ℝ)^a ≤ (p : ℝ) ∧ (p : ℝ) ≤ (n : ℝ)^(1-a)) ↔
    (n : ℝ)^a ≤ (p : ℝ) ∧ (n : ℝ)^a ≤ (q : ℝ)
  rw [and_iff_right hI,hUpper]
private theorem hardHBIndexedProduct_le_of_relative {R : ℝ} (hR : 1 ≤ R)
    {l l' : List ℕ} {I : Finset ℕ} (hI : I.card ≤ 12)
    (hComp : ∀ i ∈ I, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ)) :
    (hardHBIndexedProduct l I : ℝ) ≤ R^12*(hardHBIndexedProduct l' I : ℝ) := by
  simp only [hardHBIndexedProduct,Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ I, R*(hardHBFactorAt l' i : ℝ) :=
      prod_le_prod (fun _ _ => Nat.cast_nonneg _) hComp
    _ = R^I.card*(∏ i ∈ I, (hardHBFactorAt l' i : ℝ)) := by rw [prod_mul_distrib,prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hI) (by positivity)
theorem hardHBTypeIIBalancedSubset_changed_mem_ratioBand {x a κ R : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hR : 1 ≤ R)
    {n n' : ℕ} {j : Fin 6} {l l' : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hl' : l' ∈ hardHBOrderedOrderSupport n' j)
    (hComp : ∀ i ∈ range l.length, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ) ∧
      (hardHBFactorAt l' i : ℝ) ≤ R*(hardHBFactorAt l i : ℝ))
    {I : Finset ℕ} (hI : I ⊆ range l.length)
    (hChange : ¬(I ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l ↔
      I ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n') l')) :
    ∃ v : ℕ, v ∣ n ∧ (n : ℝ)^a ≤ R^24*(v : ℝ) ∧ (v : ℝ) ≤ R^24*(n : ℝ)^a := by
  let N := range l.length
  let J := N \ I
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hLen' := (mem_hardHBOrderedFactors_iff.mp hl').2.1
  have hEq : l'.length = l.length := hLen'.trans hLen.symm
  have hN : N.card ≤ 12 := by
    have hj := j.isLt
    simpa only [N,card_range] using (show l.length ≤ 12 by omega)
  have hCmp (S : Finset ℕ) (hS : S ⊆ N) :
      (hardHBIndexedProduct l S : ℝ) ≤ R^12*(hardHBIndexedProduct l' S : ℝ) ∧
        (hardHBIndexedProduct l' S : ℝ) ≤ R^12*(hardHBIndexedProduct l S : ℝ) := by
    exact ⟨hardHBIndexedProduct_le_of_relative hR ((card_le_card hS).trans hN)
      (fun i hi => (hComp i (hS hi)).1),hardHBIndexedProduct_le_of_relative hR ((card_le_card hS).trans hN)
      (fun i hi => (hComp i (hS hi)).2)⟩
  have hn := hCmp N Subset.rfl
  have hProd : hardHBIndexedProduct l N = n := (hardHBIndexedProduct_range l).trans
    (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hProd' : hardHBIndexedProduct l' N = n' := by
    dsimp only [N]
    rw [← hEq,hardHBIndexedProduct_range,(mem_hardHBOrderedFactors_iff.mp hl').2.2]
  have hn' : (n : ℝ) ≤ R^12*(n' : ℝ) ∧ (n' : ℝ) ≤ R^12*(n : ℝ) := by
    simpa only [hProd,hProd'] using hn
  have hI' : I ⊆ range l'.length := by rw [hEq]; exact hI
  rw [hardHBTypeIIBalancedSubset_mem_iff_products hl hI,
    hardHBTypeIIBalancedSubset_mem_iff_products hl' hI',hEq] at hChange
  have hFlip : ∃ S ∈ ({I,J} : Finset (Finset ℕ)), ¬((hardHBIndexedProduct l S : ℝ) < (n : ℝ)^a ↔
      (hardHBIndexedProduct l' S : ℝ) < (n' : ℝ)^a) := by
    by_contra! hSame
    apply hChange
    have hI₀ := not_congr (hSame I (mem_insert_self ..))
    have hJ₀ := not_congr (hSame J (mem_insert_of_mem (mem_singleton_self _)))
    simp only [not_lt] at hI₀ hJ₀
    exact and_congr hI₀ hJ₀
  obtain ⟨S,hS,hS'⟩ := hFlip
  have hSub : S ⊆ N := by
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact hI
    · exact sdiff_subset
  have hBound := hardHBMovingAxis_changed_mem_ratioBand (R := R^12)
    (one_le_pow₀ hR) (Nat.cast_nonneg n) (Nat.cast_nonneg n') (Nat.cast_nonneg (hardHBIndexedProduct l S))
    ha ha' hn'.1 hn'.2 (hCmp S hSub).1 (hCmp S hSub).2 (Or.inr hS')
  rw [← pow_mul] at hBound
  refine ⟨hardHBIndexedProduct l S,?_,hBound⟩
  exact ⟨hardHBIndexedProduct l (range l.length \ S),(hardHBIndexedProduct_mul_complement hl hSub).symm⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedGeometry -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace H1Tail.TypeIII
def hardHBFixedShortProduct (l : List ℕ) (L : Finset ℕ) : ℕ :=
  hardHBIndexedProduct l (range l.length \ L)
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedBoundary -/
section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace H1Tail.TypeIII
private theorem card_integer_band (E : Finset ℕ) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hBase : lo ≤ hi) (hE : ∀ n ∈ E, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) :
    (E.card : ℝ) ≤ hi-lo+1 := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hNonempty
  · simp only [card_empty,Nat.cast_zero]
    linarith
  let u := ⌈lo⌉₊
  let v := ⌊hi⌋₊
  have hle (n : ℕ) (hn : n ∈ E) : u ≤ n ∧ n ≤ v :=
    ⟨Nat.ceil_le.mpr (hE n hn).1,Nat.le_floor (hE n hn).2⟩
  obtain ⟨n,hn⟩ := hNonempty
  have huv : u ≤ v := (hle n hn).1.trans (hle n hn).2
  have hSub : E ⊆ Icc u v := fun n hn => mem_Icc.mpr (hle n hn)
  have hu : lo ≤ (u : ℝ) := Nat.le_ceil _
  have hv : (v : ℝ) ≤ hi := Nat.floor_le (hlo.trans hBase)
  calc
    _ ≤ ((Icc u v).card : ℝ) := by exact_mod_cast card_le_card hSub
    _ = (v : ℝ)+1-u := by rw [Nat.card_Icc,Nat.cast_sub (by omega : u ≤ v+1)]; push_cast; rfl
    _ ≤ _ := by linarith
private theorem card_near_nonneg (E : Finset ℕ) {c H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hE : ∀ n ∈ E, |(n : ℝ)-c| ≤ H) :
    (E.card : ℝ) ≤ 2*H+1 := by
  have h := card_integer_band E (lo := max 0 (c-H)) (hi := c+H) (le_max_left ..)
    (max_le (add_nonneg hc hH) (by linarith)) (fun n hn => by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hE n hn)
      exact ⟨max_le (Nat.cast_nonneg n) (by linarith),by linarith⟩)
  linarith only [h,le_max_right (0 : ℝ) (c-H)]
theorem hardHBFixedShort_products_card_le {x c R : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (hR : 1 ≤ R) (hR₂ : R ≤ 2) (E : Finset ℕ)
    (hE : ∀ n ∈ E, 0 < n ∧ (n : ℝ) ≤ 2*x ∧
      ∃ v : ℕ, v ∣ n ∧ c ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*c) :
    (E.card : ℝ) ≤ 8*x*((R-1)+c⁻¹) := by
  let V := (Icc 1 ⌊R*c⌋₊).filter (fun v : ℕ => c ≤ R*(v : ℝ))
  let F (v : ℕ) := (Ioc 0 ⌊2*x⌋₊).filter (fun n : ℕ => v ∣ n)
  have hR₀ := zero_lt_one.trans_le hR
  have hLo : 0 ≤ c/R := (div_pos hc hR₀).le
  have hUp : c/R ≤ R*c := by
    calc
      _ ≤ c := div_le_self hc.le hR
      _ ≤ _ := le_mul_of_one_le_left hc.le hR
  have hV (v : ℕ) (hv : v ∈ V) : 0 < v ∧ c/R ≤ (v : ℝ) ∧ (v : ℝ) ≤ R*c := by
    obtain ⟨hI,hc'⟩ := mem_filter.mp hv
    exact ⟨(mem_Icc.mp hI).1,(div_le_iff₀ hR₀).mpr (by simpa only [mul_comm] using hc'),
      (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le (mul_nonneg hR₀.le hc.le))⟩
  have hCardV := card_integer_band V hLo hUp (fun v hv => (hV v hv).2)
  have hcInv : R*c-c/R ≤ 2*(R-1)*c := by
    have hr : (2-R)*R ≤ 1 := by nlinarith [sq_nonneg (R-1)]
    have h := mul_le_mul_of_nonneg_right hr hc.le
    have h' : (2-R)*c ≤ c/R := (le_div_iff₀ hR₀).mpr (by linarith)
    linarith
  have hCardF (v : ℕ) (hv : v ∈ V) : ((F v).card : ℝ) ≤ 2*x*R/c := by
    let Q := (F v).image (fun n => n/v)
    have hv₀ : 0 < (v : ℝ) := Nat.cast_pos.mpr (hV v hv).1
    have hQ : Q.card = (F v).card := card_image_iff.mpr (by
      intro a ha b hb hEq
      have hMul := congrArg (fun n : ℕ => n*v) hEq
      simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,
        Nat.div_mul_cancel (mem_filter.mp hb).2] using hMul)
    have hQin : Q ⊆ Ioc 0 ⌊2*x/(v : ℝ)⌋₊ := by
      intro u hu
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
      obtain ⟨hB,hd⟩ := mem_filter.mp hn
      have hD := Nat.div_mul_cancel hd
      have hN := (mem_Ioc.mp hB).1
      have hDpos : 0 < n/v := Nat.pos_of_ne_zero (fun he => by
        rw [he,zero_mul] at hD
        exact hN.ne' hD.symm)
      refine mem_Ioc.mpr ⟨hDpos,Nat.le_floor ((le_div_iff₀ hv₀).mpr ?_)⟩
      rw [← Nat.cast_mul,hD]
      exact (Nat.cast_le.mpr (mem_Ioc.mp hB).2).trans (Nat.floor_le (by positivity))
    have hQle := card_le_card hQin
    rw [Nat.card_Ioc,Nat.sub_zero,hQ] at hQle
    calc
      _ ≤ 2*x/(v : ℝ) := (Nat.cast_le.mpr hQle).trans (Nat.floor_le (by positivity))
      _ ≤ 2*x/(c/R) := div_le_div_of_nonneg_left (by positivity) (div_pos hc hR₀) (hV v hv).2.1
      _ = _ := by rw [div_div_eq_mul_div]
  have hCover : E ⊆ V.biUnion F := by
    intro n hn
    obtain ⟨hn₀,hn₂,v,hd,h₁,h₂⟩ := hE n hn
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd hn₀,Nat.le_floor h₂⟩,h₁⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn₀,Nat.le_floor hn₂⟩,hd⟩⟩
  have hB : 0 ≤ 2*x*R/c := by positivity
  calc
    _ ≤ ((V.biUnion F).card : ℝ) := by exact_mod_cast card_le_card hCover
    _ ≤ ∑ v ∈ V, ((F v).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := V) (t := F))
    _ ≤ ∑ _v ∈ V, 2*x*R/c := sum_le_sum hCardF
    _ = (V.card : ℝ)*(2*x*R/c) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ (2*(R-1)*c+1)*(2*x*R/c) := mul_le_mul_of_nonneg_right (by linarith only [hCardV,hcInv]) hB
    _ ≤ (2*(R-1)*c+1)*(2*x*2/c) := by gcongr
    _ ≤ _ := by
      have hX : 0 ≤ x/c := div_nonneg hx hc.le
      apply (le_div_iff₀ hc).mp at hX
      rw [inv_eq_one_div]
      field_simp [hc.ne']
      nlinarith
namespace ThreeLong
def nearDivisor (R c : ℝ) (n : ℕ) : Prop :=
  ∃ v : ℕ, v ∣ n ∧ c ≤ R*(v : ℝ) ∧ (v : ℝ) ≤ R*c
theorem eventually_boundaryProducts_card {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y a R : ℝ) (E : Finset ℕ),
      x ≤ Y → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 → 1 ≤ R → R ≤ 2 →
      R-1 ≤ ((Real.log x)^(A+1))⁻¹ →
      (∀ n ∈ E, n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧
        (nearDivisor R ((n : ℝ)^(1-2*a)) n ∨ nearDivisor R ((n : ℝ)^a) n ∨
         nearDivisor R (x^κ) n ∨ |(n : ℝ)-x| ≤ 2*x*(R-1) ∨ |(n : ℝ)-Y| ≤ 2*x*(R-1))) →
      (E.card : ℝ) ≤ 1290*x/(Real.log x)^A := by
  have hPower : ∀ᶠ x : ℝ in atTop, (log x)^A ≤ x^κ := by
    have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) hκ).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h,eventually_ge_atTop (1 : ℝ)] with x h hx
    simpa only [rpow_natCast,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (pow_nonneg (log_nonneg hx) A),abs_of_nonneg (rpow_nonneg (by linarith : 0 ≤ x) κ)] using h
  filter_upwards [eventually_hardHBMovingAxis_products_logSaving A,hPower,
    eventually_ge_atTop (1 : ℝ),tendsto_log_atTop.eventually_ge_atTop 1] with x hMove hPow hx hLog
  intro Y a R E hxY hY ha ha' hR hR₂ hMesh hE
  let H := 2*x*(R-1)
  let E₁ := E.filter (fun n : ℕ => nearDivisor R ((n : ℝ)^(1-2*a)) n)
  let E₂ := E.filter (fun n : ℕ => nearDivisor R ((n : ℝ)^a) n)
  let E₃ := E.filter (nearDivisor R (x^κ))
  let E₄ := E.filter (fun n : ℕ => |(n : ℝ)-x| ≤ H)
  let E₅ := E.filter (fun n : ℕ => |(n : ℝ)-Y| ≤ H)
  have hL := zero_lt_one.trans_le hLog
  have hF (n : ℕ) (hn : n ∈ E) : n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ :=
    mem_Ioc.mpr ⟨(mem_Ioc.mp (hE n hn).1).1,(mem_Ioc.mp (hE n hn).1).2.trans (Nat.floor_mono hY)⟩
  have h₁ := hMove R (1-2*a) E₁ hR hR₂ hMesh (by linarith) (by linarith)
    (fun n hn => ⟨hF n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have h₂ := hMove R a E₂ hR hR₂ hMesh (by linarith) ha'
    (fun n hn => ⟨hF n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have h₃ := hardHBFixedShort_products_card_le (zero_le_one.trans hx)
    (rpow_pos_of_pos (zero_lt_one.trans_le hx) κ) hR hR₂ E₃ (fun n hn => by
      have h := mem_Ioc.mp (hF n (mem_filter.mp hn).1)
      exact ⟨(Nat.zero_le _).trans_lt h.1,(Nat.cast_le.mpr h.2).trans (Nat.floor_le (by positivity)),(mem_filter.mp hn).2⟩)
  have hH : 0 ≤ H := mul_nonneg (by linarith) (sub_nonneg.mpr hR)
  have h₄ := card_near_nonneg E₄ (zero_le_one.trans hx) hH (fun n hn => (mem_filter.mp hn).2)
  have h₅ := card_near_nonneg E₅ (zero_le_one.trans (hx.trans hxY)) hH (fun n hn => (mem_filter.mp hn).2)
  have hInv := inv_anti₀ (pow_pos hL A) hPow
  have hStep : ((log x)^(A+1))⁻¹ ≤ ((log x)^A)⁻¹ := by
    refine inv_anti₀ (pow_pos hL A) ?_
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hL.le _) hLog
  have hSize : 1 ≤ x/(log x)^A := (le_div_iff₀ (pow_pos hL _)).mpr
    (by simpa only [one_mul,rpow_one] using hPow.trans (rpow_le_rpow_of_exponent_le hx hκ₁))
  have h₃' : (E₃.card : ℝ) ≤ 16*x/(log x)^A := by
    apply h₃.trans
    rw [div_eq_mul_inv]
    calc
      _ ≤ 8*x*(((log x)^A)⁻¹+((log x)^A)⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (hMesh.trans hStep) hInv) (by positivity)
      _ = _ := by ring
  have hH' : H ≤ 2*(x/(log x)^A) := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (hMesh.trans hStep) (by positivity : 0 ≤ 2*x)).trans_eq (by ring)
  have hCover : E ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅))) := by
    intro n hn
    simpa only [mem_union,mem_filter,hn,true_and,E₁,E₂,E₃,E₄,E₅,H] using (hE n hn).2
  have hSum : (E.card : ℝ) ≤ (E₁.card : ℝ)+(E₂.card : ℝ)+(E₃.card : ℝ)+(E₄.card : ℝ)+(E₅.card : ℝ) := by
    have h := card_le_card hCover
    have h₀ := card_union_le E₁ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))
    have h₁ := card_union_le E₂ (E₃ ∪ (E₄ ∪ E₅))
    have h₂ := card_union_le E₃ (E₄ ∪ E₅)
    have h₃ := card_union_le E₄ E₅
    exact_mod_cast (show E.card ≤ E₁.card+E₂.card+E₃.card+E₄.card+E₅.card by omega)
  have hScale : 0 ≤ x/(log x)^A := zero_le_one.trans hSize
  rw [mul_div_assoc] at h₁ h₂ h₃' ⊢
  linarith only [h₁,h₂,h₃',h₄,h₅,hH',hSize,hScale,hSum]
end ThreeLong
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortOrderedMesh -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.ThreeLong
abbrev Slots (j : Fin 6) := Fin (2*(j.val+1))
def axis (x h : ℝ) (k : ℕ) : Finset ℕ :=
  hardOriginalCellAxis h (Ioc 0 ⌊2*x⌋₊) k
def rectangles (x h : ℝ) (j : Fin 6) : Finset (Slots j → ℕ) :=
  Fintype.piFinset (fun _ => range (originalLogCellIndex h ⌊2*x⌋₊+1))
def boxes (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : List (Finset ℕ) :=
  List.ofFn (fun i => axis x h (k i))
def domain (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : Finset (Slots j → ℕ) :=
  Fintype.piFinset (fun i => axis x h (k i))
def coordinates {j : Fin 6} (l : List ℕ) (i : Slots j) : ℕ :=
  hardHBFactorAt l i.val
def key (h : ℝ) {j : Fin 6} (l : List ℕ) (i : Slots j) : ℕ :=
  originalLogCellIndex h (coordinates l i)
theorem axis_as_Ioc {x h : ℝ} (hh : 0 < h) (k : ℕ) : ∃ lo hi, axis x h k = Ioc lo hi := by
  rcases (axis x h k).eq_empty_or_nonempty with he | hn
  · exact ⟨0,0,by simp [he]⟩
  obtain ⟨lo,hi,hEq⟩ := hardOriginalCellAxis_interval hh 0 ⌊2*x⌋₊ k hn
  change axis x h k = Icc lo hi at hEq
  have hlohi : lo ≤ hi := by
    obtain ⟨n,hn⟩ := hn
    rw [hEq] at hn
    exact (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
  have hlo : 0 < lo := by
    have hm := mem_Icc.mpr (show lo ≤ lo ∧ lo ≤ hi from ⟨le_rfl,hlohi⟩)
    rw [← hEq] at hm
    exact (mem_Ioc.mp (mem_filter.mp hm).1).1
  refine ⟨lo-1,hi,?_⟩
  ext n
  rw [hEq,mem_Icc,mem_Ioc]
  omega
theorem boxes_are_Ioc {x h : ℝ} (hh : 0 < h) {j : Fin 6} (k : Slots j → ℕ) :
    ∀ B ∈ boxes x h k, ∃ lo hi, B = Ioc lo hi := by
  intro B hB
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hB
  exact axis_as_Ioc hh (k i)
theorem ofFn_coordinates {j : Fin 6} {l : List ℕ} (hl : l.length = 2*(j.val+1)) :
    List.ofFn (coordinates (j := j) l) = l := by
  apply List.ext_getElem
  · rw [List.length_ofFn,hl]
  · intro i h1 h2
    simp only [List.getElem_ofFn,coordinates,hardHBFactorAt,getElem!_pos l i h2]
theorem coordinates_ofFn {j : Fin 6} (u : Slots j → ℕ) (i : Slots j) :
    coordinates (List.ofFn u) i = u i := by
  have hi : i.val < (List.ofFn u).length := by simpa only [List.length_ofFn] using i.isLt
  simp only [coordinates,hardHBFactorAt,getElem!_pos (List.ofFn u) i.val hi,List.getElem_ofFn]
private theorem coordinates_in_interval {x : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) (i : Slots j) :
    coordinates l i ∈ Ioc 0 ⌊2*x⌋₊ := by
  obtain ⟨hn₀,hLen,hProd⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hi : i.val ∈ range l.length := by rw [mem_range,hLen]; exact i.isLt
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i.val ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hProd] at hd
  exact mem_Ioc.mpr ⟨hardHBOrderedFactor_pos hl hi,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hd).trans hn⟩
theorem mem_boxes_iff_key {x h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) (k : Slots j → ℕ) :
    List.Forall₂ (fun B t => t ∈ B) (boxes x h k) l ↔ key h l = k := by
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  rw [← ofFn_coordinates hLen]
  simp only [boxes,List.forall₂_iff_get,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
    hardOriginalCellAxis,axis,mem_filter,key,coordinates_ofFn,funext_iff]
  constructor
  · intro h i
    exact (h.2 i.val i.isLt i.isLt).2
  · intro h
    refine ⟨True.intro,fun i hi _ => ?_⟩
    exact ⟨coordinates_in_interval hl hn ⟨i,hi⟩,h ⟨i,hi⟩⟩
theorem key_mem {x h : ℝ} (hh : 0 < h) {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) :
    key h (j := j) l ∈ rectangles x h j := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨h₀,h₁⟩ := mem_Ioc.mp (coordinates_in_interval hl hn i)
  exact mem_range.mpr (Nat.lt_succ_of_le (originalLogCellIndex_mono hh h₀ h₁))
theorem coordinates_mem_domain {x h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hn : n ≤ ⌊2*x⌋₊) :
    coordinates (j := j) l ∈ domain x h (key h l) :=
  Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨coordinates_in_interval hl hn i,rfl⟩)
theorem rectangles_card_le {x : ℝ} (hx : 1 ≤ x) (hLog : 1 ≤ log x) (J : ℕ) (j : Fin 6) :
    ((rectangles x ((log x)^J)⁻¹ j).card : ℝ) ≤ 5^12*(log x)^(12*(J+1)) := by
  let h := ((log x)^J)⁻¹
  let G := originalLogCellIndex h ⌊2*x⌋₊+1
  have hL : 0 < log x := zero_lt_one.trans_le hLog
  have hh : 0 < h := inv_pos.mpr (pow_pos hL _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLog)
  have hpos : 0 < 1+h := by linarith
  have hlogh : h/2 ≤ log (1+h) := by
    have he : h/(1+h) = 1-(1+h)⁻¹ := by field_simp [hpos.ne']; ring
    calc
      _ ≤ h/(1+h) := div_le_div_of_nonneg_left hh.le hpos (by linarith)
      _ = _ := he
      _ ≤ _ := one_sub_inv_le_log_of_pos hpos
  have hFpos : 0 < ⌊2*x⌋₊ := Nat.succ_le_iff.mp (Nat.le_floor (by norm_num; linarith))
  have hF : log (⌊2*x⌋₊ : ℕ) ≤ log (2*x) :=
    log_le_log (Nat.cast_pos.mpr hFpos) (Nat.floor_le (by positivity))
  have hLogTwo : log (2*x) ≤ 2*log x := by
    rw [log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    have := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith
  have hG : (G : ℝ) ≤ 5*(log x)^(J+1) := by
    have hFloor := Nat.floor_le (div_nonneg (log_natCast_nonneg ⌊2*x⌋₊) (log_nonneg (by linarith : 1 ≤ 1+h)))
    have hUpper : log (⌊2*x⌋₊ : ℕ)/log (1+h) ≤ (2*log x)/(h/2) := by
      apply (div_le_div_of_nonneg_right (hF.trans hLogTwo) (log_nonneg (by linarith : 1 ≤ 1+h))).trans
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogh
    have he : (2*log x)/(h/2) = 4*(log x)^(J+1) := by
      dsimp only [h]
      rw [div_div_eq_mul_div,pow_succ]
      field_simp [hL.ne']; ring
    dsimp only [G,originalLogCellIndex]
    push_cast
    linarith only [hFloor,hUpper,he,one_le_pow₀ hLog (n := J+1)]
  have hG₁ : (1 : ℝ) ≤ G := by simp [G]
  have hCard : (rectangles x h j).card = G^(2*(j.val+1)) := by
    simp [rectangles,G,Fintype.card_piFinset]
  rw [hCard,Nat.cast_pow]
  calc
    _ ≤ (G : ℝ)^12 := pow_le_pow_right₀ hG₁ (by have h := j.isLt; omega)
    _ ≤ (5*(log x)^(J+1))^12 := pow_le_pow_left₀ (Nat.cast_nonneg _) hG 12
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm (J+1) 12]
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortAxisSupport -/
section
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace H1Tail.TypeIII.ThreeLong
def chooseSlots {α : Type*} (v : List α) (labels : List Bool) (side : Bool) : List α :=
  ((v.zip labels).filter (fun p => p.2 == side)).map Prod.fst
@[simp]
theorem chooseSlots_nil {α : Type*} (labels : List Bool) (side : Bool) :
    chooseSlots ([] : List α) labels side = [] := by simp [chooseSlots]
@[simp]
theorem chooseSlots_cons {α : Type*} (a : α) (v : List α)
    (b : Bool) (labels : List Bool) (side : Bool) :
    chooseSlots (a::v) (b::labels) side =
      if b = side then a::chooseSlots v labels side else chooseSlots v labels side := by
  by_cases h : b = side <;> simp [chooseSlots,h]
theorem chooseSlots_forall₂ {α β : Type*} {p : α → β → Prop} {u : List α} {v : List β}
    (h : List.Forall₂ p u v) (labels : List Bool) (side : Bool) :
    List.Forall₂ p (chooseSlots u labels side) (chooseSlots v labels side) := by
  induction h generalizing labels with
  | nil => simp
  | @cons a b u v ha hTail ih =>
    cases labels with
    | nil => simp [chooseSlots]
    | cons label labels =>
      by_cases he : label = side
      · simpa only [chooseSlots_cons,if_pos he] using List.Forall₂.cons ha (ih labels)
      · simpa only [chooseSlots_cons,if_neg he] using ih labels
private theorem boxFunctions_align (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (B : List (Finset ℕ))
    (hLen : fs.length = B.length) :
    List.Forall₂ (fun f C => ∀ n, f n ≠ 0 → n ∈ C ∧ n.Coprime P) (hardHBBoxFunctions P fs B) B := by
  induction fs generalizing B with
  | nil =>
    have h : B = [] := List.length_eq_zero_iff.mp hLen.symm
    simp [h,hardHBBoxFunctions]
  | cons f fs ih =>
    cases B with
    | nil => simp at hLen
    | cons C B =>
      have h := ih B (Nat.succ.inj hLen)
      refine List.Forall₂.cons (fun n hn => ?_) h
      change (if n ∈ C ∧ n.Coprime P then f n else 0) ≠ 0 at hn
      by_contra hN
      exact hn (if_neg hN)
private theorem nonzero_value_coordinates (P : ℕ)
    {fs : List (ArithmeticFunction ℝ)} {B : List (Finset ℕ)}
    (hAlign : List.Forall₂ (fun f C => ∀ n, f n ≠ 0 → n ∈ C ∧ n.Coprime P) fs B)
    {l : List ℕ} (hLen : l.length = fs.length) (hValue : hardHBOrderedValue fs l ≠ 0) :
    List.Forall₂ (fun C n => n ∈ C) B l ∧ l.prod.Coprime P := by
  induction hAlign generalizing l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp hLen
    simp [hl]
  | @cons f C fs B hHead hTail ih =>
    cases l with
    | nil => simp at hLen
    | cons n l =>
      change f n*hardHBOrderedValue fs l ≠ 0 at hValue
      obtain ⟨hn,hRest⟩ := mul_ne_zero_iff.mp hValue
      obtain ⟨hB,hC⟩ := ih (Nat.succ.inj hLen) hRest
      obtain ⟨hnB,hnC⟩ := hHead n hn
      exact ⟨List.Forall₂.cons hnB hB,by simpa only [List.prod_cons,Nat.coprime_mul_iff_left] using ⟨hnC,hC⟩⟩
theorem hardHBBoxAxis_nonzero_support (P : ℕ) (fs : List (ArithmeticFunction ℝ))
    (B : List (Finset ℕ)) (labels : List Bool) (side : Bool) (hLen : fs.length = B.length)
    {n : ℕ} (hn : hardHBBoxAxis (hardHBBoxFunctions P fs B) labels side n ≠ 0) :
    n.Coprime P ∧ ∃ l : List ℕ, List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels side) l ∧ l.prod = n := by
  let gs := chooseSlots (hardHBBoxFunctions P fs B) labels side
  change gs.prod n ≠ 0 at hn
  rw [hardHBOrderedConvolution_apply] at hn
  have hExists : ∃ l ∈ hardHBOrderedFactors gs.length n, hardHBOrderedValue gs l ≠ 0 := by
    by_contra! h
    exact hn (sum_eq_zero h)
  obtain ⟨l,hl,hValue⟩ := hExists
  obtain ⟨_,hLength,hProd⟩ := mem_hardHBOrderedFactors_iff.mp hl
  obtain ⟨hB,hC⟩ := nonzero_value_coordinates P
    (chooseSlots_forall₂ (boxFunctions_align P fs B hLen) labels side) hLength hValue
  exact ⟨hProd ▸ hC,l,hB,hProd⟩
theorem chooseSlots_merge {α : Type*} {B : List (Finset α)} {labels : List Bool}
    (hLen : B.length = labels.length) {u v : List α}
    (hu : List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels true) u)
    (hv : List.Forall₂ (fun C t => t ∈ C) (chooseSlots B labels false) v) :
    ∃ w : List α, List.Forall₂ (fun C t => t ∈ C) B w ∧
      chooseSlots w labels true = u ∧ chooseSlots w labels false = v := by
  induction B generalizing labels u v with
  | nil =>
    cases hu
    cases hv
    exact ⟨[],List.Forall₂.nil,chooseSlots_nil ..,chooseSlots_nil ..⟩
  | cons C B ih =>
    cases labels with
    | nil => simp at hLen
    | cons b labels =>
      have hLen' : B.length = labels.length := Nat.succ.inj hLen
      cases b
      · simp only [chooseSlots_cons,Bool.false_eq_true,if_false,if_pos rfl] at hu hv
        cases hv with
        | cons hn hv =>
          obtain ⟨w,hw,hT,hF⟩ := ih hLen' hu hv
          refine ⟨_::w,List.Forall₂.cons hn hw,?_⟩
          simp [hT,hF]
      · simp only [chooseSlots_cons,Bool.true_eq_false,if_false,if_pos rfl] at hu hv
        cases hu with
        | cons hn hu =>
          obtain ⟨w,hw,hT,hF⟩ := ih hLen' hu hv
          refine ⟨_::w,List.Forall₂.cons hn hw,?_⟩
          simp [hT,hF]
theorem exists_domain_of_forall₂ {x h : ℝ} {j : Fin 6} {k : Slots j → ℕ} {l : List ℕ}
    (hl : List.Forall₂ (fun B t => t ∈ B) (boxes x h k) l) :
    ∃ u ∈ domain x h k, List.ofFn u = l := by
  have hLen : l.length = 2*(j.val+1) := by simpa only [boxes,List.length_ofFn] using hl.length_eq.symm
  refine ⟨coordinates (j := j) l,Fintype.mem_piFinset.mpr ?_,ofFn_coordinates hLen⟩
  intro i
  have hB : i.val < (boxes x h k).length := by simpa only [boxes,List.length_ofFn] using i.isLt
  have hi : i.val < l.length := hLen.symm ▸ i.isLt
  simpa only [boxes,List.get_eq_getElem,List.getElem_ofFn,coordinates,hardHBFactorAt,
     getElem!_pos l i.val hi] using hl.get hB hi
theorem domain_forall₂ {x h : ℝ} {j : Fin 6} {k u : Slots j → ℕ} (hu : u ∈ domain x h k) :
    List.Forall₂ (fun B t => t ∈ B) (boxes x h k) (List.ofFn u) := by
  rw [List.forall₂_iff_get]
  simp only [boxes,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact ⟨True.intro,fun i hi _ => Fintype.mem_piFinset.mp hu ⟨i,hi⟩⟩
theorem chooseSlots_prod {d : ℕ} (u : Fin d → ℕ) (labels : Fin d → Bool) (side : Bool) :
    (chooseSlots (List.ofFn u) (List.ofFn labels) side).prod =
      ∏ i, if labels i = side then u i else 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,chooseSlots_cons,Fin.prod_univ_succ]
    by_cases h : labels 0 = side <;> simp [h,ih]
theorem chooseSlots_prod_both {d : ℕ} (u : Fin d → ℕ) (labels : Fin d → Bool) :
    (chooseSlots (List.ofFn u) (List.ofFn labels) true).prod*
        (chooseSlots (List.ofFn u) (List.ofFn labels) false).prod = (List.ofFn u).prod := by
  rw [chooseSlots_prod,chooseSlots_prod,List.prod_ofFn,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases labels i <;> simp
theorem chooseSlots_prod_short {j : Fin 6} (u : Slots j → ℕ) (L : Finset ℕ) :
    (chooseSlots (List.ofFn u) (List.ofFn fun i : Slots j => decide (i.val ∈ L)) false).prod =
      hardHBFixedShortProduct (List.ofFn u) L := by
  let e : Slots j ↪ ℕ := Fin.valEmbedding
  let T := (univ : Finset (Slots j)).filter (fun i => i.val ∉ L)
  have hT : T.map e = range (2*(j.val+1)) \ L := by
    ext i
    simp only [T,mem_map,mem_filter,mem_univ,true_and,mem_sdiff,mem_range,e,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt,hi⟩
    · intro hi
      exact ⟨⟨i,hi.1⟩,hi.2,rfl⟩
  rw [chooseSlots_prod,hardHBFixedShortProduct,List.length_ofFn,hardHBIndexedProduct,← hT,prod_map]
  have hAt (i : Slots j) : hardHBFactorAt (List.ofFn u) (e i) = u i := coordinates_ofFn u i
  simp only [hAt,T,prod_filter,decide_eq_false_iff_not]
end H1Tail.TypeIII.ThreeLong
end
end
/- H1BTypeIIFullLevelWuShortCompleteCellData -/
section
noncomputable section
open Finset Real H1LowTail
open scoped BigOperators Classical
namespace H1Tail.TypeIII.ThreeLong
def axisProducts {j : Fin 6} (D : Finset (Slots j → ℕ)) (labels : Slots j → Bool) (side : Bool) : Finset ℕ :=
  D.image (fun u => (chooseSlots (List.ofFn u) (List.ofFn labels) side).prod)
end H1Tail.TypeIII.ThreeLong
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
/- H1WuLongReturn -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def loss (N : ℕ) := N+12*(hardAssemblyFixedSavingDepth N 12 0 12+2+1)
end H1Tail.Flow.PrimeBox
namespace H1Joint
open H1Tail.Flow H1Tail.Flow.PrimeBox
end H1Joint
end
end
/- H1WuTwoPartition -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open H1Tail.TypeIII.ThreeLong
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def selection (x a κ : ℝ) (n : ℕ) (_j : Fin 6) (l : List ℕ) : Prop :=
  (hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty
def complete (x Y a κ h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : Prop :=
  ∃ L : Finset ℕ, ∀ u ∈ domain x h k,
    let l := List.ofFn u
    l.prod ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ L ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ l.prod) l
def boundarySelect (x Y a κ h : ℝ) (n : ℕ) (j : Fin 6) (l : List ℕ) : Prop :=
  selection x a κ n j l ∧ ¬complete x Y a κ h (key h (j := j) l)
theorem selected_or_boundary {x Y a κ h : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hY : Y ≤ 2*x) (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊) (hl : l ∈ hardHBOrderedOrderSupport n j) :
    selection x a κ n j l ↔ complete x Y a κ h (key h (j := j) l) ∨ boundarySelect x Y a κ h n j l := by
  constructor
  · intro hSelected
    by_cases he : complete x Y a κ h (key h (j := j) l)
    · exact Or.inl he
    · exact Or.inr ⟨hSelected,he⟩
  · rintro (⟨L,hL⟩ | h)
    · have hn₂ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
      have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
      have hProd := (mem_hardHBOrderedFactors_iff.mp hl).2.2
      have h := (hL _ (coordinates_mem_domain (x := x) hl hn₂)).2
      exact ⟨L,by simpa only [ofFn_coordinates hLen,hProd] using h⟩
    · exact h.1
private theorem relative_products {j : Fin 6} {R : ℝ} (hR : 1 ≤ R)
    {u v : Slots j → ℕ} (hRel : ∀ i, (u i : ℝ) ≤ R*(v i : ℝ)) :
    ((List.ofFn u).prod : ℝ) ≤ R^12*((List.ofFn v).prod : ℝ) := by
  rw [List.prod_ofFn,List.prod_ofFn,Nat.cast_prod,Nat.cast_prod]
  calc
    _ ≤ ∏ i, R*(v i : ℝ) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hRel i)
    _ = R^(2*(j.val+1))*(∏ i, (v i : ℝ)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by have h := j.isLt; omega)) (by positivity)
theorem boundary_witness {x Y a κ h : ℝ} (hx : 2 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 1/3 ≤ a) (ha' : a ≤ 2/5) (hh : 0 < h) (hFine : (1+h)^24 ≤ 2)
    {n : ℕ} {j : Fin 6} {l : List ℕ} (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hBad : boundarySelect x Y a κ h n j l) :
    let R := (1+h)^24
    nearDivisor R ((n : ℝ)^(1-2*a)) n ∨ nearDivisor R ((n : ℝ)^a) n ∨
      nearDivisor R (x^κ) n ∨ |(n : ℝ)-x| ≤ 2*x*(R-1) ∨ |(n : ℝ)-Y| ≤ 2*x*(R-1) := by
  obtain ⟨L,hEligible⟩ := hBad.1
  let u := coordinates (j := j) l
  let R := 1+h
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hx₀ : 0 ≤ x := by linarith
  have hY₀ : 0 ≤ Y := hx₀.trans hxy
  have hn₂ : n ≤ ⌊2*x⌋₊ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
  have hLen := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  have hProd := (mem_hardHBOrderedFactors_iff.mp hl).2.2
  have hShell := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp hn
  have hN : 1 < n := by exact_mod_cast (show (1 : ℝ) < n by linarith only [hx,hShell.1])
  have hU := coordinates_mem_domain (x := x) (h := h) hl hn₂
  classical
  have hCross : ∃ v ∈ domain x h (key h (j := j) l), ¬(let l' := List.ofFn v
      l'.prod ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧
        L ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ l'.prod) l') := by
    by_contra! h
    exact hBad.2 ⟨L,h⟩
  obtain ⟨v,hV,hFail⟩ := hCross
  let l' := List.ofFn v
  let n' := l'.prod
  have hRel (i : Slots j) : (u i : ℝ) ≤ R*(v i : ℝ) ∧ (v i : ℝ) ≤ R*(u i : ℝ) := by
    obtain ⟨hu,he⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hU i)
    obtain ⟨hv,he'⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hV i)
    exact originalLogCellIndex_same_relative hh (mem_Ioc.mp hu).1 (mem_Ioc.mp hv).1 (he.trans he'.symm)
  have hN₁ : (n : ℝ) ≤ R^12*(n' : ℝ) := by
    simpa only [u,ofFn_coordinates hLen,hProd,n',l'] using relative_products (j := j) hR (fun i => (hRel i).1)
  have hN₂ : (n' : ℝ) ≤ R^12*(n : ℝ) := by
    simpa only [u,ofFn_coordinates hLen,hProd,n',l'] using relative_products (j := j) hR (fun i => (hRel i).2)
  have hR₂ : R^12 ≤ R^24 := pow_le_pow_right₀ hR (by decide)
  have hn'₀ : 1 < n' := by
    have hLt : (2 : ℝ) < R^12*(n' : ℝ) := (hx.trans_lt hShell.1).trans_le hN₁
    have hLe := mul_le_mul_of_nonneg_right (hR₂.trans hFine) (Nat.cast_nonneg n')
    exact_mod_cast (show (1 : ℝ) < n' by linarith)
  have hl' : l' ∈ hardHBOrderedOrderSupport n' j :=
    mem_hardHBOrderedFactors_iff.mpr ⟨by omega,by simp only [l',List.length_ofFn],rfl⟩
  by_cases hn' : n' ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊
  · have hComp : ∀ i ∈ range l.length, (hardHBFactorAt l i : ℝ) ≤ R*(hardHBFactorAt l' i : ℝ) ∧
        (hardHBFactorAt l' i : ℝ) ≤ R*(hardHBFactorAt l i : ℝ) := by
      intro i hi
      let k : Slots j := ⟨i,by rwa [← hLen,← mem_range]⟩
      have he : hardHBFactorAt l' i = v k := coordinates_ofFn v k
      rw [he]
      exact hRel k
    have hL := mem_powerset.mp (mem_filter.mp hEligible).1
    have hChange : ¬(L ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l ↔
        L ∈ hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n') l') :=
      fun he => hFail ⟨hn',he.mp hEligible⟩
    exact Or.inr (Or.inl (hardHBTypeIIBalancedSubset_changed_mem_ratioBand
      (by linarith only [ha]) (by linarith only [ha']) hR hl hl' hComp hL hChange))
  · simp only [not_and_or,hardHBPrime_mem_shell_floor_iff hx₀ hY₀,not_lt,not_le] at hn'
    have hR' : 0 ≤ R^24-1 := sub_nonneg.mpr (one_le_pow₀ hR)
    have hnX := hShell.2.trans hY
    right; right; right
    rcases hn' with hNear | hNear
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr hShell.1.le)]
      have h := hN₁.trans ((mul_le_mul_of_nonneg_right hR₂ (Nat.cast_nonneg n')).trans
        (mul_le_mul_of_nonneg_left hNear (pow_nonneg (zero_le_one.trans hR) _)))
      have hUpper := mul_le_mul_of_nonneg_right (show x ≤ 2*x by linarith) hR'
      nlinarith only [h,hUpper]
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr hShell.2)]
      have h := hNear.le.trans (hN₂.trans (mul_le_mul_of_nonneg_right hR₂ (Nat.cast_nonneg n)))
      have hUpper := mul_le_mul_of_nonneg_right hnX hR'
      nlinarith only [h,hUpper]
def completeRectangles (x Y a κ h : ℝ) (j : Fin 6) : Finset (Slots j → ℕ) :=
  (rectangles x h j).filter (complete x Y a κ h)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuRectangleScales -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem hardHBTypeII_completeRectangle_scales {x a δ : ℝ} (hx : 1 < x) (ha : 0 ≤ a)
    (hFine : (2 : ℝ) ≤ x^δ) (T U : Finset ℕ) (hT : T.Nonempty) (hU : U.Nonempty)
    (hOrder : U.min' hU ≤ T.min' hT)
    (hProduct : ∀ m ∈ T, ∀ n ∈ U, x < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ 2*x)
    (hBalanced : ∀ m ∈ T, ∀ n ∈ U, ((m : ℝ)*(n : ℝ))^a ≤ (n : ℝ)) :
    ∃ v : ℝ, a-δ ≤ v ∧ v ≤ 1/2 ∧
      (∀ m ∈ T, x^(1-v) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-v)) ∧
      (∀ n ∈ U, x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v) := by
  let m₀ := T.min' hT
  let n₀ := U.min' hU
  have hm₀ : m₀ ∈ T := min'_mem _ _
  have hn₀ : n₀ ∈ U := min'_mem _ _
  have hx₀ := zero_lt_one.trans hx
  have hMin := (hProduct m₀ hm₀ n₀ hn₀).1
  have hmPos : 0 < (m₀ : ℝ) := by
    by_contra! h
    have hZero := le_antisymm h (Nat.cast_nonneg m₀)
    rw [hZero,zero_mul] at hMin
    exact hx₀.not_gt hMin
  let N := x/(m₀ : ℝ)
  let v := Real.log N/Real.log x
  have hN : 0 < N := div_pos hx₀ hmPos
  have hNm : N*(m₀ : ℝ) = x := div_mul_cancel₀ x hmPos.ne'
  have hLog := Real.log_pos hx
  have hNv : x^v = N := by
    dsimp only [v]
    rw [Real.rpow_def_of_pos hx₀,
      show Real.log x*(Real.log N/Real.log x) = Real.log N by field_simp [hLog.ne'],
      Real.exp_log hN]
  have hMv : x^(1-v) = (m₀ : ℝ) := by
    apply mul_left_cancel₀ hN.ne'
    calc
      _ = x^v*x^(1-v) := by rw [hNv]
      _ = x := by rw [← Real.rpow_add hx₀,show v+(1-v) = (1 : ℝ) by ring,Real.rpow_one]
      _ = _ := hNm.symm
  have hNmin : N < (n₀ : ℝ) := (div_lt_iff₀ hmPos).mpr (by linarith only [hMin,mul_comm (n₀ : ℝ) (m₀ : ℝ)])
  have hNle : N ≤ (m₀ : ℝ) := hNmin.le.trans (Nat.cast_le.mpr hOrder)
  have hvUpper : v ≤ 1/2 := by
    have hPow : x^(v+v) ≤ x^(1 : ℝ) := by
      rw [Real.rpow_add hx₀,hNv,Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hNle hN.le).trans_eq hNm
    have h := (Real.rpow_le_rpow_left_iff hx).mp hPow
    linarith only [h]
  have hU' (n : ℕ) (hn : n ∈ U) : N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N := by
    refine ⟨hNmin.trans_le (Nat.cast_le.mpr (min'_le _ _ hn)),?_⟩
    apply (mul_le_mul_iff_of_pos_left hmPos).mp
    calc
      _ ≤ 2*x := (hProduct m₀ hm₀ n hn).2
      _ = _ := by rw [show (m₀ : ℝ)*(2*N) = 2*(N*(m₀ : ℝ)) by ring,hNm]
  have hvLower : a-δ ≤ v := by
    have hPow : x^a ≤ x^(δ+v) := calc
      _ ≤ ((m₀ : ℝ)*(n₀ : ℝ))^a := Real.rpow_le_rpow hx₀.le hMin.le ha
      _ ≤ (n₀ : ℝ) := hBalanced m₀ hm₀ n₀ hn₀
      _ ≤ 2*N := (hU' n₀ hn₀).2
      _ ≤ x^(δ+v) := by
        rw [Real.rpow_add hx₀,hNv]
        exact mul_le_mul_of_nonneg_right hFine hN.le
    have h := (Real.rpow_le_rpow_left_iff hx).mp hPow
    linarith only [h]
  refine ⟨v,hvLower,hvUpper,?_,?_⟩
  · intro m hm
    rw [hMv]
    refine ⟨Nat.cast_le.mpr (min'_le _ _ hm),?_⟩
    apply (mul_le_mul_iff_of_pos_right hN).mp
    calc
      _ ≤ (m : ℝ)*(n₀ : ℝ) := mul_le_mul_of_nonneg_left hNmin.le (Nat.cast_nonneg m)
      _ ≤ 2*x := (hProduct m hm n₀ hn₀).2
      _ = _ := by rw [show (2*(m₀ : ℝ))*N = 2*(N*(m₀ : ℝ)) by ring,hNm]
  · intro n hn
    rw [hNv]
    exact hU' n hn
end H1Tail.TypeIII
end
end
/- H1WuTwoAxes -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open H1Tail.TypeIII.ThreeLong
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {x Y a κ h : ℝ} {j : Fin 6} {k : Slots j → ℕ}
def Good (x Y a h : ℝ) {j : Fin 6} (k : Slots j → ℕ) (tag : Slots j → Bool) : Prop :=
  ∀ m ∈ axisProducts (domain x h k) tag true, ∀ n ∈ axisProducts (domain x h k) tag false,
    m*n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ ((m:ℝ)*n)^a ≤ m ∧ ((m:ℝ)*n)^a ≤ n
theorem choose_true (u : Slots j → ℕ) (L : Finset ℕ) (hL : L ⊆ range (2*(j.val+1))) :
    (chooseSlots (List.ofFn u) (List.ofFn fun i : Slots j => decide (i.val ∈ L)) true).prod =
      hardHBIndexedProduct (List.ofFn u) L := by
  let L' := range (2*(j.val+1)) \ L
  have he := chooseSlots_prod_short u L'
  rw [hardHBFixedShortProduct,List.length_ofFn,show range (2*(j.val+1)) \ L' = L from
    Finset.sdiff_sdiff_eq_self hL] at he
  rw [← he,chooseSlots_prod,chooseSlots_prod]
  exact prod_congr rfl fun i _ => by simp [L',i.isLt]
theorem good_exists (hc : complete x Y a κ h k) :
    ∃ tag : Slots j → Bool, Good x Y a h k tag := by
  obtain ⟨L,hL⟩ := hc
  let tag : Slots j → Bool := fun i => decide (i.val ∈ L)
  let labels := List.ofFn tag
  refine ⟨tag,?_⟩
  intro m hm n hn
  obtain ⟨u,hu,hm'⟩ := mem_image.mp hm
  obtain ⟨v,hv,hn'⟩ := mem_image.mp hn
  obtain ⟨w,hw,hT,hU⟩ := chooseSlots_merge (labels := labels) (by simp [boxes,labels])
    (chooseSlots_forall₂ (domain_forall₂ hu) labels true)
    (chooseSlots_forall₂ (domain_forall₂ hv) labels false)
  obtain ⟨s,hs,rfl⟩ := exists_domain_of_forall₂ hw
  change (chooseSlots (List.ofFn u) labels true).prod = m at hm'
  change (chooseSlots (List.ofFn v) labels false).prod = n at hn'
  have h₁ : (chooseSlots (List.ofFn s) labels true).prod = m := by rw [hT,hm']
  have h₂ : (chooseSlots (List.ofFn s) labels false).prod = n := by rw [hU,hn']
  have hP := chooseSlots_prod_both s tag
  change (chooseSlots (List.ofFn s) labels true).prod*(chooseSlots (List.ofFn s) labels false).prod = _ at hP
  rw [h₁,h₂] at hP
  obtain ⟨hshell,hbal⟩ := hL s hs
  have hsub := mem_powerset.mp (mem_filter.mp hbal).1
  have hsupport : List.ofFn s ∈ hardHBOrderedOrderSupport (List.ofFn s).prod j :=
    mem_hardHBOrderedFactors_iff.mpr ⟨((Nat.zero_le _).trans_lt (mem_Ioc.mp hshell).1).ne',
      List.length_ofFn,rfl⟩
  have hb := (hardHBTypeIIBalancedSubset_mem_iff_products hsupport hsub).mp hbal
  have hm : hardHBIndexedProduct (List.ofFn s) L = m :=
    (choose_true s L (by simpa only [List.length_ofFn] using hsub)).symm.trans h₁
  have hn : hardHBIndexedProduct (List.ofFn s) (range (List.ofFn s).length \ L) = n :=
    (chooseSlots_prod_short s L).symm.trans h₂
  rw [hm,hn,← hP,Nat.cast_mul] at hb
  exact ⟨hP.symm ▸ hshell,hb⟩
theorem swapped (tag : Slots j → Bool) (side : Bool) :
    axisProducts (domain x h k) (fun i => !tag i) side =
      axisProducts (domain x h k) tag (!side) := by
  unfold axisProducts
  apply image_congr
  intro u _
  dsimp only
  rw [chooseSlots_prod,chooseSlots_prod]
  exact prod_congr rfl fun i _ => by cases side <;> cases h : tag i <;> simp
theorem Good.flip {tag : Slots j → Bool} (g : Good x Y a h k tag) :
    Good x Y a h k (fun i => !tag i) := by
  intro m hm n hn
  rw [swapped] at hm hn
  obtain ⟨hp,h₁,h₂⟩ := g n hn m hm
  rw [mul_comm m n,mul_comm (m:ℝ)]
  exact ⟨hp,h₂,h₁⟩
theorem oriented (hc : complete x Y a κ h k) (hD : (domain x h k).Nonempty) :
    ∃ tag : Slots j → Bool, Good x Y a h k tag ∧
      ∃ (hT : (axisProducts (domain x h k) tag true).Nonempty)
        (hU : (axisProducts (domain x h k) tag false).Nonempty),
        (axisProducts (domain x h k) tag false).min' hU ≤
        (axisProducts (domain x h k) tag true).min' hT := by
  obtain ⟨tag,g⟩ := good_exists hc
  have hne (t : Slots j → Bool) (s : Bool) : (axisProducts (domain x h k) t s).Nonempty :=
    hD.image _
  rcases le_total ((axisProducts (domain x h k) tag false).min' (hne tag false))
      ((axisProducts (domain x h k) tag true).min' (hne tag true)) with h₁|h₂
  · exact ⟨tag,g,hne tag true,hne tag false,h₁⟩
  refine ⟨_,g.flip,hne _ true,hne _ false,?_⟩
  simpa only [swapped,Bool.not_true,Bool.not_false] using h₂
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuTwoCell -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open H1Tail.TypeIII.ThreeLong
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
private theorem axisProducts_mem_of_nonzero_part2 {x h : ℝ} {j : Fin 6} {k : Slots j → ℕ}
    (hDom : (domain x h k).Nonempty) (y P : ℕ) (labels : Slots j → Bool) (side : Bool)
    {n : ℕ} (hn : hardHBBoxAxis (hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k))
      (List.ofFn labels) side n ≠ 0) : n ∈ axisProducts (domain x h k) labels side ∧ n.Coprime P := by
  obtain ⟨u₀,hu₀⟩ := hDom
  have hBoxLen : (boxes x h k).length = (List.ofFn labels).length := by simp only [boxes,List.length_ofFn]
  have hB := chooseSlots_forall₂ (domain_forall₂ hu₀) (List.ofFn labels) (!side)
  obtain ⟨hC,l,hl,hProd⟩ := hardHBBoxAxis_nonzero_support P (hardHBOrderedFunctions y j)
    (boxes x h k) (List.ofFn labels) side (by simp only [boxes,hardHBOrderedFunctions_length,List.length_ofFn]) hn
  refine ⟨?_,hC⟩
  suffices ∃ w : List ℕ, List.Forall₂ (fun B t => t ∈ B) (boxes x h k) w ∧
      chooseSlots w (List.ofFn labels) side = l by
    obtain ⟨w,hw,hW⟩ := this
    obtain ⟨u,hu,rfl⟩ := exists_domain_of_forall₂ hw
    exact mem_image.mpr ⟨u,hu,by rw [hW,hProd]⟩
  cases side
  · obtain ⟨w,hw,_,hF⟩ := chooseSlots_merge hBoxLen hB hl
    exact ⟨w,hw,hF⟩
  · obtain ⟨w,hw,hT,_⟩ := chooseSlots_merge hBoxLen hl hB
    exact ⟨w,hw,hT⟩
theorem cell_data {x Y a κ h δ : ℝ} (hx : 1 < x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 0 ≤ a) (hδ : 2 ≤ x^δ)
    {j : Fin 6} {k : Slots j → ℕ} (hc : complete x Y a κ h k)
    (hDom : (domain x h k).Nonempty) (y : ℕ) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    ∃ (ν : ℝ) (labels : List Bool) (T : Finset ℕ),
      a-δ ≤ ν ∧ ν ≤ 1/2 ∧ labels.length = 2*(j.val+1) ∧
      (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧ m.Coprime P) ∧
      (let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k)
       let α := hardHBBoxAxis fs labels true
       let β := hardHBBoxAxis fs labels false
       ∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ fullLevelShortSupport x ν)) := by
  intro P S
  obtain ⟨tag,g,hT₀,hU₀,hOrder⟩ := oriented hc hDom
  obtain ⟨u₀,hu₀⟩ := hDom
  let labels := List.ofFn tag
  let T₀ := axisProducts (domain x h k) tag true
  let U₀ := axisProducts (domain x h k) tag false
  have hx₀ := (zero_lt_one.trans hx).le
  have hY₀ := hx₀.trans hxy
  have hCut (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) : m*n ∈ S := (g m hm n hn).1
  have hProduct (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) :
      x < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ 2*x := by
    obtain ⟨h₁,h₂⟩ := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp (hCut m hm n hn)
    rw [Nat.cast_mul] at h₁ h₂
    exact ⟨h₁,h₂.trans hY⟩
  obtain ⟨ν,hν,hν',hT,hU⟩ := hardHBTypeII_completeRectangle_scales hx ha hδ T₀ U₀
    hT₀ hU₀ hOrder hProduct (fun m hm n hn => (g m hm n hn).2.2)
  refine ⟨ν,labels,T₀.filter (fun m => m.Coprime P),hν,hν',List.length_ofFn,?_,?_⟩
  · intro m hm
    obtain ⟨hM,hC⟩ := mem_filter.mp hm
    exact ⟨(hT m hM).1,(hT m hM).2,hC⟩
  · dsimp only
    intro m n hmn
    obtain ⟨hM,hN⟩ := mul_ne_zero_iff.mp hmn
    obtain ⟨hm,hmc⟩ := axisProducts_mem_of_nonzero_part2 ⟨u₀,hu₀⟩ y P tag true hM
    obtain ⟨hn,hnc⟩ := axisProducts_mem_of_nonzero_part2 ⟨u₀,hu₀⟩ y P tag false hN
    have hnScale := hU n hn
    have hnPos : 0 < n := Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans hx) ν).trans hnScale.1)
    have hN' : n ∈ fullLevelShortSupport x ν := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hnPos,Nat.le_floor hnScale.2⟩,hnScale.1,hnScale.2,hnc⟩
    exact iff_of_true (hCut m hm n hn) ⟨mem_filter.mpr ⟨hm,hmc⟩,hN'⟩
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1FreePairWeil -/
section
noncomputable section
open Filter Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.FreePair
open H1Tail.Flow.PrimeBox.Two.Mixed
section
variable {q : ℕ} [NeZero q]
end
section
variable {q : ℕ} [NeZero q]
end
section
variable {q : ℕ} [NeZero q]
end
section
variable {q : ℕ} [NeZero q]
def unitPrice (q : ℕ) := (3+2*log q) * ((q.divisors.card:ℝ)*sqrt q)
theorem unitPrice_nonneg (q : ℕ) [NeZero q] : 0 ≤ unitPrice q := by
  have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold unitPrice
  positivity
end
section
variable {q : ℕ} [NeZero q]
end
section
variable {q : ℕ} [NeZero q]
def price (q : ℕ) := (2*(q.divisors.card:ℝ)*(1+log q))*(2*unitPrice q)
theorem price_nonneg (q : ℕ) [NeZero q] : 0 ≤ price q := by
  have hl := log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  have hu := unitPrice_nonneg q
  unfold price
  positivity
end
section
variable {q : ℕ} [NeZero q]
section
theorem discrepancy_rectangle (hEst : H1ReturnData) (ho : Odd q) (c U V W Z : ℕ) :
    ‖∑ i ∈ Ioc U V, ∑ j ∈ Ioc W Z,
      (hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ)‖ ≤ 4*price q :=
  hEst.rect ho c U V W Z
end
end
section
variable {q : ℕ} [NeZero q]
theorem abel {A B : ℕ} (g : ℕ → ℝ) (hg : Monotone g) (hg₀ : ∀ i, 0 ≤ g i)
    {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℂ)
    (hF : ∀ u ∈ Icc A B, ‖∑ i ∈ Ioc A u, F i‖ ≤ C) :
    ‖∑ i ∈ Ioc A B, F i * (g i : ℂ)‖ ≤ C*(2*g B) := by
  rcases le_total A B with hAB|hAB
  · have hVar : (∑ u ∈ Ico A B, ‖(g u : ℂ)-(g (u+1) : ℂ)‖) = g B-g A := by
      calc
        _ = ∑ u ∈ Ico A B, (g (u+1)-g u) := by
          refine sum_congr rfl fun u _ => ?_
          rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (hg (Nat.le_succ u))),neg_sub]
        _ = _ := by
          clear hF
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ B hAB ih => rw [sum_Ico_succ_top hAB,ih]; ring
    have h := complex_box_abel_norm_le hAB F (fun k => (g k : ℂ)) C hC hF
    rw [Complex.norm_of_nonneg (hg₀ B),hVar] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hg₀ A]) hC)
  rw [Ioc_eq_empty_of_le hAB,sum_empty,norm_zero]
  exact mul_nonneg hC (mul_nonneg (by norm_num) (hg₀ _))
section
theorem weighted_rectangle (hEst : H1ReturnData) (ho : Odd q) (c U V W Z : ℕ)
    (g h : ℕ → ℝ) (hg : Monotone g) (hh : Monotone h)
    (hg₀ : ∀ i, 0 ≤ g i) (hh₀ : ∀ j, 0 ≤ h j) :
    ‖∑ i ∈ Ioc U V, ∑ j ∈ Ioc W Z, (g i : ℂ)*(h j : ℂ)*
      (hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ)‖ ≤ (4*price q*(2*h Z))*(2*g V) := by
  have hh₁ := hh₀ Z
  have hp := price_nonneg q
  let E (i j : ℕ) := (hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ)
  have he : ∀ i j, (g i : ℂ)*(h j : ℂ)*E i j = E i j*(h j : ℂ)*(g i : ℂ) :=
    fun i j => by ring
  change ‖∑ i ∈ Ioc U V, ∑ j ∈ Ioc W Z, (g i : ℂ)*(h j : ℂ)*E i j‖ ≤ _
  simp_rw [he,← sum_mul]
  refine abel g hg hg₀ (by positivity) _ ?_
  intro u _
  rw [sum_comm]
  simp_rw [← sum_mul]
  refine abel h hh hh₀ (by positivity) _ ?_
  intro z _
  rw [sum_comm]
  exact (discrepancy_rectangle (hEst := hEst)) ho c U u W z
end
open scoped ArithmeticFunction.zeta
def Free (g : ArithmeticFunction ℝ) : Prop :=
  g = (ζ : ArithmeticFunction ℝ) ∨ g = ArithmeticFunction.log
theorem Free.monotone {g : ArithmeticFunction ℝ} (h : Free g) (e : ℕ) :
    Monotone (fun k : ℕ => g (e*k)) := by
  intro k l hkl
  have hm := Nat.mul_le_mul_left e hkl
  rcases h with rfl|rfl
  · by_cases hk : e*k = 0
    · simp only [hk,ArithmeticFunction.map_zero,ArithmeticFunction.natCoe_apply,Nat.cast_nonneg]
    have hl := (Nat.pos_of_ne_zero hk).trans_le hm
    simp only [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hk,
      ArithmeticFunction.zeta_apply_ne hl.ne',le_refl]
  · by_cases hk : e*k = 0
    · simp only [hk,ArithmeticFunction.map_zero,ArithmeticFunction.log_apply,log_natCast_nonneg]
    exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) (Nat.cast_le.mpr hm)
theorem Free.bounded {g : ArithmeticFunction ℝ} (h : Free g) {n M : ℕ} (hn : n ≤ M) :
    0 ≤ g n ∧ g n ≤ 1+log M := by
  rcases h with rfl|rfl
  · have hM := log_natCast_nonneg M
    by_cases hz : n = 0
    · rw [hz,ArithmeticFunction.map_zero]; exact ⟨le_rfl,by linarith⟩
    simp only [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hz,Nat.cast_one]
    exact ⟨by norm_num,by linarith⟩
  · refine ⟨log_natCast_nonneg n,?_⟩
    rw [ArithmeticFunction.log_apply]
    have hlog : Monotone (fun i : ℕ => log (i:ℝ)) := by
      simpa only [one_mul,ArithmeticFunction.log_apply] using
        (Free.monotone (g := ArithmeticFunction.log) (Or.inr rfl) 1)
    exact (hlog hn).trans (le_add_of_nonneg_left (by norm_num))
end
section
theorem multiples {e : ℕ} (he : 0 < e) (A B : ℕ) :
    (Ioc (A/e) (B/e)).image (fun k => e*k) = (Ioc A B).filter (fun n => e ∣ n) := by
  ext n
  constructor
  · intro hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul he).mp h₁,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le he).mp h₂⟩,dvd_mul_right _ _⟩
  · intro hn
    obtain ⟨hn,k,rfl⟩ := mem_filter.mp hn
    rw [mem_Ioc,mul_comm] at hn
    exact mem_image.mpr ⟨k,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul he).mpr hn.1,
      (Nat.le_div_iff_mul_le he).mpr hn.2⟩,rfl⟩
theorem truncate (P D A B : ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ Ioc A B, (roughTruncatedWeight P D n : ℂ)*F n) =
      ∑ e ∈ P.divisors.filter (fun e => e ≤ D), (ArithmeticFunction.moebius e : ℂ)*
        ∑ k ∈ Ioc (A/e) (B/e), F (e*k) := by
  let V := P.divisors.filter (fun e => e ≤ D)
  calc
    _ = ∑ n ∈ Ioc A B, ∑ e ∈ V, if e ∣ n then (ArithmeticFunction.moebius e : ℂ)*F n else 0 := by
      refine sum_congr rfl fun d _ => ?_
      simp only [roughTruncatedWeight,Complex.ofReal_sum,sum_mul,V]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    _ = ∑ e ∈ V, ∑ n ∈ Ioc A B, if e ∣ n then (ArithmeticFunction.moebius e : ℂ)*F n else 0 :=
      sum_comm
    _ = _ := by
      refine sum_congr rfl fun e he => ?_
      have he₀ := Nat.pos_of_mem_divisors (mem_filter.mp he).1
      rw [← sum_filter,← multiples he₀,
        sum_image (fun _ _ _ _ h => mul_left_cancel₀ he₀.ne' h),mul_sum]
theorem truncate_le (P D A B : ℕ) {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℂ)
    (h : ∀ e : ℕ, 0 < e → e ≤ D → ‖∑ k ∈ Ioc (A/e) (B/e), F (e*k)‖ ≤ C) :
    ‖∑ n ∈ Ioc A B, (roughTruncatedWeight P D n : ℂ)*F n‖ ≤ (D:ℝ)*C := by
  let V := P.divisors.filter (fun e => e ≤ D)
  have hs : V ⊆ Icc 1 D := fun i hi => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  rw [truncate]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ V, C := by
      refine sum_le_sum fun e he => ?_
      have h₁ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast,← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
      obtain ⟨he₀,heD⟩ := mem_Icc.mp (hs he)
      rw [norm_mul]
      exact (mul_le_mul h₁ (h e he₀ heD) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ ∑ _e ∈ Icc 1 D, C := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hC)
    _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul]
end
section
variable {q : ℕ} [NeZero q]
def rect (q c : ℕ) (U V : Finset ℕ) (g h G H : ℕ → ℝ) : ℂ :=
  ∑ i ∈ U, ∑ j ∈ V, (G i : ℂ)*(H j : ℂ)*((g i : ℂ)*(h j : ℂ)*
      (hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ))
theorem rect_swap (q c : ℕ) (U V : Finset ℕ) (g h G H : ℕ → ℝ) :
    rect q c U V g h G H = rect q c V U h g H G := by
  rw [rect,rect,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm i j,mul_comm (G i : ℂ) (H j : ℂ),mul_comm (g i : ℂ) (h j : ℂ)]
section
theorem truncated_rectangle (hEst : H1ReturnData) (ho : Odd q) (c P D A B U V N : ℕ) (hB : B ≤ N) (hV : V ≤ N)
    {g h : ArithmeticFunction ℝ} (hg : Free g) (hh : Free h) :
    ‖rect q c (Ioc A B) (Ioc U V) g h (roughTruncatedWeight P D)
      (roughTruncatedWeight P D)‖ ≤ (D:ℝ)^2 * (16*price q*(1+log N)^2) := by
  let W := roughTruncatedWeight P D
  let E i j := (g i : ℂ)*(h j : ℂ)*(hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ)
  let C := 16*price q*(1+log N)^2
  have hp := price_nonneg q
  have hc : 0 ≤ C := by unfold C; positivity
  have he : rect q c (Ioc A B) (Ioc U V) g h W W =
      ∑ i ∈ Ioc A B, (W i : ℂ) * (∑ j ∈ Ioc U V, (W j : ℂ)*E i j) := by
    simp only [rect,E,mul_sum,mul_assoc]
  rw [he,show (D:ℝ)^2*C = (D:ℝ)*((D:ℝ)*C) by ring]
  refine truncate_le P D A B (by positivity) _ ?_
  intro e he _
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine truncate_le P D U V hc _ ?_
  intro d hd _
  rw [sum_comm]
  have ht := (weighted_rectangle (hEst := hEst)) ho (c*(e*d)) (A/e) (B/e) (U/d) (V/d)
    (fun i => g (e*i)) (fun j => h (d*j)) (hg.monotone e) (hh.monotone d)
    (fun i => (hg.bounded (le_refl _)).1) (fun j => (hh.bounded (le_refl _)).1)
  have hh₁ := hh.bounded ((Nat.mul_div_le V d).trans hV)
  have hg₁ := hg.bounded ((Nat.mul_div_le B e).trans hB)
  have hL := log_natCast_nonneg N
  simp only [E,show ∀ i j, c*(e*i*(d*j)) = c*(e*d)*(i*j) from fun i j => by ring]
  refine ht.trans ?_
  calc
    _ ≤ 4*price q*(2*(1+log N))*(2*(1+log N)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh₁.2 (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_left hg₁.2 (by norm_num))
        (mul_nonneg (by norm_num) hg₁.1) (by positivity)
    _ = _ := by unfold C; ring
end
end
end H1Tail.TypeIII.FreePair
end
end
/- H1FreePairRough -/
section
noncomputable section
open Filter Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.FreePair
open H1Tail.Flow.PrimeBox.Two.Mixed
section
def total (Q M U V : Finset ℕ) (f b g h G H : ℕ → ℝ) : ℂ :=
  ∑ q ∈ Q, ∑ c ∈ M, (f q : ℂ)*(b c : ℂ)*rect q c U V g h G H
theorem total_swap (Q M U V : Finset ℕ) (f b g h G H : ℕ → ℝ) :
    total Q M U V f b g h G H = total Q M V U f b h g H G := by
  simp only [total,rect_swap (U := U) (V := V) (g := g) (h := h) (G := G) (H := H)]
def injectAtom : (ℕ × ℕ × ℕ × ℕ) ↪ HardOriginalAtom where
  toFun v := ((1,v.1), (v.2.1,v.2.2.2,1,1), (v.2.2.1,1,1))
  inj' := by
    rintro ⟨q,c,i,j⟩ ⟨w,d,k,l⟩ h
    simp only [Prod.mk.injEq,true_and,and_true] at h
    obtain ⟨rfl,⟨rfl,rfl⟩,rfl⟩ := h
    rfl
theorem inject_product (v : ℕ × ℕ × ℕ × ℕ) :
    hardAssemblyAtomProduct (injectAtom v) = v.2.1*(v.2.2.1*v.2.2.2) := by
  change v.2.1 * v.2.2.2 * 1 * 1 * (v.2.2.1 * 1 * 1) = _
  ring
theorem discrepancy_norm (q n : ℕ) :
    ‖(hardHBPrimeDiscrepancy q n : ℂ)‖ ≤
      hardBandResidueWeight (1,q) n + hardBandPrincipalWeight (1,q) n := by
  have he : hardHBPrimeDiscrepancy q n =
      hardBandResidueWeight (1,q) n - hardBandPrincipalWeight (1,q) n := by
    rw [hardHBPrimeDiscrepancy_eq_negTwo]
    unfold hardBandResidueWeight hardBandPrincipalWeight
    dsimp only
    rw [one_mul]
    <;> rfl
  have hp : 0 ≤ hardBandResidueWeight (1,q) n := by
    unfold hardBandResidueWeight
    split_ifs <;> norm_num
  have hm : 0 ≤ hardBandPrincipalWeight (1,q) n := by
    unfold hardBandPrincipalWeight
    split_ifs <;> positivity
  rw [he,Complex.ofReal_sub]
  simpa only [Complex.norm_of_nonneg hp,Complex.norm_of_nonneg hm] using
    norm_sub_le (hardBandResidueWeight (1,q) n : ℂ) (hardBandPrincipalWeight (1,q) n : ℂ)
def Sizes (x : ℝ) (Q M U V : Finset ℕ) : Prop :=
  (∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ x^(8/13:ℝ) ∧ Odd q) ∧
  (∀ c ∈ M, ∀ i ∈ U, ∀ j ∈ V, c*(i*j) ∈ Ioc 0 ⌊2*x⌋₊)
theorem Sizes.swap {x : ℝ} {Q M U V : Finset ℕ} (hs : Sizes x Q M U V) :
    Sizes x Q M V U :=
  ⟨hs.1,fun c hc j hj i hi => by rw [mul_comm j]; exact hs.2 c hc i hi j hj⟩
theorem long_bounds {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ log x)
    {n : ℕ} (hn : (n:ℝ) ≤ 2*x) : 1+log n ≤ 3*log x := by
  by_cases hz : n = 0
  · rw [hz,Nat.cast_zero,log_zero]; linarith only [hl]
  have hp : 0 < x := by linarith only [hx]
  have hlog := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hn
  rw [log_mul (by norm_num) hp.ne'] at hlog
  linarith only [hl,hlog,log_le_log (by norm_num : (0:ℝ) < 2) hx]
theorem Free.envelope {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ log x)
    {g : ArithmeticFunction ℝ} (hg : Free g) {n N : ℕ} (hd : n ∣ N)
    (hn : 0 < N) (hN : N ≤ ⌊2*x⌋₊) : ‖(g n : ℂ)‖ ≤ 3*log x := by
  obtain ⟨h₀,h₁⟩ := hg.bounded (Nat.le_of_dvd hn hd)
  rw [Complex.norm_of_nonneg h₀]
  exact h₁.trans (long_bounds hx hl ((Nat.cast_le.mpr hN).trans
    (Nat.floor_le (by linarith : (0:ℝ) ≤ 2*x))))
end
section
section
theorem replace_left (hEst : H1ReturnData) (A k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ (Q M U V : Finset ℕ) (f b : ℕ → ℝ)
      (g h : ArithmeticFunction ℝ) (H : ℕ → ℝ),
      Sizes x Q M U V → (∀ q ∈ Q, |f q| ≤ 1) → (∀ c ∈ M, |b c| ≤ B*(log x)^k) →
      Free g → Free h → (∀ j : ℕ, 0 < j → |H j| ≤ j.divisors.card) →
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^(1/200:ℝ)⌋₊
      ‖total Q M U V f b g h (roughCoprimeWeight P) H -
        total Q M U V f b g h (roughTruncatedWeight P D) H‖ ≤ K*x/(log x)^A := by
  obtain ⟨K,hK,hcore⟩ := (eventually_hardHBTypeI_firstFactor_rough_logSaving (hEst := hEst)) (1/200)
    (by norm_num) A 1 0 (k+2) (C₀ := 9*B) (by positivity)
  refine ⟨K,hK,?_⟩
  filter_upwards [hcore,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ)]
    with x hcore hx hl
  intro Q M U V f b g h H hs hf hb hg hh hH
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^(1/200:ℝ)⌋₊
  let W := ({1} : Finset ℕ) ×ˢ Q
  let S := Q ×ˢ M ×ˢ U ×ˢ V
  let T := S.map injectAtom
  let F (z : HardOriginalAtom) : ℂ :=
    (f z.1.2 : ℂ)*(b z.2.1.1 : ℂ)*(H z.2.1.2.1 : ℂ)*(g z.2.2.1 : ℂ)*(h z.2.1.2.1 : ℂ)*
      (hardHBPrimeDiscrepancy z.1.2 (hardAssemblyAtomProduct z) : ℂ)
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hl₀ : 0 < log x := zero_lt_one.trans_le hl
  have hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x := by
    intro p hp
    obtain ⟨h₁,hq⟩ := mem_product.mp hp
    rw [show p.1 = 1 from mem_singleton.mp h₁,one_mul]
    exact ⟨(hs.1 _ hq).1,((hs.1 _ hq).2.1.trans
      (rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (8:ℝ)/13 ≤ 1))).trans
        (by rw [rpow_one]; linarith only [hx])⟩
  have hT : ∀ z ∈ T, z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ Ioc 0 ⌊2*x⌋₊ := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    simp only [S,mem_product] at hv
    rw [inject_product]
    exact ⟨mem_product.mpr ⟨mem_singleton_self _,hv.1⟩,hs.2 _ hv.2.1 _ hv.2.2.1 _ hv.2.2.2⟩
  have hF : ∀ z ∈ T, ‖F z‖ ≤ 9*B*(log x)^(k+2)*((hardAssemblyAtomProduct z).divisors.card:ℝ)^1 *
      ((z.1.1*z.1.2).divisors.card:ℝ)^0 *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z)+
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    intro z hz
    obtain ⟨⟨q,c,i,j⟩,hv,rfl⟩ := mem_map.mp hz
    simp only [S,mem_product] at hv
    obtain ⟨hq,hc,hi,hj⟩ := hv
    let n := c*(i*j)
    have ht := mem_Ioc.mp (hs.2 c hc i hi j hj)
    have hd : j ∣ n := (dvd_mul_left j i).trans (dvd_mul_left _ _)
    have hd' : i ∣ n := (dvd_mul_right i j).trans (dvd_mul_left _ _)
    have hh₁ : ‖(H j : ℂ)‖ ≤ (n.divisors.card:ℝ) := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (hH j (Nat.pos_of_dvd_of_pos hd ht.1)).trans
        (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd ht.1.ne' hd)))
    have hf₁ : ‖(f q : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hf q hq
    have hb₁ : ‖(b c : ℂ)‖ ≤ B*(log x)^k := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hb c hc
    simp only [F,inject_product,pow_one,pow_zero,mul_one]
    change ‖(f q : ℂ)*(b c : ℂ)*(H j : ℂ)*(g i : ℂ)*(h j : ℂ)*
      (hardHBPrimeDiscrepancy q n : ℂ)‖ ≤ 9*B*(log x)^(k+2)*(n.divisors.card:ℝ)*
      (hardBandResidueWeight (1,q) n+hardBandPrincipalWeight (1,q) n)
    rw [norm_mul]
    refine mul_le_mul ?_ (discrepancy_norm q n) (norm_nonneg _) (by positivity)
    simp only [norm_mul]
    calc
      _ ≤ 1*(B*(log x)^k)*(n.divisors.card:ℝ)*(3*log x)*(3*log x) := by
        have h₁ := hg.envelope hx hl hd' ht.1 ht.2
        have h₂ := hh.envelope hx hl hd ht.1 ht.2
        gcongr
      _ = _ := by rw [pow_add]; ring
  have hr := hcore W T F hT hW hF
  simp only [T,S,sum_map,sum_product,F,inject_product] at hr
  refine le_trans (le_of_eq (congrArg norm ?_)) hr
  dsimp only [total,rect,P,D]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ = (f q : ℂ)*(b c : ℂ)*(H j : ℂ)*(g i : ℂ)*(h j : ℂ)*
    (hardHBPrimeDiscrepancy q (c*(i*j)) : ℂ)*
    ((roughCoprimeWeight P i : ℂ)-(roughTruncatedWeight P D i : ℂ))
  dsimp only [P,D]
  ring
end
end
section
theorem price_bound :
    ∃ C > (0:ℝ), ∀ {x : ℝ}, 1 ≤ x → ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(8/13:ℝ) →
      price q ≤ C*x^(1/200+4/13:ℝ)*(1+log x)^2 := by
  obtain ⟨C,hC,ht⟩ := divisors_card_rpow_subpower (A := 2) (ε := 1/200)
    (by norm_num) (by norm_num)
  refine ⟨12*C,by positivity,?_⟩
  intro x hx q hq hqx
  have hx₀ := zero_lt_one.trans_le hx
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hq₁ : (q:ℝ) ≤ x := hqx.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx (by norm_num : (8:ℝ)/13 ≤ 1))
  have hl := log_nonneg hx
  have hqlog := log_natCast_nonneg q
  have hlq := log_le_log hq' hq₁
  have hd : (q.divisors.card:ℝ)^2 ≤ C*x^(1/200:ℝ) := by
    have hd := ht q hq
    rw [rpow_two] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (Nat.cast_nonneg _) hq₁ (by norm_num)) hC.le)
  have hs : sqrt q ≤ x^(4/13:ℝ) := by
    rw [sqrt_eq_rpow]
    refine (rpow_le_rpow (Nat.cast_nonneg _) hqx (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [← rpow_mul hx₀.le]; norm_num
  calc
    price q = 4*(q.divisors.card:ℝ)^2*sqrt q*(1+log q)*(3+2*log q) := by
      unfold price unitPrice
      ring
    _ ≤ 4*(C*x^(1/200:ℝ))*x^(4/13:ℝ)*(1+log x)*(3*(1+log x)) := by
      have h₁ : 3+2*log q ≤ 3*(1+log x) := by linarith only [hl,hlq]
      gcongr
    _ = _ := by rw [rpow_add hx₀]; ring
theorem sum_norm_card {ι : Type} (S : Finset ι) (F : ι → ℂ) {C : ℝ}
    (h : ∀ i ∈ S, ‖F i‖ ≤ C) : ‖∑ i ∈ S, F i‖ ≤ S.card*C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
theorem Sizes.card {x : ℝ} {Q M U V : Finset ℕ} (hx : 1 ≤ x)
    (hs : Sizes x Q M U V) : (Q.card:ℝ) ≤ x^(8/13:ℝ) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hsub : Q ⊆ Icc 1 ⌊x^(8/13:ℝ)⌋₊ :=
    fun q hq => mem_Icc.mpr ⟨(hs.1 _ hq).1,Nat.le_floor (hs.1 _ hq).2.1⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  simp only [Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
section
theorem truncated_power (hEst : H1ReturnData) (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ {x : ℝ}, 2 ≤ x → 1 ≤ log x →
    ∀ (Q M : Finset ℕ) (A T U V : ℕ) (f b : ℕ → ℝ) (g h : ArithmeticFunction ℝ) (P : ℕ),
      Sizes x Q M (Ioc A T) (Ioc U V) → (M.card:ℝ) ≤ x^(1/20:ℝ) →
      T ≤ ⌊2*x⌋₊ → V ≤ ⌊2*x⌋₊ → (∀ q ∈ Q, |f q| ≤ 1) → (∀ c ∈ M, |b c| ≤ B*(log x)^k) →
      Free g → Free h → let W := roughTruncatedWeight P ⌊x^(1/200:ℝ)⌋₊
      ‖total Q M (Ioc A T) (Ioc U V) f b g h W W‖ ≤
        C*x^(1-31/2600:ℝ)*(1+log x)^(k+4) := by
  obtain ⟨C,hC,hp⟩ := price_bound
  refine ⟨144*B*C,by positivity,?_⟩
  intro x hx hl Q M A T U V f b g h P hs hM hT hV hf hb hg hh W
  let D := ⌊x^(1/200:ℝ)⌋₊
  let N := ⌊2*x⌋₊
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl₀ := zero_lt_one.trans_le hl
  have hlog : 1+log N ≤ 3*(1+log x) :=
    (long_bounds hx hl (Nat.floor_le (by positivity : (0:ℝ) ≤ 2*x))).trans (by linarith)
  have hD : (D:ℝ) ≤ x^(1/200:ℝ) := Nat.floor_le (by positivity)
  have hQ := hs.card hx₁
  let R := (x^(1/200:ℝ))^2*(16*(C*x^(1/200+4/13:ℝ)*(1+log x)^2)*(3*(1+log x))^2)
  have hR : 0 ≤ R := by unfold R; positivity
  have he (q : ℕ) (hq : q ∈ Q) (c : ℕ) (hc : c ∈ M) :
      ‖(f q : ℂ)*(b c : ℂ)*rect q c (Ioc A T) (Ioc U V) g h W W‖ ≤
        1*(B*(1+log x)^k)*R := by
    obtain ⟨hq₀,hqx,ho⟩ := hs.1 q hq
    letI : NeZero q := ⟨hq₀.ne'⟩
    have hr : ‖rect q c (Ioc A T) (Ioc U V) g h W W‖ ≤ R := by
      refine ((truncated_rectangle (hEst := hEst)) ho c P D A T U V N hT hV hg hh).trans ?_
      have hpq := hp hx₁ q hq₀ hqx
      have hp₀ := price_nonneg q
      have hn := log_natCast_nonneg N
      unfold R
      gcongr
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hb₁ : |b c| ≤ B*(1+log x)^k :=
      (hb _ hc).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl₀.le (by linarith) _) hB.le)
    exact mul_le_mul (mul_le_mul (hf q hq) hb₁ (abs_nonneg _) zero_le_one) hr
      (norm_nonneg _) (by positivity)
  refine (sum_norm_card Q _ (fun q hq => sum_norm_card M _ (he q hq))).trans ?_
  calc
    _ ≤ x^(8/13:ℝ)*(x^(1/20:ℝ)*(1*(B*(1+log x)^k)*R)) := by gcongr
    _ = _ := by
      unfold R
      rw [show (1-31/2600:ℝ) = 8/13 + (1/20 + ((1/200)*↑(2:ℕ)+(1/200+4/13))) by norm_num,
        rpow_add hx₀ (8/13:ℝ),rpow_add hx₀ (1/20:ℝ),rpow_add hx₀ ((1/200:ℝ)*↑(2:ℕ)),
        rpow_mul_natCast hx₀.le,pow_add]
      ring
end
end
section
section
theorem two_free (hEst : H1ReturnData) (A k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ (Q M : Finset ℕ) (a t u v : ℕ) (f b : ℕ → ℝ) (g h : ArithmeticFunction ℝ),
      Sizes x Q M (Ioc a t) (Ioc u v) → (M.card:ℝ) ≤ x^(1/20:ℝ) →
      t ≤ ⌊2*x⌋₊ → v ≤ ⌊2*x⌋₊ → (∀ q ∈ Q, |f q| ≤ 1) → (∀ c ∈ M, |b c| ≤ B*(log x)^k) →
      Free g → Free h →
      let R := roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x))
      ‖total Q M (Ioc a t) (Ioc u v) f b g h R R‖ ≤ K*x/(log x)^A := by
  obtain ⟨E,hE,he⟩ := (replace_left (hEst := hEst)) A k hB
  obtain ⟨C,hC,hc⟩ := (truncated_power (hEst := hEst)) k hB
  obtain ⟨J,hJ,hj⟩ := powerSaving_absorbs_logLoss (σ := 31/2600) (by norm_num) A (k+4)
  refine ⟨E+E+C*J,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop (1:ℝ)]
    with x he hx hl
  intro Q M a t u v f b g h hs hM ht hv hf hb hg hh R
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl₀ := zero_lt_one.trans_le hl
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^(1/200:ℝ)⌋₊
  let W := roughTruncatedWeight P D
  let U := Ioc a t
  let V := Ioc u v
  let S := total Q M U V f b g h
  have hr (j : ℕ) (hj : 0 < j) : |R j| ≤ (j.divisors.card:ℝ) := by
    have hh : (1:ℝ) ≤ j.divisors.card := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hj.ne'⟩⟩ :
        0 < j.divisors.card)
    refine le_trans ?_ hh
    unfold R roughCoprimeWeight
    split_ifs <;> norm_num
  have h₁ : ‖S R R-S W R‖ ≤ E*x/(log x)^A := he Q M U V f b g h R hs hf hb hg hh hr
  have h₂ : ‖S W R-S W W‖ ≤ E*x/(log x)^A := by
    unfold S
    rw [total_swap Q M U V f b g h W R,total_swap Q M U V f b g h W W]
    exact he Q M V U f b h g W hs.swap hf hb hh hg
      (fun _ hn => roughTruncatedWeight_abs_le hn.ne')
  have h₃ : ‖S W W‖ ≤ C*J*x/(log x)^A := by
    refine (hc hx hl Q M a t u v f b g h P hs hM ht hv hf hb hg hh).trans ?_
    rw [mul_assoc]
    calc
      _ ≤ C*(J*x/(1+log x)^A) := mul_le_mul_of_nonneg_left (hj hx₁) hC.le
      _ = C*J*x/(1+log x)^A := by ring
      _ ≤ _ := by gcongr; linarith
  have hid : S R R = (S R R-S W R)+(S W R-S W W)+S W W := by ring
  change ‖S R R‖ ≤ _
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq
    (by ring))
end
end
end H1Tail.TypeIII.FreePair
end
end
/- H1FreePairCells -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII.FreePair
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.ThreeLong
section
variable {x Y h a κ : ℝ} {j : Fin 6} {k : Slots j → ℕ}
def Full (x Y h : ℝ) {j : Fin 6} (k : Slots j → ℕ) : Prop :=
  ∀ u ∈ domain x h k, (List.ofFn u).prod ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊
theorem full_of_complete (hc : complete x Y a κ h k) : Full x Y h k := by
  obtain ⟨L,hL⟩ := hc
  exact fun u hu => (hL u hu).1
theorem Full.cross (hc : Full x Y h k) (tag : Slots j → Bool) {m n : ℕ}
    (hm : m ∈ axisProducts (domain x h k) tag true)
    (hn : n ∈ axisProducts (domain x h k) tag false) : m*n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ := by
  let labels := List.ofFn tag
  obtain ⟨u,hu,hm'⟩ := mem_image.mp hm
  obtain ⟨v,hv,hn'⟩ := mem_image.mp hn
  obtain ⟨w,hw,hT,hU⟩ := chooseSlots_merge (labels := labels) (by simp [boxes,labels])
    (chooseSlots_forall₂ (domain_forall₂ hu) labels true)
    (chooseSlots_forall₂ (domain_forall₂ hv) labels false)
  obtain ⟨s,hs,rfl⟩ := exists_domain_of_forall₂ hw
  change (chooseSlots (List.ofFn u) labels true).prod = m at hm'
  change (chooseSlots (List.ofFn v) labels false).prod = n at hn'
  have hP := chooseSlots_prod_both s tag
  change (chooseSlots (List.ofFn s) labels true).prod*(chooseSlots (List.ofFn s) labels false).prod = _ at hP
  rw [hT,hU,hm',hn'] at hP
  rw [hP]
  exact hc _ hs
theorem coordinate {u : Slots j → ℕ} (hu : u ∈ domain x h k) (i : Slots j) :
    0 < u i ∧ u i ≤ ⌊2*x⌋₊ :=
  mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).1
theorem axis_interval (hh : 0 < h) (hD : (domain x h k).Nonempty) (i : Slots j) :
    ∃ A B, ThreeLong.axis x h (k i) = Ioc A B ∧ B ≤ ⌊2*x⌋₊ := by
  obtain ⟨u,hu⟩ := hD
  have h₀ : ThreeLong.axis x h (k i) ∈ boxes x h k := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨A,B,he⟩ := ThreeLong.boxes_are_Ioc hh k _ h₀
  have hi := Fintype.mem_piFinset.mp hu i
  have hB : B ∈ ThreeLong.axis x h (k i) := by
    rw [he] at hi ⊢
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le (mem_Ioc.mp hi).2,le_rfl⟩
  exact ⟨A,B,he,(mem_Ioc.mp (mem_filter.mp hB).1).2⟩
theorem update_mem {u : Slots j → ℕ} (hu : u ∈ domain x h k)
    (i : Slots j) {n : ℕ} (hn : n ∈ ThreeLong.axis x h (k i)) :
    Function.update u i n ∈ domain x h k := by
  refine Fintype.mem_piFinset.mpr fun l => ?_
  by_cases hl : l = i
  · subst l
    simpa only [Function.update_self] using hn
  rw [Function.update_of_ne hl]
  exact Fintype.mem_piFinset.mp hu l
theorem Full.compare (hc : Full x Y h k) (hx : 0 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    {u v : Slots j → ℕ} (hu : u ∈ domain x h k) (hv : v ∈ domain x h k) (i : Slots j) :
    (u i:ℝ) ≤ 2*(v i:ℝ) := by
  have ht := update_mem hv i (Fintype.mem_piFinset.mp hu i)
  have h₁ := ((hardHBPrime_mem_shell_floor_iff hx (hx.trans hxy)).mp (hc _ ht)).2.trans hY
  have h₂ := ((hardHBPrime_mem_shell_floor_iff hx (hx.trans hxy)).mp (hc _ hv)).1
  rw [List.prod_ofFn,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,
    Nat.cast_mul] at h₁
  rw [List.prod_ofFn,← mul_prod_erase _ _ (mem_univ i),Nat.cast_mul] at h₂
  refine (lt_of_mul_lt_mul_right (a := ((∏ l ∈ univ.erase i, v l : ℕ):ℝ)) ?_ (by positivity)).le
  rw [mul_assoc 2]
  exact h₁.trans_lt (mul_lt_mul_of_pos_left h₂ (by norm_num))
end
section
variable {x Y h κ : ℝ} {j : Fin 6} {k : Slots j → ℕ}
def Middle (x : ℝ) (n : ℕ) : Prop :=
  x^(1/300:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ x^(1/3+1/2000000:ℝ)
def Large (x : ℝ) (n : ℕ) : Prop := x^(1/3+1/2000000:ℝ) < (n:ℝ)
def component {j : Fin 6} (u : Slots j → ℕ) (tag : Slots j → Bool) (e : Bool) :=
  (chooseSlots (List.ofFn u) (List.ofFn tag) e).prod
theorem component_mem {u : Slots j → ℕ} (hu : u ∈ domain x h k)
    (tag : Slots j → Bool) (e : Bool) :
    component u tag e ∈ axisProducts (domain x h k) tag e :=
  mem_image.mpr ⟨u,hu,rfl⟩
theorem tiny_part (hx : 1 < x) (u : Slots j → ℕ) (tag : Slots j → Bool) (e : Bool)
    (ht : ∀ i, tag i = e → (u i:ℝ) ≤ x^(1/240:ℝ)) :
    (component u tag e:ℝ) ≤ x^(1/20:ℝ) := by
  have hx₀ := zero_lt_one.trans hx
  rw [component,chooseSlots_prod,Nat.cast_prod]
  calc
    _ ≤ ∏ _i : Slots j, x^(1/240:ℝ) := by
      refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
      split_ifs with hi
      · exact ht i hi
      rw [Nat.cast_one]
      exact one_le_rpow hx.le (by norm_num)
    _ ≤ _ := by
      rw [prod_const,card_univ,Fintype.card_fin,← rpow_mul_natCast hx₀.le]
      refine rpow_le_rpow_of_exponent_le hx.le ?_
      have hj : (2*(j.val+1):ℕ) ≤ 12 := by have := j.isLt; omega
      have hj' : ((2*(j.val+1):ℕ):ℝ) ≤ 12 := by exact_mod_cast hj
      linarith only [hj']
theorem large_in_part (hx : 1 < x) (u : Slots j → ℕ) (tag : Slots j → Bool) (e : Bool)
    (hn : ¬∃ i : Slots j, Middle x (u i)) (hb : x^(1/3:ℝ) ≤ (component u tag e:ℝ)) :
    ∃ i : Slots j, tag i = e ∧ Large x (u i) := by
  by_contra hno
  have ht (i : Slots j) (hi : tag i = e) : (u i:ℝ) ≤ x^(1/240:ℝ) := by
    have hh : (u i:ℝ) ≤ x^(1/3+1/2000000:ℝ) :=
      not_lt.mp (fun h => hno ⟨i,hi,h⟩)
    have hl : (u i:ℝ) < x^(1/300:ℝ) := lt_of_not_ge (fun h => hn ⟨i,h,hh⟩)
    exact hl.le.trans (rpow_le_rpow_of_exponent_le hx.le (by norm_num))
  exact (not_lt_of_ge (hb.trans (tiny_part hx u tag e ht)))
    (rpow_lt_rpow_of_exponent_lt hx (by norm_num))
theorem find_pair (hx : 1 < x) (hxy : x ≤ Y) (hc : complete x Y (1/3) κ h k)
    {u : Slots j → ℕ} (hu : u ∈ domain x h k) (hn : ¬∃ i : Slots j, Middle x (u i)) :
    ∃ a b : Slots j, a ≠ b ∧ Large x (u a) ∧ Large x (u b) := by
  obtain ⟨tag,g⟩ := good_exists hc
  obtain ⟨hs,hm,hn'⟩ := g _ (component_mem hu tag true) _ (component_mem hu tag false)
  have hx₀ := (zero_lt_one.trans hx).le
  have hp := ((hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hxy)).mp hs).1
  rw [Nat.cast_mul] at hp
  have hpow := rpow_le_rpow hx₀ hp.le (by norm_num : (0:ℝ) ≤ 1/3)
  obtain ⟨a,ha,ha'⟩ := large_in_part hx u tag true hn (hpow.trans hm)
  obtain ⟨b,hb,hb'⟩ := large_in_part hx u tag false hn (hpow.trans hn')
  exact ⟨a,b,by rintro rfl; simp [ha] at hb,ha',hb'⟩
theorem no_third (hx : 1 < x) (ht : 2 ≤ x^(1/2000000:ℝ)) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (hc : Full x Y h k) {u : Slots j → ℕ} (hu : u ∈ domain x h k)
    {a b c : Slots j} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Large x (u a)) (hb : Large x (u b)) : ¬ Large x (u c) := by
  intro hd
  let z := x^(1/3+1/2000000:ℝ)
  have hx₀ := zero_lt_one.trans hx
  have hz : 0 < z := by unfold z; positivity
  have hprod := ((hardHBPrime_mem_shell_floor_iff hx₀.le (hx₀.le.trans hxy)).mp (hc u hu)).2.trans hY
  rw [List.prod_ofFn,Nat.cast_prod] at hprod
  have he : 2*x ≤ z*z*z := by
    unfold z
    rw [← rpow_add hx₀,← rpow_add hx₀]
    refine (mul_le_mul_of_nonneg_right ht hx₀.le).trans ?_
    conv_lhs => rhs; rw [← rpow_one x]
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hsmall : z*z*z < ∏ i ∈ ({a,b,c}:Finset (Slots j)), (u i:ℝ) := by
    rw [prod_insert (by simp [hab,hac]),prod_insert (by simp [hbc]),prod_singleton,← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha hz) hz |>.trans
      ((mul_lt_mul_of_pos_left hb (hz.trans ha) |>.trans_le le_rfl |> fun hh =>
        mul_lt_mul_of_pos_right hh hz).trans
          (mul_lt_mul_of_pos_left hd (mul_pos (hz.trans ha) (hz.trans hb))))
  have hle : (∏ i ∈ ({a,b,c}:Finset (Slots j)), (u i:ℝ)) ≤ ∏ i, (u i:ℝ) := by
    refine prod_le_prod_of_subset_of_one_le (subset_univ _) (fun _ _ => by positivity) ?_
    intro i _ _
    exact_mod_cast (show 1 ≤ u i from (coordinate hu i).1)
  exact (not_lt_of_ge (hle.trans (hprod.trans he))) hsmall
end
section
variable {x Y h κ : ℝ} {j : Fin 6} {k : Slots j → ℕ}
def outside {j : Fin 6} (S : Finset (Slots j)) (i : Slots j) := decide (i ∉ S)
theorem inside_prod (u : Slots j → ℕ) (S : Finset (Slots j)) :
    component u (outside S) false = ∏ i ∈ S, u i := by
  rw [component,chooseSlots_prod]
  have h : univ.filter (fun i => outside S i = false) = S := by ext i; simp [outside]
  rw [← prod_filter,h]
theorem inside_one {a : Slots j} {n : ℕ}
    (hn : n ∈ axisProducts (domain x h k) (outside {a}) false) :
    ∃ u ∈ domain x h k, n = u a := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  exact ⟨u,hu,by rw [show (chooseSlots (List.ofFn u) (List.ofFn (outside {a})) false).prod =
    component u (outside {a}) false from rfl,inside_prod,prod_singleton]⟩
theorem inside_two {a b : Slots j} (hab : a ≠ b) (hD : (domain x h k).Nonempty)
    {i l : ℕ} (hi : i ∈ ThreeLong.axis x h (k a)) (hl : l ∈ ThreeLong.axis x h (k b)) :
    i*l ∈ axisProducts (domain x h k) (outside {a,b}) false := by
  obtain ⟨u,hu⟩ := hD
  have hv := update_mem (update_mem hu a hi) b hl
  have he := component_mem hv (outside {a,b}) false
  rw [inside_prod,prod_insert (by simp [hab]),prod_singleton,
    Function.update_of_ne hab,Function.update_self,Function.update_self] at he
  exact he
theorem fine_shift (hx : 1 < x) (ht : 2 ≤ x^(1/2000000:ℝ))
    {a b : ℝ} (hab : 1/2000000+a ≤ b) : 2*x^a ≤ x^b := by
  have hx₀ := zero_lt_one.trans hx
  refine (mul_le_mul_of_nonneg_right ht (rpow_nonneg hx₀.le a)).trans ?_
  rw [← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hx.le hab
theorem Free.large_slot (hx : 2 ≤ x) {u : Slots j → ℕ}
    (hw : hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j (List.ofFn u) ≠ 0)
    {a : Slots j} (ha : Large x (u a)) : j.val+1 ≤ a.val := by
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have h₁ : 1 ≤ x := by linarith only [hx]
  have hlim : (2*x)^(1/6:ℝ) ≤ x^(1/3+1/2000000:ℝ) := by
    refine (rpow_le_rpow (by positivity : (0:ℝ) ≤ 2*x)
      (by nlinarith only [mul_le_mul_of_nonneg_right hx hx₀] : 2*x ≤ x^2)
      (by norm_num : (0:ℝ) ≤ 1/6)).trans ?_
    rw [← rpow_natCast,← rpow_mul hx₀]
    exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  by_contra! h
  have hil : a.val < (List.ofFn u).length := by rw [List.length_ofFn]; exact a.isLt
  have hb := hardHBOrderedCoeff_moebius_support hw h hil
  rw [hardHBFactorAt,getElem!_pos (List.ofFn u) a.val hil,List.getElem_ofFn] at hb
  exact (not_lt_of_ge ((Nat.cast_le.mpr hb).trans
    ((Nat.floor_le (by positivity : 0 ≤ (2*x)^(1/6:ℝ))).trans hlim))) ha
theorem small_remainder (hx : 1 < x) (ht : 2 ≤ x^(1/2000000:ℝ))
    (hxy : x ≤ Y) (hY : Y ≤ 2*x) (hc : Full x Y h k)
    {u : Slots j → ℕ} (hu : u ∈ domain x h k) (hn : ¬∃ i : Slots j, Middle x (u i))
    {a b : Slots j} (hab : a ≠ b) (ha : Large x (u a)) (hb : Large x (u b))
    {m : ℕ} (hm : m ∈ axisProducts (domain x h k) (outside {a,b}) true) :
    (m:ℝ) ≤ x^(1/20:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  refine tiny_part hx v (outside {a,b}) true ?_
  intro i hi
  simp only [outside,decide_eq_true_eq,mem_insert,mem_singleton,not_or] at hi
  have hthird := no_third hx ht hxy hY hc hu hab (Ne.symm hi.1) (Ne.symm hi.2) ha hb
  have hs : (u i:ℝ) < x^(1/300:ℝ) :=
    lt_of_not_ge (fun h => hn ⟨i,h,not_lt.mp hthird⟩)
  exact (hc.compare (zero_lt_one.trans hx).le hxy hY hv hu i).trans
    ((mul_le_mul_of_nonneg_left hs.le (by norm_num : (0:ℝ) ≤ 2)).trans
      (fine_shift hx ht (by norm_num)))
theorem middle_bounds (hx : 1 < x) (ht : 2 ≤ x^(1/2000000:ℝ))
    (hxy : x ≤ Y) (hY : Y ≤ 2*x) (hc : Full x Y h k)
    {u : Slots j → ℕ} (hu : u ∈ domain x h k) {a : Slots j} (ha : Middle x (u a))
    {n : ℕ} (hn : n ∈ axisProducts (domain x h k) (outside {a}) false) :
    x^(1/400:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ x^(1/3+1/1000000:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := inside_one hn
  have hx₀ := (zero_lt_one.trans hx).le
  constructor
  · have he := (fine_shift hx ht (by norm_num : (1:ℝ)/2000000+1/400 ≤ 1/300)).trans
      (ha.1.trans (hc.compare hx₀ hxy hY hu hv a))
    exact le_of_mul_le_mul_left he (by norm_num)
  exact (hc.compare hx₀ hxy hY hv hu a).trans
    ((mul_le_mul_of_nonneg_left ha.2 (by norm_num : (0:ℝ) ≤ 2)).trans
      (fine_shift hx ht (by norm_num)))
end
section
theorem axis_nonzero {x h : ℝ} {j : Fin 6} {k : Slots j → ℕ}
    (hDom : (domain x h k).Nonempty) (y P : ℕ) (labels : Slots j → Bool) (side : Bool)
    {n : ℕ} (hn : hardHBBoxAxis (hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k))
      (List.ofFn labels) side n ≠ 0) : n ∈ axisProducts (domain x h k) labels side ∧ n.Coprime P := by
  obtain ⟨u₀,hu₀⟩ := hDom
  have hBoxLen : (boxes x h k).length = (List.ofFn labels).length := by simp only [boxes,List.length_ofFn]
  have hB := chooseSlots_forall₂ (domain_forall₂ hu₀) (List.ofFn labels) (!side)
  obtain ⟨hC,l,hl,hProd⟩ := hardHBBoxAxis_nonzero_support P (hardHBOrderedFunctions y j)
    (boxes x h k) (List.ofFn labels) side (by simp only [boxes,hardHBOrderedFunctions_length,List.length_ofFn]) hn
  refine ⟨?_,hC⟩
  suffices ∃ w : List ℕ, List.Forall₂ (fun B t => t ∈ B) (boxes x h k) w ∧
      chooseSlots w (List.ofFn labels) side = l by
    obtain ⟨w,hw,hW⟩ := this
    obtain ⟨u,hu,rfl⟩ := exists_domain_of_forall₂ hw
    exact mem_image.mpr ⟨u,hu,by rw [hW,hProd]⟩
  cases side
  · obtain ⟨w,hw,_,hF⟩ := chooseSlots_merge hBoxLen hB hl
    exact ⟨w,hw,hF⟩
  · obtain ⟨w,hw,hT,_⟩ := chooseSlots_merge hBoxLen hl hB
    exact ⟨w,hw,hT⟩
end
end H1Tail.TypeIII.FreePair
end
end
/- H1FreePairExtract -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII.FreePair
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.ThreeLong
section
def restricted (P : ℕ) (g : ArithmeticFunction ℝ) (U : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ U ∧ n.Coprime P then g n else 0, by split_ifs <;> simp⟩
theorem boxes_prod {d : ℕ} (P : ℕ) (g : Fin d → ArithmeticFunction ℝ)
    (U : Fin d → Finset ℕ) (tag : Fin d → Bool) (e : Bool) :
    hardHBBoxAxis (hardHBBoxFunctions P (List.ofFn g) (List.ofFn U)) (List.ofFn tag) e =
      ∏ i, if tag i = e then restricted P (g i) (U i) else 1 := by
  induction d with
  | zero => simp [hardHBBoxAxis,hardHBBoxFunctions]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,Fin.prod_univ_succ]
    let f := restricted P (g 0) (U 0)
    let fs := hardHBBoxFunctions P (List.ofFn fun i : Fin d => g i.succ)
      (List.ofFn fun i : Fin d => U i.succ)
    let t := List.ofFn fun i : Fin d => tag i.succ
    change hardHBBoxAxis (f::fs) (tag 0::t) e = _
    have hh := ih (fun i => g i.succ) (fun i => U i.succ) (fun i => tag i.succ)
    change hardHBBoxAxis fs t e = _ at hh
    rw [← hh]
    by_cases he : tag 0 = e
    · simp only [hardHBBoxAxis,List.zip_cons_cons,List.filter_cons,beq_iff_eq,he,if_true,
        List.map_cons,List.prod_cons]
      rfl
    · simp only [hardHBBoxAxis,List.zip_cons_cons,List.filter_cons,beq_iff_eq,he,if_false,one_mul]
def orderedAt (y : ℕ) (j : Fin 6) (a : Slots j) : ArithmeticFunction ℝ :=
  (hardHBOrderedFunctions y j)[a.val]'(by rw [hardHBOrderedFunctions_length]; exact a.isLt)
theorem ordered_eq (y : ℕ) (j : Fin 6) :
    List.ofFn (orderedAt y j) = hardHBOrderedFunctions y j := by
  apply List.ext_getElem
  · rw [List.length_ofFn,hardHBOrderedFunctions_length]
  intro i hi hj
  rw [List.getElem_ofFn]
  rfl
theorem ordered_free {j : Fin 6} (y : ℕ) {a : Slots j} (ha : j.val+1 ≤ a.val) :
    Free (orderedAt y j a) := hardHBTypeI_freeFunction y j a.isLt ha
theorem pair_axis (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ)
    (y P : ℕ) {a b : Slots j} (hab : a ≠ b) :
    hardHBBoxAxis (hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k))
      (List.ofFn (outside {a,b})) false =
    restricted P (orderedAt y j a) (ThreeLong.axis x h (k a)) *
      restricted P (orderedAt y j b) (ThreeLong.axis x h (k b)) := by
  rw [← ordered_eq y j,boxes,boxes_prod,← prod_filter]
  have he : univ.filter (fun i => outside ({a,b}:Finset (Slots j)) i = false) = {a,b} := by
    ext i
    simp only [outside,decide_eq_false_iff_not,not_not,mem_filter,mem_univ,true_and]
  rw [he,prod_insert (by simp [hab]),prod_singleton]
theorem restricted_in (P : ℕ) (g : ArithmeticFunction ℝ) {U : Finset ℕ} {n : ℕ} (hn : n ∈ U) :
    restricted P g U n = roughCoprimeWeight P n*g n := by
  change (if n ∈ U ∧ n.Coprime P then g n else 0) = _
  by_cases hc : n.Coprime P
  · rw [roughCoprimeWeight,if_pos hc,if_pos ⟨hn,hc⟩,one_mul]
  rw [roughCoprimeWeight,if_neg hc,if_neg (fun h => hc h.2),zero_mul]
theorem restricted_out (P : ℕ) (g : ArithmeticFunction ℝ) {U : Finset ℕ} {n : ℕ} (hn : n ∉ U) :
    restricted P g U n = 0 := if_neg (fun h => hn h.1)
end
section
theorem product_discrepancy (T U : Finset ℕ) (α β : ℕ → ℝ) (d : ℕ) :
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
theorem sum_restricted (P : ℕ) (U V Z : Finset ℕ) (g h : ArithmeticFunction ℝ)
    (hZ : ∀ n ∈ Z, 0 < n) (hUV : ∀ i ∈ U, ∀ j ∈ V, i*j ∈ Z) (K : ℕ → ℝ) :
    ∑ n ∈ Z, (restricted P g U * restricted P h V) n * K n =
      ∑ i ∈ U, ∑ j ∈ V, roughCoprimeWeight P i*g i*(roughCoprimeWeight P j*h j)*K (i*j) := by
  let S := U ×ˢ V
  let F (p : ℕ × ℕ) := restricted P g U p.1*restricted P h V p.2*K (p.1*p.2)
  have hs (p : ℕ × ℕ) (hp : p ∈ S) : p.1*p.2 ∈ Z :=
    hUV _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
  trans ∑ n ∈ Z, ∑ p ∈ S.filter (fun p => p.1*p.2 = n), F p
  · refine sum_congr rfl fun n hn => ?_
    have hsub : S.filter (fun p => p.1*p.2 = n) ⊆ n.divisorsAntidiagonal := fun p hp =>
      Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2,(hZ _ hn).ne'⟩
    rw [ArithmeticFunction.mul_apply,sum_mul]
    trans ∑ p ∈ n.divisorsAntidiagonal, F p
    · refine sum_congr rfl fun p hp => ?_
      unfold F
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
    symm
    refine sum_subset hsub ?_
    intro p hp hnot
    have hout : p.1 ∉ U ∨ p.2 ∉ V := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨mem_product.mpr h,(Nat.mem_divisorsAntidiagonal.mp hp).1⟩)
    unfold F
    rcases hout with h₁|h₂
    · rw [restricted_out P g h₁,zero_mul,zero_mul]
    · rw [restricted_out P h h₂,mul_zero,zero_mul]
  rw [sum_fiberwise_of_maps_to hs F]
  unfold S
  rw [sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [F,restricted_in P g hi,restricted_in P h hj]
theorem total_eq (P : ℕ) (Q M U V Z : Finset ℕ) (f b : ℕ → ℝ) (g h : ArithmeticFunction ℝ)
    (hZ : ∀ n ∈ Z, 0 < n) (hUV : ∀ i ∈ U, ∀ j ∈ V, i*j ∈ Z) :
    ((∑ q ∈ Q, f q * bilinearDiscrepancy M Z b
      (restricted P g U * restricted P h V : ArithmeticFunction ℝ) (-2) q : ℝ) : ℂ) =
    total Q M U V f b g h (roughCoprimeWeight P) (roughCoprimeWeight P) := by
  rw [Complex.ofReal_sum,total]
  refine sum_congr rfl fun q hq => ?_
  rw [← product_discrepancy,mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun c _ => ?_
  let K (n : ℕ) := hardHBPrimeDiscrepancy q (c*n)
  have he : ∑ n ∈ Z, b c*(restricted P g U * restricted P h V) n*K n =
      b c*(∑ n ∈ Z, (restricted P g U * restricted P h V) n*K n) := by
    simp only [mul_sum,mul_assoc]
  change ((f q*(∑ n ∈ Z, b c*(restricted P g U * restricted P h V) n*K n) : ℝ) : ℂ) = _
  rw [he,sum_restricted P U V Z g h hZ hUV K]
  simp only [rect,K,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end
section
def PairBound (x K : ℝ) : Prop :=
  ∀ (Q M : Finset ℕ) (a t u v : ℕ) (f b : ℕ → ℝ) (g h : ArithmeticFunction ℝ),
    Sizes x Q M (Ioc a t) (Ioc u v) → (M.card:ℝ) ≤ x^(1/20:ℝ) →
    t ≤ ⌊2*x⌋₊ → v ≤ ⌊2*x⌋₊ → (∀ q ∈ Q, |f q| ≤ 1) →
    (∀ c ∈ M, |b c| ≤ 3^12*(log x)^36) → Free g → Free h →
    let R := roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x))
    ‖total Q M (Ioc a t) (Ioc u v) f b g h R R‖ ≤ K
section
theorem eventually_pair (hEst : H1ReturnData) (A : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, PairBound x (K*x/(log x)^A) :=
  (two_free (hEst := hEst)) A 36 (B := 3^12) (by positivity)
end
theorem pair_cell {x Y h K κ : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    (hxy : x ≤ Y) (hY : Y ≤ 2*x) (hh : 0 < h) (ht : 2 ≤ x^(1/2000000:ℝ))
    (hp : PairBound x K) (Q : Finset ℕ) (f : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ x^(8/13:ℝ) ∧ Odd q) (hf : ∀ q ∈ Q, |f q| ≤ 1)
    {j : Fin 6} {k : Slots j → ℕ} (hc : complete x Y (1/3) κ h k)
    {u : Slots j → ℕ} (hu : u ∈ domain x h k)
    (hw : hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j (List.ofFn u) ≠ 0)
    (hn : ¬∃ i : Slots j, Middle x (u i)) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let y := ⌊(2*x)^(1/6:ℝ)⌋₊
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    ∃ (labels : List Bool) (M Z : Finset ℕ),
      labels.length = 2*(j.val+1) ∧
      (let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k)
       let α := hardHBBoxAxis fs labels true
       let β := hardHBBoxAxis fs labels false
       (∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ M ∧ n ∈ Z)) ∧
       |∑ q ∈ Q, f q * bilinearDiscrepancy M Z α β (-2) q| ≤ K) := by
  intro P y S
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hD : (domain x h k).Nonempty := ⟨u,hu⟩
  have hFull := full_of_complete hc
  obtain ⟨a,b,hab,ha,hb⟩ := find_pair hx₁ hxy hc hu hn
  let tag := outside ({a,b}:Finset (Slots j))
  let labels := List.ofFn tag
  let T := axisProducts (domain x h k) tag true
  let M := T.filter fun m => m.Coprime P
  let Z := axisProducts (domain x h k) tag false
  let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k)
  let α := hardHBBoxAxis fs labels true
  let β := hardHBBoxAxis fs labels false
  have hcross (m : ℕ) (hm : m ∈ T) (n : ℕ) (hz : n ∈ Z) : m*n ∈ S :=
    hFull.cross tag hm hz
  have hpos {m n : ℕ} (hm : m ∈ T) (hz : n ∈ Z) :
      m*n ∈ Ioc 0 ⌊2*x⌋₊ := by
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp (hcross m hm n hz)
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt h₀,h₁.trans (Nat.floor_mono hY)⟩
  have hZ : ∀ n ∈ Z, 0 < n := by
    intro n hz
    have ht₀ := (mem_Ioc.mp (hpos (component_mem hu tag true) hz)).1
    exact Nat.pos_of_ne_zero fun he => by simp [he] at ht₀
  have hM₀ (m : ℕ) (hm : m ∈ M) : 0 < m ∧ (m:ℝ) ≤ 2*x := by
    have ht₀ := mem_Ioc.mp (hpos (mem_filter.mp hm).1 (component_mem hu tag false))
    have hm₀ : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he] at ht₀
    have h₁ := Nat.le_of_dvd ht₀.1 (dvd_mul_right m _)
    exact ⟨hm₀,(Nat.cast_le.mpr (h₁.trans ht₀.2)).trans (Nat.floor_le (by positivity))⟩
  have hCard : (M.card:ℝ) ≤ x^(1/20:ℝ) := by
    have hs : M ⊆ Icc 1 ⌊x^(1/20:ℝ)⌋₊ := fun m hm => mem_Icc.mpr
      ⟨(hM₀ _ hm).1,Nat.le_floor (small_remainder hx₁ ht hxy hY hFull hu hn hab ha hb
        (mem_filter.mp hm).1)⟩
    have he := card_le_card hs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at he
    exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))
  have hα (m : ℕ) (hm : m ∈ M) : |α m| ≤ 3^12*(log x)^36 := by
    have hA := hardHBBoxAxis_norm_le hx hl y j (boxes x h k) labels true
      (hM₀ m hm).1 (hM₀ m hm).2 (mem_filter.mp hm).2
    have hlog : 1+log (2*x) ≤ 3*log x := by
      rw [log_mul (by norm_num) hx₀.ne']
      linarith only [hl,log_le_log (by norm_num : (0:ℝ) < 2) hx]
    have ht₀ := log_nonneg (show 1 ≤ 2*x by linarith only [hx])
    rw [← Real.norm_eq_abs]
    refine hA.trans ?_
    calc
      _ ≤ (3*log x*(log x)^2)^12 := by gcongr
      _ = _ := by ring
  refine ⟨labels,M,Z,List.length_ofFn,?_,?_⟩
  · intro m n hmn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hmn
    obtain ⟨hm,hcop⟩ := axis_nonzero hD y P tag true h₁
    obtain ⟨hz,_⟩ := axis_nonzero hD y P tag false h₂
    exact iff_of_true (hcross m hm n hz) ⟨mem_filter.mpr ⟨hm,hcop⟩,hz⟩
  change |∑ q ∈ Q, f q*bilinearDiscrepancy M Z α β (-2) q| ≤ K
  obtain ⟨A,B,hA,hB⟩ := axis_interval hh hD a
  obtain ⟨C,D,hC,hD'⟩ := axis_interval hh hD b
  have hAB (i : ℕ) (hi : i ∈ Ioc A B) (l : ℕ) (hl : l ∈ Ioc C D) : i*l ∈ Z :=
    inside_two hab hD (hA.symm ▸ hi) (hC.symm ▸ hl)
  have hsize : Sizes x Q M (Ioc A B) (Ioc C D) :=
    ⟨hQ,fun m hm i hi l hl => hpos (mem_filter.mp hm).1 (hAB i hi l hl)⟩
  have hb' : β = restricted P (orderedAt y j a) (Ioc A B) *
      restricted P (orderedAt y j b) (Ioc C D) := by
    rw [← hA,← hC]; exact pair_axis x h k y P hab
  rw [hb',← Real.norm_eq_abs,← Complex.norm_real,total_eq P Q M _ _ Z f α _ _ hZ hAB]
  exact hp Q M A B C D f α (orderedAt y j a) (orderedAt y j b) hsize hCard hB hD' hf hα
    (ordered_free y (Free.large_slot hx hw ha)) (ordered_free y (Free.large_slot hx hw hb))
end
end H1Tail.TypeIII.FreePair
end
end
/- H1UnmarkedFree -/
section
noncomputable section
open Filter Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.Unmarked
section
private theorem natLog_mono (e : ℕ) :
    Monotone (fun k : ℕ => Real.log ((e*k : ℕ) : ℝ)) := by
  intro k l hkl
  by_cases hk : e*k = 0
  · simp only [hk,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left e hkl))
theorem axis_complete {x Y a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (r q u m e : ℕ) (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u))
    (β : ℂ) :
    ‖∑ k ∈ hardHBTypeIAxisDomain x Y a r m e,
        β*(hardHBPrimeDiscrepancy (q*u) ((m*e)*k) : ℂ)‖ ≤ 2*‖β‖ ∧
    ‖∑ k ∈ hardHBTypeIAxisDomain x Y a r m e,
        (hardHBPrimeDiscrepancy (q*u) ((m*e)*k) : ℂ) *
          (Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤
      4*Real.log ((e*⌊2*x⌋₊ : ℕ) : ℝ) := by
  obtain ⟨A,B,hB,hBox⟩ := hardHBTypeIAxisDomain_isInterval ha r m e
  rw [hBox]
  constructor
  · rw [← mul_sum,norm_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A B)
      (norm_nonneg β)
  · exact (hardHBTypeIPrimeDefect_log_interval_le hw hOdd m e A B).trans
      (mul_le_mul_of_nonneg_left (natLog_mono e hB) (by norm_num))
theorem truncated_axis {x Y a : ℝ} (hx : 1 ≤ x) (hY : Y ≤ 2*x)
    (ha : 0 ≤ a) (r q u P D : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0)
    (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u)) :
    let T := hardHBTypeIAxisDomain x Y a r m 1
    ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤
      2*(D : ℝ) ∧
    ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
      ((hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)*(Real.log (d : ℝ) : ℂ))‖ ≤
      4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)*(D : ℝ) := by
  let V := P.divisors.filter (fun e => e ≤ D)
  have hV : V.card ≤ D := by
    have hSub : V ⊆ Icc 1 D := fun e he => mem_Icc.mpr
      ⟨Nat.succ_le_iff.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp he).1).1
        (Nat.pos_of_ne_zero hP)),(mem_filter.mp he).2⟩
    exact (card_le_card hSub).trans_eq (by simp [Nat.card_Icc] <;> omega)
  have hμ (e : ℕ) : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or e with he | he | he <;> simp [he]
  dsimp only
  constructor
  · rw [hardHBTypeI_truncatedAxis_expand hY r P D hm hP]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ V, (2 : ℝ) := by
        apply sum_le_sum
        intro e he
        obtain ⟨A,B,_,hBox⟩ := hardHBTypeIAxisDomain_isInterval ha r m e
        rw [norm_mul,hBox]
        have he' : ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy (q*u) (m*(e*k)) : ℂ)‖ ≤ 2 := by
          simpa only [mul_assoc] using hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A B
        simpa only [one_mul] using mul_le_mul (hμ e) he' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        calc
          _ ≤ (D : ℝ)*2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by norm_num)
          _ = _ := mul_comm _ _
  · rw [hardHBTypeI_truncatedAxis_expand hY r P D hm hP]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ V, 4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
        apply sum_le_sum
        intro e he
        have heD : e ≤ D := (mem_filter.mp he).2
        have hlog : Real.log ((e*⌊2*x⌋₊ : ℕ) : ℝ) ≤ Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
          simpa only [Nat.mul_comm ⌊2*x⌋₊] using natLog_mono ⌊2*x⌋₊ heD
        have hb := (axis_complete (Y := Y) hx ha r q u m e hw hOdd (1 : ℂ)).2
        have he' : ‖∑ k ∈ hardHBTypeIAxisDomain x Y a r m e,
          (hardHBPrimeDiscrepancy (q*u) (m*(e*k)) : ℂ)*(Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤
            4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
          simp only [mul_assoc] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hμ e) he' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = (V.card : ℝ)*(4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm (4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV)
          (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
open ArithmeticFunction
open scoped ArithmeticFunction.zeta
theorem free_axis {x Y a η : ℝ} (hx : 2 ≤ x)
    (hY : Y ≤ 2*x) (ha : 0 ≤ a) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (r q u P : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0)
    (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u))
    (y : ℕ) (j : Fin 6) {i : ℕ} (hi : i < 2*(j.val+1)) (hfree : j.val+1 ≤ i) :
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    let D := ⌊x^η⌋₊
    ‖∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1,
      (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
        (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤
      12*x^η*(1+Real.log x) := by
  classical
  dsimp only
  let D := ⌊x^η⌋₊
  let T := hardHBTypeIAxisDomain x Y a r m 1
  let fs := hardHBOrderedFunctions y j
  have hi' : i < fs.length := by simpa only [fs, hardHBOrderedFunctions_length] using hi
  let L := fs[i]'hi'
  change ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
      (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤ _
  have hx₁ := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hlog := Real.log_nonneg hx₁
  have hD₀ : (D : ℝ) ≤ x^η := Nat.floor_le (Real.rpow_nonneg hx₀.le _)
  have hD₁ : (D : ℝ) ≤ x := hD₀.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ hη₁)
  have hDpos : 0 < D := Nat.succ_le_iff.mp (Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hx₁ hη₀))
  have hNpos : 0 < ⌊2*x⌋₊ := Nat.succ_le_iff.mp (Nat.le_floor (by
    norm_num only [Nat.cast_one]; linarith))
  have hprod : ((D*⌊2*x⌋₊ : ℕ) : ℝ) ≤ 2*x^2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hD₁ (Nat.floor_le (by positivity : 0 ≤ 2*x))
      (Nat.cast_nonneg _) hx₀.le).trans_eq (by ring)
  have hprodLog : Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) ≤ 3*Real.log x := by
    calc
      _ ≤ Real.log (2*x^2) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hDpos hNpos)) hprod
      _ = Real.log 2 + 2*Real.log x := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx₀.ne'), Real.log_pow] <;> norm_num
      _ ≤ _ := by linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have ht := truncated_axis hx₁ hY ha r q u P D hm hP hw hOdd
  have hSlot : L = (ζ : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log :=
    hardHBTypeI_freeFunction y j hi hfree
  rcases hSlot with hConst | hLog
  · have he :
        (∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
            (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)) =
        ∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
          (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ) := by
      apply sum_congr rfl
      intro d hd
      have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      simp only [hConst, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hdpos.ne',
        Nat.cast_one, Complex.ofReal_one, mul_one]
    rw [he]
    calc
      _ ≤ 2*(D : ℝ) := ht.1
      _ ≤ 2*x^η := mul_le_mul_of_nonneg_left hD₀ (by norm_num)
      _ ≤ _ := by
        have hpow := Real.rpow_nonneg hx₀.le η
        nlinarith only [hpow, mul_nonneg hpow hlog]
  · simp_rw [hLog, ArithmeticFunction.log_apply]
    have he :
        (∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(Real.log (d : ℝ) : ℂ)*
            (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)) =
        ∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
          ((hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)*(Real.log (d : ℝ) : ℂ)) :=
      sum_congr rfl (fun _ _ => by ac_rfl)
    rw [he]
    calc
      _ ≤ 4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)*(D : ℝ) := ht.2
      _ ≤ (4*(3*Real.log x))*x^η :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprodLog (by norm_num)) hD₀
          (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hlog))
      _ = 12*x^η*Real.log x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end
section
private def hardHBTypeIAtomEmbedding :
    (Σ _ : (ℕ × ℕ) × ℕ, ℕ) ↪ HardOriginalAtom where
  toFun v := (v.1.1, (v.1.2,1,1,1), (v.2,1,1))
  inj' := by
    rintro ⟨⟨qr,m⟩,d⟩ ⟨⟨qr',m'⟩,d'⟩ h
    have hqr : qr = qr' := congrArg Prod.fst h
    have hm : m = m' := congrArg (fun z : HardOriginalAtom => z.2.1.1) h
    have hd : d = d' := congrArg (fun z : HardOriginalAtom => z.2.2.1) h
    cases hqr
    cases hm
    cases hd
    rfl
private theorem hardHBTypeIAtomEmbedding_product (v : Σ _ : (ℕ × ℕ) × ℕ, ℕ) :
    hardAssemblyAtomProduct (hardHBTypeIAtomEmbedding v) = v.1.2*v.2 := by
  change v.1.2 * 1 * 1 * 1 * (v.2 * 1 * 1) = v.1.2 * v.2
  simp only [mul_one]
private theorem hardHBTypeI_discrepancy_norm_le (qr : ℕ × ℕ) (n : ℕ) :
    ‖(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ)‖ ≤
      hardBandResidueWeight qr n + hardBandPrincipalWeight qr n := by
  have he : hardHBPrimeDiscrepancy (qr.1*qr.2) n =
      hardBandResidueWeight qr n - hardBandPrincipalWeight qr n := by
    rw [hardHBPrimeDiscrepancy_eq_negTwo]
    rfl
  have hp : 0 ≤ hardBandResidueWeight qr n := by
    unfold hardBandResidueWeight
    split_ifs <;> norm_num
  have hm : 0 ≤ hardBandPrincipalWeight qr n := by
    unfold hardBandPrincipalWeight
    split_ifs <;> positivity
  rw [he, Complex.ofReal_sub]
  simpa only [Complex.norm_of_nonneg hp, Complex.norm_of_nonneg hm] using
    norm_sub_le (hardBandResidueWeight qr n : ℂ) (hardBandPrincipalWeight qr n : ℂ)
section
theorem grouped_rough (hEst : H1ReturnData)
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (Y a₀ : ℝ), Y ≤ 2*x →
      ∀ (r : ℕ) (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
        (c : (ℕ × ℕ) → ℂ) (β f : ℕ → ℂ),
      (∀ m ∈ M, 0 < m) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ d ∈ hardHBTypeIAxisDomain x Y a₀ r m 1,
        ‖c qr*β m*f d‖ ≤ (C₀*(Real.log x)^k)*((m*d).divisors.card : ℝ)^a *
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      ‖∑ qr ∈ W, ∑ m ∈ M, ∑ d ∈ hardHBTypeIAxisDomain x Y a₀ r m 1,
        (c qr*β m*f d*(hardHBPrimeDiscrepancy (qr.1*qr.2) (m*d) : ℂ))*
          ((roughCoprimeWeight P d : ℂ)-(roughTruncatedWeight P D d : ℂ))‖ ≤
      C*x/(Real.log x)^A := by
  classical
  obtain ⟨C,hC,hCore⟩ := (eventually_hardHBTypeI_firstFactor_rough_logSaving (hEst := hEst)) η hη A a b k hC₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hCore,eventually_ge_atTop (1 : ℝ)] with x hCoreX hx
  intro Y a₀ hY r W M c β f hM hW hEnvelope
  dsimp only
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let S := (W ×ˢ M).sigma fun qm => hardHBTypeIAxisDomain x Y a₀ r qm.2 1
  let T := S.map hardHBTypeIAtomEmbedding
  let F (z : HardOriginalAtom) :=
    c z.1 * β z.2.1.1 * f z.2.2.1 *
      (hardHBPrimeDiscrepancy (z.1.1*z.1.2) (hardAssemblyAtomProduct z) : ℂ)
  have hParts {v : Σ _ : (ℕ × ℕ) × ℕ, ℕ} (hv : v ∈ S) :
      v.1.1 ∈ W ∧ v.1.2 ∈ M ∧ v.2 ∈ hardHBTypeIAxisDomain x Y a₀ r v.1.2 1 := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hv
    exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩
  have hT : ∀ z ∈ T, z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ Ioc 0 ⌊2*x⌋₊ := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨hqr,hm,hd⟩ := hParts hv
    have hdpos : 0 < v.2 := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hprod : ((v.1.2*v.2 : ℕ) : ℝ) ≤ Y := by
      simpa only [one_mul] using (mem_filter.mp hd).2.1.2.1
    refine ⟨hqr,?_⟩
    rw [hardHBTypeIAtomEmbedding_product]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (hM _ hm) hdpos, Nat.le_floor (hprod.trans hY)⟩
  have hF : ∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨hqr,hm,hd⟩ := hParts hv
    dsimp only [F]
    rw [hardHBTypeIAtomEmbedding_product,norm_mul]
    have hEnv := hEnvelope v.1.1 hqr v.1.2 hm v.2 hd
    exact mul_le_mul hEnv (hardHBTypeI_discrepancy_norm_le _ _) (norm_nonneg _)
      ((norm_nonneg _).trans hEnv)
  have hs := hCoreX W T F hT hW hF
  simp only [T, sum_map, F, hardHBTypeIAtomEmbedding_product] at hs
  change ‖∑ v ∈ S,
      (c v.1.1 * β v.1.2 * f v.2 *
        (hardHBPrimeDiscrepancy (v.1.1.1 * v.1.1.2) (v.1.2 * v.2) : ℂ)) *
      ((roughCoprimeWeight P v.2 : ℂ) - (roughTruncatedWeight P D v.2 : ℂ))‖ ≤ _ at hs
  rw [show S = (W ×ˢ M).sigma (fun qm => hardHBTypeIAxisDomain x Y a₀ r qm.2 1) from rfl,
    sum_sigma, sum_product] at hs
  exact hs
end
end
section
private theorem hardHBTypeI_rough_mul (P m d : ℕ) :
    roughCoprimeWeight P (m*d) = roughCoprimeWeight P m * roughCoprimeWeight P d := by
  by_cases hm : m.Coprime P
  · by_cases hd : d.Coprime P
    · have h := Nat.coprime_mul_iff_left.mpr ⟨hm,hd⟩
      simp only [roughCoprimeWeight, if_pos h, if_pos hm, if_pos hd, mul_one]
    · have h : ¬(m*d).Coprime P := fun h => hd (Nat.coprime_mul_iff_left.mp h).2
      simp only [roughCoprimeWeight, if_neg h, if_pos hm, if_neg hd, mul_zero]
  · have h : ¬(m*d).Coprime P := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [roughCoprimeWeight, if_neg h, if_neg hm, zero_mul]
private theorem hardHBTypeI_weighted_slot_convolution (fs : List (ArithmeticFunction ℝ))
    (n i : ℕ) (hi : i < fs.length) (K : ℕ → ℕ → ℝ) :
    (∑ l ∈ hardHBOrderedFactors fs.length n,
      hardHBOrderedValue fs l * K (n/l[i]!) l[i]!) =
    ∑ md ∈ n.divisorsAntidiagonal,
      ((fs.take i).prod * (fs.drop (i+1)).prod) md.1 * fs[i] md.2 * K md.1 md.2 := by
  let pre := fs.take i
  let post := fs.drop (i+1)
  let L := fs[i]
  let marked := pre ++ markedLongFactor n L K :: post
  have hfs : pre ++ L :: post = fs := by
    dsimp only [pre, L, post]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : marked.length = fs.length := calc
    _ = (pre ++ L :: post).length := by simp [marked]
    _ = _ := congrArg List.length hfs
  calc
    _ = marked.prod n := by
      rw [hardHBOrderedConvolution_apply, hlen]
      apply sum_congr rfl
      intro l hl
      have hsame := (mem_hardHBOrderedFactors_iff.mp hl).2.1
      have hil : i < l.length := hsame.symm ▸ hi
      have hs : l.take i ++ l[i] :: l.drop (i+1) = l := by
        rw [← List.drop_eq_getElem_cons hil, List.take_append_drop]
      have ht : pre.length = (l.take i).length := by
        simp [pre, List.length_take, hsame]
      have hv := markedLongFactor_ordered_value n l[i] pre post (l.take i)
        (l.drop (i+1)) L K ht
      simpa only [hardHBOrderedValue, hfs, hs, getElem!_pos l i hil, marked] using hv.symm
    _ = _ := markedLongFactor_convolution n pre post L K
theorem ordered_slot_eq_grouped {x Y a : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (j : Fin 6) (i : ℕ) (hi : i < 2*(j.val+1)) (r q u : ℕ) :
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter
        (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a),
        hardHBOrderedCoeff y j l * roughCoprimeWeight P n *
          (if hardHBSiftedMarkGate n r then hardHBPrimeDiscrepancy (q*u) n else 0)) =
    ∑ m ∈ Icc 1 ⌊(2*x)^a⌋₊,
      (hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m) *
      ∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1,
        roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d) := by
  dsimp only
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions y j
  have hif : i < fs.length := by simpa only [fs, hardHBOrderedFunctions_length] using hi
  let L := fs[i]
  let short := (fs.take i).prod * (fs.drop (i+1)).prod
  let N := ⌊2*x⌋₊
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let U := Icc 1 N
  let M := Icc 1 ⌊(2*x)^a⌋₊
  let gate (m d : ℕ) := originalTypeIIIHardShell x Y (m*d) r ∧ (m : ℝ) < ((m*d : ℕ) : ℝ)^a
  let K (m d : ℕ) := if gate m d then
    hardHBOrderedSign j * roughCoprimeWeight P (m*d) * hardHBPrimeDiscrepancy (q*u) (m*d) else 0
  have hx₀ := zero_le_one.trans hx
  have hY₀ := hx₀.trans hxy
  have hS : S ⊆ U := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1),
      (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)⟩
  have hReal (m d : ℕ) : gate m d ↔
      m*d ∈ S ∧ hardHBSiftedMarkGate (m*d) r ∧ (m : ℝ) < ((m*d : ℕ) : ℝ)^a := by
    simp only [gate, S, ← hardHBSiftedMarkGate_eq_hardShell hx₀ hY₀, and_assoc]
  have hM : M ⊆ U := by
    intro m hm
    have hr : (2*x)^a ≤ 2*x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*x) ha₁
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (Nat.floor_mono hr)⟩
  have hv (m d : ℕ) : d ∈ hardHBTypeIAxisDomain x Y a r m 1 ↔ d ∈ U ∧ gate m d := by
    simp only [hardHBTypeIAxisDomain, mem_filter, one_mul, U, N, gate]
  change (∑ n ∈ S, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter _, _) =
    ∑ m ∈ M, (hardHBOrderedSign j * short m * roughCoprimeWeight P m) *
      ∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1,
        roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d)
  calc
    _ = ∑ n ∈ S, ∑ l ∈ hardHBOrderedOrderSupport n j,
          hardHBOrderedValue fs l * K (n/l[i]!) l[i]! := by
      apply sum_congr rfl
      intro n hn
      rw [sum_filter]
      apply sum_congr rfl
      intro l hl
      have hil : i ∈ range l.length := mem_range.mpr
        (by simpa only [(mem_hardHBOrderedFactors_iff.mp hl).2.1] using hi)
      have hd : 0 < l[i]! := hardHBOrderedFactor_pos hl hil
      have hp : hardHBTypeIShortProduct l i * l[i]! = n := hardHBTypeIShortProduct_mul hl hil
      have hm : n/l[i]! = hardHBTypeIShortProduct l i := by
        rw [← hp, Nat.mul_div_cancel _ hd]
      rw [hm]
      simp only [K, hReal, hp, hn, true_and, hardHBOrderedCoeff, fs]
      by_cases h1 : (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a <;>
        by_cases h2 : hardHBSiftedMarkGate n r <;>
        simp only [h1, h2, true_and, false_and, and_true, and_false, if_true, if_false,
          mul_zero, y, P] <;> ring
    _ = ∑ n ∈ U, ∑ l ∈ hardHBOrderedOrderSupport n j,
          hardHBOrderedValue fs l * K (n/l[i]!) l[i]! := by
      apply sum_subset hS
      intro n _ hn
      apply sum_eq_zero
      intro l hl
      have hil : i ∈ range l.length := mem_range.mpr
        (by simpa only [(mem_hardHBOrderedFactors_iff.mp hl).2.1] using hi)
      have hd : 0 < l[i]! := hardHBOrderedFactor_pos hl hil
      have hp : hardHBTypeIShortProduct l i * l[i]! = n := hardHBTypeIShortProduct_mul hl hil
      have hm : n/l[i]! = hardHBTypeIShortProduct l i := by
        rw [← hp, Nat.mul_div_cancel _ hd]
      simp only [hm, K, hReal, hp, hn, false_and, if_false, mul_zero]
    _ = ∑ n ∈ U, ∑ md ∈ n.divisorsAntidiagonal,
          short md.1 * L md.2 * K md.1 md.2 := by
      apply sum_congr rfl
      intro n _
      have hSupport : hardHBOrderedOrderSupport n j = hardHBOrderedFactors fs.length n := by
        simp only [hardHBOrderedOrderSupport, fs, hardHBOrderedFunctions_length]
      rw [hSupport]
      exact hardHBTypeI_weighted_slot_convolution fs n i hif K
    _ = ∑ m ∈ U, ∑ d ∈ U.filter (fun d => m*d ≤ N), short m * L d * K m d :=
      sum_divisor_pairs_eq_sum_short_long N (fun m d => short m * L d * K m d)
    _ = ∑ m ∈ U, (hardHBOrderedSign j * short m * roughCoprimeWeight P m) *
          ∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1,
            roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d) := by
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      have hSub : hardHBTypeIAxisDomain x Y a r m 1 ⊆ U.filter (fun d => m*d ≤ N) := by
        intro d hd
        obtain ⟨hdU, hg⟩ := (hv m d).mp hd
        exact mem_filter.mpr ⟨hdU, (mem_Icc.mp (hS ((hReal m d).mp hg).1)).2⟩
      calc
        _ = ∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1, short m * L d * K m d := by
          symm
          apply sum_subset hSub
          intro d hd hn
          have hg : ¬gate m d := fun hg => hn ((hv m d).mpr ⟨(mem_filter.mp hd).1,hg⟩)
          simp only [K, hg, if_false, mul_zero]
        _ = _ := by
          apply sum_congr rfl
          intro d hd
          simp only [K, if_pos ((hv m d).mp hd).2, hardHBTypeI_rough_mul]
          ring
    _ = _ := by
      symm
      apply sum_subset hM
      intro m hm hn
      have he : hardHBTypeIAxisDomain x Y a r m 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hg : gate m d := ((hv m d).mp hd).2
        have hProd : ((m*d : ℕ) : ℝ) ≤ 2*x := hg.1.2.1.trans hY
        have hPow := Real.rpow_le_rpow (Nat.cast_nonneg (m*d)) hProd ha
        exact hn (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
          Nat.le_floor (hg.2.trans_le hPow).le⟩)
      rw [he, sum_empty, mul_zero]
def groupedSlot (x Y a : ℝ) (j : Fin 6) (i : ℕ)
    (hi : i < 2*(j.val+1)) (r q u : ℕ) : ℝ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
  let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
  ∑ m ∈ Icc 1 ⌊(2*x)^a⌋₊,
    (hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
      roughCoprimeWeight P m) *
    ∑ d ∈ hardHBTypeIAxisDomain x Y a r m 1,
      roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d)
end
section
def gate (r n _q : ℕ) : Prop := hardHBSiftedMarkGate n r
def cut (x Y : ℝ) (K : ℕ → ℂ) (select : ℕ → Fin 6 → List ℕ → Prop) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊, ∑ j : Fin 6,
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
      ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ) * K n
theorem priority_sum
    {x Y a κ : ℝ} (hx : 32 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 0 ≤ a) (ha' : a ≤ 2/5) (r : ℕ) (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) :
    cut x Y (hardHBPrimeKernel W c (gate r)) (fun n _ l =>
      ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty ∧
        hardHBTypeIDominant (hardHBTriageCuts x a κ n) l) =
      ∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach,
        ∑ qr ∈ W, c qr *
          (groupedSlot x Y a j i.1 (mem_Ico.mp i.2).2 r qr.1 qr.2 : ℂ) := by
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let I (j : Fin 6) := Ico (j.val+1) (2*(j.val+1))
  let T (n : ℕ) (j : Fin 6) (i : ℕ) :=
    (hardHBOrderedOrderSupport n j).filter
      (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a)
  let U (n : ℕ) (j : Fin 6) (l : List ℕ) :=
    hardHBOrderedCoeff y j l * roughCoprimeWeight P n
  let K (n : ℕ) := hardHBPrimeKernel W c (gate r) n
  let D (n : ℕ) (qr : ℕ × ℕ) :=
    if gate r n qr.1 then hardHBPrimeDiscrepancy (qr.1*qr.2) n else 0
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ha₁ : a ≤ 1 := by linarith
  have hslot (j : Fin 6) (i : ℕ) (hi : i < 2*(j.val+1)) (qr : ℕ × ℕ) :
      (∑ n ∈ S, ∑ l ∈ T n j i, U n j l * D n qr) =
        groupedSlot x Y a j i hi r qr.1 qr.2 :=
    ordered_slot_eq_grouped hx₁ hxy hY ha ha₁ j i hi r qr.1 qr.2
  have hExpand (n : ℕ) (j : Fin 6) (i : ℕ) :
      (∑ l ∈ T n j i, (U n j l : ℂ) * K n) =
        ∑ qr ∈ W, c qr * ((∑ l ∈ T n j i, U n j l * D n qr) : ℂ) := by
    calc
      _ = ∑ l ∈ T n j i, ∑ qr ∈ W, c qr * ((U n j l * D n qr : ℝ) : ℂ) := by
        apply sum_congr rfl
        intro l _
        simp only [K, hardHBPrimeKernel, mul_sum, Complex.ofReal_mul]
        apply sum_congr rfl
        intro qr _
        by_cases h : gate r n qr.1
        · simp only [D, if_pos h]
          ac_rfl
        · simp only [D, if_neg h, Complex.ofReal_zero, mul_zero]
      _ = _ := by rw [sum_comm]; simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  calc
    _ = ∑ n ∈ S, ∑ j : Fin 6, ∑ i ∈ I j, ∑ l ∈ T n j i, (U n j l : ℂ)*K n := by
      unfold cut
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro j _
      have hxn : x < (n : ℝ) :=
        ((hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hxy)).mp hn).1
      have h := hardHBTypeI_ordered_slot_sum (κ := κ) j hx hxn ha'
        (fun _ => (roughCoprimeWeight P n : ℂ)*K n)
      simpa only [y, I, T, U, K, Complex.ofReal_mul, mul_assoc] using h
    _ = ∑ j : Fin 6, ∑ i ∈ I j, ∑ n ∈ S, ∑ l ∈ T n j i, (U n j l : ℂ)*K n := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_attach (I j)]
      apply sum_congr rfl
      intro i _
      simp_rw [hExpand]
      rw [sum_comm]
      apply sum_congr rfl
      intro qr _
      rw [← mul_sum]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [hslot j i.1 (mem_Ico.mp i.2).2 qr]
end
section
theorem group_saving {K : ℝ} (hK : 0 < K) (A B : ℕ) :
    ∃ C > 0, ∀ {x a θ : ℝ}, 1 ≤ x → a+θ ≤ 24/25 →
      ∀ (S : Finset (ℕ × ℕ)) (M : Finset ℕ) (w : (ℕ × ℕ) → ℂ)
        (c : ℕ → ℂ) (L : (ℕ × ℕ) → ℕ → ℂ),
        (S.card : ℝ) ≤ K*x^θ → (M.card : ℝ) ≤ K*x^a →
        (∀ qr ∈ S, ‖w qr‖ ≤ K*x^(1/100 : ℝ)) →
        (∀ m ∈ M, ‖c m‖ ≤ K*x^(1/100 : ℝ)) →
        (∀ qr ∈ S, ∀ m ∈ M, ‖L qr m‖ ≤ K*x^(1/100 : ℝ)*(1+Real.log x)^B) →
        ‖∑ qr ∈ S, ∑ m ∈ M, w qr*c m*L qr m‖ ≤ C*x/(1+Real.log x)^A := by
  obtain ⟨H, hH, hPow⟩ := powerSaving_absorbs_logLoss (σ := 1/100) (by norm_num) A B
  refine ⟨K^5*H, mul_pos (pow_pos hK _) hH, ?_⟩
  intro x a θ hx hBudget S M w c L hS hM hw hc hL
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let D := x^(1/100 : ℝ)
  let J := (1+Real.log x)^B
  have hD : 0 ≤ D := Real.rpow_nonneg hx₀.le _
  have hJ : 0 ≤ J := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  have hbase (qr : ℕ × ℕ) (hqr : qr ∈ S) (m : ℕ) (hm : m ∈ M) :
      ‖w qr*c m*L qr m‖ ≤ (K*D)*(K*D)*(K*D*J) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hw qr hqr) (hc m hm) (norm_nonneg _) (by positivity))
      (hL qr hqr m hm) (norm_nonneg _) (by positivity)
  have hcount : (S.card : ℝ)*(M.card : ℝ) ≤ (K*x^θ)*(K*x^a) :=
    mul_le_mul hS hM (Nat.cast_nonneg _) (by positivity)
  have hexp : θ+a+3/100 ≤ 1-1/100 := by linarith only [hBudget]
  have hterms : (K*x^θ)*(K*x^a)*((K*D)*(K*D)*(K*D*J)) =
      K^5*(x^(θ+a+3/100)*J) := by
    have hDpow : D*D*D = x^(3/100 : ℝ) := by
      dsimp only [D]
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      congr 1
      norm_num
    calc
      _ = K^5*(x^θ*x^a*(D*D*D)*J) := by ring
      _ = _ := by rw [hDpow, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
  calc
    _ ≤ ∑ qr ∈ S, ∑ m ∈ M, ‖w qr*c m*L qr m‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _qr ∈ S, ∑ _m ∈ M, (K*D)*(K*D)*(K*D*J) :=
      sum_le_sum fun qr hqr => sum_le_sum fun m hm => hbase qr hqr m hm
    _ = (S.card : ℝ)*(M.card : ℝ)*((K*D)*(K*D)*(K*D*J)) := by
      simp only [sum_const, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    _ ≤ (K*x^θ)*(K*x^a)*((K*D)*(K*D)*(K*D*J)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = K^5*(x^(θ+a+3/100)*J) := hterms
    _ ≤ K^5*(x^(1-1/100)*J) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hexp) hJ) (pow_nonneg hK.le _)
    _ ≤ K^5*(H*x/(1+Real.log x)^A) := mul_le_mul_of_nonneg_left (hPow hx) (pow_nonneg hK.le _)
    _ = _ := by ring
private theorem typeI_tau_pow_subpower (b : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ}, 0 < n → (n : ℝ) ≤ K*x →
      (n.divisors.card : ℝ)^b ≤ C*x^(1/100 : ℝ) := by
  by_cases hb : b = 0
  · subst b
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx n hn hnx
    simpa only [pow_zero,one_mul] using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/100)
  · obtain ⟨C,hC,h⟩ := fouvryTau_log_rpow_of_cap 2 0
      (A := (b : ℝ)) (ε := 1/100) (K := K) (d := 1)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)) (by norm_num) hK zero_le_one
    refine ⟨C,hC,?_⟩
    intro x hx n hn hnx
    have hnx' : (n : ℝ) ≤ K*x^(1 : ℝ) := by simpa only [Real.rpow_one] using hnx
    simpa only [fouvryTau_two,Real.rpow_natCast,pow_zero,mul_one] using h hx hn hnx'
private theorem typeI_shortEnvelope_of_log {x : ℝ} (hx : 2 ≤ x)
    (hlog : 1 ≤ Real.log x) (P : ℕ) (j : Fin 6)
    {i : ℕ} (hi : i < 2*(j.val+1)) {m : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ 2*x) :
    let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
    ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤
      (20*3^11 : ℝ)*(Real.log x)^11*(m.divisors.card : ℝ)^11 := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hL : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [hlog,hlog2]
  have hL₀ : 0 ≤ 1+Real.log (2*x) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  refine (hardHBTypeI_shortCoefficient_norm_le hx₁ P j hi hm hmx).trans ?_
  calc
    _ ≤ 20*((3*Real.log x)*(m.divisors.card : ℝ))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) _) (by norm_num)
    _ = _ := by rw [mul_pow, mul_pow]; ring
private theorem typeI_shortEnvelope_subpower :
    ∃ C > 0, ∀ {x : ℝ}, 2 ≤ x → ∀ (P : ℕ) (j : Fin 6)
      (i : ℕ) (hi : i < 2*(j.val+1)), ∀ {m : ℕ}, 0 < m → (m : ℝ) ≤ 2*x →
      let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
      ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤ C*x^(1/100 : ℝ) := by
  obtain ⟨C,hC,h⟩ := fouvryTau_log_rpow_of_cap 2 11 (A := ((11 : ℕ) : ℝ)) (ε := 1/100)
    (K := 2) (d := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one
  refine ⟨20*2^11*C,by positivity,?_⟩
  intro x hx P j i hi m hm hmx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hL : 1+Real.log (2*x) ≤ 2*(1+Real.log x) := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [hlog2]
  have hL₀ : 0 ≤ 1+Real.log (2*x) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hmx' : (m : ℝ) ≤ 2*x^(1 : ℝ) := by simpa only [Real.rpow_one] using hmx
  have hb : (m.divisors.card : ℝ)^11*(1+Real.log x)^11 ≤ C*x^(1/100 : ℝ) := by
    simpa only [fouvryTau_two,Real.rpow_natCast] using h hx₁ hm hmx'
  refine (hardHBTypeI_shortCoefficient_norm_le hx₁ P j hi hm hmx).trans ?_
  calc
    _ ≤ 20*((2*(1+Real.log x))*(m.divisors.card : ℝ))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) _) (by norm_num)
    _ = (20*2^11)*((m.divisors.card : ℝ)^11*(1+Real.log x)^11) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ (20*2^11)*(C*x^(1/100 : ℝ)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring
private theorem typeI_sum_slots_norm_le {f : (j : Fin 6) →
    (Ico (j.val+1) (2*(j.val+1)) : Finset ℕ) → ℂ} {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ j i, ‖f j i‖ ≤ U) :
    ‖∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, f j i‖ ≤ 36*U := by
  have hcard (j : Fin 6) :
      ((Ico (j.val+1) (2*(j.val+1))).attach.card : ℝ) ≤ 6 := by
    rw [Finset.card_attach,Nat.card_Ico]
    exact_mod_cast (show 2*(j.val+1)-(j.val+1) ≤ 6 by have hj := j.isLt; omega)
  calc
    _ ≤ ∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, ‖f j i‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j : Fin 6, ∑ _i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, U :=
      sum_le_sum fun j _ => sum_le_sum fun i _ => hf j i
    _ ≤ ∑ _j : Fin 6, 6*U := by
      apply sum_le_sum
      intro j _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard j) hU
    _ = _ := by simp [nsmul_eq_mul]; ring
end
section
section
theorem priority_bound (hEst : H1ReturnData)
    (A b : ℕ) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (Y a κ θ : ℝ) (r : ℕ) (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
        x ≤ Y → Y ≤ 2*x → 0 ≤ a → a ≤ 2/5 → a+θ ≤ 24/25 →
        (W.card : ℝ) ≤ K₀*x^θ →
        (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ Nat.Coprime 2 (qr.1*qr.2) ∧
          ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
          ‖c qr‖ ≤ K₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
        ‖cut x Y (hardHBPrimeKernel W c (gate r)) (fun n _ l =>
          ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty ∧
            hardHBTypeIDominant (hardHBTriageCuts x a κ n) l)‖ ≤ C*x/(Real.log x)^A := by
  let η : ℝ := 1/100
  let C₀ := K₀*(20*3^12)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨CE,hCE,herror⟩ :=
    (grouped_rough (hEst := hEst)) η (by norm_num [η]) A 11 b 12 hC₀
  obtain ⟨Cw,hCw,hwPow⟩ := typeI_tau_pow_subpower b (K := 4) (by norm_num)
  obtain ⟨Cm,hCm,hmPow⟩ := typeI_shortEnvelope_subpower
  let K := K₀+2+K₀*Cw+Cm+12
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨CT,hCT,htruncated⟩ := group_saving hK A 1
  refine ⟨36*(CT+CE),by positivity,?_⟩
  filter_upwards [herror,eventually_ge_atTop (32 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hE hx hlog
  intro Y a κ θ r W c hxy hY ha ha' hBudget hCount hData
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let M := Icc 1 ⌊(2*x)^a⌋₊
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  have hx₂ : 2 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hx' : 1 < x := by linarith
  have hP : P ≠ 0 := by
    apply ne_of_gt
    unfold P roughSiftingPrimeProduct
    exact prod_pos fun p hp => (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
  have hMval (m : ℕ) (hm : m ∈ M) : 0 < m ∧ (m : ℝ) ≤ 2*x := by
    have hpow : (2*x)^a ≤ 2*x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*x by linarith) (show a ≤ 1 by linarith)
    have hFloor := Nat.floor_le (Real.rpow_nonneg (show 0 ≤ 2*x by positivity) a)
    exact ⟨(mem_Icc.mp hm).1,((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hFloor).trans hpow⟩
  have hMc : (M.card : ℝ) ≤ K*x^a := by
    have h2a : (2 : ℝ)^a ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show a ≤ 1 by linarith)
    calc
      _ = (⌊(2*x)^a⌋₊ : ℝ) := by simp [M,Nat.card_Icc]
      _ ≤ (2*x)^a := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ)^a*x^a := Real.mul_rpow (by norm_num) hx₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2a.trans (by
        dsimp [K]
        linarith only [hK₀, hCm, mul_nonneg hK₀.le hCw.le])) (by positivity)
  have hw (qr : ℕ × ℕ) (hq : qr ∈ W) : ‖c qr‖ ≤ K*x^η := by
    obtain ⟨hp,ho,hcap,hc⟩ := hData qr hq
    have hK' : K₀*Cw ≤ K := by dsimp [K]; linarith
    calc
      _ ≤ K₀*((qr.1*qr.2).divisors.card : ℝ)^b := hc
      _ ≤ K₀*(Cw*x^η) := mul_le_mul_of_nonneg_left (hwPow hx₁ hp hcap) hK₀.le
      _ = (K₀*Cw)*x^η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (by positivity)
  have hWc : (W.card : ℝ) ≤ K*x^θ := by
    have hK' : K₀ ≤ K := by dsimp [K]; linarith [mul_nonneg hK₀.le hCw.le]
    exact hCount.trans (mul_le_mul_of_nonneg_right hK' (by positivity))
  have hWmod (qr : ℕ × ℕ) (hq : qr ∈ W) :
      0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x :=
    ⟨(hData qr hq).1,(hData qr hq).2.2.1⟩
  rw [priority_sum hx hxy hY ha ha']
  have hSlot (j : Fin 6) (i : (Ico (j.val+1) (2*(j.val+1)) : Finset ℕ)) :
      ‖∑ qr ∈ W, c qr * (groupedSlot x Y a j i.1 (mem_Ico.mp i.2).2 r qr.1 qr.2 : ℂ)‖ ≤
        (CT+CE)*x/(Real.log x)^A := by
    have hi := (mem_Ico.mp i.2).2
    have hfree := (mem_Ico.mp i.2).1
    let fs := hardHBOrderedFunctions y j
    let L := fs[i.1]'(by simpa only [fs,hardHBOrderedFunctions_length] using hi)
    let β (m : ℕ) : ℂ := (hardHBOrderedSign j * ((fs.take i.1).prod *
      (fs.drop (i.1+1)).prod) m * roughCoprimeWeight P m : ℝ)
    let f (n : ℕ) : ℂ := (L n : ℝ)
    let V (qr : ℕ × ℕ) (m : ℕ) := hardHBTypeIAxisDomain x Y a r m 1
    let R (qr : ℕ × ℕ) (n : ℕ) : ℂ := (hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℝ)
    let T (qr : ℕ × ℕ) (m : ℕ) :=
      ∑ n ∈ V qr m, (roughTruncatedWeight P D n : ℂ)*f n*R qr (m*n)
    let E := ∑ qr ∈ W, ∑ m ∈ M, ∑ n ∈ V qr m, (c qr*β m*f n*R qr (m*n))*
      ((roughCoprimeWeight P n : ℂ)-(roughTruncatedWeight P D n : ℂ))
    have hβ (m : ℕ) (hm : m ∈ M) : ‖β m‖ ≤ K*x^η := by
      have he := hmPow hx₂ P j i.1 hi (hMval m hm).1 (hMval m hm).2
      have hK' : Cm ≤ K := by dsimp [K]; linarith [mul_nonneg hK₀.le hCw.le]
      exact (show ‖β m‖ ≤ Cm*x^η from by
        simpa only [β, fs, y, η, Complex.norm_real] using he).trans
        (mul_le_mul_of_nonneg_right hK' (by positivity))
    have hT (qr : ℕ × ℕ) (hq : qr ∈ W) (m : ℕ) (hm : m ∈ M) :
        ‖T qr m‖ ≤ K*x^η*(1+Real.log x)^1 := by
      have he := free_axis (η := η) hx₂ hY ha
        (by norm_num [η]) (by norm_num [η]) r qr.1 qr.2 P (hMval m hm).1 hP
        (hData qr hq).1 (hData qr hq).2.1 y j hi hfree
      have hK' : (12 : ℝ) ≤ K := by
        dsimp [K]
        linarith [mul_nonneg hK₀.le hCw.le]
      have hb : ‖T qr m‖ ≤ 12*x^η*(1+Real.log x) := he
      exact hb.trans (by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (by positivity)) (by positivity))
    have hTb : ‖∑ qr ∈ W, ∑ m ∈ M, c qr*β m*T qr m‖ ≤ CT*x/(Real.log x)^A :=
      actualSmoothWeighted_unshift_log hx' hCT.le A
        (htruncated hx₁ hBudget W M c β T hWc hMc hw hβ hT)
    have hEnv (qr : ℕ × ℕ) (hq : qr ∈ W) (m : ℕ) (hm : m ∈ M)
        (n : ℕ) (hn : n ∈ V qr m) :
        ‖c qr*β m*f n‖ ≤ (C₀*(Real.log x)^12)*((m*n).divisors.card : ℝ)^11*
          ((qr.1*qr.2).divisors.card : ℝ)^b := by
      have hn' : n ∈ Icc 1 ⌊2*x⌋₊ := (mem_filter.mp hn).1
      have hnp : 0 < n := (mem_Icc.mp hn').1
      have hnx : (n : ℝ) ≤ 2*x :=
        (Nat.cast_le.mpr (mem_Icc.mp hn').2).trans (Nat.floor_le (by positivity))
      have hcard : (m.divisors.card : ℝ) ≤ ((m*n).divisors.card : ℝ) := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd
          (Nat.mul_pos (hMval m hm).1 hnp).ne' (dvd_mul_right m n))
      have hβ' : ‖β m‖ ≤ (20*3^11 : ℝ)*(Real.log x)^11*(m.divisors.card : ℝ)^11 := by
        simpa only [β, fs, y, Complex.norm_real] using
          typeI_shortEnvelope_of_log hx₂ hlog P j hi (hMval m hm).1 (hMval m hm).2
      have hβ'' : ‖β m‖ ≤ (20*3^11 : ℝ)*(Real.log x)^11*((m*n).divisors.card : ℝ)^11 :=
        hβ'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (by positivity))
      have hf : ‖f n‖ ≤ 3*Real.log x := by
        have hSlot : L = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log :=
          hardHBTypeI_freeFunction y j hi hfree
        rcases hSlot with hζ | hLog
        · simp only [f, hζ, ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply_ne hnp.ne', Nat.cast_one, Complex.ofReal_one, norm_one]
          linarith only [hlog]
        · simp only [f, hLog, ArithmeticFunction.log_apply, Complex.norm_of_nonneg (Real.log_natCast_nonneg n)]
          have hlogn := Real.log_le_log (Nat.cast_pos.mpr hnp) hnx
          rw [Real.log_mul (by norm_num) hx₀.ne'] at hlogn
          linarith only [hlogn,hlog,Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx₂]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (K₀*((qr.1*qr.2).divisors.card : ℝ)^b)*
            ((20*3^11 : ℝ)*(Real.log x)^11*((m*n).divisors.card : ℝ)^11)*(3*Real.log x) :=
          mul_le_mul (mul_le_mul (hData qr hq).2.2.2 hβ'' (norm_nonneg _) (by positivity))
            hf (norm_nonneg _) (by positivity)
        _ = _ := by rw [show (12 : ℕ) = 11+1 by decide,pow_add,pow_one]; dsimp [C₀]; ring
    have hEb : ‖E‖ ≤ CE*x/(Real.log x)^A :=
      hE Y a hY r W M c β f (fun m hm => (hMval m hm).1) hWmod hEnv
    have hGrouped : (∑ qr ∈ W, c qr *
        (groupedSlot x Y a j i.1 hi r qr.1 qr.2 : ℂ)) =
        ∑ qr ∈ W, ∑ m ∈ M, c qr*β m*
          ∑ n ∈ V qr m, (roughCoprimeWeight P n : ℂ)*f n*R qr (m*n) := by
      apply sum_congr rfl
      intro qr _
      simp only [groupedSlot, Complex.ofReal_sum, Complex.ofReal_mul, M, β, f, R, V, L, fs, y, P,
        mul_sum, mul_assoc]
    have hSplit : (∑ qr ∈ W, ∑ m ∈ M, c qr*β m*
        ∑ n ∈ V qr m, (roughCoprimeWeight P n : ℂ)*f n*R qr (m*n)) =
        (∑ qr ∈ W, ∑ m ∈ M, c qr*β m*T qr m)+E := by
      simp only [T,E,mul_sum]
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro qr _
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro n _
      ring
    rw [hGrouped,hSplit]
    exact ((norm_add_le _ _).trans (add_le_add hTb hEb)).trans_eq (by ring)
  exact (typeI_sum_slots_norm_le (by positivity) hSlot).trans_eq (by ring)
end
end
end H1Tail.TypeIII.Unmarked
end
end
/- H1UnmarkedReturn -/
section
noncomputable section
open Filter Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII.Unmarked
section
open ArithmeticFunction
structure Packet where
  W : Finset (ℕ × ℕ)
  c : ℕ × ℕ → ℂ
  r : ℕ
def Packet.kernel (B : Packet) := hardHBPrimeKernel B.W B.c (gate B.r)
private def absoluteArithmeticWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |f n|, by simp⟩
private theorem hardHBOrderedValue_map_abs (fs : List (ArithmeticFunction ℝ)) (l : List ℕ) :
    hardHBOrderedValue (fs.map absoluteArithmeticWeight) l = |hardHBOrderedValue fs l| := by
  induction fs generalizing l with
  | nil => simp [hardHBOrderedValue]
  | cons f fs ih =>
    cases l with
    | nil => simp [hardHBOrderedValue]
    | cons n l =>
      change |f n| * hardHBOrderedValue (fs.map absoluteArithmeticWeight) l = |f n*hardHBOrderedValue fs l|
      rw [ih,abs_mul]
private theorem hardHBSelectedOrderCoeff_norm_le {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x) (P y : ℕ) (j : Fin 6) (select : List ℕ → Prop) :
    ‖∑ l ∈ (hardHBOrderedOrderSupport n j).filter select,
      ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ ≤
      (20*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 := by
  let fs := hardHBOrderedFunctions y j
  let gs := fs.map absoluteArithmeticWeight
  let L := 1+Real.log (2*x)
  let T := (hardHBOrderedOrderSupport n j).filter select
  have hX : 1 ≤ 2*x := by linarith only [hx]
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX]
  have hDiv : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩ : 0 < n.divisors.card)
  have hLen : gs.length = 2*(j.val+1) := by simp only [gs,fs,List.length_map,hardHBOrderedFunctions_length]
  have hLen' : gs.length ≤ 12 := by have hj := j.isLt; omega
  have hSign : |hardHBOrderedSign j| ≤ 20 := by fin_cases j <;> norm_num [hardHBOrderedSign]
  have hRough : |roughCoprimeWeight P n| ≤ 1 := by unfold roughCoprimeWeight; split_ifs <;> norm_num
  have hProd : ‖gs.prod n‖ ≤ (L*(n.divisors.card : ℝ))^12 := by
    refine (hardHBArithmeticProduct_norm_le gs hn (zero_le_one.trans hL) ?_).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL hDiv) hLen')
    intro g hg d hd
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    have hd₀ := Nat.pos_of_dvd_of_pos hd hn
    have hdX := (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    simpa only [absoluteArithmeticWeight,coe_mk,Real.norm_eq_abs,abs_abs] using
      hardHBOrderedFunction_norm_le y j hf hX hd₀ hdX
  have hConv : gs.prod n = ∑ l ∈ hardHBOrderedOrderSupport n j, |hardHBOrderedValue fs l| := by
    rw [hardHBOrderedConvolution_apply,hLen]
    exact sum_congr rfl fun l _ => hardHBOrderedValue_map_abs fs l
  have hSubset : (∑ l ∈ T, |hardHBOrderedValue fs l|) ≤ (L*(n.divisors.card : ℝ))^12 := by
    calc
      _ ≤ ∑ l ∈ hardHBOrderedOrderSupport n j, |hardHBOrderedValue fs l| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := by rw [← hConv]; exact (Real.le_norm_self _).trans hProd
  have hLmax : L ≤ 3*Real.log x := by
    dsimp only [L]
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hx).ne']
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    linarith only [hlog,hTwo]
  calc
    _ ≤ ∑ l ∈ T, ‖((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = (|hardHBOrderedSign j| * |roughCoprimeWeight P n|)*(∑ l ∈ T, |hardHBOrderedValue fs l|) := by
      simp only [Complex.norm_real,Real.norm_eq_abs,hardHBOrderedCoeff,abs_mul,mul_sum,fs]
      exact sum_congr rfl fun l _ => by ring
    _ ≤ 20*(L*(n.divisors.card : ℝ))^12 :=
      mul_le_mul ((mul_le_mul hSign hRough (abs_nonneg _) (by norm_num)).trans_eq (mul_one _))
        hSubset (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    _ ≤ 20*((3*Real.log x)*(n.divisors.card : ℝ))^12 := by
      gcongr
    _ = _ := by ring
private def hardHBPrefixProductEmbedding : ((ℕ × ℕ) × ℕ) ↪ HardOriginalAtom where
  toFun w := (w.1,((w.2,1,1,1),(1,1,1)))
  inj' := by
    intro w w' h
    exact Prod.ext (congrArg (fun z : HardOriginalAtom => z.1) h) (congrArg (fun z : HardOriginalAtom => z.2.1.1) h)
private theorem hardHBPrefixProductEmbedding_first (w : (ℕ × ℕ) × ℕ) :
    (hardHBPrefixProductEmbedding w).1 = w.1 := rfl

@[simp]
private theorem hardHBPrefixProductEmbedding_product (w : (ℕ × ℕ) × ℕ) :
    hardAssemblyAtomProduct (hardHBPrefixProductEmbedding w) = w.2 := by
  change w.2*1*1*1*(1*1*1) = w.2
  simp
private theorem hardHBPrimeDiscrepancy_norm_le (qr : ℕ × ℕ) (n : ℕ) :
    ‖(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ)‖ ≤ hardBandResidueWeight qr n+hardBandPrincipalWeight qr n := by
  rw [Complex.norm_real,Real.norm_eq_abs,hardHBPrimeDiscrepancy_eq_negTwo]
  change |hardBandResidueWeight qr n-hardBandPrincipalWeight qr n| ≤ _
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_of_nonneg (show 0 ≤ hardBandResidueWeight qr n by unfold hardBandResidueWeight; split_ifs <;> positivity),
    abs_of_nonneg (show 0 ≤ hardBandPrincipalWeight qr n by unfold hardBandPrincipalWeight; split_ifs <;> positivity)]
theorem exceptional_products
    (A b : ℕ) {C₀ CE : ℝ} (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ C > 0, ∀ {x Y : ℝ}, 1 ≤ x → 1 ≤ Real.log x → Y ≤ 2*x →
      ∀ (B : Packet) (select : ℕ → Fin 6 → List ℕ → Prop) (E : Finset ℕ),
      let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
      E ⊆ S → (E.card : ℝ) ≤ CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A 12 b 12) →
      (∀ n ∈ S, ∀ j l, l ∈ hardHBOrderedOrderSupport n j → select n j l → n ∈ E) →
      (∀ qr ∈ B.W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
        ‖B.c qr‖ ≤ C₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
      ‖cut x Y B.kernel select‖ ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,hProject⟩ := hardAssemblyProjectedAtoms_logSaving A 12 b 12
    (C₀ := (120*(3 : ℝ)^12)*C₀) (CE := CE) (by positivity) hCE
  refine ⟨C,hC,?_⟩
  intro x Y hx hlog hY B select E S hE hSize hSelected hMod
  let W := B.W
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let F (n : ℕ) := ∑ j : Fin 6, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
    ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)
  let G (qr : ℕ × ℕ) (n : ℕ) := if gate B.r n qr.1 then
    B.c qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0
  let V := (W ×ˢ E).map hardHBPrefixProductEmbedding
  let f (z : HardOriginalAtom) := F (hardAssemblyAtomProduct z)*G z.1 (hardAssemblyAtomProduct z)
  have hE' (n : ℕ) (hn : n ∈ E) : n ∈ Ioc 0 ⌊2*x⌋₊ := by
    have hn' := mem_Ioc.mp (hE hn)
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hn'.1,hn'.2.trans (Nat.floor_mono hY)⟩
  have hMem (z : HardOriginalAtom) (hz : z ∈ V) : z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ E := by
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
    rw [hardHBPrefixProductEmbedding_product]
    exact mem_product.mp hw
  have hF (n : ℕ) (hn : n ∈ E) :
      ‖F n‖ ≤ (120*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 := by
    have hn₀ := (mem_Ioc.mp (hE' n hn)).1
    have hn₂ := (Nat.cast_le.mpr (mem_Ioc.mp (hE' n hn)).2).trans (Nat.floor_le (by linarith only [hx]))
    calc
      _ ≤ ∑ j : Fin 6, ‖∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
          ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 6, (20*(3 : ℝ)^12)*(Real.log x)^12*(n.divisors.card : ℝ)^12 :=
        sum_le_sum fun j _ => hardHBSelectedOrderCoeff_norm_le hx hlog hn₀ hn₂ P y j (select n j)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hf (z : HardOriginalAtom) (hz : z ∈ V) :
      ‖f z‖ ≤ ((120*(3 : ℝ)^12)*C₀*(Real.log x)^12)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^12 *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z)+
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    let n := hardAssemblyAtomProduct z
    let u := z.1.1*z.1.2
    have hG : ‖G z.1 n‖ ≤ (C₀*(u.divisors.card : ℝ)^b)*
        (hardBandResidueWeight z.1 n+hardBandPrincipalWeight z.1 n) := by
      have hPos := (norm_nonneg _).trans (hardHBPrimeDiscrepancy_norm_le z.1 n)
      dsimp only [G]
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul (hMod _ (hMem z hz).1).2.2 (hardHBPrimeDiscrepancy_norm_le z.1 n)
          (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        exact mul_nonneg (by positivity) hPos
    rw [show f z = F n*G z.1 n from rfl,norm_mul]
    exact (mul_le_mul (hF n (hMem z hz).2) hG (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hSum : cut x Y B.kernel select = ∑ z ∈ V, f z := by
    unfold cut
    simp only [← sum_mul]
    change (∑ n ∈ S, F n*hardHBPrimeKernel W B.c (gate B.r) n) = _
    calc
      _ = ∑ n ∈ E, F n*hardHBPrimeKernel W B.c (gate B.r) n := by
        symm
        apply sum_subset hE
        intro n hn hn'
        have hZero : F n = 0 := by
          apply sum_eq_zero
          intro j _
          apply sum_eq_zero
          intro l hl
          exact (hn' (hSelected n hn j l (mem_filter.mp hl).1 (mem_filter.mp hl).2)).elim
        rw [hZero,zero_mul]
      _ = ∑ n ∈ E, ∑ qr ∈ W, F n*G qr n := by
        simp only [hardHBPrimeKernel,G,mul_sum]
      _ = ∑ qr ∈ W, ∑ n ∈ E, F n*G qr n := sum_comm
      _ = _ := by
        simp only [V,sum_map,sum_product,f,hardHBPrefixProductEmbedding_product,hardHBPrefixProductEmbedding_first]
  rw [hSum]
  exact hProject hx hlog W V E f hE' hSize (fun z hz => (hMem z hz).1)
    (fun qr hqr => ⟨(hMod qr hqr).1,(hMod qr hqr).2.1⟩) (fun z hz => (hMem z hz).2) hf
end
section
open H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.ThreeLong
open Real H1LowTail H1Transfer
theorem mesh_identity
    {x Y a κ h : ℝ} (hY : Y ≤ 2*x) (hh : 0 < h) (B : Packet) :
    cut x Y B.kernel (selection x a κ) =
      (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        cut x Y B.kernel (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun B' n => n ∈ B') (boxes x h k) l)) +
      cut x Y B.kernel (boundarySelect x Y a κ h) := by
  let C := (univ : Finset (Fin 6)).sigma (completeRectangles x Y a κ h)
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let F : ℕ → Fin 6 → List ℕ → ℂ := fun n j l =>
    ((hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l*
        roughCoprimeWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)) n : ℝ) : ℂ) *
      B.kernel n
  let cell (p : Σ j : Fin 6, Slots j → ℕ) (_n : ℕ) (j : Fin 6) (l : List ℕ) :=
    j = p.1 ∧ List.Forall₂ (fun B' n => n ∈ B') (boxes x h p.2) l
  have hPoint (n : ℕ) (hn : n ∈ S) (j : Fin 6) (l : List ℕ)
      (hl : l ∈ hardHBOrderedOrderSupport n j) :
      (∑ p ∈ C, if cell p n j l then F n j l else 0) =
        if complete x Y a κ h (key h (j := j) l) then F n j l else 0 := by
    have hn₂ := (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)
    let q : Σ j : Fin 6, Slots j → ℕ := ⟨j,key h l⟩
    have hEq (p : Σ j : Fin 6, Slots j → ℕ) : cell p n j l ↔ p = q := by
      rcases p with ⟨i,k⟩
      by_cases hj : j = i
      · subst i
        simp only [cell,true_and,mem_boxes_iff_key hl hn₂,q,Sigma.mk.injEq,heq_iff_eq]
        exact eq_comm
      · constructor
        · exact fun hp => (hj hp.1).elim
        · exact fun he => (hj (congrArg Sigma.fst he).symm).elim
    simp only [hEq]
    rw [sum_ite_eq']
    have hM : q ∈ C ↔ complete x Y a κ h (key h (j := j) l) := by
      simp only [q,C,mem_sigma,mem_univ,true_and,completeRectangles,mem_filter,
        key_mem hh hl hn₂]
    simp only [hM]
  have hCells :
      (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        cut x Y B.kernel (cell ⟨j,k⟩)) =
        cut x Y B.kernel (fun _ j l => complete x Y a κ h (key h (j := j) l)) := by
    rw [sum_sigma']
    have hEta (p : Σ j : Fin 6, Slots j → ℕ) : Sigma.mk p.1 p.2 = p := by cases p; rfl
    simp only [cut,sum_filter,hEta]
    change (∑ p ∈ C, ∑ n ∈ S, ∑ j : Fin 6, ∑ l ∈ hardHBOrderedOrderSupport n j,
      if cell p n j l then F n j l else 0) = _
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l hl => hPoint n hn j l hl
  change _ = (∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
      cut x Y B.kernel (cell ⟨j,k⟩)) + _
  rw [hCells]
  simp only [cut,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n hn => sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
  rw [selected_or_boundary (h := h) hY hn hl]
  by_cases he : complete x Y a κ h (key h (j := j) l)
  · simp [he,boundarySelect]
  · simp [he]
private theorem mesh_width {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (m : ℕ) :
    (1+h)^m-1 ≤ ((2 : ℝ)^m-1)*h := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hp : (1+h)^m ≤ (2 : ℝ)^m := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hh := mul_le_mul_of_nonneg_right hp h₀
    rw [pow_succ,pow_succ]
    nlinarith only [ih,hh]
private theorem prefix_piece_empty_rectangle {x Y h : ℝ}
    {j : Fin 6} {k : Slots j → ℕ} (hDom : ¬(domain x h k).Nonempty)
    (B : Packet) :
    cut x Y B.kernel (fun _ j' l =>
      j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l) = 0 := by
  unfold cut
  apply sum_eq_zero
  intro n _
  apply sum_eq_zero
  intro j' _
  apply sum_eq_zero
  intro l hl
  obtain ⟨_,_,hBox⟩ := @mem_filter _ (fun l => j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l) (fun _ => Classical.propDecidable _) _ |>.mp hl
  obtain ⟨u,hu,_⟩ := exists_domain_of_forall₂ hBox
  exact (hDom ⟨u,hu⟩).elim
private theorem sum_complete_rectangles_le {x Y a κ h : ℝ}
    (hx : 1 ≤ x) (hL : 1 ≤ log x) (J A : ℕ) (hH : h = ((log x)^J)⁻¹)
    (B : Packet) {K : ℝ} (hK : 0 ≤ K)
    (hAt : ∀ (j : Fin 6) (k : Slots j → ℕ), complete x Y a κ h k →
      ‖cut x Y B.kernel (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
        K*x/(log x)^(A+12*(J+1))) :
    ‖∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
      cut x Y B.kernel (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
      (6*5^12*K)*x/(log x)^A := by
  let D := K*x/(log x)^(A+12*(J+1))
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hK (zero_le_one.trans hx))
    (pow_nonneg (zero_le_one.trans hL) _)
  have hCard (j : Fin 6) : ((completeRectangles x Y a κ h j).card : ℝ) ≤
      5^12*(log x)^(12*(J+1)) := by
    refine (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ?_
    rw [hH]
    exact rectangles_card_le hx hL J j
  calc
    _ ≤ ∑ j : Fin 6, ∑ k ∈ completeRectangles x Y a κ h j,
        ‖cut x Y B.kernel (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ j : Fin 6, ∑ _k ∈ completeRectangles x Y a κ h j, D :=
      sum_le_sum fun j _ => sum_le_sum fun k hk => hAt j k (mem_filter.mp hk).2
    _ ≤ ∑ _j : Fin 6, (5^12*(log x)^(12*(J+1)))*D := by
      simp only [sum_const (s := completeRectangles x Y a κ h _),nsmul_eq_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hCard j) hD)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,D,pow_add]
      field_simp [(zero_lt_one.trans_le hL).ne']
theorem mesh_bound {κ C₀ : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1) (hC₀ : 0 ≤ C₀) (A b : ℕ) :
    ∃ CB > 0, ∀ᶠ x : ℝ in atTop, ∀ (Y a : ℝ)
      (B : Packet) (K : ℝ),
      x ≤ Y → Y ≤ 2*x → 1/3 ≤ a → a ≤ 2/5 → 0 ≤ K →
      (∀ qr ∈ B.W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
        ‖B.c qr‖ ≤ C₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
      let J := hardAssemblyFixedSavingDepth A 12 b 12+2
      let h := ((log x)^J)⁻¹
      (∀ (j : Fin 6) (k : Slots j → ℕ), complete x Y a κ h k → (domain x h k).Nonempty →
        ‖cut x Y B.kernel (fun _ j' l =>
          j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
          K*x/(log x)^(A+12*(J+1))) →
      ‖cut x Y B.kernel (selection x a κ)‖ ≤
        (6*5^12*K+CB)*x/(log x)^A := by
  let D := hardAssemblyFixedSavingDepth A 12 b 12
  let J := D+2
  obtain ⟨CB,hCB,hBoundary⟩ := exceptional_products
    A b (C₀ := C₀) (CE := 1290) hC₀ (by norm_num)
  refine ⟨CB,hCB,?_⟩
  filter_upwards [eventually_boundaryProducts_card hκ hκmax D,
    eventually_ge_atTop (2 : ℝ),tendsto_log_atTop.eventually_ge_atTop ((2 : ℝ)^24)] with x hCount hx hLog
  intro Y a B K hxy hY ha ha' hK hMod _ h hLocal
  let R := (1+h)^24
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  have hx₁ : 1 < x := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hL : 1 ≤ log x := (by norm_num : (1 : ℝ) ≤ 2^24).trans hLog
  have hL₀ := zero_lt_one.trans_le hL
  have hh : 0 < h := inv_pos.mpr (pow_pos hL₀ _)
  have hh₁ : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hR : 1 ≤ R := one_le_pow₀ (by linarith : 1 ≤ 1+h)
  have hMesh : R-1 ≤ ((log x)^(D+1))⁻¹ := by
    calc
      _ ≤ (2^24-1)*h := mesh_width hh.le hh₁ 24
      _ ≤ log x*h := mul_le_mul_of_nonneg_right (by linarith only [hLog]) hh.le
      _ = _ := by
        change log x*((log x)^(D+2))⁻¹ = _
        rw [show D+2 = (D+1)+1 by omega,pow_succ]
        field_simp [hL₀.ne']
  have hR₂ : R ≤ 2 := by
    have hI : ((log x)^(D+1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    linarith only [hMesh,hI]
  let E := S.filter (fun n => ∃ (j : Fin 6) (l : List ℕ),
    l ∈ hardHBOrderedOrderSupport n j ∧ boundarySelect x Y a κ h n j l)
  have hE := hCount Y a R E hxy hY ha ha' hR hR₂ hMesh (fun n hn => by
    obtain ⟨hn,j,l,hl,hBad⟩ := mem_filter.mp hn
    exact ⟨hn,boundary_witness hx hxy hY ha ha' hh hR₂ hn hl hBad⟩)
  have hBoundaryBound := hBoundary hx₁.le hL hY B (boundarySelect x Y a κ h) E (filter_subset _ _) hE
    (fun n hn j l hl hBad => mem_filter.mpr ⟨hn,j,l,hl,hBad⟩) hMod
  have hComplete (j : Fin 6) (k : Slots j → ℕ) (hk : complete x Y a κ h k) :
      ‖cut x Y B.kernel (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤
        K*x/(log x)^(A+12*(J+1)) := by
    by_cases hDom : (domain x h k).Nonempty
    · exact hLocal j k hk hDom
    · rw [prefix_piece_empty_rectangle hDom,norm_zero]
      positivity
  have hBox := sum_complete_rectangles_le hx₁.le hL J A rfl B hK hComplete
  rw [mesh_identity hY hh]
  exact (norm_add_le _ _).trans ((add_le_add hBox hBoundaryBound).trans_eq (by ring))
end
section
open H1Tail.Flow.PrimeBox.Two
theorem single_or_balanced {x κ : ℝ} (hx : 32 ≤ x)
    {n : ℕ} (hxn : x < (n : ℝ)) {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hc : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x (1/3) κ n
    (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l := by
  intro D
  have rule (ht : hardHBThreeLongFree D j l) :
      (hardHBTypeIIBalancedSubsets D l).Nonempty ∨ hardHBTypeIDominant D l := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (hardHBLongIndices D l).card by rw [ht.1]; decide)
    obtain ⟨hi,hlong⟩ := mem_filter.mp hi
    rcases le_or_gt (hardHBFactorAt l i) D.balanceUpper with ha|ha
    · left
      refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),?_⟩⟩
      rw [hardHBIndexedProduct,prod_singleton]
      refine ⟨?_,ha⟩
      apply Nat.ceil_le.mpr
      have he := (hardHBTriage_long_iff x (1/3) κ n (hardHBFactorAt l i)).mp hlong
      rw [show (1:ℝ)-2*(1/3) = 1/3 by norm_num] at he
      exact he.le
    · exact Or.inr ⟨i,hi,ha⟩
  rcases hardHBOrdered_nonzero_trichotomy (a := 1/3) (κ := κ) hx le_rfl (by norm_num)
    hxn hl hc with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact rule h.2.2.1
  · exact rule h.2.2.1
def lambdaSum (x Y : ℝ) (B : Packet) :=
  hardHBPrimeWeightedError (Ioc ⌊x⌋₊ ⌊Y⌋₊)
    (hardHBPrimeLambdaWeight (roughSiftingPrimeProduct (roughSiftingThreshold x)))
    B.W B.c (gate B.r)
theorem prefix_split {x Y : ℝ} (hx : 32 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (B : Packet) (κ : ℝ) :
    lambdaSum x Y B = cut x Y B.kernel (selection x (1/3) κ) +
      cut x Y B.kernel (fun n _ l =>
        ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x (1/3) κ n) l).Nonempty ∧
        hardHBTypeIDominant (hardHBTriageCuts x (1/3) κ n) l) := by
  have hx₀ : 0 ≤ x := by linarith only [hx]
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  simp only [lambdaSum,hardHBPrimeWeightedError,cut,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hxn,hnY⟩ := (hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hxy)).mp hn
  have hId : hardHBPrimeLambdaWeight P n =
      ∑ j : Fin 6, ∑ a ∈ hardHBOrderedOrderSupport n j,
        hardHBOrderedCoeff y j a*roughCoprimeWeight P n := by
    unfold hardHBPrimeLambdaWeight
    rw [H1HeathBrown.vonMangoldt_eq_sixthOrder (originalHardHBLog_sixthOrder_range hY hnY),
      hardHBOrderedSixthOrder_apply,sum_mul]
    simp only [sum_mul,y]
  rw [hId]
  simp only [Complex.ofReal_sum,sum_mul,y,P,Packet.kernel]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
  by_cases hc : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l = 0
  · simp only [hc,zero_mul,Complex.ofReal_zero,ite_self,add_zero]
  rcases single_or_balanced (κ := κ) hx hxn hl hc with ht|ht
  · rw [if_pos (show selection x (1/3) κ n j l from ht),if_neg (fun t => t.1 ht),add_zero]
  · by_cases h : (hardHBTypeIIBalancedSubsets (hardHBTriageCuts x (1/3) κ n) l).Nonempty
    · rw [if_pos (show selection x (1/3) κ n j l from h),if_neg (fun t => t.1 h),add_zero]
    · rw [if_neg (show ¬selection x (1/3) κ n j l from h),if_pos (And.intro h ht),zero_add]
end
section
open Real H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox
open MathlibNt.SieveTheory.LiLiuPrereqWF
def dummy (x : ℝ) := ⌊x^(3/8:ℝ)⌋₊
theorem eventually_interior :
    ∀ᶠ x : ℝ in atTop, hardHBWuInteriorMark x (dummy x) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually_gt_atTop 16,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/8)).eventually_ge_atTop 2] with x hx ht hu
  have hx₀ := zero_lt_one.trans hx
  have hq : (dummy x:ℝ) ≤ x^(3/8:ℝ) := Nat.floor_le (by positivity)
  have hq' : x^(3/8:ℝ) ≤ 2*(dummy x:ℝ) := by
    unfold dummy
    linarith only [Nat.lt_floor_add_one (x^(3/8:ℝ)),hu]
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 5).trans ?_
    rw [← rpow_mul_natCast hx₀.le,← rpow_natCast x 2]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  · have h₁ : 16*x < (x^(3/8:ℝ))^3 := by
      rw [← rpow_mul_natCast hx₀.le,show (3/8:ℝ)*(↑(3:ℕ):ℝ) = 1/8+1 by norm_num,
        rpow_add hx₀,rpow_one]
      exact mul_lt_mul_of_pos_right ht hx₀
    have h₂ := h₁.trans_le (pow_le_pow_left₀ (by positivity) hq' 3)
    rw [mul_pow] at h₂
    linarith only [h₂]
theorem always_open {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (hi : hardHBWuInteriorMark x (dummy x)) {n : ℕ} (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊) (q : ℕ) :
    gate (dummy x) n q := by
  have hs := (hardHBPrime_mem_shell_floor_iff hx (hx.trans hxy)).mp hn
  have h5 := hi.1.trans (pow_le_pow_left₀ hx hs.1.le 2)
  have h3 := (hs.2.trans hY).trans_lt hi.2
  exact ⟨by exact_mod_cast h5,by exact_mod_cast h3⟩
def packet (x L : ℝ) (w : ArithmeticFunction ℝ) : Packet :=
  ⟨({1}:Finset ℕ) ×ˢ bfiModuli (x^L),fun p => (w p.2 : ℂ), dummy x⟩
theorem packet_card (x L : ℝ) (hx : 0 ≤ x) (w : ArithmeticFunction ℝ) :
    ((packet x L w).W.card:ℝ) ≤ x^L := by
  simp only [packet,card_product,card_singleton,one_mul]
  have he : (bfiModuli (x^L)).card ≤ (Icc 1 ⌊x^L⌋₊).card := card_le_card (filter_subset _ _)
  rw [Nat.card_Icc] at he
  refine (Nat.cast_le.mpr (show (bfiModuli (x^L)).card ≤ ⌊x^L⌋₊ by omega)).trans ?_
  exact Nat.floor_le (rpow_nonneg hx _)
end
section
open Real H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
theorem packet_data {x L : ℝ} (hx : 1 < x) (hL : L ≤ 8/13)
    {w : ArithmeticFunction ℝ} (hw : BoundedOne w) (p : ℕ × ℕ) (hp : p ∈ (packet x L w).W) :
    0 < p.1*p.2 ∧ p.1*p.2 ≤ ⌊x⌋₊ ∧ Nat.Coprime 2 (p.1*p.2) ∧ ‖(packet x L w).c p‖ ≤ 1 := by
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  have he : p.1 = 1 := mem_singleton.mp hp₁
  obtain ⟨hi,ho⟩ := mem_filter.mp hp₂
  have hl : x^L ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (show L ≤ 1 by linarith only [hL])
  rw [he,one_mul]
  refine ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.floor_mono hl),ho.symm,?_⟩
  simpa only [packet,Complex.norm_real,Real.norm_eq_abs] using hw p.2
theorem packet_kernel {x Y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (hi : hardHBWuInteriorMark x (dummy x)) {n : ℕ} (hn : n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊)
    (L : ℝ) (w : ArithmeticFunction ℝ) :
    (packet x L w).kernel n = ((∑ d ∈ bfiModuli (x^L), w d*hardHBPrimeDiscrepancy d n : ℝ) : ℂ) := by
  have hgate := always_open hx hxy hY hi hn
  simp only [Packet.kernel,packet,hardHBPrimeKernel,sum_product,sum_singleton,
    if_pos (hgate 1),one_mul,Complex.ofReal_sum,Complex.ofReal_mul]
theorem packet_count {x : ℝ} (hx : 0 ≤ x) (hi : hardHBWuInteriorMark x (dummy x))
    (L : ℝ) (w : ArithmeticFunction ℝ) :
    let B := packet x L w
    hardHBPrimeCountingError (Ioc ⌊x⌋₊ ⌊2*x⌋₊) B.W B.c (gate B.r) =
      (bfiPrimeCentered (x^L) x w : ℂ) := by
  intro B
  simp only [B,packet,hardHBPrimeCountingError,sum_product,sum_singleton,one_mul]
  rw [sum_comm,bfiPrimeCentered,Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.ofReal_mul,← shell_identity,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [if_pos (always_open hx (by linarith : x ≤ 2*x) le_rfl hi (mem_filter.mp hn).1 1)]
theorem odd_sum (x L : ℝ) (w : ArithmeticFunction ℝ)
    (T U : Finset ℕ) (α β : ℕ → ℝ) :
    ∑ d ∈ bfiModuli (x^L), w d * bilinearDiscrepancy T U α β (-2) d =
      ∑ d ∈ Icc 1 ⌊x^L⌋₊, w d * discrepancy T U α β d := by
  rw [bfiModuli,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  have he : Int.gcd (-2) d = 1 ↔ d.Coprime 2 := Nat.coprime_comm
  simp only [discrepancy,he,mul_ite,mul_zero]
end
section
open Real H1LowTail H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
theorem rectangular_cell {x Y : ℝ} (hx : 0 ≤ x) (hY : Y ∈ Set.Icc x (2*x))
    (hi : hardHBWuInteriorMark x (dummy x)) (L : ℝ) (f : ArithmeticFunction ℝ) (j : Fin 6)
    (b : List (Finset ℕ)) (labels : List Bool)
    (hb : b.length = 2*(j.val+1)) (hl : labels.length = 2*(j.val+1)) (T U : Finset ℕ) :
    let α := hardHBBoxAxis (array x j b) labels true
    let β := hardHBBoxAxis (array x j b) labels false
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    (∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ U)) →
    cut x Y (packet x L f).kernel (fun _ j' l => j' = j ∧ List.Forall₂ (fun B n => n ∈ B) b l) =
      ((hardHBOrderedSign j * (∑ d ∈ Icc 1 ⌊x^L⌋₊, f d * discrepancy T U α β d) : ℝ) : ℂ) := by
  intro α β S hs
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let F := fun l => List.Forall₂ (fun B n => n ∈ B) b l
  let w (n : ℕ) := ∑ l ∈ (hardHBOrderedOrderSupport n j).filter F,
    hardHBOrderedCoeff y j l * roughCoprimeWeight P n
  have hK (d : ℕ) : ∑ n ∈ S, w n * hardHBPrimeDiscrepancy d n =
      hardHBOrderedSign j * bilinearDiscrepancy T U α β (-2) d :=
    hardHBOrderedRectangle_discrepancy_eq_bilinear j b labels hb hl S T U
      (fun n hn => (Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1) d hs
  rw [← odd_sum]
  trans ((∑ n ∈ S, w n * ∑ d ∈ bfiModuli (x^L), f d * hardHBPrimeDiscrepancy d n : ℝ) : ℂ)
  · rw [cut,Complex.ofReal_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single j]
    · simp only [true_and,packet_kernel hx hY.1 hY.2 hi hn,Complex.ofReal_mul,Complex.ofReal_sum,
        w,sum_mul,y,P,F]
    · intro j' _ hj'
      simp [hj']
    · simp
  apply congrArg Complex.ofReal
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_assoc,mul_comm (hardHBOrderedSign j) (f d),mul_assoc,← hK,mul_sum]
  exact sum_congr rfl fun n _ => by ring
def Need (x L ν : ℝ) (f : ArithmeticFunction ℝ) (K : ℝ) : Prop :=
  ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool) (T : Finset ℕ),
    (∀ B ∈ b, ∃ lo hi : ℕ, B = Ioc lo hi) → labels.length = 2*(j.val+1) →
    (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧
      m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) →
    let α := hardHBBoxAxis (array x j b) labels true
    let β := hardHBBoxAxis (array x j b) labels false
    |∑ d ∈ Icc 1 ⌊x^L⌋₊, f d * discrepancy T (fullLevelShortSupport x ν) α β d| ≤ K
end
section
open Real H1LowTail H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open H1Tail.Flow H1Tail.TypeIII
section
theorem eventually_lambda (hEst : H1ReturnData) (N : ℕ) :
    ∃ D > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ L : ℝ, L ≤ 8/13 →
      ∀ f : ArithmeticFunction ℝ, BoundedOne f → ∀ K : ℝ, 0 ≤ K →
      (∀ ν : ℝ, 1/3-1/1000000 ≤ ν → ν ≤ 1/2 →
        Need x L ν f (K*x/(log x)^(loss N))) →
      ∀ Y ∈ Set.Icc x (2*x),
        ‖lambdaSum x Y (packet x L f)‖ ≤ (6*5^12*(20*K)+D)*x/(log x)^N := by
  obtain ⟨C,hC,hAt⟩ := (priority_bound (hEst := hEst)) N 0 (K₀ := 1) zero_lt_one
  obtain ⟨B,hB,hPrefix⟩ := mesh_bound
    PrimeBox.κ_pos (PrimeBox.κ_max.trans (by norm_num)) (C₀ := 1) zero_le_one N 0
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hAt,hPrefix,eventually_interior,(tendsto_rpow_atTop
    (show (0:ℝ) < 1/1000000 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop (32:ℝ)] with x hAt hPrefix hi hShort hx
  intro L hL f hf K hK hMat Y hY
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  let W := packet x L f
  have hd (p : ℕ × ℕ) (hp : p ∈ W.W) := packet_data hx₁ hL hf p hp
  have hr (p : ℕ × ℕ) (hp : p ∈ W.W) : ((p.1*p.2:ℕ):ℝ) ≤ 4*x :=
    ((Nat.cast_le.mpr (hd p hp).2.1).trans (Nat.floor_le hx₀.le)).trans (by linarith only [hx])
  have ht := hAt Y (1/3) PrimeBox.κ L W.r W.W W.c hY.1 hY.2 (by norm_num)
    (by norm_num) (by linarith only [hL]) (by rw [one_mul]; exact packet_card x L hx₀.le f)
    (fun p hp => ⟨(hd p hp).1,(hd p hp).2.2.1,hr p hp,by
      rw [pow_zero,one_mul]; exact (hd p hp).2.2.2⟩)
  rw [prefix_split hx hY.1 hY.2 _ PrimeBox.κ]
  have hsel : ‖cut x Y W.kernel (selection x (1/3) PrimeBox.κ)‖ ≤
      (6*5^12*(20*K)+B)*x/(log x)^N := by
    refine hPrefix Y (1/3) W (20*K) hY.1 hY.2 le_rfl (by norm_num) (by positivity) ?_ ?_
    · exact fun p hp => ⟨(hd p hp).1,hr p hp,by rw [pow_zero,one_mul]; exact (hd p hp).2.2.2⟩
    intro j k hComplete hDom
    let step := ((log x)^(hardAssemblyFixedSavingDepth N 12 0 12+2))⁻¹
    let b := ThreeLong.boxes x step k
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    obtain ⟨ν,labels,T,hν,hν',hLen,hT,hs⟩ := cell_data hx₁ hY.1 hY.2
      (by norm_num : (0:ℝ) ≤ 1/3) hShort hComplete hDom y
    have h₁ := hMat ν hν hν' j b labels T
      (ThreeLong.boxes_are_Ioc (by unfold step; positivity) k) hLen hT
    have hEq := rectangular_cell hx₀.le hY hi L f j b labels
      (by simp only [b,ThreeLong.boxes,List.length_ofFn]) hLen T (fullLevelShortSupport x ν) hs
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have hsign : |hardHBOrderedSign j| ≤ 20 := by fin_cases j <;> norm_num [hardHBOrderedSign]
    exact (mul_le_mul hsign h₁ (abs_nonneg _) (by norm_num)).trans_eq (by unfold loss; ring)
  exact (norm_add_le _ _).trans ((add_le_add hsel ht).trans_eq (by ring))
end
end
section
open Real H1LowTail H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
section
theorem eventually_centered (hEst : H1ReturnData) {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ L : ℝ, L ≤ 8/13 →
      ∀ f : ArithmeticFunction ℝ, BoundedOne f →
      (∀ ν : ℝ, 1/3-1/1000000 ≤ ν → ν ≤ 1/2 →
        Need x L ν f (K*x/(log x)^(loss 3))) →
      |bfiPrimeCentered (x^L) x f| ≤ δ * countScale x := by
  obtain ⟨D,hD,hAt⟩ := (eventually_lambda (hEst := hEst)) 3
  obtain ⟨G,hG,hReturn⟩ := hardHBPrimeCountingError_norm_le_of_lambdaPrefixes 0
  let C := 6*5^12*(20*K)+D
  have hC : 0 ≤ C := by unfold C; positivity
  have hbudget := eventually_hardHBWuInteriorPrimeBound_le_countScale
    (ε := 0) hC hG.le hδ
  filter_upwards [hAt,threshold,hbudget,eventually_interior,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hAt hZ hb hi hx hl
  intro L hL f hf he
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hL₀ := log_pos hx₁
  have hY : x ≤ 2*x := by linarith only [hx]
  let B := packet x L f
  let R := ⌊x⌋₊
  let N := ⌊2*x⌋₊
  let D' := C*x/(log x)^3
  have hD' : 0 ≤ D' := by unfold D'; positivity
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hx)
  have hRN : R ≤ N := Nat.floor_mono hY
  have hLambda := hAt L hL f hf K hK he
  have hcount : ‖hardHBPrimeCountingError (Ioc R N) B.W B.c (gate B.r)‖ ≤
        (D'+G*1*(N:ℝ)^(3/4:ℝ))/log (R:ℝ) := by
    refine hReturn hR hRN B.W B.c (gate B.r) (roughSiftingThreshold x) 1 D'
      hZ zero_le_one hD' ?_ ?_ ?_
    · intro p hp
      exact ⟨(packet_data hx₁ hL hf p hp).1,(packet_data hx₁ hL hf p hp).2.1⟩
    · intro p hp
      rw [pow_zero,one_mul]
      exact (packet_data hx₁ hL hf p hp).2.2.2
    intro u hu
    by_cases hh : R < u
    · have hxu : x ≤ (u : ℝ) := ((Nat.floor_lt hx₀.le).mp hh).le
      have huY : (u : ℝ) ≤ 2*x :=
        (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      simpa only [lambdaSum,Nat.floor_natCast] using hLambda (u : ℝ) ⟨hxu,huY⟩
    · have huR : u = R := le_antisymm (not_lt.mp hh) (mem_Icc.mp hu).1
      subst u
      simp only [Ioc_self,hardHBPrimeWeightedError,sum_empty,norm_zero]
      exact hD'
  have hz := hb 0 le_rfl (mul_nonneg (div_nonneg hδ.le
    (by have := log_pos (by norm_num : (1 : ℝ) < 2); positivity))
    (div_nonneg hx₀.le (sq_nonneg _)))
  simp only [inv_zero,zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,exp_zero,add_zero] at hz
  have hn : 1 ≤ (3+1/log 2)*log x := one_le_mul_of_one_le_of_one_le
    (by have h := log_pos (by norm_num : (1:ℝ)<2); linarith only [show 0 < 1/log 2 by positivity]) hl
  rw [← Real.norm_eq_abs,← Complex.norm_real,← packet_count hx₀.le hi]
  exact (le_mul_of_one_le_left (norm_nonneg _) hn).trans
    ((mul_le_mul_of_nonneg_left hcount (zero_le_one.trans hn)).trans hz)
end
end
end H1Tail.TypeIII.Unmarked
end
end
/- H1FreePairReturn -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII.FreePair
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open H1Tail.TypeIII.ThreeLong
open H1Tail.TypeIII.Unmarked H1Tail.Flow H1Head H1ShellCounts
section
theorem middle_exact {x Y h : ℝ} (hx : 2 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ht : 2 ≤ x^(1/2000000:ℝ))
    {j : Fin 6} {k : Slots j → ℕ} (hc : Full x Y h k)
    {u₀ : Slots j → ℕ} (hu₀ : u₀ ∈ domain x h k) {a : Slots j}
    (ha : Middle x (u₀ a)) (y : ℕ) :
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
    let labels := List.ofFn (outside ({a}:Finset (Slots j)))
    let T := (axisProducts (domain x h k) (outside {a}) true).filter fun m => m.Coprime P
    ∃ ν : ℝ,
      1/1000 ≤ ν ∧ ν ≤ 1/3+1/1000000 ∧ labels.length = 2*(j.val+1) ∧
      (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧ m.Coprime P) ∧
      (let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k)
       let α := hardHBBoxAxis fs labels true
       let β := hardHBBoxAxis fs labels false
       ∀ m n, α m*β n ≠ 0 → (m*n ∈ S ↔ m ∈ T ∧ n ∈ fullLevelShortSupport x ν)) := by
  intro P S
  dsimp only
  have hx₁ : 1 < x := by linarith only [hx]
  let tag := outside {a}
  have hDom : (domain x h k).Nonempty := ⟨u₀,hu₀⟩
  let labels := List.ofFn tag
  let T₀ := axisProducts (domain x h k) tag true
  let U₀ := axisProducts (domain x h k) tag false
  have hx₀ := (zero_lt_one.trans hx₁).le
  have hY₀ := hx₀.trans hxy
  have hCut (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) : m*n ∈ S := hc.cross tag hm hn
  have hProduct (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) :
      x < (m : ℝ)*(n : ℝ) ∧ (m : ℝ)*(n : ℝ) ≤ 2*x := by
    obtain ⟨h₁,h₂⟩ := (hardHBPrime_mem_shell_floor_iff hx₀ hY₀).mp (hCut m hm n hn)
    rw [Nat.cast_mul] at h₁ h₂
    exact ⟨h₁,h₂.trans hY⟩
  have hT₀ : T₀.Nonempty := hDom.image _
  have hU₀ : U₀.Nonempty := hDom.image _
  have hN (n : ℕ) (hn : n ∈ U₀) := middle_bounds hx₁ ht hxy hY hc hu₀ ha hn
  have hOrder : U₀.min' hU₀ ≤ T₀.min' hT₀ := by
    let m := T₀.min' hT₀
    let n := U₀.min' hU₀
    have hm : m ∈ T₀ := min'_mem _ _
    have hn : n ∈ U₀ := min'_mem _ _
    have hn' := (hN _ hn).2
    have hhi : (n:ℝ)*n ≤ x := by
      refine (mul_le_mul hn' hn' (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [← rpow_add (zero_lt_one.trans hx₁)]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le
        (by norm_num : (1:ℝ)/3+1/1000000+(1/3+1/1000000) ≤ 1)
    exact Nat.cast_le.mp (lt_of_mul_lt_mul_right
      (hhi.trans_lt (hProduct _ hm _ hn).1) (Nat.cast_nonneg _)).le
  have hBal (m : ℕ) (hm : m ∈ T₀) (n : ℕ) (hn : n ∈ U₀) :
      ((m:ℝ)*n)^(1/800:ℝ) ≤ (n:ℝ) := by
    have h₂ : 2*x ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_right hx hx₀]
    refine (rpow_le_rpow (by positivity) ((hProduct _ hm _ hn).2.trans h₂)
      (by norm_num : (0:ℝ) ≤ 1/800)).trans ?_
    rw [← rpow_natCast,← rpow_mul hx₀,show (↑(2:ℕ):ℝ)*(1/800) = 1/400 by norm_num]
    exact (hN _ hn).1
  have hδ : 2 ≤ x^(1/4000:ℝ) :=
    ht.trans (rpow_le_rpow_of_exponent_le hx₁.le (by norm_num))
  obtain ⟨ν,hν,_,hT,hU⟩ := hardHBTypeII_completeRectangle_scales hx₁ (by norm_num) hδ T₀ U₀
    hT₀ hU₀ hOrder hProduct hBal
  have hν' : ν ≤ 1/3+1/1000000 := by
    obtain ⟨n,hn⟩ := hU₀
    exact ((rpow_lt_rpow_left_iff hx₁).mp ((hU n hn).1.trans_le (hN n hn).2)).le
  refine ⟨ν,by linarith only [hν],hν',List.length_ofFn,?_,?_⟩
  · intro m hm
    obtain ⟨hM,hC⟩ := mem_filter.mp hm
    exact ⟨(hT m hM).1,(hT m hM).2,hC⟩
  · intro m n hmn
    obtain ⟨hM,hN⟩ := mul_ne_zero_iff.mp hmn
    obtain ⟨hm,hmc⟩ := axis_nonzero ⟨u₀,hu₀⟩ y P tag true hM
    obtain ⟨hn,hnc⟩ := axis_nonzero ⟨u₀,hu₀⟩ y P tag false hN
    have hnScale := hU n hn
    have hnPos : 0 < n := Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans hx₁) ν).trans hnScale.1)
    have hN' : n ∈ fullLevelShortSupport x ν := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hnPos,Nat.le_floor hnScale.2⟩,hnScale.1,hnScale.2,hnc⟩
    exact iff_of_true (hCut m hm n hn) ⟨mem_filter.mpr ⟨hm,hmc⟩,hN'⟩
theorem one_axis (x h : ℝ) {j : Fin 6} (k : Slots j → ℕ)
    (y P : ℕ) (a : Slots j) :
    hardHBBoxAxis (hardHBBoxFunctions P (hardHBOrderedFunctions y j) (boxes x h k))
      (List.ofFn (outside {a})) false =
    restricted P (orderedAt y j a) (ThreeLong.axis x h (k a)) := by
  rw [← ordered_eq y j,ThreeLong.boxes,boxes_prod,← prod_filter]
  have he : univ.filter (fun i => outside ({a}:Finset (Slots j)) i = false) = {a} := by
    ext i
    simp [outside]
  rw [he,prod_singleton]
end
section
def Single (x L ν : ℝ) (f : ArithmeticFunction ℝ) (K : ℝ) : Prop :=
  ∀ (j : Fin 6) (h : ℝ) (k : Slots j → ℕ) (a : Slots j),
    0 < h →
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let y := ⌊(2*x)^(1/6:ℝ)⌋₊
    let tag := outside ({a}:Finset (Slots j))
    let T := (axisProducts (domain x h k) tag true).filter (fun m => m.Coprime P)
    let α := hardHBBoxAxis (array x j (boxes x h k)) (List.ofFn tag) true
    let β := restricted P (orderedAt y j a) (ThreeLong.axis x h (k a))
    (∀ m ∈ T, x^(1-ν) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2*x^(1-ν) ∧ m.Coprime P) →
    |∑ d ∈ Icc 1 ⌊x^L⌋₊, f d * discrepancy T (fullLevelShortSupport x ν) α β d| ≤ K
theorem single_of_need {x L ν K : ℝ} {f : ArithmeticFunction ℝ} (hN : Need x L ν f K) :
    Single x L ν f K := by
  intro j h k a hh P y tag T α β hT
  have ht := hN j (boxes x h k) (List.ofFn tag) T (ThreeLong.boxes_are_Ioc hh k)
    List.length_ofFn hT
  have he : β = hardHBBoxAxis (array x j (boxes x h k)) (List.ofFn tag) false :=
    (one_axis x h k y P a).symm
  rw [he]
  exact ht
theorem zero_cell {x Y h : ℝ} {j : Fin 6} {k : Slots j → ℕ} (B : Packet)
    (hn : ¬∃ u ∈ domain x h k, hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j (List.ofFn u) ≠ 0) :
    cut x Y B.kernel (fun _ j' l =>
      j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l) = 0 := by
  unfold cut
  apply sum_eq_zero
  intro n _
  apply sum_eq_zero
  intro j' _
  apply sum_eq_zero
  intro l hl
  obtain ⟨_,he,hBox⟩ := @mem_filter _
    (fun l => j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)
    (fun _ => Classical.propDecidable _) _ |>.mp hl
  subst j'
  obtain ⟨u,hu,rfl⟩ := exists_domain_of_forall₂ hBox
  have hz : hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ j (List.ofFn u) = 0 :=
    Classical.byContradiction fun he => hn ⟨u,hu,he⟩
  rw [hz,zero_mul,Complex.ofReal_zero,zero_mul]
theorem single_cell {x Y L h κ K D : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    (hY : Y ∈ Set.Icc x (2*x)) (hh : 0 < h) (ht : 2 ≤ x^(1/2000000:ℝ))
    (hi : hardHBWuInteriorMark x (dummy x)) (hL : L ≤ 8/13)
    {f : ArithmeticFunction ℝ} (hf : BoundedOne f) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hp : PairBound x D)
    (hMat : ∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/3+1/1000000 → Single x L ν f K)
    {j : Fin 6} {k : Slots j → ℕ} (hc : complete x Y (1/3) κ h k) :
    ‖cut x Y (packet x L f).kernel (fun _ j' l =>
        j' = j ∧ List.Forall₂ (fun C n => n ∈ C) (boxes x h k) l)‖ ≤ 20*(K+D) := by
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  let y := ⌊(2*x)^(1/6:ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let b := boxes x h k
  have hlen : b.length = 2*(j.val+1) := by simp only [b,ThreeLong.boxes,List.length_ofFn]
  have hsign : |hardHBOrderedSign j| ≤ 20 := by fin_cases j <;> norm_num [hardHBOrderedSign]
  by_cases hw : ∃ u ∈ domain x h k, hardHBOrderedCoeff y j (List.ofFn u) ≠ 0
  · obtain ⟨u,hu,hc₀⟩ := hw
    by_cases hn : ∃ i : Slots j, Middle x (u i)
    · obtain ⟨a,ha⟩ := hn
      let tag := outside ({a}:Finset (Slots j))
      let T := (axisProducts (domain x h k) tag true).filter (fun m => m.Coprime P)
      obtain ⟨ν,hν,hν',hl',hT,hs⟩ := middle_exact hx hY.1 hY.2 ht (full_of_complete hc) hu ha y
      have he := rectangular_cell hx₀.le hY hi L f j b (List.ofFn tag) hlen hl'
        T (fullLevelShortSupport x ν) hs
      have hm := hMat ν hν hν' j h k a hh hT
      have ha' : hardHBBoxAxis (array x j b) (List.ofFn tag) false =
          restricted P (orderedAt y j a) (ThreeLong.axis x h (k a)) := one_axis x h k y P a
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,ha']
      exact mul_le_mul hsign (hm.trans (le_add_of_nonneg_right hD)) (abs_nonneg _) (by norm_num)
    have hQ : ∀ q ∈ bfiModuli (x^L), 0 < q ∧ (q:ℝ) ≤ x^(8/13:ℝ) ∧ Odd q := by
      intro q hq
      obtain ⟨hs,ho⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hs
      refine ⟨h₁,?_,Nat.coprime_two_right.mp ho⟩
      exact (Nat.cast_le.mpr h₂).trans
        ((Nat.floor_le (by positivity)).trans (rpow_le_rpow_of_exponent_le hx₁.le hL))
    obtain ⟨labels,M,Z,hl',hs,hm⟩ := pair_cell hx hl hY.1 hY.2 hh ht hp
      (bfiModuli (x^L)) f hQ (fun q _ => hf q) hc hu hc₀ hn
    have he := rectangular_cell hx₀.le hY hi L f j b labels hlen hl' M Z hs
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,← odd_sum]
    exact mul_le_mul hsign (hm.trans (le_add_of_nonneg_left hK)) (abs_nonneg _) (by norm_num)
  rw [zero_cell _ hw,norm_zero]
  positivity
end
section
open Real H1LowTail H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open H1Tail.Flow H1Tail.TypeIII
section
theorem front_lambda (hEst : H1ReturnData) (N : ℕ) :
    ∃ D > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ L : ℝ, L ≤ 8/13 →
      ∀ f : ArithmeticFunction ℝ, BoundedOne f → ∀ K : ℝ, 0 ≤ K →
      (∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/3+1/1000000 →
        Single x L ν f (K*x/(log x)^(loss N))) →
      ∀ Y ∈ Set.Icc x (2*x),
        ‖lambdaSum x Y (packet x L f)‖ ≤ (6*5^12*(20*K)+D)*x/(log x)^N := by
  obtain ⟨C,hC,hAt⟩ := (priority_bound (hEst := hEst)) N 0 (K₀ := 1) zero_lt_one
  obtain ⟨B,hB,hPrefix⟩ := mesh_bound
    PrimeBox.κ_pos (PrimeBox.κ_max.trans (by norm_num)) (C₀ := 1) zero_le_one N 0
  obtain ⟨P,hP,hpair⟩ := (eventually_pair (hEst := hEst)) (loss N)
  refine ⟨6*5^12*(20*P)+B+C,by positivity,?_⟩
  filter_upwards [hAt,hPrefix,hpair,eventually_interior,(tendsto_rpow_atTop
    (show (0:ℝ) < 1/2000000 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop (32:ℝ),tendsto_log_atTop.eventually_gt_atTop (1:ℝ)]
    with x hAt hPrefix hpair hi hShort hx hlog
  intro L hL f hf K hK hMat Y hY
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hl := log_pos hx₁
  let W := packet x L f
  have hd (p : ℕ × ℕ) (hp : p ∈ W.W) := packet_data hx₁ hL hf p hp
  have hr (p : ℕ × ℕ) (hp : p ∈ W.W) : ((p.1*p.2:ℕ):ℝ) ≤ 4*x :=
    ((Nat.cast_le.mpr (hd p hp).2.1).trans (Nat.floor_le hx₀.le)).trans (by linarith only [hx])
  have ht := hAt Y (1/3) PrimeBox.κ L W.r W.W W.c hY.1 hY.2 (by norm_num)
    (by norm_num) (by linarith only [hL]) (by rw [one_mul]; exact packet_card x L hx₀.le f)
    (fun p hp => ⟨(hd p hp).1,(hd p hp).2.2.1,hr p hp,by
      rw [pow_zero,one_mul]; exact (hd p hp).2.2.2⟩)
  rw [prefix_split hx hY.1 hY.2 _ PrimeBox.κ]
  have hsel : ‖cut x Y W.kernel (selection x (1/3) PrimeBox.κ)‖ ≤
      (6*5^12*(20*(K+P))+B)*x/(log x)^N := by
    refine hPrefix Y (1/3) W (20*(K+P)) hY.1 hY.2 le_rfl (by norm_num) (by positivity) ?_ ?_
    · exact fun p hp => ⟨(hd p hp).1,hr p hp,by rw [pow_zero,one_mul]; exact (hd p hp).2.2.2⟩
    intro j k hComplete hDom
    let step := ((log x)^(hardAssemblyFixedSavingDepth N 12 0 12+2))⁻¹
    have hh : 0 < step := by unfold step; positivity
    have hcell := single_cell (by linarith only [hx] : 2 ≤ x) hlog hY hh hShort hi hL hf
      (by positivity : 0 ≤ K*x/(log x)^(loss N)) (by positivity) hpair hMat hComplete
    exact hcell.trans_eq (by unfold loss; ring)
  exact (norm_add_le _ _).trans ((add_le_add hsel ht).trans_eq (by ring))
end
end
section
open Real H1LowTail H1Transfer H1ShellCounts H1Head H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
section
theorem front_centered (hEst : H1ReturnData) {K : ℝ} (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ L : ℝ, L ≤ 8/13 →
      ∀ f : ArithmeticFunction ℝ, BoundedOne f →
      (∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/3+1/1000000 →
        Single x L ν f (K*x/(log x)^(loss 3))) →
      |bfiPrimeCentered (x^L) x f| ≤ δ * countScale x := by
  obtain ⟨D,hD,hAt⟩ := (front_lambda (hEst := hEst)) 3
  obtain ⟨G,hG,hReturn⟩ := hardHBPrimeCountingError_norm_le_of_lambdaPrefixes 0
  let C := 6*5^12*(20*K)+D
  have hC : 0 ≤ C := by unfold C; positivity
  have hbudget := eventually_hardHBWuInteriorPrimeBound_le_countScale
    (ε := 0) hC hG.le hδ
  filter_upwards [hAt,threshold,hbudget,eventually_interior,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with x hAt hZ hb hi hx hl
  intro L hL f hf he
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hL₀ := log_pos hx₁
  have hY : x ≤ 2*x := by linarith only [hx]
  let B := packet x L f
  let R := ⌊x⌋₊
  let N := ⌊2*x⌋₊
  let D' := C*x/(log x)^3
  have hD' : 0 ≤ D' := by unfold D'; positivity
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hx)
  have hRN : R ≤ N := Nat.floor_mono hY
  have hLambda := hAt L hL f hf K hK he
  have hcount : ‖hardHBPrimeCountingError (Ioc R N) B.W B.c (gate B.r)‖ ≤
        (D'+G*1*(N:ℝ)^(3/4:ℝ))/log (R:ℝ) := by
    refine hReturn hR hRN B.W B.c (gate B.r) (roughSiftingThreshold x) 1 D'
      hZ zero_le_one hD' ?_ ?_ ?_
    · intro p hp
      exact ⟨(packet_data hx₁ hL hf p hp).1,(packet_data hx₁ hL hf p hp).2.1⟩
    · intro p hp
      rw [pow_zero,one_mul]
      exact (packet_data hx₁ hL hf p hp).2.2.2
    intro u hu
    by_cases hh : R < u
    · have hxu : x ≤ (u : ℝ) := ((Nat.floor_lt hx₀.le).mp hh).le
      have huY : (u : ℝ) ≤ 2*x :=
        (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
      simpa only [lambdaSum,Nat.floor_natCast] using hLambda (u : ℝ) ⟨hxu,huY⟩
    · have huR : u = R := le_antisymm (not_lt.mp hh) (mem_Icc.mp hu).1
      subst u
      simp only [Ioc_self,hardHBPrimeWeightedError,sum_empty,norm_zero]
      exact hD'
  have hz := hb 0 le_rfl (mul_nonneg (div_nonneg hδ.le
    (by have := log_pos (by norm_num : (1 : ℝ) < 2); positivity))
    (div_nonneg hx₀.le (sq_nonneg _)))
  simp only [inv_zero,zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,exp_zero,add_zero] at hz
  have hn : 1 ≤ (3+1/log 2)*log x := one_le_mul_of_one_le_of_one_le
    (by have h := log_pos (by norm_num : (1:ℝ)<2); linarith only [show 0 < 1/log 2 by positivity]) hl
  rw [← Real.norm_eq_abs,← Complex.norm_real,← packet_count hx₀.le hi]
  exact (le_mul_of_one_le_left (norm_nonneg _) hn).trans
    ((mul_le_mul_of_nonneg_left hcount (zero_le_one.trans hn)).trans hz)
end
end
end H1Tail.TypeIII.FreePair
end
end

open Filter Real Finset
open scoped Classical BigOperators Topology ArithmeticFunction.zeta

set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H4_R1.H2 := by
  intro rect hprod
  let ev_hEst : H1ReturnData := ⟨rect,hprod⟩
  dsimp only
  intro K hK r hr
  filter_upwards [(H1Tail.TypeIII.Unmarked.eventually_centered (hEst := ev_hEst)) hK hr,
    (H1Tail.TypeIII.FreePair.front_centered (hEst := ev_hEst)) hK hr] with x hu hf
  intro t ht w hw b hb
  cases b
  · exact hu t ht w hw hb
  · exact hf t ht w hw (fun v hv hv' => H1Tail.TypeIII.FreePair.single_of_need (hb v hv hv'))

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
