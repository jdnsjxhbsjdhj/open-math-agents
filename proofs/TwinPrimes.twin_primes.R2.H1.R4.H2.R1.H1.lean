import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1
import Mathlib
/-!
Convert the weighted BV input both to prime counting and to a bounded-weight prime shell.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Real Finset
open scoped Classical Topology BigOperators
structure H1WeightedSource : Prop where
  weighted : ∀ t : ℝ, t < 1/2 → ∀ A : ℝ, 1 ≤ A → ∃ C > (0:ℝ), ∀ {X : ℝ}, 3 ≤ X →
        (∑ q ∈ Icc 1 ⌊X^t⌋₊, ⨆ a : (ZMod q)ˣ, ⨆ y : Fin (⌊X⌋₊+1),
          |(∑ n ∈ Icc 1 y.val, if (a:ZMod q)=(n:ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
            (∑ n ∈ Icc 1 y.val, ArithmeticFunction.vonMangoldt n)/(q.totient:ℝ)|) ≤
          C*(X/(log X)^A)
end
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1ShellCounts
end H1ShellCounts
namespace H1Transfer
end H1Transfer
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
variable {q : ℕ} [NeZero q]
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
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- PrimeNumberTheoremAnd.Defs -/
section
section
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊
end
end
/- BombieriVinogradov.Definitions.PrimeCounting -/
section
section
noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard
namespace BombieriVinogradov
noncomputable def primeCounting (x : ℝ) : ℝ :=
  pi x
end BombieriVinogradov
end
end
/- BombieriVinogradov.Definitions.WeightedBombieriVinogradov -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt
noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.Definitions -/
section
namespace BombieriVinogradov.PrimeCountingConversion
noncomputable def thetaGlobalNat (N : Nat) : Real :=
  Finset.sum (Finset.Icc 1 N) (fun n => if n.Prime then Real.log (n : Real) else 0)
noncomputable def thetaProgressionNat (N q : Nat) (a : ZMod q) : Real :=
  Finset.sum (Finset.Icc 1 N)
    (fun n : Nat => if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)
def primeProgressionNat (N q : Nat) (a : ZMod q) : Nat :=
  ((Finset.Icc 1 N).filter (fun n : Nat => And n.Prime ((n : ZMod q) = a))).card
def primeGlobalNat (N : Nat) : Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)
noncomputable def centeredThetaCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
    (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeCountBridge -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeGlobalNat_eq_primeCounting (N : Nat) :
    primeGlobalNat N = N.primeCounting := by
  unfold primeGlobalNat
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primesLE.card :=
      congrArg Finset.card (Nat.primesLE_eq_filter_Icc_one N).symm
    _ = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
theorem primeProgressionNat_eq_primeCountingZMod {x : Real} (hx : 0 <= x)
    (q : Nat) (a : ZMod q) :
    primeProgressionNat (Nat.floor x) q a = Real.primeCountingZMod x q a := by
  let S : Set Nat := {n | And n.Prime (And ((n : ZMod q) = a) ((n : Real) <= x))}
  have hSubset : S <= Set.Iic (Nat.floor x) := by
    intro n hn
    exact Nat.le_floor hn.2.2
  have hFinite : S.Finite := (Set.finite_Iic (Nat.floor x)).subset hSubset
  have hSet : {n : Nat | And n.Prime
      (And ((n : ZMod q) = a) ((n : Real) <= x))} = S := by rfl
  unfold Real.primeCountingZMod
  rw [hSet, Set.ncard_eq_toFinset_card S hFinite]
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext n
  rw [hFinite.mem_toFinset]
  apply Iff.intro
  case mp =>
    intro hn
    have hData := Finset.mem_filter.mp hn
    have hRange := Finset.mem_Icc.mp hData.1
    have hnCast : (n : Real) <= (Nat.floor x : Real) := Nat.cast_le.mpr hRange.2
    exact And.intro hData.2.1
      (And.intro hData.2.2 (hnCast.trans (Nat.floor_le hx)))
  case mpr =>
    intro hn
    have hUpper : n <= Nat.floor x := Nat.le_floor hn.2.2
    exact Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hn.1.one_le hUpper))
        (And.intro hn.1 hn.2.1))
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Definitions.Statement -/
section
section
open Finset _root_.Nat Real
def BombieriVinogradov : Prop :=
  ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ theta⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |((Real.primeCountingZMod x q a : ℝ) - pi x / q.totient : ℝ)| ≤
          c * x / x.log ^ A
namespace BombieriVinogradov
noncomputable def primeDiscrepancy (x : Real) (q : Nat) (a : (ZMod q)ˣ) : Real :=
  |(Real.primeCountingZMod x q a : Real) - primeCounting x / q.totient|
noncomputable def maxPrimeDiscrepancy (x : Real) (q : Nat) : Real :=
  ⨆ a : (ZMod q)ˣ, primeDiscrepancy x q a
noncomputable def averagePrimeDiscrepancy (x theta : Real) : Real :=
  ∑ q ∈ Icc (1 : Nat) ⌊x ^ theta⌋₊, maxPrimeDiscrepancy x q
def Statement : Prop :=
  _root_.BombieriVinogradov
theorem statement_iff_average : Statement ↔
    ∀ theta < (1 / 2 : Real), ∀ A ≥ (1 : Real), ∃ c > (0 : Real), ∀ x ≥ (3 : Real),
      averagePrimeDiscrepancy x theta ≤ c * x / x.log ^ A := by
  rfl
end BombieriVinogradov
end
end
/- BombieriVinogradov.Definitions.WeightedDiscrepancy -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))
noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.FiniteAbelSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogReciprocalAbel -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_div_log_eq_abel (F : Nat -> Real) {N : Nat}
    (hN : 2 <= N) (hOne : F 1 = 0) :
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : Real)) hN
  have hInitial : Finset.sum (Finset.Icc 1 2) F = F 2 := by
    norm_num [Finset.sum_Icc_succ_top, hOne]
  have hIntervals : Finset.Icc 2 N = insert 2 (Finset.Ioc 2 N) :=
    (Finset.Ioc_insert_left hN).symm
  calc
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
        F 2 / Real.log ((2 : Nat) : Real) +
          Finset.sum (Finset.Ioc 2 N) (fun n => F n / Real.log (n : Real)) := by
      rw [hIntervals, Finset.sum_insert]
      simp
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        Finset.sum (Finset.Ioc 2 N) (fun n => F n * (1 / Real.log (n : Real))) := by
      apply congrArg (fun z : Real => F 2 / Real.log ((2 : Nat) : Real) + z)
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        (Finset.sum (Finset.Icc 1 N) F * (1 / Real.log (N : Real)) -
          Finset.sum (Finset.Icc 1 2) F * (1 / Real.log ((2 : Nat) : Real)) +
            Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) := by
      congr 1
      simpa only [Nat.cast_add, Nat.cast_one] using hAbel
    _ = Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      rw [hInitial]
      ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogReciprocalAbelBound -/
section
namespace BombieriVinogradov.RealAnalysis
theorem log_reciprocal_difference_nonneg {k : Nat} (hk : 2 <= k) :
    0 <= 1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1) := by
  have hkPos : (0 : Real) < (k : Real) := by positivity
  have hLogPos : 0 < Real.log (k : Real) := Real.log_pos (by
    have hkCast : (2 : Real) <= (k : Real) := Nat.cast_le.mpr hk
    linarith)
  have hLogLe : Real.log (k : Real) <= Real.log ((k : Real) + 1) :=
    Real.log_le_log hkPos (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hLogPos hLogLe)
theorem sum_log_reciprocal_differences {N : Nat} (hN : 2 <= N) :
    Finset.sum (Finset.Ico 2 N) (fun k =>
      1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) =
        1 / Real.log (2 : Real) - 1 / Real.log (N : Real) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
theorem abs_sum_Icc_div_log_le (F : Nat -> Real) {N : Nat} {D : Real}
    (hN : 2 <= N) (hOne : F 1 = 0)
    (hBound : forall k : Nat, 1 <= k -> k <= N ->
      abs (Finset.sum (Finset.Icc 1 k) F) <= D) :
    abs (Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real))) <=
      D / Real.log (2 : Real) := by
  have hLogN : 0 < Real.log (N : Real) := Real.log_pos (by
    have hNCast : (2 : Real) <= (N : Real) := Nat.cast_le.mpr hN
    linarith)
  rw [sum_Icc_div_log_eq_abel F hN hOne]
  calc
    abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
      abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real)) +
        abs (Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
      abs_add_le _ _
    _ <= D / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      exact add_le_add (by
        rw [abs_div, abs_of_pos hLogN]
        exact div_le_div_of_nonneg_right
          (hBound N (by linarith) (le_refl N)) hLogN.le) (by
        calc
          abs (Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
            Finset.sum (Finset.Ico 2 N) (fun k =>
              abs (Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
              Finset.abs_sum_le_sum_abs _ _
          _ <= Finset.sum (Finset.Ico 2 N) (fun k =>
              D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkData := Finset.mem_Ico.mp hk
            have hDiff := log_reciprocal_difference_nonneg hkData.1
            rw [abs_mul, abs_of_nonneg hDiff]
            exact mul_le_mul_of_nonneg_right
              (hBound k (by linarith) hkData.2.le) hDiff)
    _ = D / Real.log (2 : Real) := by
      rw [show Finset.sum (Finset.Ico 2 N) (fun k =>
        D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) =
          D * Finset.sum (Finset.Ico 2 N) (fun k =>
            1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) by
              exact (Finset.mul_sum _ _ _).symm,
        sum_log_reciprocal_differences hN]
      ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredCoefficientSums -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem sum_centeredThetaCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredThetaCoefficient n q a) =
      thetaProgressionNat N q a - thetaGlobalNat N / (q.totient : Real) := by
  unfold centeredThetaCoefficient thetaProgressionNat thetaGlobalNat
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem centeredThetaCoefficient_one (q : Nat) (a : ZMod q) :
    centeredThetaCoefficient 1 q a = 0 := by
  simp [centeredThetaCoefficient]
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeLogGlobal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_globalPrimeLog_div_log (N : Nat) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      (primeGlobalNat N : Real) := by
  have hSets : (Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        if n.Prime then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    case pos => simp [h]
    case neg => simp [h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter Nat.Prime).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card : Real) := by rw [hSets]
    _ = (primeGlobalNat N : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeLogProgression -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_progressionPrimeLog_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = (primeProgressionNat N q a : Real) := by
  let P : Nat -> Prop := fun n => And n.Prime ((n : ZMod q) = a)
  have hSets : (Finset.Icc 2 N).filter P = (Finset.Icc 1 N).filter P := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.1.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = Finset.sum (Finset.Icc 2 N) (fun n =>
      if P n then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : P n
    case pos => simp [P, h]
    case neg => simp [P, h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter P)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter P) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2.1
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter P).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter P).card : Real) := by rw [hSets]
    _ = (primeProgressionNat N q a : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredPrimeLog -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredTheta_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N)
      (fun n => centeredThetaCoefficient n q a / Real.log (n : Real)) =
      (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
  unfold centeredThetaCoefficient
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
          (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)) /
            Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real) -
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) -
      Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by rw [Finset.sum_sub_distrib]
    _ = (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
      rw [show Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) =
        Finset.sum (Finset.Icc 2 N) (fun n =>
          (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
            (q.totient : Real) from by rw [Finset.sum_div],
        sum_progressionPrimeLog_div_log a, sum_globalPrimeLog_div_log N]
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredPsiMax -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a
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
theorem progression_primePower_error_bounds (N q : Nat) (a : ZMod q) :
    And (0 <= WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a)
      (WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
        WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) := by
  have hProgression : WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiProgression thetaProgressionNat
    calc
      Finset.sum (Finset.Icc 1 N)
          (fun n => if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
          Finset.sum (Finset.Icc 1 N) (fun n =>
            if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
            (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, eq_comm]
        case neg => simp [hp, eq_comm]
  have hGlobal : WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiGlobal thetaGlobalNat
    calc
      Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt -
          Finset.sum (Finset.Icc 1 N)
            (fun n => if n.Prime then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          ArithmeticFunction.vonMangoldt n -
            (if n.Prime then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
        case neg => simp [hp]
  rw [hProgression, hGlobal]
  refine And.intro (Finset.sum_nonneg (fun n hn => by
    split <;> positivity)) ?_
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  case pos => simp [hp]
  case neg =>
    by_cases ha : a = (n : ZMod q)
    case pos => simp [hp, ha]
    case neg => simp [hp, ha, ArithmeticFunction.vonMangoldt_nonneg]
theorem progression_primePower_error_le {N q : Nat} (a : ZMod q) (hN : 1 <= N) :
    WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
      2 * Real.sqrt (N : Real) * Real.log (N : Real) := by
  have hGlobal := (progression_primePower_error_bounds N q a).2
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta] at hGlobal
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact hGlobal.trans (Chebyshev.psi_sub_theta_le hNReal)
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
/- BombieriVinogradov.Proof.PrimeCountingConversion.ThetaPrefixBound -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredThetaCoefficient_le {X : Real} {q N : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q)
    (hN : 1 <= N) (hNX : N <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 N)
      (fun n => centeredThetaCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X := by
  have hXPos : 0 < X := by linarith
  have hNPos : (0 : Real) < (N : Real) := by
    have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
    have hNOne : (1 : Real) <= (N : Real) := by
      simpa only [Nat.cast_one] using hNRaw
    linarith
  have hNXCast : (N : Real) <= X := by
    have hFloorCast : (N : Real) <= (Nat.floor X : Real) := Nat.cast_le.mpr hNX
    exact hFloorCast.trans (Nat.floor_le hXPos.le)
  have hErrorScale :
      2 * Real.sqrt (N : Real) * Real.log (N : Real) <=
        2 * Real.sqrt X * Real.log X := by
    gcongr
  have hProgression := progression_primePower_error_bounds N q (a : ZMod q)
  have hProgressionX := (progression_primePower_error_le (a : ZMod q) hN).trans hErrorScale
  have hGlobal := global_primePower_error_bounds hN
  have hGlobalX := hGlobal.2.trans hErrorScale
  have hPhiNat : 1 <= q.totient :=
    Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hPhiRaw : (((1 : Nat) : Real) <= (q.totient : Real)) := Nat.cast_le.mpr hPhiNat
  have hPhiOne : (1 : Real) <= (q.totient : Real) := by
    simpa only [Nat.cast_one] using hPhiRaw
  have hPhiPos : (0 : Real) < (q.totient : Real) := by linarith
  have hGlobalDiv :
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) <=
        2 * Real.sqrt X * Real.log X :=
    (div_le_self hGlobal.1 hPhiOne).trans hGlobalX
  have hPsi := abs_sum_centeredPsiCoefficient_le_maximal (X := X)
    (q := q) a hNX
  rw [sum_centeredThetaCoefficient]
  rw [sum_centeredPsiCoefficient] at hPsi
  have hRelation : thetaProgressionNat N q (a : ZMod q) -
      thetaGlobalNat N / (q.totient : Real) =
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q)) +
        (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) := by ring
  rw [hRelation]
  have hAbs : abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real)) <=
      abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real) := by
    calc
      _ <= abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := abs_add_le _ _
      _ <= (abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
        abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := by
        exact add_le_add (abs_sub _ _) (le_refl _)
      _ = _ := by
        rw [abs_of_nonneg hProgression.1, abs_div, abs_of_nonneg hGlobal.1,
          abs_of_pos hPhiPos]
  linarith
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeNatDiscrepancy -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeNatDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    abs ((primeProgressionNat (Nat.floor X) q (a : ZMod q) : Real) -
      (primeGlobalNat (Nat.floor X) : Real) / (q.totient : Real)) <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hTwoThree : (2 : Real) <= 3 := by norm_num
  have hFloor : 2 <= Nat.floor X := Nat.le_floor (hTwoThree.trans hX)
  rw [Eq.symm (sum_centeredTheta_div_log (N := Nat.floor X)
    (q := q) (a : ZMod q))]
  exact RealAnalysis.abs_sum_Icc_div_log_le
    (fun n => centeredThetaCoefficient n q (a : ZMod q)) hFloor
    (centeredThetaCoefficient_one q (a : ZMod q)) (by
      intro k hk hkFloor
      exact abs_sum_centeredThetaCoefficient_le a hX hq hk hkFloor)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Pointwise -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    primeDiscrepancy X q a <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hXNonneg : 0 <= X := le_trans (by norm_num) hX
  have hBound := primeNatDiscrepancy_le a hX hq
  rw [primeProgressionNat_eq_primeCountingZMod hXNonneg q (a : ZMod q),
    primeGlobalNat_eq_primeCounting] at hBound
  simpa only [primeDiscrepancy, primeCounting, pi] using hBound
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Maximal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem maxPrimeDiscrepancy_le {X : Real} {q : Nat}
    (hX : 3 <= X) (hq : 1 <= q) :
    maxPrimeDiscrepancy X q <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  unfold maxPrimeDiscrepancy
  apply ciSup_le
  intro a
  exact primeDiscrepancy_le a hX hq
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Average -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_maxPrimeDiscrepancy_le {X : Real} (Q : Nat) (hX : 3 <= X) :
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q : Real) * (4 * Real.sqrt X * Real.log X)) / Real.log (2 : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
            4 * Real.sqrt X * Real.log X) / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxPrimeDiscrepancy_le hX (Finset.mem_Icc.mp hq).1
    _ = Finset.sum (Finset.Icc 1 Q) (fun q =>
        WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
          4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
      rw [Finset.sum_div]
    _ = (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q : Real) * (4 * Real.sqrt X * Real.log X)) /
          Real.log (2 : Real) := by
      unfold WeightedBombieriVinogradov.averageWeightedDiscrepancy
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
theorem averagePrimeDiscrepancy_le {X theta : Real} (hX : 3 <= X) :
    averagePrimeDiscrepancy X theta <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X)) / Real.log (2 : Real) := by
  unfold averagePrimeDiscrepancy
  exact sum_maxPrimeDiscrepancy_le (Nat.floor (X ^ theta)) hX
end BombieriVinogradov.PrimeCountingConversion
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
/- BombieriVinogradov.Helpers.RealAnalysis.RpowSavingTransfer -/
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le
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
/- BombieriVinogradov.Helpers.RealAnalysis.LogarithmicAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.PowerFloorCutoff -/
section
namespace BombieriVinogradov.RealAnalysis
theorem floor_rpow_le_self {X theta : Real} (hX : 1 <= X) (hTheta : theta <= 1) :
    (Nat.floor (X ^ theta) : Real) <= X := by
  calc
    (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
      Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hX) theta)
    _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hTheta
    _ = X := Real.rpow_one X
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.EndpointMonotonicity -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem maximalWeightedDiscrepancy_nonneg (X : Real) (q : Nat) :
    0 <= maximalWeightedDiscrepancy X q := by
  unfold maximalWeightedDiscrepancy
  let F : Units (ZMod q) -> Real := fun a =>
    iSup (fun z : Fin (Nat.floor X + 1) =>
      abs (psiProgression z.val q (a : ZMod q) -
        psiGlobal z.val / (q.totient : Real)))
  change 0 <= iSup F
  let H : Fin (Nat.floor X + 1) -> Real := fun z =>
    abs (psiProgression z.val q (1 : ZMod q) -
      psiGlobal z.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) := Fin.last (Nat.floor X)
  have hAbs : 0 <= H y := by
    dsimp [H]
    exact abs_nonneg _
  have hH : 0 <= iSup H :=
    hAbs.trans (le_ciSup (Set.finite_range H).bddAbove y)
  have hFH : F 1 = iSup H := by rfl
  calc
    0 <= iSup H := hH
    _ = F 1 := hFH.symm
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove 1
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Main -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem weighted_bombieri_vinogradov (hEst : H1WeightedSource)
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C) (forall {X : Real}, 3 <= X ->
      averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
        C * (X / (Real.log X) ^ A)) :=
  hEst.weighted theta hTheta A hA
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.BoundedLogRescaling -/
section
namespace BombieriVinogradov.RealAnalysis
theorem bounded_log_rescaling {X T A K : Real}
    (hX : 3 <= X) (hXT : X <= T) (hA : 1 <= A) (hK : 0 <= K) :
    K <= ((K + 1) * (Real.log T) ^ A) *
      (X / (Real.log X) ^ A) := by
  have hXPos : 0 < X := by linarith
  have hTPos : 0 < T := hXPos.trans_le hXT
  have hXOne : 1 <= X := by linarith
  have hLogXOne : 1 <= Real.log X := by
    have hLogThree : 1 <= Real.log (3 : Real) := by
      rw [Real.le_log_iff_exp_le (by linarith : (0 : Real) < 3)]
      exact Real.exp_one_lt_three.le
    exact hLogThree.trans (Real.log_le_log (by linarith) hX)
  have hLogOrder : Real.log X <= Real.log T :=
    Real.log_le_log hXPos hXT
  have hPower : (Real.log X) ^ A <= (Real.log T) ^ A :=
    Real.rpow_le_rpow (by linarith) hLogOrder (by linarith)
  have hPowerPos : 0 < (Real.log X) ^ A :=
    Real.rpow_pos_of_pos (by linarith) A
  have hProduct :
      (Real.log X) ^ A <= (Real.log T) ^ A * X := by
    calc
      (Real.log X) ^ A = (Real.log X) ^ A * 1 := by ring
      _ <= (Real.log T) ^ A * X :=
        mul_le_mul hPower hXOne (by linarith)
          (Real.rpow_nonneg (by linarith) A)
  have hScale :
      1 <= (Real.log T) ^ A * (X / (Real.log X) ^ A) := by
    apply le_of_mul_le_mul_right
    case a0 => exact hPowerPos
    case bc =>
      calc
        1 * (Real.log X) ^ A = (Real.log X) ^ A := by ring
        _ <= (Real.log T) ^ A * X := hProduct
        _ = ((Real.log T) ^ A * (X / (Real.log X) ^ A)) *
            (Real.log X) ^ A := by field_simp
  calc
    K <= K + 1 := by linarith
    _ = (K + 1) * 1 := by ring
    _ <= (K + 1) *
        ((Real.log T) ^ A * (X / (Real.log X) ^ A)) :=
      mul_le_mul_of_nonneg_left hScale (by linarith)
    _ = ((K + 1) * (Real.log T) ^ A) *
        (X / (Real.log X) ^ A) := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerEventual -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem eventually_primePowerMeanError
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) :
    Filter.Eventually (fun X : Real =>
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A)) Filter.atTop := by
  let delta : Real := 1 / 2 - theta
  have hDelta : 0 < delta := by
    dsimp [delta]
    linarith
  have hSaving :=
    RealAnalysis.eventually_log_rpow_le_rpow (A + 1) hDelta
  have hLarge := Filter.eventually_ge_atTop (Real.exp (4 : Real))
  refine (hSaving.and hLarge).mono ?_
  intro X h
  have hX : Real.exp (4 : Real) <= X := h.2
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hXOne : 1 <= X :=
    (Real.one_le_exp (show (0 : Real) <= 4 by positivity)).trans hX
  have hLogFour : 4 <= Real.log X :=
    (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hCutoff : (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
    Nat.floor_le (Real.rpow_nonneg hXPos.le theta)
  have hTransfer :
      X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real) <=
        X / (Real.log X) ^ A :=
    RealAnalysis.rpow_mul_rpow_le_div_of_saving hXOne hLogOne h.1
      (by linarith) (by dsimp [delta]; linarith)
  calc
    (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <=
      X ^ theta * (4 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_right hCutoff (by positivity)
    _ = 4 * (X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hXPos theta (1 / 2),
        Real.rpow_one]
      ring
    _ <= 4 * (X / (Real.log X) ^ A) :=
      mul_le_mul_of_nonneg_left hTransfer (by positivity)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerGlobal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primePowerMeanError_global
    (theta : Real) (hTheta : theta < 1 / 2)
    (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C) (forall {X : Real}, 3 <= X ->
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        C * (X / (Real.log X) ^ A)) := by
  have hEventually := eventually_primePowerMeanError theta hTheta A
  choose M hTail using Filter.eventually_atTop.mp hEventually
  let T : Real := max 3 M
  let K : Real := T * (4 * Real.sqrt T * Real.log T)
  let Cb : Real := (K + 1) * (Real.log T) ^ A
  have hMT : M <= T := le_max_right 3 M
  have hThreeT : 3 <= T := le_max_left 3 M
  have hTPos : 0 < T := by linarith
  have hLogTPos : 0 < Real.log T := Real.log_pos (by linarith)
  have hK : 0 <= K := by
    dsimp [K]
    positivity
  have hCb : 0 < Cb := by
    dsimp [Cb]
    positivity
  refine Exists.intro (4 + Cb) (And.intro (by positivity) ?_)
  intro X hX
  have hXPos : 0 < X := by linarith
  have hXOne : 1 <= X := by linarith
  have hLogXPos : 0 < Real.log X := Real.log_pos (by linarith)
  have hScaleNonneg : 0 <= X / (Real.log X) ^ A :=
    div_nonneg hXPos.le (Real.rpow_nonneg hLogXPos.le A)
  by_cases hLarge : T <= X
  case pos =>
    have hEvent := hTail X (hMT.trans hLarge)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A) := hEvent
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
  case neg =>
    have hXT : X <= T := (lt_of_not_ge hLarge).le
    have hThetaOne : theta <= 1 := by linarith
    have hCutoffX : (Nat.floor (X ^ theta) : Real) <= X :=
      RealAnalysis.floor_rpow_le_self hXOne hThetaOne
    have hCutoffT : (Nat.floor (X ^ theta) : Real) <= T :=
      hCutoffX.trans hXT
    have hLogOrder : Real.log X <= Real.log T :=
      Real.log_le_log hXPos hXT
    have hFourSqrt : 4 * Real.sqrt X <= 4 * Real.sqrt T :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXT) (by positivity)
    have hInner : 4 * Real.sqrt X * Real.log X <=
        4 * Real.sqrt T * Real.log T :=
      mul_le_mul hFourSqrt hLogOrder (Real.log_nonneg hXOne) (by positivity)
    have hBound : (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <= K := by
      dsimp [K]
      exact mul_le_mul hCutoffT hInner (by positivity) (by linarith)
    have hRescale : K <= Cb * (X / (Real.log X) ^ A) := by
      simpa only [Cb] using
        (RealAnalysis.bounded_log_rescaling hX hXT hA hK)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        Cb * (X / (Real.log X) ^ A) := hBound.trans hRescale
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Main -/
section
namespace BombieriVinogradov.PrimeCountingConversion
section
theorem weighted_to_prime_counting (hEst : H1WeightedSource) : Statement := by
  rw [statement_iff_average]
  intro theta hTheta A hA
  choose Cw hCw hWeighted using
    WeightedBombieriVinogradov.weighted_bombieri_vinogradov hEst
      theta hTheta A hA
  choose Cp hCp hPrimePower using
    primePowerMeanError_global theta hTheta A hA
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  let C : Real := (Cw + Cp) / Real.log (2 : Real)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hC ?_)
  intro X hX
  have hWeightedX := hWeighted hX
  have hPrimePowerX := hPrimePower hX
  have hAverage :=
    averagePrimeDiscrepancy_le (theta := theta) hX
  have hNumerator :
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
      (Cw + Cp) * (X / (Real.log X) ^ A) := by
    calc
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta) : Real) *
            (4 * Real.sqrt X * Real.log X) <=
        Cw * (X / (Real.log X) ^ A) +
          Cp * (X / (Real.log X) ^ A) :=
            add_le_add hWeightedX hPrimePowerX
      _ = (Cw + Cp) * (X / (Real.log X) ^ A) := by ring
  calc
    averagePrimeDiscrepancy X theta <=
        (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta) : Real) *
            (4 * Real.sqrt X * Real.log X)) /
              Real.log (2 : Real) := hAverage
    _ <= ((Cw + Cp) * (X / (Real.log X) ^ A)) /
        Real.log (2 : Real) :=
      div_le_div_of_nonneg_right hNumerator hLogTwo.le
    _ = C * X / (Real.log X) ^ A := by
      dsimp [C]
      ring
end
end BombieriVinogradov.PrimeCountingConversion
end
/- Solution -/
section
namespace BombieriVinogradov
section
theorem bombieriVinogradov (hEst : H1WeightedSource) : _root_.BombieriVinogradov := by
  exact PrimeCountingConversion.weighted_to_prime_counting hEst
end
end BombieriVinogradov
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
/- H1BFIEndpoints -/
section
open ArithmeticFunction Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov
namespace H1Transfer
noncomputable section
def bfiModuli (Q : ℝ) : Finset ℕ := (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)
def bfiPsiCentered (Q y : ℝ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ bfiModuli Q,
    w d * (psiProgression ⌊y⌋₊ d (-2) - psiGlobal ⌊y⌋₊/(d.totient : ℝ))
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
/- H1HeadBV -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Head.BV
noncomputable section
def BoundedWeight (w : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne w
theorem abs_bfiTotientWeight_le {Q y : ℝ} {w : ArithmeticFunction ℝ}
    (hw : BoundedWeight w Q) (hQy : Q ≤ y) (hy : 1 ≤ log y) :
    |∑ d ∈ bfiModuli Q, w d/(d.totient : ℝ)| ≤ 4*(log y)^2 := by
  have hT : (1 : ℕ) ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hw.1)
  have hT₁ : (1 : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hT
  have hlog : log (⌊Q⌋₊ : ℝ) ≤ log y :=
    log_le_log (by linarith) ((Nat.floor_le (by linarith [hw.1])).trans hQy)
  calc
    _ ≤ ∑ d ∈ bfiModuli Q, |w d/(d.totient : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ bfiModuli Q, 1/(d.totient : ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d.totient : 0 ≤ (d.totient : ℝ))]
      exact div_le_div_of_nonneg_right (hw.2 d) (Nat.cast_nonneg _)
    _ ≤ ∑ d ∈ Icc 1 ⌊Q⌋₊, 1/(d.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (1+log (⌊Q⌋₊ : ℝ))^2 := BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq _
    _ ≤ (2*log y)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = _ := by ring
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
def bfiThetaCentered (Q y : ℝ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ bfiModuli Q,
    w d * (thetaProgressionNat ⌊y⌋₊ d (-2) - thetaGlobalNat ⌊y⌋₊/(d.totient : ℝ))
private def higherPowerMass (n : ℕ) : ℝ :=
  vonMangoldt n - (if n.Prime then log (n : ℝ) else 0)
private theorem higherPowerMass_nonneg (n : ℕ) : 0 ≤ higherPowerMass n := by
  by_cases h : n.Prime
  · simp [higherPowerMass, h, vonMangoldt_apply_prime]
  · simpa only [higherPowerMass, if_neg h, sub_zero] using (vonMangoldt_nonneg (n := n))
private theorem sum_higherPowerMass (N : ℕ) :
    ∑ n ∈ Icc 1 N, higherPowerMass n = psiGlobal N - thetaGlobalNat N := by
  simp only [higherPowerMass, sum_sub_distrib, psiGlobal, thetaGlobalNat]
private theorem bfiCoefficient_power_difference (n d : ℕ) :
    centeredPsiCoefficient n d (-2) - centeredThetaCoefficient n d (-2) =
      higherPowerMass n * ((if d ∣ n+2 then 1 else 0) - (d.totient : ℝ)⁻¹) := by
  have hrev : (n : ZMod d) = (-2 : ZMod d) ↔ d ∣ n+2 :=
    eq_comm.trans (bfiResidue_iff_dvd d n)
  unfold centeredPsiCoefficient centeredThetaCoefficient higherPowerMass
  simp only [bfiResidue_iff_dvd, hrev]
  by_cases hp : n.Prime <;> by_cases hd : d ∣ n+2 <;> simp [hp, hd, div_eq_mul_inv] <;> ring
private theorem bfiPsiTheta_sub (Q y : ℝ) (w : ArithmeticFunction ℝ) :
    bfiPsiCentered Q y w - bfiThetaCentered Q y w =
      ∑ n ∈ Icc 1 ⌊y⌋₊, higherPowerMass n *
        ((∑ d ∈ bfiModuli Q, w d*(if d ∣ n+2 then 1 else 0)) -
          ∑ d ∈ bfiModuli Q, w d/(d.totient : ℝ)) := by
  calc
    _ = ∑ d ∈ bfiModuli Q, w d *
        ((∑ n ∈ Icc 1 ⌊y⌋₊, centeredPsiCoefficient n d (-2)) -
          ∑ n ∈ Icc 1 ⌊y⌋₊, centeredThetaCoefficient n d (-2)) := by
      unfold bfiPsiCentered bfiThetaCentered
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro d _
      rw [sum_centeredPsiCoefficient, sum_centeredThetaCoefficient]
      ring
    _ = ∑ n ∈ Icc 1 ⌊y⌋₊, ∑ d ∈ bfiModuli Q, w d *
        (centeredPsiCoefficient n d (-2) - centeredThetaCoefficient n d (-2)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_sub_distrib, mul_sum]
    _ = _ := by
      apply sum_congr rfl
      intro n _
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d _
      rw [bfiCoefficient_power_difference]
      ring
private theorem abs_bfiResidueWeight_le {Q : ℝ} {w : ArithmeticFunction ℝ}
    (hw : BoundedWeight w Q) (n : ℕ) :
    |∑ d ∈ bfiModuli Q, w d*(if d ∣ n+2 then 1 else 0)| ≤ ((n+2).divisors.card : ℝ) := by
  let s := (bfiModuli Q).filter (fun d => d ∣ n+2)
  have hs : s ⊆ (n+2).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
  calc
    _ ≤ ∑ d ∈ bfiModuli Q, |w d*(if d ∣ n+2 then 1 else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ bfiModuli Q, if d ∣ n+2 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro d _
      by_cases hd : d ∣ n+2
      · simpa only [if_pos hd, mul_one] using hw.2 d
      · rw [if_neg hd, mul_zero, abs_zero]
    _ = (s.card : ℝ) := by
      rw [← sum_filter]
      simp [s]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hs)
theorem bfiPsiTheta_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {Q y : ℝ}, 3 ≤ y → 1 ≤ log y → Q ≤ y →
      ∀ w : ArithmeticFunction ℝ, BoundedWeight w Q →
        |bfiPsiCentered Q y w - bfiThetaCentered Q y w| ≤ K*y^(5/8 : ℝ)*(log y)^3 := by
  obtain ⟨C, hC, hdiv⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss
    (ε := 1/8) (by norm_num)
  refine ⟨2*(2*C+4), by linarith, ?_⟩
  intro Q y hy hlog hQ w hw
  let N := ⌊y⌋₊
  have hy₀ : 0 < y := by linarith
  have hN : (1 : ℕ) ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy₀.le
  have hpow : 1 ≤ y^(1/8 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have hlog₂ : 1 ≤ (log y)^2 := one_le_pow₀ hlog
  have hφ := abs_bfiTotientWeight_le hw hQ hlog
  have htau (n : ℕ) (hn : n ∈ Icc 1 N) : ((n+2).divisors.card : ℝ) ≤ 2*C*y^(1/8 : ℝ) := by
    have hn₁ : (1 : ℝ) ≤ (n+2 : ℕ) := by exact_mod_cast (show 1 ≤ n+2 by omega)
    have hcard := hdiv (n+2) (by omega)
    have hnY : (n : ℝ) ≤ y := (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ N).trans hNy
    have hlogn := log_nonneg hn₁
    calc
      _ ≤ ((n+2).divisors.card : ℝ)*(3+2*Real.log (n+2 : ℕ)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ C*((n+2 : ℕ) : ℝ)^(1/8 : ℝ) := hcard
      _ ≤ C*(2*y)^(1/8 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply rpow_le_rpow (Nat.cast_nonneg _)
        · push_cast
          linarith
        · norm_num
      _ ≤ 2*C*y^(1/8 : ℝ) := by
        rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy₀.le]
        have h₂ : (2 : ℝ)^(1/8 : ℝ) ≤ 2 := by
          simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1/8 : ℝ) ≤ 1)
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h₂ (rpow_nonneg hy₀.le (1/8 : ℝ))) hC.le
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hcoef : 2*C*y^(1/8 : ℝ) + 4*(log y)^2 ≤ (2*C+4)*y^(1/8 : ℝ)*(log y)^2 := by
    have h₁ := le_mul_of_one_le_right (by positivity : 0 ≤ 2*C*y^(1/8 : ℝ)) hlog₂
    have h₂ := le_mul_of_one_le_left (by positivity : 0 ≤ 4*(log y)^2) hpow
    nlinarith only [h₁, h₂]
  let D := (2*C+4)*y^(1/8 : ℝ)*(log y)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rw [bfiPsiTheta_sub]
  change |∑ n ∈ Icc 1 N, _| ≤ _
  calc
    _ ≤ ∑ n ∈ Icc 1 N, _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, higherPowerMass n * D := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul, abs_of_nonneg (higherPowerMass_nonneg n)]
      apply mul_le_mul_of_nonneg_left _ (higherPowerMass_nonneg n)
      exact (abs_sub _ _).trans ((add_le_add
        ((abs_bfiResidueWeight_le hw n).trans (htau n hn)) hφ).trans hcoef)
    _ = (psiGlobal N - thetaGlobalNat N)*D := by rw [← sum_mul, sum_higherPowerMass]
    _ ≤ (2*sqrt y*log y)*D := by
      apply mul_le_mul_of_nonneg_right _ hD
      refine (global_primePower_error_bounds hN).2.trans ?_
      have hlogN : 0 ≤ log (N : ℝ) := log_nonneg hNR
      have hlogNy := log_le_log (by linarith) hNy
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hNy) (by norm_num))
        hlogNy hlogN (by positivity)
    _ = _ := by
      have hprod : sqrt y * y^(1/8 : ℝ) = y^(5/8 : ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_add hy₀]
        norm_num
      dsimp [D]
      calc
        _ = (2*(2*C+4))*(sqrt y * y^(1/8 : ℝ))*(log y)^3 := by ring
        _ = _ := by rw [hprod]
def bfiPrimeCentered (Q x : ℝ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ bfiModuli Q, w d * shellPrimeDiscrepancy x d
private def thetaCoefficientSum_part2 (Q : ℝ) (w : ArithmeticFunction ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ bfiModuli Q, w d * centeredThetaCoefficient n d (-2)
private theorem sum_thetaCoefficientSum_part2 (Q y : ℝ) (w : ArithmeticFunction ℝ) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, thetaCoefficientSum_part2 Q w n = bfiThetaCentered Q y w := by
  unfold thetaCoefficientSum_part2 bfiThetaCentered
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← mul_sum, sum_centeredThetaCoefficient]
private theorem sum_theta_div_log_shell_part2 {x : ℝ} (hx : 2 ≤ x) (d : ℕ) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, centeredThetaCoefficient n d (-2)/log (n : ℝ) =
      shellPrimeDiscrepancy x d := by
  let S := Ioc ⌊x⌋₊ ⌊2*x⌋₊
  have hrev (n : ℕ) : (n : ZMod d) = (-2 : ZMod d) ↔ d ∣ n+2 :=
    eq_comm.trans (bfiResidue_iff_dvd d n)
  change ∑ n ∈ S, _ = _
  calc
    _ = ∑ n ∈ S, ((if n.Prime then if d ∣ n+2 then 1 else 0 else 0) -
        (if n.Prime then 1 else 0)/(d.totient : ℝ)) := by
      apply sum_congr rfl
      intro n hn
      have hn₂ : (2 : ℕ) ≤ n := (Nat.le_floor (by exact_mod_cast hx)).trans (mem_Ioc.mp hn).1.le
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
      have hlog := (log_pos (show 1 < (n : ℝ) by linarith)).ne'
      have hcancel : log (n : ℝ)/(d.totient : ℝ)/log (n : ℝ) = (d.totient : ℝ)⁻¹ := by
        rw [div_right_comm, div_self hlog, one_div]
      unfold centeredThetaCoefficient
      simp only [hrev]
      by_cases hp : n.Prime <;> by_cases hd : d ∣ n+2 <;>
        simp [hp, hd, sub_div, neg_div, hlog, hcancel]
    _ = _ := by
      have hprog : (∑ n ∈ S, if n.Prime then if d ∣ n+2 then (1 : ℝ) else 0 else 0) =
          ∑ p ∈ shellPrimes x, if d ∣ p+2 then (1 : ℝ) else 0 := by
        unfold shellPrimes
        rw [sum_filter]
      have hmass : (∑ n ∈ S, if n.Prime then (1 : ℝ) else 0) = ((shellPrimes x).card : ℝ) := by
        rw [← sum_filter]
        simp [shellPrimes, S]
      rw [sum_sub_distrib, ← sum_div, hprog, hmass, shellPrimeDiscrepancy]
      simp [Nat.dvd_iff_mod_eq_zero]
private theorem sum_thetaCoefficientSum_div_log_shell_part2 {x : ℝ} (hx : 2 ≤ x)
    (Q : ℝ) (w : ArithmeticFunction ℝ) :
    ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, thetaCoefficientSum_part2 Q w n / log (n : ℝ) =
      bfiPrimeCentered Q x w := by
  unfold thetaCoefficientSum_part2 bfiPrimeCentered
  simp_rw [Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [mul_div_assoc]
  rw [← mul_sum, sum_theta_div_log_shell_part2 hx]
private theorem bfiPrimeCentered_abs_le_part2 {Q x D : ℝ} {w : ArithmeticFunction ℝ}
    (hx : 2 ≤ x) (hD : 0 ≤ D)
    (hθ : ∀ y ∈ Set.Icc x (2*x), |bfiThetaCentered Q y w| ≤ D) :
    |bfiPrimeCentered Q x w| ≤ (2*D)/Real.log 2 := by
  let L := ⌊x⌋₊
  let N := ⌊2*x⌋₊
  let F : ℕ → ℝ := fun n => if L < n then thetaCoefficientSum_part2 Q w n else 0
  have hL : 2 ≤ L := Nat.le_floor (by exact_mod_cast hx)
  have hN : 2 ≤ N := hL.trans (Nat.floor_mono (by linarith))
  have hOne : F 1 = 0 := by simp [F, show ¬ L < 1 by omega]
  have hBound (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ N) : |∑ n ∈ Icc 1 k, F n| ≤ 2*D := by
    by_cases hLk : L < k
    · have hkx : x ≤ (k : ℝ) :=
        (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast (show L+1 ≤ k by omega))
      have hk2x : (k : ℝ) ≤ 2*x :=
        (by exact_mod_cast hk : (k : ℝ) ≤ N).trans (Nat.floor_le (by linarith))
      have hsplit : Icc 1 L ∪ Ioc L k = Icc 1 k := by
        ext n
        simp only [mem_union, mem_Icc, mem_Ioc]
        omega
      have hdisjoint : Disjoint (Icc 1 L) (Ioc L k) := by
        refine disjoint_left.mpr (fun n hn hm => ?_)
        exact (mem_Ioc.mp hm).1.not_ge (mem_Icc.mp hn).2
      have hfull := sum_thetaCoefficientSum_part2 Q (k : ℝ) w
      rw [Nat.floor_natCast] at hfull
      have hdifference :
          ∑ n ∈ Ioc L k, thetaCoefficientSum_part2 Q w n =
            bfiThetaCentered Q (k : ℝ) w - bfiThetaCentered Q x w := by
        rw [← hsplit, sum_union hdisjoint, sum_thetaCoefficientSum_part2 Q x w] at hfull
        linarith
      have hprefix : ∑ n ∈ Icc 1 k, F n = ∑ n ∈ Ioc L k, thetaCoefficientSum_part2 Q w n := by
        dsimp only [F]
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      rw [hprefix, hdifference]
      exact (abs_sub _ _).trans (by
        have hy := hθ (k : ℝ) ⟨hkx, hk2x⟩
        have hleft := hθ x ⟨le_rfl, by linarith⟩
        linarith)
    · have hz : ∑ n ∈ Icc 1 k, F n = 0 := by
        apply sum_eq_zero
        intro n hn
        exact if_neg (fun h => hLk (h.trans_le (mem_Icc.mp hn).2))
      rw [hz, abs_zero]
      positivity
  have h := BombieriVinogradov.RealAnalysis.abs_sum_Icc_div_log_le F hN hOne hBound
  have hm : ∑ n ∈ Icc 2 N, F n / log (n : ℝ) =
      ∑ n ∈ Ioc L N, thetaCoefficientSum_part2 Q w n / log (n : ℝ) := by
    calc
      _ = ∑ n ∈ Icc 2 N, if L < n then thetaCoefficientSum_part2 Q w n / log (n : ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        by_cases hn : L < n <;> simp [F, hn]
      _ = _ := by
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
  rw [hm, sum_thetaCoefficientSum_div_log_shell_part2 hx] at h
  exact h
theorem eventually_bfiPrimeCentered_le_of_psi {θ η C : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hC : 0 < C) (hψ : ∀ {Q y : ℝ}, 3 ≤ y → 1 ≤ log y → Q ≤ y^θ →
      ∀ w : ArithmeticFunction ℝ, BoundedWeight w Q →
        |bfiPsiCentered Q y w| ≤ C*y/(log y)^4) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ, BoundedWeight w (x^θ) →
      |bfiPrimeCentered (x^θ) x w| ≤ η*countScale x := by
  obtain ⟨K, hK, hpower⟩ := bfiPsiTheta_bound
  have hlog₂ : 0 < Real.log 2 := log_pos (by norm_num)
  let δ := η*Real.log 2/2
  have hδ : 0 < δ := div_pos (mul_pos hη hlog₂) (by norm_num)
  let majorant (x : ℝ) : ℝ := 16*K * (log x)^5 / x^(3/8 : ℝ)
  have hsmall : Tendsto majorant atTop (𝓝 0) := by
    simpa [majorant, Real.rpow_natCast, mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0 : ℝ) < 3/8)).tendsto_div_nhds_zero).const_mul (16*K)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 1 (4*C/δ)),
    hsmall.eventually_lt_const (show 0 < δ/2 by positivity)]
    with x hx hlogx hmaj w hw
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hlx : 1 ≤ log x := (le_max_left _ _).trans hlogx
  have hlx₀ : 0 < log x := by linarith
  have hsc : 0 < countScale x := div_pos hx₀ (sq_pos_of_pos hlx₀)
  have hL : 2*C/(log x)^2 ≤ δ/2 := by
    have he := (div_le_iff₀ hδ).1 ((le_max_right 1 (4*C/δ)).trans hlogx)
    have hs : log x ≤ (log x)^2 := by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hlx hlx₀.le
    have hs' := mul_le_mul_of_nonneg_left hs hδ.le
    apply (div_le_iff₀ (sq_pos_of_pos hlx₀)).2
    linarith
  have hbound (y : ℝ) (hy : y ∈ Set.Icc x (2*x)) :
      |bfiThetaCentered (x^θ) y w| ≤ δ*countScale x := by
    have hy₀ : 0 < y := hx₀.trans_le hy.1
    have hy₃ : 3 ≤ y := hx.trans hy.1
    have hlogxy : log x ≤ log y := log_le_log hx₀ hy.1
    have hlogy : 1 ≤ log y := hlx.trans hlogxy
    have hlogy' : log y ≤ 2*log x := by
      have h := log_le_log hy₀ hy.2
      rw [log_mul (by norm_num) hx₀.ne'] at h
      linarith [log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ x by linarith)]
    have hQ : x^θ ≤ y^θ := rpow_le_rpow hx₀.le hy.1 hθ₀
    have hQy : x^θ ≤ y :=
      (by simpa using rpow_le_rpow_of_exponent_le hx₁ hθ₁ : x^θ ≤ x).trans hy.1
    have hpy : y^(5/8 : ℝ) ≤ 2*x^(5/8 : ℝ) := by
      calc
        _ ≤ (2*x)^(5/8 : ℝ) := rpow_le_rpow hy₀.le hy.2 (by norm_num)
        _ = (2 : ℝ)^(5/8 : ℝ)*x^(5/8 : ℝ) := mul_rpow (by norm_num) hx₀.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx₀.le _)
          simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (5/8 : ℝ) ≤ 1)
    have hmain : C*y/(log y)^4 ≤ (δ/2)*countScale x := by
      calc
        _ ≤ C*(2*x)/(log x)^4 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hy.2 hC.le) (by positivity)
          (pow_le_pow_left₀ hlx₀.le hlogxy 4)
        _ = (2*C/(log x)^2)*countScale x := by
          unfold countScale
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hL hsc.le
    have hsmall' : K*y^(5/8 : ℝ)*(log y)^3 ≤ (δ/2)*countScale x := by
      calc
        _ ≤ (K*(2*x^(5/8 : ℝ)))*(2*log x)^3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpy hK.le)
            (pow_le_pow_left₀ (by linarith) hlogy' 3) (by positivity) (by positivity)
        _ = majorant x * countScale x := by
          have hxp : x^(5/8 : ℝ) = x / x^(3/8 : ℝ) := calc
            _ = x^(1-3/8 : ℝ) := by norm_num
            _ = x^(1 : ℝ)/x^(3/8 : ℝ) := rpow_sub hx₀ _ _
            _ = _ := by rw [rpow_one]
          rw [hxp]
          dsimp [majorant, countScale]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmaj.le hsc.le
    calc
      _ ≤ |bfiPsiCentered (x^θ) y w| +
          |bfiPsiCentered (x^θ) y w - bfiThetaCentered (x^θ) y w| := by
        have h := abs_sub (bfiPsiCentered (x^θ) y w)
          (bfiPsiCentered (x^θ) y w - bfiThetaCentered (x^θ) y w)
        rwa [sub_sub_cancel] at h
      _ ≤ (δ/2)*countScale x + (δ/2)*countScale x := add_le_add
        ((hψ hy₃ hlogy hQ w hw).trans hmain) ((hpower hy₃ hlogy hQy w hw).trans hsmall')
      _ = _ := by ring
  calc
    _ ≤ (2*(δ*countScale x))/Real.log 2 :=
      bfiPrimeCentered_abs_le_part2 (by linarith) (by positivity) hbound
    _ = _ := by dsimp [δ]; field_simp
private theorem psi_minus_two_le_max (y : ℝ) {d : ℕ} (hd : d.Coprime 2) :
    |psiProgression ⌊y⌋₊ d (-2) - psiGlobal ⌊y⌋₊/(d.totient : ℝ)| ≤
      maximalWeightedDiscrepancy y d := by
  let u : (ZMod d)ˣ := -(ZMod.unitOfCoprime 2 hd.symm)
  have hu : (u : ZMod d) = -2 := by simp [u]
  let E (a : (ZMod d)ˣ) (k : Fin (⌊y⌋₊+1)) : ℝ :=
    |psiProgression k.val d a - psiGlobal k.val/(d.totient : ℝ)|
  rw [← hu]
  change E u (Fin.last ⌊y⌋₊) ≤ ⨆ a, ⨆ k, E a k
  exact (le_ciSup (Set.finite_range (E u)).bddAbove _).trans
    (le_ciSup (Set.finite_range (fun a => ⨆ k, E a k)).bddAbove u)
private theorem bfiPsiCentered_le_bv {Q y θ C : ℝ} {w : ArithmeticFunction ℝ}
    (hQ : Q ≤ y^θ) (hw : BoundedWeight w Q)
    (hBV : averageWeightedDiscrepancy y ⌊y^θ⌋₊ ≤ C*(y/(log y)^4)) :
    |bfiPsiCentered Q y w| ≤ C*y/(log y)^4 := by
  unfold bfiPsiCentered
  calc
    _ ≤ ∑ d ∈ bfiModuli Q, |w d *
          (psiProgression ⌊y⌋₊ d (-2) - psiGlobal ⌊y⌋₊/(d.totient : ℝ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ bfiModuli Q, maximalWeightedDiscrepancy y d := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hw.2 d) (abs_nonneg _)).trans
        (by simpa only [one_mul] using psi_minus_two_le_max y (mem_filter.mp hd).2)
    _ ≤ averageWeightedDiscrepancy y ⌊y^θ⌋₊ := by
      unfold bfiModuli averageWeightedDiscrepancy
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.floor_mono hQ))
      · exact fun d _ _ => maximalWeightedDiscrepancy_nonneg y d
    _ ≤ _ := by simpa only [mul_div_assoc] using hBV
section
theorem eventually_bounded_prime_centered_le_of_BV (hEst : H1WeightedSource) {θ η : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ : θ < 1/2) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ, BoundedOne w →
      |H1Transfer.bfiPrimeCentered (x^θ) x w| ≤ η * countScale x := by
  obtain ⟨C, hC, hBV⟩ := weighted_bombieri_vinogradov hEst θ hθ (4 : ℕ) (by norm_num)
  have h := eventually_bfiPrimeCentered_le_of_psi hθ₀ (by linarith : θ ≤ 1) hC
    (fun {Q y} hy _ hQ w hw =>
      bfiPsiCentered_le_bv hQ hw (by simpa only [Real.rpow_natCast] using hBV hy)) hη
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁ w hw
  have hweight : BoundedWeight w (x^θ) := ⟨one_le_rpow hx₁ hθ₀, hw⟩
  simpa only [bfiPrimeCentered, H1Transfer.bfiPrimeCentered] using hx w hweight
end
end
end H1Head.BV
end

open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped Interval

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1.H1 := by
  intro bv
  let hEst : H1WeightedSource := ⟨bv⟩
  refine ⟨BombieriVinogradov.bombieriVinogradov hEst,?_⟩
  dsimp only
  intro r hr
  exact H1Head.BV.eventually_bounded_prime_centered_le_of_BV hEst
    (θ := 499999/1000000) (by norm_num) (by norm_num) hr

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
