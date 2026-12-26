import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1
import Mathlib
/-!
The absolute large-sieve mean below one half, with the squarefree restriction restored.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Finset Real
open scoped Classical
structure H1OuterFacts : Prop where
  prime : ∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
     (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
       |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.LogCutoff
end BombieriVinogradov.LogCutoff
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.VaughanMeanValue
end BombieriVinogradov.VaughanMeanValue
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Joint.Mark.Direct
end H1Joint.Mark.Direct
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
namespace H1Tail.Flow.PrimeBox.Two.Mixed
end H1Tail.Flow.PrimeBox.Two.Mixed
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.FreePair
end H1Tail.TypeIII.FreePair
namespace H1Tail.TypeIII.ThreeLong
end H1Tail.TypeIII.ThreeLong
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
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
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
    rw [pow_one, pow_succ] ]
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
/- H2PTotient -/
section
namespace TwinH2.PrimeConditions
private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
end TwinH2.PrimeConditions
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
/- BombieriVinogradov.Proof.PrimeCountingConversion.Definitions -/
section
namespace BombieriVinogradov.PrimeCountingConversion
def primeProgressionNat (N q : Nat) (a : ZMod q) : Nat :=
  ((Finset.Icc 1 N).filter (fun n : Nat => And n.Prime ((n : ZMod q) = a))).card
def primeGlobalNat (N : Nat) : Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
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
/- H2PBasic -/
section
open Filter Finset
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
theorem primeProgressionNat_le_div_add_one (N q : ℕ) (a : ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hcast : (m : ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod : m % q = n % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hmod, he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card := rfl
    _ = (S.image (fun n => n / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card himage
    _ = _ := card_range _
theorem primeGlobalNat_le (N : ℕ) : primeGlobalNat N ≤ N := by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card := card_filter_le _ _
    _ = N := by simp
theorem primeCounting_le {x : ℝ} (hx : 0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x := by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)
theorem primeCountingZMod_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (Real.primeCountingZMod x q a : ℝ) ≤ x / q + 1 := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn := Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd := Nat.mul_div_le ⌊x⌋₊ q
  have hb : q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q := by
    nlinarith
  have hcast : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (primeProgressionNat ⌊x⌋₊ q a : ℝ) ≤ (x + (q : ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q := hh
    _ = x / q + 1 := by field_simp
theorem large_modulus_scalar {x : ℝ} (hx : 1 ≤ x) {q : ℕ}
    (hq : 0 < q) (hlarge : x ^ (1/3 : ℝ) ≤ (q : ℝ)) :
    x / q + 1 + 2*x / Real.sqrt q ≤ 4 * x ^ (5/6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsix : x ^ (1/6 : ℝ) ≤ x ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsqrt : x ^ (1/6 : ℝ) ≤ Real.sqrt q := by
    calc
      _ = Real.sqrt (x ^ (1/3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hlarge
  have hdiv : x / x ^ (1/6 : ℝ) = x ^ (5/6 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) / x ^ (1/6 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - 1/6) := (Real.rpow_sub hx0 _ _).symm
      _ = _ := by norm_num
  have hqbound : x / q ≤ x ^ (5/6 : ℝ) := by
    rw [← hdiv]
    exact div_le_div_of_nonneg_left hx0.le hpow (hsix.trans hlarge)
  have hsbound : 2 * x / Real.sqrt q ≤ 2 * x ^ (5/6 : ℝ) := by
    calc
      _ ≤ 2 * x / x ^ (1/6 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpow hsqrt
      _ = _ := by rw [mul_div_assoc, hdiv]
  have hone : 1 ≤ x ^ (5/6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb
end TwinH2.PrimeConditions
end
/- TwinH2PrimeConditions -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)
theorem abs_classDefect_le_one {q : ℕ} (hq : 0 < q) (r p : ℕ) :
    |classDefect q r p| ≤ 1 := by
  have hnat : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by exact_mod_cast hnat
  have hpos : (0:ℝ) < (q.totient:ℝ) := by linarith
  have hlo : 0 ≤ (1:ℝ) / (q.totient:ℝ) := by positivity
  have hhi : (1:ℝ) / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith
theorem prime_deletion_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {d : ℕ}
    (hd : d ≠ 0) (f : ℕ → ℝ) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    |(∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p| ≤
      (d.primeFactors.card : ℝ) := by
  classical
  let bad := s.filter (fun p => ¬p.Coprime d)
  have hsub : bad ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hps, hnc⟩ := Finset.mem_filter.mp hp
    have hpprime := hs p hps
    have hdvd : p ∣ d := by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, hd⟩
  have hpart := Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he : (∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p =
      -(∑ p ∈ bad, f p) := by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he, abs_neg]
  calc
    _ ≤ ∑ p ∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _ ≤ ∑ _ ∈ bad, (1:ℝ) := Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _ = (bad.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_card hsub)
theorem siegelWalfisz_auxiliary (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {q d : ℕ} (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤
      |∑ p ∈ s, classDefect q r p| + (d.primeFactors.card:ℝ) := by
  have h := prime_deletion_bound s hs hd (classDefect q r)
    (fun p _ => abs_classDefect_le_one hq r p)
  let u := ∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p
  let v := ∑ p ∈ s, classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v) + v| := by rw [sub_add_cancel]
    _ ≤ |u-v| + |v| := abs_add_le _ _
    _ ≤ _ := by linarith
end TwinH2.PrimeConditions
end
/- TwinH2PrimeCentering -/
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def ordinaryDefect (s : Finset ℕ) (q r : ℕ) : ℝ :=
  ((s.filter (fun p => p % q = r % q)).card : ℝ) - (s.card : ℝ) / q.totient
theorem short_prime_two_corrections (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {q d : ℕ}
    (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤ |ordinaryDefect s q r| +
      (q.primeFactors.card : ℝ) / q.totient + (d.primeFactors.card : ℝ) := by
  classical
  let G : ℝ := ((s.filter (fun p => p.Coprime q)).card : ℝ)
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcount : |G - (s.card : ℝ)| ≤ (q.primeFactors.card : ℝ) := by
    simpa [G] using prime_deletion_bound s hs hq.ne' (fun _ => (1:ℝ)) (by simp)
  have hsum : (∑ p ∈ s, classDefect q r p) =
      ordinaryDefect s q r - (G - s.card) / q.totient := by
    simp only [classDefect, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_boole,
      ordinaryDefect, G]
    ring
  have hsieve := siegelWalfisz_auxiliary s hs hq hd r
  rw [hsum] at hsieve
  refine hsieve.trans (add_le_add ?_ le_rfl)
  apply (abs_sub _ _).trans
  rw [abs_div, abs_of_pos hφ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcount hφ.le)
end TwinH2.PrimeConditions
end
/- H2PFinite -/
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
noncomputable def centeredPrimeEndpoint (x : ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ endpointPrimes x, classDefect q r p
theorem endpointPrimes_prime {x : ℝ} {p : ℕ} (hp : p ∈ endpointPrimes x) : p.Prime :=
  (mem_filter.mp hp).2
theorem endpointPrimes_mono {u v : ℝ} (huv : u ≤ v) :
    endpointPrimes u ⊆ endpointPrimes v := by
  apply filter_subset_filter
  exact Icc_subset_Icc_right (Nat.floor_mono huv)
theorem mem_endpointPrimes {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hI, hP⟩ := mem_filter.mp hp
    exact ⟨hP, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP, hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le, Nat.le_floor hpx⟩, hP⟩
theorem mem_shortPrimeInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hp
    obtain ⟨hpv, hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hv⟩ := (mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP, h⟩))
  · rintro ⟨hP, hpu, hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP, hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2
theorem endpointPrimes_card (x : ℝ) :
    ((endpointPrimes x).card : ℝ) = BombieriVinogradov.primeCounting x := by
  change (primeGlobalNat ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ)
  rw [primeGlobalNat_eq_primeCounting]
theorem endpointPrimes_residue_card {x : ℝ} (hx : 0 ≤ x) (q r : ℕ) :
    ((endpointPrimes x).filter (fun p => p % q = r % q)).card =
      Real.primeCountingZMod x q (r : ZMod q) := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  unfold endpointPrimes primeProgressionNat
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
theorem ordinaryDefect_endpoint {x : ℝ} (hx : 0 ≤ x) {q r : ℕ} (hr : r.Coprime q) :
    |ordinaryDefect (endpointPrimes x) q r| =
      BombieriVinogradov.primeDiscrepancy x q (ZMod.unitOfCoprime r hr) := by
  unfold ordinaryDefect BombieriVinogradov.primeDiscrepancy
  rw [endpointPrimes_residue_card hx, endpointPrimes_card, ZMod.coe_unitOfCoprime]
theorem primeFactors_card_le (q : ℕ) : q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hpP, hpq, hq⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpP.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq⟩
  calc
    _ ≤ (Icc 1 q).card := card_le_card hsub
    _ = q := by simp
theorem centeredPrimeEndpoint_le_ordinary {x : ℝ} {q r : ℕ} (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| + q := by
  have h := short_prime_two_corrections (endpointPrimes x)
    (fun p hp => endpointPrimes_prime hp) hq (by decide : (1 : ℕ) ≠ 0) r
  have h' : |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| +
      (q.primeFactors.card : ℝ) / q.totient := by
    simpa [centeredPrimeEndpoint] using h
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcorrection : (q.primeFactors.card : ℝ) / q.totient ≤ q := by
    calc
      _ ≤ (q.primeFactors.card : ℝ) := div_le_self (Nat.cast_nonneg _) hφ
      _ ≤ (q : ℝ) := by exact_mod_cast primeFactors_card_le q
  exact h'.trans (add_le_add le_rfl hcorrection)
theorem centeredPrimeEndpoint_trivial {x : ℝ} (hx : 0 ≤ x) {q r : ℕ}
    (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ x / q + 1 + 2*x / Real.sqrt q := by
  classical
  let s := endpointPrimes x
  have hAP : (((s.filter (fun p => p % q = r % q)).card : ℕ) : ℝ) ≤ x / q + 1 := by
    dsimp only [s]
    rw [endpointPrimes_residue_card hx]
    exact primeCountingZMod_le hx hq _
  have htotal : ((s.filter (fun p => p.Coprime q)).card : ℝ) ≤ x := by
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast card_filter_le s (fun p : ℕ => p.Coprime q)
      _ = BombieriVinogradov.primeCounting x := endpointPrimes_card x
      _ ≤ x := primeCounting_le hx
  have hsum : centeredPrimeEndpoint x q r =
      ((s.filter (fun p => p % q = r % q)).card : ℝ) -
        ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
    simp only [centeredPrimeEndpoint, classDefect, s, sum_sub_distrib,
      ← sum_div, sum_boole]
  rw [hsum]
  calc
    _ ≤ |((s.filter (fun p => p % q = r % q)).card : ℝ)| +
      |((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient| := abs_sub _ _
    _ = ((s.filter (fun p => p % q = r % q)).card : ℝ) +
      ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (x / q + 1) + x / (q.totient : ℝ) :=
      add_le_add hAP (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2*x / Real.sqrt q := by
      apply add_le_add le_rfl
      have hφ := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
      convert hφ using 1 <;> ring
theorem centeredPrimeInterval_eq_sub {u v : ℝ} (huv : u ≤ v) (q r : ℕ) :
    (∑ p ∈ shortPrimeInterval u v, classDefect q r p) =
      centeredPrimeEndpoint v q r - centeredPrimeEndpoint u q r := by
  exact sum_sdiff_eq_sub (endpointPrimes_mono huv)
theorem primeFactors_card_le_divisors_card {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ d.divisors.card := by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hd⟩
theorem divisors_card_pos {d : ℕ} (hd : d ≠ 0) : 0 < d.divisors.card := by
  apply card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd⟩⟩
end TwinH2.PrimeConditions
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
def positiveCoefficientMass (a : Nat -> Complex) (M : Nat) : Real :=
  ∑ n ∈ Ioc (0 : Int) (M : Int), ‖positiveIntervalCoefficients a n‖ ^ 2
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
/- BombieriVinogradov.Proof.LargeSieve.Schur -/
section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem schurBoundFinset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι -> ι -> Real) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 <= k i j)
    (hsymm : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ s, ∑ j ∈ s, k i j <= B) (b : ι -> Real) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j <=
      B * ∑ i ∈ s, b i ^ 2 := by
  have hpoint (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) <= b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have hab : 2 * (b i * b j) <= b i ^ 2 + b j ^ 2 := by
      nlinarith [sq_nonneg (b i - b j)]
    nlinarith [mul_le_mul_of_nonneg_right hab (hk i hi j hj)]
  have hcol (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j <= B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hsymm i hi j hj
      _ <= B := hrow j hj
  have hdouble :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) <=
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Finset.mul_sum]
      _ <= ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hpoint i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ <= (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg (b i))
        · exact Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hcol j hj) (sq_nonneg (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Finset.sum_mul]
        ring
  linarith
end BombieriVinogradov.LargeSieve
end
/- BombieriVinogradov.Proof.LargeSieve.Duality -/
section
noncomputable section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
theorem complexEnergyFinset_eq_gram {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Real) : Complex) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  ring
theorem complexGramSchurBoundFinset {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ -> ι -> Complex) (b : ι -> Complex)
    (k : ι -> ι -> Real)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 <= k i j)
    (hsymm : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : Real} (hrow : ∀ i ∈ si, ∑ j ∈ si, k i j <= B)
    (hgram : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ <= k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 <=
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : Complex := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have henergy := complexEnergyFinset_eq_gram sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex) = G at henergy
  have hre : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : Real) : Complex)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re henergy
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := hre
    _ <= ‖G‖ := Complex.re_le_norm G
    _ <= ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact norm_sum_le _ _
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Finset.sum_le_sum fun i hi => norm_sum_le _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [norm_mul, norm_conj]
    _ <= ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hgram i hi j hj)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ <= B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      schurBoundFinset si k hk hsymm hrow (fun i => ‖b i‖)
theorem sum_comp_le_sum_of_injective {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α -> β) (he : Function.Injective e)
    (g : β -> Real) (hg : ∀ b, 0 <= g b) :
    ∑ a, g (e a) <= ∑ b, g b := by
  have hsubset : Finset.univ.image e ⊆ (Finset.univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ Finset.univ.image e, g b :=
      (Finset.sum_image he.injOn).symm
    _ <= ∑ b, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro b hb hnot
        exact hg b)
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.Additive -/
section
namespace BombieriVinogradov.LargeSieve
theorem ratAbsLowerBound {D : Nat} (hD : 0 < D) {z : Rat}
    (hzden : z.den <= D) (hz : Ne z 0) :
    (1 : Real) / (D : Real) <= |(z : Real)| := by
  have hnumNat : 1 <= z.num.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hz))
  have hnum : (1 : Real) <= |(z.num : Real)| := by
    calc
      (1 : Real) <= (z.num.natAbs : Real) := by exact_mod_cast hnumNat
      _ = |(z.num : Real)| := by simp
  have hDReal : 0 < (D : Real) := by exact_mod_cast hD
  have hdenReal : 0 < (z.den : Real) := by exact_mod_cast z.den_pos
  have hrecip : (1 : Real) / (D : Real) <= 1 / (z.den : Real) := by
    gcongr
  calc
    (1 : Real) / (D : Real) <= 1 / (z.den : Real) := hrecip
    _ <= |(z.num : Real)| / (z.den : Real) := by gcongr
    _ = |(z : Real)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos hdenReal]
theorem ratAbsSubLowerBound {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx : x.den <= Q) (hy : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= |(x : Real) - (y : Real)| := by
  let z : Rat := x - y
  have hz : Ne z 0 := sub_ne_zero.mpr hxy
  have hden : z.den <= x.den * y.den :=
    Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have hdenQ : z.den <= Q ^ 2 := by
    calc
      z.den <= x.den * y.den := hden
      _ <= Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hdenQ hz
def ratCircleDistance (x y : Rat) : Real :=
  min |(x : Real) - (y : Real)| (1 - |(x : Real) - (y : Real)|)
theorem ratCircleSeparation {Q : Nat} (hQ : 0 < Q) {x y : Rat}
    (hx0 : 0 <= x) (hx1 : x < 1) (hy0 : 0 <= y) (hy1 : y < 1)
    (hxden : x.den <= Q) (hyden : y.den <= Q) (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance x y := by
  have hlinear := ratAbsSubLowerBound hQ hxden hyden hxy
  have hsub_lt_one : |x - y| < (1 : Rat) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : Rat := 1 - |x - y|
  have hwpos : 0 < w := sub_pos.mpr hsub_lt_one
  have hwden : w.den <= Q ^ 2 := by
    have hxyden : (x - y).den <= Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul hxden hyden
    simpa [w] using hxyden
  have hcircular : (1 : Real) / (Q : Real) ^ 2 <= |(w : Real)| := by
    simpa only [Nat.cast_pow] using
      ratAbsLowerBound (D := Q ^ 2) (Nat.pow_pos hQ) hwden hwpos.ne'
  have hwcast : |(w : Real)| = 1 - |(x : Real) - (y : Real)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast hwpos
  rw [ratCircleDistance, le_min_iff]
  exact And.intro hlinear (hwcast ▸ hcircular)
end BombieriVinogradov.LargeSieve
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
theorem fareyValue_nonneg {Q : Nat} (i : FareyIndex Q) :
    0 <= fareyValue i := by
  unfold fareyValue unitFraction
  positivity
theorem fareyValue_lt_one {Q : Nat} (i : FareyIndex Q) :
    fareyValue i < 1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  unfold fareyValue unitFraction
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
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
theorem fareyValue_circle_separation {Q : Nat} (hQ : 0 < Q)
    {x y : FareyIndex Q} (hxy : Ne x y) :
    (1 : Real) / (Q : Real) ^ 2 <= ratCircleDistance (fareyValue x) (fareyValue y) := by
  apply ratCircleSeparation hQ
  · exact fareyValue_nonneg x
  · exact fareyValue_lt_one x
  · exact fareyValue_nonneg y
  · exact fareyValue_lt_one y
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp x.1.2).2
  · rw [fareyValue_den]
    exact (Finset.mem_Icc.mp y.1.2).2
  · intro hvalue
    exact hxy (fareyValue_injective Q hvalue)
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
@[simp]
theorem norm_additivePhase (x : Real) : ‖additivePhase x‖ = 1 := by
  simp [additivePhase]
theorem additivePhase_add (x y : Real) :
    additivePhase (x + y) = additivePhase x * additivePhase y := by
  simpa [additivePhase, mul_add] using
    (circleMap_zero_mul 1 1 (2 * Real.pi * x) (2 * Real.pi * y)).symm
theorem additivePhase_nat_mul (n : Nat) (x : Real) :
    additivePhase ((n : Real) * x) = additivePhase x ^ n := by
  rw [additivePhase, additivePhase, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
theorem additivePhase_one : additivePhase 1 = 1 := by
  simp [additivePhase, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
theorem additivePhase_nat (n : Nat) : additivePhase (n : Real) = 1 := by
  calc
    additivePhase (n : Real) = additivePhase ((n : Real) * 1) := by simp
    _ = additivePhase 1 ^ n := additivePhase_nat_mul n 1
    _ = 1 := by simp
@[simp]
theorem conj_additivePhase (x : Real) :
    conj (additivePhase x) = additivePhase (-x) := by
  rw [additivePhase, additivePhase, conj_circleMap_zero]
  congr 2
  ring
def phaseSum (N : Nat) (x : Real) : Complex :=
  ∑ j ∈ range N, additivePhase ((j : Real) * x)
theorem conj_phaseSum (N : Nat) (x : Real) :
    conj (phaseSum N x) = phaseSum N (-x) := by
  simp [phaseSum, conj_additivePhase]
theorem phaseSum_one_sub (N : Nat) (x : Real) :
    phaseSum N (1 - x) = conj (phaseSum N x) := by
  rw [phaseSum, phaseSum]
  simp_rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    additivePhase ((j : Real) * (1 - x)) =
        additivePhase ((j : Real) + (-((j : Real) * x))) := by
      congr 1
      ring
    _ = additivePhase (j : Real) * additivePhase (-((j : Real) * x)) :=
      additivePhase_add _ _
    _ = 1 * conj (additivePhase ((j : Real) * x)) := by
      rw [additivePhase_nat, conj_additivePhase]
    _ = conj (additivePhase ((j : Real) * x)) := one_mul _
@[simp]
theorem norm_phaseSum_neg (N : Nat) (x : Real) :
    ‖phaseSum N (-x)‖ = ‖phaseSum N x‖ := by
  rw [← conj_phaseSum]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_one_sub (N : Nat) (x : Real) :
    ‖phaseSum N (1 - x)‖ = ‖phaseSum N x‖ := by
  rw [phaseSum_one_sub]
  exact norm_conj _
@[simp]
theorem norm_phaseSum_abs (N : Nat) (x : Real) :
    ‖phaseSum N |x|‖ = ‖phaseSum N x‖ := by
  by_cases hx : 0 <= x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx), norm_phaseSum_neg]
def phaseDistance (x : Real) : Real := min |x| (1 - |x|)
theorem phaseDistance_pos {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    0 < phaseDistance x := by
  rw [phaseDistance, lt_min_iff]
  exact And.intro (abs_pos.mpr hx0) (sub_pos.mpr hx1)
def fejerKernel (N : Nat) (x : Real) : Real :=
  (2 / (N : Real)) * ‖phaseSum N x‖ ^ 2
@[simp]
theorem fejerKernel_neg (N : Nat) (x : Real) :
    fejerKernel N (-x) = fejerKernel N x := by
  unfold fejerKernel
  rw [norm_phaseSum_neg]
theorem fejerKernel_nonneg (N : Nat) (x : Real) :
    0 <= fejerKernel N x := by
  unfold fejerKernel
  positivity
@[simp]
theorem fejerKernel_zero (x : Real) : fejerKernel 0 x = 0 := by
  simp [fejerKernel]
theorem norm_phaseSum_le (N : Nat) (x : Real) :
    ‖phaseSum N x‖ <= N := by
  calc
    ‖phaseSum N x‖ <= ∑ j ∈ range N, ‖additivePhase ((j : Real) * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp
theorem fejerKernel_le (N : Nat) (x : Real) :
    fejerKernel N x <= 2 * N := by
  by_cases hN : N = 0
  · simp [hN]
  have hNpos : (0 : Real) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsq : ‖phaseSum N x‖ ^ 2 <= (N : Real) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_phaseSum_le N x) 2
  calc
    fejerKernel N x <= (2 / (N : Real)) * (N : Real) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 * N := by field_simp
theorem phaseSum_eq_geom (N : Nat) (x : Real) :
    phaseSum N x = ∑ j ∈ range N, additivePhase x ^ j := by
  apply Finset.sum_congr rfl
  intro j hj
  exact additivePhase_nat_mul j x
theorem phaseSum_mul_sub_one (N : Nat) (x : Real) :
    phaseSum N x * (additivePhase x - 1) = additivePhase x ^ N - 1 := by
  rw [phaseSum_eq_geom]
  exact geom_sum_mul (additivePhase x) N
theorem norm_additivePhase_sub_one_lower {x : Real}
    (hx0 : 0 <= x) (hx : x <= 1 / 2) :
    4 * x <= ‖additivePhase x - 1‖ := by
  have hpix0 : 0 <= Real.pi * x := mul_nonneg Real.pi_pos.le hx0
  have hpix : |Real.pi * x| <= Real.pi / 2 := by
    rw [abs_of_nonneg hpix0]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin hpix
  rw [abs_of_nonneg hpix0] at hsin
  rw [additivePhase, circleMap_zero]
  norm_num
  have harg : (2 : Complex) * Real.pi * x * I =
      I * ((2 * Real.pi * x : Real) : Complex) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
  have hcancel : 2 / Real.pi * (Real.pi * x) = 2 * x := by
    field_simp [Real.pi_ne_zero]
  nlinarith [Real.pi_pos]
theorem norm_phaseSum_le_inv {N : Nat} {x : Real}
    (hx0 : 0 < x) (hx : x <= 1 / 2) :
    ‖phaseSum N x‖ <= 1 / (2 * x) := by
  have hden := norm_additivePhase_sub_one_lower hx0.le hx
  have hgeom := congrArg norm (phaseSum_mul_sub_one N x)
  rw [norm_mul] at hgeom
  have hright : ‖additivePhase x ^ N - 1‖ <= 2 := by
    calc
      ‖additivePhase x ^ N - 1‖ <=
          ‖additivePhase x ^ N‖ + ‖(1 : Complex)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_additivePhase]
  have hprod : ‖phaseSum N x‖ * ‖additivePhase x - 1‖ <= 2 := by
    rw [hgeom]
    exact hright
  have hscaled : ‖phaseSum N x‖ * (4 * x) <= 2 := by
    calc
      ‖phaseSum N x‖ * (4 * x) <=
          ‖phaseSum N x‖ * ‖additivePhase x - 1‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ <= 2 := hprod
  have htwo : ‖phaseSum N x‖ * (2 * x) <= 1 := by
    nlinarith [norm_nonneg (phaseSum N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) hx0)).2 htwo
theorem norm_phaseSum_le_phaseDistance {N : Nat} {x : Real}
    (hx0 : Ne x 0) (hx1 : |x| < 1) :
    ‖phaseSum N x‖ <= 1 / (2 * phaseDistance x) := by
  have habs0 : 0 < |x| := abs_pos.mpr hx0
  by_cases hhalf : |x| <= 1 / 2
  · have hmin : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ <= 1 / (2 * |x|) := norm_phaseSum_le_inv habs0 hhalf
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
  · have hhalf' : 1 - |x| <= 1 / 2 := by linarith
    have hcomp0 : 0 < 1 - |x| := sub_pos.mpr hx1
    have hmin : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖phaseSum N x‖ = ‖phaseSum N |x|‖ := (norm_phaseSum_abs N x).symm
      _ = ‖phaseSum N (1 - |x|)‖ := (norm_phaseSum_one_sub N |x|).symm
      _ <= 1 / (2 * (1 - |x|)) := norm_phaseSum_le_inv hcomp0 hhalf'
      _ = 1 / (2 * phaseDistance x) := by rw [phaseDistance, hmin]
theorem fejerKernel_le_inv_phaseDistance {N : Nat} (hN : 0 < N)
    {x : Real} (hx0 : Ne x 0) (hx1 : |x| < 1) :
    fejerKernel N x <= 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
  have hdist := phaseDistance_pos hx0 hx1
  have hnorm := norm_phaseSum_le_phaseDistance (N := N) hx0 hx1
  have hsq : ‖phaseSum N x‖ ^ 2 <= (1 / (2 * phaseDistance x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  unfold fejerKernel
  calc
    2 / (N : Real) * ‖phaseSum N x‖ ^ 2 <=
        2 / (N : Real) * (1 / (2 * phaseDistance x)) ^ 2 := by
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (2 * (N : Real) * phaseDistance x ^ 2) := by
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdist]
theorem fejerKernel_rat_sub_le {N : Nat} (hN : 0 < N)
    {x y : Rat} (hx0 : 0 <= x) (hx1 : x < 1)
    (hy0 : 0 <= y) (hy1 : y < 1) (hxy : Ne x y) :
    fejerKernel N ((x : Real) - (y : Real)) <=
      1 / (2 * (N : Real) * ratCircleDistance x y ^ 2) := by
  have hx0' : (0 : Real) <= x := by exact_mod_cast hx0
  have hx1' : (x : Real) < 1 := by exact_mod_cast hx1
  have hy0' : (0 : Real) <= y := by exact_mod_cast hy0
  have hy1' : (y : Real) < 1 := by exact_mod_cast hy1
  have hcast : Ne (x : Real) (y : Real) := by exact_mod_cast hxy
  have hsub : Ne ((x : Real) - (y : Real)) 0 := sub_ne_zero.mpr hcast
  have habs : |(x : Real) - (y : Real)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  exact fejerKernel_le_inv_phaseDistance hN hsub habs
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.Packing -/
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def packingBin (delta x : Real) : Nat := Nat.floor (x / delta)
theorem abs_sub_lt_of_packingBin_eq {delta x y : Real} (hdelta : 0 < delta)
    (hx : 0 <= x) (hy : 0 <= y)
    (hbin : packingBin delta x = packingBin delta y) :
    |x - y| < delta := by
  have hxq0 : 0 <= x / delta := div_nonneg hx hdelta.le
  have hyq0 : 0 <= y / delta := div_nonneg hy hdelta.le
  have hxlo : ((packingBin delta x : Nat) : Real) <= x / delta :=
    Nat.floor_le hxq0
  have hxhi : x / delta < (packingBin delta x : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hylo : ((packingBin delta y : Nat) : Real) <= y / delta :=
    Nat.floor_le hyq0
  have hyhi : y / delta < (packingBin delta y : Nat) + 1 :=
    Nat.lt_floor_add_one _
  have hxyq : x / delta - y / delta < 1 := by
    rw [hbin] at hxhi
    linarith
  have hyxq : y / delta - x / delta < 1 := by
    rw [hbin] at hxlo
    linarith
  have hxy : x - y < delta := by
    rw [← sub_div] at hxyq
    exact (div_lt_one hdelta).mp hxyq
  have hyx : y - x < delta := by
    rw [← sub_div] at hyxq
    exact (div_lt_one hdelta).mp hyxq
  rw [abs_lt]
  exact And.intro (by linarith) hxy
def fejerRankMajorant (N : Nat) (delta : Real) (k : Nat) : Real :=
  if k = 0 then 0
  else min (2 * (N : Real))
    (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2))
theorem fejerRankMajorant_nonneg {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (k : Nat) :
    0 <= fejerRankMajorant N delta k := by
  rw [fejerRankMajorant]
  split_ifs
  · exact le_rfl
  · rw [le_min_iff]
    exact And.intro (by positivity) (by positivity)
theorem fejerRankMajorant_le_diagonal (N : Nat) (delta : Real) (k : Nat) :
    fejerRankMajorant N delta k <= 2 * (N : Real) := by
  rw [fejerRankMajorant]
  split_ifs
  · positivity
  · exact min_le_left _ _
theorem fejerRankMajorant_le_inv {N k : Nat} (hN : 0 < N) (hk : Ne k 0)
    {delta : Real} (hdelta : 0 < delta) :
    fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
  rw [fejerRankMajorant, if_neg hk]
  calc
    min (2 * (N : Real))
        (1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2)) <=
      1 / (2 * (N : Real) * ((k : Real) * delta) ^ 2) := min_le_right _ _
    _ = (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
      field_simp [Nat.ne_of_gt hN, hk, ne_of_gt hdelta]
theorem sum_fejerRankMajorant_le {N : Nat} (hN : 0 < N)
    {delta : Real} (hdelta : 0 < delta) (K : Nat) :
    ∑ k ∈ range K, fejerRankMajorant N delta k <=
      4 * (N : Real) + 5 / (2 * delta) := by
  let a : Real := 1 / ((N : Real) * delta)
  let A : Nat := Nat.ceil a
  have ha0 : 0 < a := by simp [a]; positivity
  have hAone : 1 <= A := Nat.one_le_ceil_iff.mpr ha0
  have hAne : Ne A 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le hAone)
  have hApos : (0 : Real) < A := by exact_mod_cast hAone
  have hAle : a <= (A : Real) := Nat.le_ceil a
  have hAlt : (A : Real) < a + 1 := Nat.ceil_lt_add_one ha0.le
  let head : Finset Nat := (range K).filter fun k => k <= A
  let tail : Finset Nat := (range K).filter fun k => ¬k <= A
  have hhead_subset : head ⊆ range (A + 1) := by
    intro k hk
    simp only [head, mem_filter] at hk
    exact mem_range.mpr (Nat.lt_succ_iff.mpr hk.2)
  have hhead_card : (head.card : Real) <= A + 1 := by
    have hcardNat : head.card <= A + 1 := by
      simpa using Finset.card_le_card hhead_subset
    exact_mod_cast hcardNat
  have hhead : ∑ k ∈ head, fejerRankMajorant N delta k <=
      2 * (N : Real) * (A + 1) := by
    calc
      ∑ k ∈ head, fejerRankMajorant N delta k <=
          ∑ k ∈ head, 2 * (N : Real) :=
        Finset.sum_le_sum fun k hk => fejerRankMajorant_le_diagonal N delta k
      _ = head.card * (2 * (N : Real)) := by simp
      _ <= 2 * (N : Real) * (A + 1) := by
        nlinarith
  have hhead_final : ∑ k ∈ head, fejerRankMajorant N delta k <=
      4 * (N : Real) + 2 / delta := by
    apply hhead.trans
    have hAone' : (A : Real) + 1 <= a + 2 := by linarith
    calc
      2 * (N : Real) * ((A : Real) + 1) <=
          2 * (N : Real) * (a + 2) := by gcongr
      _ = 4 * (N : Real) + 2 / delta := by
        dsimp [a]
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
        ring
  have htail_subset : tail ⊆ Ioc A (max A K) := by
    intro k hk
    simp only [tail, mem_filter, mem_range] at hk
    exact mem_Ioc.mpr ⟨Nat.lt_of_not_ge hk.2, (Nat.le_of_lt hk.1).trans (le_max_right _ _)⟩
  have htail_inv : ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <= ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) <=
          ∑ k ∈ Ioc A (max A K), (((k : Real) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg htail_subset (by
          intro k hk hnot
          positivity)
      _ <= (A : Real)⁻¹ - (((max A K : Nat) : Real)⁻¹) :=
        sum_Ioc_inv_sq_le_sub hAne (le_max_left _ _)
      _ <= (A : Real)⁻¹ := by
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have htail : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
    calc
      ∑ k ∈ tail, fejerRankMajorant N delta k <=
          ∑ k ∈ tail,
            (1 / (2 * (N : Real) * delta ^ 2)) * (((k : Real) ^ 2)⁻¹) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA : A < k := by
          simp only [tail, mem_filter] at hk
          exact Nat.lt_of_not_ge hk.2
        have hk0 : Ne k 0 := by omega
        exact fejerRankMajorant_le_inv hN hk0 hdelta
      _ = (1 / (2 * (N : Real) * delta ^ 2)) *
          ∑ k ∈ tail, (((k : Real) ^ 2)⁻¹) := by rw [Finset.mul_sum]
      _ <= (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) := by
        gcongr
  have hAinv : ((A : Real)⁻¹) <= (N : Real) * delta := by
    apply (inv_le_iff_one_le_mul₀ hApos).2
    have hmul := mul_le_mul_of_nonneg_left hAle
      (mul_nonneg (Nat.cast_nonneg N) hdelta.le)
    have hcancel : (N : Real) * delta * a = 1 := by
      dsimp [a]
      field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
    nlinarith
  have htail_final : ∑ k ∈ tail, fejerRankMajorant N delta k <=
      1 / (2 * delta) := by
    apply htail.trans
    calc
      (1 / (2 * (N : Real) * delta ^ 2)) * ((A : Real)⁻¹) <=
          (1 / (2 * (N : Real) * delta ^ 2)) * ((N : Real) * delta) := by
        gcongr
      _ = 1 / (2 * delta) := by
        field_simp [Nat.ne_of_gt hN, ne_of_gt hdelta]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (range K) (fun k => k <= A) (fejerRankMajorant N delta)
  change (∑ k ∈ head, fejerRankMajorant N delta k) +
      (∑ k ∈ tail, fejerRankMajorant N delta k) =
        ∑ k ∈ range K, fejerRankMajorant N delta k at hsplit
  calc
    ∑ k ∈ range K, fejerRankMajorant N delta k =
        (∑ k ∈ head, fejerRankMajorant N delta k) +
          (∑ k ∈ tail, fejerRankMajorant N delta k) := hsplit.symm
    _ <= (4 * (N : Real) + 2 / delta) + 1 / (2 * delta) :=
      add_le_add hhead_final htail_final
    _ = 4 * (N : Real) + 5 / (2 * delta) := by ring
theorem sum_le_sum_range_of_injective {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι -> Nat) (K : Nat)
    (he : ∀ i ∈ s, e i < K) (hinj : Set.InjOn e (s : Set ι))
    (g : Nat -> Real) (hg : ∀ k, 0 <= g k)
    (w : ι -> Real) (hw : ∀ i ∈ s, w i <= g (e i)) :
    ∑ i ∈ s, w i <= ∑ k ∈ range K, g k := by
  have hsubset : s.image e ⊆ range K := by
    intro k hk
    rw [mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact mem_range.mpr (he i hi)
  calc
    ∑ i ∈ s, w i <= ∑ i ∈ s, g (e i) :=
      Finset.sum_le_sum fun i hi => hw i hi
    _ = ∑ k ∈ s.image e, g k := (Finset.sum_image hinj).symm
    _ <= ∑ k ∈ range K, g k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hnot
        exact hg k)
theorem packedFejerSum {ι : Type*} [DecidableEq ι]
    {N : Nat} (hN : 0 < N) {delta : Real} (hdelta : 0 < delta)
    (s : Finset ι) (d : ι -> Real)
    (hd0 : ∀ i ∈ s, delta <= d i) (hd1 : ∀ i ∈ s, d i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, Ne i j -> delta <= |d i - d j|)
    (w : ι -> Real)
    (hw : ∀ i ∈ s, w i <=
      min (2 * (N : Real)) (1 / (2 * (N : Real) * d i ^ 2))) :
    ∑ i ∈ s, w i <= 4 * (N : Real) + 5 / (2 * delta) := by
  let e : ι -> Nat := fun i => packingBin delta (d i)
  let K : Nat := Nat.ceil (1 / delta)
  have hdnonneg : ∀ i ∈ s, 0 <= d i := by
    intro i hi
    exact hdelta.le.trans (hd0 i hi)
  have heinj : Set.InjOn e (s : Set ι) := by
    intro i hi j hj heq
    by_contra hij
    have hlt := abs_sub_lt_of_packingBin_eq hdelta
      (hdnonneg i hi) (hdnonneg j hj) heq
    exact (not_lt_of_ge (hsep i hi j hj hij)) hlt
  have heK : ∀ i ∈ s, e i < K := by
    intro i hi
    apply Nat.floor_lt_ceil_of_lt_of_pos
    · exact (div_lt_div_iff_of_pos_right hdelta).2 (hd1 i hi)
    · positivity
  have hweight : ∀ i ∈ s, w i <= fejerRankMajorant N delta (e i) := by
    intro i hi
    have hquot : ((1 : Nat) : Real) <= d i / delta :=
      (le_div_iff₀ hdelta).2 (by simpa using hd0 i hi)
    have heone : 1 <= e i := Nat.le_floor hquot
    have he0 : Ne (e i) 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le heone)
    have hfloor : ((e i : Nat) : Real) <= d i / delta :=
      Nat.floor_le (div_nonneg (hdnonneg i hi) hdelta.le)
    have helower : (e i : Real) * delta <= d i := by
      have hmul := mul_le_mul_of_nonneg_right hfloor hdelta.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hdelta)] at hmul
    apply (hw i hi).trans
    rw [fejerRankMajorant, if_neg he0]
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le
    · positivity
    · have hesq : ((e i : Real) * delta) ^ 2 <= d i ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) helower 2
      nlinarith [show (0 : Real) < N by exact_mod_cast hN]
  calc
    ∑ i ∈ s, w i <= ∑ k ∈ range K, fejerRankMajorant N delta k :=
      sum_le_sum_range_of_injective s e K heK heinj
        (fejerRankMajorant N delta)
        (fejerRankMajorant_nonneg hN hdelta) w hweight
    _ <= 4 * (N : Real) + 5 / (2 * delta) :=
      sum_fejerRankMajorant_le hN hdelta K
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.FareyRow -/
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem fareyFejerSubsum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) (s : Finset (FareyIndex Q)) (d : FareyIndex Q -> Real)
    (hdist : ∀ y ∈ s, ratCircleDistance (fareyValue x) (fareyValue y) = d y)
    (hdlt : ∀ y ∈ s, d y < 1)
    (hdiff : ∀ y ∈ s, ∀ z ∈ s,
      |d y - d z| = |(fareyValue y : Real) - (fareyValue z : Real)|)
    (hne : ∀ y ∈ s, Ne x y) :
    ∑ y ∈ s,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  let delta : Real := (1 : Real) / (Q : Real) ^ 2
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  apply packedFejerSum hN hdelta s d
  · intro y hy
    rw [← hdist y hy]
    exact fareyValue_circle_separation hQ (hne y hy)
  · exact hdlt
  · intro y hy z hz hyz
    calc
      delta <= ratCircleDistance (fareyValue y) (fareyValue z) :=
        fareyValue_circle_separation hQ hyz
      _ <= |(fareyValue y : Real) - (fareyValue z : Real)| := by
        exact min_le_left _ _
      _ = |d y - d z| := (hdiff y hy z hz).symm
  · intro y hy
    rw [le_min_iff]
    constructor
    · exact fejerKernel_le N _
    · have hvalue : Ne (fareyValue x) (fareyValue y) := by
        intro hxy
        exact hne y hy (fareyValue_injective Q hxy)
      have hinv := fejerKernel_rat_sub_le hN
          (fareyValue_nonneg x) (fareyValue_lt_one x)
          (fareyValue_nonneg y) (fareyValue_lt_one y) hvalue
      rwa [hdist y hy] at hinv
def fareyIndices (Q : Nat) : Finset (FareyIndex Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
@[simp]
theorem mem_fareyIndices {Q : Nat} (x : FareyIndex Q) : x ∈ fareyIndices Q := by
  rcases x with ⟨q, a⟩
  simp [fareyIndices]
def fareyRightNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
def fareyRightFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue x : Real) < (fareyValue y : Real) ∧
      1 / 2 < (fareyValue y : Real) - (fareyValue x : Real)
def fareyLeftNear {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
def fareyLeftFar {Q : Nat} (x : FareyIndex Q) : Finset (FareyIndex Q) :=
  (fareyIndices Q).filter fun y =>
    (fareyValue y : Real) < (fareyValue x : Real) ∧
      1 / 2 < (fareyValue x : Real) - (fareyValue y : Real)
theorem fareyRightNear_disjoint_rightFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x) (fareyRightFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyRightNear, fareyRightFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
theorem fareyLeftNear_disjoint_leftFar {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyLeftNear x) (fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyNear hyFar
  simp only [fareyLeftNear, fareyLeftFar, mem_filter] at hyNear hyFar
  linarith [hyNear.2.2, hyFar.2.2]
theorem fareyRight_disjoint_left {Q : Nat} (x : FareyIndex Q) :
    Disjoint (fareyRightNear x ∪ fareyRightFar x)
      (fareyLeftNear x ∪ fareyLeftFar x) := by
  rw [Finset.disjoint_left]
  intro y hyRight hyLeft
  simp only [mem_union] at hyRight hyLeft
  rcases hyRight with hyNear | hyFar
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightNear, fareyLeftNear, mem_filter] at hyNear hzNear
      linarith [hyNear.2.1, hzNear.2.1]
    · simp only [fareyRightNear, fareyLeftFar, mem_filter] at hyNear hzFar
      linarith [hyNear.2.1, hzFar.2.1]
  · rcases hyLeft with hzNear | hzFar
    · simp only [fareyRightFar, fareyLeftNear, mem_filter] at hyFar hzNear
      linarith [hyFar.2.1, hzNear.2.1]
    · simp only [fareyRightFar, fareyLeftFar, mem_filter] at hyFar hzFar
      linarith [hyFar.2.1, hzFar.2.1]
theorem fareyOffdiag_partition {Q : Nat} (x : FareyIndex Q) :
    (fareyIndices Q).erase x =
      (fareyRightNear x ∪ fareyRightFar x) ∪
        (fareyLeftNear x ∪ fareyLeftFar x) := by
  ext y
  simp only [mem_erase, mem_fareyIndices, and_true, mem_union,
    fareyRightNear, fareyRightFar, fareyLeftNear, fareyLeftFar, mem_filter]
  constructor
  · intro hy
    have hvalue : Ne (fareyValue y : Real) (fareyValue x : Real) := by
      intro hxy
      have hrat : fareyValue y = fareyValue x := by exact_mod_cast hxy
      exact hy (fareyValue_injective Q hrat)
    rcases lt_or_gt_of_ne hvalue with hyx | hxy
    · by_cases hhalf : (fareyValue x : Real) - (fareyValue y : Real) <= 1 / 2
      · exact Or.inr (Or.inl ⟨trivial, hyx, hhalf⟩)
      · exact Or.inr (Or.inr ⟨trivial, hyx, lt_of_not_ge hhalf⟩)
    · by_cases hhalf : (fareyValue y : Real) - (fareyValue x : Real) <= 1 / 2
      · exact Or.inl (Or.inl ⟨trivial, hxy, hhalf⟩)
      · exact Or.inl (Or.inr ⟨trivial, hxy, lt_of_not_ge hhalf⟩)
  · intro hy
    rcases hy with (⟨_, hxy, _⟩ | ⟨_, hxy, _⟩) |
      (⟨_, hyx, _⟩ | ⟨_, hyx, _⟩)
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hxy
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
    · exact fun heq => by subst y; exact lt_irrefl _ hyx
theorem fareyRightNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightNear x)
    (fun y => (fareyValue y : Real) - (fareyValue x : Real))
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightNear, mem_filter] at hy
    have hx0 : (0 : Real) <= fareyValue x := by
      exact_mod_cast fareyValue_nonneg x
    have hy1 : (fareyValue y : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one y
    linarith
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyRightNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyRightFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyRightFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyRightFar x)
    (fun y => 1 - ((fareyValue y : Real) - (fareyValue x : Real)))
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue y : Real) - (fareyValue x : Real) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hy.2.1)), neg_sub]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyRightFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    rw [show
      (1 - ((fareyValue y : Real) - (fareyValue x : Real))) -
          (1 - ((fareyValue z : Real) - (fareyValue x : Real))) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyRightFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftNear_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftNear x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftNear x)
    (fun y => (fareyValue x : Real) - (fareyValue y : Real))
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_left]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftNear, mem_filter] at hy
    have hx1 : (fareyValue x : Real) < 1 := by
      exact_mod_cast fareyValue_lt_one x
    have hy0 : (0 : Real) <= fareyValue y := by
      exact_mod_cast fareyValue_nonneg y
    linarith
  · intro y hy z hz
    rw [show
      ((fareyValue x : Real) - (fareyValue y : Real)) -
          ((fareyValue x : Real) - (fareyValue z : Real)) =
        -((fareyValue y : Real) - (fareyValue z : Real)) by ring, abs_neg]
  · intro y hy hxy
    subst y
    simp only [fareyLeftNear, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyLeftFar_sum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyLeftFar x,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2)) := by
  apply fareyFejerSubsum hQ hN x (fareyLeftFar x)
    (fun y => 1 - ((fareyValue x : Real) - (fareyValue y : Real)))
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    rw [ratCircleDistance]
    have habs : |(fareyValue x : Real) - (fareyValue y : Real)| =
        (fareyValue x : Real) - (fareyValue y : Real) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hy.2.1))]
    rw [habs, min_eq_right]
    linarith [hy.2.2]
  · intro y hy
    simp only [fareyLeftFar, mem_filter] at hy
    linarith [hy.2.1]
  · intro y hy z hz
    congr 1
    ring
  · intro y hy hxy
    subst y
    simp only [fareyLeftFar, mem_filter] at hy
    exact (lt_irrefl _ hy.2.1)
theorem fareyFejerRowSum {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (x : FareyIndex Q) :
    ∑ y ∈ fareyIndices Q,
        fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real)) <=
      18 * ((N : Real) + (Q : Real) ^ 2) := by
  let f : FareyIndex Q -> Real := fun y =>
    fejerKernel N ((fareyValue x : Real) - (fareyValue y : Real))
  let B : Real := 4 * (N : Real) + 5 / (2 * ((1 : Real) / (Q : Real) ^ 2))
  have hpartition : ∑ y ∈ (fareyIndices Q).erase x, f y =
      (∑ y ∈ fareyRightNear x, f y) + (∑ y ∈ fareyRightFar x, f y) +
        ((∑ y ∈ fareyLeftNear x, f y) + (∑ y ∈ fareyLeftFar x, f y)) := by
    rw [fareyOffdiag_partition]
    rw [Finset.sum_union (fareyRight_disjoint_left x)]
    rw [Finset.sum_union (fareyRightNear_disjoint_rightFar x)]
    rw [Finset.sum_union (fareyLeftNear_disjoint_leftFar x)]
  have hrightNear : ∑ y ∈ fareyRightNear x, f y <= B := by
    exact fareyRightNear_sum hQ hN x
  have hrightFar : ∑ y ∈ fareyRightFar x, f y <= B := by
    exact fareyRightFar_sum hQ hN x
  have hleftNear : ∑ y ∈ fareyLeftNear x, f y <= B := by
    exact fareyLeftNear_sum hQ hN x
  have hleftFar : ∑ y ∈ fareyLeftFar x, f y <= B := by
    exact fareyLeftFar_sum hQ hN x
  have hoffdiag : ∑ y ∈ (fareyIndices Q).erase x, f y <= 4 * B := by
    rw [hpartition]
    linarith
  have hdiag : f x <= 2 * (N : Real) := by
    simpa [f] using fejerKernel_le N 0
  have htotal := add_le_add hoffdiag hdiag
  have hdecomp := Finset.sum_erase_add (fareyIndices Q) f (mem_fareyIndices x)
  change (∑ y ∈ (fareyIndices Q).erase x, f y) + f x =
    ∑ y ∈ fareyIndices Q, f y at hdecomp
  calc
    ∑ y ∈ fareyIndices Q, f y =
        (∑ y ∈ (fareyIndices Q).erase x, f y) + f x := hdecomp.symm
    _ <= 4 * B + 2 * (N : Real) := htotal
    _ <= 18 * ((N : Real) + (Q : Real) ^ 2) := by
      dsimp [B]
      have hQreal : (0 : Real) < Q := by exact_mod_cast hQ
      field_simp [ne_of_gt hQreal]
      nlinarith
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.SmoothMajorant -/
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
def doubledPhaseMatrix {ι : Type*} (L : Nat) (x : ι -> Real)
    (r : Fin L × Fin L) (i : ι) : Complex :=
  additivePhase ((r.1 : Nat) * x i) * additivePhase (-((r.2 : Nat) * x i))
theorem doubledPhase_gram {ι : Type*} (L : Nat) (x : ι -> Real) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (doubledPhaseMatrix L x r i) * doubledPhaseMatrix L x r j =
      phaseSum L (x j - x i) * conj (phaseSum L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [doubledPhaseMatrix, map_mul, conj_additivePhase]
  simp only [neg_neg]
  have hterm (u v : Fin L) :
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := by
    calc
      (additivePhase (-((u : Nat) * x i)) * additivePhase ((v : Nat) * x i)) *
          (additivePhase ((u : Nat) * x j) * additivePhase (-((v : Nat) * x j))) =
        additivePhase (-((u : Nat) * x i) + (v : Nat) * x i) *
          additivePhase ((u : Nat) * x j + (-((v : Nat) * x j))) := by
            rw [additivePhase_add, additivePhase_add]
      _ = additivePhase
          ((-((u : Nat) * x i) + (v : Nat) * x i) +
            ((u : Nat) * x j + (-((v : Nat) * x j)))) :=
        (additivePhase_add _ _).symm
      _ = additivePhase
          ((u : Nat) * (x j - x i) + (-((v : Nat) * (x j - x i)))) := by
        congr 1
        ring
      _ = additivePhase ((u : Nat) * (x j - x i)) *
          additivePhase (-((v : Nat) * (x j - x i))) := additivePhase_add _ _
  simp_rw [hterm]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hpos : (∑ u : Fin L, additivePhase ((u : Nat) * (x j - x i))) =
      phaseSum L (x j - x i) := by
    rw [phaseSum]
    exact (Finset.sum_range (fun u => additivePhase ((u : Real) * (x j - x i)))).symm
  have hneg : (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
      conj (phaseSum L (x j - x i)) := by
    calc
      (∑ v : Fin L, additivePhase (-((v : Nat) * (x j - x i)))) =
          ∑ v : Fin L, conj (additivePhase ((v : Nat) * (x j - x i))) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [conj_additivePhase]
      _ = conj (∑ v : Fin L, additivePhase ((v : Nat) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (phaseSum L (x j - x i)) := by rw [hpos]
  rw [hpos, hneg]
theorem norm_doubledPhase_gram {ι : Type*} {N : Nat} (hN : 0 < N)
    (x : ι -> Real) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (doubledPhaseMatrix (2 * N) x r i) *
          doubledPhaseMatrix (2 * N) x r j‖ =
      (N : Real) * fejerKernel (2 * N) (x j - x i) := by
  rw [doubledPhase_gram, norm_mul, norm_conj]
  unfold fejerKernel
  have hNreal : Ne (N : Real) 0 := by exact_mod_cast Nat.ne_of_gt hN
  push_cast
  field_simp [hNreal]
theorem fareyDoubledWindowEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ r ∈ (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N)
            (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 <=
      ((N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2)) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  let xv : FareyIndex Q -> Real := fun y => (fareyValue y : Real)
  let k : FareyIndex Q -> FareyIndex Q -> Real := fun i j =>
    (N : Real) * fejerKernel (2 * N) (xv j - xv i)
  apply complexGramSchurBoundFinset
    (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (fareyIndices Q) (doubledPhaseMatrix (2 * N) xv) b k
  · intro i hi j hj
    dsimp [k]
    exact mul_nonneg (Nat.cast_nonneg N) (fejerKernel_nonneg _ _)
  · intro i hi j hj
    dsimp [k, xv]
    congr 1
    rw [show (fareyValue j : Real) - (fareyValue i : Real) =
      -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
  · intro i hi
    have hrow := fareyFejerRowSum hQ
      (Nat.mul_pos (by norm_num : 0 < 2) hN) i
    dsimp [k, xv]
    calc
      ∑ j ∈ fareyIndices Q, (N : Real) *
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) =
        (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue j : Real) - (fareyValue i : Real)) := by
            rw [Finset.mul_sum]
      _ = (N : Real) * ∑ j ∈ fareyIndices Q,
          fejerKernel (2 * N) ((fareyValue i : Real) - (fareyValue j : Real)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [show (fareyValue j : Real) - (fareyValue i : Real) =
          -((fareyValue i : Real) - (fareyValue j : Real)) by ring, fejerKernel_neg]
      _ <= (N : Real) *
          (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2)) := by
        gcongr
      _ = (N : Real) * 18 * ((2 * N : Nat) + (Q : Real) ^ 2) := by ring
  · intro i hi j hj
    simpa using (norm_doubledPhase_gram hN xv i j).le
def fareyDualSample {Q : Nat} (b : FareyIndex Q -> Complex) (n : Nat) : Complex :=
  ∑ i ∈ fareyIndices Q,
    additivePhase ((n : Real) * (fareyValue i : Real)) * b i
def doubledWindowEmbedding (N : Nat) :
    Fin N × Fin N -> Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
theorem doubledWindowEmbedding_injective (N : Nat) :
    Function.Injective (doubledWindowEmbedding N) := by
  intro p q hpq
  have hsecond : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) hpq
  have hfirst : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) hpq
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact hsecond
theorem doubledWindowEmbedding_apply {Q N : Nat}
    (b : FareyIndex Q -> Complex) (p : Fin N × Fin N) :
    ∑ i ∈ fareyIndices Q,
        doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real))
          (doubledWindowEmbedding N p) i * b i =
      fareyDualSample b p.1.1 := by
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [doubledPhaseMatrix, doubledWindowEmbedding, fareyDualSample]
  congr 1
  rw [← additivePhase_add]
  congr 1
  push_cast
  ring
theorem fareyDualSample_le_doubledWindow {Q N : Nat}
    (b : FareyIndex Q -> Complex) :
    (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ fareyIndices Q,
          doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) -> Real := fun r =>
    ‖∑ i ∈ fareyIndices Q,
      doubledPhaseMatrix (2 * N) (fun y => (fareyValue y : Real)) r i * b i‖ ^ 2
  have hinj := doubledWindowEmbedding_injective N
  have hle := sum_comp_le_sum_of_injective (doubledWindowEmbedding N) hinj g
    (fun r => sq_nonneg _)
  have heq : ∑ p : Fin N × Fin N, g (doubledWindowEmbedding N p) =
      (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, doubledWindowEmbedding_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [← heq]
  exact hle
theorem fareyDualEnergy {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (b : FareyIndex Q -> Complex) :
    ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by
  have hmajor := fareyDualSample_le_doubledWindow (N := N) b
  have hwindow := fareyDoubledWindowEnergy hQ hN b
  have hmul : (N : Real) * ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      (N : Real) *
        (18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
          ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2) := by
    exact hmajor.trans (by simpa [mul_assoc] using hwindow)
  have hNreal : (0 : Real) < N := by exact_mod_cast hN
  have hbase : ∑ n : Fin N, ‖fareyDualSample b n.1‖ ^ 2 <=
      18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) *
        ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left hNreal).mp hmul
  apply hbase.trans
  have hmass : 0 <= ∑ i ∈ fareyIndices Q, ‖b i‖ ^ 2 := by positivity
  have hcoef : 18 * (((2 * N : Nat) : Real) + (Q : Real) ^ 2) <=
      36 * ((N : Real) + (Q : Real) ^ 2) := by
    push_cast
    nlinarith [sq_nonneg (Q : Real)]
  exact mul_le_mul_of_nonneg_right hcoef hmass
def fareyAdditiveSample {Q : Nat} (a : Nat -> Complex) (N : Nat)
    (i : FareyIndex Q) : Complex :=
  ∑ n ∈ range N,
    a n * additivePhase ((n : Real) * (fareyValue i : Real))
theorem fareyAdditive_duality {Q N : Nat} (a : Nat -> Complex) :
    (((∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 : Real) : Real) :
        Complex) =
      ∑ n ∈ range N, a n *
        fareyDualSample (Q := Q)
          (fun i : FareyIndex Q => conj (fareyAdditiveSample (Q := Q) a N i)) n := by
  have hterm (z : Complex) : ((‖z‖ ^ 2 : Real) : Complex) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [Complex.ofReal_sum]
  simp_rw [hterm, fareyAdditiveSample, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fareyDualSample, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem additiveLargeSieve {Q N : Nat} (hQ : 0 < Q) (hN : 0 < N)
    (a : Nat -> Complex) :
    ∑ i ∈ fareyIndices Q, ‖fareyAdditiveSample a N i‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : FareyIndex Q -> Complex := fun i => fareyAdditiveSample a N i
  let E : Real := ∑ i ∈ fareyIndices Q, ‖S i‖ ^ 2
  let mass : Real := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : FareyIndex Q -> Complex := fun i => conj (S i)
  let T : Nat -> Complex := fun n => fareyDualSample b n
  let B : Real := 36 * ((N : Real) + (Q : Real) ^ 2)
  have hE0 : 0 <= E := by dsimp [E]; positivity
  have hid := fareyAdditive_duality (Q := Q) (N := N) a
  change (E : Complex) = ∑ n ∈ range N, a n * T n at hid
  have hnorm : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : Complex)‖ := by simp [abs_of_nonneg hE0]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm hid
  have htri : E <= ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := hnorm
      _ <= ∑ n ∈ range N, ‖a n * T n‖ := norm_sum_le _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [norm_mul]
  have hsq : E ^ 2 <= (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    pow_le_pow_left₀ hE0 htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have hpre : E ^ 2 <= mass * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact hsq.trans (by simpa [mass] using hcs)
  have hdualFin := fareyDualEnergy hQ hN b
  have hdual : ∑ n ∈ range N, ‖T n‖ ^ 2 <= B * E := by
    rw [Finset.sum_range]
    simpa [T, B, b, E] using hdualFin
  have hmass0 : 0 <= mass := by dsimp [mass]; positivity
  have hE2 : E ^ 2 <= mass * (B * E) :=
    hpre.trans (mul_le_mul_of_nonneg_left hdual hmass0)
  by_cases hEz : E = 0
  · change E <= B * mass
    rw [hEz]
    dsimp [B, mass]
    positivity
  · have hEpos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hEz)
    have hcancel : E <= mass * B := by
      apply (mul_le_mul_iff_of_pos_right hEpos).mp
      nlinarith [hE2]
    change E <= B * mass
    nlinarith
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
theorem sum_int_Ioc_eq_sum_range {R : Type*} [AddCommMonoid R]
    (f : Int -> R) (M : Int) (N : Nat) :
    ∑ n ∈ Ioc M (M + (N : Int)), f n =
      ∑ k ∈ range N, f (M + (k : Int) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hle : M <= M + (N : Int) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hle]
      rw [Finset.sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def shiftedIntervalCoefficients (a : Int -> Complex) (M : Int) (k : Nat) : Complex :=
  a (M + (k : Int) + 1)
theorem intervalAdditiveResidueSum_eq_phase_mul_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q u =
      additivePhase (((M + 1 : Int) : Real) * (unitFraction u : Real)) *
        fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [intervalAdditiveResidueSum, sum_int_Ioc_eq_sum_range]
  unfold fareyAdditiveSample shiftedIntervalCoefficients fareyValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← additivePhase_int_unitFraction (M + (k : Int) + 1) u]
  rw [show (((M + (k : Int) + 1 : Int) : Real) * (unitFraction u : Real)) =
      (((M + 1 : Int) : Real) * (unitFraction u : Real)) +
        ((k : Real) * (unitFraction u : Real)) by
    push_cast
    ring]
  rw [additivePhase_add]
  ring
theorem norm_intervalAdditiveResidueSum_eq_fareySample
    {Q q : Nat} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : Int -> Complex) (M : Int) (N : Nat) (u : (ZMod q)ˣ) :
    ‖intervalAdditiveResidueSum a M N q u‖ =
      ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [intervalAdditiveResidueSum_eq_phase_mul_fareySample hq a M N u]
  rw [norm_mul, norm_additivePhase, one_mul]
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
theorem sum_modulusAdditiveEnergy_eq_fareySamples
    (Q : Nat) (a : Int -> Complex) (M : Int) (N : Nat) :
    ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q =
      ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 := by
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 Q) (modulusAdditiveEnergy a M N)]
  apply Finset.sum_congr rfl
  intro q hqattach
  let _ : NeZero q.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp q.2).1⟩
  rw [modulusAdditiveEnergy_eq]
  apply Finset.sum_congr rfl
  intro u hu
  rw [norm_intervalAdditiveResidueSum_eq_fareySample q.2 a M N u]
theorem characterLargeSieveNat (M : Int) (N Q : Nat) (a : Int -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
  by_cases hNzero : N = 0
  · subst N
    simp [intervalCharacterSum]
  have hN : 0 < N := Nat.pos_of_ne_zero hNzero
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQ
  have hfixed :
      (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖intervalCharacterSum a M N q chi‖ ^ 2) <=
        ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := by
    apply Finset.sum_le_sum
    intro q hq
    let _ : NeZero q := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp hq).1⟩
    rw [modulusAdditiveEnergy_eq]
    exact weightedPrimitiveCharacterSum_le_additive a M N
  calc
    _ <= ∑ q ∈ Icc 1 Q, modulusAdditiveEnergy a M N q := hfixed
    _ = ∑ i ∈ fareyIndices Q,
        ‖fareyAdditiveSample (shiftedIntervalCoefficients a M) N i‖ ^ 2 :=
      sum_modulusAdditiveEnergy_eq_fareySamples Q a M N
    _ <= 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ k ∈ range N, ‖shiftedIntervalCoefficients a M k‖ ^ 2 :=
      additiveLargeSieve hQpos hN (shiftedIntervalCoefficients a M)
    _ = 36 * ((N : Real) + (Q : Real) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : Int)), ‖a n‖ ^ 2 := by
      rw [sum_int_Ioc_eq_sum_range (fun n => ‖a n‖ ^ 2) M N]
      rfl
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Assembly.VaughanMeanValue.Bilinear -/
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
abbrev PrimitiveCharacterIndex :=
  Sigma fun q : Nat => DirichletCharacter Complex q
def primitiveCharacterIndices (Q : Nat) : Finset PrimitiveCharacterIndex :=
  (Icc 1 Q).sigma primitiveCharacters
theorem positiveCharacterEnergy (M Q : Nat) (a : Nat -> Complex)
    (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2 <=
      36 * ((M : Real) + (Q : Real) ^ 2) * positiveCoefficientMass a M := by
  simpa [positiveCharacterSum, positiveCoefficientMass] using
    (characterLargeSieveNat 0 M Q (positiveIntervalCoefficients a) hQ)
theorem nonmaximalBilinearLargeSieve
    (M N Q : Nat) (a b : Nat -> Complex) (hQ : 1 <= Q) :
    ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct a b M N q chi‖ <=
      Real.sqrt (36 * ((M : Real) + (Q : Real) ^ 2) *
          positiveCoefficientMass a M) *
        Real.sqrt (36 * ((N : Real) + (Q : Real) ^ 2) *
          positiveCoefficientMass b N) := by
  let weight : PrimitiveCharacterIndex -> Real := fun i =>
    (i.1 : Real) / (i.1.totient : Real)
  let left : PrimitiveCharacterIndex -> Real := fun i =>
    ‖positiveCharacterSum a M i.1 i.2‖
  let right : PrimitiveCharacterIndex -> Real := fun i =>
    ‖positiveCharacterSum b N i.1 i.2‖
  let leftWeighted : PrimitiveCharacterIndex -> Real := fun i =>
    Real.sqrt (weight i) * left i
  let rightWeighted : PrimitiveCharacterIndex -> Real := fun i =>
    Real.sqrt (weight i) * right i
  have hweight (i : PrimitiveCharacterIndex) (hi : i ∈ primitiveCharacterIndices Q) :
      0 <= weight i := by
    dsimp [weight]
    positivity
  have hleftSquare :
      ∑ i ∈ primitiveCharacterIndices Q, leftWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum a M q chi‖ ^ 2 := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    dsimp [leftWeighted, weight, left]
    rw [mul_pow, Real.sq_sqrt hw]
  have hrightSquare :
      ∑ i ∈ primitiveCharacterIndices Q, rightWeighted i ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q, ‖positiveCharacterSum b N q chi‖ ^ 2 := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    dsimp [rightWeighted, weight, right]
    rw [mul_pow, Real.sq_sqrt hw]
  have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt
    (primitiveCharacterIndices Q) leftWeighted rightWeighted
  have hflatten :
      (∑ q ∈ Icc 1 Q, ((q : Real) / (q.totient : Real)) *
          ∑ chi ∈ primitiveCharacters q,
            ‖bilinearCharacterProduct a b M N q chi‖) =
        ∑ i ∈ primitiveCharacterIndices Q, leftWeighted i * rightWeighted i := by
    unfold primitiveCharacterIndices
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hw : 0 <= (q : Real) / (q.totient : Real) := by positivity
    rw [show bilinearCharacterProduct a b M N q chi =
      positiveCharacterSum a M q chi * positiveCharacterSum b N q chi by rfl]
    rw [norm_mul]
    dsimp [leftWeighted, rightWeighted, weight, left, right]
    calc
      ((q : Real) / (q.totient : Real)) *
          (‖positiveCharacterSum a M q chi‖ *
            ‖positiveCharacterSum b N q chi‖) =
        (Real.sqrt ((q : Real) / (q.totient : Real)) *
            Real.sqrt ((q : Real) / (q.totient : Real))) *
          ‖positiveCharacterSum a M q chi‖ *
          ‖positiveCharacterSum b N q chi‖ := by
            rw [Real.mul_self_sqrt hw]
            ring
      _ = (Real.sqrt ((q : Real) / (q.totient : Real)) *
              ‖positiveCharacterSum a M q chi‖) *
            (Real.sqrt ((q : Real) / (q.totient : Real)) *
              ‖positiveCharacterSum b N q chi‖) := by ring
  rw [hflatten]
  apply hcauchy.trans
  rw [hleftSquare, hrightSquare]
  have hleftEnergy := positiveCharacterEnergy M Q a hQ
  have hrightEnergy := positiveCharacterEnergy N Q b hQ
  gcongr
end BombieriVinogradov.VaughanMeanValue
end
end
/- BombieriVinogradov.Assembly.VaughanMeanValue.FourierBridge -/
section
noncomputable section
open Complex Finset MeasureTheory Real Set
open scoped BigOperators FourierTransform
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.LogCutoff
theorem positiveCharacterSum_eq_sum_nat (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) :
    positiveCharacterSum a M q chi =
      ∑ m ∈ Icc 1 M, a m * chi (m : ZMod q) := by
  unfold positiveCharacterSum intervalCharacterSum
  apply Finset.sum_bij (fun n _ => n.toNat)
  · intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hnpos : (0 : Int) < n := by omega
    have hnle : n <= (M : Int) := by omega
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr fun hzero =>
        (not_le_of_gt hnpos) (Int.toNat_eq_zero.mp hzero)
    · have hcast : (n.toNat : Int) <= (M : Int) := by
        simpa [Int.toNat_of_nonneg hnpos.le] using hnle
      exact_mod_cast hcast
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_Ioc] at hn₁ hn₂
    have hn₁pos : (0 : Int) < n₁ := by omega
    have hn₂pos : (0 : Int) < n₂ := by omega
    calc
      n₁ = (n₁.toNat : Int) := (Int.toNat_of_nonneg hn₁pos.le).symm
      _ = (n₂.toNat : Int) := by exact_mod_cast heq
      _ = n₂ := Int.toNat_of_nonneg hn₂pos.le
  · intro m hm
    refine ⟨(m : Int), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]
      constructor
      · exact_mod_cast (show 0 < m from (Finset.mem_Icc.mp hm).1)
      · simpa using (show (m : Int) <= (M : Int) by
          exact_mod_cast (Finset.mem_Icc.mp hm).2)
    · simp
  · intro n hn
    have hnpos : (0 : Int) <= n := by
      have := Finset.mem_Ioc.mp hn
      omega
    rw [show n = (n.toNat : Int) by exact (Int.toNat_of_nonneg hnpos).symm]
    simp [positiveIntervalCoefficients]
end BombieriVinogradov.VaughanMeanValue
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
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- BombieriVinogradov.Helpers.RealAnalysis.QuadraticAbelBoundary -/
section
namespace BombieriVinogradov.RealAnalysis
theorem quadratic_div_boundary_le (a b c q r : Real)
    (ha : 0 <= a) (hr : 0 < r) (hrq : r <= q) :
    (a + b * q + c * q ^ 2) / q <= a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hqZero : Ne q 0 := by positivity
  have hIdentity : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp
  have hConstant : a / q <= a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hIdentity]
  linarith
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.QuadraticAbelKernel -/
section
namespace BombieriVinogradov.RealAnalysis
theorem quadratic_div_reciprocal_kernel_le (a b c k : Real) (hc : 0 <= c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) <=
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hkZero : Ne k 0 := by positivity
  have hkOne : Ne (k + 1) 0 := by positivity
  have hIdentity : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp
    ring
  have hRemainder : 0 <= c / (k + 1) := by positivity
  rw [hIdentity]
  linarith
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalDifference -/
section
namespace BombieriVinogradov.RealAnalysis
theorem mul_sub_reciprocal_eq_div_mul (a x : Real)
    (hx : Ne x 0) (hxOne : Ne (x + 1) 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp
  ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalKernelSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_reciprocal_product_Ico {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) =
      1 / (R : Real) - 1 / (Q : Real) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : Real) < (Q : Real) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : Real) - 1 / ((Q : Real) + 1) =
        1 / ((Q : Real) * ((Q : Real) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : Real)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, <- hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
theorem sum_reciprocal_product_Ico_le {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) * ((k : Real) + 1))) <=
      1 / (R : Real) := by
  rw [sum_reciprocal_product_Ico hR hRQ]
  have hInv : (0 : Real) <= 1 / (Q : Real) := by positivity
  linarith
end BombieriVinogradov.RealAnalysis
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
/- BombieriVinogradov.Helpers.RealAnalysis.ShiftedHarmonicIco -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_add_one_Ico_le {R Q : Nat} (hR : 1 <= R) :
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
      1 + Real.log (Q : Real) := by
  have hSubset : forall k, (Finset.Ico R Q : Set Nat) k ->
      (Finset.Icc 1 Q : Set Nat) k := by
    intro k hk
    exact Finset.mem_Icc.mpr (And.intro (hR.trans (Finset.mem_Ico.mp hk).1)
      (Finset.mem_Ico.mp hk).2.le)
  calc
    Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) <=
        Finset.sum (Finset.Ico R Q) (fun k => 1 / (k : Real)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
      exact one_div_le_one_div_of_le hkReal (by linarith)
    _ <= Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k : Real)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun k _ _ => by positivity)
    _ <= 1 + Real.log (Q : Real) := sum_one_div_Icc_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.QuadraticAbelKernelSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_quadratic_div_reciprocal_kernel_le (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
      a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
  have hCard : ((Finset.Ico R Q).card : Real) <= (Q : Real) := by
    rw [Nat.card_Ico]
    exact Nat.cast_le.mpr (Nat.sub_le Q R)
  have hConstant := mul_le_mul_of_nonneg_left
    (sum_reciprocal_product_Ico_le hR hRQ) ha
  have hLinear := mul_le_mul_of_nonneg_left
    (sum_one_div_add_one_Ico_le (Q := Q) hR) hb
  have hQuadratic := mul_le_mul_of_nonneg_right hCard hc
  calc
    Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) <=
        Finset.sum (Finset.Ico R Q)
          (fun k => a / ((k : Real) * ((k : Real) + 1)) +
            b / ((k : Real) + 1) + c) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
        (hR.trans (Finset.mem_Ico.mp hk).1)
      exact quadratic_div_reciprocal_kernel_le a b c (k : Real) hc
        (Nat.cast_pos.mpr hkPos)
    _ = a * Finset.sum (Finset.Ico R Q)
          (fun k => 1 / ((k : Real) * ((k : Real) + 1))) +
        b * Finset.sum (Finset.Ico R Q) (fun k => 1 / ((k : Real) + 1)) +
        ((Finset.Ico R Q).card : Real) * c := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_one_div]
    _ <= a * (1 / (R : Real)) + b * (1 + Real.log (Q : Real)) + (Q : Real) * c :=
      add_le_add (add_le_add hConstant hLinear) hQuadratic
    _ = a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real) := by
      rw [mul_one_div]
      ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalAbelSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_div_eq_abel (F : Nat -> Real) {R Q : Nat}
    (hR : 1 <= R) (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) =
      Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : Real)) hRQ
  simp only [mul_one_div] at hAbel
  rw [hAbel]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkPos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hR.trans (Finset.mem_Ico.mp hk).1)
  have hkReal : (0 : Real) < (k : Real) := Nat.cast_pos.mpr hkPos
  simp only [Nat.cast_add, Nat.cast_one]
  exact mul_sub_reciprocal_eq_div_mul (Finset.sum (Finset.Icc 1 k) F) (k : Real)
    (by positivity) (by positivity)
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.QuadraticCumulativeTail -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_div_le_of_quadratic_partial_sums (F : Nat -> Real) (a b c : Real)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= a + b * (k : Real) + c * (k : Real) ^ 2) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) + 2 * c * (Q : Real) := by
  have hRReal : (0 : Real) < (R : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hRQReal : (R : Real) <= (Q : Real) := Nat.cast_le.mpr hRQ
  have hBoundary : Finset.sum (Finset.Icc 1 Q) F / (Q : Real) <=
      a / (R : Real) + b + c * (Q : Real) :=
    (div_le_div_of_nonneg_right (hBound Q (hR.trans hRQ) (Nat.le_refl Q))
      (Nat.cast_nonneg Q)).trans
      (quadratic_div_boundary_le a b c (Q : Real) (R : Real) ha hRReal hRQReal)
  have hKernel :
      Finset.sum (Finset.Ico R Q)
        (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
      Finset.sum (Finset.Ico R Q)
        (fun k => (a + b * (k : Real) + c * (k : Real) ^ 2) /
          ((k : Real) * ((k : Real) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact div_le_div_of_nonneg_right
      (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
      (by positivity)
  have hKernelBound := hKernel.trans
    (sum_quadratic_div_reciprocal_kernel_le a b c ha hb hc hR hRQ)
  have hDiscard : 0 <= Finset.sum (Finset.Icc 1 R) F / (R : Real) :=
    div_nonneg (Finset.sum_nonneg (fun n _ => hF n)) (Nat.cast_nonneg R)
  rw [sum_Ioc_div_eq_abel F hR hRQ]
  calc
    Finset.sum (Finset.Icc 1 Q) F / (Q : Real) -
        Finset.sum (Finset.Icc 1 R) F / (R : Real) +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F / ((k : Real) * ((k : Real) + 1))) <=
        (a / (R : Real) + b + c * (Q : Real)) +
          (a / (R : Real) + b * (1 + Real.log (Q : Real)) + c * (Q : Real)) := by
      linarith
    _ = 2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real) := by ring
theorem sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : Nat -> Real) (L a b c : Real) (hL : 0 <= L)
    (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hF : forall n, 0 <= F n)
    {R Q : Nat} (hR : 1 <= R) (hRQ : R <= Q)
    (hBound : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <= L * (a + b * (k : Real) + c * (k : Real) ^ 2)) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
      L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by
  have hScaled : forall k : Nat, 1 <= k -> k <= Q ->
      Finset.sum (Finset.Icc 1 k) F <=
        L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by
    intro k hk hkQ
    calc
      Finset.sum (Finset.Icc 1 k) F <=
          L * (a + b * (k : Real) + c * (k : Real) ^ 2) := hBound k hk hkQ
      _ = L * a + (L * b) * (k : Real) + (L * c) * (k : Real) ^ 2 := by ring
  calc
    Finset.sum (Finset.Ioc R Q) (fun n => F n / (n : Real)) <=
        2 * (L * a) / (R : Real) + (L * b) * (2 + Real.log (Q : Real)) +
          2 * (L * c) * (Q : Real) :=
      sum_Ioc_div_le_of_quadratic_partial_sums F (L * a) (L * b) (L * c)
        (by positivity) (by positivity) (by positivity) hF hR hRQ hScaled
    _ = L * (2 * a / (R : Real) + b * (2 + Real.log (Q : Real)) +
        2 * c * (Q : Real)) := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.CompletePeriod -/
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑ n ∈ range N, chi n = 0 := by
  calc
    ∑ n ∈ range N, chi n = ∑ a : ZMod N, chi a := by
      refine Finset.sum_bij (s := range N) (t := univ)
        (f := fun n : ℕ => chi n) (g := fun a : ZMod N => chi a)
        (fun n _hn => (n : ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val, mem_range.mpr a.val_lt, a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0 := chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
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
/- BombieriVinogradov.Helpers.RealAnalysis.FiniteAverageBound -/
section
universe u
namespace BombieriVinogradov.RealAnalysis
theorem sum_div_le_of_card_le {I : Type u} (s : Finset I) (f : I -> Real)
    {t K : Real} (ht : 0 < t) (hCard : (s.card : Real) <= t)
    (hK : 0 <= K) (hf : forall i, (s : Set I) i -> f i <= K) :
    Finset.sum s f / t <= K := by
  have hSum : Finset.sum s f <= t * K := by
    calc
      Finset.sum s f <= Finset.sum s (fun _ => K) :=
        Finset.sum_le_sum (fun i hi => hf i hi)
      _ = (s.card : Real) * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ <= t * K := mul_le_mul_of_nonneg_right hCard hK
  calc
    Finset.sum s f / t <= t * K / t := div_le_div_of_nonneg_right hSum ht.le
    _ = K := by field_simp
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.PositiveIntervalSplit -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint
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
/- BombieriVinogradov.Helpers.Nat.DivisorSumComparison -/
section
namespace BombieriVinogradov
theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)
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
/- Solution -/
section
namespace BombieriVinogradov
section
theorem bombieriVinogradov (hEst : H1OuterFacts) : _root_.BombieriVinogradov :=
  hEst.prime
end
end BombieriVinogradov
end
/- TwinH2PrimeDistribution -/
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
private theorem residue_discrepancy_le {x : ℝ} {q : ℕ} (hq : 0 < q) (a : (ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact le_ciSup (Set.finite_range (BombieriVinogradov.primeDiscrepancy x q)).bddAbove a
private theorem residue_max_nonneg (x : ℝ) (q : ℕ) (hq : 0 < q) :
    0 ≤ BombieriVinogradov.maxPrimeDiscrepancy x q :=
  (abs_nonneg _).trans (residue_discrepancy_le hq 1)
section
theorem prime_residue_endpoint (hEst : H1OuterFacts) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x ^ (1/3 : ℝ) →
      ∀ a : (ZMod q)ˣ, BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, h⟩ := (BombieriVinogradov.statement_iff_average.mp
    (BombieriVinogradov.bombieriVinogradov (hEst := hEst))) (1/3 : ℝ) (by norm_num) A hA
  refine ⟨C, hC, ?_⟩
  intro x hx q hq hbound a
  have hmem : q ∈ Icc (1:ℕ) ⌊x^(1/3 : ℝ)⌋₊ := Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hbound⟩
  calc
    _ ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := residue_discrepancy_le hq a
    _ ≤ BombieriVinogradov.averagePrimeDiscrepancy x (1/3) := by
      apply Finset.single_le_sum _ hmem
      exact fun i hi => residue_max_nonneg x i (Finset.mem_Icc.mp hi).1
    _ ≤ _ := h x hx
end
end TwinH2.PrimeConditions
end
/- H2PAllModuli -/
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem five_sixths_le_log_quotient {x A : ℝ} (hx : 1 < x)
    (hlog : (Real.log x)^A ≤ x^(1/6 : ℝ)) :
    x^(5/6 : ℝ) ≤ x / (Real.log x)^A := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx) _
  apply (le_div_iff₀ hl).2
  calc
    x^(5/6 : ℝ) * (Real.log x)^A ≤ x^(5/6 : ℝ) * x^(1/6 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num
section
theorem centered_prime_endpoint_all_moduli (hEst : H1OuterFacts) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0 < q →
      ∀ r : ℕ, r.Coprime q →
      |centeredPrimeEndpoint x q r| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, hsmall⟩ := (prime_residue_endpoint (hEst := hEst)) hA
  refine ⟨C+4, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1/6)] with x hx hlog
  intro q hq r hr
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hpower := five_sixths_le_log_quotient hx1 hlog
  by_cases hqsmall : (q:ℝ) ≤ x^(1/3 : ℝ)
  · have hs := hsmall x hx q hq hqsmall (ZMod.unitOfCoprime r hr)
    rw [← ordinaryDefect_endpoint hx0.le hr] at hs
    have hqbound : (q:ℝ) ≤ x / (Real.log x)^A :=
      hqsmall.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hpower)
    calc
      _ ≤ |ordinaryDefect (endpointPrimes x) q r| + q :=
        centeredPrimeEndpoint_le_ordinary hq
      _ ≤ C*x/(Real.log x)^A + x/(Real.log x)^A := add_le_add hs hqbound
      _ = (C+1)*x/(Real.log x)^A := by ring
      _ ≤ (C+4)*x/(Real.log x)^A :=
        div_le_div_of_nonneg_right (by nlinarith) hl.le
  · have hlarge : x^(1/3 : ℝ) ≤ (q:ℝ) := le_of_lt (lt_of_not_ge hqsmall)
    calc
      _ ≤ x/q + 1 + 2*x/Real.sqrt q := centeredPrimeEndpoint_trivial hx0.le hq
      _ ≤ 4*x^(5/6 : ℝ) := large_modulus_scalar hx1.le hq hlarge
      _ ≤ 4*(x/(Real.log x)^A) := mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ ≤ (C+4)*(x/(Real.log x)^A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C+4)*x/(Real.log x)^A := by ring
end
section
theorem centered_prime_interval_all_moduli (hEst : H1OuterFacts) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v, classDefect q r p| ≤ C*T/(Real.log T)^A := by
  obtain ⟨C, hC, he⟩ := (centered_prime_endpoint_all_moduli (hEst := hEst)) hA
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 he
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hpT : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlogT _
  have hscale (x : ℝ) (hx : T ≤ x) (hx2 : x ≤ 2*T) :
      C*x/(Real.log x)^A ≤ 2*C*T/(Real.log T)^A := by
    have hx0 : 0 ≤ x := hTpos.le.trans hx
    have hlogx : Real.log T ≤ Real.log x := Real.log_le_log hTpos hx
    have hpow : (Real.log T)^A ≤ (Real.log x)^A :=
      Real.rpow_le_rpow hlogT.le hlogx (by linarith)
    calc
      _ ≤ C*x/(Real.log T)^A :=
        div_le_div_of_nonneg_left (by positivity) hpT hpow
      _ ≤ C*(2*T)/(Real.log T)^A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hC.le) hpT.le
      _ = _ := by ring
  intro u v hTu huv hvT q hq r hr
  have hu := (hT₀ u (hT0.trans hTu) q hq r hr).trans (hscale u hTu (huv.trans hvT))
  have hv := (hT₀ v (hT0.trans (hTu.trans huv)) q hq r hr).trans
    (hscale v (hTu.trans huv) hvT)
  rw [centeredPrimeInterval_eq_sub huv]
  calc
    _ ≤ |centeredPrimeEndpoint v q r| + |centeredPrimeEndpoint u q r| := abs_sub _ _
    _ ≤ 2*C*T/(Real.log T)^A + 2*C*T/(Real.log T)^A := add_le_add hv hu
    _ = _ := by ring
end
section
theorem prime_interval_siegelWalfisz (hEst : H1OuterFacts) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C, hC, hinterval⟩ := (centered_prime_interval_all_moduli (hEst := hEst)) hA
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [hinterval, eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT : 0 < (Real.log T)^A :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase : 1 ≤ T/(Real.log T)^A := by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul, Real.rpow_one] using hlog
  have hτ : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast divisors_card_pos hd.ne'
  have hω : (d.primeFactors.card : ℝ) ≤ d.divisors.card := by
    exact_mod_cast primeFactors_card_le_divisors_card hd.ne'
  have he := siegelWalfisz_auxiliary (shortPrimeInterval u v)
    (fun p hp => endpointPrimes_prime (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc := hT u v hTu huv hvT q hq r hr
  calc
    _ ≤ |∑ p ∈ shortPrimeInterval u v, classDefect q r p| + d.primeFactors.card := he
    _ ≤ C*T/(Real.log T)^A + (d.divisors.card : ℝ) := add_le_add hc hω
    _ ≤ C*(T/(Real.log T)^A)*(d.divisors.card : ℝ) +
        (T/(Real.log T)^A)*(d.divisors.card : ℝ) := by
      apply add_le_add
      · have hmul := mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith : 0 ≤ T/(Real.log T)^A))
        simpa only [mul_one, mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _ = (C+1)*T*(d.divisors.card : ℝ)/(Real.log T)^A := by ring
end
section
theorem prime_interval_siegelWalfisz_any_power (hEst : H1OuterFacts) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz (hEst := hEst) (A := max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp : (Real.log T)^A ≤ (Real.log T)^(max 1 A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log T) A) hp)
end
section
theorem prime_interval_siegelWalfisz_complex (hEst : H1OuterFacts) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := (prime_interval_siegelWalfisz_any_power (hEst := hEst)) A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr
end
end TwinH2.PrimeConditions
end
/- H2PCharacter -/
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem character_residue_expansion (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ p ∈ s, χ (p : ZMod q)) =
      ∑ r ∈ range q, χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : (∑ r ∈ range q, χ (r : ZMod q)) = 0 :=
    BombieriVinogradov.sum_character_range_modulus_eq_zero χ hχ
  have he (p : ℕ) :
      (∑ r ∈ range q, χ (r : ZMod q) *
        (classDefect q r p : ℂ)) = χ (p : ZMod q) := by
    have hi :
        (∑ r ∈ range q, χ (r : ZMod q) *
          (if p % q = r % q then (1 : ℂ) else 0)) = χ (p : ZMod q) := by
      calc
        _ = ∑ r ∈ range q, if r = p % q then χ (r : ZMod q) else 0 := by
          apply sum_congr rfl
          intro r hr
          have hrmod : r % q = r := Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp : r = p % q
          · simp [hp]
          · simp [hp, Ne.symm hp]
        _ = χ ((p % q : ℕ) : ZMod q) := by
          simp [Nat.mod_lt _ hq]
        _ = χ (p : ZMod q) := by simp
    simp only [classDefect, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hi, ← sum_mul, hz, zero_mul, sub_zero]
  calc
    _ = ∑ p ∈ s, ∑ r ∈ range q,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _ = ∑ r ∈ range q, ∑ p ∈ s,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
theorem character_norm_le_residue_bound (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : ℝ} (hK : 0 ≤ K)
    (hres : ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ s, (classDefect q r p : ℂ)‖ ≤ K) :
    ‖∑ p ∈ s, χ (p : ZMod q)‖ ≤ (q : ℝ)*K := by
  classical
  rw [character_residue_expansion s hq χ hχ]
  calc
    _ ≤ ∑ r ∈ range q, ‖χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range q, K := by
      apply sum_le_sum
      intro r _
      by_cases hr : r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero : χ (r : ZMod q) = 0 :=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero, zero_mul, norm_zero] using hK
    _ = _ := by simp
section
theorem prime_character_siegelWalfisz_auxiliary (hEst : H1OuterFacts) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          χ (p : ZMod q)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := (prime_interval_siegelWalfisz_complex (hEst := hEst)) (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_ge_atTop (3:ℝ)] with T hT hT3
  intro u v hTu huv hvT q d hq hd hqB χ hχ
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hA : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlog _
  have hB : 0 < (Real.log T)^B := Real.rpow_pos_of_pos hlog _
  have hK : 0 ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B) := by positivity
  calc
    _ ≤ (q : ℝ) * (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hT u v hTu huv hvT q d hq hd r hr)
    _ ≤ (Real.log T)^B *
        (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp
end
section
theorem prime_character_siegelWalfisz (hEst : H1OuterFacts) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ shortPrimeInterval u v, χ (p : ZMod q)‖ ≤
        C*T/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := (prime_character_siegelWalfisz_auxiliary (hEst := hEst)) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with T hT
  intro u v hTu huv hvT q hq hqB χ hχ
  simpa using hT u v hTu huv hvT q 1 hq (by norm_num) hqB χ hχ
end
end TwinH2.PrimeConditions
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
theorem coprimeMask_mass_le (a : ℕ → ℂ) (k M : ℕ) :
    positiveCoefficientMass (coprimeMask a k) M ≤ positiveCoefficientMass a M := by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  apply sum_le_sum
  intro n hn
  unfold coprimeMask
  split_ifs
  · exact le_rfl
  · simp
theorem masked_primitive_bilinear (a b : ℕ → ℂ) (k M N Q : ℕ)
    (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      Real.sqrt (36 * ((M : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass b N) := by
  apply (nonmaximalBilinearLargeSieve M N Q (coprimeMask a k)
    (coprimeMask b k) hQ).trans
  gcongr
  · exact coprimeMask_mass_le a k M
  · exact coprimeMask_mass_le b k N
theorem positive_mass_le (a : ℕ → ℂ) (M : ℕ) (A : ℝ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A) :
    positiveCoefficientMass a M ≤ (M : ℝ) * A ^ 2 := by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  calc
    _ ≤ ∑ n ∈ Ioc (0 : ℤ) M, A ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ (norm_nonneg _) (ha n.toNat) 2
    _ = (M : ℝ) * A ^ 2 := by simp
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
section
open Finset
private theorem h1EraseEq {T : Type*} (d e : DecidableEq T) (s : Finset T) (x : T) :
    @Finset.erase T d s x = @Finset.erase T e s x := by
  obtain rfl := Subsingleton.elim d e
  rfl
end
set_option maxHeartbeats 2300000 in
theorem nonprincipal_bilinear_conductor_eq (a b : ℕ → ℂ) (M N q : ℕ)
    (hq : 0 < q) :
    (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖) =
      ∑ d ∈ q.divisors, ∑ chi ∈ (primitiveCharacters d).erase 1,
        ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
          M N d chi‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ q) := fun _ _ => Classical.propDecidable _
  let F := fun (d : ℕ) (chi : DirichletCharacter ℂ d) =>
    ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
      M N d chi‖
  let decQ := fun (z w : DirichletCharacter ℂ q) => FunLike.toDecidableEq z w
  let V := @Finset.erase _ decQ (univ : Finset (DirichletCharacter ℂ q)) 1
  have hV (d : DecidableEq (DirichletCharacter ℂ q)) : @Finset.erase _ d univ 1 = V :=
    h1EraseEq d decQ univ 1
  have h' := BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := q) F
  rw [hV] at h'
  rw [hV]
  calc
    _ = ∑ chi ∈ V, F chi.conductor chi.primitiveCharacter := by
      apply sum_congr rfl
      intro chi hchi
      dsimp only [F]
      rw [← bilinear_changeLevel_mask_of_dvd a b M N chi.conductor_dvd_level hq,
        chi.changeLevel_primitiveCharacter]
    _ = _ := by
      convert h' using 1
theorem inv_totient_product_le (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    1 / ((d * k).totient : ℝ) ≤ (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := by
  have hdphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hkphi : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hphi : (d.totient : ℝ) * k.totient ≤ (d * k).totient := by
    exact_mod_cast Nat.totient_super_multiplicative d k
  calc
    1 / ((d * k).totient : ℝ) ≤ 1 / ((d.totient : ℝ) * k.totient) :=
      one_div_le_one_div_of_le (mul_pos hdphi hkphi) hphi
    _ = _ := by ring
end TwinH2.CharacterBilinear
end
end
/- H2ValueConvolution -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def residueCount (a b : ℕ → ℂ) (M N q : ℕ) (r : ZMod q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if r = ((m * n : ℕ) : ZMod q) then a m * b n else 0
def coprimeCount (a b : ℕ → ℂ) (M N q : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if (m * n).Coprime q then a m * b n else 0
def valueConvolutionDefect (a b : ℕ → ℂ) (M N q : ℕ) (r : ZMod q) : ℂ :=
  residueCount a b M N q r - coprimeCount a b M N q / (q.totient : ℂ)
theorem bilinear_eq_double (a b : ℕ → ℂ) (M N q : ℕ)
    (chi : DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N q chi =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        a m * b n * chi ((m * n : ℕ) : ZMod q) := by
  rw [bilinearCharacterProduct, positiveCharacterSum_eq_sum_nat,
    positiveCharacterSum_eq_sum_nat, sum_mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  simp only [Nat.cast_mul, map_mul]
  ring
theorem bilinear_principal_eq (a b : ℕ → ℂ) (M N q : ℕ) :
    bilinearCharacterProduct a b M N q 1 = coprimeCount a b M N q := by
  rw [bilinear_eq_double]
  unfold coprimeCount
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp
theorem bilinear_orthogonality (a b : ℕ → ℂ) (M N q : ℕ) [NeZero q]
    (r : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter ℂ q,
      chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi) =
      (q.totient : ℂ) * residueCount a b M N q r := by
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        (a m * b n) * ∑ chi : DirichletCharacter ℂ q,
          chi ((r : ZMod q)⁻¹) * chi ((m * n : ℕ) : ZMod q) := by
      simp_rw [bilinear_eq_double, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro chi hchi
      ring
    _ = _ := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) r.isUnit]
      unfold residueCount
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      split_ifs <;> ring
theorem value_defect_eq_nonprincipal (a b : ℕ → ℂ) (M N q : ℕ)
    [NeZero q] (r : (ZMod q)ˣ) :
    valueConvolutionDefect a b M N q r =
      (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi) /
        (q.totient : ℂ) := by
  have hOne : (1 : DirichletCharacter ℂ q) ((r : ZMod q)⁻¹) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe r⁻¹
  have hs := sum_erase_add
    (univ : Finset (DirichletCharacter ℂ q))
    (fun chi => chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi)
    (mem_univ (1 : DirichletCharacter ℂ q))
  rw [hOne, one_mul, bilinear_principal_eq, bilinear_orthogonality] at hs
  have hphi : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (eq_div_iff hphi).mpr
  unfold valueConvolutionDefect
  rw [sub_mul, div_mul_cancel₀ _ hphi, mul_comm]
  exact sub_eq_iff_eq_add.mpr hs.symm
theorem norm_value_defect_le_nonprincipal (a b : ℕ → ℂ) (M N q : ℕ)
    [NeZero q] (r : (ZMod q)ˣ) :
    ‖valueConvolutionDefect a b M N q r‖ ≤
      (1 / (q.totient : ℝ)) *
        ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖bilinearCharacterProduct a b M N q chi‖ := by
  rw [value_defect_eq_nonprincipal, norm_div, Complex.norm_natCast]
  have hn :
      ‖∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi‖ ≤
        ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖bilinearCharacterProduct a b M N q chi‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro chi hchi
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (chi.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖bilinearCharacterProduct a b M N q chi‖) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
    _ = _ := by ring
end TwinH2.CharacterBilinear
end
end
/- H2BilinearTail -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def energyScale (a b : ℕ → ℂ) (M N : ℕ) : ℝ :=
  36 * Real.sqrt (positiveCoefficientMass a M) *
    Real.sqrt (positiveCoefficientMass b N)
theorem energyScale_nonneg (a b : ℕ → ℂ) (M N : ℕ) :
    0 ≤ energyScale a b M N := by
  unfold energyScale
  positivity
private theorem sqrt_factor_le {x t E : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hE : 0 ≤ E) :
    Real.sqrt (36 * (x + t ^ 2) * E) ≤
      6 * (Real.sqrt x + t) * Real.sqrt E := by
  have hs : Real.sqrt (x + t ^ 2) ≤ Real.sqrt x + t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) ht]
  calc
    _ = 6 * Real.sqrt (x + t ^ 2) * Real.sqrt E := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 36 * (x + t ^ 2)),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36)]
      norm_num
    _ ≤ _ := by gcongr
theorem masked_primitive_bilinear_expanded (a b : ℕ → ℂ) (k M N Q : ℕ)
    (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * Q + (Q : ℝ) ^ 2) := by
  have hEa : 0 ≤ positiveCoefficientMass a M := by
    unfold positiveCoefficientMass
    positivity
  have hEb : 0 ≤ positiveCoefficientMass b N := by
    unfold positiveCoefficientMass
    positivity
  apply (masked_primitive_bilinear a b k M N Q hQ).trans
  calc
    _ ≤ (6 * (Real.sqrt M + Q) * Real.sqrt (positiveCoefficientMass a M)) *
        (6 * (Real.sqrt N + Q) * Real.sqrt (positiveCoefficientMass b N)) :=
      mul_le_mul
        (sqrt_factor_le (Nat.cast_nonneg M) (Nat.cast_nonneg Q) hEa)
        (sqrt_factor_le (Nat.cast_nonneg N) (Nat.cast_nonneg Q) hEb)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by unfold energyScale; ring
def tailMajorant (a b : ℕ → ℂ) (M N R Q : ℕ) : ℝ :=
  energyScale a b M N *
    (2 * (Real.sqrt M * Real.sqrt N) / (R : ℝ) +
      (Real.sqrt M + Real.sqrt N) * (2 + Real.log Q) + 2 * Q)
theorem masked_primitive_bilinear_tail (a b : ℕ → ℂ) (k M N R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ q ∈ Ioc R Q, (1 / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤ tailMajorant a b M N R Q := by
  let F : ℕ → ℝ := fun q => ((q : ℝ) / q.totient) *
    ∑ chi ∈ primitiveCharacters q,
      ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖
  have hF : ∀ n, 0 ≤ F n := by intro n; dsimp [F]; positivity
  have hb : ∀ j : ℕ, 1 ≤ j → j ≤ Q →
      ∑ q ∈ Icc 1 j, F q ≤ energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * j + (j : ℝ) ^ 2) := by
    intro j hj hjQ
    exact masked_primitive_bilinear_expanded a b k M N j hj
  have htail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    F (energyScale a b M N) (Real.sqrt M * Real.sqrt N) (Real.sqrt M + Real.sqrt N) 1
    (energyScale_nonneg a b M N) (by positivity) (by positivity) (by norm_num) hF hR hRQ
    (by intro j hj hjQ; simpa only [one_mul] using hb j hj hjQ)
  have heq :
      (∑ q ∈ Ioc R Q, (1 / (q.totient : ℝ)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖) =
        ∑ q ∈ Ioc R Q, F q / (q : ℝ) := by
    apply sum_congr rfl
    intro q hq
    have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le R) (mem_Ioc.mp hq).1
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hphine : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hqpos).ne'
    dsimp [F]
    field_simp [hqne, hphine]
  rw [heq]
  simpa only [tailMajorant, one_mul, mul_one] using htail
end TwinH2.CharacterBilinear
end
end
/- H2ConvolutionMean -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
def primitiveMaskedNorm (a b : ℕ → ℂ) (M N d k : ℕ) : ℝ :=
  ∑ chi ∈ (primitiveCharacters d).erase 1,
    ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖
theorem primitiveMaskedNorm_nonneg (a b : ℕ → ℂ) (M N d k : ℕ) :
    0 ≤ primitiveMaskedNorm a b M N d k := by
  unfold primitiveMaskedNorm
  positivity
def nonprincipalMean (a b : ℕ → ℂ) (M N Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) *
    ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖
def conductorRectangle (a b : ℕ → ℂ) (M N Q : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 Q, (1 / (k.totient : ℝ)) *
    ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k
theorem nonprincipalMean_le_rectangle (a b : ℕ → ℂ) (M N Q : ℕ) :
    nonprincipalMean a b M N Q ≤ conductorRectangle a b M N Q := by
  let h : ℕ → ℕ → ℝ := fun q d =>
    (1 / (q.totient : ℝ)) * primitiveMaskedNorm a b M N d (q / d)
  let g : ℕ → ℕ → ℝ := fun d k =>
    (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) * primitiveMaskedNorm a b M N d k
  have hfirst : nonprincipalMean a b M N Q = ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d := by
    unfold nonprincipalMean
    apply sum_congr rfl
    intro q hq
    rw [nonprincipal_bilinear_conductor_eq a b M N q (mem_Icc.mp hq).1]
    simp only [h, primitiveMaskedNorm, mul_sum]
  have hsecond :
      (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d) ≤
        ∑ d ∈ Icc 1 Q, ∑ k ∈ Icc 1 Q, g d k := by
    apply BombieriVinogradov.sum_divisors_le_sum_product Q h g
    · intro q d hq hd
      have hqmem : q ∈ Icc 1 Q := hq
      have hqpos : 0 < q := by have := (mem_Icc.mp hqmem).1; omega
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hqpos
      have hkpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hqpos hdvd) hdpos
      have hw := inv_totient_product_le d (q / d) hdpos hkpos
      rw [Nat.mul_div_cancel' hdvd] at hw
      exact mul_le_mul_of_nonneg_right hw (primitiveMaskedNorm_nonneg a b M N d (q / d))
    · intro d k hd hk
      dsimp only [g]
      exact mul_nonneg (by positivity) (primitiveMaskedNorm_nonneg a b M N d k)
  apply hfirst.le.trans hsecond |>.trans_eq
  unfold conductorRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  dsimp only [g]
  ring
theorem positive_sum_mask_norm_le (a : ℕ → ℂ) (M q k : ℕ)
    (chi : DirichletCharacter ℂ q) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n, ‖a n‖ ≤ A) :
    ‖positiveCharacterSum (coprimeMask a k) M q chi‖ ≤ (M : ℝ) * A := by
  rw [positiveCharacterSum_eq_sum_nat]
  calc
    _ ≤ ∑ n ∈ Icc 1 M, ‖coprimeMask a k n * chi (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 M, A := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      have hm : ‖coprimeMask a k n‖ ≤ A := by
        unfold coprimeMask
        split_ifs
        · exact ha n
        · simpa using hA
      calc
        _ ≤ ‖coprimeMask a k n‖ * 1 :=
          mul_le_mul_of_nonneg_left (chi.norm_le_one _) (norm_nonneg _)
        _ ≤ A := by simpa using hm
    _ = _ := by simp
theorem small_conductor_block (a b : ℕ → ℂ) (M N d k : ℕ)
    (hd : 0 < d) {A eta : ℝ} (hA : 0 ≤ A) (heta : 0 ≤ eta)
    (ha : ∀ n, ‖a n‖ ≤ A)
    (hb : ∀ chi ∈ (primitiveCharacters d).erase 1,
      ‖positiveCharacterSum (coprimeMask b k) N d chi‖ ≤ eta) :
    (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k ≤ (M : ℝ) * A * eta := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ d) := fun _ _ => Classical.propDecidable _
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcard : (((primitiveCharacters d).erase 1).card : ℝ) ≤ d.totient := by
    have h := BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient (N := d)
    rw [h1EraseEq (fun a b : DirichletCharacter ℂ d => FunLike.toDecidableEq a b)
      (fun a b => Classical.propDecidable (a=b))] at h
    exact_mod_cast h
  have hprod (chi : DirichletCharacter ℂ d) (hchi : chi ∈ (primitiveCharacters d).erase 1) :
      ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖ ≤
        (M : ℝ) * A * eta := by
    unfold bilinearCharacterProduct
    rw [norm_mul]
    exact mul_le_mul (positive_sum_mask_norm_le a M d k chi hA ha) (hb chi hchi)
      (norm_nonneg _) (by positivity)
  have hh := BombieriVinogradov.RealAnalysis.sum_div_le_of_card_le
    ((primitiveCharacters d).erase 1)
    (fun chi => ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖)
    hphi hcard (show 0 ≤ (M : ℝ) * A * eta by positivity) hprod
  change (1 / (d.totient : ℝ)) * _ ≤ _
  simpa only [primitiveMaskedNorm, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
theorem primitive_masked_tail (a b : ℕ → ℂ) (M N k R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ d ∈ Ioc R Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
      tailMajorant a b M N R Q := by
  apply le_trans _ (masked_primitive_bilinear_tail a b k M N R Q hR hRQ)
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold primitiveMaskedNorm
  apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
  intro chi hchi hchinot
  positivity
theorem nonprincipalMean_bound (a b : ℕ → ℂ) (M N Q R : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) {A eta : ℝ} (hA : 0 ≤ A) (heta : 0 ≤ eta)
    (ha : ∀ n, ‖a n‖ ≤ A)
    (hb : ∀ k ∈ Icc 1 Q, ∀ d ∈ Icc 1 R,
      ∀ chi ∈ (primitiveCharacters d).erase 1,
        ‖positiveCharacterSum (coprimeMask b k) N d chi‖ ≤ eta) :
    nonprincipalMean a b M N Q ≤
      (1 + Real.log Q) ^ 2 *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) := by
  have hQ : 1 ≤ Q := hR.trans hRQ
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have htailnonneg : 0 ≤ tailMajorant a b M N R Q := by
    unfold tailMajorant
    exact mul_nonneg (energyScale_nonneg a b M N) (by positivity)
  have hcommon : 0 ≤ (R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q := by positivity
  have hinner (k : ℕ) (hk : k ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
        (R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q := by
    have hs :
        (∑ d ∈ Icc 1 R, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
          (R : ℝ) * ((M : ℝ) * A * eta) := by
      calc
        _ ≤ ∑ d ∈ Icc 1 R, ((M : ℝ) * A * eta) := by
          apply sum_le_sum
          intro d hd
          exact small_conductor_block a b M N d k (mem_Icc.mp hd).1 hA heta ha (hb k hk d hd)
        _ = _ := by simp
    have hsplit := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc
      (fun d => (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k)
      (fun d => mul_nonneg (by positivity) (primitiveMaskedNorm_nonneg a b M N d k)) R Q
    exact hsplit.trans (add_le_add hs (primitive_masked_tail a b M N k R Q hR hRQ))
  apply (nonprincipalMean_le_rectangle a b M N Q).trans
  unfold conductorRectangle
  calc
    _ ≤ ∑ k ∈ Icc 1 Q, (1 / (k.totient : ℝ)) *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hinner k hk) (by positivity)
    _ = (∑ k ∈ Icc 1 Q, 1 / (k.totient : ℝ)) *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq Q) hcommon
end TwinH2.CharacterBilinear
end
end
/- H2QCommonLowPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.CommonModulusLS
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
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelOrderedTuple -/
section
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem hardHBOrderedConvolution_apply_fin (fs : List (ArithmeticFunction ℝ))
    {n : ℕ} (hn : 0 < n) :
    fs.prod n =
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
        (fun w => (∏ i, w i) = n),
        ∏ i : Fin fs.length, fs[i.val] (w i) := by
  let T := (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
    (fun w => (∏ i, w i) = n)
  have hT (w : Fin fs.length → ℕ) : w ∈ T ↔ (∏ i, w i) = n := by
    refine ⟨fun hw => (mem_filter.mp hw).2,fun hw => ?_⟩
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),hw⟩
    rw [← hw]
    exact dvd_prod_of_mem w (mem_univ i)
  have hset : T.image List.ofFn = hardHBOrderedFactors fs.length n := by
    ext a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      exact mem_hardHBOrderedFactors_iff.mpr
        ⟨hn.ne',List.length_ofFn, List.prod_ofFn.trans ((hT w).mp hw)⟩
    · obtain ⟨_,hlen,hprod⟩ := mem_hardHBOrderedFactors_iff.mp ha
      let w (i : Fin fs.length) : ℕ := a[i.val]'(by simpa only [hlen] using i.isLt)
      have hw : List.ofFn w = a := by
        apply List.ext_getElem (by simp only [List.length_ofFn,hlen])
        intro i hi hj
        simp only [List.getElem_ofFn,w]
      refine mem_image.mpr ⟨w,(hT w).mpr ?_,hw⟩
      rw [← List.prod_ofFn,hw,hprod]
  rw [hardHBOrderedConvolution_apply, ← hset, sum_image List.ofFn_injective.injOn]
  apply sum_congr rfl
  intro w _
  have hw : List.zipWith (fun (f : ArithmeticFunction ℝ) (m : ℕ) => f m) fs (List.ofFn w) =
      List.ofFn (fun i : Fin fs.length => fs[i.val] (w i)) := by
    apply List.ext_getElem (by simp only [List.length_zipWith,List.length_ofFn,min_self])
    intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn]
  rw [hardHBOrderedValue,hw,List.prod_ofFn]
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
/- H1CZeroPrimeSlice -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem squarefreePrimeAxis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (factor : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hs : Squarefree (∏ i, factor i)) (hd : p ∣ ∏ i, factor i) :
    ∃! i, p ∣ factor i := by
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff factor).mp hd
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hij
  have hpairs := prod_dvd_prod_of_subset ({j,i} : Finset ι) univ factor (subset_univ _)
  rw [prod_pair hij] at hpairs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) ((mul_dvd_mul hj hi).trans hpairs)
theorem squarefreeLargestPrimeSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (factor : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hs : Squarefree (∏ i, factor i)) (hd : p ∣ ∏ i, factor i)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ (∏ i, factor i) → r ≤ p) :
    ∃! z : ι × (ι → ℕ),
      factor = Function.update z.2 z.1 (z.2 z.1*p) ∧
      (∏ i, factor i) = (∏ i, z.2 i)*p ∧
      ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.2 i) → r < p := by
  obtain ⟨i,hi,hunique⟩ := squarefreePrimeAxis factor hp hs hd
  let m := Function.update factor i (factor i / p)
  have hm : m i*p = factor i := by
    simpa only [m,Function.update_self] using Nat.div_mul_cancel hi
  have hmi : ∀ j, j ≠ i → m j = factor j :=
    fun j hj => Function.update_of_ne hj _ _
  have h0 : factor = Function.update m i (m i*p) := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm.symm
    · rw [Function.update_of_ne hj,hmi j hj]
  have hprod : (∏ j, factor j) = (∏ j, m j)*p := by
    have he : (∏ j ∈ (univ : Finset ι).erase i, m j) =
        ∏ j ∈ (univ : Finset ι).erase i, factor j := by
      exact prod_congr rfl (fun j hj => hmi j (mem_erase.mp hj).1)
    calc
      _ = (∏ j ∈ (univ : Finset ι).erase i, factor j)*factor i :=
        (prod_erase_mul _ _ (mem_univ i)).symm
      _ = ((∏ j ∈ (univ : Finset ι).erase i, m j)*m i)*p := by
        rw [he,mul_assoc,hm]
      _ = _ := by rw [prod_erase_mul _ _ (mem_univ i)]
  have hn : ¬ p ∣ ∏ j, m j := by
    rintro ⟨k,hk⟩
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    refine ⟨k,?_⟩
    rw [hprod,hk]
    ac_rfl
  have hlt (r : ℕ) (hr : r.Prime) (hrm : r ∣ ∏ j, m j) : r < p := by
    have hdiv : r ∣ ∏ j, factor j := by
      rw [hprod]
      exact hrm.trans (dvd_mul_right _ p)
    have hle := hmax r hr hdiv
    exact lt_of_le_of_ne hle (fun e => hn (e ▸ hrm))
  refine ⟨(i,m),⟨h0,hprod,hlt⟩,?_⟩
  rintro ⟨j,a⟩ ⟨ha,_,_⟩
  have ha' : factor j = a j*p := by
    simpa only [Function.update_self] using congrFun ha j
  have hj : j = i := hunique j (by
    change p ∣ factor j
    rw [ha']
    exact dvd_mul_left p (a j))
  subst j
  have hae : a = m := by
    funext k
    by_cases hk : k = i
    · subst k
      exact Nat.eq_of_mul_eq_mul_right hp.pos (ha'.symm.trans hm.symm)
    · have h := congrFun ha k
      change factor k = Function.update a i (a i*p) k at h
      rw [Function.update_of_ne hk] at h
      exact h.symm.trans (hmi k hk).symm
  exact congrArg (fun g => (i,g)) hae
end H1LowTail
end
/- H1CZeroSliceReindex -/
section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
def reinsertLargestPrime {ι : Type*} [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) : ι → ℕ :=
  Function.update z.1.2 z.1.1 (z.1.2 z.1.1*z.2)
theorem reinsertLargestPrime_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) :
    (∏ j, reinsertLargestPrime z j) = (∏ j, z.1.2 j)*z.2 := by
  unfold reinsertLargestPrime
  rw [prod_update_of_mem (mem_univ z.1.1),sdiff_singleton_eq_erase,
    ← mul_prod_erase univ z.1.2 (mem_univ z.1.1)]
  ac_rfl
private theorem reinsertLargestPrime_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) (hp : z.2.Prime)
    (hrest : ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2) :
    ∀ r : ℕ, r.Prime → r ∣ (∏ i, reinsertLargestPrime z i) → r ≤ z.2 := by
  intro r hr hd
  rw [reinsertLargestPrime_prod] at hd
  rcases hr.dvd_mul.mp hd with hm | hp'
  · exact (hrest r hr hm).le
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hp').le
theorem squarefreeLargestPrimeSlices_reindex {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid A] (T : Finset (ι → ℕ))
    (hs : ∀ w ∈ T, Squarefree (∏ j, w j)) (hgt : ∀ w ∈ T, 1 < (∏ j, w j))
    (F : (ι → ℕ) → A) :
    ∃ S : Finset ((ι × (ι → ℕ)) × ℕ),
      (∀ z, z ∈ S ↔ reinsertLargestPrime z ∈ T ∧ z.2.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2) ∧
      (∑ w ∈ T, F w) = ∑ z ∈ S, F (reinsertLargestPrime z) := by
  have hextract (w : {w // w ∈ T}) :
      ∃ z : (ι × (ι → ℕ)) × ℕ, reinsertLargestPrime z = w.val ∧ z.2.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2 := by
    let n := ∏ i, w.val i
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hgt w.val w.property)
    let p := n.primeFactors.max' hne
    obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp (max'_mem n.primeFactors hne)
    have hmax (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : r ≤ p :=
      le_max' n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr,hrn,hn0⟩)
    obtain ⟨z,⟨hz,_,hrest⟩,_⟩ := squarefreeLargestPrimeSlice w.val hp
      (hs w.val w.property) hd hmax
    exact ⟨(z,p),hz.symm,hp,hrest⟩
  choose extract hex using hextract
  let S := T.attach.image extract
  have hmem (z : (ι × (ι → ℕ)) × ℕ) : z ∈ S ↔ reinsertLargestPrime z ∈ T ∧
      z.2.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2 := by
    constructor
    · intro hz
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz
      exact ⟨(hex w).1.symm ▸ w.property,(hex w).2⟩
    · rintro ⟨hz,hp,hrest⟩
      let w : {w // w ∈ T} := ⟨reinsertLargestPrime z,hz⟩
      let y := extract w
      have hy : reinsertLargestPrime y = w.val := (hex w).1
      have hpy : y.2.Prime := (hex w).2.1
      have hdy : y.2 ∣ (∏ i, w.val i) := by
        rw [← hy,reinsertLargestPrime_prod]
        exact dvd_mul_left _ _
      have hdz : z.2 ∣ (∏ i, w.val i) := by
        change z.2 ∣ (∏ i, reinsertLargestPrime z i)
        rw [reinsertLargestPrime_prod]
        exact dvd_mul_left _ _
      have hmz : ∀ r : ℕ, r.Prime → r ∣ (∏ i, w.val i) → r ≤ z.2 :=
        reinsertLargestPrime_max z hp hrest
      have hmy : ∀ r : ℕ, r.Prime → r ∣ (∏ i, w.val i) → r ≤ y.2 := by
        rw [← hy]
        exact reinsertLargestPrime_max y hpy (hex w).2.2
      have he : y.2 = z.2 := le_antisymm (hmz _ hpy hdy) (hmy _ hp hdz)
      let good (t : ι × (ι → ℕ)) : Prop :=
        w.val = reinsertLargestPrime (t,z.2) ∧
        (∏ i, w.val i) = (∏ i, t.2 i)*z.2 ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, t.2 i) → r < z.2
      have huniq : ∃! t, good t :=
        squarefreeLargestPrimeSlice w.val hp (hs w.val w.property) hdz hmz
      have hgZ : good z.1 := by
        change (reinsertLargestPrime z = reinsertLargestPrime (z.1,z.2)) ∧
          (∏ i, reinsertLargestPrime z i) = (∏ i, z.1.2 i)*z.2 ∧ _
        exact ⟨rfl,reinsertLargestPrime_prod z,hrest⟩
      have hgY : good y.1 := by
        unfold good
        rw [← he]
        exact ⟨hy.symm,by rw [← hy,reinsertLargestPrime_prod],(hex w).2.2⟩
      obtain ⟨t,_,ht⟩ := huniq
      have hc : y.1 = z.1 := (ht y.1 hgY).trans (ht z.1 hgZ).symm
      exact mem_image.mpr ⟨w,by simp,Prod.ext hc he⟩
  refine ⟨S,hmem,?_⟩
  have hinj : Set.InjOn extract (T.attach : Set {w // w ∈ T}) := by
    intro w _ w' _ he
    apply Subtype.ext
    exact (hex w).1.symm.trans ((congrArg reinsertLargestPrime he).trans (hex w').1)
  calc
    _ = ∑ w ∈ T.attach, F w.val := (sum_attach T F).symm
    _ = ∑ w ∈ T.attach, F (reinsertLargestPrime (extract w)) :=
      sum_congr rfl (fun w _ => congrArg F (hex w).1.symm)
    _ = _ := by
      unfold S
      rw [sum_image hinj]
end H1LowTail
end
/- H1CZeroSliceWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1LowTail
inductive HeathBrownFactorWeight
  | constant
  | moebius
  | logarithm
def HeathBrownFactorWeight.eval : HeathBrownFactorWeight → ℕ → ℝ
  | .constant, _ => 1
  | .moebius, n => ArithmeticFunction.moebius n
  | .logarithm, n => Real.log (n:ℝ)
def heathBrownSliceWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weights : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) : ℝ × ℝ :=
  let c := ∏ j ∈ (univ : Finset ι).erase i, (weights j).eval (m j)
  match weights i with
  | .constant => (c,0)
  | .moebius => (-((ArithmeticFunction.moebius (m i):ℤ):ℝ)*c,0)
  | .logarithm => (Real.log (m i:ℝ)*c,c)
theorem heathBrownWeights_reinsertLargestPrime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weights : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) (p : ℕ)
    (hm : 0 < m i) (hp : p.Prime)
    (hrest : ∀ r : ℕ, r.Prime → r ∣ (∏ j, m j) → r < p) :
    (∏ j, (weights j).eval (reinsertLargestPrime ((i,m),p) j)) =
      (heathBrownSliceWeights weights i m).1 +
        (heathBrownSliceWeights weights i m).2 * Real.log (p:ℝ) := by
  have ht : (fun j => (weights j).eval (reinsertLargestPrime ((i,m),p) j)) =
      Function.update (fun j => (weights j).eval (m j)) i ((weights i).eval (m i*p)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [reinsertLargestPrime,Function.update_self]
    · simp only [reinsertLargestPrime,Function.update_of_ne hj]
  have hnd : ¬ p ∣ m i := fun h =>
    (lt_irrefl p) (hrest p hp (h.trans (dvd_prod_of_mem m (mem_univ i))))
  have hμ : (ArithmeticFunction.moebius (m i*p):ℝ) =
      -(ArithmeticFunction.moebius (m i):ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hnd).symm,ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hlog : Real.log ((m i*p : ℕ):ℝ) = Real.log (m i:ℝ)+Real.log (p:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [ht,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
  cases h : weights i <;> simp only [heathBrownSliceWeights,HeathBrownFactorWeight.eval,h,hμ,hlog] <;> ring
end H1LowTail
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
theorem hardHBBoxAxis_factors (P y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ))
    (labels : List Bool) (b : Bool) (hBoxes : ∀ B ∈ boxes, ∃ a c : ℕ, B = Ioc a c) :
    let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
    ∃ lo hi : Fin axis.length → ℕ, ∃ kind : Fin axis.length → HeathBrownFactorWeight,
      ∀ (i : Fin axis.length) (n : ℕ), 0 < n →
        axis[i.val] n =
          if lo i < n ∧ n ≤ hi i ∧ n.Coprime P then (kind i).eval n else 0 := by
  intro fs axis
  have hfactor (i : Fin axis.length) :
      ∃ lo hi : ℕ, ∃ kind : HeathBrownFactorWeight, ∀ n : ℕ, 0 < n →
        axis[i.val] n = if lo < n ∧ n ≤ hi ∧ n.Coprime P then kind.eval n else 0 := by
    have hmem : axis[i.val] ∈ fs := mem_hardHBBoxAxisFactor (List.getElem_mem _)
    obtain ⟨f,hf,B,hB,hEq⟩ := mem_hardHBBoxFunctions P _ _ boxes hmem
    obtain ⟨lo,hi,rfl⟩ := hBoxes _ hB
    simp only [hardHBOrderedFunctions,List.mem_append,List.mem_replicate,List.mem_singleton,or_assoc] at hf
    rcases hf with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
    · refine ⟨lo,min hi y,.moebius,fun n _ => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then moebiusHead y n else 0) = _
      rw [moebiusHead,truncateLE_apply]
      simp only [mem_Ioc,le_min_iff,HeathBrownFactorWeight.eval,ArithmeticFunction.intCoe_apply]
      split_ifs <;> simp_all
    · refine ⟨lo,hi,.constant,fun n hn => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then (ζ : ArithmeticFunction ℝ) n else 0) = _
      simp only [mem_Ioc,HeathBrownFactorWeight.eval,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hn.ne',Nat.cast_one,and_assoc]
    · refine ⟨lo,hi,.logarithm,fun n _ => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then ArithmeticFunction.log n else 0) = _
      simp only [mem_Ioc,HeathBrownFactorWeight.eval,ArithmeticFunction.log_apply,and_assoc]
  choose lo hi kind hKind using hfactor
  exact ⟨lo,hi,kind,hKind⟩
end H1Tail.TypeIII
end
end
/- H1CZeroPrimeFibers -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem heathBrownPrimeFibers_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (T : Finset (ι → ℕ)) (kind : ι → HeathBrownFactorWeight) (χ : DirichletCharacter ℂ q)
    (hs : ∀ w ∈ T, Squarefree (∏ j, w j)) (hgt : ∀ w ∈ T, 1 < (∏ j, w j)) :
    ∃ (I : Finset (ι × (ι → ℕ))) (P : (ι × (ι → ℕ)) → Finset ℕ),
      (∀ b, b ∈ I ↔ (P b).Nonempty) ∧
      (∀ b p, p ∈ P b ↔ reinsertLargestPrime (b,p) ∈ T ∧ p.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, b.2 i) → r < p) ∧
      (∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)) =
        ∑ b ∈ I,
          ((((heathBrownSliceWeights kind b.1 b.2).1:ℝ):ℂ) *
            (∑ p ∈ P b, χ ((((∏ j, b.2 j)*p):ℕ):ZMod q)) +
          (((heathBrownSliceWeights kind b.1 b.2).2:ℝ):ℂ) *
            (∑ p ∈ P b, Real.log (p:ℝ) • χ ((((∏ j, b.2 j)*p):ℕ):ZMod q))) := by
  classical
  let F (w : ι → ℕ) : ℂ :=
    (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)
  obtain ⟨S,hS,hSum⟩ := squarefreeLargestPrimeSlices_reindex T hs hgt F
  let I := S.image Prod.fst
  let P (b : ι × (ι → ℕ)) := (S.filter (fun z => z.1 = b)).image Prod.snd
  let K (b : ι × (ι → ℕ)) (p : ℕ) : ℂ :=
    (((heathBrownSliceWeights kind b.1 b.2).1:ℝ):ℂ) * χ ((((∏ j, b.2 j)*p):ℕ):ZMod q) +
      (((heathBrownSliceWeights kind b.1 b.2).2:ℝ):ℂ) *
        (Real.log (p:ℝ) • χ ((((∏ j, b.2 j)*p):ℕ):ZMod q))
  have hp (b : ι × (ι → ℕ)) (p : ℕ) : p ∈ P b ↔ (b,p) ∈ S := by
    constructor
    · intro h
      obtain ⟨z,hz,hzp⟩ := mem_image.mp h
      obtain ⟨hzS,hzb⟩ := mem_filter.mp hz
      have hzpair : z = (b,p) := Prod.ext hzb hzp
      simpa only [hzpair] using hzS
    · intro h
      exact mem_image.mpr ⟨(b,p),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hI (b : ι × (ι → ℕ)) : b ∈ I ↔ (P b).Nonempty := by
    constructor
    · intro hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact ⟨z.2,(hp z.1 z.2).mpr hz⟩
    · rintro ⟨p,hp'⟩
      exact mem_image.mpr ⟨(b,p),(hp b p).mp hp',rfl⟩
  have hpoint (z : (ι × (ι → ℕ)) × ℕ) (hz : z ∈ S) :
      F (reinsertLargestPrime z) = K z.1 z.2 := by
    rcases z with ⟨⟨i,m⟩,p⟩
    obtain ⟨hw,hprime,hmax⟩ := (hS ((i,m),p)).mp hz
    have hpos : 0 < m i := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hd := dvd_prod_of_mem (reinsertLargestPrime ((i,m),p)) (mem_univ i)
      have haxis : reinsertLargestPrime ((i,m),p) i = 0 := by
        simp only [reinsertLargestPrime,Function.update_self,hzero,zero_mul]
      rw [haxis] at hd
      obtain ⟨d,hd⟩ := hd
      have hproduct : (∏ j, reinsertLargestPrime ((i,m),p) j) = 0 := by
        simpa only [zero_mul] using hd
      exact (Nat.zero_lt_one.trans (hgt _ hw)).ne' hproduct
    unfold F K
    rw [reinsertLargestPrime_prod,heathBrownWeights_reinsertLargestPrime kind i m p hpos hprime hmax]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    ring
  refine ⟨I,P,hI,(fun b p => (hp b p).trans (hS (b,p))),hSum.trans ?_⟩
  calc
    _ = ∑ z ∈ S, K z.1 z.2 := sum_congr rfl hpoint
    _ = ∑ b ∈ I, ∑ z ∈ S.filter (fun z => z.1 = b), K z.1 z.2 :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem Prod.fst hz) (fun z => K z.1 z.2)).symm
    _ = ∑ b ∈ I, ∑ p ∈ P b, K b p := by
      apply sum_congr rfl
      intro b _
      unfold P
      rw [sum_image]
      · exact sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2])
      · intro z hz w hw he
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
    _ = _ := by simp only [K,sum_add_distrib,← mul_sum]
end H1LowTail
end
/- H1CZeroSliceInterval -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem shortSliceBox_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (m : ι → ℕ) (lo hi : ι → ℝ) (N Z R : ℝ)
    (hm : 0 < m i) (hM : 0 < (∏ j, m j))
    (hother : ∀ j, j ≠ i → lo j < (m j:ℝ) ∧ (m j:ℝ) ≤ hi j) (p : ℕ) :
    ((∀ j, lo j < (reinsertLargestPrime ((i,m),p) j:ℝ) ∧
      (reinsertLargestPrime ((i,m),p) j:ℝ) ≤ hi j) ∧
      N < ((∏ j, reinsertLargestPrime ((i,m),p) j : ℕ):ℝ) ∧
      ((∏ j, reinsertLargestPrime ((i,m),p) j : ℕ):ℝ) ≤ 2*N ∧
      Z < (p:ℝ) ∧ R < (p:ℝ)) ↔
    max (max (lo i/(m i:ℝ)) (N/((∏ j, m j : ℕ):ℝ))) (max Z R) < (p:ℝ) ∧
      (p:ℝ) ≤ min (hi i/(m i:ℝ)) (2*N/((∏ j, m j : ℕ):ℝ)) := by
  have haxis : (∀ j, lo j < (reinsertLargestPrime ((i,m),p) j:ℝ) ∧
      (reinsertLargestPrime ((i,m),p) j:ℝ) ≤ hi j) ↔
        lo i < (m i:ℝ)*(p:ℝ) ∧ (m i:ℝ)*(p:ℝ) ≤ hi i := by
    constructor
    · intro h
      simpa only [reinsertLargestPrime,Function.update_self,Nat.cast_mul] using h i
    · intro h j
      by_cases hj : j = i
      · subst j
        simpa only [reinsertLargestPrime,Function.update_self,Nat.cast_mul] using h
      · simpa only [reinsertLargestPrime,Function.update_of_ne hj] using hother j hj
  have hmr : (0:ℝ) < m i := by exact_mod_cast hm
  have hMr : (0:ℝ) < (∏ j, m j : ℕ) := by exact_mod_cast hM
  have h₁ : lo i < (m i:ℝ)*(p:ℝ) ↔ lo i/(m i:ℝ) < p := by
    rw [div_lt_iff₀ hmr,mul_comm (p:ℝ)]
  have h₂ : (m i:ℝ)*(p:ℝ) ≤ hi i ↔ (p:ℝ) ≤ hi i/(m i:ℝ) := by
    rw [le_div_iff₀ hmr,mul_comm (p:ℝ)]
  have h₃ : N < ((∏ j, m j : ℕ):ℝ)*(p:ℝ) ↔ N/((∏ j, m j : ℕ):ℝ) < p := by
    rw [div_lt_iff₀ hMr,mul_comm (p:ℝ)]
  have h₄ : ((∏ j, m j : ℕ):ℝ)*(p:ℝ) ≤ 2*N ↔ (p:ℝ) ≤ 2*N/((∏ j, m j : ℕ):ℝ) := by
    rw [le_div_iff₀ hMr,mul_comm (p:ℝ)]
  rw [haxis,reinsertLargestPrime_prod,Nat.cast_mul, h₁,h₂,h₃,h₄]
  simp only [max_lt_iff,le_min_iff]
  tauto
end H1LowTail
end
/- H1CZeroBoxFiber -/
section
open Finset
open scoped BigOperators
open TwinH2.PrimeConditions
namespace H1LowTail
theorem heathBrownPrimeFiber_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (N Z : ℝ)
    (hN : 0 < N) (hZ : 2 * Real.exp (Real.sqrt (Real.log N)) ≤ Z)
    (hT : ∀ w, w ∈ T ↔
      (∀ j, lo j < (w j:ℝ) ∧ (w j:ℝ) ≤ hi j) ∧
      N < ((∏ j, w j : ℕ):ℝ) ∧ ((∏ j, w j : ℕ):ℝ) ≤ 2*N ∧
      Squarefree (∏ j, w j) ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ j, w j) → Z < (r:ℝ))
    (i : ι) (m : ι → ℕ) (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p, p ∈ P ↔ reinsertLargestPrime ((i,m),p) ∈ T ∧ p.Prime ∧
      ∀ r : ℕ, r.Prime → r ∣ (∏ j, m j) → r < p) :
    ∃ u v : ℝ, 0 < (∏ j, m j) ∧
      Real.exp (Real.sqrt (Real.log N)) ≤ N/((∏ j, m j : ℕ):ℝ) ∧
      N/((∏ j, m j : ℕ):ℝ) ≤ u ∧ u ≤ v ∧ v ≤ 2*N/((∏ j, m j : ℕ):ℝ) ∧
      P = shortPrimeInterval u v := by
  classical
  let c : ℕ := ∏ j, m j
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨ht₀,hprime₀,_⟩ := (hP p₀).mp hp₀
  obtain ⟨hbox₀,hsize₀,_,hsq₀,hrough₀⟩ := (hT _).mp ht₀
  rw [reinsertLargestPrime_prod] at hsize₀ hsq₀ hrough₀
  have hc : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hsize : N < ((c*p₀:ℕ):ℝ) := hsize₀
    simp [hzero] at hsize
    linarith
  have hmi : 0 < m i := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hdvd : m i ∣ c := dvd_prod_of_mem m (mem_univ i)
    rw [hzero] at hdvd
    obtain ⟨b,hb⟩ := hdvd
    exact hc.ne' (by simpa only [zero_mul] using hb)
  have hcofactorSquarefree : Squarefree c :=
    hsq₀.squarefree_of_dvd (show c ∣ c*p₀ from ⟨p₀,rfl⟩)
  have hcofactorRough (r : ℕ) (hr : r.Prime) (hd : r ∣ c) : Z < (r:ℝ) :=
    hrough₀ r hr (hd.trans (show c ∣ c*p₀ from ⟨p₀,rfl⟩))
  have hother (j : ι) (hj : j ≠ i) : lo j < (m j:ℝ) ∧ (m j:ℝ) ≤ hi j := by
    simpa only [reinsertLargestPrime, Function.update_of_ne hj] using hbox₀ j
  let R : ℕ := c.primeFactors.sup id
  have hmax (p : ℕ) (hp : p.Prime) :
      (∀ r : ℕ, r.Prime → r ∣ c → r < p) ↔ (R:ℝ) < (p:ℝ) := by
    constructor
    · intro h
      have hle : R ≤ p-1 := Finset.sup_le_iff.mpr (fun r hr => by
        obtain ⟨hrP,hrc,_⟩ := Nat.mem_primeFactors.mp hr
        have hlt := h r hrP hrc
        change r ≤ p-1
        omega)
      have hp0 := hp.pos
      have hlt : R < p := by omega
      exact_mod_cast hlt
    · intro h r hr hd
      have hpR : R < p := by exact_mod_cast h
      have hrR : r ≤ R := Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hr,hd,hc.ne'⟩)
      exact hrR.trans_lt hpR
  let u := max (max (lo i/(m i:ℝ)) (N/(c:ℝ))) (max Z (R:ℝ))
  let v := min (hi i/(m i:ℝ)) (2*N/(c:ℝ))
  have hinterval (p : ℕ) (hp : p.Prime) : p ∈ P ↔ u < (p:ℝ) ∧ (p:ℝ) ≤ v := by
    have hbox := shortSliceBox_interval i m lo hi N Z (R:ℝ) hmi hc hother p
    constructor
    · intro hpP
      obtain ⟨hT',_,hmax'⟩ := (hP p).mp hpP
      obtain ⟨haxis,hsize,hupper,_,hrough⟩ := (hT _).mp hT'
      have hpdiv : p ∣ ∏ j, reinsertLargestPrime ((i,m),p) j := by
        rw [reinsertLargestPrime_prod]
        exact ⟨c,Nat.mul_comm c p⟩
      exact hbox.mp ⟨haxis,hsize,hupper,hrough p hp hpdiv,(hmax p hp).mp hmax'⟩
    · intro hpI
      obtain ⟨haxis,hsize,hupper,hroughP,hpR⟩ := hbox.mpr hpI
      have hmax' := (hmax p hp).mpr hpR
      have hnd : ¬p ∣ c := fun h => (lt_irrefl p) (hmax' p hp h)
      have hcop : c.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hsq : Squarefree (∏ j, reinsertLargestPrime ((i,m),p) j) := by
        rw [reinsertLargestPrime_prod]
        exact (Nat.squarefree_mul hcop).mpr ⟨hcofactorSquarefree,hp.squarefree⟩
      have hrough (r : ℕ) (hr : r.Prime) (hd : r ∣ ∏ j, reinsertLargestPrime ((i,m),p) j) :
          Z < (r:ℝ) := by
        rw [reinsertLargestPrime_prod] at hd
        rcases hr.dvd_mul.mp hd with hd | hd
        · exact hcofactorRough r hr hd
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
          exact hroughP
      exact (hP p).mpr ⟨(hT _).mpr ⟨haxis,hsize,hupper,hsq,hrough⟩,hp,hmax'⟩
  obtain ⟨hu₀,hv₀⟩ := (hinterval p₀ hprime₀).mp hp₀
  have huv : u ≤ v := hu₀.le.trans hv₀
  have hu : N/(c:ℝ) ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have hv : v ≤ 2*N/(c:ℝ) := min_le_right _ _
  have hu0 : 0 ≤ u := (div_nonneg hN.le (Nat.cast_nonneg c)).trans hu
  have hpZ : Z < (p₀:ℝ) := hrough₀ p₀ hprime₀ ⟨c,Nat.mul_comm c p₀⟩
  have hscale : Real.exp (Real.sqrt (Real.log N)) ≤ N/(c:ℝ) := by
    have hpSize := hv₀.trans hv
    rw [mul_div_assoc] at hpSize
    linarith
  refine ⟨u,v,hc,hscale,hu,huv,hv,?_⟩
  ext p
  rw [mem_shortPrimeInterval hu0 huv]
  exact ⟨fun h => let hp := ((hP p).mp h).2.1; ⟨hp,(hinterval p hp).mp h⟩,
    fun ⟨hp,h⟩ => (hinterval p hp).mpr h⟩
end H1LowTail
end
/- H1CZeroSliceLog -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem monotoneShortWeight_norm_le (w : ℕ → ℝ) (a : ℕ → ℂ) (L : ℕ)
    (hw : Monotone w) (h₀ : 0 ≤ w 0) {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ range (k+1), a i‖ ≤ K) :
    ‖∑ i ∈ range (L+1), w i • a i‖ ≤ 2*w L*K := by
  let S (k : ℕ) := ∑ i ∈ range (k+1), a i
  have hsum (k : ℕ) : (∑ i ∈ range k, (w (i+1)-w i)) = w k-w 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ,ih]
        ring
  have hLw : 0 ≤ w L := h₀.trans (hw (Nat.zero_le L))
  have hb : (∑ i ∈ range (L+1), w i • a i) =
      w L • S L - ∑ i ∈ range L, (w (i+1)-w i) • S i := by
    simpa only [S,Nat.add_sub_cancel] using sum_range_by_parts w a (n := L+1)
  rw [hb]
  calc
    _ ≤ ‖w L • S L‖ + ‖∑ i ∈ range L, (w (i+1)-w i) • S i‖ := norm_sub_le _ _
    _ ≤ w L*K + ∑ i ∈ range L, (w (i+1)-w i)*K := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hLw]
        exact mul_le_mul_of_nonneg_left (hpartial L le_rfl) hLw
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        have hn : 0 ≤ w (i+1)-w i := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hpartial i (mem_range.mp hi).le) hn
    _ = w L*K + (w L-w 0)*K := by rw [← sum_mul,hsum L]
    _ = 2*w L*K - w 0*K := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg h₀ hK)
theorem monotoneShortSliceWeight_norm_le (P : Finset ℕ) (L : ℕ)
    (hP : P ⊆ range (L+1)) (w : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : Monotone w) (h₀ : 0 ≤ w 0) {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ P.filter (fun n => n ≤ k), a i‖ ≤ K) :
    ‖∑ i ∈ P, w i • a i‖ ≤ 2*w L*K := by
  let f (n : ℕ) := if n ∈ P then a n else 0
  have hmain : (∑ i ∈ P, w i • a i) = ∑ i ∈ range (L+1), w i • f i := by
    calc
      _ = ∑ i ∈ P, w i • f i := by
        exact sum_congr rfl (fun n hn => by simp only [f,if_pos hn])
      _ = _ := sum_subset hP (fun n _ hn => by simp only [f,if_neg hn,smul_zero])
  rw [hmain]
  apply monotoneShortWeight_norm_le w f L hw h₀ hK
  intro k hk
  have he : (range (k+1)).filter (fun n => n ∈ P) = P.filter (fun n => n ≤ k) := by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  have hs : (∑ i ∈ range (k+1), f i) = ∑ i ∈ P.filter (fun n => n ≤ k), a i := by
    rw [← he,sum_filter]
  rw [hs]
  exact hpartial k hk
theorem shortSliceLogWeight_norm_le (P : Finset ℕ) (L : ℕ) (hL : 1 ≤ L)
    (hP : P ⊆ range (L+1)) (hpos : ∀ n ∈ P, 0 < n) (a : ℕ → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ P.filter (fun n => n ≤ k), a i‖ ≤ K) :
    ‖∑ i ∈ P, Real.log (i:ℝ) • a i‖ ≤ 2*Real.log (L:ℝ)*K := by
  let w (n : ℕ) := Real.log ((max 1 n : ℕ):ℝ)
  have hw : Monotone w := by
    intro i j hij
    apply Real.log_le_log
    · exact_mod_cast lt_of_lt_of_le (by decide : (0:ℕ) < 1) (le_max_left 1 i)
    · exact_mod_cast max_le_max_left 1 hij
  have he : (∑ i ∈ P, Real.log (i:ℝ) • a i) = ∑ i ∈ P, w i • a i := by
    exact sum_congr rfl (fun n hn => by
      simp only [w,max_eq_right (Nat.one_le_of_lt (hpos n hn))])
  rw [he]
  simpa only [w,max_eq_right hL] using
    monotoneShortSliceWeight_norm_le P L hP w a hw (by simp [w]) hK hpartial
end H1LowTail
end
/- H1CZeroDilatedPrimeSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
section
theorem dilatedPrimeSlice_character_siegelWalfisz (hEst : H1OuterFacts) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (m : ℕ) (u v : ℝ), 0 < m →
        Real.exp (Real.sqrt (Real.log N)) ≤ N/(m:ℝ) →
        N/(m:ℝ) ≤ u → u ≤ v → v ≤ 2*(N/(m:ℝ)) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ p ∈ shortPrimeInterval u v, χ ((m*p : ℕ) : ZMod q)‖ ≤
            C*(N/(m:ℝ))/(Real.log N)^A ∧
          ‖∑ p ∈ shortPrimeInterval u v, Real.log (p:ℝ) • χ ((m*p : ℕ) : ZMod q)‖ ≤
            2*Real.log (2*N)*(C*(N/(m:ℝ))/(Real.log N)^A) := by
  obtain ⟨C,hC,hSW⟩ := (prime_character_siegelWalfisz (hEst := hEst)) (2*A) (2*B)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hSW
  let T₁ := max T₀ 3
  have hT₁ : 1 < T₁ := (by norm_num : (1:ℝ)<3).trans_le (le_max_right _ _)
  have hlogT₁ := Real.log_pos hT₁
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log T₁)^2)] with N hN hlogN
  intro m u v hm hscale hTu huv hvT q hq hqB χ hχ
  letI : NeZero q := ⟨hq.ne'⟩
  let T := N/(m:ℝ)
  let K := C*T/(Real.log N)^A
  let P := shortPrimeInterval u v
  let a : ℕ → ℂ := fun p => χ ((m*p : ℕ) : ZMod q)
  have hNpos : 0 < N := by linarith
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hscale
  have hlogT : Real.sqrt (Real.log N) ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hscale
  have hT₁exp : T₁ ≤ Real.exp (Real.sqrt (Real.log N)) := by
    rw [← Real.exp_log (zero_lt_one.trans hT₁)]
    exact Real.exp_le_exp.2 ((Real.le_sqrt hlogT₁.le hlogNpos.le).2 hlogN)
  have hT₀T : T₀ ≤ T := ((le_max_left _ _).trans hT₁exp).trans hscale
  have hpow2 : Real.log N ≤ (Real.log T)^2 := by
    have hb := pow_le_pow_left₀ (Real.sqrt_nonneg (Real.log N)) hlogT 2
    rwa [Real.sq_sqrt hlogNpos.le] at hb
  have hpow (D : ℝ) (hD : 0 ≤ D) : (Real.log N)^D ≤ (Real.log T)^(2*D) := by
    calc
      _ ≤ ((Real.log T)^2)^D := Real.rpow_le_rpow hlogNpos.le hpow2 hD
      _ = _ := by rw [Real.rpow_mul ((Real.sqrt_nonneg (Real.log N)).trans hlogT),Real.rpow_two]
  have hK : 0 ≤ K := by
    exact div_nonneg (mul_nonneg hC.le hTpos.le) (Real.rpow_pos_of_pos hlogNpos _).le
  have hsub (b : ℝ) (hub : u ≤ b) (hbv : b ≤ v) :
      ‖∑ p ∈ shortPrimeInterval u b, a p‖ ≤ K := by
    have h := hT₀ T hT₀T u b hTu hub (hbv.trans hvT) q hq
      (hqB.trans (hpow B hB)) χ hχ
    have hp : ‖∑ p ∈ shortPrimeInterval u b, χ (p : ZMod q)‖ ≤ K :=
      h.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hTpos.le)
        (Real.rpow_pos_of_pos hlogNpos _) (hpow A hA))
    simp only [a,Nat.cast_mul,map_mul,← mul_sum,norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hp)
  have hu0 : 0 ≤ u := hTpos.le.trans hTu
  have hvN : v ≤ 2*N := hvT.trans (mul_le_mul_of_nonneg_left
    (div_le_self hNpos.le (by exact_mod_cast (show 1 ≤ m from hm))) (by norm_num))
  let L := ⌊2*N⌋₊
  have hTwo : (1:ℝ) ≤ 2*N := by linarith
  have hL : 1 ≤ L := Nat.le_floor (by simpa only [Nat.cast_one] using hTwo)
  have hpP {p : ℕ} (hp : p ∈ P) : p.Prime ∧ u < (p:ℝ) ∧ (p:ℝ) ≤ v :=
    (mem_shortPrimeInterval hu0 huv p).mp hp
  have hP : P ⊆ range (L+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((hpP hp).2.2.trans hvN)))
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hpP hp).1.pos
  have hprefix (k : ℕ) (_ : k ≤ L) : ‖∑ p ∈ P.filter (fun n => n ≤ k), a p‖ ≤ K := by
    by_cases huk : u ≤ (k:ℝ)
    · have hub : u ≤ min v (k:ℝ) := le_min huv huk
      have he : P.filter (fun n => n ≤ k) = shortPrimeInterval u (min v (k:ℝ)) := by
        ext p
        simp only [P,mem_filter,mem_shortPrimeInterval hu0 huv,
          mem_shortPrimeInterval hu0 hub,le_min_iff,Nat.cast_le]
        tauto
      rw [he]
      exact hsub (min v (k:ℝ)) hub (min_le_left _ _)
    · have he : P.filter (fun n => n ≤ k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hpk⟩ := mem_filter.mp hp
        exact huk ((hpP hp).2.1.le.trans (Nat.cast_le.mpr hpk))
      rw [he,sum_empty,norm_zero]
      exact hK
  refine ⟨hsub v huv le_rfl,?_⟩
  calc
    _ ≤ 2*Real.log (L:ℝ)*K := shortSliceLogWeight_norm_le P L hL hP hpos a hK hprefix
    _ ≤ 2*Real.log (2*N)*K := by
      have hLp : (0:ℝ) < L := by exact_mod_cast (show 0 < L from hL)
      have hLN : (L:ℝ) ≤ 2*N := Nat.floor_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hLp hLN) (by norm_num)) hK
end
end H1LowTail
end
/- H1CZeroPrimeSlicesSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
section
theorem weightedDilatedPrimeSlicesSW (hEst : H1OuterFacts) {ι : Type*} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (I : Finset ι) (m : ι → ℕ) (u v : ι → ℝ) (α γ : ι → ℂ),
        (∀ i ∈ I, 0 < m i ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(m i:ℝ) ∧
          N/(m i:ℝ) ≤ u i ∧ u i ≤ v i ∧ v i ≤ 2*(N/(m i:ℝ))) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ i ∈ I, (α i * (∑ p ∈ shortPrimeInterval (u i) (v i), χ ((m i*p : ℕ) : ZMod q)) +
            γ i * ∑ p ∈ shortPrimeInterval (u i) (v i),
              Real.log (p:ℝ) • χ ((m i*p : ℕ) : ZMod q))‖ ≤
          (C*N/(Real.log N)^A) *
            ∑ i ∈ I, ((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)) := by
  obtain ⟨C,hC,hSW⟩ := (dilatedPrimeSlice_character_siegelWalfisz (hEst := hEst)) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hN
  intro I m u v α γ hI q hq hqB χ hχ
  let X (i : ι) := ∑ p ∈ shortPrimeInterval (u i) (v i), χ ((m i*p : ℕ) : ZMod q)
  let Y (i : ι) := ∑ p ∈ shortPrimeInterval (u i) (v i),
    Real.log (p:ℝ) • χ ((m i*p : ℕ) : ZMod q)
  change ‖∑ i ∈ I, (α i*X i+γ i*Y i)‖ ≤ _
  calc
    _ ≤ ∑ i ∈ I, ‖α i*X i+γ i*Y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I,
        (C*N/(Real.log N)^A)*((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hscale,hTu,huv,hvT⟩ := hI i hi
      obtain ⟨hX,hY⟩ := hN (m i) (u i) (v i) hm hscale hTu huv hvT q hq hqB χ hχ
      calc
        _ ≤ ‖α i‖*‖X i‖ + ‖γ i‖*‖Y i‖ := by simpa only [norm_mul] using norm_add_le (α i*X i) (γ i*Y i)
        _ ≤ ‖α i‖*(C*(N/(m i:ℝ))/(Real.log N)^A) +
              ‖γ i‖*(2*Real.log (2*N)*(C*(N/(m i:ℝ))/(Real.log N)^A)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
end
end H1LowTail
end
/- H1CZeroSliceHarmonic -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
theorem shortSliceHarmonicMass_le {ι K : Type*} [Fintype ι] [Fintype K]
    (P : Finset (K × (ι → ℕ))) (N : ℕ)
    (hP : ∀ z ∈ P, ∀ j, z.2 j ∈ Icc 1 N) :
    (∑ z ∈ P, 1/((∏ j, z.2 j : ℕ):ℝ)) ≤
      (Fintype.card K:ℝ) * (∑ n ∈ Icc 1 N, 1/(n:ℝ))^(Fintype.card ι) := by
  let I := Icc 1 N
  let grid := Fintype.piFinset (fun _ : ι => I)
  have hsub : P ⊆ (univ : Finset K) ×ˢ grid := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (hP z hz)⟩
  have hinv (m : ι → ℕ) : 1/((∏ j, m j : ℕ):ℝ) = ∏ j, 1/(m j:ℝ) := by
    simp only [Nat.cast_prod,one_div,prod_inv_distrib]
  have hgrid : (∑ m ∈ grid, ∏ j, 1/(m j:ℝ)) =
      (∑ n ∈ I, 1/(n:ℝ))^(Fintype.card ι) := by
    unfold grid
    rw [← prod_univ_sum (fun _ : ι => I) (fun _ n => 1/(n:ℝ))]
    simp
  calc
    _ = ∑ z ∈ P, ∏ j, 1/(z.2 j:ℝ) := sum_congr rfl (fun z _ => hinv z.2)
    _ ≤ ∑ z ∈ (univ : Finset K) ×ˢ grid, ∏ j, 1/(z.2 j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
        prod_nonneg (fun j _ => div_nonneg zero_le_one (Nat.cast_nonneg (z.2 j))))
    _ = _ := by
      rw [sum_product]
      simp only [hgrid,sum_const,nsmul_eq_mul,card_univ,I]
end H1LowTail
end
end
/- H1CZeroShortBoxSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
theorem heathBrownShortCoefficient_characterSum {ι : Type*} [Fintype ι] {q : ℕ}
    (T : Finset (ι → ℕ)) (kind : ι → HeathBrownFactorWeight) (N : ℕ) (β : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q)
    (hT : ∀ w ∈ T, (∏ j, w j) ∈ Icc 1 N)
    (hβ : ∀ n ∈ Icc 1 N, β n =
      ∑ w ∈ T.filter (fun w => (∏ j, w j) = n), ∏ j, (kind j).eval (w j)) :
    (∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n:ZMod q)) =
      ∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q) := by
  classical
  let product (w : ι → ℕ) := ∏ j, w j
  let weight (w : ι → ℕ) : ℝ := ∏ j, (kind j).eval (w j)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ w ∈ T.filter (fun w => product w = n),
          (weight w:ℂ)*χ (n:ZMod q) := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [hβ n hn,Complex.ofReal_sum,sum_mul]
    _ = ∑ n ∈ Icc 1 N, ∑ w ∈ T.filter (fun w => product w = n),
          (weight w:ℂ)*χ (product w:ZMod q) := by
      refine sum_congr rfl (fun _ _ => sum_congr rfl (fun w hw => ?_))
      rw [(mem_filter.mp hw).2]
    _ = _ := sum_fiberwise_of_maps_to hT (fun w => (weight w:ℂ)*χ (product w:ZMod q))
section
theorem heathBrownShortBox_character_siegelWalfisz (hEst : H1OuterFacts) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (Z : ℝ) (kind : ι → HeathBrownFactorWeight),
      2 * Real.exp (Real.sqrt (Real.log N)) ≤ Z →
      (∀ w, w ∈ T ↔
        (∀ j, lo j < (w j:ℝ) ∧ (w j:ℝ) ≤ hi j) ∧
        N < ((∏ j, w j : ℕ):ℝ) ∧ ((∏ j, w j : ℕ):ℝ) ≤ 2*N ∧
        Squarefree (∏ j, w j) ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ j, w j) → Z < (r:ℝ)) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ I : Finset (ι × (ι → ℕ)),
        (∀ b ∈ I, ∀ j, b.2 j ∈ Icc 1 ⌊2*N⌋₊) ∧
        ‖∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)‖ ≤
          (C*N/(Real.log N)^A) * ∑ b ∈ I,
            ((|(heathBrownSliceWeights kind b.1 b.2).1| +
              2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2|) /
              ((∏ j, b.2 j : ℕ):ℝ)) := by
  classical
  obtain ⟨C,hC,hSW⟩ := weightedDilatedPrimeSlicesSW (hEst := hEst) (ι:=ι × (ι → ℕ)) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW, eventually_ge_atTop (1:ℝ)] with N hN hN₀
  intro T lo hi Z kind hZ hT q hq hqB χ hχ
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN₀
  have hs (w : ι → ℕ) (hw : w ∈ T) : Squarefree (∏ j, w j) := ((hT w).mp hw).2.2.2.1
  have hgt (w : ι → ℕ) (hw : w ∈ T) : 1 < (∏ j, w j) := by
    have h := hN₀.trans_lt ((hT w).mp hw).2.1
    exact_mod_cast h
  obtain ⟨I,P,hI,hP,hSum⟩ := heathBrownPrimeFibers_reindex T kind χ hs hgt
  let c (b : ι × (ι → ℕ)) : ℕ := ∏ j, b.2 j
  let α (b : ι × (ι → ℕ)) : ℂ := (heathBrownSliceWeights kind b.1 b.2).1
  let γ (b : ι × (ι → ℕ)) : ℂ := (heathBrownSliceWeights kind b.1 b.2).2
  have hFiber (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      ∃ u v : ℝ, 0 < c b ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(c b:ℝ) ∧
        N/(c b:ℝ) ≤ u ∧ u ≤ v ∧ v ≤ 2*N/(c b:ℝ) ∧ P b = shortPrimeInterval u v :=
    heathBrownPrimeFiber_interval T lo hi N Z hn hZ hT b.1 b.2 (P b) ((hI b).mp hb) (hP b)
  choose! u v hInterval using hFiber
  have hScale (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      0 < c b ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(c b:ℝ) ∧
        N/(c b:ℝ) ≤ u b ∧ u b ≤ v b ∧ v b ≤ 2*(N/(c b:ℝ)) := by
    obtain ⟨hp,hscale,hl,hlu,hh,_⟩ := hInterval b hb
    exact ⟨hp,hscale,hl,hlu,by simpa only [mul_div_assoc] using hh⟩
  have hBound := hN I c u v α γ hScale q hq hqB χ hχ
  have hsumIntervals :
      (∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)) =
        ∑ b ∈ I,
          (α b * (∑ p ∈ shortPrimeInterval (u b) (v b), χ ((c b*p:ℕ):ZMod q)) +
          γ b * (∑ p ∈ shortPrimeInterval (u b) (v b), Real.log (p:ℝ) • χ ((c b*p:ℕ):ZMod q))) := by
    rw [hSum]
    refine sum_congr rfl ?_
    intro b hb
    rw [(hInterval b hb).2.2.2.2.2]
  refine ⟨I, ?_, ?_⟩
  · intro b hb j
    obtain ⟨p,hp⟩ := (hI b).mp hb
    obtain ⟨hw,hprime,_⟩ := (hP b p).mp hp
    have hN₂ := ((hT _).mp hw).2.2.1
    rw [reinsertLargestPrime_prod] at hN₂
    have hc : 0 < c b := (hScale b hb).1
    have hdvd : b.2 j ∣ c b := dvd_prod_of_mem b.2 (mem_univ j)
    have hjpos : 0 < b.2 j := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he] at hdvd
      obtain ⟨r,hr⟩ := hdvd
      exact hc.ne' (by simpa only [zero_mul] using hr)
    have hc_le : c b ≤ c b*p := calc
      c b = c b*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left (c b) (show 1 ≤ p from hprime.pos)
    have hj_le := (Nat.le_of_dvd hc hdvd).trans hc_le
    have hjR : (b.2 j:ℝ) ≤ ((c b*p:ℕ):ℝ) := by exact_mod_cast hj_le
    exact mem_Icc.mpr ⟨hjpos,Nat.le_floor (hjR.trans hN₂)⟩
  · rw [hsumIntervals]
    simpa only [α,γ,c,Complex.norm_real,Real.norm_eq_abs] using hBound
end
private theorem heathBrownSliceWeights_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kind : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) {H : ℝ} (hH : 1 ≤ H)
    (hlog : ∀ j, 0 ≤ Real.log (m j:ℝ) ∧ Real.log (m j:ℝ) ≤ H) :
    |(heathBrownSliceWeights kind i m).1| ≤ H^(Fintype.card ι) ∧
      |(heathBrownSliceWeights kind i m).2| ≤ H^((univ.erase i).card) := by
  let s := (univ : Finset ι).erase i
  let w := ∏ j ∈ s, (kind j).eval (m j)
  have hH₀ : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans hH
  have hμ (j : ι) : |(ArithmeticFunction.moebius (m j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m j))
  have hweight (j : ι) : |(kind j).eval (m j)| ≤ H := by
    cases hj : kind j with
    | constant => simpa only [hj,HeathBrownFactorWeight.eval,abs_one] using hH
    | moebius =>
      simpa only [hj,HeathBrownFactorWeight.eval] using (hμ j).trans hH
    | logarithm =>
      simpa only [hj,HeathBrownFactorWeight.eval,abs_of_nonneg (hlog j).1] using (hlog j).2
  have hw : |w| ≤ H^s.card := by
    change |∏ j ∈ s, (kind j).eval (m j)| ≤ H^s.card
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j ∈ s, H := prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hweight j)
      _ = _ := by simp
  have hpows : H^s.card*H = H^(Fintype.card ι) := by
    rw [← pow_succ]
    congr 1
    simpa only [s,card_univ] using card_erase_add_one (mem_univ i)
  have hwsmall : |w| ≤ H^(Fintype.card ι) :=
    hw.trans (by rw [← hpows]; exact le_mul_of_one_le_right (pow_nonneg hH₀ _) hH)
  cases hi : kind i with
  | constant =>
    simpa only [heathBrownSliceWeights,hi,abs_zero] using
      And.intro hwsmall (pow_nonneg hH₀ s.card)
  | moebius =>
    have habs : |-(ArithmeticFunction.moebius (m i):ℝ)*w| ≤ H^(Fintype.card ι) := by
      rw [abs_mul,abs_neg]
      calc
        _ ≤ 1*|w| := mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hwsmall
    simpa only [heathBrownSliceWeights,hi,abs_zero] using
      And.intro habs (pow_nonneg hH₀ s.card)
  | logarithm =>
    have habs : |Real.log (m i:ℝ)*w| ≤ H^(Fintype.card ι) := by
      rw [abs_mul,abs_of_nonneg (hlog i).1,← hpows,mul_comm (H^s.card) H]
      exact mul_le_mul (hlog i).2 hw (abs_nonneg _) hH₀
    simpa only [heathBrownSliceWeights,hi] using And.intro habs hw
theorem heathBrownShortBoxSliceMass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kind : ι → HeathBrownFactorWeight) {N : ℝ} (hN : 1 ≤ N) (I : Finset (ι × (ι → ℕ)))
    (hI : ∀ b ∈ I, ∀ j, b.2 j ∈ Icc 1 ⌊2*N⌋₊) :
    let H := max 1 (Real.log (2*N))
    (∑ b ∈ I, ((|(heathBrownSliceWeights kind b.1 b.2).1| +
      2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2|) / ((∏ j, b.2 j : ℕ):ℝ))) ≤
      (3*H^(Fintype.card ι)) * ((Fintype.card ι:ℝ) *
        (∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j:ℝ))^(Fintype.card ι)) := by
  classical
  let H := max 1 (Real.log (2*N))
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans hH
  have hterm (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      |(heathBrownSliceWeights kind b.1 b.2).1| +
        2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2| ≤ 3*H^(Fintype.card ι) := by
    have hm (j : ι) := mem_Icc.mp (hI b hb j)
    have hlog (j : ι) : 0 ≤ Real.log (b.2 j:ℝ) ∧ Real.log (b.2 j:ℝ) ≤ H := by
      have hj : (1:ℝ) ≤ b.2 j := by exact_mod_cast (hm j).1
      have hjFloor : (b.2 j:ℝ) ≤ (⌊2*N⌋₊:ℝ) := by exact_mod_cast (hm j).2
      have hj₂ : (b.2 j:ℝ) ≤ 2*N := hjFloor.trans (Nat.floor_le (by linarith))
      exact ⟨Real.log_nonneg hj, (Real.log_le_log (by linarith) hj₂).trans (le_max_right _ _)⟩
    obtain ⟨hα,hγ⟩ := heathBrownSliceWeights_abs_le kind b.1 b.2 hH hlog
    have hpow : H^((univ.erase b.1).card)*H = H^(Fintype.card ι) := by
      rw [← pow_succ]
      congr 1
      simpa only [card_univ] using card_erase_add_one (mem_univ b.1)
    calc
      _ ≤ H^(Fintype.card ι) + (2*H)*H^((univ.erase b.1).card) := by
        apply add_le_add hα
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          hγ (abs_nonneg _) (by positivity)
      _ = 3*H^(Fintype.card ι) := by rw [← hpow]; ring
  dsimp only
  calc
    _ ≤ ∑ b ∈ I, (3*H^(Fintype.card ι)) * (1/((∏ j, b.2 j : ℕ):ℝ)) := by
      apply sum_le_sum
      intro b hb
      simpa only [div_eq_mul_inv,one_mul] using
        (mul_le_mul_of_nonneg_right (hterm b hb) (by positivity :
          0 ≤ (((∏ j, b.2 j : ℕ):ℝ))⁻¹))
    _ = (3*H^(Fintype.card ι)) * (∑ b ∈ I, 1/((∏ j, b.2 j : ℕ):ℝ)) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (shortSliceHarmonicMass_le I ⌊2*N⌋₊ hI) (by positivity)
end H1LowTail
end
/- H1BTypeIIFullLevelShortCharacter -/
section
noncomputable section
open Filter Finset TwinH2.CommonModulusLS
open scoped BigOperators Topology Classical
namespace H1LowTail
section
theorem eventually_heathBrownShortCoefficient_character_logSaving (hEst : H1OuterFacts)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (Z : ℝ) (kind : ι → HeathBrownFactorWeight),
      2*Real.exp (Real.sqrt (Real.log N)) ≤ Z →
      (∀ w, w ∈ T ↔
        (∀ j, lo j < (w j : ℝ) ∧ (w j : ℝ) ≤ hi j) ∧
        N < ((∏ j, w j : ℕ) : ℝ) ∧ ((∏ j, w j : ℕ) : ℝ) ≤ 2*N ∧
        Squarefree (∏ j, w j) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ j, w j) → Z < (p : ℝ)) →
      ∀ β : ℕ → ℝ,
      (∀ n ∈ Icc 1 ⌊2*N⌋₊, β n =
        ∑ w ∈ T.filter (fun w => (∏ j, w j) = n), ∏ j, (kind j).eval (w j)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊, (β n : ℂ)*χ (n : ZMod q)‖ ≤ C*N/(Real.log N)^A := by
  let k := Fintype.card ι
  obtain ⟨C,hC,hSW⟩ := heathBrownShortBox_character_siegelWalfisz (hEst := hEst) (ι := ι)
    (A := ((A+2*k : ℕ) : ℝ)) (B := (B : ℝ)) (by positivity) (by positivity)
  let K := (3 : ℝ)*(k : ℝ)*(6 : ℝ)^k
  refine ⟨C*K+1, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [hSW, eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hAt hN hL
  let L := Real.log N
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := by linarith
  intro T lo hi Z kind hZ hT β hβ q hq hqB χ hχ
  have hP (w : ι → ℕ) (hw : w ∈ T) : (∏ j, w j) ∈ Icc 1 ⌊2*N⌋₊ := by
    obtain ⟨_, hlow, hhigh, _, _⟩ := (hT w).mp hw
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hN₀.trans hlow), Nat.le_floor hhigh⟩
  rw [heathBrownShortCoefficient_characterSum T kind _ β χ hP hβ]
  obtain ⟨I,hI,hBound⟩ := hAt T lo hi Z kind hZ hT q hq
    (by simpa only [Real.rpow_natCast] using hqB) χ hχ
  rw [Real.rpow_natCast] at hBound
  have hlog : Real.log (2*N) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) hN₀.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN]
  have hH : max 1 (Real.log (2*N)) ≤ 2*L := max_le (by linarith only [hL]) hlog
  have hfloor : (1 : ℝ) ≤ (⌊2*N⌋₊ : ℕ) := by
    have h : (1 : ℕ) ≤ ⌊2*N⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ 2*N by push_cast; linarith)
    exact_mod_cast h
  have hfloor_log : Real.log (⌊2*N⌋₊ : ℕ) ≤ Real.log (2*N) :=
    Real.log_le_log (zero_lt_one.trans_le hfloor) (Nat.floor_le (by positivity))
  have hHarmonic : (∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j : ℝ)) ≤ 3*L :=
    (common_harmonic_sum_le _).trans (by linarith only [hfloor_log,hlog,hL])
  have hMass := heathBrownShortBoxSliceMass_le kind (show 1 ≤ N by linarith) I hI
  dsimp only at hMass
  calc
    _ ≤ (C*N/L^(A+2*k)) * ((3*(max 1 (Real.log (2*N)))^k) *
        ((k : ℝ)*(∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j : ℝ))^k)) :=
      hBound.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
    _ ≤ (C*N/L^(A+2*k)) * ((3*(2*L)^k)*((k : ℝ)*(3*L)^k)) := by
      gcongr
    _ = (C*K)*N/L^A := by
      dsimp only [K]
      rw [show (6 : ℝ) = 2*3 by norm_num]
      rw [pow_add, pow_mul]
      simp only [mul_pow]
      field_simp [hL₀.ne']
      ring
    _ ≤ _ := by gcongr; linarith
end
end H1LowTail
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
/- H1BTypeIIFullLevelOrderedCharacter -/
section
noncomputable section
open Filter Finset ArithmeticFunction H1LowTail
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
private theorem roughCutoff_product_coprime_iff (z : ℝ) (n : ℕ) :
    n.Coprime (roughSiftingPrimeProduct z) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ) := by
  refine ⟨fun h _ hp hd => roughSiftingThreshold_le_prime_of_coprime h hp hd,fun h => ?_⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n.gcd (roughSiftingPrimeProduct z) ≠ 1 from hn)
  have hpP : p ∈ (roughSiftingPrimeProduct z).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans (Nat.gcd_dvd_right _ _),(roughSiftingPrimeProduct_squarefree z).ne_zero⟩
  rw [roughSiftingPrimeProduct_primeFactors] at hpP
  exact (mem_filter.mp hpP).2.not_ge (h p hp (hd.trans (Nat.gcd_dvd_left _ _)))
theorem hardHBOrderedConvolution_eq_squarefreeBox
    (fs : List (ArithmeticFunction ℝ)) (P : ℕ) (z : ℕ) (N : ℝ)
    (lo hi : Fin fs.length → ℕ) (kind : Fin fs.length → HeathBrownFactorWeight)
    (hP : ∀ n : ℕ, n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p)
    (hF : ∀ (i : Fin fs.length) (n : ℕ), 0 < n →
      fs[i.val] n = if lo i < n ∧ n ≤ hi i ∧ n.Coprime P then (kind i).eval n else 0) :
    let T := (Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
      (fun w => N < ((∏ i, w i : ℕ) : ℝ) ∧ ((∏ i, w i : ℕ) : ℝ) ≤ 2*N ∧
        Squarefree (∏ i, w i) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ i, w i : ℕ) → z < p)
    ∀ n : ℕ, 0 < n →
      (if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then fs.prod n else 0) =
        ∑ w ∈ T.filter (fun w => (∏ i, w i) = n), ∏ i, (kind i).eval (w i) := by
  intro T n hn
  let isInBand (m : ℕ) := N < (m : ℝ) ∧ (m : ℝ) ≤ 2*N ∧ Squarefree m ∧ m.Coprime P
  let U := (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
    (fun w => (∏ i, w i) = n)
  have hU (w : Fin fs.length → ℕ) (hw : w ∈ U) :
      (∏ i, w i) = n ∧ ∀ i, 0 < w i ∧ w i ∣ n := by
    refine ⟨(mem_filter.mp hw).2, fun i => ?_⟩
    have hd := Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.dvd_of_mem_divisors hd⟩
  have hT (w : Fin fs.length → ℕ) :
      w ∈ T.filter (fun w => (∏ i, w i) = n) ↔
        (∀ i, lo i < w i ∧ w i ≤ hi i) ∧ (∏ i, w i) = n ∧ isInBand n := by
    change w ∈ _ ↔ _
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,isInBand,hP]
    constructor
    · rintro ⟨⟨hbox,hband⟩,he⟩
      exact ⟨hbox,he,he ▸ hband⟩
    · rintro ⟨hbox,he,hband⟩
      exact ⟨⟨hbox,he.symm ▸ hband⟩,he⟩
  change (if isInBand n then fs.prod n else 0) = _
  by_cases hband : isInBand n
  · rw [if_pos hband,hardHBOrderedConvolution_apply_fin fs hn]
    have hsub : T.filter (fun w => (∏ i, w i) = n) ⊆ U := by
      intro w hw
      have he := ((hT w).mp hw).2.1
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),he⟩
      rw [← he]
      exact dvd_prod_of_mem w (mem_univ i)
    have hcop (w : Fin fs.length → ℕ) (hw : w ∈ U) (i : Fin fs.length) :
        (w i).Coprime P := by
      apply (hP _).mpr
      intro p hp hd
      exact (hP n).mp hband.2.2.2 p hp (hd.trans ((hU w hw).2 i).2)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro w hw
      apply prod_congr rfl
      intro i _
      have hb := ((hT w).mp hw).1 i
      rw [hF i (w i) ((hU w (hsub hw)).2 i).1,if_pos ⟨hb.1,hb.2,hcop w (hsub hw) i⟩]
    · intro w hw hnot
      have hnbox : ¬ ∀ i, lo i < w i ∧ w i ≤ hi i :=
        fun hb => hnot ((hT w).mpr ⟨hb,(hU w hw).1,hband⟩)
      obtain ⟨i,hi'⟩ := not_forall.mp hnbox
      apply prod_eq_zero (mem_univ i)
      rw [hF i (w i) ((hU w hw).2 i).1]
      exact if_neg (fun h => hi' ⟨h.1,h.2.1⟩)
  · rw [if_neg hband]
    exact (sum_eq_zero (fun w hw => (hband ((hT w).mp hw).2.2).elim)).symm
section
theorem eventually_hardHBBoxAxis_squarefree_character_logSaving (hEst : H1OuterFacts) (k A B : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ (P z y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool),
      let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
      let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length = k →
      (∀ B₀ ∈ boxes, ∃ lo hi : ℕ, B₀ = Ioc lo hi) →
      (∀ n : ℕ, n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p) →
      2*Real.exp (Real.sqrt (Real.log N)) ≤ (z : ℝ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊,
        ((if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then
            hardHBBoxAxis fs labels b n else 0 : ℝ) : ℂ)*χ (n : ZMod q)‖ ≤
        C*N/(Real.log N)^A := by
  obtain ⟨C,hC,hSW⟩ := eventually_heathBrownShortCoefficient_character_logSaving (hEst := hEst) (ι := Fin k) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hAt
  intro P z y j boxes labels b fs axis hk hBoxes hP hZ q hq hqB χ hχ
  obtain ⟨lo,hi,kind,hF⟩ := hardHBBoxAxis_factors P y j boxes labels b hBoxes
  subst k
  let T := (Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
    (fun w => N < ((∏ i, w i : ℕ) : ℝ) ∧ ((∏ i, w i : ℕ) : ℝ) ≤ 2*N ∧
      Squarefree (∏ i, w i) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ i, w i : ℕ) → z < p)
  refine hAt T (fun i => lo i) (fun i => hi i) z kind hZ ?_ _ ?_ q hq hqB χ hχ
  · intro w
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    rfl
  · intro n hn
    exact hardHBOrderedConvolution_eq_squarefreeBox axis P z N lo hi kind hP hF n (mem_Icc.mp hn).1
end
section
theorem eventually_hardHBBoxAxis_rough_squarefree_character_logSaving (hEst : H1OuterFacts)
    (k A B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (N : ℝ), x^η ≤ N → N ≤ x →
      ∀ (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
      let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length = k →
      (∀ B₀ ∈ boxes, ∃ lo hi : ℕ, B₀ = Ioc lo hi) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊,
        ((if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then
            hardHBBoxAxis fs labels b n else 0 : ℝ) : ℂ)*χ (n : ZMod q)‖ ≤
        C*N/(Real.log N)^A := by
  obtain ⟨C,hC,hSW⟩ := (eventually_hardHBBoxAxis_squarefree_character_logSaving (hEst := hEst)) k A B
  obtain ⟨N₀,hAt⟩ := eventually_atTop.1 hSW
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_roughOrdered_integerCutoff 0,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 1 N₀)] with x hZ hx
  intro N hxN hNx y j boxes labels b P fs axis hk hBoxes
  let z := ⌈roughSiftingThreshold x⌉₊-1
  have hNP : N₀ ≤ N := (le_max_right 1 N₀).trans (hx.trans hxN)
  have hN : 1 ≤ N := (le_max_left 1 N₀).trans (hx.trans hxN)
  have hP (n : ℕ) : n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p :=
    (roughCutoff_product_coprime_iff _ n).trans
      (forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => (hZ.2.2.2 p).symm)
  exact hAt N hNP P z y j boxes labels b hk hBoxes hP (hZ.2.2.1 N hN hNx)
end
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
theorem odd_unit (ho : Odd q) : IsUnit (-(2:ZMod q)) := by
  have h := (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  exact (by simpa only [Nat.cast_ofNat] using h.neg)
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
end
end H1Tail.TypeIII.FreePair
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
theorem bad_mask_card {d N Z : ℕ} (hd : 0 < d) (hZ : 0 < Z) (P : Finset ℕ)
    (hP : P ⊆ Ioc 0 N) (hRough : ∀ n ∈ P, ∀ p, p.Prime → p ∣ n → Z ≤ p) :
    ((P.filter (fun n => ¬n.Coprime d)).card : ℝ) ≤ (d.primeFactors.card : ℝ)*((N : ℝ)/Z) := by
  let S := d.primeFactors.filter (fun p => Z ≤ p)
  let F (p : ℕ) := (Ioc 0 N).filter (p ∣ ·)
  have hSub : P.filter (fun n => ¬n.Coprime d) ⊆ S.biUnion F := by
    intro n hn
    obtain ⟨hn,hncop⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd d ≠ 1 from hncop)
    have hpn := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpd' := hpd.trans (Nat.gcd_dvd_right _ _)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd',hd.ne'⟩,hRough n hn p hp hpn⟩,
      mem_filter.mpr ⟨hP hn,hpn⟩⟩
  calc
    _ ≤ ((S.biUnion F).card : ℝ) := Nat.cast_le.mpr (card_le_card hSub)
    _ ≤ ∑ p ∈ S, ((F p).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := S) (t := F))
    _ ≤ ∑ _p ∈ S, (N : ℝ)/Z := by
      apply sum_le_sum
      intro p hp
      have hpZ := (mem_filter.mp hp).2
      unfold F
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      calc
        _ ≤ (N : ℝ)/p := Nat.cast_div_le
        _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Nat.cast_pos.mpr hZ) (Nat.cast_le.mpr hpZ)
    _ = (S.card : ℝ)*((N : ℝ)/Z) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity)
theorem norm_sum_sub_filter_le (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (β : ℕ → ℂ) {W : ℝ}
    (hW : ∀ n ∈ S, ‖β n‖ ≤ W) :
    ‖(∑ n ∈ S, β n) - (∑ n ∈ S.filter p, β n)‖ ≤ ((S.filter (fun n => ¬p n)).card : ℝ)*W := by
  rw [← sum_filter_add_sum_filter_not S p β,add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => ¬p n), ‖β n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S.filter (fun n => ¬p n), W := sum_le_sum (fun n hn => hW n (mem_filter.mp hn).1)
    _ = _ := by simp only [sum_const,nsmul_eq_mul]
theorem roughShort_not_squarefree_card_le_of_pos {N Z : ℕ} (hZ : 0 < Z) (P : Finset ℕ)
    (hP : P ⊆ Ioc 0 N) (hRough : ∀ n ∈ P, ∀ p, p.Prime → p ∣ n → Z < p) :
    ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ (N : ℝ)/Z := by
  by_cases h : Z ≤ N
  · exact roughShort_not_squarefree_card_le N Z hZ h P hP hRough
  have hEmpty : P.filter (fun n => ¬Squarefree n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hnP,hnSq⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnSq
    push Not at hnSq
    obtain ⟨p,hp,hpn⟩ := hnSq
    have hn' := mem_Ioc.mp (hP hnP)
    have hDvd : p ∣ n := (dvd_mul_right p p).trans hpn
    exact h ((hRough n hnP p hp hDvd).le.trans ((Nat.le_of_dvd hn'.1 hDvd).trans hn'.2))
  rw [hEmpty,card_empty,Nat.cast_zero]
  positivity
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
section
theorem mask_saving (hEst : H1OuterFacts) {η : ℝ} (hη : 0 < η)
    (k A B : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (v : ℝ), η ≤ v → v ≤ 1 → ∀ (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ))
        (labels : List Bool) (axis : Bool),
      let fs := hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y j) boxes
      ((fs.zip labels).filter (fun p => p.2 == axis)).length = k →
      (∀ R ∈ boxes, ∃ lo hi : ℕ, R = Ioc lo hi) →
      let N := x^v
      ∀ (d q : ℕ), 0 < d → 0 < q → (q : ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ (fullLevelShortSupport x v).filter (fun n => n.Coprime d),
        (hardHBBoxAxis fs labels axis n : ℂ)*χ (n : ZMod q)‖ ≤
        C*((d.primeFactors.card : ℝ)+1)*N/(Real.log N)^A := by
  obtain ⟨C,hC,hSW⟩ := (eventually_hardHBBoxAxis_rough_squarefree_character_logSaving (hEst := hEst)) k A B hη
  let D := (3 : ℝ)^12/η^36
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C+4*D,by positivity,?_⟩
  filter_upwards [hSW,eventually_roughOrdered_integerCutoff (A+36),eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (1/η))] with x hAt hCut hx hLogMax
  intro v hηv hv y j boxes labels axis fs hk hBoxes N d q hd hq hqB χ hχ
  let z := ⌈roughSiftingThreshold x⌉₊-1
  let P := fullLevelShortSupport x v
  let β := hardHBBoxAxis fs labels axis
  let f (n : ℕ) := (β n : ℂ)*χ (n : ZMod q)
  let L := Real.log N
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hLog : 1 < Real.log x := (le_max_left _ _).trans_lt hLogMax
  have hN : 0 < N := Real.rpow_pos_of_pos hx₀ _
  have hNx : N ≤ x := by simpa only [N,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁.le hv
  have hxN : x^η ≤ N := Real.rpow_le_rpow_of_exponent_le hx₁.le hηv
  have hL₁ : η*Real.log x ≤ L := by
    dsimp only [L,N]
    rw [Real.log_rpow hx₀]
    exact mul_le_mul_of_nonneg_right hηv (Real.log_nonneg hx₁.le)
  have hL₂ : 1 ≤ L := ((div_le_iff₀ hη).mp ((le_max_right _ _).trans hLogMax.le)).trans_eq
    (mul_comm (Real.log x) η) |>.trans hL₁
  have hL : 0 < L := zero_lt_one.trans_le hL₂
  have hCutPow : L^(A+36) ≤ (z : ℝ) :=
    (pow_le_pow_left₀ hL.le (Real.log_le_log hN hNx) _).trans hCut.2.1
  have hz₀ : 0 < z := hCut.1
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr hz₀
  have hP (n : ℕ) (hn : n ∈ P) : 0 < n ∧ (n : ℝ) ≤ 2*N ∧
      n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)) := by
    obtain ⟨hnI,_,hnU,hnP⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp hnI).1,hnU,hnP⟩
  have hCap : P ⊆ Ioc 0 ⌊2*N⌋₊ := fun n hn => mem_Ioc.mpr ⟨(hP n hn).1,Nat.le_floor (hP n hn).2.1⟩
  have hRough (n : ℕ) (hn : n ∈ P) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : z < p :=
    (hCut.2.2.2 p).mpr (roughSiftingThreshold_le_prime_of_coprime (hP n hn).2.2 hp hpn)
  have hF (n : ℕ) (hn : n ∈ P) : ‖f n‖ ≤ D*L^36 := by
    rw [show f n = (β n : ℂ)*χ (n : ZMod q) from rfl,norm_mul,Complex.norm_real]
    have hβ := hardHBBoxAxis_norm_le hx hLog y j boxes labels axis
      (hP n hn).1 ((hP n hn).2.1.trans (mul_le_mul_of_nonneg_left hNx (by norm_num))) (hP n hn).2.2
    have hτ : (Real.log x)^36 ≤ (L/η)^36 := by
      apply pow_le_pow_left₀ (Real.log_nonneg hx₁.le)
      exact (le_div_iff₀ hη).mpr (by linarith only [hL₁,mul_comm η (Real.log x)])
    calc
      _ ≤ ‖β n‖*1 := mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
      _ ≤ fullLevelHBWeight x := by simpa only [mul_one,fullLevelHBWeight] using hβ
      _ ≤ (3 : ℝ)^12*(Real.log x)^36 := fullLevelHBWeight_le_logPower hx₁ hLog.le
      _ ≤ (3 : ℝ)^12*(L/η)^36 := mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = _ := by dsimp only [D]; rw [div_pow]; ring
  have hSqCard : ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ 2*N/z :=
    (roughShort_not_squarefree_card_le_of_pos hz₀ P hCap hRough).trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hz.le)
  have hDC' : ((P.filter (fun n => ¬n.Coprime d)).card : ℝ) ≤ (d.primeFactors.card : ℝ)*(2*N/z) :=
    (bad_mask_card hd hz₀ P hCap (fun n hn p hp hpn => (hRough n hn p hp hpn).le)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hz.le)
        (Nat.cast_nonneg _))
  have hShort : ‖∑ n ∈ P.filter Squarefree, f n‖ ≤ C*N/L^A := by
    have h := hAt N hxN hNx y j boxes labels axis (by simpa only [List.length_map] using hk) hBoxes q hq hqB χ hχ
    convert h using 1
    rw [show P.filter Squarefree = (Icc 1 ⌊2*N⌋₊).filter
        (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧
          n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) by
            ext n
            simp only [P,fullLevelShortSupport,mem_filter]
            tauto, sum_filter]
    apply congrArg norm
    apply sum_congr rfl
    intro n hn
    dsimp only [f]
    split_ifs <;> first | rfl | simp only [Complex.ofReal_zero,zero_mul]
  have hNum : (2*N/z)*(D*L^36) ≤ 2*D*N/L^A := by
    calc
      _ ≤ (2*N/L^(A+36))*(D*L^36) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) hCutPow) (by positivity)
      _ = _ := by rw [pow_add]; field_simp [hL.ne']
  have hPrice₀ : 0 ≤ D*L^36 := mul_nonneg hD.le (pow_nonneg hL.le _)
  have hA : ‖(∑ n ∈ P, f n)-(∑ n ∈ P.filter Squarefree, f n)‖ ≤ (2*N/z)*(D*L^36) := calc
    _ ≤ ((P.filter (fun n => ¬Squarefree n)).card : ℝ)*(D*L^36) := by
      simpa only using (norm_sum_sub_filter_le (W := D*L^36) P Squarefree f hF)
    _ ≤ _ := mul_le_mul_of_nonneg_right hSqCard hPrice₀
  have hB : ‖(∑ n ∈ P, f n)-(∑ n ∈ P.filter (fun n => n.Coprime d), f n)‖ ≤
      ((d.primeFactors.card : ℝ)*(2*N/z))*(D*L^36) := calc
    _ ≤ ((P.filter (fun n => ¬n.Coprime d)).card : ℝ)*(D*L^36) := by
      simpa only using (norm_sum_sub_filter_le (W := D*L^36) P (fun n => n.Coprime d) f hF)
    _ ≤ _ := mul_le_mul_of_nonneg_right hDC' hPrice₀
  change ‖∑ n ∈ P.filter (fun n => n.Coprime d), f n‖ ≤ _
  calc
    _ ≤ ‖(∑ n ∈ P, f n)-(∑ n ∈ P.filter (fun n => n.Coprime d), f n)‖ +
         ‖(∑ n ∈ P, f n)-(∑ n ∈ P.filter Squarefree, f n)‖ + ‖∑ n ∈ P.filter Squarefree, f n‖ := by
      let U : ℂ := ∑ n ∈ P, f n
      let V : ℂ := ∑ n ∈ P.filter (fun n => n.Coprime d), f n
      let W : ℂ := ∑ n ∈ P.filter Squarefree, f n
      change ‖V‖ ≤ ‖U-V‖+‖U-W‖+‖W‖
      calc
        _ = ‖(V-U)+(U-W)+W‖ := congrArg (fun z : ℂ => ‖z‖) (by ring)
        _ ≤ ‖(V-U)+(U-W)‖+‖W‖ := norm_add_le _ _
        _ ≤ ‖(V-U)‖+‖(U-W)‖+‖W‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by rw [norm_sub_rev V U]
    _ ≤ (d.primeFactors.card : ℝ)*((2*N/z)*(D*L^36)) + (2*N/z)*(D*L^36) + C*N/L^A := by
      exact add_le_add (add_le_add (hB.trans_eq (by ring)) hA) hShort
    _ ≤ (d.primeFactors.card : ℝ)*(2*D*N/L^A)+(2*D*N/L^A)+C*N/L^A :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hNum (Nat.cast_nonneg _)) hNum) le_rfl
    _ ≤ _ := by
      have hh : 0 ≤ (2*D+C)*(d.primeFactors.card:ℝ)*N/L^A := by positivity
      have hi : 0 ≤ 2*D*N/L^A := by positivity
      change _ ≤ (C+4*D)*((d.primeFactors.card:ℝ)+1)*N/L^A
      rw [show (C+4*D)*((d.primeFactors.card:ℝ)+1)*N/L^A = (d.primeFactors.card:ℝ)*(2*D*N/L^A)+2*D*N/L^A+C*N/L^A + ((2*D+C)*(d.primeFactors.card:ℝ)*N/L^A + 2*D*N/L^A) by ring]
      exact le_add_of_nonneg_right (add_nonneg hh hi)
end
end
section
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
theorem positive_eq (a : ℕ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    positiveCharacterSum a N q χ = ∑ n ∈ Icc 1 N, a n*χ (n:ZMod q) := by
  simp only [positiveCharacterSum,intervalCharacterSum,zero_add,positiveIntervalCoefficients]
  refine sum_bij' (fun n _ => n.toNat) (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Icc]
    omega
  · intro n hn
    rw [mem_Icc] at hn
    rw [mem_Ioc]
    omega
  · intro n hn
    exact Int.toNat_of_nonneg (mem_Ioc.mp hn).1.le
  · intro n _
    simp
  intro n hn
  have hh := Int.toNat_of_nonneg (mem_Ioc.mp hn).1.le
  rw [← Int.cast_natCast (R := ZMod q) n.toNat,hh]
def coef (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ) (n : ℕ) : ℂ :=
  if n ∈ S then (f n : ℂ)/(W:ℂ) else 0
theorem coef_bound (S : Finset ℕ) (f : ℕ → ℝ) {W : ℝ} (hW : 0 < W)
    (hf : ∀ n ∈ S, |f n| ≤ W) (n : ℕ) : ‖coef S f W n‖ ≤ 1 := by
  by_cases hn : n ∈ S
  · rw [coef,if_pos hn,norm_div,Complex.norm_of_nonneg hW.le,Complex.norm_real,
      Real.norm_eq_abs,div_le_iff₀ hW,one_mul]
    exact hf _ hn
  rw [coef,if_neg hn,norm_zero]; norm_num
theorem masked_sum {S : Finset ℕ} {N : ℕ} (hS : S ⊆ Icc 1 N)
    (f : ℕ → ℝ) (W : ℝ) (d q : ℕ) (χ : DirichletCharacter ℂ q) :
    positiveCharacterSum (coprimeMask (coef S f W) d) N q χ =
      (∑ n ∈ S.filter (fun n => n.Coprime d), (f n : ℂ)*χ (n:ZMod q))/(W:ℂ) := by
  rw [positive_eq,sum_div]
  symm
  trans ∑ n ∈ S, coprimeMask (coef S f W) d n*χ (n:ZMod q)
  · rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    simp only [coprimeMask,coef,if_pos hn]
    split_ifs <;> ring
  exact sum_subset hS fun n _ hn => by simp [coprimeMask,coef,hn]
theorem tiny_log (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ ν : ℝ, 1/1000 ≤ ν →
      (log x)^B ≤ (log (x^ν))^(B+1) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop ((1000:ℝ)^(B+1))] with x hx hl
  intro ν hν
  have hx₀ := zero_lt_one.trans hx
  have hlog := log_pos hx
  rw [log_rpow hx₀]
  calc
    _ = (log x)^B*((1/1000:ℝ)^(B+1)*(1000:ℝ)^(B+1)) := by
      rw [← mul_pow,show (1/1000:ℝ)*1000 = 1 by norm_num,one_pow,mul_one]
    _ ≤ (log x)^B*((1/1000:ℝ)^(B+1)*log x) := by gcongr
    _ = ((1/1000:ℝ)*log x)^(B+1) := by rw [mul_pow,pow_succ (log x)]; ring
    _ ≤ _ := by gcongr
section
theorem mask_uniform (hEst : H1OuterFacts) (A B : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/2 →
      ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool),
      (∀ U ∈ b, ∃ lo hi : ℕ, U = Ioc lo hi) → labels.length = 2*(j.val+1) →
      ∀ W : ℝ, 1 ≤ W → ∀ (d q : ℕ), 0 < d → (d:ℝ) ≤ x → 0 < q → (q:ℝ) ≤ (log x)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      let β := hardHBBoxAxis (array x j b) labels false
      let a := coef (fullLevelShortSupport x ν) β W
      ‖positiveCharacterSum (coprimeMask a d) ⌊2*x^ν⌋₊ q χ‖ ≤ C*x^ν/(log x)^A := by
  choose C hC hAt using fun k => mask_saving (hEst := hEst) (η := 1/1000) (by norm_num) k (A+1) (B+1)
  let D := ∑ k ∈ range 13, C k
  have hLe {k : ℕ} (hk : k ∈ range 13) : C k ≤ D :=
    single_le_sum (fun r _ => (hC r).le) hk
  have hD := (hC 0).trans_le (hLe (by decide))
  refine ⟨3*D*1000^(A+1),by positivity,?_⟩
  filter_upwards [(eventually_all_finset (range 13)).2 (fun r _ => hAt r),
    tiny_log B,eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x hAll hpow hx hl
  intro ν hν hν' j b labels hb hlab W hW d q hd hdx hq hqB χ hχ β a
  have hx₀ := zero_lt_one.trans hx
  have hlog := log_pos hx
  let fs := array x j b
  let k := ((fs.zip labels).filter (fun p => p.2 == false)).length
  have hk : k ∈ range 13 := by
    rw [mem_range]
    have hlen : k ≤ labels.length := by
      unfold k
      exact List.length_filter_le _ _ |>.trans (by rw [List.length_zip]; exact min_le_right _ _)
    have hj := j.isLt
    omega
  have hs := hAll k hk ν hν (by linarith only [hν']) ⌊(2*x)^(1/6 : ℝ)⌋₊ j b labels false
    rfl hb d q hd hq (hqB.trans (hpow ν hν)) χ hχ
  have hW₀ := zero_lt_one.trans_le hW
  have hS : fullLevelShortSupport x ν ⊆ Icc 1 ⌊2*x^ν⌋₊ := filter_subset _ _
  unfold a
  rw [masked_sum hS,norm_div,Complex.norm_of_nonneg hW₀.le]
  refine (div_le_self (norm_nonneg _) hW).trans (hs.trans ?_)
  have hl₁ : 1/1000*log x ≤ log (x^ν) := by
    rw [log_rpow hx₀]
    exact mul_le_mul_of_nonneg_right hν hlog.le
  calc
    _ ≤ D*(3*log x)*x^ν/(1/1000*log x)^(A+1) := by
      have hc := hC k
      have hc' := hLe hk
      have he := omega_bound hd hdx hl
      gcongr
    _ = _ := by
      rw [mul_pow,pow_succ (log x),one_div,inv_pow]
      field_simp
end
end
end H1Tail.TypeIII.LowBV
end
end
/- H2ClassicalScalar -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
namespace TwinH2.CharacterBilinear
theorem square_mul_rpow {L : ℝ} (hL : 0 < L) (B : ℝ) :
    L ^ 2 * L ^ B = L ^ (B + 2) := by
  rw [Real.rpow_add hL, Real.rpow_two]
  ring
theorem rpow_div_le_inv {L u v A : ℝ} (hL : 1 ≤ L) (huv : u + A ≤ v) :
    L ^ u / L ^ v ≤ 1 / L ^ A := by
  have hLpos : 0 < L := by linarith
  calc
    L ^ u / L ^ v = L ^ (u - v) := (Real.rpow_sub hLpos _ _).symm
    _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = 1 / L ^ A := by rw [Real.rpow_neg hLpos.le, one_div]
theorem power_log_payment {Y L A p delta : ℝ} (hY : 0 < Y) (hL : 0 < L)
    (hpay : L ^ (A + p) ≤ Y ^ delta) :
    Y ^ (1 - delta) * L ^ p ≤ Y / L ^ A := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).mpr
  calc
    Y ^ (1 - delta) * L ^ p * L ^ A = Y ^ (1 - delta) * L ^ (A + p) := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ Y ^ (1 - delta) * Y ^ delta :=
      mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = Y := by rw [← Real.rpow_add hY]; simp
theorem log_floor_cutoff {L A : ℝ} (hL : 2 ≤ L) (hA : 0 ≤ A) :
    1 ≤ ⌊L ^ (A + 4)⌋₊ ∧
      (L ^ (A + 4)) / 2 ≤ (⌊L ^ (A + 4)⌋₊ : ℝ) ∧
      (⌊L ^ (A + 4)⌋₊ : ℝ) ≤ L ^ (A + 4) := by
  have hLone : 1 ≤ L := by linarith
  have hbase : 2 ≤ L ^ (A + 4) := by
    apply hL.trans
    simpa using (Real.rpow_le_rpow_of_exponent_le hLone (show (1 : ℝ) ≤ A + 4 by linarith))
  have hfloor := Nat.lt_floor_add_one (L ^ (A + 4))
  refine ⟨?_, ?_, Nat.floor_le (by positivity)⟩
  · apply Nat.le_floor
    norm_num
    linarith
  · linarith
end TwinH2.CharacterBilinear
end
end
/- H1BoxMean -/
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
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
theorem energy_le (a : ℕ → ℂ) (b : ℕ → ℂ) (M N : ℕ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    energyScale a b M N ≤ 36 * Real.sqrt M * Real.sqrt N := by
  have hEa : positiveCoefficientMass a M ≤ (M : ℝ) := by
    simpa using positive_mass_le a M 1 ha
  have hEb : positiveCoefficientMass b N ≤ (N : ℝ) := by
    simpa using positive_mass_le b N 1 hb
  unfold energyScale
  gcongr
theorem axis_product {M N : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hMN : (M : ℝ) * N ≤ 8 * Y) :
    Real.sqrt M * Real.sqrt N ≤ 3 * Real.sqrt Y := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N),
    mul_pow, Real.sq_sqrt hY]
  nlinarith
theorem axis_length {x Y : ℝ} (hY : 0 ≤ Y)
    (hx : x ≤ 4 * Y ^ (999 / 1000 : ℝ)) :
    Real.sqrt x ≤ 2 * Y ^ (999 / 2000 : ℝ) := by
  have hp : Y ^ (999 / 1000 : ℝ) = (Y ^ (999 / 2000 : ℝ)) ^ 2 := by
    rw [show (999 / 1000 : ℝ) = (999 / 2000 : ℝ) * 2 by norm_num,
      Real.rpow_mul hY, Real.rpow_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    x ≤ 4 * Y ^ (999 / 1000 : ℝ) := hx
    _ = (2 * Y ^ (999 / 2000 : ℝ)) ^ 2 := by rw [hp]; ring
theorem tail_bound (a : ℕ → ℂ) (b : ℕ → ℂ) (M N R Q : ℕ)
    {Y : ℝ} (hY : 0 < Y) (hQ : 1 ≤ Q) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hMN : (M : ℝ) * N ≤ 8 * Y)
    (hM : (M : ℝ) ≤ 4 * Y ^ (999 / 1000 : ℝ))
    (hN : (N : ℝ) ≤ 4 * Y ^ (999 / 1000 : ℝ)) :
    tailMajorant a b M N R Q ≤
      648 * Y / (R : ℝ) + 432 * Y ^ (1999 / 2000 : ℝ) * (2 + Real.log Q) +
        216 * Q * Real.sqrt Y := by
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hprod := axis_product hY.le hMN
  have hsum : Real.sqrt M + Real.sqrt N ≤ 4 * Y ^ (999 / 2000 : ℝ) := by
    linarith [axis_length hY.le hM, axis_length hY.le hN]
  have henergy : energyScale a b M N ≤ 108 * Real.sqrt Y := by
    apply (energy_le a b M N ha hb).trans
    nlinarith
  have hpower : Real.sqrt Y * Y ^ (999 / 2000 : ℝ) = Y ^ (1999 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY]
    norm_num
  unfold tailMajorant
  calc
    _ ≤ (108 * Real.sqrt Y) *
        (6 * Real.sqrt Y / (R : ℝ) +
          4 * Y ^ (999 / 2000 : ℝ) * (2 + Real.log Q) + 2 * Q) := by
      apply mul_le_mul henergy _ (by positivity) (by positivity)
      apply add_le_add _ le_rfl
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
        nlinarith
      · exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 648 * (Real.sqrt Y * Real.sqrt Y) / (R : ℝ) +
        432 * (Real.sqrt Y * Y ^ (999 / 2000 : ℝ)) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y := by ring
    _ = _ := by rw [Real.mul_self_sqrt hY.le, hpower]
theorem lengths {Y c : ℝ} {M : ℕ}
    (hY : 1 ≤ Y) (hc0 : (1 / 1000 : ℝ) ≤ c) (hc1 : c ≤ (999 / 1000 : ℝ))
    (hM : (M : ℝ) ≤ 4 * Y ^ (1 - c)) :
    (M : ℝ) * (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 8 * Y ∧
      (M : ℝ) ≤ 4 * Y ^ (999 / 1000 : ℝ) ∧
      (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 4 * Y ^ (999 / 1000 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have hN : (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 2 * Y ^ c := Nat.floor_le (by positivity)
  have hp : Y ^ (1 - c) * Y ^ c = Y := by
    rw [← Real.rpow_add hYpos]
    simp
  have hMc : Y ^ (1 - c) ≤ Y ^ (999 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hNc : Y ^ c ≤ Y ^ (999 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY hc1
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (4 * Y ^ (1 - c)) * (2 * Y ^ c) :=
        mul_le_mul hM hN (by positivity) (by positivity)
      _ = 8 * Y := by nlinarith [hp]
  · linarith
  · have hn0 : 0 ≤ Y ^ (999 / 1000 : ℝ) := by positivity
    linarith
end
section
theorem eventually_pay {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1 / 2 : ℝ)) :
    ∀ᶠ Y : ℝ in atTop,
      1 < Y ∧ 2 ≤ Real.log Y ∧
      (Real.log Y) ^ (A + 4) ≤ Y ^ ((1 / 2 : ℝ) - eps) ∧
      (Real.log Y) ^ (2 * A + 6) ≤ Y ^ (1 / 1000 : ℝ) ∧
      (Real.log Y) ^ (A + 3) ≤ Y ^ (1 / 2000 : ℝ) ∧
      (Real.log Y) ^ (A + 2) ≤ Y ^ eps := by
  have h1 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (A + 4) (show (0 : ℝ) < 1 / 2 - eps by linarith)
  have h2 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (2 * A + 6) (show (0 : ℝ) < 1 / 1000 by norm_num)
  have h3 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (A + 3) (show (0 : ℝ) < 1 / 2000 by norm_num)
  have h4 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow (A + 2) heps
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (Real.exp 2)] with
    Y hY1 hY2 hY3 hY4 hYexp
  have hexp : 1 < Real.exp (2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hY : 1 < Y := hexp.trans_le hYexp
  refine ⟨hY, ?_, hY1, hY2, hY3, hY4⟩
  have h := Real.log_le_log (Real.exp_pos (2 : ℝ)) hYexp
  simpa using h
theorem scalar_pay {Y c A C eps : ℝ} {M Q R : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (heps : 0 < eps)
    (hY : 1 < Y) (hL2 : 2 ≤ Real.log Y)
    (hc : (1 / 1000 : ℝ) ≤ c)
    (hM : (M : ℝ) ≤ 4 * Y ^ (1 - c)) (hQpos : 1 ≤ Q) (hRpos : 1 ≤ R)
    (hQ : (Q : ℝ) ≤ Y ^ ((1 / 2 : ℝ) - eps))
    (hRlo : (Real.log Y) ^ (A + 4) / 2 ≤ (R : ℝ))
    (hRhi : (R : ℝ) ≤ (Real.log Y) ^ (A + 4))
    (hpay2 : (Real.log Y) ^ (2 * A + 6) ≤ Y ^ (1 / 1000 : ℝ))
    (hpay3 : (Real.log Y) ^ (A + 3) ≤ Y ^ (1 / 2000 : ℝ))
    (hpay4 : (Real.log Y) ^ (A + 2) ≤ Y ^ eps) :
    (1 + Real.log Q) ^ 2 *
      ((R : ℝ) * ((M : ℝ) * (C * Y ^ c / (Real.log Y) ^ (2 * A + 8) + 1)) +
        (648 * Y / (R : ℝ) + 432 * Y ^ (1999 / 2000 : ℝ) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y)) ≤
      (16 * C + 11248) * Y / (Real.log Y) ^ A := by
  let L : ℝ := Real.log Y
  let T : ℝ := Y / L ^ A
  have hY0 : 0 < Y := by linarith
  have hLone : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRpos
  have hLB : 0 < L ^ (A + 4) := by positivity
  have hLD : 0 < L ^ (2 * A + 8) := by positivity
  have hlogQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQpos)
  have hQY : (Q : ℝ) ≤ Y := by
    apply hQ.trans
    simpa using (Real.rpow_le_rpow_of_exponent_le hY.le
      (show (1 / 2 : ℝ) - eps ≤ 1 by linarith))
  have hlogQ : Real.log (Q : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQY
  have houter : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc
      _ ≤ (2 * L) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hlog2 : 2 + Real.log (Q : ℝ) ≤ 3 * L := by linarith
  have hmprod : (M : ℝ) * Y ^ c ≤ 4 * Y := by
    calc
      _ ≤ (4 * Y ^ (1 - c)) * Y ^ c := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 4 * Y := by rw [mul_assoc, ← Real.rpow_add hY0]; simp
  have hm61 : (M : ℝ) ≤ 4 * Y ^ (999 / 1000 : ℝ) := by
    apply hM.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)) (by norm_num)
  have hp2 : Y ^ (999 / 1000 : ℝ) * L ^ (A + 6) ≤ T := by
    have h := power_log_payment (A := A) (p := A + 6) (delta := 1 / 1000)
      hY0 hLpos (by convert hpay2 using 1 <;> dsimp [L] <;> congr 1 <;> ring)
    simpa only [show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num] using h
  have hp3 : Y ^ (1999 / 2000 : ℝ) * L ^ 3 ≤ T := by
    have h := power_log_payment (A := A) (p := 3) (delta := 1 / 2000)
      hY0 hLpos hpay3
    simpa only [show (1 : ℝ) - 1 / 2000 = 1999 / 2000 by norm_num, Real.rpow_ofNat] using h
  have hp4 : Y ^ (1 - eps) * L ^ 2 ≤ T := by
    have h := power_log_payment (A := A) (p := 2) (delta := eps) hY0 hLpos hpay4
    simpa only [Real.rpow_two] using h
  have hsmall1 : L ^ 2 * (R : ℝ) * ((M : ℝ) * C * Y ^ c / L ^ (2 * A + 8)) ≤
      4 * C * T := by
    calc
      _ = (C / L ^ (2 * A + 8)) * (L ^ 2 * (R : ℝ)) * ((M : ℝ) * Y ^ c) := by ring
      _ ≤ (C / L ^ (2 * A + 8)) * (L ^ 2 * L ^ (A + 4)) * (4 * Y) := by gcongr
      _ = 4 * C * Y * (L ^ (A + 6) / L ^ (2 * A + 8)) := by
        rw [square_mul_rpow hLpos]
        rw [show A + 4 + 2 = A + 6 by ring]
        ring
      _ ≤ 4 * C * Y * (1 / L ^ A) :=
        mul_le_mul_of_nonneg_left (rpow_div_le_inv hLone (by linarith)) (by positivity)
      _ = 4 * C * T := by dsimp [T]; ring
  have hsmall2 : L ^ 2 * (R : ℝ) * (M : ℝ) ≤ 4 * T := by
    calc
      _ ≤ (L ^ 2 * L ^ (A + 4)) * (4 * Y ^ (999 / 1000 : ℝ)) := by gcongr
      _ = 4 * (Y ^ (999 / 1000 : ℝ) * L ^ (A + 6)) := by
        rw [square_mul_rpow hLpos]
        rw [show A + 4 + 2 = A + 6 by ring]
        ring
      _ ≤ 4 * T := mul_le_mul_of_nonneg_left hp2 (by norm_num)
  have hinv : 1 / (R : ℝ) ≤ 2 / L ^ (A + 4) := by
    apply (div_le_div_iff₀ hR0 hLB).mpr
    dsimp [L] at *
    linarith
  have htail1 : L ^ 2 * (648 * Y / (R : ℝ)) ≤ 1296 * T := by
    calc
      _ = (648 * Y * L ^ 2) * (1 / (R : ℝ)) := by ring
      _ ≤ (648 * Y * L ^ 2) * (2 / L ^ (A + 4)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 1296 * Y * (L ^ (2 : ℝ) / L ^ (A + 4)) := by rw [Real.rpow_two]; ring
      _ ≤ 1296 * Y * (1 / L ^ A) :=
        mul_le_mul_of_nonneg_left (rpow_div_le_inv hLone (by linarith)) (by positivity)
      _ = 1296 * T := by dsimp [T]; ring
  have htail2 : L ^ 2 * (432 * Y ^ (1999 / 2000 : ℝ) * (2 + Real.log Q)) ≤ 1296 * T := by
    calc
      _ ≤ L ^ 2 * (432 * Y ^ (1999 / 2000 : ℝ) * (3 * L)) := by gcongr
      _ = 1296 * (Y ^ (1999 / 2000 : ℝ) * L ^ 3) := by ring
      _ ≤ 1296 * T := mul_le_mul_of_nonneg_left hp3 (by norm_num)
  have hQsqrt : (Q : ℝ) * Real.sqrt Y ≤ Y ^ (1 - eps) := by
    calc
      _ ≤ Y ^ ((1 / 2 : ℝ) - eps) * Real.sqrt Y :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = Y ^ (1 - eps) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        congr 1
        ring
  have htail3 : L ^ 2 * (216 * Q * Real.sqrt Y) ≤ 216 * T := by
    calc
      _ = 216 * L ^ 2 * ((Q : ℝ) * Real.sqrt Y) := by ring
      _ ≤ 216 * L ^ 2 * Y ^ (1 - eps) :=
        mul_le_mul_of_nonneg_left hQsqrt (by positivity)
      _ = 216 * (Y ^ (1 - eps) * L ^ 2) := by ring
      _ ≤ 216 * T := mul_le_mul_of_nonneg_left hp4 (by norm_num)
  calc
    _ ≤ (4 * L ^ 2) *
      ((R : ℝ) * ((M : ℝ) * (C * Y ^ c / L ^ (2 * A + 8) + 1)) +
        (648 * Y / (R : ℝ) + 432 * Y ^ (1999 / 2000 : ℝ) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y)) := by
      exact mul_le_mul_of_nonneg_right houter (by positivity)
    _ = 4 * (L ^ 2 * (R : ℝ) * ((M : ℝ) * C * Y ^ c / L ^ (2 * A + 8)) +
        L ^ 2 * (R : ℝ) * (M : ℝ) + L ^ 2 * (648 * Y / (R : ℝ)) +
        L ^ 2 * (432 * Y ^ (1999 / 2000 : ℝ) * (2 + Real.log Q)) +
        L ^ 2 * (216 * Q * Real.sqrt Y)) := by ring
    _ ≤ 4 * (4 * C * T + 4 * T + 1296 * T + 1296 * T + 216 * T) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add hsmall1 hsmall2) htail1) htail2) htail3)
        (by norm_num)
    _ = (16 * C + 11248) * T := by ring
    _ = _ := by dsimp [T, L]; ring
end
section
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
section
theorem mean_bound (hEst : H1OuterFacts) (A : ℕ) {eps : ℝ} (heps : 0 < eps) (heps' : eps < (1:ℝ)/2) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool),
      (∀ U ∈ b, ∃ lo hi : ℕ, U = Ioc lo hi) → labels.length = 2*(j.val+1) →
    ∀ W : ℝ, 1 ≤ W → ∀ M : ℕ, (M:ℝ) ≤ 4*x^(1-ν) →
    ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) →
    let β := hardHBBoxAxis (array x j b) labels false
    let g := coef (fullLevelShortSupport x ν) β W
    (∀ n, ‖g n‖ ≤ 1) →
    nonprincipalMean a g M ⌊2*x^ν⌋₊ ⌊x^(1/2-eps)⌋₊ ≤ C*x/(log x)^A := by
  obtain ⟨C,hC,hSW⟩ := (mask_uniform (hEst := hEst)) (2*A+8) (A+4)
  refine ⟨16*C+11248,by positivity,?_⟩
  filter_upwards [hSW,eventually_pay (Nat.cast_nonneg A) heps heps'] with x hSW hpay
  obtain ⟨hx,hl,hpay₁,hpay₂,hpay₃,hpay₄⟩ := hpay
  intro ν hν hν' j b labels hb hlab W hW M hM a ha β g hg
  let R := ⌊(log x)^((A:ℝ)+4)⌋₊
  let Q := ⌊x^(1/2-eps)⌋₊
  let N := ⌊2*x^ν⌋₊
  obtain ⟨hRpos,hRlo,hRhi⟩ := log_floor_cutoff hl (Nat.cast_nonneg A)
  have hRQ : R ≤ Q := Nat.floor_mono hpay₁
  have hQpos : 1 ≤ Q := hRpos.trans hRQ
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hQpow : (Q:ℝ) ≤ x^(1/2-eps) := Nat.floor_le (by positivity)
  have hQx : (Q:ℝ) ≤ x := hQpow.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (by linarith only [heps] : (1:ℝ)/2-eps ≤ 1))
  have hbound : nonprincipalMean a g M N Q ≤ (1+log Q)^2*
      ((R:ℝ)*((M:ℝ)*1*(C*x^ν/(log x)^(2*(A:ℝ)+8)+1))+tailMajorant a g M N R Q) := by
    refine nonprincipalMean_bound a g M N Q R hRpos hRQ zero_le_one (by positivity) ha ?_
    intro d hd q hq χ hχ
    have hdx := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hQx
    have hqB : (q:ℝ) ≤ (log x)^(A+4) := by
      rw [← rpow_natCast,Nat.cast_add,Nat.cast_ofNat]
      exact (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hRhi
    have h₁ := hSW ν hν hν' j b labels hb hlab W hW d q (mem_Icc.mp hd).1 hdx
      (mem_Icc.mp hq).1 hqB χ (mem_erase.mp hχ).1
    rw [← rpow_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h₁
    exact h₁.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨hMN,hm,hn⟩ := lengths hx.le hν (by linarith only [hν']) hM
  have ht := tail_bound a g M N R Q hx₀ hQpos ha hg hMN hm hn
  rw [mul_one] at hbound
  rw [← rpow_natCast (log x) A]
  exact hbound.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (sq_nonneg _)).trans
    (scalar_pay (Nat.cast_nonneg A) hC.le heps hx hl hν hM hQpos hRpos hQpow hRlo hRhi
      hpay₂ hpay₃ hpay₄))
end
end
end H1Tail.TypeIII.LowBV
end
end
/- H2ClassicalConvolutionBV -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
namespace TwinH2.CharacterBilinear
theorem sum_value_defects_le_mean (a b : ℕ → ℂ) (M N Q : ℕ)
    (r : ∀ q : ℕ, (ZMod q)ˣ) :
    (∑ q ∈ Icc 1 Q, ‖valueConvolutionDefect a b M N q (r q)‖) ≤
      nonprincipalMean a b M N Q := by
  unfold nonprincipalMean
  apply sum_le_sum
  intro q hq
  have hq0 : q ≠ 0 := by have h := (mem_Icc.mp hq).1; omega
  letI : NeZero q := ⟨hq0⟩
  have hh := norm_value_defect_le_nonprincipal a b M N q (r q)
  rw [h1EraseEq (fun a b : DirichletCharacter ℂ q => FunLike.toDecidableEq a b)
    (fun a b => Classical.propDecidable (a=b))] at hh
  exact hh
end TwinH2.CharacterBilinear
end
end
/- H1BoxWeighted -/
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
def negUnit (q : ℕ) : (ZMod q)ˣ :=
  if h : Odd q then (by
    letI : NeZero q := ⟨h.pos.ne'⟩
    exact (FreePair.odd_unit h).unit) else 1
theorem negUnit_eq {q : ℕ} (ho : Odd q) : (negUnit q : ZMod q) = -(2:ZMod q) := by
  letI : NeZero q := ⟨ho.pos.ne'⟩
  rw [negUnit,dif_pos ho]
  exact (FreePair.odd_unit ho).unit_spec
theorem defect_sum (a b : ℕ → ℂ) (M N q : ℕ) :
    valueConvolutionDefect a b M N q (-2) =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, a m*b n*(hardHBPrimeDiscrepancy q (m*n) : ℂ) := by
  simp only [valueConvolutionDefect,residueCount,coprimeCount,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [hardHBPrimeDiscrepancy_eq_negTwo]
  simp only [eq_comm (a := (-(2:ZMod q))),Complex.ofReal_sub,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_inv,Complex.ofReal_natCast]
  split_ifs <;> ring
theorem coef_defect {M N : ℕ} {S U : Finset ℕ} (hs : S ⊆ Icc 1 M) (hu : U ⊆ Icc 1 N)
    (f g : ℕ → ℝ) {W : ℝ} (hW : 0 < W) (q : ℕ) :
    (bilinearDiscrepancy S U f g (-2) q : ℂ) =
      (W:ℂ)^2*valueConvolutionDefect (coef S f W) (coef U g W) M N q (-2) := by
  rw [← product_discrepancy,defect_sum]
  let F (m n : ℕ) := coef S f W m * coef U g W n * (hardHBPrimeDiscrepancy q (m*n) : ℂ)
  have he : (∑ m ∈ S, ∑ n ∈ U, F m n) = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N, F m n := by
    trans ∑ m ∈ S, ∑ n ∈ Icc 1 N, F m n
    · refine sum_congr rfl fun m _ => sum_subset hu fun n _ hn => ?_
      simp only [F,coef,if_neg hn,mul_zero,zero_mul]
    exact sum_subset hs fun m _ hm => sum_eq_zero fun n _ =>
      by simp only [F,coef,if_neg hm,zero_mul]
  rw [← he]
  simp only [mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  refine sum_congr rfl fun m hm => sum_congr rfl fun n hn => ?_
  simp only [F,coef,if_pos hm,if_pos hn]
  have hW' : (W:ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  field_simp
theorem sum_abs_le_mean {M N : ℕ} {S U : Finset ℕ} (hs : S ⊆ Icc 1 M) (hu : U ⊆ Icc 1 N)
    (f g : ℕ → ℝ) {W : ℝ} (hW : 0 < W) (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, |discrepancy S U f g q|) ≤
      W^2*nonprincipalMean (coef S f W) (coef U g W) M N Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_value_defects_le_mean _ _ M N Q negUnit) (sq_nonneg W))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [discrepancy]
  split_ifs with ho
  · have ho' : Odd q := Nat.coprime_two_left.mp ho
    rw [negUnit_eq ho',← Real.norm_eq_abs,← Complex.norm_real,coef_defect hs hu f g hW,
      norm_mul,norm_pow,Complex.norm_of_nonneg hW.le]
  rw [abs_zero]
  positivity
end
section
def BoxesAbs (x L ν K : ℝ) : Prop :=
  ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool) (T : Finset ℕ),
    (∀ U ∈ b, ∃ lo hi : ℕ, U = Ioc lo hi) → labels.length = 2*(j.val+1) →
    (∀ m ∈ T, x^(1-ν) ≤ (m:ℝ) ∧ (m:ℝ) ≤ 2*x^(1-ν) ∧
      m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) →
    let α := hardHBBoxAxis (array x j b) labels true
    let β := hardHBBoxAxis (array x j b) labels false
    (∑ d ∈ Icc 1 ⌊x^L⌋₊, |discrepancy T (fullLevelShortSupport x ν) α β d|) ≤ K
theorem hb_size {x : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool) (side : Bool)
    {m : ℕ} (hm : 0 < m) (hmx : (m:ℝ) ≤ 2*x)
    (hp : m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) :
    |hardHBBoxAxis (array x j b) labels side m| ≤ 3^12*(log x)^36 := by
  rw [← Real.norm_eq_abs]
  exact (hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ j b labels side hm hmx hp).trans
    (fullLevelHBWeight_le_logPower (by linarith only [hx]) hl.le)
section
theorem boxes_abs (hEst : H1OuterFacts) (A : ℕ) {eps : ℝ} (heps : 0 < eps) (heps' : eps < (1:ℝ)/2) :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/2 →
      BoxesAbs x (1/2-eps) ν (C*x/(log x)^A) := by
  obtain ⟨C,hC,hb⟩ := (mean_bound (hEst := hEst)) (A+72) heps heps'
  refine ⟨3^24*C,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x hb hx hl
  intro ν hν hν' j b labels T hbox hlen hT α β
  let M := ⌊2*x^(1-ν)⌋₊
  let N := ⌊2*x^ν⌋₊
  let U := fullLevelShortSupport x ν
  let W := 3^12*(log x)^36
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hl₀ := log_pos hx₁
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl.le)
  have hW₀ := zero_lt_one.trans_le hW
  have hxv : x^ν ≤ x := by simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le hx₁.le (by linarith only [hν'] : ν ≤ 1)
  have hxm : x^(1-ν) ≤ x := by simpa only [rpow_one] using
    rpow_le_rpow_of_exponent_le hx₁.le (by linarith only [hν] : 1-ν ≤ 1)
  have hT' : T ⊆ Icc 1 M := by
    intro m hm
    obtain ⟨hm₀,hm',_⟩ := hT _ hm
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hm₀),Nat.le_floor hm'⟩
  have hU : U ⊆ Icc 1 N := filter_subset _ _
  have hα (m : ℕ) (hm : m ∈ T) : |α m| ≤ W :=
    hb_size hx hl j b labels true (mem_Icc.mp (hT' hm)).1
      ((hT _ hm).2.1.trans (mul_le_mul_of_nonneg_left hxm (by norm_num))) (hT _ hm).2.2
  have hβ (n : ℕ) (hn : n ∈ U) : |β n| ≤ W := by
    obtain ⟨hn',_,h₁,h₂⟩ := mem_filter.mp hn
    exact hb_size hx hl j b labels false (mem_Icc.mp hn').1
      (h₁.trans (mul_le_mul_of_nonneg_left hxv (by norm_num))) h₂
  have hM : (M:ℝ) ≤ 4*x^(1-ν) := (Nat.floor_le (by positivity : 0 ≤ 2*x^(1-ν))).trans
    (by gcongr; norm_num)
  have hmean := hb ν hν hν' j b labels hbox hlen W hW M hM (coef T α W)
    (coef_bound T α hW₀ hα) (coef_bound U β hW₀ hβ)
  refine (sum_abs_le_mean hT' hU α β hW₀ _).trans
    ((mul_le_mul_of_nonneg_left hmean (sq_nonneg W)).trans_eq ?_)
  unfold W
  rw [pow_add]
  field_simp
end
end
end H1Tail.TypeIII.LowBV
end
end

open Filter Finset Real H1LowTail H1Tail.TypeIII H1Tail.TypeIII.LowBV
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H3_R1.H1 := by
  intro h
  let hEst : H1OuterFacts := ⟨h⟩
  dsimp only
  intro k
  obtain ⟨C,hC,hc⟩ := (boxes_abs (hEst := hEst)) (k+1) (eps:=1/2000000000) (by norm_num) (by norm_num)
  obtain ⟨D,hD,hd⟩ := eventually_wide_squarefree (k+1)
  refine ⟨D+C,by positivity,?_⟩
  filter_upwards [hc,hd,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x hc hd hx hl
  intro ν hv hv' j b l T hb hlen hT
  let N:=fullLevelShortSupport x ν
  let S:=N.filter Squarefree
  let α:=hardHBBoxAxis (array x j b) l true
  let β:=hardHBBoxAxis (array x j b) l false
  let e:ℝ:=1/2000000000
  let V:=(Icc 1 ⌊x^(ν-e)⌋₊).filter (fun q=>(2:ℕ).Coprime q)
  let U:Finset ℕ:={1}
  let one:ℕ→ℝ:=fun _ => 1
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hpre (r : ℝ) (hr : r ≤ 1) : x^r ≤ x :=
    (rpow_le_rpow_of_exponent_le hx₁ hr).trans_eq (rpow_one x)
  have hm (m : ℕ) (h : m ∈ T) : 0 < m ∧ (m:ℝ) ≤ 2*x^(1-ν) :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hT m h).1),(hT m h).2.1⟩
  have ha (m : ℕ) (h : m ∈ T) : |α m| ≤ fullLevelHBWeight x := by
    simpa only [α,array,fullLevelHBWeight,Real.norm_eq_abs] using hardHBBoxAxis_norm_le hx hl
      ⌊(2*x)^(1/6 : ℝ)⌋₊ j b l true (hm m h).1
      ((hm m h).2.trans (mul_le_mul_of_nonneg_left (hpre _ (by linarith only [hv])) zero_le_two))
      (hT m h).2.2
  have hn (n : ℕ) (h : n ∈ N) : |β n| ≤ fullLevelHBWeight x := by
    obtain ⟨h₁,_,h₂,h₃⟩ := mem_filter.mp h
    simpa only [β,array,fullLevelHBWeight,Real.norm_eq_abs] using hardHBBoxAxis_norm_le hx hl
      ⌊(2*x)^(1/6 : ℝ)⌋₊ j b l false (mem_Icc.mp h₁).1
      (h₂.trans (mul_le_mul_of_nonneg_left (hpre ν (by linarith only [hv'])) zero_le_two)) h₃
  refine ⟨ha,hn,?_⟩
  intro f hf
  have hV : V ⊆ Icc 1 ⌊x^(1/2-e)⌋₊ := by
    intro q hq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨h₁,h₂.trans (Nat.floor_mono
      (rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hv'])))⟩
  have hmod (q : ℕ) (hq : q ∈ V) (i : ℕ) (hi : i ∈ U) :
      0 < q*i ∧ ((q*i:ℕ):ℝ) ≤ 8*x := by
    have hi' : i=1 := mem_singleton.mp hi
    rw [hi',mul_one]
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hV hq)
    refine ⟨h₁,(Nat.cast_le.mpr h₂).trans ((Nat.floor_le (by positivity)).trans ?_)⟩
    exact (hpre _ (by unfold e; norm_num)).trans (by linarith only [hx])
  have hbasic := hc ν (by linarith only [hv]) hv' j b l T hb hlen hT
  have hfull : |blockSum V U T N f one α β| ≤ C*x/(log x)^(k+1) := by
    simp only [blockSum,U,sum_singleton,one,mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ hbasic
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => abs_nonneg _))
    refine sum_le_sum fun q hq => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf q)
  have hsq := hd ν V U T f one α β (by linarith only [hv]) hmod hm
    (fun q _ => hf q) (fun i _ => by simp [one]) ha hn
  have he : (∑ q∈V, f q*bilinearDiscrepancy T S α β (-2) q) =
      blockSum V U T S f one α β := by
    simp only [blockSum,U,sum_singleton,one,mul_one]
    refine sum_congr rfl fun q hq => ?_
    have ho : Int.gcd (-2) q = 1 := (mem_filter.mp hq).2
    rw [discrepancy,if_pos ho]
  change |∑ q∈V, f q*bilinearDiscrepancy T S α β (-2) q| ≤ _
  rw [he]
  have htri : ∀ a b : ℝ, |b| ≤ |a-b|+|a| := by
    intro a b
    rw [abs_sub_comm]
    exact (show |b| = |b-a+a| by rw [sub_add_cancel]).trans_le (abs_add_le _ _)
  exact (htri _ _).trans ((add_le_add hsq hfull).trans_eq (by ring))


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
