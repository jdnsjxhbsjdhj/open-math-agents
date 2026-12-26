import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1
import Mathlib
/-!
Small-conductor estimates for the signed ordered axes from prime distribution.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Finset Real
open scoped Classical
structure H1TriplePrime : Prop where
  bv : ∀ t<(1/2:ℝ),∀ A≥(1:ℝ),∃ c>(0:ℝ),∀ x≥(3:ℝ),
     (∑ q∈Icc 1 ⌊x^t⌋₊,⨆ a:(ZMod q)ˣ,
       |({p:ℕ|p.Prime∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(Nat.primeCounting ⌊x⌋₊:ℝ)/q.totient|)≤c*x/(log x)^A
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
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
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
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
/- BombieriVinogradov.Definitions.CharacterSums -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
def intervalCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi (n : ZMod q)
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
/- Solution -/
section
namespace BombieriVinogradov
section
theorem bombieriVinogradov (hEst : H1TriplePrime) : _root_.BombieriVinogradov :=
  hEst.bv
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
theorem prime_residue_endpoint (hEst : H1TriplePrime) {A : ℝ} (hA : 1 ≤ A) :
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
theorem centered_prime_endpoint_all_moduli (hEst : H1TriplePrime) {A : ℝ} (hA : 1 ≤ A) :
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
theorem centered_prime_interval_all_moduli (hEst : H1TriplePrime) {A : ℝ} (hA : 1 ≤ A) :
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
theorem prime_interval_siegelWalfisz (hEst : H1TriplePrime) {A : ℝ} (hA : 1 ≤ A) :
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
theorem prime_interval_siegelWalfisz_any_power (hEst : H1TriplePrime) (A : ℝ) :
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
theorem prime_interval_siegelWalfisz_complex (hEst : H1TriplePrime) (A : ℝ) :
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
theorem prime_character_siegelWalfisz_auxiliary (hEst : H1TriplePrime) (A B : ℝ) :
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
theorem prime_character_siegelWalfisz (hEst : H1TriplePrime) (A B : ℝ) :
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
theorem dilatedPrimeSlice_character_siegelWalfisz (hEst : H1TriplePrime) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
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
theorem weightedDilatedPrimeSlicesSW (hEst : H1TriplePrime) {ι : Type*} {A B : ℝ}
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
theorem heathBrownShortBox_character_siegelWalfisz (hEst : H1TriplePrime) {ι : Type*} [Fintype ι] [DecidableEq ι]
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
theorem eventually_heathBrownShortCoefficient_character_logSaving (hEst : H1TriplePrime)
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
theorem eventually_hardHBBoxAxis_squarefree_character_logSaving (hEst : H1TriplePrime) (k A B : ℕ) :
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
theorem eventually_hardHBBoxAxis_rough_squarefree_character_logSaving (hEst : H1TriplePrime)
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
theorem mask_saving (hEst : H1TriplePrime) {η : ℝ} (hη : 0 < η)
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
theorem mask_uniform (hEst : H1TriplePrime) (A B : ℕ) :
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
end
section
theorem hb_size {x : ℝ} (hx : 2 ≤ x) (hl : 1 < log x)
    (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool) (side : Bool)
    {m : ℕ} (hm : 0 < m) (hmx : (m:ℝ) ≤ 2*x)
    (hp : m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) :
    |hardHBBoxAxis (array x j b) labels side m| ≤ 3^12*(log x)^36 := by
  rw [← Real.norm_eq_abs]
  exact (hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ j b labels side hm hmx hp).trans
    (fullLevelHBWeight_le_logPower (by linarith only [hx]) hl.le)
end
section
end
section
open H1Joint.Mark.Direct
end
section
end
end H1Tail.TypeIII.LowBV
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
section
theorem short_char (hEst : H1TriplePrime) (A B : ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ ν : ℝ, 1/1000 ≤ ν → ν ≤ 1/2 →
      ∀ (j : Fin 6) (b : List (Finset ℕ)) (labels : List Bool),
      (∀ U ∈ b, ∃ lo hi : ℕ, U = Ioc lo hi) → labels.length = 2*(j.val+1) →
      ∀ (q : ℕ), 0 < q → (q:ℝ) ≤ (log x)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      let β := hardHBBoxAxis (array x j b) labels false
      ‖∑ n ∈ fullLevelShortSupport x ν, (β n:ℂ)*χ (n:ZMod q)‖ ≤ K*x^ν/(log x)^A := by
  obtain ⟨K,hK,h⟩ := (mask_uniform (hEst := hEst)) A B
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with x h hx
  intro ν hν hν' j b labels hb hlab q hq hq' χ hχ β
  have hs : fullLevelShortSupport x ν ⊆ Icc 1 ⌊2*x^ν⌋₊ := filter_subset _ _
  have h₀ := h ν hν hν' j b labels hb hlab 1 le_rfl 1 q Nat.one_pos
    (by simpa only [Nat.cast_one] using hx) hq hq' χ hχ
  have hf : (fullLevelShortSupport x ν).filter (fun n => n.Coprime 1) = fullLevelShortSupport x ν :=
    filter_eq_self.mpr fun n _ => Nat.coprime_one_right n
  simpa only [masked_sum hs,hf,Complex.ofReal_one,div_one,β] using h₀
end
end H1Tail.TypeIII.CommonShort
end
end

open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1.H1 := by
  intro h
  let hEst : H1TriplePrime := ⟨h⟩
  dsimp only
  intro B
  obtain ⟨K,hK,hchar⟩ := (H1Tail.TypeIII.CommonShort.short_char (hEst := hEst)) (2*B+1+1) B
  filter_upwards [hchar,eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop K] with x hchar hx hl hk
  intro ν hv hv' j b l T hb hlen hT
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hl₀ := zero_lt_one.trans hl
  have hpow (d : ℝ) (hd : d ≤ 1) : 2*x^d ≤ 2*x :=
    mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le hx₁ hd).trans_eq (rpow_one x)) zero_le_two
  refine ⟨?_,?_,?_⟩
  · intro m hm
    obtain ⟨hm₁,hm₂,hm₃⟩ := hT m hm
    exact H1Tail.TypeIII.LowBV.hb_size hx hl j b l true
      (Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hm₁))
      (hm₂.trans (hpow _ (by linarith only [hv]))) hm₃
  · intro n hn
    obtain ⟨hn₁,_,hn₂,hn₃⟩ := mem_filter.mp hn
    exact H1Tail.TypeIII.LowBV.hb_size hx hl j b l false
      (mem_Icc.mp hn₁).1 (hn₂.trans (hpow _ (by linarith only [hv']))) hn₃
  intro q hq hq' χ hχ
  refine (hchar ν hv hv' j b l hb hlen q hq hq' χ hχ).trans ?_
  rw [pow_succ (log x) (2*B+1)]
  calc
    _ ≤ log x*x^ν/((log x)^(2*B+1)*log x) := by gcongr
    _ = _ := by field_simp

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
