import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2
import Mathlib
/-!
Turn the three-factor bound into marked prime discrepancies.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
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
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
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
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
end TwinH2
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def primeBox (B : Finset ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩
@[simp]
theorem primeBox_apply (B : Finset ℕ) (n : ℕ) :
    primeBox B n = if n ∈ B ∧ n.Prime then 1 else 0 := rfl
end MathlibNt.SieveTheory.LiLiuPrereqWF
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
def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
theorem supportedAt_mul {f g : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hg : SupportedAt g R) (hQ : 0 ≤ Q) :
    SupportedAt (f * g) (Q * R) := by
  intro n hn
  by_contra h
  apply hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz : f d.1 = 0
  · simp [hfz]
  by_cases hgz : g d.2 = 0
  · simp [hgz]
  have heq : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle : (n : ℝ) ≤ Q * R := by
    rw [← heq, Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim
theorem supportedAt_one : SupportedAt (1 : ArithmeticFunction ℝ) 1 := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn
theorem primeBox_supportedAt (B : Finset ℕ) {U : ℝ}
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) :
    SupportedAt (primeBox B : ArithmeticFunction ℝ) U := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply, h] at hn
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
private theorem argument_ne_zero {f : ArithmeticFunction ℝ} {n : ℕ} (hn : f n ≠ 0) :
    n ≠ 0 := by
  rintro rfl
  exact hn (by simp)
theorem primeSupported_mul {B C : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hg : PrimeSupported C g) :
    PrimeSupported (B ∪ C) (f * g) := by
  intro n hn
  rw [mul_apply] at hn
  obtain ⟨d, hd, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hfg
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← heq, Nat.primeFactors_mul (argument_ne_zero hfd) (argument_ne_zero hgd)]
  exact Finset.union_subset_union (hf _ hfd) (hg _ hgd)
theorem coprime_of_separated_primes {B C : Finset ℕ} (hBC : Disjoint B C)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) : m.Coprime n := by
  apply (Nat.disjoint_primeFactors hm hn).mp
  exact hBC.mono hmB hnC
theorem separated_factorization_unique {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {d e : ℕ × ℕ} (hd : f d.1 * g d.2 ≠ 0) (he : f e.1 * g e.2 ≠ 0)
    (hprod : d.1 * d.2 = e.1 * e.2) : d = e := by
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨hfe, hge⟩ := mul_ne_zero_iff.mp he
  have hde := coprime_of_separated_primes hBC
    (argument_ne_zero hfd) (argument_ne_zero hge) (hf _ hfd) (hg _ hge)
  have hed := coprime_of_separated_primes hBC
    (argument_ne_zero hfe) (argument_ne_zero hgd) (hf _ hfe) (hg _ hgd)
  have hfirst : d.1 = e.1 := by
    apply Nat.dvd_antisymm
    · apply hde.dvd_of_dvd_mul_right
      rw [← hprod]
      exact dvd_mul_right _ _
    · apply hed.dvd_of_dvd_mul_right
      rw [hprod]
      exact dvd_mul_right _ _
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (argument_ne_zero hfd))
  simpa only [hfirst] using hprod
theorem boundedOne_mul_of_disjoint {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    (hfb : BoundedOne f) (hgb : BoundedOne g) : BoundedOne (f * g) := by
  intro n
  by_cases hz : (f * g) n = 0
  · simp [hz]
  have hsum : (∑ d ∈ n.divisorsAntidiagonal, f d.1 * g d.2) ≠ 0 := hz
  obtain ⟨d, hd, hfd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [mul_apply, Finset.sum_eq_single_of_mem d hd, abs_mul]
  · exact mul_le_one₀ (hfb _) (abs_nonneg _) (hgb _)
  · intro e he hed
    by_contra hfe
    apply hed
    apply separated_factorization_unique hBC hf hg hfe hfd
    exact (Nat.mem_divisorsAntidiagonal.mp he).1.trans
      (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
theorem primeBox_primeSupported (B : Finset ℕ) :
    PrimeSupported B (primeBox B : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · rw [h.2.primeFactors]
    exact Finset.singleton_subset_iff.mpr h.1
  · simp [primeBox_apply, h] at hn
end MathlibNt.SieveTheory.LiLiuPrereqWF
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
/- H1MarkedRemainder -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
private theorem odd_of_primeSupported {P : Finset ℕ} {w : ArithmeticFunction ℝ}
    (hP : 2 ∉ P) (hw : PrimeSupported P w) {d : ℕ} (hd : 0 < d) (hn : w d ≠ 0) :
    d.Coprime 2 := by
  refine (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hP ?_)).symm
  exact hw d hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hd.ne'⟩)
theorem sum_markedPrime_box_eq_bfi {S P : Finset ℕ} {U Q x : ℝ} {w : ArithmeticFunction ℝ}
    (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hS : ∀ q ∈ S, q.Prime ∧ q.Coprime 2 ∧ (q : ℝ) ≤ U)
    (hP : 2 ∉ P) (hs : SupportedAt w Q) (hw : PrimeSupported P w) :
    (∑ q ∈ S, ∑ d ∈ Icc 1 ⌊Q⌋₊, w d * shellPrimeDiscrepancy x (q*d)) =
      bfiPrimeCentered (U*Q) x (primeBox S*w) := by
  classical
  let T := S ×ˢ bfiModuli Q
  let m (a : ℕ × ℕ) := a.1*a.2
  have hm (a : ℕ × ℕ) (ha : a ∈ T) : m a ∈ bfiModuli (U*Q) := by
    obtain ⟨haS, haQ⟩ := mem_product.mp ha
    obtain ⟨haI, haodd⟩ := mem_filter.mp haQ
    obtain ⟨ha₁, hau⟩ := mem_Icc.mp haI
    obtain ⟨hp, hpodd, hpu⟩ := hS _ haS
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨mul_pos hp.pos ha₁, ?_⟩, hpodd.mul_left haodd⟩
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul hpu ((Nat.le_floor_iff hQ).mp hau) (Nat.cast_nonneg _) hU
  have hcoef (d : ℕ) (hd : d ∈ bfiModuli (U*Q)) :
      (primeBox S*w) d = ∑ a ∈ T.filter (fun a => m a = d), w a.2 := by
    have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [mul_apply]
    let F := T.filter (fun a => m a = d)
    have hsub : F ⊆ d.divisorsAntidiagonal :=
      fun a ha => Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ha).2, hd₀⟩
    calc
      _ = ∑ a ∈ F, primeBox S a.1 * w a.2 := by
        symm
        apply sum_subset hsub
        intro a ha han
        by_contra hne
        obtain ⟨hq, hv⟩ := mul_ne_zero_iff.mp hne
        have hqS : a.1 ∈ S := by
          by_contra h
          exact hq (by simp [primeBox_apply, h])
        obtain ⟨hmul, hd₀⟩ := Nat.mem_divisorsAntidiagonal.mp ha
        have hprod : a.1*a.2 ≠ 0 := hmul.symm ▸ hd₀
        have hvpos := Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hprod).2
        apply han
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hqS,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨hvpos, Nat.le_floor (hs _ hv)⟩,
            odd_of_primeSupported hP hw hvpos hv⟩⟩, hmul⟩
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        have hqS := (mem_product.mp (mem_filter.mp ha).1).1
        simp [primeBox_apply, hqS, (hS _ hqS).1]
  calc
    _ = ∑ q ∈ S, ∑ d ∈ bfiModuli Q, w d * shellPrimeDiscrepancy x (q*d) := by
      apply sum_congr rfl
      intro q _
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hnot
      have hz : w d = 0 := by
        by_contra hn
        exact hnot (mem_filter.mpr ⟨hd, odd_of_primeSupported hP hw (mem_Icc.mp hd).1 hn⟩)
      rw [hz, zero_mul]
    _ = ∑ a ∈ T, w a.2 * shellPrimeDiscrepancy x (m a) := by
      rw [sum_product]
    _ = _ := by
      unfold bfiPrimeCentered
      rw [← sum_fiberwise_of_maps_to hm]
      apply sum_congr rfl
      intro d hd
      rw [hcoef d hd, sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
end
end H1Transfer
end
/- H1MarkedDistribution -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
def markedPrimeBand (x a b : ℝ) : Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
theorem mem_markedPrimeBand {q : ℕ} {x a b : ℝ} (hx : 0 ≤ x) :
    q ∈ markedPrimeBand x a b ↔ x^a < (q : ℝ) ∧ (q : ℝ) ≤ x^b ∧ q.Prime := by
  rw [markedPrimeBand, mem_filter, mem_Ioc, Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _), and_assoc]
end
end H1Transfer
end
/- H1HeadMarkedPacking -/
section
open ArithmeticFunction Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open H1Transfer
namespace H1Head.BFI
noncomputable section
private def restrictPrimes (P : Finset ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n.primeFactors ⊆ P then f n else 0, by simp⟩
private theorem restrictPrimes_apply
    (P : Finset ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    restrictPrimes P f n = if n.primeFactors ⊆ P then f n else 0 := rfl
private theorem restrictPrimes_supported (P : Finset ℕ) (f : ArithmeticFunction ℝ) :
    PrimeSupported P (restrictPrimes P f) := by
  intro n hn
  by_contra h
  exact hn (if_neg h)
private theorem restrictPrimes_eq {P : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported P f) : restrictPrimes P f = f := by
  ext n
  by_cases h : n.primeFactors ⊆ P
  · exact if_pos h
  · have hz : f n = 0 := by
      by_contra hn
      exact h (hf n hn)
    exact (if_neg h).trans hz.symm
private theorem restrictPrimes_bounded (P : Finset ℕ) {f : ArithmeticFunction ℝ}
    (hf : BoundedOne f) : BoundedOne (restrictPrimes P f) := by
  intro n
  change |(if n.primeFactors ⊆ P then f n else 0)| ≤ 1
  split_ifs
  · exact hf n
  · norm_num
private theorem restrictPrimes_level (P : Finset ℕ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (restrictPrimes P f) Q := by
  intro n hn
  have h := restrictPrimes_supported P f n hn
  exact hf n (by simpa only [restrictPrimes_apply, if_pos h] using hn)
private theorem restrictPrimes_mul (P : Finset ℕ) (f g : ArithmeticFunction ℝ) :
    restrictPrimes P (f*g) = restrictPrimes P f * restrictPrimes P g := by
  ext n
  have hpair (d : ℕ × ℕ) (hd : d ∈ n.divisorsAntidiagonal) :
      n.primeFactors ⊆ P ↔ d.1.primeFactors ⊆ P ∧ d.2.primeFactors ⊆ P := by
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd₀ := mul_ne_zero_iff.mp (he.symm ▸ hn : d.1*d.2 ≠ 0)
    rw [← he, Nat.primeFactors_mul hd₀.1 hd₀.2, union_subset_iff]
  simp only [restrictPrimes_apply, mul_apply]
  by_cases hn : n.primeFactors ⊆ P
  · rw [if_pos hn]
    apply sum_congr rfl
    intro d hd
    obtain ⟨h₁,h₂⟩ := (hpair d hd).mp hn
    rw [if_pos h₁, if_pos h₂]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    intro d hd
    by_cases h₁ : d.1.primeFactors ⊆ P
    · have h₂ : ¬ d.2.primeFactors ⊆ P := fun h => hn ((hpair d hd).mpr ⟨h₁,h⟩)
      rw [if_neg h₂, mul_zero]
    · rw [if_neg h₁, zero_mul]
theorem split_primeSupported {P : Finset ℕ} {f : ArithmeticFunction ℝ}
    {D A B : ℝ} (hf : WellFactorable f D) (hP : PrimeSupported P f)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A*B = D) :
    ∃ g h : ArithmeticFunction ℝ,
      BoundedOne g ∧ SupportedAt g A ∧ PrimeSupported P g ∧
      BoundedOne h ∧ SupportedAt h B ∧ PrimeSupported P h ∧ f = g*h := by
  obtain ⟨g,h,hgb,hgs,hhb,hhs,he⟩ := hf.2.2.2 A B hA hB hAB
  refine ⟨restrictPrimes P g,restrictPrimes P h,
    restrictPrimes_bounded P hgb,restrictPrimes_level P hgs,restrictPrimes_supported P g,
    restrictPrimes_bounded P hhb,restrictPrimes_level P hhs,restrictPrimes_supported P h,?_⟩
  rw [← restrictPrimes_mul, ← he, restrictPrimes_eq hP]
theorem marked_two_block_factorization {S P : Finset ℕ}
    {mark f : ArithmeticFunction ℝ} {U D A B : ℝ}
    (hSP : Disjoint S P) (hU : 0 < U) (hUA : U ≤ A) (hB : 1 ≤ B)
    (hAB : A*B = U*D)
    (hmB : BoundedOne mark) (hmU : SupportedAt mark U) (hmP : PrimeSupported S mark)
    (hf : WellFactorable f D) (hfP : PrimeSupported P f) :
    ∃ g h : ArithmeticFunction ℝ,
      f = g*h ∧ mark*f = (mark*g)*h ∧
      BoundedOne (mark*g) ∧ SupportedAt (mark*g) A ∧
      PrimeSupported (S ∪ P) (mark*g) ∧
      BoundedOne h ∧ SupportedAt h B ∧ PrimeSupported P h := by
  have hAU : 1 ≤ A/U := (le_div_iff₀ hU).2 (by simpa using hUA)
  have hdiv : (A/U)*B = D := by
    rw [div_mul_eq_mul_div, hAB]
    field_simp
  obtain ⟨g,h,hgb,hgs,hgP,hhb,hhs,hhP,hfgh⟩ :=
    split_primeSupported hf hfP hAU hB hdiv
  have hcap : U*(A/U) = A := by field_simp
  refine ⟨g,h,hfgh,?_,boundedOne_mul_of_disjoint hSP hmP hgP hmB hgb,?_,
    primeSupported_mul hmP hgP,hhb,hhs,hhP⟩
  · rw [hfgh,mul_assoc]
  · simpa only [hcap] using supportedAt_mul hmU hgs hU.le
end
end H1Head.BFI
end
/- H1SimpleFront -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate Interval
namespace H1Joint.Mark.Direct.Rebate
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open H1Tail.Flow.Front.Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
structure Simple (b d : ℝ) : Prop where
  left : 1/9 ≤ b
  right : b ≤ 2/7
  base : 1/2 ≤ b+d
  mark : b ≤ d
  diag : 2*(b+d)-b ≤ 1-2/50000
  step : 2*(b+d)+3*b ≤ 2-2/50000
  short : 23*(b+d)+8*b ≤ 16-23/50000
  radial : 23*(b+d)+16*b ≤ 18-23/50000
structure Route (T ν δ L M R : ℝ) : Prop where
  lnn : 0 ≤ L
  mid : 1/9 ≤ M
  mhi : M ≤ 2/7
  rnn : 0 ≤ R
  outer : L+R ≤ 4/9
  left : L = ν-δ
  total : L+M+R = T
  diag : 2*(ν+R+M)-M ≤ 1-1/30000
  step : 2*(ν+R+M)+3*M ≤ 2-1/30000
  short : 23*(ν+R+M)+8*M ≤ 16-1/2500
  radial : 23*(ν+R+M)+16*M ≤ 18-1/2500
theorem Simple.bounds {b d : ℝ} (p : Simple b d) :
    1/5 < d ∧ d ≤ 4/9 ∧ b+d ≤ 8/13 := by
  refine ⟨?_,?_,?_⟩ <;> linarith only [p.base,p.left,p.right,p.diag,p.short]
theorem Simple.route {b d ν δ : ℝ} (p : Simple b d)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000000) (hν : δ ≤ ν) (hν' : ν ≤ 1/3+1/1000000) :
    ((ν-δ ≤ d) ∧ Route (b+d) ν δ (ν-δ) b (d-(ν-δ))) ∨
    ((b ≤ ν-δ) ∧ Route (b+d) ν δ (ν-δ) (b+d-(ν-δ)) 0) := by
  obtain ⟨_,hD,hT⟩ := p.bounds
  rcases le_total (ν-δ) d with hu|hu
  · left
    refine ⟨hu,?_⟩
    constructor <;> linarith only [hd,hd',hν,hν',hu,hD,p.left,p.right,
      p.diag,p.step,p.short,p.radial]
  · right
    refine ⟨p.mark.trans hu,?_⟩
    constructor <;> linarith only [hd,hd',hν,hν',hu,hT,p.base,p.right,
      p.step,p.short,p.radial]
def Three (x T ν δ : ℝ) (w : ArithmeticFunction ℝ) : Prop :=
  ∃ L M R : ℝ, ∃ f g h : ArithmeticFunction ℝ,
    w = f*g*h ∧ BoundedOne f ∧ BoundedOne g ∧ BoundedOne h ∧
    SupportedAt f (x^L) ∧ SupportedAt g (x^M) ∧ SupportedAt h (x^R) ∧
    Route T ν δ L M R
def AllThree (x T : ℝ) (w : ArithmeticFunction ℝ) : Prop :=
  ∀ ν δ : ℝ, 0 < δ → δ ≤ 1/1000000 → δ ≤ ν → ν ≤ 1/3+1/1000000 → Three x T ν δ w
theorem all_three_of_wf {x b d : ℝ} (p : Simple b d) (hx : 1 < x)
    {S P : Finset ℕ} (hSP : Disjoint S P) {m f : ArithmeticFunction ℝ}
    (hmB : BoundedOne m) (hmU : SupportedAt m (x^b)) (hmP : PrimeSupported S m)
    (hf : WellFactorable f (x^d)) (hfP : PrimeSupported P f) : AllThree x (b+d) (m*f) := by
  intro ν δ hδ hδ' hν hν'
  have hx₀ := zero_lt_one.trans hx
  rcases p.route hδ hδ' hν hν' with ⟨hu,r⟩|⟨hu,r⟩
  · have he : x^(ν-δ)*x^(d-(ν-δ)) = x^d := by
      rw [← rpow_add hx₀, show ν-δ+(d-(ν-δ)) = d by ring]
    obtain ⟨g,h,hg,hg',hh,hh',hf'⟩ := hf.2.2.2 _ _ (one_le_rpow hx.le r.lnn)
      (one_le_rpow hx.le r.rnn) he
    refine ⟨_,_,_,g,m,h,?_,hg,hmB,hh,hg',hmU,hh',r⟩
    rw [hf',← mul_assoc,mul_comm m g]
  · have he : x^(ν-δ)*x^(b+d-(ν-δ)) = x^b*x^d := by
      rw [← rpow_add hx₀,← rpow_add hx₀, show ν-δ+(b+d-(ν-δ)) = b+d by ring]
    obtain ⟨g,h,_,hw,hg,hg',_,hh,hh',_⟩ := H1Head.BFI.marked_two_block_factorization
      hSP (rpow_pos_of_pos hx₀ b) (rpow_le_rpow_of_exponent_le hx.le hu)
      (one_le_rpow hx.le (le_trans (by norm_num) r.mid)) he hmB hmU hmP hf hfP
    refine ⟨_,_,_,m*g,h,1,by rw [mul_one,hw],hg,hh,?_,hg',hh',?_,r⟩
    · intro n
      simp only [ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    · rw [rpow_zero]
      exact supportedAt_one
end H1Joint.Mark.Direct.Rebate
end
end

open Filter Finset Real ArithmeticFunction H1Transfer H1ShellCounts TwinH2
open H1Joint.Mark.Direct.Rebate
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology

namespace H1DiagonalRow

noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem ordinary_from_joint : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2.H1 := by
  intro h
  dsimp only
  intro a b d ha hab hs r hr
  obtain ⟨hleft,hright,hbase,hmark,hdiag,hstep,hshort,hrad⟩ := hs
  let shape : Simple b d := ⟨hleft,hright,hbase,hmark,hdiag,hstep,hshort,hrad⟩
  have ha₀ : 0 < a := (by norm_num : (0:ℝ)<1/10).trans_le ha
  have hblow := (tendsto_rpow_atTop ha₀).eventually_ge_atTop (2:ℝ)
  have hT := h (b+d) shape.bounds.2.2 1 zero_lt_one r hr
  filter_upwards [hT,hblow,eventually_gt_atTop (1:ℝ)] with x hdist hblow hx
  intro w hw hp hf
  let S := markedPrimeBand x a b
  let P := oddSievePrimes (x^(1/10:ℝ))
  have hx₀ := zero_lt_one.trans hx
  have hb₀ : 0 < b := ha₀.trans hab
  have hS (p : ℕ) (hpS : p ∈ S) := (mem_markedPrimeBand hx₀.le).mp hpS
  have hP : PrimeSupported P w := by
    intro n hn p hpn
    obtain ⟨hp2,hpz⟩ := hp n hn p hpn
    exact mem_oddSievePrimes.mpr ⟨Nat.prime_of_mem_primeFactors hpn,hp2,hpz⟩
  have hU := primeBox_supportedAt S (U := x^b) (fun q hq _ => (hS q hq).2.1)
  have hB : BoundedOne (primeBox S : ArithmeticFunction ℝ) := by
    intro n
    change |(primeBox S n : ℝ)| ≤ 1
    rw [primeBox_apply]
    split_ifs <;> norm_num
  have hW : WellFactorable w (x^d) := by
    refine ⟨one_le_rpow hx.le (by linarith only [shape.bounds.1]), hw.1, hw.2, ?_⟩
    intro U L hU hL hUL
    obtain ⟨f,g,hf,hg,he⟩ := hf U L hU hL hUL
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,he⟩
  have hdj : Disjoint S P := disjoint_left.mpr (fun q hq hq' => by
    have hlo := (rpow_le_rpow_of_exponent_le hx.le ha).trans_lt (hS q hq).1
    exact hlo.not_ge (mem_oddSievePrimes.mp hq').2.2.le)
  have hp2 : 2 ∉ P := fun hp => (lt_irrefl _) (mem_oddSievePrimes.mp hp).2.1
  have hqCop (q : ℕ) (hq : q ∈ S) : q.Coprime 2 := by
    have h2r : (2:ℝ) < q := hblow.trans_lt (hS q hq).1
    have h2n : 2 < q := by exact_mod_cast h2r
    exact (Nat.coprime_primes (hS q hq).2.2 Nat.prime_two).mpr (ne_of_gt h2n)
  have hmul : x^b*x^d = x^(b+d) := (rpow_add hx₀ _ _).symm
  have hmove := sum_markedPrime_box_eq_bfi (x := x) (rpow_nonneg hx₀.le b) (rpow_nonneg hx₀.le d)
    (fun q hq => ⟨(hS q hq).2.2,hqCop q hq,(hS q hq).2.1⟩) hp2 hW.2.2.1 hP
  rw [hmul] at hmove
  let v : ArithmeticFunction ℝ := primeBox S*w
  have hv : BoundedOne v := boundedOne_mul_of_disjoint hdj (primeBox_primeSupported S) hP hB hw.1
  have hthree := all_three_of_wf shape hx hdj hB hU (primeBox_primeSupported S) hW hP
  have hh := hdist v hv (Or.inr (Or.inr ⟨hbase, by
    intro ν δ hδ hδ' hν hν'
    obtain ⟨L,M,R,f,g,k,he,hfb,hgb,hkb,hfs,hgs,hks,hroute⟩ := hthree ν δ hδ hδ' hν hν'
    obtain ⟨hl,hm,hm',hr,hou,hleft,ht,hd,hst,hsh,hra⟩ := hroute
    subst L
    have hR : (b+d)-M-(ν-δ) = R := by linarith only [ht]
    refine ⟨M,hm,hm',by rwa [hR],by linarith only [hou,ht],?_,?_,?_,?_,f,g,k,⟨hfb,hfs⟩,⟨hgb,hgs⟩,?_,he⟩
    · linarith only [ht,hd]
    · linarith only [ht,hst]
    · linarith only [ht,hsh]
    · linarith only [ht,hra]
    · exact ⟨hkb,by rwa [hR]⟩⟩))
  change |bfiPrimeCentered (x^(b+d)) x v| ≤ r*(x/(log x)^2) at hh
  rw [← hmove] at hh
  simpa only [S,shellPrimeDiscrepancy,shellPrimes,markedPrimeBand] using hh

end

end H1DiagonalRow

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H2_R2.H1 := H1DiagonalRow.ordinary_from_joint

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
