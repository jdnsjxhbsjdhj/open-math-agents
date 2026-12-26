import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1
import Mathlib
/-!
Transport the dyadic prime discrepancy to each middle mark interval.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

noncomputable section
def MiddlePrimeEstimate : Prop :=
  let t:ℝ:=4/7-1/50000
  let e:ℝ:=1/1000000
  ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,
  let V(f:ArithmeticFunction ℝ)(a:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤x^a
  ∀ w,V w t→(∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
  ∃ f g,V f (a-d)∧V g (t-a+d+1/2000000000)∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)

def MiddleFirstMark : Prop :=
  let c:ℝ:=1/2000000000
  ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1/100000000→
  ∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,
  let l:=4/7-1/50000-b
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  let S:=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q
  ∀ w:ArithmeticFunction ℝ,V w (x^l)→(∃ Q:Finset ℕ,2∉Q∧∀ n,w n≠0→n.primeFactors⊆Q)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^l→∃ f g,V f Q∧V g R∧w=f*g)→
  (∀ u:ℝ,0≤u→u≤l→∃ f g,V f (x^(u+c))∧V g (x^(l-u))∧
  (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
  |∑ q∈S,∑ n∈Icc 1 ⌊x^l⌋₊,w n*((∑ p∈P,if (p+2)%(q*n)=0 then (1:ℝ) else 0)-P.card/((q*n).totient:ℝ))|≤ε*(x/(log x)^2)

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
namespace H1HybridRanges
end H1HybridRanges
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
namespace H1Tail.Flow.PrimeBox.Two
end H1Tail.Flow.PrimeBox.Two
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse
end H1Tail.Sparse
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid
end H1Tail.WuGrid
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
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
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
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def OddSupport (f : ArithmeticFunction ℝ) : Prop :=
  ∃ P : Finset ℕ, 2 ∉ P ∧ PrimeSupported P f
end H1Tail.Flow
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
end H1Tail.Flow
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
end H1Tail.Flow.PrimeBox
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def slack : ℝ := κ/10
def gap : ℝ := 2*(slack/100)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuHighSwitch -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2 TwinH2.PrimeConditions
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
def margin : ℝ := 1/1000000
end H1Tail.Flow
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
def ChenRoughSplit (Q R Y : ℝ) (w : ArithmeticFunction ℝ) : Prop :=
  ∃ f g : ArithmeticFunction ℝ, BoundedOne f ∧ SupportedAt f Q ∧
    BoundedOne g ∧ SupportedAt g R ∧ ChenRough Y g ∧ w = f*g
end H1Tail
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
def pad : ℝ := gap/2
def Rich (x d η : ℝ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) d, ChenRoughSplit (x^(u+pad)) (x^(d-u)) (x^η) f
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1FrontPathsDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
structure Panel where
  a : ℝ
  b : ℝ
  d : ℝ
  lo : 1/10 ≤ a
  lt : a < b
  hi : b ≤ 1/3
  pos : 1/8 ≤ d
  top : d ≤ 1
  narrow : b-a ≤ margin/100
end H1Tail.Flow.Front
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
namespace Panel
def firstSum (A : Panel) (x : ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ q ∈ markedPrimeBand x A.a A.b, pairing (x^(A.d)) f
    (fun n => shellPrimeDiscrepancy x (q*n))
end Panel
end H1Tail.Flow.Front
end
end
/- H1DirectVerified -/
section
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1Head
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
open MathlibNt.SieveTheory.LiLiuPrereqWF
open TwinH2.Iwaniec
def highSum (x θ β : ℝ) (w : ArithmeticFunction ℝ) :=
  ∑ d ∈ (bfiModuli (x^θ)).filter (fun d => ⌊x^β⌋₊ < d), w d*shellPrimeDiscrepancy x d
end H1Joint.Mark.Direct
end
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1Head
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval
namespace H1Joint.Mark.Direct
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse.Cost
def cutoff : ℝ := 499999/1000000
end H1Joint.Mark.Direct
end
end
/- H1BackRebate -/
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
def θ : ℝ := 4/7 - 1/50000
def hi : ℝ := 1/3 - 1/50000
open H1HybridRanges
end H1Joint.Mark.Direct.Rebate
end
end
/- H1RoughPairFront -/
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
section
open H1Tail.Flow.PrimeBox.Two
def InnerSplits (x η : ℝ) (w : ArithmeticFunction ℝ) : Prop :=
  ∀ ν δ : ℝ, 1/3-1/1000000 ≤ ν → ν ≤ 1/2+1/1000000 → 0 ≤ δ → δ ≤ 1/1000000 →
    ChenRoughSplit (x^(ν-δ)) (x^(θ-ν+δ+pad)) (x^η) w
def Ordinary (A : Front.Panel) : Prop :=
  ∀ η > (0:ℝ), ∀ ξ > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ f : ArithmeticFunction ℝ,
    WellFactorable f (x^A.d) → OddSupport f → Rich x A.d η f →
      |A.firstSum x f| ≤ ξ*countScale x
def BackOrdinary : Prop :=
  ∀ A : Front.Panel, 2/7 ≤ A.a → A.b ≤ hi → A.d = θ-A.b → Ordinary A
theorem pack_split {x a b d η : ℝ} (hx : 1 < x) (ha : 1/4 ≤ a) (hba : 2/7 ≤ b)
    (hb : b ≤ hi) (hd : b+d = θ) {f : ArithmeticFunction ℝ} (hf : SupportedAt f (x^d))
    (hr : ∀ u : ℝ, 1/3-3/1000000-b ≤ u → u ∈ Set.Icc 0 d →
      ChenRoughSplit (x^(u+pad)) (x^(d-u)) (x^η) f) :
    let w : ArithmeticFunction ℝ := primeBox (markedPrimeBand x a b)*f
    SupportedAt w (x^θ) ∧ InnerSplits x η w := by
  intro w
  let S := markedPrimeBand x a b
  have hx₀ := zero_lt_one.trans hx
  have hB : BoundedOne (primeBox S : ArithmeticFunction ℝ) := by
    intro n
    change |(primeBox S n:ℝ)| ≤ 1
    rw [primeBox_apply]
    split_ifs <;> norm_num
  have hU := primeBox_supportedAt S (U := x^b) (fun q hq _ =>
    ((mem_markedPrimeBand hx₀.le).mp hq).2.1)
  have h₀ : pad = 1/2000000000 := by
    norm_num [pad,H1Tail.Flow.PrimeBox.Two.gap,H1Tail.Flow.PrimeBox.Two.slack,
      H1Tail.Flow.PrimeBox.κ]
  constructor
  · rw [← hd,rpow_add hx₀]
    exact supportedAt_mul hU hf (rpow_nonneg hx₀.le _)
  intro ν δ hν hν' hδ hδ'
  let u := ν-δ-b-pad
  have hp : 1/3-3/1000000-b ≤ u := by unfold u; linarith only [hν,hδ',h₀]
  have hu : u ∈ Set.Icc 0 d := by
    unfold hi at hb
    unfold θ at hd
    unfold u
    constructor <;> linarith only [hν,hν',hδ,hδ',hb,hd,h₀]
  obtain ⟨g,h,hg,hg',hh,hh',hy,he⟩ := hr u hp hu
  have hu' : u+pad ≤ a := by
    unfold u
    linarith only [hν',hδ,hba,ha]
  let P := Finset.Icc 1 ⌊x^(u+pad)⌋₊
  have hgP : PrimeSupported P g := by
    intro n hn q hq
    obtain ⟨hq',hq'',hn'⟩ := Nat.mem_primeFactors.mp hq
    exact mem_Icc.mpr ⟨hq'.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hq'').trans
      (Nat.le_floor (hg' n hn))⟩
  have hSP : Disjoint S P := by
    refine Finset.disjoint_left.mpr ?_
    intro q hq hp'
    exact ((mem_markedPrimeBand hx₀.le).mp hq).1.not_ge
      (((Nat.cast_le.mpr (mem_Icc.mp hp').2).trans (Nat.floor_le (rpow_nonneg hx₀.le _))).trans
        (rpow_le_rpow_of_exponent_le hx.le hu'))
  refine ⟨primeBox S*g,h,boundedOne_mul_of_disjoint hSP (primeBox_primeSupported S) hgP hB hg,
    ?_,hh,?_,hy,?_⟩
  · rw [show ν-δ = b+(u+pad) by unfold u; ring,rpow_add hx₀]
    exact supportedAt_mul hU hg' (rpow_nonneg hx₀.le _)
  · rw [show θ-ν+δ+pad = d-u by unfold u; linarith only [hd] ]
    exact hh'
  · unfold w
    rw [he,← mul_assoc]
end
section
open H1Tail.Flow.PrimeBox.Two
theorem ordinary_of_full (hh : MiddlePrimeEstimate) : BackOrdinary := by
  intro A hl hb hd η hη ξ hξ
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop 2,
    hh η hη ξ hξ] with x hx hx₂ h₂
  intro f hf ho hr
  obtain ⟨P₀,hP₀,hf₀⟩ := ho
  let S := markedPrimeBand x A.a A.b
  let P : Finset ℕ := P₀.filter (fun p : ℕ => (p:ℝ) ≤ x^A.d)
  have hx₀ := zero_lt_one.trans hx
  have hP : 2 ∉ P := fun h => hP₀ (mem_filter.mp h).1
  have hfP : PrimeSupported P f := by
    intro n hn p hp
    obtain ⟨_,hm,hn'⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨hf₀ n hn hp, (show (p:ℝ) ≤ (n:ℝ) from Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hm)).trans (hf.2.2.1 n hn)⟩
  have hda : A.d ≤ A.a := by unfold θ at hd; linarith only [hd,hl,A.lt]
  have hSP : Disjoint S P := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    have hpa := ((mem_markedPrimeBand hx₀.le).mp hp).1
    exact hpa.not_ge ((mem_filter.mp hp').2.trans (rpow_le_rpow_of_exponent_le hx.le hda))
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q.Coprime 2 ∧ (q:ℝ) ≤ x^A.b := by
    obtain ⟨hl',hu,hp⟩ := (mem_markedPrimeBand hx₀.le).mp hq
    have h2 : (2:ℝ) < q := (hx₂.trans (rpow_le_rpow_of_exponent_le hx.le A.lo)).trans_lt hl'
    exact ⟨hp,(Nat.coprime_primes hp Nat.prime_two).mpr
      (ne_of_gt (by exact_mod_cast h2 : (2:ℕ) < q)),hu⟩
  have hB : BoundedOne (primeBox S : ArithmeticFunction ℝ) := by
    intro n
    change |(primeBox S n:ℝ)| ≤ 1
    rw [primeBox_apply]
    split_ifs <;> norm_num
  have hmul : x^A.b*x^A.d = x^θ := by rw [← rpow_add hx₀,show A.b+A.d = θ by linarith only [hd] ]
  have he : A.firstSum x f = bfiPrimeCentered (x^θ) x (primeBox S*f) := by
    unfold Front.Panel.firstSum pairing
    rw [sum_markedPrime_box_eq_bfi (rpow_nonneg hx₀.le _) (rpow_nonneg hx₀.le _) hS hP hf.2.2.1 hfP,hmul]
  have hb' := boundedOne_mul_of_disjoint hSP (primeBox_primeSupported S) hfP hB hf.2.1
  have hr' := pack_split hx (show 1/4 ≤ A.a by linarith only [hl]) (hl.trans A.lt.le)
    hb (by linarith only [hd]) hf.2.2.1 (fun u _ hu => hr u hu)
  rw [he]
  exact h₂ _ ⟨hb',hr'.1⟩ (by
    intro a d ha ha' hd₀ hd₁
    obtain ⟨f₁,g₁,hf₁,hf₂,hg₁,hg₂,hy,hfg⟩ := hr'.2 a d ha ha' hd₀ hd₁
    have hpad : pad = 1/2000000000 := by norm_num [pad,gap,slack,PrimeBox.κ]
    rw [hpad] at hg₂
    exact ⟨f₁,g₁,⟨hf₁,hf₂⟩,⟨hg₁,hg₂⟩,hy,hfg⟩)
end
end H1Joint.Mark.Direct.Rebate
end
end

open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox
open H1Tail.Flow.PrimeBox.Two H1Transfer H1ShellCounts H1Joint.Mark.Direct.Rebate
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology

private theorem middle_first_estimate (hh : MiddlePrimeEstimate) : MiddleFirstMark := by
  dsimp only [MiddleFirstMark]
  intro a b ha hab hb hwidth η ε hη hε
  let A : Front.Panel := ⟨a,b,4/7-1/50000-b,by linarith only [ha],hab,
    by linarith only [hb],by linarith only [hb],by linarith only [ha,hab],
    by norm_num [H1Tail.Flow.margin] at hwidth ⊢; exact hwidth⟩
  have he := ordinary_of_full hh A ha (by simpa only [hi] using hb)
    (by rfl) η hη ε hε
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with x he hx
  intro w hw ho hsplit hrich
  have hl : 0 ≤ A.d := by dsimp [A]; linarith only [hb]
  have hw' : WellFactorable w (x^A.d) := by
    refine ⟨one_le_rpow hx hl,hw.1,hw.2,?_⟩
    intro Q R hQ hR hQR
    obtain ⟨f,g,hf,hg,hfg⟩ := hsplit Q R hQ hR hQR
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hfg⟩
  have hr : Rich x A.d η w := by
    intro u hu
    have hpad : pad = 1/2000000000 := by norm_num [pad,gap,slack,κ]
    obtain ⟨f,g,hf,hg,hy,hfg⟩ := hrich u hu.1 hu.2
    rw [hpad]
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hy,hfg⟩
  simpa only [Front.Panel.firstSum,pairing,markedPrimeBand,shellPrimeDiscrepancy,shellPrimes,
    countScale,A] using he w hw' ho hr

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1.H1 := middle_first_estimate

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
