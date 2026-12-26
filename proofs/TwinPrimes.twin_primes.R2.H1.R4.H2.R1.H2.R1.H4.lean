import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1
import Mathlib
/-!
Recover the complete convolution by a finite disjoint subdivision of its three coefficients.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Pascadi.Additive
end H1Head.Pascadi.Additive
namespace H1Joint.Mark.Direct.Rebate
end H1Joint.Mark.Direct.Rebate
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Spectrum
end H1Spectrum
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
namespace H1Tail.Flow.PrimeBox.Two.Double
end H1Tail.Flow.PrimeBox.Two.Double
namespace H1Tail.Flow.PrimeBox.Two.Sift
end H1Tail.Flow.PrimeBox.Two.Sift
namespace H1Tail.Sparse.Cost
end H1Tail.Sparse.Cost
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.TypeIII.Unmarked
end H1Tail.TypeIII.Unmarked
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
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
def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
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
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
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
/- H1WuDyad -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def span (x : ℝ) := range (Nat.log 2 ⌊x⌋₊ + 1)
variable {x : ℝ} {i k q r : ℕ}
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
/- H1WuMerged -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem card_span {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) :
    ((span x).card : ℝ) ≤ (3+1/log 2)*log x := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hardHBWuFirstDyadicRange_card_le hx hl)
  apply range_mono
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  have h : ⌊x⌋₊+1 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  omega
end H1Tail.Flow.PrimeBox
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
end H1Joint.Mark.Direct.Rebate
end
end
/- H1AddFlatSeparateReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
namespace Convolution
def index (z : ℕ × ℕ) := z.1*z.2
def indices (A S : Finset ℕ) := (A ×ˢ S).image index
def coeff (A S : Finset ℕ) (g w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ z ∈ (A ×ˢ S).filter (fun z => index z = i), g z.1*w z.2
variable {A S : Finset ℕ} {g w : ℕ → ℝ} {i : ℕ}
theorem mem {A S : Finset ℕ} {i : ℕ} :
    i ∈ indices A S ↔ ∃ r ∈ A, ∃ s ∈ S, r*s = i := by
  simp only [indices,mem_image,Prod.exists,mem_product,index]
  constructor
  · rintro ⟨r,s,⟨hr,hs⟩,he⟩
    exact ⟨r,hr,s,hs,he⟩
  · rintro ⟨r,hr,s,hs,he⟩
    exact ⟨r,s,⟨hr,hs⟩,he⟩
theorem bound (hg : ∀ r ∈ A, |g r| ≤ 1) (hw : ∀ s ∈ S, |w s| ≤ 1)
    (hi : 0 < i) : |coeff A S g w i| ≤ i.divisors.card := by
  let T := (A ×ˢ S).filter (fun z => index z = i)
  have hc : T.card ≤ i.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro z hz
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hz).2 ▸ dvd_mul_right _ _,hi.ne'⟩
    · rintro ⟨r,s⟩ hz ⟨t,u⟩ hv he
      change r = t at he
      subst t
      have h₁ : r*s = i := (mem_filter.mp hz).2
      have h₂ : r*u = i := (mem_filter.mp hv).2
      have hr : r ≠ 0 := by intro h; rw [h,zero_mul] at h₁; exact hi.ne h₁
      rw [mul_left_cancel₀ hr (h₁.trans h₂.symm)]
  unfold coeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ T, (1:ℝ) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hz).1
      rw [abs_mul]
      exact (mul_le_mul (hg _ hr) (hw _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Nat.cast_le.mpr hc
theorem expand (A S : Finset ℕ) (g w F : ℕ → ℝ) :
    ∑ i ∈ indices A S, coeff A S g w i*F i =
    ∑ r ∈ A, ∑ s ∈ S, g r*w s*F (r*s) := by
  let f (z : ℕ × ℕ) := g z.1*w z.2*F (index z)
  have h (z : ℕ × ℕ) (hz : z ∈ A ×ˢ S) : index z ∈ indices A S := mem_image_of_mem _ hz
  rw [← sum_product']
  change _ = ∑ z ∈ A ×ˢ S, f z
  rw [← sum_fiberwise_of_maps_to h f]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  unfold f
  rw [(mem_filter.mp hz).2]
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
variable {P V A S : Finset ℕ} {x M N Q R U : ℝ} {k : ℕ}
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
variable {P V A S : Finset ℕ} {x M N Q R U W : ℝ} {k : ℕ}
  {β g w : ℕ → ℝ}
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
structure Sized (x l m r : ℝ) (V A S : Finset ℕ) (Q : ℕ) (R U : ℝ) : Prop where
  outer : 1 ≤ Q
  factor : 0 < R
  mark : 0 < U
  qcap : (Q:ℝ) ≤ x^l
  rcap : R ≤ x^r
  ucap : U ≤ x^m
  qs : V ⊆ Icc Q (2*Q)
  odd : ∀ q ∈ V, q.Coprime 2
  rs : ∀ a ∈ A, a.Coprime 2 ∧ R ≤ a ∧ (a:ℝ) ≤ 2*R ∧ (a:ℝ) ≤ x^r
  ss : ∀ b ∈ S, b.Coprime 2 ∧ U ≤ b ∧ (b:ℝ) ≤ 3/2*U ∧ (b:ℝ) ≤ x^m
namespace Sized
variable {x T ν δ l m r R U W : ℝ} {V A S : Finset ℕ} {Q : ℕ}
theorem inner_range (h : Sized x l m r V A S Q R U) {i : ℕ} (hi : i ∈ indices A S) :
    i.Coprime 2 ∧ R*U ≤ (i:ℝ) ∧ (i:ℝ) ≤ 3*(R*U) ∧ (i:ℝ) ≤ x^r*x^m := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem.mp hi
  obtain ⟨ha₀,ha₁,ha₂,ha₃⟩ := h.rs a ha
  obtain ⟨hb₀,hb₁,hb₂,hb₃⟩ := h.ss b hb
  rw [Nat.cast_mul]
  refine ⟨Nat.coprime_mul_iff_left.mpr ⟨ha₀,hb₀⟩,mul_le_mul ha₁ hb₁ h.mark.le
    (Nat.cast_nonneg _),?_,mul_le_mul ha₃ hb₃ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha₃)⟩
  exact (mul_le_mul ha₂ hb₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha₂)).trans_eq (by ring)
theorem inner_pos (h : Sized x l m r V A S Q R U) {i : ℕ} (hi : i ∈ indices A S) : 0 < i :=
  Nat.cast_pos.mp ((mul_pos h.factor h.mark).trans_le (h.inner_range hi).2.1)
theorem reduced (h : Sized x l m r V A S Q R U) {q i : ℕ} (hq : q ∈ V) (hi : i ∈ indices A S) :
    Int.gcd (-2) (q*i) = 1 :=
  (Nat.coprime_mul_iff_left.mpr ⟨h.odd q hq,(h.inner_range hi).1⟩).symm
theorem full_cap (h : Sized x l m r V A S Q R U) (hx : 1 ≤ x) (p : Route T ν δ l m r)
    {i : ℕ} (hi : i ∈ indices A S) : (Q:ℝ)*i ≤ x^(1-ν-δ) := by
  have hx₀ := zero_lt_one.trans_le hx
  refine (mul_le_mul h.qcap (h.inner_range hi).2.2.2 (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← rpow_add hx₀,← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hx (by linarith only [p.left,p.diag,p.rnn])
end Sized
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
end
/- H1AddFlatAssemblyReturn -/
section
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
def triangle (V A S : Finset ℕ) (ρ g w F : ℕ → ℝ) : ℝ :=
  ∑ q ∈ V, ∑ a ∈ A, ∑ s ∈ S, ρ q*(g a*w s)*F (q*(a*s))
theorem signed_inner (T P A S : Finset ℕ) (α β g w : ℕ → ℝ)
    {q : ℕ} (hq : 0 < q) :
    signedError T P ((indices A S).image (q*·)) α β
      (fun d => coeff A S g w (d/q)) (-2) =
    ∑ a ∈ A, ∑ s ∈ S, g a*w s*discrepancy T P α β (q*(a*s)) := by
  rw [signedError,reducedModuli,sum_filter,sum_image (fun _ _ _ _ he => Nat.mul_left_cancel hq he)]
  refine Eq.trans ?_ (expand A S g w (fun i => discrepancy T P α β (q*i)))
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_div_cancel_left _ hq,discrepancy,mul_ite,mul_zero]
theorem signed_eq (T P V A S : Finset ℕ) (α β ρ g w : ℕ → ℝ)
    (hv : ∀ q ∈ V, 0 < q) :
    (∑ q ∈ V, ρ q*signedError T P ((indices A S).image (q*·)) α β
      (fun d => coeff A S g w (d/q)) (-2)) =
    triangle V A S ρ g w (discrepancy T P α β) := by
  refine sum_congr rfl fun q hq => ?_
  rw [signed_inner T P A S α β g w (hv q hq)]
  simp only [mul_sum,mul_assoc]
def odds (L : ℝ) := (Icc 1 ⌊L⌋₊).filter (fun d => d.Coprime 2)
theorem triangle_odd (T P : Finset ℕ) (α β ρ g w : ℕ → ℝ) (L R U : ℝ) :
    triangle (Icc 1 ⌊L⌋₊) (Icc 1 ⌊R⌋₊) (Icc 1 ⌊U⌋₊) ρ g w (discrepancy T P α β) =
    triangle (odds L) (odds R) (odds U) ρ g w (discrepancy T P α β) := by
  simp only [triangle,odds,sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q.Coprime 2
  · rw [if_pos hq]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a.Coprime 2
    · rw [if_pos ha]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : s.Coprime 2
      · rw [if_pos hs]
      have ht : Int.gcd (-2) ((q*(a*s):ℕ):ℤ) ≠ 1 := fun h =>
        hs (Nat.coprime_mul_iff_left.mp
          (Nat.coprime_mul_iff_left.mp (show (q*(a*s)).Coprime 2 from
            (show (2:ℕ).Coprime (q*(a*s)) from h).symm)).2).2
      rw [if_neg hs,discrepancy,if_neg ht,mul_zero]
    rw [if_neg ha]
    refine sum_eq_zero fun s _ => ?_
    have ht : Int.gcd (-2) ((q*(a*s):ℕ):ℤ) ≠ 1 := fun h =>
      ha ((show (2:ℕ).Coprime (q*(a*s)) from h).symm.of_dvd_left
        ((dvd_mul_right a s).trans (dvd_mul_left _ _)))
    rw [discrepancy,if_neg ht,mul_zero]
  rw [if_neg hq]
  refine sum_eq_zero fun a _ => sum_eq_zero fun s _ => ?_
  have ht : Int.gcd (-2) ((q*(a*s):ℕ):ℤ) ≠ 1 := fun h =>
    hq ((show (2:ℕ).Coprime (q*(a*s)) from h).symm.of_dvd_left (dvd_mul_right _ _))
  rw [discrepancy,if_neg ht,mul_zero]
theorem triple_sum {x T ν δ l m r : ℝ} (hx : 1 < x) (p : Route T ν δ l m r)
    {ρ g w : ArithmeticFunction ℝ} (hρ : SupportedAt ρ (x^l))
    (hg : SupportedAt g (x^r)) (hw : SupportedAt w (x^m)) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 ⌊x^T⌋₊, (ρ*w*g) d*F d =
    triangle (Icc 1 ⌊x^l⌋₊) (Icc 1 ⌊x^r⌋₊) (Icc 1 ⌊x^m⌋₊) ρ g w F := by
  have hx₀ := zero_lt_one.trans hx
  have hl := one_le_rpow hx.le p.lnn
  have hr := one_le_rpow hx.le p.rnn
  have hm := one_le_rpow hx.le (by linarith only [p.mid] : 0 ≤ m)
  have hi := supportedAt_mul hg hw (by positivity)
  have hcap : x^T = x^l*(x^r*x^m) := by
    rw [← rpow_add hx₀,← rpow_add hx₀,show l+(r+m) = T by linarith only [p.total]]
  have hs : SupportedAt (ρ*w*g) (x^T) := by
    rw [hcap,mul_assoc ρ w g,mul_comm w g]
    exact supportedAt_mul hρ hi (by positivity)
  have h₁ := sum_conv hs hl (one_le_mul_of_one_le_of_one_le hr hm) hcap.le hρ hi
    (by rw [mul_assoc ρ w g,mul_comm w g]) 1 F
  simp only [one_mul] at h₁
  rw [h₁,triangle]
  refine sum_congr rfl fun q _ => ?_
  have h₂ := sum_conv hi hr hm le_rfl hg hw rfl q F
  simpa only [mul_sum,mul_assoc] using congrArg (fun z : ℝ => ρ q*z) h₂
theorem recover {x L ν δ l m r : ℝ} (hx : 1 < x) (p : Route L ν δ l m r)
    {ρ g w : ArithmeticFunction ℝ} (hρ : SupportedAt ρ (x^l))
    (hg : SupportedAt g (x^r)) (hw : SupportedAt w (x^m))
    (T P : Finset ℕ) (α β : ℕ → ℝ) :
    ∑ d ∈ Icc 1 ⌊x^L⌋₊, (ρ*w*g) d*discrepancy T P α β d =
    triangle (odds (x^l)) (odds (x^r)) (odds (x^m)) ρ g w (discrepancy T P α β) := by
  rw [triple_sum hx p hρ hg hw,triangle_odd]
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
def bitCost : ℝ := 3+1/log 2
theorem bitCost_pos : 0 < bitCost := by
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  unfold bitCost
  positivity
structure Segment (X : ℝ) (B : Finset ℕ) (D : ℕ) : Prop where
  positive : 1 ≤ D
  cap : (D:ℝ) ≤ X
  subset : B ⊆ Icc D (2*D)
  data : ∀ n ∈ B, n.Coprime 2 ∧ (n:ℝ) ≤ X
theorem dyadic {x X K : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) (hX : X ≤ x)
    (hK : 0 ≤ K) (F : ℕ → ℝ)
    (h : ∀ (B : Finset ℕ) (D : ℕ), Segment X B D → |∑ n ∈ B, F n| ≤ K) :
    |∑ n ∈ odds X, F n| ≤ bitCost*log x*K := by
  have hs (n : ℕ) (hn : n ∈ odds X) : 0 < n ∧ (n:ℝ) ≤ X ∧ n.Coprime 2 := by
    obtain ⟨hn,ho⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    have hh : 1 ≤ ⌊X⌋₊ := hn₀.trans hn₁
    have hpos : 0 ≤ X := le_of_not_gt fun h => by rw [Nat.floor_of_nonpos h.le] at hh; omega
    exact ⟨hn₀,(Nat.cast_le.mpr hn₁).trans (Nat.floor_le hpos),ho⟩
  have hi (n : ℕ) (hn : n ∈ odds X) : Nat.log 2 n ∈ H1Tail.Flow.PrimeBox.span x :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor ((hs n hn).2.1.trans hX))))
  rw [← sum_fiberwise_of_maps_to hi F]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ H1Tail.Flow.PrimeBox.span x, K := by
      refine sum_le_sum fun i _ => ?_
      let B := (odds X).filter (fun n => Nat.log 2 n = i)
      let D := 2^i
      have hd : 1 ≤ D := by unfold D; exact Nat.one_le_two_pow
      have hr (n : ℕ) (hn : n ∈ B) : n ∈ Icc D (2*D) := by
        obtain ⟨hn,he⟩ := mem_filter.mp hn
        unfold D
        rw [← he]
        exact mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (hs _ hn).1.ne',
          by simpa only [pow_succ,Nat.mul_comm] using
            (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n).le⟩
      rcases B.eq_empty_or_nonempty with hnil|⟨n,hn⟩
      · change |∑ n ∈ B, F n| ≤ K
        rw [hnil,sum_empty,abs_zero]
        exact hK
      exact h B D ⟨hd,(Nat.cast_le.mpr (mem_Icc.mp (hr _ hn)).1).trans
        (hs n (mem_filter.mp hn).1).2.1,fun i hi => hr i hi,fun i hi =>
          ⟨(hs i (mem_filter.mp hi).1).2.2,(hs i (mem_filter.mp hi).1).2.1⟩⟩
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_span hx hl) hK
def Narrow (X : ℝ) (S : Finset ℕ) (U : ℝ) : Prop :=
  0 < U ∧ U ≤ X ∧ ∀ s ∈ S, s.Coprime 2 ∧ U ≤ s ∧ (s:ℝ) ≤ 3/2*U ∧ (s:ℝ) ≤ X
theorem split_mark {X K : ℝ} {B : Finset ℕ} {D : ℕ} (h : Segment X B D)
    (hK : 0 ≤ K) (F : ℕ → ℝ)
    (hs : ∀ (S : Finset ℕ) (U : ℝ), Narrow X S U → |∑ s ∈ S, F s| ≤ K) :
    |∑ s ∈ B, F s| ≤ 2*K := by
  let p (s : ℕ) := (s:ℝ) ≤ 3/2*D
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr h.positive
  have ht : Narrow X (B.filter p) D := by
    refine ⟨hd,h.cap,?_⟩
    intro s hs
    obtain ⟨hs,hp⟩ := mem_filter.mp hs
    exact ⟨(h.data s hs).1,Nat.cast_le.mpr (mem_Icc.mp (h.subset hs)).1,hp,(h.data s hs).2⟩
  have hb : |∑ s ∈ B.filter (fun s => ¬p s), F s| ≤ K := by
    rcases (B.filter (fun s => ¬p s)).eq_empty_or_nonempty with hnil|⟨s,hs₁⟩
    · rw [hnil,sum_empty,abs_zero]; exact hK
    obtain ⟨hz,hp⟩ := mem_filter.mp hs₁
    refine hs _ (3/2*D) ⟨by positivity,(le_of_not_ge hp).trans (h.data _ hz).2,?_⟩
    intro t ht'
    obtain ⟨ht',hp'⟩ := mem_filter.mp ht'
    have hu : (t:ℝ) ≤ 2*D := by exact_mod_cast (mem_Icc.mp (h.subset ht')).2
    exact ⟨(h.data _ ht').1,le_of_not_ge hp',by linarith only [hu,hd],(h.data _ ht').2⟩
  rw [← sum_filter_add_sum_filter_not B p F,two_mul K]
  exact (abs_add_le _ _).trans (add_le_add (hs _ _ ht) hb)
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
theorem assembled_size {V A S : Finset ℕ} {x l m r U : ℝ} {Q D : ℕ}
    (hV : Segment (x^l) V Q) (hA : Segment (x^r) A D) (hS : Narrow (x^m) S U) :
    Sized x l m r V A S Q D U := by
  refine ⟨hV.positive,Nat.cast_pos.mpr hA.positive,hS.1,hV.cap,hA.cap,hS.2.1,hV.subset,
    fun q hq => (hV.data q hq).1,?_,hS.2.2⟩
  intro a ha
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp (hA.subset ha)
  exact ⟨(hA.data a ha).1,Nat.cast_le.mpr h₀,by exact_mod_cast h₁,(hA.data a ha).2⟩
theorem triangle_rotate (V A S : Finset ℕ) (ρ g w F : ℕ → ℝ) :
    triangle V A S ρ g w F =
      ∑ s ∈ S, ∑ q ∈ V, ∑ a ∈ A, ρ q*(g a*w s)*F (q*(a*s)) := by
  rw [triangle,← sum_product']
  simp_rw [← sum_product' (s := V) (t := A)]
  exact sum_comm
theorem sum_segments {x T ν δ l m r K : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x)
    (p : Route T ν δ l m r) (hK : 0 ≤ K) (ρ g w F : ℕ → ℝ)
    (hlocal : ∀ (V A S : Finset ℕ) (Q : ℕ) (R U : ℝ),
      Sized x l m r V A S Q R U → |triangle V A S ρ g w F| ≤ K) :
    |triangle (odds (x^l)) (odds (x^r)) (odds (x^m)) ρ g w F| ≤
      2*bitCost^3*(log x)^3*K := by
  have hc {s : ℝ} (hs : s ≤ 1) : x^s ≤ x :=
    (rpow_le_rpow_of_exponent_le hx hs).trans_eq (rpow_one x)
  have hl' := hc (show l ≤ 1 by linarith only [p.outer,p.rnn])
  have hr' := hc (show r ≤ 1 by linarith only [p.outer,p.lnn])
  have hm' := hc (show m ≤ 1 by linarith only [p.mhi])
  have hb := bitCost_pos
  have ht := zero_lt_one.trans_le hl
  let B := bitCost*log x
  have hB : 0 < B := by unfold B; positivity
  rw [show 2*bitCost^3*(log x)^3*K = B*(B*(B*(2*K))) by unfold B; ring]
  unfold triangle
  refine dyadic hx hl hl' (by positivity) _ ?_
  intro V Q hV
  rw [sum_comm]
  refine dyadic hx hl hr' (by positivity) _ ?_
  intro A D hA
  rw [sum_comm,← triangle,triangle_rotate]
  refine dyadic hx hl hm' (by positivity) _ ?_
  intro C I hC
  refine split_mark hC hK _ ?_
  intro S U hS
  rw [← triangle_rotate]
  exact hlocal V A S Q D U (assembled_size hV hA hS)
theorem sum_error {x L ν δ l m r K : ℝ} (hx : 1 < x) (hl : 1 ≤ log x)
    (p : Route L ν δ l m r) (hK : 0 ≤ K)
    {ρ g w : ArithmeticFunction ℝ} (hρ : SupportedAt ρ (x^l))
    (hg : SupportedAt g (x^r)) (hw : SupportedAt w (x^m))
    (T P : Finset ℕ) (α β : ℕ → ℝ)
    (hlocal : ∀ (V A S : Finset ℕ) (Q : ℕ) (R U : ℝ),
      Sized x l m r V A S Q R U →
      |∑ q ∈ V, ρ q*signedError T P ((indices A S).image (q*·)) α β
        (fun d => coeff A S g w (d/q)) (-2)| ≤ K) :
    |∑ d ∈ Icc 1 ⌊x^L⌋₊, (ρ*w*g) d*discrepancy T P α β d| ≤
      2*bitCost^3*(log x)^3*K := by
  rw [recover hx p hρ hg hw]
  refine sum_segments hx.le hl p hK _ _ _ _ ?_
  intro V A S Q R U h
  have hh := hlocal V A S Q R U h
  rw [signed_eq T P V A S α β ρ g w (fun q hq =>
    h.outer.trans (mem_Icc.mp (h.qs hq)).1)] at hh
  exact hh
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
noncomputable section
open Finset Real H1Spectrum H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate
namespace H1Head.Pascadi.W5.Third
open H1Head.Pascadi.Additive
open H1Tail H1Tail.Flow.PrimeBox.Two.Double
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace Exact
open MeasureTheory
open scoped FourierTransform
open TwinH2.Linnik H1LowTail H1Tail.TypeIII
namespace Convolution
open H1Joint.Mark.Direct.Rebate Filter
open H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open H1Tail.Flow
end Convolution
end Exact
end H1Head.Pascadi.W5.Third
end
end

open H1Head.Pascadi.W5.Third.Exact.Convolution

open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1.H4 := by
  have hbit := bitCost_pos
  refine ⟨2*bitCost^3,by positivity,?_⟩
  intro x t ν m K hx hl hv hK l r v hm hm' hr ho hd ht hshort hrad
  intro ρ g h hρ hg hh hg' hh' T N α β D hlocal
  have route : H1Joint.Mark.Direct.Rebate.Route t ν (1/1000000) l m r :=
    ⟨by unfold l; linarith only [hv],hm,hm',hr,ho,rfl,by unfold r; ring,hd,ht,hshort,hrad⟩
  refine sum_error hx hl route hK hρ hg hh T N α β ?_
  intro V A S Q R U hs
  refine hlocal Q R U V A S hs.outer hs.factor hs.mark hs.qcap hs.rcap hs.ucap
    hs.qs hs.odd hs.rs hs.ss ?_ (fun _ hq _ hi => hs.reduced hq hi)
  intro i hi
  exact ⟨hs.inner_pos hi,hs.full_cap hx.le route hi,
    bound (fun n _ => hg' n) (fun n _ => hh' n) (hs.inner_pos hi)⟩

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
