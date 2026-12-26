import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1
import Mathlib
/-! Aggregate full-modulus signed packets and apply the prime-box change of variables.
Adapted in part from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0). -/

section
open Filter Finset Real
open scoped Topology Classical BigOperators

structure WuPacketInputs:Prop where
  reciprocals : ∃ M K:ℝ, ∀ n:ℕ,2 ≤ n →
  |(∑ p ∈ (range (n+1)).filter Nat.Prime,(1:ℝ)/p) - (log (log n) + M)| ≤ K/log n
  euler:(1:ℝ)/2 ≤ (∏' p:ℕ,if p.Prime ∧ 2 < p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
end
noncomputable section
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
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
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- H1WuLimitRows -/
section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Interval Topology
namespace H1Tail.Flow
abbrev Fn:=ℝ → ℝ
def Lower (M f:Fn) (c:ℝ):Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ x:ℝ in atTop,(c-ε)*M x ≤ f x
def Upper (M f:Fn) (c:ℝ):Prop:=Lower M (fun x => -f x) (-c)
def Positive (M:Fn):Prop := ∀ᶠ x:ℝ in atTop,0 ≤ M x
variable {M N f g : Fn} {c d : ℝ}
theorem Upper.bound (h:Upper M f c) {ε:ℝ} (he:0 < ε) :
    ∀ᶠ x:ℝ in atTop,f x ≤ (c+ε)*M x:=by
  filter_upwards [h ε he] with x hx
  linarith only [hx]
theorem upper_of_bound (h : ∀ ε > (0:ℝ), ∀ᶠ x:ℝ in atTop,f x ≤ (c+ε)*M x) :
    Upper M f c:=by
  intro ε he
  filter_upwards [h ε he] with x hx
  linarith only [hx]
theorem Lower.mono (hf:Lower M f c) (h : ∀ᶠ x in atTop,f x ≤ g x):Lower M g c:=by
  intro ε he
  filter_upwards [hf ε he,h] with x hx hg
  exact hx.trans hg
private theorem Lower.zero (hp : Positive M) : Lower M (fun _ => 0) 0 := by
  intro ε he
  filter_upwards [hp] with x hx
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
def meshWidth:ℝ:=1/(2:ℝ)^200
end H1Tail.Flow
end
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayInitial (A:ℝ) (b:Bool):ℝ:=if b then 0 else A
def delayStep (A:ℝ):ℕ → Bool → ℝ → ℝ
  | 0,b, _ => delayInitial A b
  | n + 1,b,u => delayInitial A b +
      ∫ t in (2:ℝ)..max 2 u,delayStep A n (!b) (t - 1) / max 1 (t - 1)
theorem delayStep_initial (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayStep A n b u = delayInitial A b:=by
  cases n <;> simp [delayStep,max_eq_left hu]
theorem continuous_delayStep (A:ℝ) (n:ℕ) (b:Bool) :
    Continuous (delayStep A n b):=by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc:Continuous (fun t:ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
theorem delayStep_succ_eq (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ}
    (hu:u ≤ (n:ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u:=by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu),delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':t ≤ max 2 u:=(uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb:t - 1 ≤ (n:ℝ) + 2:=by
      have:max 2 u ≤ (n:ℝ) + 3:=max_le (by have:=Nat.cast_nonneg (α:=ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
theorem delayStep_eq_of_le (A:ℝ) {n m:ℕ} (hnm:n ≤ m)
    (b:Bool) {u:ℝ} (hu:u ≤ (n:ℝ) + 2) :
    delayStep A m b u = delayStep A n b u:=by
  induction m,hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
def delayWeight (A:ℝ) (b:Bool) (u:ℝ):ℝ :=
  delayStep A ⌈u⌉₊ b u
theorem delayWeight_eq_step (A:ℝ) (n:ℕ) (b:Bool) {u:ℝ}
    (hu:u ≤ (n:ℝ) + 2) :
    delayWeight A b u = delayStep A n b u:=by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
theorem delayWeight_initial (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayWeight A b u = delayInitial A b:=by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
theorem continuous_delayWeight (A:ℝ) (b:Bool) :
    Continuous (delayWeight A b):=by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
def delayIntegrand (A:ℝ) (b:Bool) (t:ℝ):ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
theorem continuous_delayIntegrand (A:ℝ) (b:Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem delayWeight_integral (A:ℝ) (b:Bool) {u:ℝ} (hu:2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2:ℝ)..u,delayIntegrand A b t:=by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have:=Nat.le_ceil u
    push_cast
    linarith),delayStep,max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht':t ≤ u:=(uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
def delayFunction (A:ℝ) (b:Bool) (u:ℝ):ℝ:=delayWeight A b u / u
theorem mul_delayFunction (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u:=by
  unfold delayFunction
  field_simp
theorem delayFunction_initial (A:ℝ) (b:Bool) {u:ℝ} (hu:u ≤ 2) :
    delayFunction A b u = delayInitial A b / u:=by
  rw [delayFunction,delayWeight_initial A b hu]
theorem delayIntegrand_eq (A:ℝ) (b:Bool) {t:ℝ} (ht:2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1):=by
  simp only [delayIntegrand,delayFunction,max_eq_right (by linarith:1 ≤ t - 1)]
theorem delayFunction_integral_recurrence (A:ℝ) (b:Bool) {v u:ℝ}
    (hv:2 ≤ v) (hvu:v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u,delayFunction A (!b) (t - 1):=by
  have hu:2 ≤ u:=hv.trans hvu
  rw [mul_delayFunction A b (by linarith),mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu,delayWeight_integral A b hv]
  have hc:=continuous_delayIntegrand A b
  have hadd:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq:(∫ t in v..u,delayIntegrand A b t) =
      ∫ t in v..u,delayFunction A (!b) (t - 1):=by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
def jr1965DelayConstant:ℝ:=2 * Real.exp Real.eulerMascheroniConstant
def jr1965F:ℝ → ℝ:=delayFunction jr1965DelayConstant false
def jr1965f:ℝ → ℝ:=delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u:ℝ} (hu:u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u:=by
  simpa [jr1965F,jr1965DelayConstant,delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u:ℝ} (hu:u ≤ 2):jr1965f u = 0:=by
  simpa [jr1965f,delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem jr1965F_integral_recurrence {v u:ℝ} (hv:2 ≤ v) (hvu:v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u,jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965F_eq_of_le_three {u:ℝ} (hu:u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u:=by
  by_cases hsmall:u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge:2 ≤ u:=le_of_lt (lt_of_not_ge hsmall)
  have h:=jr1965F_integral_recurrence le_rfl hlarge
  have hz:(∫ t in (2:ℝ)..u,jr1965f (t - 1)) = 0:=by
    calc
      _ = ∫ _t in (2:ℝ)..u,(0:ℝ):=by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have:=(uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0:=by simp
  rw [hz,jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith:u ≠ 0)).2
  nlinarith
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- H1WuConvexDelay -/
section
noncomputable section
open Real Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
namespace H1Tail.WuGrid
def U (x:ℝ):=exp (-eulerMascheroniConstant)*jr1965F x
def V (x:ℝ):=exp (-eulerMascheroniConstant)*jr1965f x
theorem U_initial {t:ℝ} (ht:0 < t) (ht':t ≤ 3):t*U t = 2:=by
  unfold U
  rw [jr1965F_eq_of_le_three ht',exp_neg]
  field_simp [(exp_pos eulerMascheroniConstant).ne',ht.ne']
theorem V_initial {t:ℝ} (ht:t ≤ 2):t*V t = 0:=by
  simp [V,jr1965f_initial ht]
end H1Tail.WuGrid
end
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x:ℝ):ℝ:=x / (log x)^2
end
end H1ShellCounts
end
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant:ℝ :=
  ∏' p:ℕ,if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def oddSievePrimes (z:ℝ):Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z:ℝ} {p:ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z:=by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)),hp⟩
end TwinH2
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def primeBox (B:Finset ℕ):ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0,by simp [Nat.not_prime_zero]⟩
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
def SupportedAt (f:ArithmeticFunction ℝ) (Q:ℝ):Prop :=
  ∀ n:ℕ,f n ≠ 0 → (n:ℝ) ≤ Q
def BoundedOne (f:ArithmeticFunction ℝ):Prop :=
  ∀ n:ℕ, |f n| ≤ 1
def WellFactorable (f:ArithmeticFunction ℝ) (Q:ℝ):Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂:ℝ,1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b:ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
theorem supportedAt_smul (r:ℝ) {f:ArithmeticFunction ℝ} {Q:ℝ}
    (hf:SupportedAt f Q):SupportedAt (r • f) Q:=by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem supportedAt_mul {f g:ArithmeticFunction ℝ} {Q R:ℝ}
    (hf:SupportedAt f Q) (hg:SupportedAt g R) (hQ:0 ≤ Q) :
    SupportedAt (f * g) (Q * R):=by
  intro n hn
  by_contra h
  apply hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz:f d.1 = 0
  · simp [hfz]
  by_cases hgz:g d.2 = 0
  · simp [hgz]
  have heq:d.1 * d.2 = n:=(Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle:(n:ℝ) ≤ Q * R:=by
    rw [← heq,Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim
theorem primeBox_supportedAt (B:Finset ℕ) {U:ℝ}
    (hB : ∀ p ∈ B,p.Prime → (p:ℝ) ≤ U) :
    SupportedAt (primeBox B:ArithmeticFunction ℝ) U:=by
  intro n hn
  by_cases h:n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply,h] at hn
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B:Finset ℕ) (f:ArithmeticFunction ℝ):Prop :=
  ∀ n,f n ≠ 0 → n.primeFactors ⊆ B
theorem primeSupported_smul {B:Finset ℕ} {f:ArithmeticFunction ℝ}
    (hf:PrimeSupported B f) (r:ℝ):PrimeSupported B (r • f):=by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
private theorem argument_ne_zero {f:ArithmeticFunction ℝ} {n:ℕ} (hn:f n ≠ 0) :
    n ≠ 0:=by
  rintro rfl
  exact hn (by simp)
theorem primeSupported_mul {B C:Finset ℕ} {f g:ArithmeticFunction ℝ}
    (hf:PrimeSupported B f) (hg:PrimeSupported C g) :
    PrimeSupported (B ∪ C) (f * g):=by
  intro n hn
  rw [mul_apply] at hn
  obtain ⟨d,hd,hfg⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd,hgd⟩:=mul_ne_zero_iff.mp hfg
  have heq:=(Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← heq,Nat.primeFactors_mul (argument_ne_zero hfd) (argument_ne_zero hgd)]
  exact Finset.union_subset_union (hf _ hfd) (hg _ hgd)
theorem primeBox_primeSupported (B:Finset ℕ) :
    PrimeSupported B (primeBox B:ArithmeticFunction ℝ):=by
  intro n hn
  by_cases h:n ∈ B ∧ n.Prime
  · rw [h.2.primeFactors]
    exact Finset.singleton_subset_iff.mpr h.1
  · simp [primeBox_apply,h] at hn
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceSifted (I:Finset ι) (a:ι → ℕ) (P:Finset ℕ):ℝ :=
  ∑ i ∈ I,if (a i).Coprime (P.prod id) then 1 else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
theorem sequenceSifted_nonneg {ι:Type*} (I:Finset ι) (a:ι → ℕ)
    (P:Finset ℕ):0 ≤ sequenceSifted I a P:=by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x:ℕ):ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p:ℝ))
section
theorem mertens_second_theorem (hpInputs:WuPacketInputs) :
    ∃ B₁:ℝ, ∃ C:ℝ,
      ∀ x:ℕ,2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  hpInputs.reciprocals
end
end MathlibNt.SieveTheory.MertensTheorem
end
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
def shellPrimes (x:ℝ):Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
end
end H1Transfer
end
/- H1SwitchingFactors -/
section
open Finset Real TwinH2 TwinH2.Iwaniec
namespace H1Transfer
noncomputable section
def switchingPrimes (w z:ℝ):Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w
theorem mem_switchingPrimes {r:ℕ} {w z:ℝ} :
    r ∈ switchingPrimes w z ↔ r.Prime ∧ 2 < r ∧ w ≤ (r:ℝ) ∧ (r:ℝ) < z:=by
  rw [switchingPrimes,Finset.mem_sdiff]
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hp,h₂,hz⟩:=mem_oddSievePrimes.mp h
    exact ⟨hp,h₂,le_of_not_gt (fun hw => hn (mem_oddSievePrimes.mpr ⟨hp,h₂,hw⟩)),hz⟩
  · rintro ⟨hp,h₂,hw,hz⟩
    exact ⟨mem_oddSievePrimes.mpr ⟨hp,h₂,hz⟩,fun h => hw.not_gt (mem_oddSievePrimes.mp h).2.2⟩
end
end H1Transfer
end
/- H1AWuPrimeIntervalMass -/
section
open Finset Filter Real H1Transfer
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
namespace H1AWu
private theorem reciprocalPrimeInterval_eq_sub {A B:ℕ} (hAB:A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) =
      primeReciprocalSum B-primeReciprocalSum A:=by
  let S (n:ℕ):=(range (n+1)).filter Nat.Prime
  have hsub:S A ⊆ S B:=by
    intro p hp
    have h:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp h.1; omega),h.2⟩
  have hdiff:S B \ S A = (Ioc A B).filter Nat.Prime:=by
    ext p
    change p ∈ S B \ S A ↔ p ∈ (Ioc A B).filter Nat.Prime
    rw [Finset.mem_sdiff]
    simp only [S,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨hB,hprime⟩,hA⟩
      exact ⟨⟨by have hn : ¬p < A+1:=fun h => hA ⟨h,hprime⟩; omega,by omega⟩,hprime⟩
    · rintro ⟨⟨hA,hB⟩,hprime⟩
      exact ⟨⟨by omega,hprime⟩,fun h => by have:=h.1; omega⟩
  rw [← hdiff]
  exact (eq_sub_iff_add_eq).2 (sum_sdiff hsub)
section
theorem exists_reciprocalPrimeInterval_log_error (hpInputs:WuPacketInputs) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ A B:ℕ,2 ≤ A → A ≤ B →
      |(∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨M,C,hM⟩:=mertens_second_theorem hpInputs
  refine ⟨2*|C|, by positivity, ?_⟩
  intro A B hA hAB
  have hB:=hA.trans hAB
  have hA₁:1 < (A:ℝ):=by exact_mod_cast (by omega:1 < A)
  have hlogA:=log_pos hA₁
  have hlogAB:=log_le_log (zero_lt_one.trans hA₁) (by exact_mod_cast hAB:(A:ℝ) ≤ B)
  have hlogB:=hlogA.trans_le hlogAB
  let e (N:ℕ):=primeReciprocalSum N-(log (log (N:ℝ))+M)
  have hEA : |e A| ≤ |C|/log (A:ℝ):=(hM A hA).trans
    (div_le_div_of_nonneg_right (le_abs_self _) hlogA.le)
  have hEB : |e B| ≤ |C|/log (A:ℝ):=(hM B hB).trans
    ((div_le_div_of_nonneg_right (le_abs_self _) hlogB.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hlogA hlogAB))
  rw [reciprocalPrimeInterval_eq_sub hAB]
  have hdiff:primeReciprocalSum B-primeReciprocalSum A -
      (log (log (B:ℝ))-log (log (A:ℝ))) = e B-e A:=by
    dsimp only [e]
    ring
  rw [hdiff]
  calc
    _ ≤ |e B|+|e A| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e B) (-e A)
    _ ≤ |C|/log (A:ℝ)+|C|/log (A:ℝ):=add_le_add hEB hEA
    _ = _ := by ring
end
theorem switchingPrimes_eq_ceil_interval {w z:ℝ} (hw:3 ≤ w) (hwz:w ≤ z) :
    switchingPrimes w z = (Ioc (⌈w⌉₊-1) (⌈z⌉₊-1)).filter Nat.Prime:=by
  have hwceil:0 < ⌈w⌉₊ := Nat.lt_ceil.mpr (by simp only [Nat.cast_zero]; linarith only [hw])
  have hzceil:0 < ⌈z⌉₊ := hwceil.trans_le (Nat.ceil_mono hwz)
  ext p
  rw [mem_switchingPrimes,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨hp, _, hwp,hpz⟩
    have hwp' : ⌈w⌉₊ ≤ p:=Nat.ceil_le.mpr hwp
    have hpz':p < ⌈z⌉₊ := Nat.lt_ceil.mpr hpz
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have hwp:w ≤ (p:ℝ):=Nat.ceil_le.mp (by omega)
    have hpz:(p:ℝ) < z:=Nat.lt_ceil.mp (by omega)
    have h₂:2 < p:=by exact_mod_cast (by linarith:(2:ℝ) < (p:ℝ))
    exact ⟨hp,h₂,hwp,hpz⟩
section
theorem exists_switchingPrimes_reciprocal_log_error (hpInputs:WuPacketInputs) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ w z:ℝ,3 ≤ w → w ≤ z →
      let A := ⌈w⌉₊-1
      let B := ⌈z⌉₊-1
      |(∑ p ∈ switchingPrimes w z,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨C,hC,h⟩:=exists_reciprocalPrimeInterval_log_error hpInputs
  refine ⟨C,hC,?_⟩
  intro w z hw hwz
  dsimp only
  rw [switchingPrimes_eq_ceil_interval hw hwz]
  have hw':3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  exact h _ _ (by omega) (Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1)
end
private theorem log_log_ceil_sub_one_error (w:ℝ) (hw:3 ≤ w) :
    let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
    0 ≤ log (log w)-log (log A) ∧
      log (log w)-log (log A) ≤ 1/(2*log A):=by
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  have hwn:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  have hA₂:2 ≤ A:=by
    dsimp only [A]
    exact_mod_cast (by omega:2 ≤ ⌈w⌉₊-1)
  have hAt:A < w:=Nat.lt_ceil.mp (by omega)
  have hAt':w ≤ A+1:=by
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hA₀:0 < A:=by linarith
  have hw₀:0 < w:=by linarith
  have hlA:0 < log A:=log_pos (by linarith)
  have hlw:0 < log w:=log_pos (by linarith)
  have h₁:(log w-log A) ≤ (w-A)/A:=by
    rw [← log_div hw₀.ne' hA₀.ne', ← div_sub_one hA₀.ne']
    exact log_le_sub_one_of_pos (div_pos hw₀ hA₀)
  have h₂:log (log w)-log (log A) ≤ (log w-log A)/log A:=by
    rw [← log_div hlw.ne' hlA.ne', ← div_sub_one hlA.ne']
    exact log_le_sub_one_of_pos (div_pos hlw hlA)
  constructor
  · exact sub_nonneg.mpr (log_le_log hlA (log_le_log hA₀ hAt.le))
  · refine h₂.trans ?_
    calc
      _ ≤ (1/A)/log A:=div_le_div_of_nonneg_right
        (h₁.trans (div_le_div_of_nonneg_right (by linarith) hA₀.le)) hlA.le
      _ ≤ (1/2)/log A:=div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) hA₂) hlA.le
      _ = _ := by rw [div_div]
section
theorem eventually_switchingPrimes_reciprocal_rpow (hpInputs:WuPacketInputs) {η tolerance:ℝ}
    (hη:0 < η) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,η ≤ a → a ≤ b →
      |(∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ))-log (b/a)| ≤ tolerance:=by
  obtain ⟨C,hC,hCbound⟩:=exists_switchingPrimes_reciprocal_log_error hpInputs
  let T:=exp ((C+1)/tolerance)
  have hT:0 < T:=exp_pos _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 3 (T+1))] with x hx hxη
  intro a b ha hab
  have hx₀:0 < x:=zero_lt_one.trans hx
  have hxlog:0 < log x:=log_pos hx
  have ha₀:0 < a:=hη.trans_le ha
  have hb₀:0 < b:=ha₀.trans_le hab
  let w:=x^a
  let z:=x^b
  have hwM:max 3 (T+1) ≤ w:=hxη.trans (rpow_le_rpow_of_exponent_le hx.le ha)
  have hw:3 ≤ w:=(le_max_left _ _).trans hwM
  have hwz:w ≤ z:=rpow_le_rpow_of_exponent_le hx.le hab
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  let B:ℝ:=((⌈z⌉₊-1:ℕ):ℝ)
  have hwa:w ≤ A+1:=by
    have h3:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hTA:T ≤ A:=by linarith only [(le_max_right 3 (T+1)).trans hwM,hwa]
  have hAlog:0 < log A:=log_pos (by linarith)
  have hAB:A ≤ B:=by
    change ((⌈w⌉₊-1:ℕ):ℝ) ≤ ((⌈z⌉₊-1:ℕ):ℝ)
    exact_mod_cast Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1
  have hAlogB:log A ≤ log B:=log_le_log (by linarith) hAB
  have hW:=log_log_ceil_sub_one_error w hw
  have hZ:=log_log_ceil_sub_one_error z (hw.trans hwz)
  have hE:=hCbound w z hw hwz
  let s := ∑ p ∈ switchingPrimes w z,1/(p:ℝ)
  have hE' : |s-(log (log B)-log (log A))| ≤ C/log A:=hE
  have hW' : |log (log w)-log (log A)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hW.1]
    exact hW.2
  have hZ' : |log (log z)-log (log B)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hZ.1]
    exact hZ.2.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hAlogB (by norm_num)))
  have hmain:log (log z)-log (log w) = log (b/a):=by
    dsimp [w,z]
    rw [log_rpow hx₀,log_rpow hx₀,log_mul hb₀.ne' hxlog.ne',log_mul ha₀.ne' hxlog.ne',
      log_div hb₀.ne' ha₀.ne']
    ring
  have hEq:s-log (b/a) = (s-(log (log B)-log (log A))) +
      (log (log w)-log (log A)) -(log (log z)-log (log B)):=by
    rw [← hmain]
    ring
  change |s-log (b/a)| ≤ tolerance
  rw [hEq]
  have hlogT:(C+1)/tolerance ≤ log A:=by
    have h:=log_le_log hT hTA
    simpa only [T,log_exp] using h
  calc
    _ ≤ |s-(log (log B)-log (log A))|+|log (log w)-log (log A)|+
        |log (log z)-log (log B)| := by
      calc
        _ ≤ |(s-(log (log B)-log (log A)))+(log (log w)-log (log A))|+
            |log (log z)-log (log B)| := by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
            ((s-(log (log B)-log (log A)))+(log (log w)-log (log A)))
            (-(log (log z)-log (log B)))
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C/log A+1/(2*log A)+1/(2*log A):=add_le_add (add_le_add hE' hW') hZ'
    _ = (C+1)/log A:=by field_simp [hAlog.ne']; ring
    _ ≤ _ := (div_le_iff₀ hAlog).2 (by
      have h:=(div_le_iff₀ hTol).mp hlogT
      linarith only [h])
end
end H1AWu
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u:ℝ) (p:ℕ):ℝ:=log (p:ℝ)/(u*log x)
theorem rpow_chenAngle : ∀ {x u:ℝ} {p:ℕ} (hx:1 < x) (hu:0 < u) (hp:0 < p),x^(u*chenAngle x u p) = (p:ℝ) := by
  intro x u p hx hu hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he : log x*(u*chenAngle x u p) = log (p : ℝ) := by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
end
end H1AWu
end
/- H1APascadiMove -/
section
namespace H1Head.Pascadi
def SquarePrefixes {α:Type*} (w:α → ℝ):ℝ → List α → Prop
  | _, [] => True
  | D,a :: l => 2*w a ≤ D ∧ SquarePrefixes w (D-w a) l
end H1Head.Pascadi
end
/- H1RoughSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def shellPrimeDiscrepancy (x:ℝ) (d:ℕ):ℝ :=
  (∑ p ∈ shellPrimes x,if (p+2) % d = 0 then (1:ℝ) else 0) -
    (shellPrimes x).card / (d.totient:ℝ)
end
end H1Transfer
end
/- H1MarkedSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def primeShiftMultiples (x:ℝ) (k:ℕ):Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
def markedSifted (x z:ℝ) (k:ℕ):ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
theorem prime_coprime_oddSieveProduct {q:ℕ} {z:ℝ} (hq:q.Prime) (hz:z ≤ q) :
    q.Coprime ((oddSievePrimes z).prod id):=by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hprime, _, hlt⟩:=mem_oddSievePrimes.mp hp
  have hne:q ≠ p:=fun h => (not_lt_of_ge hz) (by simpa [h] using hlt)
  exact (Nat.coprime_primes hq hprime).mpr hne
end
end H1Transfer
end
/- H1AWuBuchstab -/
section
open Finset Filter Real H1Transfer H1ShellCounts
open TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1AWu
noncomputable section
private theorem coprime_sieve_iff {n:ℕ} {u:ℝ} :
    n.Coprime ((oddSievePrimes u).prod id) ↔
      ∀ r ∈ oddSievePrimes u, ¬r ∣ n:=by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr
    exact (mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mp (h r hr).symm
  · intro h r hr
    exact ((mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mpr (h r hr)).symm
private theorem odd_prime_cutoff_mono {u v:ℝ} (huv:u ≤ v) :
    oddSievePrimes u ⊆ oddSievePrimes v:=by
  intro r hr
  obtain ⟨hp,h₂,hu⟩:=mem_oddSievePrimes.mp hr
  exact mem_oddSievePrimes.mpr ⟨hp,h₂,hu.trans_le huv⟩
private theorem new_mark_iff {m d r:ℕ} (hr:r.Prime) :
    (d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)) ↔
      d ∣ m ∧ r ∣ m/d ∧ (m/d).Coprime ((oddSievePrimes (r:ℝ)).prod id):=by
  have hcop:=prime_coprime_oddSieveProduct hr
    (show (r:ℝ) ≤ (r:ℝ) from le_rfl)
  constructor
  · rintro ⟨hd,hs⟩
    have hd':=(dvd_mul_right d r).trans hd
    have hrd:=(Nat.dvd_div_iff_mul_dvd hd').mpr hd
    rw [← Nat.div_div_eq_div_mul] at hs
    have he:r*(m/d/r) = m/d:=by rw [mul_comm]; exact Nat.div_mul_cancel hrd
    exact ⟨hd',hrd,he ▸ hcop.mul_left hs⟩
  · rintro ⟨hd,hrd,hs⟩
    refine ⟨(Nat.dvd_div_iff_mul_dvd hd).mp hrd, ?_⟩
    rw [← Nat.div_div_eq_div_mul]
    exact hs.of_dvd_left ⟨r,(Nat.div_mul_cancel hrd).symm⟩
private theorem least_sieve_failure_partition (n:ℕ) {w z:ℝ} (hwz:w ≤ z) :
    (if n.Coprime ((oddSievePrimes w).prod id) then (1:ℝ) else 0) =
      (if n.Coprime ((oddSievePrimes z).prod id) then 1 else 0) +
        ∑ r ∈ switchingPrimes w z,
          if r ∣ n ∧ n.Coprime ((oddSievePrimes (r:ℝ)).prod id) then 1 else 0:=by
  classical
  let R:=switchingPrimes w z
  let B:=(oddSievePrimes z).filter (· ∣ n)
  let clear (r:ℕ):=n.Coprime ((oddSievePrimes (r:ℝ)).prod id)
  change _ = _ + ∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0
  by_cases hw:n.Coprime ((oddSievePrimes w).prod id)
  · by_cases hz:n.Coprime ((oddSievePrimes z).prod id)
    · rw [if_pos hw,if_pos hz]
      have hzero:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 0:=by
        apply sum_eq_zero
        intro r hr
        exact if_neg (fun h => coprime_sieve_iff.mp hz _ (Finset.mem_sdiff.mp hr).1 h.1)
      rw [hzero,add_zero]
    · have hB:B.Nonempty:=by
        by_contra hn
        have he:B = ∅ := not_nonempty_iff_eq_empty.mp hn
        apply hz
        apply coprime_sieve_iff.mpr
        intro r hr hdr
        have hmem:r ∈ B:=mem_filter.mpr ⟨hr,hdr⟩
        rw [he] at hmem
        exact notMem_empty r hmem
      let r₀:=B.min' hB
      have h₀:r₀ ∈ B:=min'_mem B hB
      have h₀z:r₀ ∈ oddSievePrimes z:=(mem_filter.mp h₀).1
      have h₀d:r₀ ∣ n:=(mem_filter.mp h₀).2
      have h₀R:r₀ ∈ R:=Finset.mem_sdiff.mpr
        ⟨h₀z,fun h => coprime_sieve_iff.mp hw _ h h₀d⟩
      have h₀clear:clear r₀:=by
        apply coprime_sieve_iff.mpr
        intro p hp hpd
        have h₀lt:=(mem_oddSievePrimes.mp h₀z).2.2
        have hB':p ∈ B:=mem_filter.mpr
          ⟨odd_prime_cutoff_mono h₀lt.le hp,hpd⟩
        exact (not_lt_of_ge (min'_le B p hB'))
          (by exact_mod_cast (mem_oddSievePrimes.mp hp).2.2)
      have hone:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 1:=by
        calc
          _ = (if r₀ ∣ n ∧ clear r₀ then (1:ℝ) else 0):=by
            apply sum_eq_single r₀
            · intro r hr hne
              apply if_neg
              intro h
              have hmem:r ∈ B:=mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1,h.1⟩
              have hlt₀:r₀ < r:=lt_of_le_of_ne (min'_le B r hmem) hne.symm
              obtain ⟨hp,h₂, _⟩:=mem_oddSievePrimes.mp h₀z
              have hmem':r₀ ∈ oddSievePrimes (r:ℝ) :=
                mem_oddSievePrimes.mpr ⟨hp,h₂,by exact_mod_cast hlt₀⟩
              exact coprime_sieve_iff.mp h.2 _ hmem' h₀d
            · exact fun h => (h h₀R).elim
          _ = _ := if_pos ⟨h₀d,h₀clear⟩
      rw [if_pos hw,if_neg hz,hone,zero_add]
  · have hz : ¬n.Coprime ((oddSievePrimes z).prod id):=by
      intro h
      apply hw
      exact coprime_sieve_iff.mpr fun r hr =>
        coprime_sieve_iff.mp h r (odd_prime_cutoff_mono hwz hr)
    have hzero:(∑ r ∈ R,if r ∣ n ∧ clear r then (1:ℝ) else 0) = 0:=by
      apply sum_eq_zero
      intro r hr
      have hwr:=(mem_switchingPrimes.mp hr).2.2.1
      exact if_neg fun h => hw (coprime_sieve_iff.mpr fun p hp =>
        coprime_sieve_iff.mp h.2 p (odd_prime_cutoff_mono hwr hp))
    rw [if_neg hw,if_neg hz,hzero,zero_add]
private theorem marked_indicator_buchstab (m d:ℕ) {w z:ℝ} (hwz:w ≤ z) :
    (if d ∣ m ∧ (m/d).Coprime ((oddSievePrimes w).prod id) then (1:ℝ) else 0) =
      (if d ∣ m ∧ (m/d).Coprime ((oddSievePrimes z).prod id) then 1 else 0) +
        ∑ r ∈ switchingPrimes w z,
          if d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)
          then 1 else 0:=by
  classical
  have hsum :
      (∑ r ∈ switchingPrimes w z,
        if d*r ∣ m ∧ (m/(d*r)).Coprime ((oddSievePrimes (r:ℝ)).prod id)
        then (1:ℝ) else 0) =
      ∑ r ∈ switchingPrimes w z,
        if d ∣ m ∧ r ∣ m/d ∧ (m/d).Coprime ((oddSievePrimes (r:ℝ)).prod id)
        then 1 else 0:=by
    apply sum_congr rfl
    intro r hr
    simp only [new_mark_iff (mem_switchingPrimes.mp hr).1]
  rw [hsum]
  by_cases hd:d ∣ m
  · simpa only [true_and,hd] using least_sieve_failure_partition (m/d) hwz
  · simp [hd]
private theorem markedSifted_eq_indicator (x u:ℝ) (d:ℕ) :
    markedSifted x u d =
      ∑ p ∈ shellPrimes x,
        if d ∣ p+2 ∧ ((p+2)/d).Coprime ((oddSievePrimes u).prod id)
        then (1:ℝ) else 0:=by
  unfold markedSifted sequenceSifted primeShiftMultiples
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h:d ∣ p+2 <;> simp [h]
theorem markedSifted_buchstab {x w z:ℝ} (d:ℕ) (hwz:w ≤ z) :
    markedSifted x w d = markedSifted x z d +
      ∑ r ∈ switchingPrimes w z,markedSifted x (r:ℝ) (d*r):=by
  simp_rw [markedSifted_eq_indicator]
  rw [sum_comm (s:=switchingPrimes w z) (t:=shellPrimes x), ← sum_add_distrib]
  exact sum_congr rfl (fun p _ => marked_indicator_buchstab (p+2) d hwz)
theorem markedSifted_buchstab_weighted {x w z:ℝ} (D:Finset ℕ)
    (c:ℕ → ℝ) (hwz:w ≤ z) :
    (∑ d ∈ D,c d * markedSifted x w d) =
      (∑ d ∈ D,c d * markedSifted x z d) +
        ∑ d ∈ D,c d * ∑ r ∈ switchingPrimes w z,markedSifted x (r:ℝ) (d*r):=by
  simp_rw [← sum_add_distrib, ← mul_add]
  exact sum_congr rfl (fun d _ => congrArg (c d * ·) (markedSifted_buchstab d hwz))
end
end H1AWu
end
/- H1AWuMarkState -/
section
open Finset Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1AWu
noncomputable section
structure MarkState where
  support:Finset ℕ
  weight:ℕ → ℝ
  weight_nonneg : ∀ d ∈ support,0 ≤ weight d
namespace MarkState
def root (Q:Finset ℕ):MarkState:=⟨Q,fun _ => 1,fun _ _ => zero_le_one⟩
def sifted (J:MarkState) (x z:ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * markedSifted x z d
def reciprocalMass (J:MarkState):ℝ :=
  ∑ d ∈ J.support,J.weight d * (1/(d:ℝ))
def extend (J:MarkState) (R:Finset ℕ):MarkState where
  support:=(J.support ×ˢ R).image (fun a => a.1*a.2)
  weight m := ∑ a ∈ (J.support ×ˢ R).filter (fun a => a.1*a.2 = m),J.weight a.1
  weight_nonneg:=by
    intro m _
    exact sum_nonneg (fun a ha => J.weight_nonneg a.1
      ((mem_product.mp (mem_filter.mp ha).1).1))
theorem extend_sum (J:MarkState) (R:Finset ℕ) (f:ℕ → ℝ) :
    (∑ m ∈ (J.extend R).support,(J.extend R).weight m * f m) =
      ∑ d ∈ J.support,J.weight d * ∑ r ∈ R,f (d*r):=by
  classical
  let T:=J.support ×ˢ R
  let product (a:ℕ × ℕ):=a.1*a.2
  have hmap : ∀ a ∈ T,product a ∈ T.image product:=fun a ha =>
    mem_image.mpr ⟨a,ha,rfl⟩
  change ∑ m ∈ T.image product,(∑ a ∈ T.filter (fun a => product a = m),J.weight a.1)*f m = _
  calc
    _ = ∑ m ∈ T.image product, ∑ a ∈ T.filter (fun a => product a = m),
          J.weight a.1 * f (product a):=by
      apply sum_congr rfl
      intro m _
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
    _ = ∑ a ∈ T,J.weight a.1 * f (product a) :=
      sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro d _
      simp only [product,mul_sum]
theorem reciprocalMass_nonneg (J:MarkState):0 ≤ J.reciprocalMass:=by
  exact sum_nonneg fun d hd => mul_nonneg (J.weight_nonneg d hd) (by positivity)
theorem extend_reciprocalMass (J:MarkState) (R:Finset ℕ) :
    (J.extend R).reciprocalMass = J.reciprocalMass * ∑ r ∈ R,1/(r:ℝ):=by
  rw [reciprocalMass,extend_sum,reciprocalMass,sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,one_mul]
  ring
def children (J:MarkState) (x:ℝ) (R:Finset ℕ) (cutoff:ℕ → ℝ):ℝ :=
  ∑ d ∈ J.support,J.weight d * ∑ r ∈ R,markedSifted x (cutoff r) (d*r)
private theorem markedSifted_nonnegative (x z:ℝ) (d:ℕ):0 ≤ markedSifted x z d:=by
  unfold markedSifted sequenceSifted
  apply sum_nonneg
  intro p _
  split <;> norm_num
theorem children_nonneg (J:MarkState) (x:ℝ) (R:Finset ℕ) (cutoff:ℕ → ℝ) :
    0 ≤ J.children x R cutoff:=by
  exact sum_nonneg fun d hd => mul_nonneg (J.weight_nonneg d hd)
    (sum_nonneg fun r _ => markedSifted_nonnegative x (cutoff r) (d*r))
end MarkState
end
end H1AWu
end
/- H1AWuCountRecurrence -/
section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open scoped Topology
namespace H1AWu
noncomputable section
namespace MarkState
theorem buchstab_difference (J:MarkState) {x w z:ℝ} (hwz:w ≤ z) :
    J.sifted x z = J.sifted x w - J.children x (switchingPrimes w z) (fun r => r):=by
  have h:=H1AWu.markedSifted_buchstab_weighted (x:=x) J.support J.weight hwz
  change J.sifted x w = J.sifted x z + J.children x (switchingPrimes w z) (fun r => r) at h
  linarith only [h]
def scaledMass (J:MarkState) (K δ:ℝ):ℝ :=
  (K/δ)*J.reciprocalMass
theorem scaledMass_nonneg (J:MarkState) {K δ:ℝ} (hK:0 ≤ K) (hδ:0 ≤ δ) :
    0 ≤ J.scaledMass K δ :=
  mul_nonneg (div_nonneg hK hδ) J.reciprocalMass_nonneg
end MarkState
end
end H1AWu
end
/- H1TwinConstant -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
section
theorem twinEulerConstant_half (hpInputs:WuPacketInputs):(1/2:ℝ) ≤ twinEulerConstant :=
  hpInputs.euler
end
end
end TwinH2.Iwaniec
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x:ℝ):Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x:ℝ):Finset ℕ :=
  (tailPrimeBand x).filter (fun q:ℕ => 2*x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t:ℝ):ℝ:=(2-4*t)/3-1/1000000
def markTime (x:ℝ) (q:ℕ):ℝ:=chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b:ℝ):Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
def scale (x:ℝ):ℝ:=4*twinEulerConstant*countScale x
end H1Tail.Uniform
end
end
/- H1WuWeightedSquares -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu TwinH2
open scoped Topology
namespace H1Tail.WuGrid.Fixed
section
theorem count_le_mass (hpInputs:WuPacketInputs) {x e:ℝ} (J:MarkState) (hx:0 ≤ x) (he:0 < e) (he':e ≤ 1) :
    countScale x * J.reciprocalMass ≤ J.scaledMass (Uniform.scale x) e:=by
  have hC:1 ≤ 4*twinEulerConstant:=by linarith only [TwinH2.Iwaniec.twinEulerConstant_half hpInputs]
  have hc:0 ≤ countScale x:=div_nonneg hx (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ J.reciprocalMass_nonneg
  apply (le_div_iff₀ he).mpr
  unfold Uniform.scale
  exact (mul_le_mul_of_nonneg_left he' hc).trans (by
    rw [mul_one]
    exact le_mul_of_one_le_left hc hC)
end
end H1Tail.WuGrid.Fixed
end
end
/- H1WuChenUpdate -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu TwinH2
open scoped Topology
namespace H1Tail.WuGrid.Fixed
def Marks (x u b:ℝ) (J:MarkState):Prop :=
  ∀ d ∈ J.support,0 < d ∧ (d:ℝ) ≤ x^b ∧ ∀ p ∈ d.primeFactors,x^u ≤ (p:ℝ)
end H1Tail.WuGrid.Fixed
end
end
/- H1AWuMarkProvenance -/
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
def primeBoxRepresentations:List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | R :: tail => (R ×ˢ primeBoxRepresentations tail).image (fun a => a.1 :: a.2)
theorem sum_primeBoxRepresentations_cons (R:Finset ℕ) (tail:List (Finset ℕ))
    (f:List ℕ → ℝ) :
    (∑ r ∈ primeBoxRepresentations (R :: tail),f r) =
      ∑ p ∈ R, ∑ r ∈ primeBoxRepresentations tail,f (p :: r):=by
  rw [primeBoxRepresentations,sum_image,sum_product]
  intro a _ b _ h
  simpa [Prod.ext_iff] using h
namespace MarkState
noncomputable def appendPrimeBoxes (J:MarkState):List (Finset ℕ) → MarkState
  | [] => J
  | R :: tail => (J.extend R).appendPrimeBoxes tail
theorem appendPrimeBoxes_sum (J:MarkState) (boxes:List (Finset ℕ)) (f:ℕ → ℝ) :
    (∑ d ∈ (J.appendPrimeBoxes boxes).support,(J.appendPrimeBoxes boxes).weight d * f d) =
      ∑ d ∈ J.support,J.weight d *
        ∑ p ∈ primeBoxRepresentations boxes,f (d*p.prod):=by
  induction boxes generalizing J with
  | nil => simp [appendPrimeBoxes,primeBoxRepresentations]
  | cons R tail ih =>
      rw [appendPrimeBoxes,ih,extend_sum]
      apply sum_congr rfl
      intro d hd
      rw [sum_primeBoxRepresentations_cons]
      congr 1
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro r hr
      simp only [List.prod_cons,mul_assoc]
theorem root_appendPrimeBoxes_sum (Q:Finset ℕ) (boxes:List (Finset ℕ)) (f:ℕ → ℝ) :
    let J:=(root Q).appendPrimeBoxes boxes
    (∑ d ∈ J.support,J.weight d*f d) =
      ∑ p ∈ primeBoxRepresentations (Q :: boxes),f p.prod:=by
  dsimp only
  rw [appendPrimeBoxes_sum,sum_primeBoxRepresentations_cons]
  simp [root,List.prod_cons]
end MarkState
end H1AWu
end
/- H1WuRootMarks -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Uniform
def bottom (x a:ℝ):=max (x^a) ((2*x)^(1/3:ℝ))
theorem box_interval : ∀ {x a b:ℝ} (hx:1 < x) (hb:b ≤ 2/5),box x a b = (Ioc ⌊bottom x a⌋₊ ⌊x^b⌋₊).filter Nat.Prime := by
  intro x a b hx hb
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
theorem box_marks {x a b u:ℝ} (hx:1 < x) (hb:b ≤ 2/5) (hu:u ≤ a) :
    Marks x u b (MarkState.root (box x a b)):=by
  intro d hd
  change d ∈ box x a b at hd
  rw [box_interval hx hb,mem_filter,mem_Ioc] at hd
  have hx₀:=zero_lt_one.trans hx
  have hbot:0 ≤ bottom x a:=le_max_of_le_left (rpow_nonneg hx₀.le _)
  refine ⟨hd.2.pos,(Nat.le_floor_iff (rpow_nonneg hx₀.le _)).mp hd.1.2,?_⟩
  intro p hp
  rw [hd.2.primeFactors,mem_singleton] at hp
  subst p
  exact (rpow_le_rpow_of_exponent_le hx.le hu).trans
    ((le_max_left _ _).trans ((Nat.floor_lt hbot).mp hd.1.1).le)
end H1Tail.Uniform
end
end
/- H1WuFamilies -/
section
noncomputable section
open Filter Finset Real H1AWu H1ShellCounts H1Transfer TwinH2
open scoped Topology Interval
namespace H1Tail.Flow
structure State where
  marks:ℝ → MarkState
  e:ℝ
  pos:0 < e
namespace State
def mass (P:State) (x:ℝ):=(P.marks x).scaledMass (Uniform.scale x) P.e
def count (P:State) (s x:ℝ):=(P.marks x).sifted x (x^(P.e/s))
section
theorem positive (hpInputs:WuPacketInputs) (P:State):Positive P.mass:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hc:0 ≤ twinEulerConstant :=
    (by norm_num:(0:ℝ) ≤ 1/2).trans (TwinH2.Iwaniec.twinEulerConstant_half hpInputs)
  apply (P.marks x).scaledMass_nonneg _ P.pos.le
  unfold Uniform.scale countScale
  positivity
end
theorem count_mono (P:State) {s t x:ℝ} (hx:1 < x) (hs:0 < s) (hst:s ≤ t) :
    P.count s x ≤ P.count t x:=by
  have hz:x^(P.e/t) ≤ x^(P.e/s) :=
    rpow_le_rpow_of_exponent_le hx.le (div_le_div_of_nonneg_left P.pos.le hs hst)
  unfold count
  rw [MarkState.buchstab_difference _ hz]
  exact sub_le_self _ (MarkState.children_nonneg ..)
end State
end H1Tail.Flow
end
end
/- H1WuMeshUpdate -/
section
noncomputable section
open Filter Finset Real Set H1AWu H1ShellCounts H1Transfer TwinH2
open scoped Topology Interval
namespace H1Tail.Flow
def upperBase (t:ℝ):=t*WuGrid.U t/2
def lowerBase (t:ℝ):=t*WuGrid.V t/2
end H1Tail.Flow
end
end
/- H1WuBuchstabStep -/
section
noncomputable section
open Filter Real MeasureTheory Set H1AWu
open scoped Interval Topology
namespace H1Tail.Flow
namespace State
def Improved (P:State) (upper:Bool) (s g:ℝ):Prop :=
  if upper then Upper P.mass (P.count s) (upperBase s-g)
  else Lower P.mass (P.count s) (lowerBase s+g)
theorem improved_upper (P:State) (s g:ℝ) :
    P.Improved true s g ↔ Upper P.mass (P.count s) (upperBase s-g):=Iff.rfl
theorem improved_lower (P:State) (s g:ℝ) :
    P.Improved false s g ↔ Lower P.mass (P.count s) (lowerBase s+g):=Iff.rfl
theorem early_upper {P:State} {s t g:ℝ} (hs:0 < s) (hst:s ≤ t) (ht:t ≤ 3)
    (h:P.Improved true t g):P.Improved true s g:=by
  rw [improved_upper,upperBase,WuGrid.U_initial (hs.trans_le hst) ht] at h
  rw [improved_upper,upperBase,WuGrid.U_initial hs (hst.trans ht)]
  apply Lower.mono h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact neg_le_neg (P.count_mono hx hs hst)
end State
end H1Tail.Flow
end
end
/- H1WuChildRanges -/
section
noncomputable section
open Filter Real H1AWu
open scoped Topology
namespace H1Tail.Flow
def floorTime (u:Bool):ℝ:=if u then 1 else 2
namespace State
def AllTimes (P:State) (u:Bool) (s g:ℝ):Prop :=
  ∀ t,floorTime u ≤ t → t ≤ s → P.Improved u t g
def Plain (P:State):Prop := ∀ u,P.AllTimes u 7 0
end State
end H1Tail.Flow
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
def small:ℝ:=1/(2:ℝ)^170
def reserve (k:ℕ):ℝ:=1/(8*(2:ℝ)^k)
theorem small_pos:0 < small:=by unfold small; positivity
structure Band where
  a:ℝ
  b:ℝ
  lo:1/3 ≤ a
  lt:a < b
  hi:b ≤ 2/5
  narrow:b-a ≤ 1/100000000
structure Axis where
  l:ℝ
  r:ℝ
  lower:small ≤ l
  order:l ≤ r
  width:r-l ≤ meshWidth
def Axis.box (I:Axis) (x:ℝ):=switchingPrimes (x^I.l) (x^I.r)
abbrev Chain:=List Axis
def boxes (T:Chain) (x:ℝ):=T.map fun I => I.box x
def ends (T:Chain):=T.map Axis.r
def cost (T:Chain):=(ends T).sum
theorem cost_nonneg (T:Chain):0 ≤ cost T:=by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨I,_,rfl⟩:=List.mem_map.mp hb
  exact (small_pos.le.trans I.lower).trans I.order
namespace Band
def marks (A:Band) (T:Chain) (x:ℝ) :=
  (MarkState.root (Uniform.box x A.a A.b)).appendPrimeBoxes (boxes T x)
def level (A:Band) (T:Chain):=Uniform.level A.a-cost T
def Allowed (A:Band) (T:Chain):Prop :=
  SquarePrefixes id (Uniform.level A.a) (ends T) ∧ reserve T.length ≤ A.level T
def AtDepth (A:Band) (k:ℕ) (P:State):Prop :=
  ∃ T:Chain,T.length = k ∧ A.Allowed T ∧ P.marks = A.marks T ∧ P.e = A.level T
theorem support (A:Band) (T:Chain) {x:ℝ} (hx:1 < x) :
    Marks x small (A.b+cost T) (A.marks T x):=by
  have hu:small ≤ A.a:=(by norm_num [small]:small ≤ 1/3).trans A.lo
  unfold marks
  generalize hJ:MarkState.root (Uniform.box x A.a A.b) = J
  have h:Marks x small A.b J:=hJ ▸ Uniform.box_marks hx A.hi hu
  clear hJ
  suffices ∀ (b:ℝ) (J:MarkState),Marks x small b J →
      Marks x small (b+cost T) (J.appendPrimeBoxes (boxes T x)) from this _ _ h
  clear h J
  induction T with
  | nil => simp [boxes,cost,ends,MarkState.appendPrimeBoxes]
  | cons I T ih =>
    intro b J h
    have hh:Marks x small (b+I.r) (J.extend (I.box x)):=by
      intro d hd
      obtain ⟨⟨m,p⟩,hmp,rfl⟩:=mem_image.mp hd
      obtain ⟨hm,hp⟩:=mem_product.mp hmp
      obtain ⟨hm₀,hmx,hfm⟩:=h m hm
      obtain ⟨hpr,_,hpl,hpu⟩:=mem_switchingPrimes.mp hp
      refine ⟨Nat.mul_pos hm₀ hpr.pos,?_,?_⟩
      · rw [Nat.cast_mul,rpow_add (zero_lt_one.trans hx)]
        exact mul_le_mul hmx hpu.le (Nat.cast_nonneg _) (by positivity)
      · intro q hq
        rw [Nat.primeFactors_mul hm₀.ne' hpr.ne_zero,hpr.primeFactors,mem_union,mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hfm q hq
        exact (rpow_le_rpow_of_exponent_le hx.le I.lower).trans hpl
    simpa only [cost,ends,boxes,List.map_cons,List.sum_cons,add_assoc,MarkState.appendPrimeBoxes]
      using ih (b+I.r) _ hh
theorem parameters (A:Band) (T:Chain) :
    A.level T ≤ 1 ∧ 3*A.level T ≤ 1-(A.b+cost T):=by
  unfold level Uniform.level
  constructor <;> linarith only [A.lo,A.narrow,cost_nonneg T]
end Band
end H1Tail.Flow
end
end
/- H1WuOverlappingBoxes -/
section
noncomputable section
open Finset ArithmeticFunction Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
theorem large_divisors {x u:ℝ} {R:Finset ℕ} (hx:1 < x) (hu:0 < u)
    (hR : ∀ p ∈ R,x^u ≤ (p:ℝ)) {m:ℕ} (hm:0 < m) (hmx:(m:ℝ) ≤ x^2) :
    ((m.primeFactors ∩ R).card:ℝ) ≤ 2/u:=by
  let S:=m.primeFactors ∩ R
  have hd:S.prod id ∣ m:=(prod_dvd_prod_of_subset S m.primeFactors id
    (inter_subset_left)).trans (Nat.prod_primeFactors_dvd m)
  have hx₀:=(zero_lt_one.trans hx).le
  have hp:(x^u)^S.card ≤ x^2:=calc
    _ = ∏ _ ∈ S,x^u:=(prod_const _).symm
    _ ≤ ∏ p ∈ S,(p:ℝ):=prod_le_prod (fun _ _ => rpow_nonneg hx₀ _)
      (fun p hp => hR p (mem_inter.mp hp).2)
    _ ≤ (m:ℝ):=by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hm hd)
    _ ≤ _ := hmx
  rw [← rpow_natCast,← rpow_mul hx₀,← rpow_two] at hp
  rw [le_div_iff₀ hu,mul_comm]
  exact (rpow_le_rpow_left_iff hx).mp hp
theorem prime_fiber (R:Finset ℕ) (f:ArithmeticFunction ℝ) (m:ℕ) :
    ((primeBox R:ArithmeticFunction ℝ)*f) m =
      ∑ p ∈ m.primeFactors ∩ R,f (m/p):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal
    (fun p q => (primeBox R:ArithmeticFunction ℝ) p*f q)]
  let S:=m.primeFactors ∩ R
  have hsub:S ⊆ m.divisors:=by
    intro p hp
    obtain ⟨_,hd,hm⟩:=Nat.mem_primeFactors.mp (mem_inter.mp hp).1
    exact Nat.mem_divisors.mpr ⟨hd,hm⟩
  have heq:(∑ p ∈ S,(primeBox R:ArithmeticFunction ℝ) p*f (m/p)) =
      ∑ p ∈ m.divisors,(primeBox R:ArithmeticFunction ℝ) p*f (m/p):=by
    apply sum_subset hsub
    intro p hp hp'
    have h : ¬(p ∈ R ∧ p.Prime):=fun h => hp' (mem_inter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨h.2,(Nat.mem_divisors.mp hp).1,(Nat.mem_divisors.mp hp).2⟩,h.1⟩)
    simp [primeBox_apply,h]
  rw [← heq]
  refine sum_congr rfl ?_
  intro p hp
  have h:=mem_inter.mp hp
  simp [primeBox_apply,h.2,Nat.prime_of_mem_primeFactors h.1]
def attach (u:ℝ) (R:Finset ℕ) (f:ArithmeticFunction ℝ) :=
  (u/2) • ((primeBox R:ArithmeticFunction ℝ)*f)
theorem attach_bounded {x u D:ℝ} {R:Finset ℕ} {f:ArithmeticFunction ℝ}
    (hx:1 < x) (hu:0 < u) (hR : ∀ p ∈ R,x^u ≤ (p:ℝ)) (hf:BoundedOne f)
    (hcap:SupportedAt ((primeBox R:ArithmeticFunction ℝ)*f) D) (hDx:D ≤ x^2) :
    BoundedOne (attach u R f):=by
  intro m
  change |(u/2)*(((primeBox R:ArithmeticFunction ℝ)*f) m)| ≤ 1
  by_cases hz:((primeBox R:ArithmeticFunction ℝ)*f) m = 0
  · rw [hz,mul_zero,abs_zero]; exact zero_le_one
  have hm:0 < m:=Nat.pos_of_ne_zero (fun he => hz (by simp [he]))
  have hcard:=large_divisors hx hu hR hm ((hcap m hz).trans hDx)
  have hb : |((primeBox R:ArithmeticFunction ℝ)*f) m| ≤ 2/u:=by
    rw [prime_fiber]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun p (_ : p ∈ m.primeFactors ∩ R) => hf (m/p))).trans ?_)
    simpa using hcard
  rw [abs_mul,abs_of_pos (half_pos hu)]
  exact (mul_le_mul_of_nonneg_left hb (half_pos hu).le).trans_eq (by field_simp)
theorem attach_wellFactorable {x u U Q:ℝ} {R:Finset ℕ} {f:ArithmeticFunction ℝ}
    (hx:1 < x) (hu:0 < u) (hU:1 ≤ U) (hUQ:U^2 ≤ Q) (hQx:Q ≤ x^2)
    (hR : ∀ p ∈ R,x^u ≤ (p:ℝ)) (hR' : ∀ p ∈ R,(p:ℝ) ≤ U)
    (hf:WellFactorable f (Q/U)):WellFactorable (attach u R f) Q:=by
  have hU₀:=zero_lt_one.trans_le hU
  have hQ:1 ≤ Q:=(one_le_pow₀ hU).trans hUQ
  have step (D:ℝ) (hD:D ≤ Q) (g:ArithmeticFunction ℝ)
      (hb:BoundedOne g) (hs:SupportedAt g (D/U)) :
      BoundedOne (attach u R g) ∧ SupportedAt (attach u R g) D:=by
    have h:=supportedAt_mul (primeBox_supportedAt R (fun p hp _ => hR' p hp)) hs hU₀.le
    rw [mul_div_cancel₀ _ hU₀.ne'] at h
    exact ⟨attach_bounded hx hu hR hb h (hD.trans hQx),supportedAt_smul _ h⟩
  obtain ⟨hb,hs⟩:=step Q le_rfl f hf.2.1 hf.2.2.1
  refine ⟨hQ,hb,hs,?_⟩
  intro A B hA hB hAB
  have hap:=zero_lt_one.trans_le hA
  have hbp:=zero_lt_one.trans_le hB
  by_cases hua:U ≤ A
  · obtain ⟨g,h,hg,hg',hh,hh',hgh⟩:=hf.2.2.2 (A/U) B
      ((one_le_div hU₀).mpr hua) hB (by rw [div_mul_eq_mul_div,hAB])
    obtain ⟨hb',hs'⟩:=step A ((le_mul_of_one_le_right hap.le hB).trans_eq hAB) g hg hg'
    refine ⟨attach u R g,h,hb',hs',hh,hh',?_⟩
    rw [hgh,attach,attach,smul_mul_assoc,mul_assoc]
  · have hub:U ≤ B:=by
      by_contra! h
      have hlt:=mul_lt_mul_of_pos_right (lt_of_not_ge hua) hbp
      have hh:=hlt.trans (mul_lt_mul_of_pos_left h hU₀)
      rw [hAB,← pow_two] at hh
      exact hh.not_ge hUQ
    obtain ⟨g,h,hg,hg',hh,hh',hgh⟩:=hf.2.2.2 A (B/U)
      hA ((one_le_div hU₀).mpr hub) (by rw [← mul_div_assoc,hAB])
    obtain ⟨hb',hs'⟩:=step B ((le_mul_of_one_le_left hbp.le hA).trans_eq hAB) h hh hh'
    refine ⟨g,attach u R h,hg,hg',hb',hs',?_⟩
    rw [hgh,attach,attach,mul_smul_comm,mul_left_comm]
end H1Tail.Flow
end
end
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def folded (x:ℝ) (f:ArithmeticFunction ℝ):Chain → ArithmeticFunction ℝ
  | [] => f
  | I :: T => attach small (I.box x) (folded x f T)
theorem Axis.bounds {x:ℝ} (hx:1 < x) (I:Axis) {p:ℕ} (hp:p ∈ I.box x) :
    p.Prime ∧ 2 < p ∧ x^small ≤ (p:ℝ) ∧ (p:ℝ) ≤ x^I.r:=by
  obtain ⟨h,h₂,hl,hr⟩:=mem_switchingPrimes.mp hp
  exact ⟨h,h₂,(rpow_le_rpow_of_exponent_le hx.le I.lower).trans hl,hr.le⟩
theorem cons_cost (I:Axis) (T:Chain) (d:ℝ) :
    d-cost (I :: T) = d-I.r-cost T:=by
  simp only [cost,ends,List.map_cons,List.sum_cons,sub_sub]
theorem folded_wf {x:ℝ} (hx:1 < x) (T:Chain) {d:ℝ}
    (hd:d ≤ 2) (hs:SquarePrefixes id d (ends T))
    {f:ArithmeticFunction ℝ} (hf:WellFactorable f (x^(d-cost T))) :
    WellFactorable (folded x f T) (x^d):=by
  induction T generalizing d with
  | nil => simpa [folded,cost,ends] using hf
  | cons I T ih =>
    rw [cons_cost] at hf
    have hr:=(small_pos.trans_le I.lower).trans_le I.order
    have hx₀:=zero_lt_one.trans hx
    have hh:2*I.r ≤ d:=hs.1
    have hu:(x^I.r)^2 ≤ x^d:=by
      rw [pow_two,← rpow_add hx₀]
      exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hh])
    rw [folded]
    apply attach_wellFactorable hx small_pos (one_le_rpow hx.le hr.le) hu
      (by rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le hx.le hd)
      (fun p hp => (I.bounds hx hp).2.2.1) (fun p hp => (I.bounds hx hp).2.2.2)
    rw [← rpow_sub hx₀]
    exact ih (by linarith only [hd,hr]) hs.2 hf
def OddSupport (f:ArithmeticFunction ℝ):Prop :=
  ∃ P:Finset ℕ,2 ∉ P ∧ PrimeSupported P f
theorem folded_odd {x:ℝ} (hx:1 < x) (T:Chain) {f:ArithmeticFunction ℝ}
    (hf:OddSupport f):OddSupport (folded x f T):=by
  induction T with
  | nil => exact hf
  | cons I T ih =>
    obtain ⟨P,hP,hf'⟩:=ih
    have hR:2 ∉ I.box x:=fun h => (lt_irrefl 2) (I.bounds hx h).2.1
    exact ⟨I.box x ∪ P,fun h => (mem_union.mp h).elim hR hP,
      primeSupported_smul (primeSupported_mul (primeBox_primeSupported _) hf') _⟩
end H1Tail.Flow
end
end
/- H1WuFoldSum -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
theorem sum_box_product {R:Finset ℕ} {V D:ℝ}
    {f:ArithmeticFunction ℝ} (hV:0 ≤ V) (hD:0 ≤ D)
    (hR : ∀ r ∈ R,r.Prime ∧ (r:ℝ) ≤ V) (hf:SupportedAt f D) (g:ℕ → ℝ) :
    (∑ r ∈ R, ∑ d ∈ Icc 1 ⌊D⌋₊, f d * g (r*d)) =
      ∑ n ∈ Icc 1 ⌊V*D⌋₊, (primeBox R*f) n * g n:=by
  classical
  let T:=R ×ˢ Icc 1 ⌊D⌋₊
  let product (a:ℕ × ℕ):=a.1*a.2
  have hm (a:ℕ × ℕ) (ha:a ∈ T):product a ∈ Icc 1 ⌊V*D⌋₊ := by
    obtain ⟨hr,hd⟩:=mem_product.mp ha
    obtain ⟨hd₁,hd₂⟩:=mem_Icc.mp hd
    have hr':=hR a.1 hr
    apply mem_Icc.mpr
    refine ⟨Nat.mul_pos hr'.1.pos hd₁,Nat.le_floor ?_⟩
    change ((a.1*a.2:ℕ):ℝ) ≤ V*D
    rw [Nat.cast_mul]
    exact mul_le_mul hr'.2 ((Nat.le_floor_iff hD).mp hd₂) (Nat.cast_nonneg _) hV
  have hcoef (n:ℕ) (hn:n ∈ Icc 1 ⌊V*D⌋₊) :
      (primeBox R*f) n = ∑ a ∈ T.filter (fun a => product a = n),f a.2:=by
    have hn₀:n ≠ 0:=Nat.ne_of_gt (mem_Icc.mp hn).1
    rw [mul_apply]
    let F:=T.filter (fun a => product a = n)
    have hsub:F ⊆ n.divisorsAntidiagonal:=fun a ha =>
      Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ha).2,hn₀⟩
    calc
      _ = ∑ a ∈ F,primeBox R a.1 * f a.2:=by
        symm
        apply sum_subset hsub
        intro a ha hnot
        by_contra hne
        obtain ⟨hr,hd⟩:=mul_ne_zero_iff.mp hne
        have hr':a.1 ∈ R:=by
          by_contra h
          exact hr (by simp [primeBox_apply,h])
        obtain ⟨he, _⟩:=Nat.mem_divisorsAntidiagonal.mp ha
        have hprod:a.1*a.2 ≠ 0:=he.symm ▸ hn₀
        have hd₁:=Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hprod).2
        exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hr',
          mem_Icc.mpr ⟨hd₁,Nat.le_floor (hf _ hd)⟩⟩,he⟩)
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        have hr:=(mem_product.mp (mem_filter.mp ha).1).1
        simp [primeBox_apply,hr,(hR _ hr).1]
  calc
    _ = ∑ a ∈ T,f a.2 * g (product a):=by rw [sum_product]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hm]
      apply sum_congr rfl
      intro n hn
      rw [hcoef n hn,sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2]
def pairing (D:ℝ) (f:ArithmeticFunction ℝ) (g:ℕ → ℝ):ℝ :=
  ∑ n ∈ Icc 1 ⌊D⌋₊, f n * g n
theorem pairing_attach {x d:ℝ} (hx:1 < x) (I:Axis) {f:ArithmeticFunction ℝ}
    (hf:SupportedAt f (x^(d-I.r))) (g:ℕ → ℝ) :
    pairing (x^d) (attach small (I.box x) f) g =
      (small/2) * ∑ p ∈ I.box x,pairing (x^(d-I.r)) f (fun n => g (p*n)):=by
  have hx₀:=zero_lt_one.trans hx
  have h:=sum_box_product (rpow_nonneg hx₀.le I.r) (rpow_nonneg hx₀.le _)
    (R:=I.box x) (fun p hp => ⟨(I.bounds hx hp).1,(I.bounds hx hp).2.2.2⟩) hf g
  rw [← rpow_add hx₀,add_sub_cancel] at h
  unfold pairing
  rw [h,mul_sum]
  apply sum_congr rfl
  intro n hn
  change small/2 * ((primeBox (I.box x) * f) n) * g n = _
  rw [mul_assoc]
theorem pairing_folded {x:ℝ} (hx:1 < x) (T:Chain) {d:ℝ}
    (hd:d ≤ 2) (hs:SquarePrefixes id d (ends T))
    {f:ArithmeticFunction ℝ} (hf:WellFactorable f (x^(d-cost T))) (g:ℕ → ℝ) :
    pairing (x^d) (folded x f T) g = (small/2)^T.length *
      ∑ L ∈ primeBoxRepresentations (boxes T x),
        pairing (x^(d-cost T)) f (fun n => g (L.prod*n)):=by
  induction T generalizing d g with
  | nil => simp [folded,boxes,cost,ends,primeBoxRepresentations]
  | cons I T ih =>
    rw [cons_cost] at hf ⊢
    have hr:=(small_pos.trans_le I.lower).trans_le I.order
    have hd':d-I.r ≤ 2:=by linarith only [hd,hr]
    have hs':SquarePrefixes id (d-I.r) (ends T):=hs.2
    have hw:=folded_wf hx T hd' hs' hf
    rw [folded,pairing_attach hx I hw.2.2.1,List.length_cons,pow_succ',
      show boxes (I :: T) x = I.box x :: boxes T x from rfl,
      sum_primeBoxRepresentations_cons,mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro p hp
    rw [ih hd' hs' hf]
    simp only [List.prod_cons,mul_assoc]
def firstSum (A:Band) (x:ℝ) (f:ArithmeticFunction ℝ):ℝ :=
  ∑ q ∈ Uniform.box x A.a A.b,pairing (x^(Uniform.level A.a)) f
    (fun n => shellPrimeDiscrepancy x (q*n))
end H1Tail.Flow
end
end
/- H1WuOrdinaryPair -/
section
noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1AWu
open H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Flow
def Large (x u:ℝ) (m:ℕ):=0 < m ∧ (m:ℝ) ≤ x^2 ∧ ∀ p ∈ m.primeFactors,x^u ≤ (p:ℝ)
end H1Tail.Flow
end
end
/- H1WuPathMass -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts
open H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
def Substantial (J:ℝ → MarkState):Prop :=
  ∃ c > (0:ℝ), ∀ᶠ x:ℝ in atTop,c ≤ (J x).reciprocalMass
def EmptySupport (J:ℝ → MarkState):Prop := ∀ x,(J x).support = ∅
section
private theorem prime_mass (hpInputs:WuPacketInputs) {a b:ℝ} (ha:0 < a) (hab:a < b) :
    ∃ c > (0:ℝ), ∀ᶠ x:ℝ in atTop,
      c ≤ ∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ):=by
  have hl:=log_pos ((one_lt_div ha).mpr hab)
  refine ⟨_,half_pos hl,?_⟩
  filter_upwards [eventually_switchingPrimes_reciprocal_rpow hpInputs ha (half_pos hl)] with x hx
  have h:=(abs_le.mp (hx _ _ le_rfl hab.le)).1
  linarith only [h]
end
section
theorem Band.initial_mass (hpInputs:WuPacketInputs) (A:Band) :
    Substantial (fun x => MarkState.root (Uniform.box x A.a A.b)):=by
  let u:=(A.a+A.b)/2
  have hau:A.a < u:=by unfold u; linarith only [A.lt]
  have hub:u < A.b:=by unfold u; linarith only [A.lt]
  have hlow:1/3 < u:=A.lo.trans_lt hau
  have hu:0 < u:=by linarith
  obtain ⟨c,hc,hM⟩:=prime_mass hpInputs hu hub
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),hM,
    (tendsto_rpow_atTop (by linarith:0 < u-1/3)).eventually_gt_atTop ((2:ℝ)^(1/3:ℝ))]
    with x hx hm hlarge
  have hx₀:=zero_lt_one.trans hx
  have hb:Uniform.bottom x A.a < x^u:=by
    unfold Uniform.bottom
    apply max_lt (rpow_lt_rpow_of_exponent_lt hx hau)
    rw [mul_rpow (by norm_num:(0:ℝ) ≤ 2) hx₀.le]
    exact (mul_lt_mul_of_pos_right hlarge (rpow_pos_of_pos hx₀ (1/3:ℝ))).trans_eq
      (by rw [← rpow_add hx₀,sub_add_cancel])
  have hbot:0 ≤ Uniform.bottom x A.a:=le_max_of_le_left (rpow_nonneg hx₀.le _)
  have hsub:switchingPrimes (x^u) (x^A.b) ⊆ Uniform.box x A.a A.b:=by
    intro p hp
    obtain ⟨hpr,_,hpl,hpu⟩:=mem_switchingPrimes.mp hp
    rw [Uniform.box_interval hx A.hi]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hbot).mpr (hb.trans_le hpl),
      Nat.le_floor hpu.le⟩,hpr⟩
  simp only [MarkState.reciprocalMass,MarkState.root,one_mul]
  exact hm.trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
end
section
theorem path_mass (hpInputs:WuPacketInputs) (T:Chain) (J:ℝ → MarkState) (h:Substantial J ∨ EmptySupport J) :
    let L:=fun x => (J x).appendPrimeBoxes (boxes T x)
    Substantial L ∨ EmptySupport L:=by
  induction T generalizing J with
  | nil => exact h
  | cons I T ih =>
    apply ih (fun x => (J x).extend (I.box x))
    rcases h with h | h
    · rcases I.order.eq_or_lt with he | hi
      · right
        intro x
        have hempty:I.box x = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          obtain ⟨_,_,hl,hr⟩:=mem_switchingPrimes.mp hp
          rw [he] at hl
          exact hr.not_ge hl
        simp [MarkState.extend,hempty]
      left
      obtain ⟨a,ha,hA⟩:=h
      obtain ⟨b,hb,hB⟩:=prime_mass hpInputs (small_pos.trans_le I.lower) hi
      refine ⟨a*b,mul_pos ha hb,?_⟩
      filter_upwards [hA,hB] with x h₁ h₂
      rw [MarkState.extend_reciprocalMass]
      exact mul_le_mul h₁ h₂ hb.le (J x).reciprocalMass_nonneg
    · right
      intro x
      simp [MarkState.extend,h x]
end
section
theorem Band.mass_cases (hpInputs:WuPacketInputs) (A:Band) (T:Chain) :
    Substantial (A.marks T) ∨ EmptySupport (A.marks T) :=
  path_mass hpInputs T _ (.inl (Band.initial_mass hpInputs A))
end
section
theorem State.absolute_mass (hpInputs:WuPacketInputs) {P:State} (h:Substantial P.marks) (he:P.e ≤ 1) :
    ∃ c > (0:ℝ), ∀ᶠ x in atTop,c*countScale x ≤ P.mass x:=by
  obtain ⟨c,hc,hm⟩:=h
  refine ⟨c,hc,?_⟩
  filter_upwards [hm,eventually_gt_atTop (0:ℝ)] with x hM hx
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hM (div_nonneg hx.le (sq_nonneg _))).trans
    (count_le_mass hpInputs (P.marks x) hx.le P.pos he)
end
theorem State.empty_plain {P:State} (h:EmptySupport P.marks):P.Plain:=by
  intro u s _ _
  cases u
  · rw [improved_lower]
    intro δ _
    filter_upwards with x
    simp [count,mass,MarkState.sifted,MarkState.scaledMass,MarkState.reciprocalMass,h x]
  · rw [improved_upper,Upper]
    intro δ _
    filter_upwards with x
    simp [count,mass,MarkState.sifted,MarkState.scaledMass,MarkState.reciprocalMass,h x]
end H1Tail.Flow
end
end
/- H1WuTailDistribution -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
namespace Band
theorem support_large {A:Band} {T:Chain} {P:State}
    (hm:P.marks = A.marks T) (he:P.e = A.level T) :
    ∀ᶠ x in atTop, ∀ m ∈ (P.marks x).support,Large x small m:=by
  have hlevel:0 < A.level T:=he ▸ P.pos
  have hb:A.b+cost T ≤ 2:=by linarith only [(A.parameters T).2,hlevel]
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [hm]
  intro m h
  obtain ⟨hm₀,hmx,hf⟩:=A.support T hx m h
  refine ⟨hm₀,hmx.trans ?_,hf⟩
  rw [← rpow_two]
  exact rpow_le_rpow_of_exponent_le hx.le hb
end Band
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
def κ:ℝ:=1/2000000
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
def slack:ℝ:=κ/10
def gap:ℝ:=2*(slack/100)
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
def ChenRough (Y:ℝ) (g:ArithmeticFunction ℝ):Prop :=
  ∀ r,g r ≠ 0 → ∀ p ∈ r.primeFactors,Y ≤ (p:ℝ)
def ChenRoughSplit (Q R Y:ℝ) (w:ArithmeticFunction ℝ):Prop :=
  ∃ f g:ArithmeticFunction ℝ,BoundedOne f ∧ SupportedAt f Q ∧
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
def pad:ℝ:=gap/2
theorem pad_range:0 < pad ∧ pad < 1/8:=by norm_num [pad,gap,slack,κ]
def Rich (x d η:ℝ) (f:ArithmeticFunction ℝ):Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) d,ChenRoughSplit (x^(u+pad)) (x^(d-u)) (x^η) f
theorem rough_attach {x η:ℝ} (hx:1 < x) (hη:η ≤ small) (I:Axis)
    {f:ArithmeticFunction ℝ} (hf:ChenRough (x^η) f) :
    ChenRough (x^η) (attach small (I.box x) f):=by
  intro n hn p hp
  change (small/2)*(((primeBox (I.box x):ArithmeticFunction ℝ)*f) n) ≠ 0 at hn
  have hs:=(mul_ne_zero_iff.mp hn).2
  rw [prime_fiber] at hs
  obtain ⟨q,hq,hf'⟩:=exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨hq',hqI⟩:=mem_inter.mp hq
  have hqP:=(I.bounds hx hqI).1
  have hpP:=Nat.prime_of_mem_primeFactors hp
  have hd:p ∣ q*(n/q):=by
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hq').2.1]
    exact (Nat.mem_primeFactors.mp hp).2.1
  rcases hpP.dvd_mul.mp hd with h | h
  · have he:=((Nat.dvd_prime hqP).mp h).resolve_left hpP.ne_one
    exact he.symm ▸ ((rpow_le_rpow_of_exponent_le hx.le hη).trans (I.bounds hx hqI).2.2.1)
  · exact hf _ hf' p (Nat.mem_primeFactors.mpr ⟨hpP,h,fun he => hf' (by rw [he]; simp)⟩)
theorem attach_step {x u:ℝ} (hx:1 < x) (hu:u ≤ 2) (I:Axis)
    {f:ArithmeticFunction ℝ} (hf:BoundedOne f) (hs:SupportedAt f (x^(u-I.r))) :
    BoundedOne (attach small (I.box x) f) ∧ SupportedAt (attach small (I.box x) f) (x^u):=by
  have hx₀:=zero_lt_one.trans hx
  have h:=supportedAt_mul (primeBox_supportedAt (I.box x)
    (fun p hp _ => (I.bounds hx hp).2.2.2)) hs (rpow_nonneg hx₀.le I.r)
  rw [← rpow_add hx₀,add_sub_cancel] at h
  refine ⟨attach_bounded hx small_pos (fun p hp => (I.bounds hx hp).2.2.1) hf h ?_,
    supportedAt_smul _ h⟩
  rw [← rpow_two]
  exact rpow_le_rpow_of_exponent_le hx.le hu
theorem rich_folded {x d η:ℝ} (hx:1 < x) (hd:d ≤ 1) (hη:η ≤ small)
    (T:Chain) (hs:SquarePrefixes id d (ends T))
    {f:ArithmeticFunction ℝ} (hf:Rich x (d-cost T) η f) :
    Rich x d η (folded x f T):=by
  induction T generalizing d with
  | nil => simpa [folded,cost,ends] using hf
  | cons I T ih =>
    rw [cons_cost] at hf
    have hr:=(small_pos.trans_le I.lower).trans_le I.order
    have hsq:2*I.r ≤ d:=hs.1
    have h:=ih (d:=d-I.r) (by linarith only [hd,hr]) hs.2 hf
    intro u hu
    rw [folded]
    by_cases hm:I.r ≤ u
    · obtain ⟨a,b,ha,ha',hb,hb',hy,he⟩:=h (u-I.r)
        ⟨sub_nonneg.mpr hm,by linarith only [hu.2]⟩
      rw [show u-I.r+pad = u+pad-I.r by ring] at ha'
      rw [show d-I.r-(u-I.r) = d-u by ring] at hb'
      obtain ⟨h₁,h₂⟩:=attach_step hx
        (show u+pad ≤ 2 by linarith only [hu.2,hd,pad_range.2]) I ha ha'
      refine ⟨attach small (I.box x) a,b,h₁,h₂,hb,hb',hy,?_⟩
      rw [he,attach,attach,smul_mul_assoc,mul_assoc]
    · obtain ⟨a,b,ha,ha',hb,hb',hy,he⟩:=h u ⟨hu.1,by linarith only [hsq,hm]⟩
      rw [show d-I.r-u = d-u-I.r by ring] at hb'
      obtain ⟨h₁,h₂⟩:=attach_step hx (show d-u ≤ 2 by linarith only [hu.1,hd]) I hb hb'
      refine ⟨a,attach small (I.box x) b,ha,ha',h₁,h₂,rough_attach hx hη I hy,?_⟩
      rw [he,attach,attach,mul_smul_comm,mul_left_comm]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideReturn -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
open H1AWu H1ShellCounts TwinH2
namespace H1Tail.Flow
open PrimeBox.Two
def RichFirst (A:Band) (η:ℝ):Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ f:ArithmeticFunction ℝ,
    WellFactorable f (x^(Uniform.level A.a)) → OddSupport f → Rich x (Uniform.level A.a) η f →
      |firstSum A x f| ≤ δ*countScale x
end H1Tail.Flow
open H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox
end
end

end

noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1AWu
open H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology Classical
namespace H1Tail.Flow
open PrimeBox.Two

def richTest (x d η:ℝ) (w:ArithmeticFunction ℝ):Prop :=
  WellFactorable w (x^d) ∧ OddSupport w ∧ Rich x d η w

def testSum (x d:ℝ) (w:ArithmeticFunction ℝ) (m:ℕ):ℝ :=
  ∑ n ∈ Icc 1 ⌊x^d⌋₊, w n * shellPrimeDiscrepancy x (m*n)

def pointAt (d:ℝ):Prop :=
  ∀ s > (2:ℝ), ∀ δ > (0:ℝ),
    ∃ η > (0:ℝ),η ≤ small ∧ ∃ K:ℕ, ∀ᶠ x:ℝ in atTop, ∀ b:Bool,
    let r:=if b then (-1:ℝ) else 1
    let a:=if b then lowerBase s else upperBase s
    ∃ T:Finset (List ℕ), ∃ f:List ℕ → ArithmeticFunction ℝ,T.card ≤ K ∧
      (∀ i ∈ T,richTest x d η (f i)) ∧
      ∀ m:ℕ,Large x small m →
        r*markedSifted x (x^(d/s)) m ≤
          (r*a*(Uniform.scale x/d)+δ*countScale x)*(1/(m:ℝ))+
          r*(∑ i ∈ T,testSum x d (f i) m)

def controlsTests (P:State):Prop :=
  ∀ η > (0:ℝ),η ≤ small → ∀ δ > (0:ℝ), ∀ᶠ x:ℝ in atTop,
    ∀ w,richTest x P.e η w →
      |∑ m∈(P.marks x).support,(P.marks x).weight m * testSum x P.e w m| ≤ δ*P.mass x

set_option maxHeartbeats 1500000 in
theorem packet_at (hInputs:WuPacketInputs) {P:State} (packet:pointAt P.e) (he:P.e ≤ 1)
    (hsup : ∀ᶠ x in atTop, ∀ m ∈ (P.marks x).support,Large x small m)
    (hd:controlsTests P) {s:ℝ} (hs:2 < s) (b:Bool) (δ:ℝ) (hδ:0 < δ) :
    ∀ᶠ x in atTop,
      let r:=if b then (-1:ℝ) else 1
      let a:=if b then lowerBase s else upperBase s
      r*P.count s x ≤ (r*a+δ)*P.mass x:=by
  obtain ⟨η,hη,hη',K,hx⟩:=packet s hs _ (half_pos hδ)
  let Δ:=δ/2/((K:ℝ)+1)
  have hΔ:0 < Δ:=by unfold Δ; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),State.positive hInputs P,hsup,hx,hd η hη hη' Δ hΔ]
    with x hx0 hM hsup' hp hD
  let r:=if b then (-1:ℝ) else 1
  let a:=if b then lowerBase s else upperBase s
  let J:=P.marks x
  obtain ⟨T,f,hTK,hf,hbound⟩:=hp b
  have htest : |∑ m∈J.support,J.weight m*(∑ i∈T,testSum x P.e (f i) m)| ≤
      δ/2*P.mass x:=by
    simp only [mul_sum]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g:=fun _ => Δ*P.mass x) (fun i hi => hD _ (hf i hi))).trans ?_)
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hM
    have hn:(T.card:ℝ) ≤ (K:ℝ)+1:=(Nat.cast_le.mpr hTK).trans (by linarith)
    refine (mul_le_mul_of_nonneg_right hn hΔ.le).trans_eq ?_
    unfold Δ
    field_simp
  have hext:r*(∑ m∈J.support,J.weight m*(∑ i∈T,testSum x P.e (f i) m)) ≤
      δ/2*P.mass x:=by
    unfold r
    split
    · linarith only [(abs_le.mp htest).1]
    · simpa only [one_mul] using (abs_le.mp htest).2
  have hc:=mul_le_mul_of_nonneg_left (count_le_mass hInputs J hx0.le P.pos he) (half_pos hδ).le
  change δ/2*(countScale x*J.reciprocalMass) ≤ δ/2*P.mass x at hc
  let c:=r*a*(Uniform.scale x/P.e)+δ/2*countScale x
  have hsum:r*P.count s x ≤ c*J.reciprocalMass +
      r*(∑ m∈J.support,J.weight m*(∑ i∈T,testSum x P.e (f i) m)):=by
    change r*(∑ m∈J.support,J.weight m*markedSifted x (x^(P.e/s)) m) ≤ _
    rw [MarkState.reciprocalMass,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum ?_
    intro m hm
    convert mul_le_mul_of_nonneg_left (hbound m (hsup' _ hm)) (J.weight_nonneg _ hm)
      using 1 <;> simp only [r,a,c] <;> ring
  have hscale:(Uniform.scale x/P.e)*J.reciprocalMass = P.mass x:=rfl
  refine hsum.trans ((add_le_add le_rfl hext).trans ?_)
  change c*J.reciprocalMass + δ/2*P.mass x ≤ (r*a+δ)*P.mass x
  unfold c
  rw [add_mul,mul_assoc (r*a) _ _,hscale,mul_assoc (δ/2) _ _]
  linarith only [hc]

theorem plain_of_packet (hInputs:WuPacketInputs) {P:State} (packet:pointAt P.e) (he:P.e ≤ 1)
    (hsup : ∀ᶠ x in atTop, ∀ m ∈ (P.marks x).support,Large x small m)
    (hd:controlsTests P):P.Plain:=by
  have hupp (s:ℝ) (hs:2 < s):P.Improved true s 0:=by
    rw [State.improved_upper,sub_zero]
    apply upper_of_bound
    intro δ hδ
    simpa only [Bool.false_eq_true,if_false,one_mul] using packet_at hInputs packet he hsup hd hs false δ hδ
  intro v s hs hs'
  cases v
  · change 2 ≤ s at hs
    rw [State.improved_lower,add_zero]
    rcases hs.eq_or_lt with h | h
    · rw [lowerBase,V_initial h.ge,zero_div]
      refine (Lower.zero (State.positive hInputs P)).mono ?_
      filter_upwards with x
      unfold State.count MarkState.sifted
      exact sum_nonneg (fun m hm => mul_nonneg ((P.marks x).weight_nonneg m hm)
        (sequenceSifted_nonneg ..))
    intro δ hδ
    filter_upwards [packet_at hInputs packet he hsup hd h true δ hδ] with x hx
    simp only [if_true] at hx
    linarith only [hx]
  · rcases le_or_gt s 3 with h | h
    · exact State.early_upper (zero_lt_one.trans_le hs) h le_rfl (hupp 3 (by norm_num))
    exact hupp _ (by linarith)

end H1Tail.Flow
end

noncomputable section
open Finset Filter Real H1Transfer H1ShellCounts TwinH2 H1AWu
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Head.Pascadi
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology Classical
namespace H1Tail.Flow
open PrimeBox.Two

def firstControls (d:ℝ) (Q:ℝ → Finset ℕ):Prop :=
  ∀ η > (0:ℝ), ∀ ξ > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ f:ArithmeticFunction ℝ,
    WellFactorable f (x^d) → OddSupport f → Rich x d η f →
      |∑ q∈Q x,pairing (x^d) f (fun n => shellPrimeDiscrepancy x (q*n))| ≤ ξ*countScale x

set_option maxHeartbeats 1300000 in
theorem fold_controls (hInputs:WuPacketInputs) {P:State} {d:ℝ} {Q:ℝ → Finset ℕ} (T:Chain)
    (hd:d ≤ 1) (hs:SquarePrefixes id d (ends T))
    (hm:P.marks = fun x => (MarkState.root (Q x)).appendPrimeBoxes (boxes T x))
    (he:P.e = d - cost T) (hM:Substantial P.marks) (h:firstControls d Q) :
    controlsTests P:=by
  have h₁:P.e ≤ 1:=he.trans_le ((sub_le_self d (cost_nonneg T)).trans hd)
  have h₂:d ≤ 2:=hd.trans (by norm_num)
  obtain ⟨c,hc,hc'⟩:=State.absolute_mass hInputs hM h₁
  intro η hη hη' δ hδ
  have hnorm:=pow_pos (half_pos small_pos) T.length
  filter_upwards [eventually_gt_atTop (1:ℝ),hc',
    h η hη _ (mul_pos hnorm (mul_pos hδ hc))] with x hx hcc hctrl
  intro w hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcc hδ.le)
  rw [hm,he] 
  rw [he] at hw
  rw [MarkState.root_appendPrimeBoxes_sum]
  have hraw:=hctrl (folded x w T) (folded_wf hx T h₂ hs hw.1)
    (folded_odd hx T hw.2.1) (rich_folded hx hd hη' T hs hw.2.2)
  have hf :
      (∑ q∈Q x,pairing (x^d) (folded x w T) (fun n => shellPrimeDiscrepancy x (q*n))) =
      (small/2)^T.length * ∑ L ∈ primeBoxRepresentations (Q x :: boxes T x),
        testSum x (d-cost T) w L.prod:=by
    rw [sum_primeBoxRepresentations_cons,mul_sum]
    refine sum_congr rfl ?_
    intro q hq
    rw [pairing_folded hx T h₂ hs hw.1]
    simp only [List.prod_cons,mul_assoc,testSum,pairing]
  rw [hf,abs_mul,abs_of_pos hnorm,mul_assoc ((small/2)^T.length),
    mul_assoc δ c] at hraw
  exact le_of_mul_le_mul_left hraw hnorm


end H1Tail.Flow
end


/- Reconstruct the payment data for an actual panel from the list of its
   marked prime boxes. Products that coincide are counted with multiplicity. -/
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow H1Tail.WuGrid
open H1Head.Pascadi (SquarePrefixes)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology BigOperators Classical Interval
namespace H1Tail.Flow.FixedNumerical

abbrev Path:=List (ℝ × ℝ)
def unbox (T:Chain):Path:=T.map (fun I => (I.l,I.r))
def remainderLevel (A:Band) (T:Path):ℝ:=(Uniform.level A.a)-(T.map Prod.snd).sum
def goodPath (A:Band) (T:Path):Prop :=
  T.length ≤ 160 ∧ 1/(8*2^T.length) ≤ remainderLevel A T ∧
  (∀ p ∈ T,1/(2:ℝ)^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/(2:ℝ)^200) ∧
  ∀ S p R,T = S++(p::R) → 2*p.2 ≤ remainderLevel A S

def foldWeight (T:Path) (x:ℝ) (h:ℕ → ℝ):ℕ → ℝ :=
  T.foldr (fun p g n => ∑ r ∈ switchingPrimes (x^p.1) (x^p.2),g (n*r)) h
def literalBox (x a b:ℝ):Finset ℕ:=(Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)

private theorem box_data (x a b:ℝ):Uniform.box x a b = literalBox x a b:=by
  ext q
  simp only [literalBox,Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,
    chenAngle,one_mul,Finset.mem_filter,and_assoc]

def rawWeight (A:Band) (T:Path) (x:ℝ) (h:ℕ → ℝ):ℝ :=
  ∑ q ∈ literalBox x A.a A.b,foldWeight T x h q
def rawCount (A:Band) (T:Path) (x z:ℝ) (k:ℕ):ℝ :=
  rawWeight A T x (fun n => markedSifted x z (n*k))
def rawMass (A:Band) (T:Path) (x:ℝ):ℝ :=
  Uniform.scale x/remainderLevel A T * rawWeight A T x (fun n => 1/(n:ℝ))

theorem unbox_level (A:Band) (T:Chain) :
    remainderLevel A (unbox T) = A.level T:=by
  simp only [remainderLevel,unbox,List.map_map,Band.level,cost,ends,Function.comp_def]

theorem foldWeight_sum (T:Chain) (x:ℝ) (h:ℕ → ℝ) (J:MarkState) :
    (∑ n ∈ (J.appendPrimeBoxes (boxes T x)).support,
      (J.appendPrimeBoxes (boxes T x)).weight n * h n) =
    ∑ q ∈ J.support,J.weight q * foldWeight (unbox T) x h q:=by
  induction T generalizing J with
  | nil => rfl
  | cons I T ih =>
    change (∑ n ∈ ((J.extend (I.box x)).appendPrimeBoxes (boxes T x)).support,
      ((J.extend (I.box x)).appendPrimeBoxes (boxes T x)).weight n * h n) = _
    rw [ih]
    exact J.extend_sum (I.box x) (foldWeight (unbox T) x h)

theorem unbox_sum (A:Band) (T:Chain) (x:ℝ) (h:ℕ → ℝ) :
    rawWeight A (unbox T) x h =
      ∑ q ∈ (A.marks T x).support,(A.marks T x).weight q * h q:=by
  unfold Band.marks
  rw [foldWeight_sum]
  simp only [MarkState.root,one_mul,rawWeight,box_data]

theorem mass_eq {A:Band} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x:ℝ):rawMass A (unbox T) x = P.mass x:=by
  rw [rawMass,unbox_level,unbox_sum,State.mass,hm,he]
  rfl

theorem count_eq {A:Band} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x t:ℝ) :
    rawCount A (unbox T) x (x^(remainderLevel A (unbox T)/t)) 1 = P.count t x:=by
  rw [rawCount,unbox_level,unbox_sum,State.count,hm,he]
  simp only [mul_one,MarkState.sifted]

def delayRaw (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
def delayArray:ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun b _ => delayRaw b)
    (fun _ f b s => delayRaw b + ∫ t in (2:ℝ)..max 2 s,f (!b) (t-1)/max 1 (t-1))
def sieveArray (b:Bool) (t:ℝ):ℝ :=
  exp (-eulerMascheroniConstant)*(delayArray ⌈t⌉₊ b t/t)

theorem delayArray_eq (n:ℕ) :
    delayArray n = delayStep jr1965DelayConstant n:=by
  induction n with
  | zero => funext b t; rw [delayStep]; rfl
  | succ n ih =>
    funext b t
    change delayRaw b + (∫ v in (2:ℝ)..max 2 t,delayArray n (!b) (v-1)/max 1 (v-1)) = _
    rw [ih,delayStep]
    rfl

theorem upperArray_eq (t:ℝ):sieveArray false t = WuGrid.U t:=by
  unfold sieveArray
  rw [delayArray_eq]
  rfl
theorem lowerArray_eq (t:ℝ):sieveArray true t = WuGrid.V t:=by
  unfold sieveArray
  rw [delayArray_eq]
  rfl


/- From arbitrary lists with the public prefix inequalities, recover a
   genuine physical state. In particular no summand can be discarded. -/
theorem box_path {T:Path}
    (h : ∀ p ∈ T,1/(2:ℝ)^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/(2:ℝ)^200) :
    ∃ R:Chain,unbox R = T:=by
  induction T with
  | nil => exact ⟨[],rfl⟩
  | cons p T ih =>
    obtain ⟨hl,ho,hw⟩:=h p List.mem_cons_self
    obtain ⟨R,hR⟩:=ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨p.1,p.2,hl,ho,hw⟩ :: R,?_⟩
    change (p.1,p.2) :: unbox R = p :: T
    rw [hR]

theorem square_of_parts {T:Path} {d:ℝ}
    (h : ∀ S p R,T = S++(p::R) → 2*p.2 ≤ d-(S.map Prod.snd).sum) :
    SquarePrefixes id d (T.map Prod.snd):=by
  induction T generalizing d with
  | nil => exact trivial
  | cons p T ih =>
    rw [List.map_cons,SquarePrefixes]
    refine ⟨?_,ih ?_⟩
    · simpa only [List.map_nil,List.sum_nil,sub_zero,id] using h [] p T rfl
    · intro S q R he
      have hp:=h (p::S) q R (by rw [List.cons_append,he])
      simpa only [id,List.map_cons,List.sum_cons,sub_sub] using hp

theorem represent {A:Band} {T:Path} (h:goodPath A T) :
    ∃ R:Chain,unbox R = T ∧ R.length ≤ 160 ∧ A.Allowed R:=by
  obtain ⟨R,rfl⟩:=box_path h.2.2.1
  refine ⟨R,rfl,by simpa only [unbox,List.length_map] using h.1,?_,?_⟩
  · have hs:=square_of_parts (d:=(Uniform.level A.a)) h.2.2.2
    simpa only [unbox,List.map_map,Function.comp_def,ends] using hs
  · have hv:=h.2.1
    rw [unbox_level] at hv
    simpa only [reserve,unbox,List.length_map] using hv


end H1Tail.Flow.FixedNumerical
open H1Tail.Flow.FixedNumerical H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two

namespace H1Tail.Flow
open PrimeBox.Two
set_option maxHeartbeats 1500000 in
theorem use_packet (hInputs:WuPacketInputs) (A:Band)
    (h : ∀ η > 0,RichFirst A η) (k:ℕ) (_ : k ≤ 160)
    (P:State) (hP:A.AtDepth k P) (packet:pointAt P.e):P.Plain:=by
  obtain ⟨T,rfl,hT,hm,he⟩:=hP
  have hmass:Substantial P.marks ∨ EmptySupport P.marks:=by rw [hm]; exact Band.mass_cases hInputs A T
  rcases hmass with hmass | hmass
  · have h₁:P.e ≤ 1:=he.trans_le (A.parameters T).1
    have htop:Uniform.level A.a ≤ 1:=by unfold Uniform.level; linarith only [A.lo]
    exact plain_of_packet hInputs packet h₁ (Band.support_large hm he)
      (fold_controls hInputs (Q:=fun x => Uniform.box x A.a A.b) T htop hT.1 hm he hmass h)
  exact State.empty_plain hmass


end H1Tail.Flow

set_option maxHeartbeats 2000000 in
private theorem signed_at (inputs:WuPacketInputs) (A:Band)
    (h:(∀ η > 0,RichFirst A η)) (T:Path) (ht:goodPath A T) (hg:pointAt (remainderLevel A T)) :
    ∀ b:Bool, ∀ t:ℝ,(if b then 2 else 1) ≤ t → t ≤ 7 →
    ∀ e > (0:ℝ), ∀ᶠ x:ℝ in atTop,let r:=if b then (-1:ℝ) else 1
    r*rawCount A T x (x^(remainderLevel A T/t)) 1 ≤ (r*(t*sieveArray b t/2)+e)*rawMass A T x:=by
  obtain ⟨R,rfl,hk,hR⟩:=represent ht
  have he:0 < A.level R:=(by unfold reserve; positivity:0 < reserve R.length).trans_le hR.2
  let P:State:=⟨A.marks R,A.level R,he⟩
  have hm:P.marks = A.marks R:=rfl
  have hd:P.e = A.level R:=rfl
  rw [unbox_level] at hg
  have hP:=use_packet inputs A h _ hk P ⟨R,rfl,hR,hm,hd⟩ hg
  intro b t ht ht' ε hε
  cases b
  · have hh:=hP true t ht ht'
    rw [State.improved_upper,sub_zero] at hh
    filter_upwards [hh.bound hε] with x hx
    simp only [Bool.false_eq_true,if_false,one_mul,count_eq hm hd,mass_eq hm hd,upperArray_eq]
    exact hx
  · have hh:=hP false t ht ht'
    rw [State.improved_lower,add_zero] at hh
    filter_upwards [hh ε hε] with x hx
    simp only [if_true,count_eq hm hd,mass_eq hm hd,lowerArray_eq]
    unfold lowerBase at hx
    linarith only [hx]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1.H4:=by
  intro hm Z hz a b ha hab hb hn d Q S B W V R E c hf
  let inputs:WuPacketInputs:=⟨hm,hz⟩
  have hpad:pad = 1/2000000000:=by norm_num [pad,gap,slack,κ]
  let A:Band:=⟨a,b,ha,hab,by linarith only [hb],hn⟩
  have ho : ∀ η > 0,RichFirst A η:=by
    intro η hη ε hε
    filter_upwards [hf η ε hη hε] with x hx
    intro w hw ho hr
    have hw':=hx w ⟨⟨hw.2.1,hw.2.2.1⟩,ho,(by
      intro Q R hQ hR hQR
      obtain ⟨f,g,hf,hf',hg,hg',hfg⟩:=hw.2.2.2 Q R hQ hR hQR
      exact ⟨f,g,⟨hf,hf'⟩,⟨hg,hg'⟩,hfg⟩),(by
      intro u h₁ h₂
      obtain ⟨f,g,hf,hf',hg,hg',hy,hfg⟩:=hr u ⟨h₁,h₂⟩
      rw [hpad] at hf'
      exact ⟨f,g,⟨hf,hf'⟩,⟨hg,hg'⟩,hy,hfg⟩)⟩
    change |∑ q∈Uniform.box x a b,pairing (x^d) w (fun n => shellPrimeDiscrepancy x (q*n))| ≤ ε * countScale x
    rw [box_data]
    exact hw'
  intro Y L u T hk hD hbnd hpr D J U M r A₀ C hg
  refine signed_at inputs A ho T ⟨hk,hD,hbnd,hpr⟩ ?_
  change pointAt D
  intro s hs δ hδ
  obtain ⟨η,hη,hη',K,hat⟩:=hg s hs δ hδ
  refine ⟨η,hη,hη',K,?_⟩
  filter_upwards [hat,eventually_gt_atTop (1:ℝ)] with x hx hx'
  intro b r₀ a₀
  obtain ⟨I,f,hI,hf,hq⟩:=hx b
  refine ⟨I,f,hI,?_,?_⟩
  · intro i hi
    obtain ⟨hw,ho,hf',hr⟩:=hf i hi
    have hpos:0 < D:=lt_of_lt_of_le (by positivity) hD
    refine ⟨⟨one_le_rpow hx'.le hpos.le,hw.1,hw.2,?_⟩,ho,?_⟩
    · intro A B ha hb hAB
      obtain ⟨f,g,hf,hg,he⟩:=hf' A B ha hb hAB
      exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,he⟩
    · intro t ht
      obtain ⟨f,g,hf,hg,hy,he⟩:=hr t ht.1 ht.2
      rw [hpad]
      exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hy,he⟩
  intro m hm
  have hmq:=hq m hm.1 hm.2.1 hm.2.2
  change r₀*markedSifted x (x^(D/s)) (m*1) ≤
    (r₀*(s*sieveArray b s/2)*(Uniform.scale x/D)+δ*countScale x)*(1/(m:ℝ))+
    r₀*(∑ i ∈ I,testSum x D (f i) m) at hmq
  rw [mul_one] at hmq
  cases b
  · rw [upperArray_eq] at hmq
    exact hmq
  · rw [lowerArray_eq] at hmq
    exact hmq

end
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
