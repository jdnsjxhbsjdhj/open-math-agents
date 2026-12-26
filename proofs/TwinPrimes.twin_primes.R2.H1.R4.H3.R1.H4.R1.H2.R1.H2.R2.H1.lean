import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2
import Mathlib

namespace H1MiddleAggregation
/-!
Integrate and sum the verified middle-interval sieve gains.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

noncomputable section
private def MiddleCredit : ℕ → ℕ := fun i:ℕ=>(0x246f246f254c254c261f261f270d270c280c280c290129012a0c2a0c2b2a2b2a2c3e2c3e2d5b2d5a2e932e932fc12fc130e330e3323332323376337634ae34ae35f535f5374b374b3894389439d039d03b2a3b2a3c803c803dc93dc93f043f04405f405f41b041b042f142f144244424456f456f46b446b447e947e9490d490d4a364a364b684b684c884c884d974d974e934e934fa64fa650aa50aa519b519b52785278534453445425542554f054f055a655a65646564656ce56ce576b576b >>> (16*(i-477)))%65536

private def MiddlePanels : Prop :=
  let R := MiddleCredit
  let t:ℝ:=4/7-1/50000;
  ∀ i:ℕ,477 ≤ i → i ≤ 572 → ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→t-(i:ℝ)/2000≤a→
  ∀ c:ℝ,((1-(R i:ℝ)/1000000)/(5*(t-b))*log (b/a))<c→∀ᶠ x:ℝ in atTop,
  let z:=x^(1/10:ℝ)
  let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  (∑ q∈(Ioc ⌊x^(a:ℝ)⌋₊ ⌊x^(b:ℝ)⌋₊).filter Nat.Prime,
  ∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
  20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)

namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1AWu
end H1AWu
namespace H1Head
end H1Head
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1HybridRanges
end H1HybridRanges
namespace H1Joint.Mark
end H1Joint.Mark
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
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- H1BTypeIIFullLevelWuGridKernels -/
section
noncomputable section
open MeasureTheory Real Set
open scoped Interval
namespace H1Tail.WuGrid
theorem twoThreshold_panel_mass {S a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < S) :
    (∫ u in a..b, S/(2*u*(S-u))) = log (b*(S-a)/(a*(S-b)))/2 := by
  let F (u : ℝ) := (log u-log (S-u))/2
  have hpos (u : ℝ) (hu : u ∈ [[a,b]]) : 0 < u ∧ 0 < S-u := by
    rw [uIcc_of_le hab] at hu
    exact ⟨ha.trans_le hu.1,sub_pos.mpr (hu.2.trans_lt hb)⟩
  have hCont : ContinuousOn (fun u : ℝ => S/(2*u*(S-u))) [[a,b]] :=
    continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      (fun u hu => mul_ne_zero (mul_ne_zero (by norm_num) (hpos u hu).1.ne') (hpos u hu).2.ne')
  have hDeriv (u : ℝ) (hu : u ∈ [[a,b]]) : HasDerivAt F (S/(2*u*(S-u))) u := by
    obtain ⟨hu₀,huS⟩ := hpos u hu
    have hSub : HasDerivAt (fun v : ℝ => S-v) (-1) u := (hasDerivAt_id u).const_sub S
    have h := ((Real.hasDerivAt_log hu₀.ne').sub (hSub.log huS.ne')).div_const 2
    convert h using 1 <;> first
    | rfl
    | field_simp [hu₀.ne',huS.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable]
  dsimp only [F]
  have hb₀ := ha.trans_le hab
  have hSa : 0 < S-a := sub_pos.mpr (hab.trans_lt hb)
  have hSb : 0 < S-b := sub_pos.mpr hb
  rw [log_div (mul_ne_zero hb₀.ne' hSa.ne') (mul_ne_zero ha.ne' hSb.ne'),
    log_mul hb₀.ne' hSa.ne',log_mul ha.ne' hSb.ne']
  ring
end H1Tail.WuGrid
end
end
/- H1WuLimitRows -/
section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Interval Topology
namespace H1Tail.Flow
private def meshWidth : ℝ := 1/(2:ℝ)^200
end H1Tail.Flow
end
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
private def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A
private def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => delayInitial A b
  | n + 1, b, u => delayInitial A b +
      ∫ t in (2 : ℝ)..max 2 u, delayStep A n (!b) (t - 1) / max 1 (t - 1)
theorem delayStep_initial (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayStep A n b u = delayInitial A b := by
  cases n <;> simp [delayStep, max_eq_left hu]
theorem continuous_delayStep (A : ℝ) (n : ℕ) (b : Bool) :
    Continuous (delayStep A n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun t : ℝ =>
        delayStep A n (!b) (t - 1) / max 1 (t - 1)) :=
      ((ih (!b)).comp (continuous_id.sub continuous_const)).div
        (continuous_const.max (continuous_id.sub continuous_const))
        (fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    exact continuous_const.add
      ((intervalIntegral.continuous_primitive (fun a c => hc.intervalIntegrable a c) 2).comp
        (continuous_const.max continuous_id))
theorem delayStep_succ_eq (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayStep A (n + 1) b u = delayStep A n b u := by
  induction n generalizing b u with
  | zero =>
    rw [delayStep_initial A 1 b (by simpa using hu), delayStep_initial A 0 b (by simpa using hu)]
  | succ n ih =>
    simp only [delayStep]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ≤ max 2 u := (uIcc_of_le (le_max_left 2 u) ▸ ht).2
    have hb : t - 1 ≤ (n : ℝ) + 2 := by
      have : max 2 u ≤ (n : ℝ) + 3 := max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by
        push_cast at hu
        linarith)
      linarith
    change delayStep A (n + 1) (!b) (t - 1) / max 1 (t - 1) =
      delayStep A n (!b) (t - 1) / max 1 (t - 1)
    rw [ih (!b) hb]
theorem delayStep_eq_of_le (A : ℝ) {n m : ℕ} (hnm : n ≤ m)
    (b : Bool) {u : ℝ} (hu : u ≤ (n : ℝ) + 2) :
    delayStep A m b u = delayStep A n b u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [delayStep_succ_eq A m b (le_trans hu (by exact_mod_cast Nat.add_le_add_right hnm 2))]
    exact ih
private def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  delayStep A ⌈u⌉₊ b u
theorem delayWeight_eq_step (A : ℝ) (n : ℕ) (b : Bool) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 2) :
    delayWeight A b u = delayStep A n b u := by
  unfold delayWeight
  rcases le_total n ⌈u⌉₊ with h | h
  · exact delayStep_eq_of_le A h b hu
  · exact (delayStep_eq_of_le A h b (by linarith [Nat.le_ceil u])).symm
theorem delayWeight_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayWeight A b u = delayInitial A b := by
  rw [delayWeight_eq_step A 0 b (by simpa using hu)]
  rfl
theorem continuous_delayWeight (A : ℝ) (b : Bool) :
    Continuous (delayWeight A b) := by
  rw [continuous_iff_continuousAt]
  intro u
  apply (continuous_delayStep A ⌈u⌉₊ b).continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (by linarith [Nat.le_ceil u] :
    u < (⌈u⌉₊ : ℝ) + 2)] with v hv
  exact delayWeight_eq_step A ⌈u⌉₊ b hv.le
private def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  delayWeight A (!b) (t - 1) / max 1 (t - 1)
theorem continuous_delayIntegrand (A : ℝ) (b : Bool) :
    Continuous (delayIntegrand A b) :=
  ((continuous_delayWeight A (!b)).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max (continuous_id.sub continuous_const))
    (fun _t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
theorem delayWeight_integral (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 ≤ u) :
    delayWeight A b u = delayInitial A b + ∫ t in (2 : ℝ)..u, delayIntegrand A b t := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    have := Nat.le_ceil u
    push_cast
    linarith), delayStep, max_eq_right hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ u := (uIcc_of_le hu ▸ ht).2
  unfold delayIntegrand
  rw [delayWeight_eq_step A ⌈u⌉₊ (!b) (by linarith [Nat.le_ceil u])]
private def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u
theorem mul_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≠ 0) :
    u * delayFunction A b u = delayWeight A b u := by
  unfold delayFunction
  field_simp
theorem delayFunction_initial (A : ℝ) (b : Bool) {u : ℝ} (hu : u ≤ 2) :
    delayFunction A b u = delayInitial A b / u := by
  rw [delayFunction, delayWeight_initial A b hu]
theorem continuousOn_delayFunction (A : ℝ) (b : Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
theorem delayIntegrand_eq (A : ℝ) (b : Bool) {t : ℝ} (ht : 2 ≤ t) :
    delayIntegrand A b t = delayFunction A (!b) (t - 1) := by
  simp only [delayIntegrand, delayFunction, max_eq_right (by linarith : 1 ≤ t - 1)]
theorem delayFunction_integral_recurrence (A : ℝ) (b : Bool) {v u : ℝ}
    (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * delayFunction A b u =
      v * delayFunction A b v + ∫ t in v..u, delayFunction A (!b) (t - 1) := by
  have hu : 2 ≤ u := hv.trans hvu
  rw [mul_delayFunction A b (by linarith), mul_delayFunction A b (by linarith),
    delayWeight_integral A b hu, delayWeight_integral A b hv]
  have hc := continuous_delayIntegrand A b
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 2 v) (hc.intervalIntegrable v u)
  have heq : (∫ t in v..u, delayIntegrand A b t) =
      ∫ t in v..u, delayFunction A (!b) (t - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact delayIntegrand_eq A b (hv.trans (uIcc_of_le hvu ▸ ht).1)
  rw [heq] at hadd
  linarith
private def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
private def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false
private def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965F_eq_of_le_three {u : ℝ} (hu : u ≤ 3) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  by_cases hsmall : u ≤ 2
  · exact jr1965F_initial hsmall
  have hlarge : 2 ≤ u := le_of_lt (lt_of_not_ge hsmall)
  have h := jr1965F_integral_recurrence le_rfl hlarge
  have hz : (∫ t in (2 : ℝ)..u, jr1965f (t - 1)) = 0 := by
    calc
      _ = ∫ _t in (2 : ℝ)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact jr1965f_initial (by have := (uIcc_of_le hlarge ▸ ht).2; linarith)
      _ = 0 := by simp
  rw [hz, jr1965F_initial le_rfl] at h
  apply (eq_div_iff (by linarith : u ≠ 0)).2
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
private def U (x : ℝ) := exp (-eulerMascheroniConstant)*jr1965F x
theorem U_cont : ContinuousOn U (Ioi 0) := continuousOn_const.mul continuousOn_jr1965F
theorem U_initial {t : ℝ} (ht : 0 < t) (ht' : t ≤ 3) : t*U t = 2 := by
  unfold U
  rw [jr1965F_eq_of_le_three ht',exp_neg]
  field_simp [(exp_pos eulerMascheroniConstant).ne',ht.ne']
end H1Tail.WuGrid
end
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
private def countScale (x : ℝ) : ℝ := x / (log x)^2
end
end H1ShellCounts
end
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
private noncomputable def twinEulerConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
private noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
end TwinH2
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
private noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- H1SiftedShell -/
section
open Finset H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
open scoped Classical
private def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
end
end H1Transfer
end
/- H1SwitchingFactors -/
section
open Finset Real TwinH2 TwinH2.Iwaniec
namespace H1Transfer
noncomputable section
private def switchingPrimes (w z : ℝ) : Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w
end
end H1Transfer
end
/- H1BTypeIIFullLevelWuGridLogBounds -/
section
open Finset MeasureTheory Real Set
open scoped BigOperators Interval
namespace H1Tail.WuGrid
noncomputable section
private def logPartial (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range n, 2*u^(2*j+1)/((2*j+1 : ℕ) : ℝ)
private theorem logPartial_term_hasDerivAt (j : ℕ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => 2*v^(2*j+1)/((2*j+1 : ℕ) : ℝ)) (2*u^(2*j)) u := by
  have h := (((hasDerivAt_id u).pow (2*j+1)).const_mul 2).div_const ((2*j+1 : ℕ) : ℝ)
  have hPos : 0 < ((2*j+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show 2*j+1-1 = 2*j by omega,id_eq,mul_one] at h
  convert h using 1 <;> first | rfl | field_simp [hPos.ne']
private theorem logPartial_hasDerivAt (n : ℕ) (u : ℝ) :
    HasDerivAt (logPartial n) (∑ j ∈ range n, 2*u^(2*j)) u := by
  induction n with
  | zero =>
    rw [show logPartial 0 = fun _ : ℝ => 0 from funext (fun _ => by simp [logPartial]),range_zero,sum_empty]
    exact hasDerivAt_const u (0 : ℝ)
  | succ n ih =>
    rw [show logPartial (n+1) = fun v => logPartial n v+2*v^(2*n+1)/((2*n+1 : ℕ) : ℝ) from
      funext (fun _ => by simp only [logPartial,sum_range_succ]),sum_range_succ]
    exact ih.fun_add (logPartial_term_hasDerivAt n u)
private theorem even_geom_mul (n : ℕ) (v : ℝ) :
    (1-v^2)*(∑ j ∈ range n, v^(2*j)) = 1-v^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,show 2*(n+1) = 2*n+2 by omega,pow_add]
    ring
private theorem logPartial_zero (n : ℕ) : logPartial n 0 = 0 := by
  apply sum_eq_zero
  intro j _
  rw [zero_pow (by omega : 2*j+1 ≠ 0),mul_zero,zero_div]
private theorem logPartial_remainder {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) (n : ℕ) :
    log (1+u)-log (1-u)-logPartial n u = ∫ v in 0..u, 2*v^(2*n)/(1-v^2) := by
  have hDen (v : ℝ) (hv : v ∈ [[(0 : ℝ),u]]) : 0 < 1-v^2 := by
    rw [uIcc_of_le h₀] at hv
    have hp : 0 < 1+v := by linarith only [hv.1]
    nlinarith only [mul_pos hp (sub_pos.mpr (hv.2.trans_lt h₁))]
  have hDeriv (v : ℝ) (hv : v ∈ [[(0 : ℝ),u]]) :
      HasDerivAt (fun z : ℝ => log (1+z)-log (1-z)-logPartial n z) (2*v^(2*n)/(1-v^2)) v := by
    have hv' : v ∈ Icc (0 : ℝ) u := by simpa only [uIcc_of_le h₀] using hv
    have hp : 0 < 1+v := by linarith only [hv'.1]
    have hm : 0 < 1-v := sub_pos.mpr (hv'.2.trans_lt h₁)
    have hLog : HasDerivAt (fun z : ℝ => log (1+z)-log (1-z)) (2/(1-v^2)) v := by
      have hp' : HasDerivAt (fun z : ℝ => 1+z) 1 v := (hasDerivAt_id v).const_add 1
      have hm' : HasDerivAt (fun z : ℝ => 1-z) (-1) v := (hasDerivAt_id v).const_sub 1
      have he : 1/(1+v)-(-1)/(1-v) = 2/(1-v^2) := by
        field_simp [hp.ne',hm.ne',(hDen v hv).ne']
        ring
      simpa only [he] using (hp'.log hp.ne').fun_sub (hm'.log hm.ne')
    have hD := (hDen v hv).ne'
    have he : 2/(1-v^2)-(∑ j ∈ range n, 2*v^(2*j)) = 2*v^(2*n)/(1-v^2) := by
      rw [← mul_sum]
      apply (eq_div_iff hD).mpr
      calc
        _ = 2-2*((1-v^2)*(∑ j ∈ range n, v^(2*j))) := by
          rw [sub_mul,div_mul_cancel₀ _ hD]
          ring
        _ = 2*v^(2*n) := by rw [even_geom_mul]; ring
    simpa only [he] using hLog.fun_sub (logPartial_hasDerivAt n v)
  have hCont : ContinuousOn (fun v : ℝ => 2*v^(2*n)/(1-v^2)) [[(0 : ℝ),u]] :=
    (continuousOn_const.mul (continuousOn_id.pow _)).div
      (continuousOn_const.sub (continuousOn_id.pow _)) (fun v hv => (hDen v hv).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable]
  simp only [add_zero,sub_zero,log_one,logPartial_zero]
theorem log_bounds_of_atanh (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    let u := (x-1)/(x+1)
    logPartial n u ≤ log x ∧
      log x ≤ logPartial n u+2*u^(2*n+1)/(((2*n+1 : ℕ) : ℝ)*(1-u^2)) := by
  intro u
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : 0 < x+1 := by positivity
  have h₀ : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx) hx₁.le
  have h₁ : u < 1 := (div_lt_one hx₁).mpr (by linarith only)
  have hp : 0 < 1+u := by linarith only [h₀]
  have hm : 0 < 1-u := sub_pos.mpr h₁
  have hEq : (1+u)/(1-u) = x := by
    apply (div_eq_iff hm.ne').mpr
    dsimp only [u]
    field_simp [hx₁.ne']
    ring
  have hMain : log x-logPartial n u = ∫ v in 0..u, 2*v^(2*n)/(1-v^2) := by
    rw [← logPartial_remainder h₀ h₁ n,← log_div hp.ne' hm.ne',hEq]
  have hDom (v : ℝ) (hv : v ∈ Icc (0 : ℝ) u) : 0 < 1-u^2 ∧ 1-u^2 ≤ 1-v^2 := by
    have hSquare := pow_le_pow_left₀ hv.1 hv.2 2
    refine ⟨?_,by linarith only [hSquare]⟩
    nlinarith only [mul_pos hp hm]
  have hCont : ContinuousOn (fun v : ℝ => 2*v^(2*n)/(1-v^2)) [[(0 : ℝ),u]] := by
    apply (continuousOn_const.mul (continuousOn_id.pow _)).div (continuousOn_const.sub (continuousOn_id.pow _))
    intro v hv
    rw [uIcc_of_le h₀] at hv
    exact ((hDom v hv).1.trans_le (hDom v hv).2).ne'
  have hLo : (0 : ℝ) ≤ ∫ v in 0..u, 2*v^(2*n)/(1-v^2) :=
    intervalIntegral.integral_nonneg h₀ (fun v hv =>
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hv.1 _)) ((hDom v hv).1.le.trans (hDom v hv).2))
  have hU := (hDom u ⟨h₀,le_rfl⟩).1
  let antideriv (v : ℝ) := (2*v^(2*n+1)/((2*n+1 : ℕ) : ℝ))/(1-u^2)
  let bound (v : ℝ) := 2*v^(2*n)/(1-u^2)
  have hDeriv (v : ℝ) (_ : v ∈ [[(0 : ℝ),u]]) : HasDerivAt antideriv (bound v) v :=
    (logPartial_term_hasDerivAt n v).div_const _
  have hBoundCont : Continuous bound := by dsimp only [bound]; fun_prop
  have hBi : IntervalIntegrable bound volume 0 u := hBoundCont.intervalIntegrable _ _
  have hHi := intervalIntegral.integral_mono_on h₀ hCont.intervalIntegrable hBi
    (fun v hv => div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hv.1 _)) hU (hDom v hv).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hBi] at hHi
  have hInt : antideriv u-antideriv 0 = 2*u^(2*n+1)/(((2*n+1 : ℕ) : ℝ)*(1-u^2)) := by
    dsimp only [antideriv]
    rw [zero_pow (by omega : 2*n+1 ≠ 0),mul_zero,zero_div,zero_div,sub_zero,div_div]
  rw [hInt,← hMain] at hHi
  rw [← hMain] at hLo
  exact ⟨sub_nonneg.mp hLo,by linarith only [hHi]⟩
end
end H1Tail.WuGrid
end
/- H1SquareExceptions -/
section
open Filter Finset Real H1ShellCounts
open scoped Topology Classical
namespace H1Transfer
noncomputable section
private theorem inv_sq_step {b : ℝ} (hb : 1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1) := by
  have hb' : 0 < b := by linarith
  have hs : 0 < b+1 := by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N : ℕ} (hk : 0 < k) :
    (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ) := by
  by_cases h : k ≤ N
  · have hstrong : (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ)-1/(N : ℝ) := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he : Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he, sum_empty]
    positivity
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
private def primeShiftMultiples (x : ℝ) (k : ℕ) : Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
private def markedSifted (x z : ℝ) (k : ℕ) : ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
end
end H1Transfer
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
private def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
private def twinPartial (n : ℕ) : ℝ := ∏ p ∈ range (n+1), twinFactor p
theorem twinFactor_bounds (p : ℕ) : 0 ≤ twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have hpos : 0 < (p : ℝ)-1 := by linarith
    have hden : 1 ≤ ((p : ℝ)-1)^2 := by nlinarith [sq_nonneg ((p : ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem tendsto_twinPartial : Tendsto twinPartial atTop (𝓝 twinEulerConstant) := by
  let F : Finset ℕ → ℝ := fun s => ∏ p ∈ s, twinFactor p
  have hmono : Antitone F := fun _ _ h =>
    prod_le_prod_of_subset_of_le_one h
      (fun p _ => (twinFactor_bounds p).1) (fun p _ _ => (twinFactor_bounds p).2)
  have hbd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact prod_nonneg fun p _ => (twinFactor_bounds p).1
  have hp : HasProd twinFactor (⨅ s, F s) := tendsto_atTop_ciInf hmono hbd
  have hr : Tendsto (fun n : ℕ => range (n+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro p hps
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f := id) hps).trans hn))
  change Tendsto twinPartial atTop (𝓝 (∏' p, twinFactor p))
  rw [hp.tprod_eq]
  exact (tendsto_atTop_ciInf hmono hbd).comp hr
theorem twinPartial_eq_prime_product (n : ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2, (1 - 1 / ((p : ℝ)-1)^2) := by
  have hfilter : (range (n+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2 := by
    ext p
    simp only [mem_filter, mem_range, mem_erase, mem_primesUpTo]
    constructor
    · rintro ⟨h₁, hp, h₂⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨h₂, hp, h₁⟩
      have htwo := hp.two_le
      exact ⟨by omega, hp, by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter, prod_filter]
end
end TwinH2.Iwaniec
end
/- H1AWuMarkState -/
section
open Finset Real H1Transfer H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1AWu
noncomputable section
private structure MarkState where
  support : Finset ℕ
  weight : ℕ → ℝ
  weight_nonneg : ∀ d ∈ support, 0 ≤ weight d
namespace MarkState
private def root (Q : Finset ℕ) : MarkState := ⟨Q, fun _ => 1, fun _ _ => zero_le_one⟩
private def extend (J : MarkState) (R : Finset ℕ) : MarkState where
  support := (J.support ×ˢ R).image (fun a => a.1*a.2)
  weight m := ∑ a ∈ (J.support ×ˢ R).filter (fun a => a.1*a.2 = m), J.weight a.1
  weight_nonneg := by
    intro m _
    exact sum_nonneg (fun a ha => J.weight_nonneg a.1
      ((mem_product.mp (mem_filter.mp ha).1).1))
end MarkState
end
end H1AWu
end
/- H1MarkedDistribution -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Transfer
noncomputable section
private def markedPrimeBand (x a b : ℝ) : Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
theorem mem_markedPrimeBand {q : ℕ} {x a b : ℝ} (hx : 0 ≤ x) :
    q ∈ markedPrimeBand x a b ↔ x^a < (q : ℝ) ∧ (q : ℝ) ≤ x^b ∧ q.Prime := by
  rw [markedPrimeBand, mem_filter, mem_Ioc, Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _), and_assoc]
end
end H1Transfer
end
/- H1AWuMarkProvenance -/
section
open Finset
open scoped BigOperators Classical
namespace H1AWu
private def primeBoxRepresentations : List (Finset ℕ) → Finset (List ℕ)
  | [] => {[]}
  | R :: tail => (R ×ˢ primeBoxRepresentations tail).image (fun a => a.1 :: a.2)
namespace MarkState
private noncomputable def appendPrimeBoxes (J : MarkState) : List (Finset ℕ) → MarkState
  | [] => J
  | R :: tail => (J.extend R).appendPrimeBoxes tail
end MarkState
end H1AWu
end
/- H1WuFamilies -/
section
noncomputable section
open Filter Finset Real H1AWu H1ShellCounts H1Transfer TwinH2
open scoped Topology Interval
namespace H1Tail.Flow
private structure State where
  marks : ℝ → MarkState
  e : ℝ
  pos : 0 < e
end H1Tail.Flow
end
end
/- H1WuSparseKernel -/
section
namespace H1Tail.Sparse
private abbrev D := Nat × Nat
private def rawU : Nat := 0x1a3700000000001a5900000000001a7b00000000001a9d00000000001abf00000000001ae180000000001b0400000000001b2700000000001b4a00000000001b6d00000000001b9000000000001bb380000000001bd780000000001bfb00000000001c1f00000000001c4380000000001c6780000000001c8c00000000001cb100000000001cd600000000001cfb00000000001d2000000000001d4580000000001d6b80000000001d9100000000001db780000000001ddd80000000001e0400000000001e2a80000000001e5180000000001e7880000000001e9f800000a4801ec700000366d01eee80000635401f168000090ec01f3e80000bf4b01f6680000ee7501f8f000011e5801fb7800014f0b01fe080001807d0200980001b2c50203280001e5e50205c0000219cd02085800024e94020af800028429020d980002baa30210380002f2050212e000032a3f0215900003635302184000039d59021af00003d855021da0000414490220600004511202231800048eee0225d80004cdb902289800050d8b022b6000054e54022e30000590170230f80005d3000233d0000616d60236a000065bda0239780006a1e7023c580006e902023f380007314202422000077a980245000007c52f0247f0000810d0024ae000085da7024dd00008abb80250c80008faf40253c000094b730256c000099d260259c00009f025025cc8000a4461025fd0000a99f30262e0000af0cb0265f0000b4902026908000ba289026c20000bfd7a026f40000c59c5027260000cb783027588000d16a60278b0000d7746027be0000dd956027f10000e3cee028248000ea200028580000f08a60288c0000f70d2028c00000fda9d028f48001045f90292980010b2ec0295e800112190029938001191eb029c90001203ef029ff0001277a302a3500012ed2102a6b00013647002aa180013dd8202ad880014585e02b0f80014d51e02b470001553b602b7e80015d44002bb68001656b002bef00016db0d02c2780017617202c6000017e9e602c9980018744902cd28001900df02d0c800198f7302d468001a203502d808001ab32d02dbb0001b484f02df60001bdfa402e310001c794702e6c8001d152d02ea80001db37302ee40001e540d02f208001ef70502f5d0001f9c7702f9a00020445802fd780020eeb103015000219b9f03052800224b2c0309100022fd3a030cf80023b1fa0310e0002469760314d8002523910318c80025e090031cc80026a0410320c8002762d70324d0002828490328d80028f0b5032ce80029bc12033100002a8a6b033518002b5bdf033938002c3066033d60002d080b034188002de2ed0345b8002ec1050349f0002fa25e034e300030870403527000316f180356b000325aa6035b0000334993035f5000343c130363a80035321f03680000362bd9036c68003729250370d000382a3a03753800392f240379a8003a37de037e28003b44610382a0003c54f8038728003d6975038bb0003e820e039040003f9ebe0394d80040bf940399700041e4b3039e1000430e1703a2b800443bce03a76800456de903ac180046a48b03b0d80047df9d03b59000491f6a03ba58004a63c703bf28004bacd903c3f8004cfac503c8d0004e4d8703cdb0004fa53103d290005101e903d7800052639803dc700053ca7803e1680055368703e6600056a7ec03eb6800581e9103f07000599ab103f588005b1c3703fa98005ca37203ffb8005e303a0404e0005fc2b6040a0800615b0f040f400062f93004147800649d560419b800664782041f000067f7c90424480069ae540429a0006b6b10042ef8006d2e3b043458006ef7d70439c00070c7fb043f3000729ebc0444a800747c32044a2800766073044fa800784bab045538007a3dc9045ac8007c370d046068007e376704660800803f17046bb000824e22047160008464a1047718008682ad047cd00088a874048298008ad5e7048868008d0b35048e38008f488c04941800918dde0499f80093db6f049fe80096313104a5d800988f6904abd8009af60a04b1d8009d655904b7e0009fdd5e04bdf000a25e3604c41000a4e7ea04ca3000a77ac004d05800aa16c104d68800acbc0c04dcc000af6abf04e30000b222f904e95000b4e4c604efa000b7b06c04f5f800ba85f804fc5800bd658a0502c000c04f4305093800c34330050fb000c6419a05163000c94a8e051cc000cc5e1b05235000cf7c8b0529f000d2a5da05309000d5da5205374000d919ef053df800dc64e90544b800dfbb64054b7800e31d9905524800e68b8605592000ea056405600800ed8b450566f000f11d77056de000f4bc0e0574e000f8671c057be000fc1ef20582f000ffe38f058a080103b530059128010793fe059850010b8023059f88010f79b405a6c00113810405ae080117961605b550011bb93d05bca8011fea7c05c41001242a0005cb780128781e05d2f0012cd4db05da680131408c05e1f00135bb3805e980013a452105f120013ede6205f8c00143875406007001483ffe060828014d08a5060ff00151e1660617b80156ca9b061f90015bc44e0627700160cec6062f580165ea36063750016b16bf063f50017054a80647580175a427064f70017b055d065788018078a9065fb00185fe190667e8018b95e4067028019140570678700196fda90680c0019cce1406892001a2b1be06918801a8a8f50699f801aeb3f406a27801b4d2e206ab0001bb060f06b39001c14db906bc3001c7aa0906c4e001ce1b3d06cd9001d4a1bb06d65001db3d9b06df2001e1ef1e06e7f801e8b69806f0d801ef944a06f9c801f688630702c001fd9339070bc00204b5100714d0020bee18071df002133e97072718021aa6e60730480222274b0739880229bffa0742d80231713a074c3002393b6807559002411ece075f0002491ba207687802513243077200025962e9077b980261ade0078538026a138a078ee0027294350798a0027b300807a2600283e78f07ac38028cbadf07b6100295aa8507c000029eb69807c9f802a7df9307d40002b125b607de1002ba896b07e83002c40af307f25802cdaab907fc9002d769010806d802e1462308113002eb4279081b9002f55e720825f802ff9a690830780309f693083b0003147375084598031f115a0850380329d0b5085af00334b1bf0865a8033fb515087078034adadd087b580356238f08864003618fa3089138036d1f6c089c380378d36308a7500384abc908b2700390a92e08bda0039ccbe908c8e003a9146408d42803b5832008df8803c2186208eaf003ced4c008f66803dbb8970901f003e8c457090d8803f5f8720919300403555b0924e00410db9b0930a8041e8b7f093c78042c65a6094858043a6a7509544804489a650960480456f5f0096c5804657d93097878047431cb0984a8048313170990e8049221f6099d3804a15eeb09a99804b0ca7709b60004c0653309c28004d02f7d09cf1004e029ef09dbb004f0551109e8600500b16e09f51805113fa50a01e80522001a0a0ec80532f3700a1bb805441a360a28b8055574fe0a35d0056704460a42f00578c8cb0a5020058ac30f0a5d68059cf3960a6ac005af5b0c0a782005c1fa210a859805d4d1490a932805e7e1220aa0c005fb2a730aae68060eadcb0abc2806226bb80ac9f8063664f40ad7d8064a9a250ae5c8065f0bf40af3d00673baf80b01e80688a7f00b1010069dd38b0b1e5006b33e640b2c9806c8e9550b3af806ded4ea0b497006f501d90b57f0070b71010b6688072222f40b7530073918810b83f0075052520b92c00767d13b0ba1a8077f95e90bb0980797a1480bbfa807aff3e30bcec007c88ebd0bddf007e172780bed3807fa9fe10bfc90081417db0c0bf8082ddb360c1b780847eab20c2b10086247240c3ab8087cf1780c4a700897ea880c5a4008b332910c6a2008cec9f80c7a1808eab0fb0c8a280906e7eb0c9a4809236f2f0caa80094047060cbad0095d6fc30ccb30097ae9cd0cdba00998b5790cec3009b6d2f30cfcc809d542cc0d0d8009f4051e0d1e480a131a660d2f280a32834b0d40200a5240230d51300a7253470d62500a92bd250d73880ab37ff50d84d80ad49c140d96380af613d30da7b00b17e77f0db9480b3a19320dcaf00b5ca9780ddca80b7f9a700dee800ba2ec580e00680bc6a1670e12700beab9de0e24880c0f38330e36b80c341cbe0e49000c596a100e5b680c7f20840e6de00ca542c10e80700ccbd1280e93180cf2ce800ea5d80d1a3b410eb8a80d421a7c0ecba00d6a6c700edea80d9334450ef1c80dbc72660f05000de629fe0f18500e105b910f2bc00e3b0a700f3f400e66374b0f52e00e91e54d0f66980ebe15160f7a680eeaca1b0f8e500f1804ed0fa2500f45c9530fb6700f7417d00fcaa80fa2f42c0fdef80fd25f040ff36010025bf81007e81032eb95101c88106412131031401095d01810461010c829b3105b0010fb1f7e107010112eb5721085301162ec6b109a701197c86e10afd011cd4a3410c5481203763310dad8123a4d2b10f0881271d35411065012aa0988111c3812e2f3e7113238131c93511148581356ec45115e981391ff941174f013cdd1e9118b60140a641e11a1f81447ba8711b8a81485d62c11cf7014c4bb6f11e65815046b2311fd601544ea131214881586392d122bc815c85d40124328160b572e125aa8164f2b951272401693db85128a0016d96b5512a1d8171fdc3112b9d0176732d912d1e817af705812ea2017f8997d1302701842af6f131ae8188db6b413337818d9b08d134c301926a15d13650019748a6d137df019c370511397081a13541f13b0381a643ace13c9901ab6256613e3001b0918b713fc981b5d15d31416501bb2214b1430281c083c5f144a201c5f6b621464381cb7af9c147e701d110db51498d01d6b86e914b3501dc71fd414cdf01e23d9ce14e8b81e81b91b1503981ee0bf43151ea01f40f0431539d01fa24d841555202004db1315709020689a60158c2020cd8fb615a7d82133bc7915c3b8219b24bb15dfb82203ca0f15fbd8226db04d16182022d8d8e81634902345477916512023b2fda2166dd02421febc168ab024924c3316a7b02503e9d816c4d02576d94816e22025eb1dbf16ff902660b90a171d2026d7ae43173ae0274ffeee1758c027c9ae021776c82844bd1d1794f828c12ebe17b350293f049e17d1d029be414d17f0702a3ee69e180f402ac0f6d8182e302b4473e8184d502bc95fbb186c902c4fbc44188bf82cd78b3e18ab902d60ce6718cb482deb87ba18eb302e77b8e7190b402f0563db192b782f948a74194bd830252e91196c6030b75216198d18314af6d419adf831e01ec919cf003276cbe119f030330f000b1a119033a8bd261a33183444053b1a54d034e0da2f1a76b0357f3e121a98b8361f32e31abaf036c0ba901add503763d7331affe038088ac11b22a038aed7471b45883956bee81b68983a0043b71b8be03aab67a31baf503b582cee1bd2e83c0695b61bf6b83cb6a3f31c1ab03d6859f21c3ed83e1bb9c71c63303ed0c59d1c87b03f877fb81cac68403fea231cd14840fa073c1cf65841b5d9291d1ba0427362151d41104332a4691d66b043f3a2571d8c8044b65e291db288457ada171dd8b84641189b1dff2047091be31e25b847d2e65b1e4c80489e7a601e7378496bda531e9aa84a3b08861ec2084b0c07761ee9984bded9901f11584cb381461f39504d8a00fa1f61804e625b261f89d84f3c92701fb2705018a91e1fdb3850f6a1e020043051d67f41202d6052b843bd2056c8539bf1e820806054818c6f20aa30556915db20d430565290e220fe70573e00022128e0582b660f215388591ac5a4217e685a0c217621a9805aff7c3f21d4d05bf4d8bd2200505cec39c6222c105de5a1fb2258085ee1143d2284305fde937122b09860de224722dd3861dfc3ae230a1862e37a7423372863e949a723647864f1340b23920065fb3ca423bfc06707666923edc06815b441241bf869262942244a686a38c8712479186b4d94c724a8006c64916924d7286d7dc15a2506906e9927b72536306fb6c7b725661070d6a46d25963071f8c10825c688731d20d025f7207443c6ea2627f8756cb6962659107697f31b268a6077c57fd826bbf878f55ff726edc87a2796f9271fe07b5c28142752307c9316d52784c87dcc668027b7a07f081a9a27eab88046369b281e108186be032851b082c9b442288588840f1d0d28b9b08556fbbb28ee1086a154212922b887ee29b82957a0893d803c298cd08a8f5b4629c2488be3be8d29f8008d3aade12a2df88e942d062a64408ff03fa02a9ac8914ee9a92ad19892b02ee72b08a8941413502b4008957a9aa42b77a896e3c8fd2baf98984fa22b2be7c899be2a562c20409b2f65722c59089ca3577b2c92189e1a049e2ccb689f93710f2d0508a10fa0ce2d3ef8a28e980b2d7928a4105b282db3a8a594ee3e2dee70a71c55ac2e2988a8a695af2e64f0aa33b2a32ea098abc3b1142edc98ad5695332f18e0aeec639e2f5578b08520c02f9258b220d1352fcf90b3bf7966300d10b5611e16304ae0b705c3d5308900b8ad6f5030c770ba58253f310630bc05ea62314540bdb6c3843184a0bf6ab57a31c458c121c50f320460c2dbf73f3244b8c49950fd328560c659d74732c660c81d8f103307b0c9e47d7f334950cbaea7b0338b50cd7c12a433cda0cf4cc3b5341040d120c021345338d2f80d1d349688d4d2affd34da30d6b0ae21351e30d8920cf3356288da76d1ea35a730dc5f029c35ec38de4aa46f363198e039bd12367750e22c522b36bd60e422696c3703c8e61c0895374a90e819355c3791b0ea19f5ae37d930ec1e4f5c382108ee26486c386938f031e6dd38b1c8f24130a738fab8f4542be4394408f66adebb398db0f8854f7439d7b8faa3843f3a2228fcc583573a6cf0feeb53443ab8190114fa5f3b03a103427f243b4f890573e81c3b9bd907a93bcd3be88909e280f33c35990c1fbe453c83110e60fa763cd0e910a63c6f3d1f2112ef8b163d6dc1153ced4d3dbcc9178e6a193e0c3919e408913e5c091c3dcfee3eac411e9bc7533efce120fdf6083f4de9236463663f9f5925cf16d73ff131283e17d64043712ab16df04096212d2920b040e9312fa537ee413cb13225bb464190a134aab28d41e4f9373425c04239c139c21cc6428ef13c549fc242e4913eebb6c1433a9941876a0d4391194427c1c743e80146ccc675443f61497680604497294c24f83744ef694ed8366e454819519043c945a139544d290e45fac9570eef194654d159d59ec746af495ca14135470a395f71df6c476599624782b647c1716522344b481dc16801fd8f487a896ae6e7fd48d7c96dd0fd2949357970c046d24993a973b4ce9549f25176ae9e624a517179adc0314ab1097cb23e114b11217fbc22194b71b182cb76a04bd2c185e045f24c344988fa9a9d4c96518c1a7f224cf8d98f3ffe324d5be1926b229a4dbf61959bf7584e236998d2874a4e87f19c0edda74eecf19f5105c54f5279a2990adc4fb889a5e6f868501f11a93ada2f508629ac94bbb150edc1aff4a8f15155d9b35aadeb51be79b6c6d6a75227a1ba392f63529151bdb1c47e52fb89c130a27a536649c4b5d5fa53d199c8416bb0543d69cbd370ae54a9c9cf6bf1db5516b1d30afc7d558429d6b09dd855f229da5ce37d5660b9de0fdafc56cfd9e1c9921f573f89e58a16d757afc1e9517751582091ed1fc1a75891f1f0f504575903e1f4d14df6597661f8b4ad4259e979fc9f31115a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c60eeda033cac5c616b8a033b74a461e8e21130f8116266d2112fbd3962e56a1e9eebb86364a21e9dadac63e4822b82db356465022b8199f564e62a37d92f466567f237d7ead265ea6a439fb335666d82439e6b7966f14a4ed0f7426775b24ecfac3e67faca5b81f9906880925b80ab1c69070269c6d6ba698e1a69c584fe6a15e2776ee7486a9e62776d92086b278a86cdca8c6bb16286cc71f06c3bea974fe9a26cc72a974e8d826d5312a72d16ea6ddfbaa72bb7466e6d12b87439736efb22b872d64b6f89e2caf24586701962caf0dec670a99adcc29b6c713a82dcc1312871cc32ef2c635d725e92ef2af56d72f1b303649c6e73859303632abe741a3316e5b37c74af8b16e43e207545ab29adddc675dc8329ac64aa7674233f5d66ef770c833f5be9ff77a5ab544bbaab783f93544a39e778da4b68745e107975c36872d9647a12037d936a997a12037d936a997a120393aecebb7a120393aecebb7a1203a8f900357a1203a8f900357a1203bd6cb5107a1203bd6cb5107a1203d3c3e9137a1203d3c3e9137a1203e9e741587a1203e9e741587a1203ff27ef9a7a1203ff27ef9a7a120413803c7d7a120413803c7d7a120429ee3f6e7a120429ee3f6e7a12043fb4342a7a12043fb4342a7a1204548469e27a1204548469e27a12046858a4b57a12046858a4b57a12047dbf588a7a12047dbf588a7a120492bd1eaa7a120492bd1eaa7a1204a6b022c67a1204a6b022c67a1204b991a7ad7a1204b991a7ad7a1204ccd2b6217a1204ccd2b6217a1204e096fd387a1204e096fd387a1204f33970f97a1204f33970f97a120504b2b66f7a120504b2b66f7a120514fb3f7e7a120514fb3f7e7a120526c18ef37a120526c18ef37a1205379951d77a1205379951d77a1205472dd09e7a1205472dd09e7a12055576c2ed7a12055576c2ed7a120562a466af7a120562a466af7a1205712e03467a1205712e03467a12057e5777cb7a12057e5777cb7a12058a17a5287a12058a17a5287a12059466172b7a12059466172b7a12059d38aa457a12059d38aa457a1205a763748d7a1205a763748d7a1205b007f5bd7a1205b007f5bd7a1205b717d4b07a1205b717d4b07a1205bc8877817a1205bc8877817a1205c05034a77a1205c05034a77a1205c445d9387a1205c445d9387a1205c77309517a1205c77309517a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e03
private def slot (z i : Nat) : D :=
  let t := z >>> (56*i)
  (t%34359738368,(t >>> 35)%2097152)
private def U (i : Nat) := slot rawU (min 1400 i-200)
end H1Tail.Sparse
end
/- H1WuSeedLogs -/
section
namespace H1Tail.Sparse.Cost
open Finset
private def ratio (a b : ℕ) := (a : ℚ)/(b : ℚ)
end H1Tail.Sparse.Cost
end
/- H1WuSeedPanels -/
section
namespace H1Tail.Sparse.Cost
open Finset
private def pt (k : ℕ) := ratio k 200
end H1Tail.Sparse.Cost
end
/- H1WuRealSeed -/
section
noncomputable section
open Finset Real MeasureTheory Set H1Tail.WuGrid
open scoped Interval
namespace H1Tail.Sparse.Cost
private def time (k : ℕ) : ℝ := pt k
end H1Tail.Sparse.Cost
end
end
/- H1WuPhysicalDelay -/
section
noncomputable section
open Real Filter H1Tail.WuGrid H1Tail.FiniteGain H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Interval Topology
namespace H1Tail.Flow
theorem time_eq (i : ℕ) : time i = (i : ℝ)/200 := by
  simp only [time,pt,ratio,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Nat.cast_ofNat]
end H1Tail.Flow
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
private def small : ℝ := 1/(2:ℝ)^170
private def reserve (k : ℕ) : ℝ := 1/(8*(2:ℝ)^k)
private structure Axis where
  l : ℝ
  r : ℝ
  lower : small ≤ l
  order : l ≤ r
  width : r-l ≤ meshWidth
private def Axis.box (I : Axis) (x : ℝ) := switchingPrimes (x^I.l) (x^I.r)
private abbrev Chain := List Axis
private def boxes (T : Chain) (x : ℝ) := T.map fun I => I.box x
end H1Tail.Flow
end
end
/- H1TwinConstantRefined -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
private theorem twinRefined_prefix : (66060418/100000000 : ℝ) ≤ twinPartial 229 := by
  have hp : (primesUpTo 229).erase 2 =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
        67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
        139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
        223, 227, 229} : Finset ℕ) := by decide +kernel
  rw [twinPartial_eq_prime_product, hp]
  norm_num
private theorem twinRefined_sum_split {M : Type*} [AddCommMonoid M]
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → M) :
    (∑ p ∈ Ioc a c, f p) = (∑ p ∈ Ioc a b, f p) + (∑ p ∈ Ioc b c, f p) := by
  have hU : Ioc a b ∪ Ioc b c = Ioc a c := by
    ext p
    simp only [mem_union, mem_Ioc]
    omega
  have hD : Disjoint (Ioc a b) (Ioc b c) := disjoint_left.mpr fun p hp hq =>
    (mem_Ioc.mp hq).1.not_ge (mem_Ioc.mp hp).2
  rw [← hU, sum_union hD]
private def twinRefinedTrialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
private def twinRefinedScaledDeficit (p : ℕ) : ℕ :=
  let d := (p-1)^2
  if twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) then (100000000000+d-1)/d else 0
private theorem twinRefined_deficit_le_scaled {p : ℕ} (hp : 229 < p) :
    1-twinFactor p ≤ (twinRefinedScaledDeficit p : ℝ)/100000000000 := by
  by_cases hprime : p.Prime
  · have htest : twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro q hq hqp
      have hq' : 1 < q ∧ q ≤ 79 := by
        simp only [twinRefinedTrialDivisors, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      rcases (Nat.dvd_prime hprime).mp hqp with h₁ | h₂ <;> omega
    let d := (p-1)^2
    have hd : 0 < d := pow_pos (by omega) 2
    let m := (100000000000+d-1)/d
    have hscaled : 100000000000 ≤ m*d := by
      have h₁ := Nat.mod_add_div (100000000000+d-1) d
      have h₂ := Nat.mod_lt (100000000000+d-1) hd
      dsimp [m]
      rw [mul_comm]
      omega
    have hdR : (d : ℝ) = ((p : ℝ)-1)^2 := by
      dsimp [d]
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
    have hnum : (100000000000 : ℝ) ≤ (m : ℝ)*(d : ℝ) := by exact_mod_cast hscaled
    have hbound := (div_le_div_iff₀ hd₀ (by norm_num : (0 : ℝ) < 100000000000)).2
      (by simpa using hnum : (1 : ℝ)*100000000000 ≤ (m : ℝ)*(d : ℝ))
    rw [twinFactor, if_pos ⟨hprime, by omega⟩, sub_sub_cancel, ← hdR,
      twinRefinedScaledDeficit, if_pos htest]
    exact hbound
  · simp [twinFactor, hprime]
    positivity
private theorem twinRefined_tail_residue {n a : ℕ} {S : Finset ℕ} (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p ∈ Ioc 15000 n ∧ p%6 = a) :
    (∑ p ∈ S, 1/((p : ℝ)-1)^2) ≤ 1/(36*2499 : ℝ) := by
  let f (p : ℕ) := p/6
  have hUpper (p : ℕ) (hp : p ∈ S) : 2499 < f p ∧ f p ≤ n := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (hS p hp).1
    dsimp only [f]
    omega
  have hInj : Set.InjOn f (↑S : Set ℕ) := by
    intro p hp q hq he
    have h₁ := (hS p hp).2
    have h₂ := (hS q hq).2
    dsimp only [f] at he
    omega
  have hImage : S.image f ⊆ Ioc 2499 n := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_Ioc.mpr (hUpper p hp)
  calc
    _ ≤ ∑ p ∈ S, (1/36 : ℝ)*(1/(f p : ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hrem := (hS p hp).2
      have hfloor : 6*f p ≤ p-1 := by dsimp only [f]; omega
      have hp₀ : 1 ≤ p := by have h := (mem_Ioc.mp (hS p hp).1).1; omega
      have hf₀ : 0 < (f p : ℝ) := Nat.cast_pos.mpr (by have h := (hUpper p hp).1; omega)
      have hf : 6*(f p : ℝ) ≤ (p : ℝ)-1 := by exact_mod_cast hfloor
      calc
        _ ≤ 1/(6*(f p : ℝ))^2 := div_le_div_of_nonneg_left zero_le_one
          (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hf _)
        _ = _ := by field_simp [hf₀.ne'] <;> ring
    _ = (1/36 : ℝ)*∑ j ∈ S.image f, 1/(j : ℝ)^2 := by rw [mul_sum, sum_image hInj]
    _ ≤ (1/36 : ℝ)*∑ j ∈ Ioc 2499 n, 1/(j : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _ => by positivity))
        (by norm_num)
    _ ≤ (1/36 : ℝ)*(1/2499) := mul_le_mul_of_nonneg_left
      (H1Transfer.sum_inv_sq_le (k := 2499) (N := n) (by decide)) (by norm_num)
    _ = _ := by norm_num
private theorem twinRefined_tail (n : ℕ) :
    (∑ p ∈ Ioc 15000 n, (1-twinFactor p)) ≤ 1/(18*2499 : ℝ) := by
  let S := (Ioc 15000 n).filter Nat.Prime
  let A := S.filter (fun p => p%6 = 1)
  let B := S.filter (fun p => p%6 = 5)
  have hmod (p : ℕ) (hp : p ∈ S) : p%6 = 1 ∨ p%6 = 5 := by
    have hlo := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hprime := (mem_filter.mp hp).2
    have h₂ : p%2 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have h₃ : p%3 ≠ 0 := by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have hr₂ : p%6%2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
    have hr₃ : p%6%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
    have hr := Nat.mod_lt p (by decide : 0 < 6)
    omega
  have hU : A ∪ B = S := by
    ext p
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hp =>
      (hmod p hp).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)⟩
  have hD : Disjoint A B := disjoint_left.mpr fun p hp hq => by
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    omega
  calc
    _ = ∑ p ∈ S, 1/((p : ℝ)-1)^2 := by
      rw [show S = (Ioc 15000 n).filter Nat.Prime from rfl, sum_filter]
      apply sum_congr rfl
      intro p hp
      have hlo := (mem_Ioc.mp hp).1
      have htwo : 2 < p := by omega
      by_cases h : p.Prime <;> simp [twinFactor,h,htwo]
    _ = (∑ p ∈ A, 1/((p : ℝ)-1)^2) + (∑ p ∈ B, 1/((p : ℝ)-1)^2) := by
      rw [← hU, sum_union hD]
    _ ≤ 1/(36*2499 : ℝ) + 1/(36*2499 : ℝ) := add_le_add
      (twinRefined_tail_residue (a := 1) le_rfl (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
      (twinRefined_tail_residue (a := 5) (by decide) (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
    _ = _ := by norm_num
private theorem twinRefined_product_deficit (S : Finset ℕ) :
    1-(∑ p ∈ S, (1-twinFactor p)) ≤ ∏ p ∈ S, twinFactor p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      rw [sum_insert hp, prod_insert hp]
      have hc := twinFactor_bounds p
      have hsum : 0 ≤ ∑ q ∈ S, (1-twinFactor q) :=
        sum_nonneg fun q _ => sub_nonneg.mpr (twinFactor_bounds q).2
      have h := mul_le_mul_of_nonneg_left ih hc.1
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hc.2) hsum]
private theorem twinRefined_block_1000 :
    (∑ p ∈ Ioc 229 1000, twinRefinedScaledDeficit p) ≤ 54274714 := by decide +kernel
private theorem twinRefined_block_2000 :
    (∑ p ∈ Ioc 1000 2000, twinRefinedScaledDeficit p) ≤ 6878047 := by decide +kernel
private theorem twinRefined_block_3000 :
    (∑ p ∈ Ioc 2000 3000, twinRefinedScaledDeficit p) ≤ 2126866 := by decide +kernel
private theorem twinRefined_block_4000 :
    (∑ p ∈ Ioc 3000 4000, twinRefinedScaledDeficit p) ≤ 1000938 := by decide +kernel
private theorem twinRefined_block_5000 :
    (∑ p ∈ Ioc 4000 5000, twinRefinedScaledDeficit p) ≤ 597824 := by decide +kernel
private theorem twinRefined_block_6000 :
    (∑ p ∈ Ioc 5000 6000, twinRefinedScaledDeficit p) ≤ 380551 := by decide +kernel
private theorem twinRefined_block_7000 :
    (∑ p ∈ Ioc 6000 7000, twinRefinedScaledDeficit p) ≤ 280729 := by decide +kernel
private theorem twinRefined_block_8000 :
    (∑ p ∈ Ioc 7000 8000, twinRefinedScaledDeficit p) ≤ 194272 := by decide +kernel
private theorem twinRefined_block_9000 :
    (∑ p ∈ Ioc 8000 9000, twinRefinedScaledDeficit p) ≤ 160974 := by decide +kernel
private theorem twinRefined_block_10000 :
    (∑ p ∈ Ioc 9000 10000, twinRefinedScaledDeficit p) ≤ 133739 := by decide +kernel
private theorem twinRefined_block_11000 :
    (∑ p ∈ Ioc 10000 11000, twinRefinedScaledDeficit p) ≤ 105602 := by decide +kernel
private theorem twinRefined_block_12000 :
    (∑ p ∈ Ioc 11000 12000, twinRefinedScaledDeficit p) ≤ 87129 := by decide +kernel
private theorem twinRefined_block_13000 :
    (∑ p ∈ Ioc 12000 13000, twinRefinedScaledDeficit p) ≤ 76375 := by decide +kernel
private theorem twinRefined_block_14000 :
    (∑ p ∈ Ioc 13000 14000, twinRefinedScaledDeficit p) ≤ 65471 := by decide +kernel
private theorem twinRefined_block_15000 :
    (∑ p ∈ Ioc 14000 15000, twinRefinedScaledDeficit p) ≤ 56095 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem twinRefined_certificate :
    (∑ p ∈ Ioc 229 15000, twinRefinedScaledDeficit p) ≤ 66419326 := by
  rw [
    twinRefined_sum_split (a := 229) (b := 1000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 1000) (b := 2000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 2000) (b := 3000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 3000) (b := 4000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 4000) (b := 5000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 5000) (b := 6000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 6000) (b := 7000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 7000) (b := 8000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 8000) (b := 9000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 9000) (b := 10000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 10000) (b := 11000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 11000) (b := 12000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 12000) (b := 13000) (c := 15000) (by decide) (by decide),
    twinRefined_sum_split (a := 13000) (b := 14000) (c := 15000) (by decide) (by decide)]
  let term : ℕ → ℕ→ℕ := fun a b => ∑ p ∈ Ioc a b, twinRefinedScaledDeficit p
  have addBound {a b c : ℕ} (d e : ℕ) (h : term d e ≤ a) (j : b ≤ c) : term d e+b≤a+c := by omega
  have h15 : term 14000 15000 ≤ 56095 := twinRefined_block_15000
  have h14 : term 13000 14000+(term 14000 15000) ≤ 121566 :=
    @addBound 65471 (term 14000 15000) 56095 13000 14000 twinRefined_block_14000 h15
  have h13 : term 12000 13000+(term 13000 14000+(term 14000 15000)) ≤ 197941 :=
    @addBound 76375 (term 13000 14000+(term 14000 15000)) 121566 12000 13000 twinRefined_block_13000 h14
  have h12 : term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))) ≤ 285070 :=
    @addBound 87129 (term 12000 13000+(term 13000 14000+(term 14000 15000))) 197941 11000 12000 twinRefined_block_12000 h13
  have h11 : term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) ≤ 390672 :=
    @addBound 105602 (term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) 285070 10000 11000 twinRefined_block_11000 h12
  have h10 : term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) ≤ 524411 :=
    @addBound 133739 (term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) 390672 9000 10000 twinRefined_block_10000 h11
  have h9 : term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) ≤ 685385 :=
    @addBound 160974 (term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) 524411 8000 9000 twinRefined_block_9000 h10
  have h8 : term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) ≤ 879657 :=
    @addBound 194272 (term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) 685385 7000 8000 twinRefined_block_8000 h9
  have h7 : term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) ≤ 1160386 :=
    @addBound 280729 (term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) 879657 6000 7000 twinRefined_block_7000 h8
  have h6 : term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) ≤ 1540937 :=
    @addBound 380551 (term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) 1160386 5000 6000 twinRefined_block_6000 h7
  have h5 : term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) ≤ 2138761 :=
    @addBound 597824 (term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) 1540937 4000 5000 twinRefined_block_5000 h6
  have h4 : term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) ≤ 3139699 :=
    @addBound 1000938 (term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) 2138761 3000 4000 twinRefined_block_4000 h5
  have h3 : term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) ≤ 5266565 :=
    @addBound 2126866 (term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) 3139699 2000 3000 twinRefined_block_3000 h4
  have h2 : term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) ≤ 12144612 :=
    @addBound 6878047 (term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) 5266565 1000 2000 twinRefined_block_2000 h3
  have h1 : term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) ≤ 66419326 :=
    @addBound 54274714 (term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) 12144612 229 1000 twinRefined_block_1000 h2
  change (term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))))≤66419326
  exact h1
theorem twinEulerConstant_ge_66015 : (66015/100000 : ℝ) ≤ twinEulerConstant := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_twinPartial ?_
  filter_upwards [eventually_ge_atTop (15000 : ℕ)] with n hn
  have hbounded : (∑ p ∈ Ioc 229 15000, (1-twinFactor p)) ≤ 66419326/100000000000 := by
    calc
      _ ≤ ∑ p ∈ Ioc 229 15000, (twinRefinedScaledDeficit p : ℝ)/100000000000 :=
        sum_le_sum fun p hp => twinRefined_deficit_le_scaled (mem_Ioc.mp hp).1
      _ ≤ _ := by
        rw [← sum_div, ← Nat.cast_sum]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr twinRefined_certificate) (by norm_num)
  have hdef : (∑ p ∈ Ioc 229 n, (1-twinFactor p)) ≤
      66419326/100000000000 + 1/(18*2499 : ℝ) := by
    rw [twinRefined_sum_split (b := 15000) (by decide) hn]
    exact add_le_add hbounded (twinRefined_tail n)
  have htail := (sub_le_sub_left hdef 1).trans (twinRefined_product_deficit (Ioc 229 n))
  have hI : Ico 230 (n+1) = Ioc 229 n := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  have hprod := prod_range_mul_prod_Ico twinFactor (show 230 ≤ n+1 by omega)
  rw [hI] at hprod
  change twinPartial 229 * (∏ p ∈ Ioc 229 n, twinFactor p) = twinPartial n at hprod
  rw [← hprod]
  calc
    _ ≤ (66060418/100000000 : ℝ)*(1-(66419326/100000000000 + 1/(18*2499))) := by norm_num
    _ ≤ _ := mul_le_mul twinRefined_prefix htail (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 66060418/100000000).trans twinRefined_prefix)
end
end TwinH2.Iwaniec
end
/- H1WuHighSwitch -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2 TwinH2.PrimeConditions
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
private def margin : ℝ := 1/1000000
end H1Tail.Flow
end
end
/- H1FrontCentered -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
private def sifted (x a b : ℝ) :=
  ∑ q ∈ markedPrimeBand x a b, markedSifted x (x^(1/10:ℝ)) q
theorem C_pos : 0 < 20*twinEulerConstant :=
  mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 66015/100000)
    twinEulerConstant_ge_66015)
end H1Joint.Mark
end
end
/- H1FrontIntegral -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec H1Head
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
open scoped Classical Topology Interval
namespace H1Joint.Mark
open MeasureTheory
private def Limit (a b L : ℝ) : Prop :=
  ∀ c : ℝ, L < c → ∀ᶠ x : ℝ in atTop, sifted x a b ≤ 20*twinEulerConstant*c*countScale x
theorem sifted_join {x a b c : ℝ} (hx : 1 ≤ x) (hac : a ≤ c) (hcb : c ≤ b) :
    sifted x a b = sifted x a c + sifted x c b := by
  have hx₀ := zero_le_one.trans hx
  have hu : markedPrimeBand x a b = markedPrimeBand x a c ∪ markedPrimeBand x c b := by
    ext q
    simp only [mem_union,mem_markedPrimeBand hx₀]
    have hk := rpow_le_rpow_of_exponent_le hx hac
    have hl := rpow_le_rpow_of_exponent_le hx hcb
    constructor
    · rintro ⟨h₁,h₂,hp⟩
      exact (le_or_gt (q:ℝ) (x^c)).imp (fun h => ⟨h₁,h,hp⟩) (fun h => ⟨h,h₂,hp⟩)
    · rintro (⟨h₁,h₂,hp⟩|⟨h₁,h₂,hp⟩)
      · exact ⟨h₁,h₂.trans hl,hp⟩
      exact ⟨hk.trans_lt h₁,h₂,hp⟩
  have hd : Disjoint (markedPrimeBand x a c) (markedPrimeBand x c b) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact ((mem_markedPrimeBand hx₀).mp hq').1.not_ge ((mem_markedPrimeBand hx₀).mp hq).2.1
  unfold sifted
  rw [hu,sum_union hd]
theorem Limit.mono {a b u v : ℝ} (h : Limit a b u) (huv : u ≤ v) : Limit a b v :=
  fun d hd => h d (huv.trans_lt hd)
theorem Limit.join {a b c u v : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : Limit a c u) (h₂ : Limit c b v) : Limit a b (u+v) := by
  intro d hd
  let e := (d-u-v)/2
  have he : 0 < e := by unfold e; linarith only [hd]
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁ (u+e) (lt_add_of_pos_right _ he),
    h₂ (v+e) (lt_add_of_pos_right _ he)] with x hx h₁x h₂x
  rw [sifted_join hx hac hcb]
  exact (add_le_add h₁x h₂x).trans_eq (by unfold e; ring)
private def weighted (f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, f t / t
theorem weight_int {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun t => f t / t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hf.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')
theorem weight_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    weighted (fun _ => d) a b = d*log (b/a) := by
  simp only [weighted,div_eq_mul_inv,intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos ha hb,div_eq_mul_inv]
theorem weight_perturb {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (e : ℝ) :
    weighted (fun t => f t+e) a b = weighted f a b + e*log (b/a) := by
  rw [← weight_const ha (ha.trans_le hab) e]
  unfold weighted
  simp only [add_div]
  exact intervalIntegral.integral_add (weight_int ha hab hf)
    (weight_int ha hab (continuousOn_const (c := e)))
theorem subdivide {a b δ : ℝ} (ha : 0 < a) (hab : a < b) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → v-u ≤ δ → Limit u v (weighted f u v)) :
    Limit a b (weighted f a b) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  suffices hseg : ∀ m : ℕ, ∀ u : ℝ, a ≤ u → u < b → b-u ≤ (m:ℝ)*δ →
      Limit u b (weighted f u b) from hseg n a le_rfl hab ((div_lt_iff₀ hδ).mp hn).le
  intro m
  induction m with
  | zero =>
    intro u _ hu hle
    norm_num at hle
    linarith only [hu,hle]
  | succ m ih =>
    intro u hau hub hle
    by_cases hs : b-u ≤ δ
    · exact h u b hau hub le_rfl hs
    let v := u+δ
    have huv : u < v := lt_add_of_pos_right _ hδ
    have hvb : v < b := by unfold v; linarith only [hs]
    have hav := hau.trans huv.le
    have hleft := h u v hau huv hvb.le (by unfold v; linarith)
    have hright := ih v hav hvb (by push_cast at hle; unfold v; linarith only [hle])
    refine (Limit.join huv.le hvb.le hleft hright).mono ?_
    exact le_of_eq (intervalIntegral.integral_add_adjacent_intervals
      (weight_int (ha.trans_le hau) huv.le (hf.mono (Set.Icc_subset_Icc hau hvb.le)))
      (weight_int (ha.trans_le hav) hvb.le (hf.mono (Set.Icc_subset_Icc hav le_rfl))))
end H1Joint.Mark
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
private structure Panel where
  a : ℝ
  b : ℝ
  d : ℝ
  lo : 1/10 ≤ a
  lt : a < b
  hi : b ≤ 1/3
  pos : 1/8 ≤ d
  top : d ≤ 1
  narrow : b-a ≤ margin/100
namespace Panel
private def marks (A : Panel) (T : Chain) (x : ℝ) :=
  (MarkState.root (markedPrimeBand x A.a A.b)).appendPrimeBoxes (boxes T x)
theorem empty_level (A : Panel) : reserve 0 ≤ A.d := by simpa [reserve] using A.pos
private def initial (A : Panel) : State :=
  ⟨A.marks [],A.d,(by norm_num [reserve] : 0 < reserve 0).trans_le A.empty_level⟩
end Panel
end H1Tail.Flow.Front
end
end
/- H1FrontSavingDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Joint.Mark
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail H1Tail.Flow H1Tail.Flow.Front
open scoped Interval
theorem integral_of_short {mesh : ℝ} (hmesh : 0 < mesh) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (h : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → v-u ≤ mesh → Limit u v (f v*log (v/u))) :
    Limit a b (weighted f a b) := by
  intro d hd
  have hl := log_pos ((one_lt_div ha).mpr hab)
  let e := (d-weighted f a b)/(2*log (b/a))
  have he : 0 < e := div_pos (sub_pos.mpr hd) (by positivity)
  have hprice : weighted (fun t => f t+e) a b < d := by
    rw [weight_perturb ha hab.le hf]
    have heq : e*log (b/a) = (d-weighted f a b)/2 := by unfold e; field_simp
    linarith only [heq,hd]
  obtain ⟨δ,hδ,huni⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) e he
  refine subdivide ha hab (lt_min hmesh (half_pos hδ)) (hf.add continuousOn_const) ?_ d hprice
  intro u v hau huv hvb hsmall
  refine (h u v hau huv hvb (hsmall.trans (min_le_left _ _))).mono ?_
  have hu := ha.trans_le hau
  have hv := hu.trans huv
  rw [← weight_const hu hv (f v)]
  refine intervalIntegral.integral_mono_on huv.le
    (weight_int hu huv.le continuousOn_const)
    (weight_int hu huv.le ((hf.mono (Set.Icc_subset_Icc hau hvb)).add continuousOn_const)) ?_
  intro t ht
  have hdist : dist v t < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [ht.1,hsmall.trans (min_le_right _ _),hδ]
  have hdif := huni v ⟨hau.trans huv.le,hvb⟩ t ⟨hau.trans ht.1,ht.2.trans hvb⟩ hdist
  rw [Real.dist_eq] at hdif
  have hle : f v ≤ f t+e := by linarith only [(abs_lt.mp hdif).2]
  exact div_le_div_of_nonneg_right hle (hu.le.trans ht.1)
private def gainCost (θ g t : ℝ) := WuGrid.U (10*(θ-t))-g/(5*(θ-t))
theorem cost_cont {a b θ : ℝ} (hbθ : b < θ) (g : ℝ) :
    ContinuousOn (gainCost θ g) (Set.Icc a b) := by
  unfold gainCost
  apply ContinuousOn.sub
  · refine WuGrid.U_cont.comp (show ContinuousOn (fun t : ℝ => 10*(θ-t)) (Set.Icc a b) by fun_prop) ?_
    intro t ht
    exact mul_pos (by norm_num : (0:ℝ) < 10) (sub_pos.mpr (ht.2.trans_lt hbθ))
  · exact continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun _ ht => (mul_pos (by norm_num : (0:ℝ) < 5) (sub_pos.mpr (ht.2.trans_lt hbθ))).ne')
end H1Joint.Mark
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
private def θ : ℝ := 4/7 - 1/50000
private def hi : ℝ := 1/3 - 1/50000
private def Net (a b w : ℝ) : Prop := Limit a b (weighted (gainCost θ 0) a b-w)
theorem Net.join {a b c r s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ hi)
    (h : Net a b r) (h' : Net b c s) : Net a c (r+s) := by
  have hcθ : c < θ := by unfold hi at hc; unfold θ; linarith only [hc]
  refine (Limit.join hab hbc h h').mono ?_
  unfold weighted
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weight_int ha hab (cost_cont (hbc.trans_lt hcθ) 0))
    (weight_int (ha.trans_le hab) hbc (cost_cont hcθ 0))]
  exact le_of_eq (by ring)
theorem Net.reduce {a b r s : ℝ} (h : Net a b r) (h' : s ≤ r) : Net a b s :=
  Limit.mono h (sub_le_sub le_rfl h')
theorem by_gain {a b g : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ hi)
    (hg : 0 ≤ g) (h : Limit a b (weighted (gainCost θ g) a b)) :
    Net a b ((b-a)*(49/20)*g) := by
  let c := (49/20)*g
  have hθ : b < θ := hb.trans_lt (by norm_num [θ,hi])
  have hi' : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume a b := intervalIntegrable_const
  have ht := weight_int ha hab.le (cost_cont hθ 0)
  have hg' := weight_int ha hab.le (cost_cont hθ g)
  have hle : (∫ t in a..b, gainCost θ g t/t) ≤ (∫ t in a..b, gainCost θ 0 t/t-c) := by
    refine intervalIntegral.integral_mono_on hab.le hg' (ht.sub hi') ?_
    intro t hmem
    have ht₀ := ha.trans_le hmem.1
    have ht₁ : 0 < θ-t := sub_pos.mpr (hmem.2.trans_lt hθ)
    have hden : 5*(θ-t)*t ≤ 20/49 := by
      unfold θ
      nlinarith only [sq_nonneg (t-2/7),ht₀]
    have hfee : c ≤ g/(5*(θ-t))/t := by
      rw [div_div]
      refine le_trans ?_ (div_le_div_of_nonneg_left hg (by positivity) hden)
      unfold c
      exact le_of_eq (by ring)
    rw [gainCost,sub_div,gainCost,zero_div,sub_zero]
    exact sub_le_sub le_rfl hfee
  rw [intervalIntegral.integral_sub ht hi',intervalIntegral.integral_const,smul_eq_mul] at hle
  exact h.mono (hle.trans_eq (by unfold c weighted; ring))
private def Guard (i r : ℕ) : Prop :=
  1000*r*1000000 + 922*10*(Sparse.U i).2 ≤ 922*(Sparse.U i).1
private def token (i : ℕ) := (922*(Sparse.U i).1 - 922*10*(Sparse.U i).2)/1000000000
private def accum : ℕ → ℕ
  | 0 => 0
  | n+1 => accum n + token (478+n)
theorem token_sum : accum 94 = 1518551 := by decide +kernel
private def endpoint (n : ℕ) : ℝ := θ-(477+(n:ℝ))/2000
theorem endpoint_lower {n : ℕ} (hn : n ≤ 94) : 2/7 ≤ endpoint n := by
  have h : (n:ℝ) ≤ 94 := by exact_mod_cast hn
  unfold endpoint θ
  linarith only [h]
theorem gross_cost : weighted (gainCost θ 0) (2/7) hi ≤ 117723902/1000000000 := by
  have hab : (2/7:ℝ) ≤ hi := by norm_num [hi]
  have ht : hi < θ := by norm_num [hi,θ]
  let c : ℝ := 2/(5*θ)
  have hfun : (∫ t in (2/7:ℝ)..hi, gainCost θ 0 t/t) =
      ∫ t in (2/7:ℝ)..hi, c*(θ/(2*t*(θ-t))) := by
    apply intervalIntegral.integral_congr
    intro t h
    rw [Set.uIcc_of_le hab] at h
    have h₀ : 0 < t := lt_of_lt_of_le (by norm_num) h.1
    have h₁ := sub_pos.mpr (h.2.trans_lt ht)
    have h₂ : 10*(θ-t) ≤ 3 := by unfold θ; linarith only [h.1]
    have he := WuGrid.U_initial (show 0 < 10*(θ-t) by positivity) h₂
    have hθ : 0 < θ := by norm_num [θ]
    change gainCost θ 0 t/t = c*(θ/(2*t*(θ-t)))
    rw [gainCost,zero_div,sub_zero,
      show WuGrid.U (10*(θ-t)) = 2/(10*(θ-t)) by rw [eq_div_iff (by positivity),mul_comm]; exact he]
    unfold c
    field_simp
    <;> ring
  unfold weighted
  rw [hfun,intervalIntegral.integral_const_mul,
    WuGrid.twoThreshold_panel_mass (by norm_num) hab ht]
  let z := hi*(θ-2/7)/(2/7*(θ-hi))
  have hz : log z ≤ 336342233/1000000000 := by
    refine (WuGrid.log_bounds_of_atanh 4 (x := z) (by norm_num [z,hi,θ])).2.trans ?_
    norm_num [WuGrid.logPartial,Finset.sum_range_succ,z,hi,θ]
  change c*(log z/2) ≤ _
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz (by norm_num))
    (show 0 ≤ c by norm_num [c,θ])).trans ?_
  norm_num [c,θ]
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
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1800000 in
theorem apply_r_guard (hh : MiddlePanels) {a b : ℝ} {i r : ℕ}
    (ha : 2/7 ≤ a) (hab : a < b) (hb : b ≤ hi)
    (hi₀ : 477 ≤ i) (hi' : i ≤ 572) (hs : 10*(θ-a) ≤ (i:ℝ)/200)
    (h : r = MiddleCredit i) : Net a b ((b-a)*(49/20)*((r:ℝ)/1000000)) := by
  have hθ : b < θ := by unfold θ hi at *; linarith only [hb]
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg r
  apply by_gain (by linarith only [ha]) hab hb (div_nonneg hr (by norm_num))
  apply integral_of_short (show (0:ℝ)<1e-8 by norm_num) (by linarith only [ha]) hab (cost_cont hθ _)
  intro u v hau huv hvb hw
  have h₂ : 0 < 10*(θ-v) := by linarith only [hvb,hθ]
  have h₃ : 10*(θ-v) ≤ 3 := by unfold θ; linarith only [ha,hau,huv]
  have hd : θ-(i:ℝ)/2000 ≤ u := by linarith only [hs,hau]
  have hlim := hh i hi₀ hi' u v (ha.trans hau) huv (hvb.trans hb) hw hd
  change Limit u v (((1-(MiddleCredit i:ℝ)/1000000)/(5*(θ-v)))*log (v/u)) at hlim
  have hu : WuGrid.U (10*(θ-v)) = 2/(10*(θ-v)) := by
    rw [eq_div_iff h₂.ne',mul_comm]
    exact WuGrid.U_initial h₂ h₃
  have hv : 0 < θ-v := by linarith only [hθ,hvb]
  have hg : 2/(10*(θ-v))-(MiddleCredit i:ℝ)/1000000/(5*(θ-v)) =
      (1-(MiddleCredit i:ℝ)/1000000)/(5*(θ-v)) := by
    field_simp
    <;> ring
  unfold gainCost
  rw [hu,h,hg]
  exact hlim
theorem rough_slices (hh : MiddlePanels) {n : ℕ} (hn : n ≤ 94) :
    Net (endpoint n) (endpoint 0) ((49/20)/2000*((accum n:ℝ)/1000000)) := by
  induction n with
  | zero =>
    intro c hc
    simp only [weighted,intervalIntegral.integral_same,accum,Nat.cast_zero,zero_div,mul_zero,sub_zero] at hc
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have he : markedPrimeBand x (endpoint 0) (endpoint 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hl,hr,_⟩ := (mem_markedPrimeBand hx.le).mp hq
      exact hl.not_ge hr
    simp only [sifted,he,sum_empty]
    exact mul_nonneg (mul_pos C_pos hc).le (div_nonneg hx.le (sq_nonneg _))
  | succ n ih =>
    have hp := endpoint_lower hn
    have h₁ : endpoint (n+1) < endpoint n := by unfold endpoint; push_cast; linarith
    have h₂ : endpoint n ≤ endpoint 0 := by unfold endpoint; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hb : endpoint 0 ≤ hi := by norm_num [endpoint,θ,hi]
    have h₃ := apply_r_guard hh hp h₁ (h₂.trans hb) (i := 478+n)
      (by omega) (by omega) (by unfold endpoint; push_cast; linarith) (by
        have hfin : ∀ k : Fin 94, token (478+k.val) = MiddleCredit (478+k.val) := by decide +kernel
        exact hfin ⟨n,by omega⟩)
    refine (h₃.join (by linarith only [hp]) h₁.le h₂ hb (ih (by omega))).reduce ?_
    rw [accum,Nat.cast_add]
    unfold endpoint
    push_cast
    exact le_of_eq (by ring)
theorem rough_back_saving (hh : MiddlePanels) : Net (2/7) (hi) (1886857/1000000000) := by
  have h₀ : Net (2/7) (endpoint 94) _ :=
    apply_r_guard hh le_rfl (by norm_num [endpoint,θ,hi]) (by norm_num [endpoint,θ,hi])
      (i := 572) (r := 9327) (by decide) (by decide) (by norm_num [θ])
      (by decide +kernel)
  have h₁ := rough_slices hh (n := 94) le_rfl
  have h₂ : Net (endpoint 0) (hi) _ :=
    apply_r_guard hh (by norm_num [endpoint,θ,hi]) (by norm_num [endpoint,θ,hi]) le_rfl
      (i := 477) (r := 22379) (by decide) (by decide) (by norm_num [endpoint,θ,hi])
      (by decide +kernel)
  have h₃ := h₀.join (by norm_num) (by norm_num [endpoint,θ,hi]) (by norm_num [endpoint,θ,hi])
    (by norm_num [endpoint,θ,hi]) h₁
  refine (h₃.join (by norm_num) (by norm_num [endpoint,θ,hi]) (by norm_num [endpoint,θ,hi]) le_rfl h₂).reduce ?_
  rw [token_sum]
  norm_num [endpoint,θ,hi]
theorem rough_net_cost (h : MiddlePanels) : Limit (2/7) (1/3-1/50000) (115837045/1000000000) :=
  Limit.mono (rough_back_saving h) (by linarith only [gross_cost])
theorem apply_allocated_credit {a b : ℝ} {r : ℕ}
    (ha : 2/7 ≤ a) (hab : a < b) (hb : b ≤ hi)
    (hh : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → v-u ≤ 1e-8 →
      Limit u v (((1-(r:ℝ)/1000000)/(5*(θ-v)))*log (v/u))) :
    Net a b ((b-a)*(49/20)*((r:ℝ)/1000000)) := by
  have hθ : b < θ := by unfold θ hi at *; linarith only [hb]
  have hr : 0 ≤ (r:ℝ) := Nat.cast_nonneg r
  apply by_gain (by linarith only [ha]) hab hb (div_nonneg hr (by norm_num))
  apply integral_of_short (show (0:ℝ)<1e-8 by norm_num) (by linarith only [ha]) hab (cost_cont hθ _)
  intro u v hau huv hvb hw
  have h₂ : 0 < 10*(θ-v) := by linarith only [hvb,hθ]
  have h₃ : 10*(θ-v) ≤ 3 := by unfold θ; linarith only [ha,hau,huv]
  have hlim := hh u v hau huv hvb hw
  change Limit u v (((1-(r:ℝ)/1000000)/(5*(θ-v)))*log (v/u)) at hlim
  have hu : WuGrid.U (10*(θ-v)) = 2/(10*(θ-v)) := by
    rw [eq_div_iff h₂.ne',mul_comm]
    exact WuGrid.U_initial h₂ h₃
  have hv : 0 < θ-v := by linarith only [hθ,hvb]
  have hg : 2/(10*(θ-v))-(r:ℝ)/1000000/(5*(θ-v)) =
      (1-(r:ℝ)/1000000)/(5*(θ-v)) := by
    field_simp
    <;> ring
  unfold gainCost
  rw [hu,hg]
  exact hlim


private def sumCredits (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumCredits R n + R (478+n)

private theorem sumCredits_index (R : ℕ → ℕ) (n : ℕ) :
    sumCredits R n = ∑ i ∈ range n, R (478+i) := by
  induction n with
  | zero => simp [sumCredits]
  | succ n ih => rw [sumCredits,Finset.sum_range_succ,ih]

private theorem sumCredits_full (R : ℕ → ℕ) :
    sumCredits R 94 = ∑ i ∈ Icc 478 571,R i := by
  rw [sumCredits_index]
  refine Finset.sum_bij (fun i _ => 478+i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc]
    have h := mem_range.mp hi
    omega
  · intro i hi j hj he
    omega
  · intro j hj
    have hj' := mem_Icc.mp hj
    refine ⟨j-478,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

theorem allocated_net (R : ℕ → ℕ) (hhigh : R 477 = 22379) (hlow : R 572 = 9327)
    (hsum : 1518551 ≤ ∑ i ∈ Icc 478 571,R i)
    (hcredit : ∀ i ∈ Icc (477:ℕ) 572,
      let A : ℝ := if i=572 then 2/7 else θ-(i:ℝ)/2000
      let B : ℝ := if i=477 then hi else θ-((i-1:ℕ):ℝ)/2000
      ∀ a b : ℝ,A≤a→a<b→b≤B→b-a≤1e-8→
      Limit a b (((1-(R i:ℝ)/1000000)/(5*(θ-b)))*log (b/a))) :
    Limit (2/7) hi (115837045/1000000000) := by
  have hcore : ∀ n : ℕ, n ≤ 94 →
      Net (endpoint n) (endpoint 0) ((49/20)/2000*((sumCredits R n:ℝ)/1000000)) := by
    intro n hn
    induction n with
    | zero =>
      intro c hc
      simp only [weighted,intervalIntegral.integral_same,sumCredits,Nat.cast_zero,zero_div,mul_zero,sub_zero] at hc
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      have he : markedPrimeBand x (endpoint 0) (endpoint 0) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro q hq
        obtain ⟨hl,hr,_⟩ := (mem_markedPrimeBand hx.le).mp hq
        exact hl.not_ge hr
      simp only [sifted,he,sum_empty]
      exact mul_nonneg (mul_pos C_pos hc).le (div_nonneg hx.le (sq_nonneg _))
    | succ n ih =>
      have h₀ : endpoint (n+1) < endpoint n := by unfold endpoint; push_cast; linarith
      have h₁ : endpoint n ≤ endpoint 0 := by unfold endpoint; linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h₂ : endpoint 0 ≤ hi := by norm_num [endpoint,θ,hi]
      have hi' : 478+n ∈ Icc (477:ℕ) 572 := mem_Icc.mpr ⟨by omega,by omega⟩
      have h47 : 478+n ≠ 477 := by omega
      have h57 : 478+n ≠ 572 := by omega
      have hA : θ-((478+n : ℕ):ℝ)/2000 = endpoint (n+1) := by
        unfold endpoint
        push_cast
        ring
      have hB : θ-(((478+n)-1 : ℕ):ℝ)/2000 = endpoint n := by
        rw [show (478+n)-1 = 477+n by omega]
        unfold endpoint
        push_cast
        ring
      have hh := hcredit (478+n) hi'
      simp only [h47,h57,if_false,hA,hB] at hh
      have hs := apply_allocated_credit (r := R (478+n)) (endpoint_lower hn) h₀ (h₁.trans h₂) hh
      refine (hs.join (lt_of_lt_of_le (by norm_num : (0:ℝ)<2/7) (endpoint_lower hn)) h₀.le h₁ h₂ (ih (by omega))).reduce ?_
      rw [sumCredits,Nat.cast_add]
      unfold endpoint
      push_cast
      exact le_of_eq (by ring)
  have he₀ := hcredit 572 (by decide)
  have he₁ := hcredit 477 (by decide)
  have he₀' : ∀ a b : ℝ, 2/7≤a→a<b→b≤endpoint 94→b-a≤1e-8→
      Limit a b (((1-(9327:ℝ)/1000000)/(5*(θ-b)))*log (b/a)) := by
    have hb : θ-(((572:ℕ)-1:ℕ):ℝ)/2000 = endpoint 94 := by norm_num [endpoint]
    intro c d hc hcd hd hlen
    have hc' : (if (572:ℕ)=572 then (2/7:ℝ) else θ-(572:ℝ)/2000) ≤ c := by
      rw [if_pos rfl] <;> exact hc
    have hd' : d ≤ (if (572:ℕ)=477 then hi else θ-(((572:ℕ)-1:ℕ):ℝ)/2000) := by
      rw [if_neg (by decide : (572:ℕ)≠477),hb] <;> exact hd
    have h := he₀ c d hc' hcd hd' hlen
    simpa only [hlow,Nat.cast_ofNat] using h
  have he₁' : ∀ a b : ℝ, endpoint 0≤a→a<b→b≤hi→b-a≤1e-8→
      Limit a b (((1-(22379:ℝ)/1000000)/(5*(θ-b)))*log (b/a)) := by
    have ha : θ-((477:ℕ):ℝ)/2000 = endpoint 0 := by norm_num [endpoint]
    intro c d hc hcd hd hlen
    have hc' : (if (477:ℕ)=572 then (2/7:ℝ) else θ-((477:ℕ):ℝ)/2000) ≤ c := by
      rw [if_neg (by decide : (477:ℕ)≠572),ha] <;> exact hc
    have hd' : d ≤ (if (477:ℕ)=477 then hi else θ-(((477:ℕ)-1:ℕ):ℝ)/2000) := by
      rw [if_pos rfl] <;> exact hd
    have h := he₁ c d hc' hcd hd' hlen
    simpa only [hhigh,Nat.cast_ofNat] using h
  have h₀ := apply_allocated_credit (r := 9327) (a := 2/7) (b := endpoint 94) le_rfl
    (by norm_num [endpoint,θ]) (by norm_num [endpoint,θ,hi]) he₀'
  have h₁ := hcore 94 le_rfl
  have h₂ := apply_allocated_credit (r := 22379) (a := endpoint 0) (b := hi)
    (endpoint_lower (by decide)) (by norm_num [endpoint,θ,hi]) le_rfl he₁'
  have h₃ := h₀.join (by norm_num) (by norm_num [endpoint,θ]) (by norm_num [endpoint,θ])
    (by norm_num [endpoint,θ,hi]) h₁
  have h₄ := h₃.join (by norm_num) (by norm_num [endpoint,θ]) (by norm_num [endpoint,θ,hi]) le_rfl h₂
  have hsum' : (1518551:ℝ) ≤ sumCredits R 94 := by
    rw [sumCredits_full]
    exact_mod_cast hsum
  have hh : Net (2/7) hi (1886857/1000000000) :=
    h₄.reduce (by
      norm_num [endpoint,θ,hi]
      linarith only [hsum'])
  exact Limit.mono hh (by linarith only [gross_cost])

end
end H1Joint.Mark.Direct.Rebate
end
end

section
open _root_.Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → P
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeFactors → pf
open _root_.Nat renaming totient → φ
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem known : (
  (let R:ℕ→ℕ:=fun i:ℕ=>(0x246f246f254c254c261f261f270d270c280c280c290129012a0c2a0c2b2a2b2a2c3e2c3e2d5b2d5a2e932e932fc12fc130e330e3323332323376337634ae34ae35f535f5374b374b3894389439d039d03b2a3b2a3c803c803dc93dc93f043f04405f405f41b041b042f142f144244424456f456f46b446b447e947e9490d490d4a364a364b684b684c884c884d974d974e934e934fa64fa650aa50aa519b519b52785278534453445425542554f054f055a655a65646564656ce56ce576b576b >>> (16*(i-477)))%65536;let t:ℝ:=4/7-1/50000;
   ∀ i:ℕ,477 ≤ i→ i ≤ 572→ ∀ a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→t-(i:ℝ)/2000≤a→∀ c:ℝ,((1-(R i:ℝ)/1000000)/(5*(t-b))*log (b/a))<c→∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   (∑ q∈(Ioc ⌊x^(a:ℝ)⌋₊ ⌊x^(b:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
   20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2))→∀ c>(115837045/1000000000:ℝ),∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id;let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   (∑ q∈(Ioc ⌊x^(2/7:ℝ)⌋₊ ⌊x^(1/3-1/50000:ℝ)⌋₊).filter Nat.Prime,∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
   20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*c*(x/(log x)^2)
) :=
  H1Joint.Mark.Direct.Rebate.rough_net_cost
end

end
end H1MiddleAggregation

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2.H1 := by
  exact H1MiddleAggregation.H1Joint.Mark.Direct.Rebate.allocated_net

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


/- Group the middle-panel estimate with its single-mark sieve input before specializing the first axis. -/
