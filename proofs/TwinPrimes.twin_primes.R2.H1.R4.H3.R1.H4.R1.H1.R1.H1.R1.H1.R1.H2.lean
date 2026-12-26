import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-!
Apply the linear sieve on each interval of the first marked band.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData : Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
def Prefix : Prop := Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)
def Sieve : Prop :=
  let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s), (1-S.nu p)
   let dim S K:=∀ x y:ℝ,2≤x→x≤y→
     (∏ p∈(P S).filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
   let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   let R(b:Bool) S D:=∑ t∈(P S).powerset,
     (if ((t.prod id:ℕ):ℝ)<D∧(∀ p∈t,let U:=t.filter (p≤·);
         U.card%2=(if b then 1 else 0)→((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
       then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p
   (∀ b s,1≤ s→0≤G b s)∧
   ∃ C>0,∀ S K,2≤K→dim S K→∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P S,(p:ℝ)<z)→
     let t:=log (⌈D⌉₊:ℝ)
     let s:=t/log z
     2≤ s→s^13≤t→exp 1≤t→∀ b,
     let E:=exp (sqrt K)*t^(-(1/3:ℝ))
     |R b S D-V S z|≤V S z*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))
def Totients : Prop :=
  ∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))
def Fixed : Prop :=
  let t:ℝ:=499999/1000000
  ∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)
structure Facts : Prop where
  mass : Totients
  positive : 0<(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  density : Tendsto (fun z:ℝ=>(∏ p∈(range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z),(1-1/((p:ℝ)-1)))*log z) atTop (𝓝 (2*(exp (-eulerMascheroniConstant)*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1))))
  pnt : Prefix
  rosser : Sieve
  mertens : ∃ M K:ℝ,∀ n:ℕ,2≤n→|(∑ p∈(range (n+1)).filter Nat.Prime,(1:ℝ)/p)-(log (log n)+M)|≤K/log n

private theorem same_primes (n : ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩

theorem second (h : ProductData) :
    ∃ B C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ)/p) - (log (log n)+B)| ≤ C / log n := by
  obtain ⟨B,C,_,hb⟩ := h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

theorem product_limit (h : ProductData) :
    Tendsto (fun n : ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨_,C,_,hb⟩ := h
  have hex (n : ℕ) : ∃ v : ℝ, 2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨v,hv,he⟩ := (hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n : ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim : Tendsto (fun n : ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end RoughInput

namespace RoughInput
theorem on_support (h : let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
   let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
   let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   (∀ b s,1≤ s→0≤G b s)∧∃ C>0,∀ S:BoundingSieve,
   let P:=S.prodPrimes.primeFactors
   ∀ K:ℝ,2≤K→(∀ x y:ℝ,2≤x→x≤y→
    (∏ p∈P.filter (fun p:ℕ=>x≤(p:ℝ)∧(p:ℝ)<y),(1-S.nu p)⁻¹)≤log y/log x*(1+K/log x))→
   ∀ D z:ℝ,1<D→1<z→z≤D→(∀ p∈P,(p:ℝ)<z)→
   let t:=log (⌈D⌉₊:ℝ)
   let s:=t/log z
   2≤ s→s^13≤t→exp 1≤t→∀ b:Bool,
   let V:=∏ p∈P,(1-S.nu p)
   let E:=exp (sqrt K)*t^(-(1/3:ℝ))
   |(∑ u∈P.powerset,
    (if ((u.prod id:ℕ):ℝ)<D∧(∀ p∈u,let v:=u.filter (p≤·);
     v.card%2=(if b then 1 else 0)→((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
     then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))) : Sieve := by
  obtain ⟨hpos,C,hC,he⟩ := h
  refine ⟨hpos,C,hC,?_⟩
  dsimp only at he ⊢
  intro S K hk hd D z hD hz hdz hP hs hr hx b
  rw [Finset.filter_eq_self.mpr hP]
  exact he S K hk hd D z hD hz hdz hP hs hr hx b
end RoughInput
end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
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
namespace H1Head.Pascadi.W5.Third.Exact.Convolution
end H1Head.Pascadi.W5.Third.Exact.Convolution
namespace H1HybridRanges
end H1HybridRanges
namespace H1Joint.Mark
end H1Joint.Mark
namespace H1Joint.Mark.Direct
end H1Joint.Mark.Direct
namespace H1Joint.Mark.Direct.Rebate
end H1Joint.Mark.Direct.Rebate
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
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayInitial (A : ℝ) (b : Bool) : ℝ := if b then 0 else A
def delayStep (A : ℝ) : ℕ → Bool → ℝ → ℝ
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
def delayWeight (A : ℝ) (b : Bool) (u : ℝ) : ℝ :=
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
def delayIntegrand (A : ℝ) (b : Bool) (t : ℝ) : ℝ :=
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
def delayFunction (A : ℝ) (b : Bool) (u : ℝ) : ℝ := delayWeight A b u / u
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
theorem hasDerivAt_delayWeight (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u := by
  have hd := ((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
theorem delayStep_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) (b : Bool) (u : ℝ) :
    0 ≤ delayStep A n b u := by
  have hi : ∀ b, 0 ≤ delayInitial A b := by
    intro b
    cases b
    · exact hA
    · exact le_rfl
  induction n generalizing b u with
  | zero => exact hi b
  | succ n ih =>
    apply add_nonneg (hi b)
    apply intervalIntegral.integral_nonneg (le_max_left 2 u)
    intro t _
    exact div_nonneg (ih (!b) (t - 1)) (le_trans zero_le_one (le_max_left _ _))
theorem delayInitial_le_delayWeight {A : ℝ} (hA : 0 ≤ A) (b : Bool) (u : ℝ) :
    delayInitial A b ≤ delayWeight A b u := by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
def jr1965DelayConstant : ℝ := 2 * Real.exp Real.eulerMascheroniConstant
def jr1965F : ℝ → ℝ := delayFunction jr1965DelayConstant false
def jr1965f : ℝ → ℝ := delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u : ℝ} (hu : u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  simpa [jr1965F, jr1965DelayConstant, delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u : ℝ} (hu : u ≤ 2) : jr1965f u = 0 := by
  simpa [jr1965f, delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F : ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem continuousOn_jr1965f : ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
theorem jr1965F_integral_recurrence {v u : ℝ} (hv : 2 ≤ v) (hvu : v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u, jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965F_pos {u : ℝ} (hu : 0 < u) : 0 < jr1965F u := by
  have hA : 0 < jr1965DelayConstant := by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
theorem jr1965f_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le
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
section
open Filter Finset Real
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators Classical Interval Topology
namespace H1RosserDelayTransfer
noncomputable section
private noncomputable def P (S : BoundingSieve) := S.prodPrimes.primeFactors
private noncomputable def V (S : BoundingSieve) (s : ℝ) := ∏ p ∈ (P S).filter (fun p : ℕ => (p:ℝ)<s), (1-S.nu p)
private noncomputable def dim (S : BoundingSieve) (K : ℝ) : Prop := ∀ x y : ℝ, 2≤x → x≤y →
  (∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹)≤log y/log x*(1+K/log x)
private noncomputable def R (b : Bool) (S : BoundingSieve) (D : ℝ) := ∑ t∈(P S).powerset,
  (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
    U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
    then (-1:ℝ)^t.card else 0)*∏ p∈t,S.nu p

private noncomputable def init (b : Bool) : ℝ := if b then 0 else 2*exp eulerMascheroniConstant
private noncomputable def step : ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun b _ => init b) (fun _ f b x => init b +
    ∫ t in (2:ℝ)..max 2 x, f (!b) (t-1) / max 1 (t-1))
private noncomputable def G (b : Bool) (s : ℝ) : ℝ :=
  if b then step ⌈s⌉₊ false s/s-1 else 1-step ⌈s⌉₊ true s/s

private theorem step_eq (n : ℕ) (b : Bool) (s : ℝ) :
    step n b s = delayStep jr1965DelayConstant n b s := by
  induction n generalizing b s with
  | zero => rfl
  | succ n ih =>
    rw [delayStep]
    change init b + (∫ t in (2:ℝ)..max 2 s, step n (!b) (t-1) / max 1 (t-1)) = _
    apply congrArg (init b + ·)
    exact intervalIntegral.integral_congr (fun t _ => by rw [ih])

private theorem G_eq (b : Bool) (s : ℝ) :
    G b s = if b then jr1965F s-1 else 1-jr1965f s := by
  unfold G
  rw [step_eq,step_eq]
  rfl

private def terminalCost (C K D s : ℝ) (b : Bool) : ℝ :=
  let E := exp (sqrt K)*(log (⌈D⌉₊:ℝ))^(-(1/3:ℝ))
  min ((if b then jr1965F s-1 else 1-jr1965f s)+C*exp (-s)*E) (C*exp (-s)*(1+E))

def Estimate : Prop :=
  (∀ b s,1≤ s→0≤G b s) ∧
  ∃ C>0, ∀ S K, 2≤K → dim S K → ∀ D z : ℝ, 1<D → 1<z → z≤D →
    (∀ p∈P S,(p:ℝ)<z) → let r := (⌈D⌉₊:ℝ); let s:=log r/log z;
    2≤ s → s^13≤log r → exp 1≤log r → ∀ b,
    let E:=exp (sqrt K)*(log r)^(-(1/3:ℝ))
    |R b S D-V S z|≤V S z*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))

theorem lower_of_estimate (h : Estimate) {s : ℝ} (hs : 1 ≤ s) : jr1965f s ≤ 1 := by
  have e := h.1 false s hs
  rw [G_eq] at e
  exact sub_nonneg.mp e

theorem upper_of_estimate (h : Estimate) {s : ℝ} (hs : 1 ≤ s) : 1 ≤ jr1965F s := by
  have e := h.1 true s hs
  rw [G_eq] at e
  exact sub_nonneg.mp e

end
end H1RosserDelayTransfer
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayDifference (A : ℝ) (u : ℝ) : ℝ :=
  delayWeight A false u - delayWeight A true u
theorem continuous_delayDifference (A : ℝ) : Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
theorem delayDifference_initial (A : ℝ) {u : ℝ} (hu : u ≤ 2) :
    delayDifference A u = A := by
  simp [delayDifference, delayWeight_initial A _ hu, delayInitial]
theorem hasDerivAt_delayDifference (A : ℝ) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u := by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false, Bool.not_true, delayFunction, delayDifference]
  ring
theorem delayDifference_renewal (A : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u, delayDifference A t := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, delayDifference A t
  let R : ℝ → ℝ := fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc := continuous_delayDifference A
  have hP : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR : Continuous R := ((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x : ℝ) (hx : x ∈ interior (Icc 2 u)) : HasDerivAt R 0 x := by
    rw [interior_Icc] at hx
    have hdx := hasDerivAt_delayDifference A hx.1
    have hp := (hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq := ((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti : AntitoneOn R (Icc 2 u) := antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono : MonotoneOn R (Icc 2 u) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq : R u = R 2 := le_antisymm
    (hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
    (hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu)
  have hi : P 2 = A := by
    change (∫ t in (1 : ℝ)..2, delayDifference A t) = A
    calc
      _ = ∫ _t in (1 : ℝ)..2, A := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A := by norm_num
  have hbase : R 2 = 0 := by
    dsimp [R]
    rw [delayDifference_initial A le_rfl, hi]
    norm_num [P]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R, P] at heq
  linarith
private theorem exists_first_zero_on {H : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn H (Icc a b)) (ha : 0 < H a) (hb : H b ≤ 0) :
    ∃ c ∈ Ioc a b, H c = 0 ∧ ∀ x ∈ Ico a c, 0 < H x := by
  have hex : ∃ x ∈ Icc a b, H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb, ha.le⟩
  let S := Icc a b ∩ H ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne : S.Nonempty := by
    rcases hex with ⟨x, hx, hz⟩
    exact ⟨x, hx, hz⟩
  obtain ⟨c, hcS, hmin⟩ := hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz : H c = 0 := hcS.2
  have hac : a < c := lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c, ⟨hac, hcS.1.2⟩, hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos : H x ≤ 0 := le_of_not_gt hpos
  obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos, ha.le⟩
  have hcy : c ≤ y := hmin ⟨⟨hy.1, hy.2.trans (hx.2.le.trans hcS.1.2)⟩, hyz⟩
  linarith [hy.2, hx.2]
theorem delayDifference_pos {A : ℝ} (hA : 0 < A) (u : ℝ) :
    0 < delayDifference A u := by
  by_cases hu : u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu' : 2 ≤ u := (lt_of_not_ge hu).le
  obtain ⟨c, hc, hzero, hbefore⟩ := exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t : ℝ) (ht : t < c) : 0 < delayDifference A t := by
    by_cases ht2 : t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le, ht⟩
  have hint : 0 < ∫ t in (c - 1)..c, delayDifference A t := by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1, ⟨le_rfl, by linarith⟩, hposbefore _ (by linarith)⟩
  have hrenew := delayDifference_renewal A hc.1.le
  rw [hzero, mul_zero] at hrenew
  linarith
theorem delayFunction_lower_lt_upper {A u : ℝ} (hA : 0 < A) (hu : 0 < u) :
    delayFunction A true u < delayFunction A false u := by
  have h := delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
theorem jr1965f_lt_jr1965F {u : ℝ} (hu : 0 < u) : jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
theorem hasDerivAt_delayFunction (A : ℝ) (b : Bool) {u : ℝ} (hu : 2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u := by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
theorem hasDerivAt_jr1965F {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_jr1965f {u : ℝ} (hu : 2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u : ℝ} (hu : 0 < u) (hu3 : u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u := by
  have hd := (hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd' : HasDerivAt (fun x : ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u := hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c : ℝ}
    (hbefore : ∀ x ∈ Ico 3 c, jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0 := by
    rw [interior_Ioc] at hx
    by_cases hx2 : x ≤ 2
    · have h := hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2' : 2 < x := lt_of_not_ge hx2
      have h := hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3 : x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le, hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c : ℝ}
    (hF : AntitoneOn jr1965F (Ioc 0 c)) : MonotoneOn jr1965f (Icc 2 c) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuousOn_jr1965f.mono (fun _ hx => lt_of_lt_of_le (by norm_num) hx.1))
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_jr1965f hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_jr1965f hx.1).deriv]
    apply div_nonneg _ (by linarith [hx.1])
    apply sub_nonneg.mpr
    exact (jr1965f_lt_jr1965F (by linarith [hx.1])).le.trans
      (hF ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hx.1], hx.2.le⟩ (by linarith))
theorem jr1965f_sub_one_lt_jr1965F {u : ℝ} (hu : 2 ≤ u) :
    jr1965f (u - 1) < jr1965F u := by
  by_cases hu3 : u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H : ℝ → ℝ := fun x => jr1965F x - jr1965f (x - 1)
  have hcont : ContinuousOn H (Icc 3 u) := by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3 : 0 < H 3 := by
    dsimp [H]
    rw [jr1965f_initial (by norm_num), sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH : H u ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c, hc, hzero, hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF := jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf := jr1965f_monotoneOn_of_upper_antitone hF
  have hf' : jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1], by linarith⟩
      ⟨by linarith [hc.1], le_rfl⟩ (by linarith)
  have hgap := jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
theorem antitoneOn_jr1965F : AntitoneOn jr1965F (Ioi 0) := by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx, hxy⟩ ⟨hy, le_rfl⟩ hxy
theorem monotoneOn_jr1965f : MonotoneOn jr1965f (Ioi 0) := by
  intro x hx y hy hxy
  by_cases hx2 : x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le, hxy⟩ ⟨by linarith, le_rfl⟩ hxy
theorem jr1965F_le_delayConstant {u : ℝ} (hu : 1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant := by
  have h := antitoneOn_jr1965F (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num : (1 : ℝ) ≤ 2), jr1965DelayConstant] using h
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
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
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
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
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
theorem abs_log_one_sub_add_le {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have hne : 1 - t ≠ 0 := ne_of_gt hpos
  have hub : log (1 - t) ≤ -t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : -t - 2 * t ^ 2 ≤ log (1 - t) := by
    have hrec2 : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hmul : t / (1 - t) ≤ t * (1 + 2 * t) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hrec2 (le_of_lt ht0)
    calc
      -t - 2 * t ^ 2 = -(t * (1 + 2 * t)) := by ring
      _ ≤ -(t / (1 - t)) := neg_le_neg hmul
      _ = 1 - (1 - t)⁻¹ := by field_simp [hne]; ring
      _ ≤ log (1 - t) := Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_le]
  constructor <;> nlinarith
end AnalyticNumberTheory.Mertens
end
/- TwinH2IwaniecProduct -/
section
open Filter Finset Real
open scoped BigOperators Topology
namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens
noncomputable def oddDensity (z : ℝ) : ℝ :=
  ∏ p ∈ oddSievePrimes z, (1 - 1 / ((p : ℝ) - 1))
end TwinH2.Iwaniec
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
variable {α : Type*}
inductive BoxPartition : List α → List α → List α → Prop
  | nil : BoxPartition [] [] []
  | left {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])
theorem BoxPartition.sublists {left right input : List α}
    (h : BoxPartition left right input) : left.Sublist input ∧ right.Sublist input := by
  induction h with
  | nil => exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | @left left right input a h ih =>
      exact ⟨ih.1.append_right [a],
        ih.2.trans (List.sublist_append_left input [a])⟩
  | @right left right input a h ih =>
      exact ⟨ih.1.trans (List.sublist_append_left input [a]),
        ih.2.append_right [a]⟩
theorem BoxPartition.perm {left right input : List α}
    (h : BoxPartition left right input) : (left ++ right).Perm input := by
  induction h with
  | nil => exact List.Perm.refl []
  | @left left right input a h ih =>
      have hswap := (List.perm_append_comm (l₁ := [a]) (l₂ := right)).append_left left
      have htail := ih.append_right [a]
      have hswap' : ((left ++ [a]) ++ right).Perm ((left ++ right) ++ [a]) := by
        simpa only [List.append_assoc] using hswap
      exact hswap'.trans htail
  | @right left right input a h ih =>
      simpa only [List.append_assoc] using ih.append_right [a]
theorem BoxPartition.prod_eq {left right input : List α}
    (h : BoxPartition left right input) (weight : α → ℝ) :
    (left.map weight).prod * (right.map weight).prod = (input.map weight).prod := by
  induction h with
  | nil => simp
  | left a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun p : ℝ => p * weight a) ih
  | right a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc] using
        congrArg (fun p : ℝ => p * weight a) ih
theorem append_fits_one_box {A B x M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbudget : (A * B) * x ^ 2 ≤ M * N) : A * x ≤ M ∨ B * x ≤ N := by
  by_contra h
  push Not at h
  have hstrict : M * N < (A * x) * (B * x) := calc
    M * N ≤ M * (B * x) := mul_le_mul_of_nonneg_left h.2.le hM
    _ < (A * x) * (B * x) :=
      mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt hN h.2)
  have heq : (A * x) * (B * x) = (A * B) * x ^ 2 := by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge hbudget) hstrict
def PrefixSquareBound (weight : α → ℝ) (D : ℝ) (input : List α) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    ((input.take i).map weight).prod * weight input[i] ^ 2 ≤ D
theorem prefixSquareBound_append_singleton_iff (weight : α → ℝ) (D : ℝ)
    (input : List α) (a : α) :
    PrefixSquareBound weight D (input ++ [a]) ↔
      PrefixSquareBound weight D input ∧
        (input.map weight).prod * weight a ^ 2 ≤ D := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simpa using Nat.lt_succ_of_lt hi)
      simpa only [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using h'
    · have h' := h input.length (by simp)
      simpa [List.getElem_append_right] using h'
  · rintro ⟨hprefix, hlast⟩ i hi
    by_cases hlt : i < input.length
    · simpa only [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using
        hprefix i hlt
    · have heq : i = input.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa [List.getElem_append_right] using hlast
theorem exists_boxPartition_of_prefixSquareBound (weight : α → ℝ) {M N : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (input : List α)
    (hprefix : PrefixSquareBound weight (M * N) input) :
    ∃ left right : List α, BoxPartition left right input ∧
      (left.map weight).prod ≤ M ∧ (right.map weight).prod ≤ N := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨[], [], BoxPartition.nil, by simpa using hM, by simpa using hN⟩
  | append_singleton input a ih =>
      obtain ⟨hprefix, hlast⟩ :=
        (prefixSquareBound_append_singleton_iff weight (M * N) input a).mp hprefix
      obtain ⟨left, right, hpart, hleft, hright⟩ := ih hprefix
      rw [← hpart.prod_eq weight] at hlast
      rcases append_fits_one_box (by linarith : 0 ≤ M) (by linarith : 0 ≤ N) hlast with
        hfits | hfits
      · exact ⟨left ++ [a], right, hpart.left a,
          by simpa using hfits, hright⟩
      · exact ⟨left, right ++ [a], hpart.right a,
          hleft, by simpa using hfits⟩
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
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
theorem primeBox_mul_apply (B : Finset ℕ) (g : ArithmeticFunction ℕ) (n : ℕ) :
    (primeBox B * g) n =
      ∑ p ∈ n.primeFactors, if p ∈ B then g (n / p) else 0 := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun p q => primeBox B p * g q)]
  calc
    ∑ p ∈ n.divisors, primeBox B p * g (n / p) =
        ∑ p ∈ n.primeFactors, primeBox B p * g (n / p) := by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_divisors.mpr ⟨hd, hn⟩
      · intro p hp hnot
        have hnp : ¬ p.Prime := by
          intro hprime
          exact hnot (Nat.mem_primeFactors.mpr
            ⟨hprime, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        simp [hnp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Nat.prime_of_mem_primeFactors hp, ite_mul]
theorem cardFactors_div_prime_add_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cardFactors n = 1 + cardFactors (n / p) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hquot : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos).ne'
  calc
    cardFactors n = cardFactors (p * (n / p)) :=
      congrArg cardFactors (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
    _ = _ := by rw [cardFactors_mul hprime.ne_zero hquot, cardFactors_apply_prime hprime]
theorem primeBox_pow_eq_zero_of_cardFactors_ne (B : Finset ℕ) (k n : ℕ)
    (h : cardFactors n ≠ k) : (primeBox B ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
      have hn : n ≠ 1 := by
        rintro rfl
        exact h cardFactors_one
      simp [hn]
  | succ k ih =>
      rw [pow_succ', primeBox_mul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : cardFactors (n / p) ≠ k := by
        intro heq
        apply h
        rw [cardFactors_div_prime_add_one hp, heq]
        omega
      simp [ih (n / p) hne]
theorem primeBox_pow_le_factorial (B : Finset ℕ) (k n : ℕ) :
    (primeBox B ^ k) n ≤ k.factorial := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n = 1 <;> simp [hn]
  | succ k ih =>
      by_cases h : cardFactors n = k + 1
      · rw [pow_succ', primeBox_mul_apply]
        calc
          ∑ p ∈ n.primeFactors, (if p ∈ B then (primeBox B ^ k) (n / p) else 0) ≤
              ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact ih (n / p)
            · exact Nat.zero_le _
          _ = n.primeFactors.card * k.factorial := by simp
          _ ≤ (k + 1) * k.factorial := by
            apply Nat.mul_le_mul_right
            calc
              n.primeFactors.card ≤ cardFactors n := List.toFinset_card_le _
              _ = k + 1 := h
          _ = (k + 1).factorial := (Nat.factorial_succ k).symm
      · rw [primeBox_pow_eq_zero_of_cardFactors_ne B (k + 1) n h]
        exact Nat.zero_le _
noncomputable def dividedPower (f : ArithmeticFunction ℝ) (k : ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial : ℝ)⁻¹ • f ^ k
@[simp]
theorem dividedPower_apply (f : ArithmeticFunction ℝ) (k n : ℕ) :
    dividedPower f k n = (f ^ k) n / k.factorial := by
  simp [dividedPower, div_eq_mul_inv, mul_comm]
theorem smul_convolution (r s : ℝ) (f g : ArithmeticFunction ℝ) :
    (r • f) * (s • g) = (r * s) • (f * g) := by
  ext n
  simp only [mul_apply, smul_map, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring
theorem dividedPower_split (f : ArithmeticFunction ℝ) (a b : ℕ) :
    dividedPower f (a + b) =
      (((a.factorial : ℝ) * b.factorial / (a + b).factorial) • dividedPower f a) *
        dividedPower f b := by
  unfold dividedPower
  rw [smul_smul, smul_convolution, ← pow_add]
  congr 1
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  field_simp
theorem factorial_ratio_pos (a b : ℕ) :
    0 < (a.factorial : ℝ) * b.factorial / (a + b).factorial := by
  positivity
theorem factorial_ratio_le_one (a b : ℕ) :
    (a.factorial : ℝ) * b.factorial / (a + b).factorial ≤ 1 := by
  have h : a.factorial * b.factorial ≤ (a + b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  apply (div_le_one (by positivity : (0 : ℝ) < (a + b).factorial)).mpr
  exact_mod_cast h
theorem real_natCast_pow (f : ArithmeticFunction ℕ) (k : ℕ) :
    (f : ArithmeticFunction ℝ) ^ k = (f ^ k : ArithmeticFunction ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, natCoe_mul]
noncomputable def boxWeight (B : Finset ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  dividedPower (primeBox B : ArithmeticFunction ℝ) k
theorem boxWeight_apply (B : Finset ℕ) (k n : ℕ) :
    boxWeight B k n = ((primeBox B ^ k) n : ℝ) / k.factorial := by
  simp [boxWeight, dividedPower_apply, real_natCast_pow]
theorem boxWeight_nonneg (B : Finset ℕ) (k n : ℕ) : 0 ≤ boxWeight B k n := by
  rw [boxWeight_apply]
  positivity
theorem boxWeight_le_one (B : Finset ℕ) (k n : ℕ) : boxWeight B k n ≤ 1 := by
  rw [boxWeight_apply]
  apply (div_le_one (by positivity : (0 : ℝ) < k.factorial)).mpr
  exact_mod_cast primeBox_pow_le_factorial B k n
theorem boxWeight_abs_le_one (B : Finset ℕ) (k n : ℕ) : |boxWeight B k n| ≤ 1 := by
  rw [abs_of_nonneg (boxWeight_nonneg B k n)]
  exact boxWeight_le_one B k n
theorem boxWeight_bounded_split (B : Finset ℕ) (a b : ℕ) :
    let left := ((a.factorial : ℝ) * b.factorial / (a + b).factorial) • boxWeight B a
    let right := boxWeight B b
    boxWeight B (a + b) = left * right ∧
      (∀ n, |left n| ≤ 1) ∧ (∀ n, |right n| ≤ 1) := by
  dsimp
  refine ⟨dividedPower_split _ a b, ?_, boxWeight_abs_le_one B b⟩
  intro n
  rw [smul_map, smul_eq_mul, abs_mul, abs_of_pos (factorial_ratio_pos a b)]
  exact mul_le_one₀ (factorial_ratio_le_one a b)
    (abs_nonneg _) (boxWeight_abs_le_one B a n)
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
theorem supportedAt_mono {f : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hQR : Q ≤ R) : SupportedAt f R :=
  fun n hn => (hf n hn).trans hQR
theorem supportedAt_smul (r : ℝ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (r • f) Q := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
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
theorem supportedAt_pow {f : ArithmeticFunction ℝ} {U : ℝ}
    (hf : SupportedAt f U) (hU : 0 ≤ U) (k : ℕ) :
    SupportedAt (f ^ k) (U ^ k) := by
  induction k with
  | zero => simpa using supportedAt_one
  | succ k ih =>
      simpa only [pow_succ] using supportedAt_mul ih hf (pow_nonneg hU k)
theorem primeBox_supportedAt (B : Finset ℕ) {U : ℝ}
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) :
    SupportedAt (primeBox B : ArithmeticFunction ℝ) U := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply, h] at hn
theorem boxWeight_supportedAt (B : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) (k : ℕ) :
    SupportedAt (boxWeight B k) (U ^ k) :=
  supportedAt_smul _ (supportedAt_pow (primeBox_supportedAt B hB) hU k)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxSquarefree -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem primeBox_pow_squarefree (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    (primeBox B ^ k) n = k.factorial := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 :=
        (cardFactors_eq_zero_iff_eq_zero_or_one.mp hk).resolve_left hn.ne_zero
      simp [hn1]
  | succ k ih =>
      have hcard : n.primeFactors.card = k + 1 := by
        calc
          n.primeFactors.card = n.primeFactorsList.length :=
            List.toFinset_card_of_nodup
              ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)
          _ = k + 1 := hk
      rw [pow_succ', primeBox_mul_apply]
      calc
        (∑ p ∈ n.primeFactors,
            if p ∈ B then (primeBox B ^ k) (n / p) else 0) =
          ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [if_pos (hB hp)]
            have hd : n / p ∣ n :=
              ⟨p, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm⟩
            apply ih (fun x hx => hn x (dvd_trans hx hd))
              ((Nat.primeFactors_mono hd hn.ne_zero).trans hB)
            have hcount := cardFactors_div_prime_add_one hp
            omega
        _ = (k + 1) * k.factorial := by simp [hcard]
        _ = (k + 1).factorial := (Nat.factorial_succ k).symm
theorem boxWeight_squarefree_eq_one (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    boxWeight B k n = 1 := by
  rw [boxWeight_apply, primeBox_pow_squarefree B k hn hB hk]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero k)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
theorem primeSupported_mono {B C : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hBC : B ⊆ C) : PrimeSupported C f :=
  fun n hn => (hf n hn).trans hBC
theorem primeSupported_smul {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (r : ℝ) : PrimeSupported B (r • f) := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem primeSupported_one (B : Finset ℕ) :
    PrimeSupported B (1 : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn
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
theorem primeSupported_pow {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (k : ℕ) : PrimeSupported B (f ^ k) := by
  induction k with
  | zero => simpa using primeSupported_one B
  | succ k ih =>
      simpa only [pow_succ, Finset.union_self] using primeSupported_mul ih hf
theorem boxWeight_primeSupported (B : Finset ℕ) (k : ℕ) :
    PrimeSupported B (boxWeight B k) :=
  primeSupported_smul (primeSupported_pow (primeBox_primeSupported B) k) _
theorem primeSupported_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i)) :
    PrimeSupported (s.biUnion B) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using primeSupported_one ∅
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.biUnion_insert]
      apply primeSupported_mul (hf i (Finset.mem_insert_self i s))
      exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem boundedOne_prod_of_pairwise_disjoint {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i))
    (hb : ∀ i ∈ s, BoundedOne (f i)) : BoundedOne (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases hn : n = 1 <;> simp [hn]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      rw [Finset.prod_insert hi]
      apply boundedOne_mul_of_disjoint his
        (hf i (Finset.mem_insert_self i s))
        (primeSupported_prod s B f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hb i (Finset.mem_insert_self i s))
      exact ih hpair (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
noncomputable def boxProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, boxWeight (B i) (k i)
noncomputable def boxLeftProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, (((a i).factorial : ℝ) * (b i).factorial / (a i + b i).factorial) •
    boxWeight (B i) (a i)
theorem boxProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxProduct s B k) :=
  primeSupported_prod s B _ (fun i _ => boxWeight_primeSupported (B i) (k i))
theorem boxProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxProduct s B k) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => boxWeight_primeSupported (B i) (k i))
    (fun i _ => boxWeight_abs_le_one (B i) (k i))
theorem boxLeftProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxLeftProduct s B a b) :=
  primeSupported_prod s B _
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
theorem boxLeftProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxLeftProduct s B a b) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
    (fun i _ => (boxWeight_bounded_split (B i) (a i) (b i)).2.1)
theorem boxProduct_split {ι : Type*} (s : Finset ι) (B : ι → Finset ℕ)
    (k a b : ι → ℕ) (hab : ∀ i ∈ s, a i + b i = k i) :
    boxProduct s B k = boxLeftProduct s B a b * boxProduct s B b := by
  unfold boxProduct boxLeftProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hab i hi]
  exact (boxWeight_bounded_split (B i) (a i) (b i)).1
theorem smallWeight_boxProduct_bounded_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k a b : ι → ℕ)
    (hab : ∀ i ∈ s, a i + b i = k i)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (hψb : BoundedOne ψ) :
    ψ * boxProduct s B k = (ψ * boxLeftProduct s B a b) * boxProduct s B b ∧
      BoundedOne (ψ * boxLeftProduct s B a b) ∧ BoundedOne (boxProduct s B b) := by
  refine ⟨?_, ?_, boxProduct_boundedOne s B b hdisj⟩
  · rw [boxProduct_split s B k a b hab, mul_assoc]
  · exact boundedOne_mul_of_disjoint hsep hψ
      (boxLeftProduct_primeSupported s B a b) hψb
      (boxLeftProduct_boundedOne s B a b hdisj)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxCoefficients -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem mul_apply_of_primeSupported {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) :
    (f * g) (m * n) = f m * g n := by
  rw [mul_apply]
  apply Finset.sum_eq_single_of_mem (m, n)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hm hn⟩)
  intro d hd hne
  by_contra hterm
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hterm
  have hd0 : d.1 ≠ 0 := by
    rintro h
    exact hfd (by simp [h])
  have hd1 : d.2 ≠ 0 := by
    rintro h
    exact hgd (by simp [h])
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdn := coprime_of_separated_primes hBC hd0 hn (hf _ hfd) hnC
  have hmd := coprime_of_separated_primes hBC hm hd1 hmB (hg _ hgd)
  have hfirst : d.1 = m := by
    apply Nat.dvd_antisymm
    · apply hdn.dvd_of_dvd_mul_right
      rw [← heq]
      exact dvd_mul_right _ _
    · apply hmd.dvd_of_dvd_mul_right
      rw [heq]
      exact dvd_mul_right _ _
  apply hne
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)
  simpa only [hfirst] using heq
theorem boxWeight_squarefree_eq_indicator (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) :
    boxWeight B k n = if n.primeFactors ⊆ B ∧ n.primeFactors.card = k then 1 else 0 := by
  have hcard : cardFactors n = n.primeFactors.card := by
    exact (List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)).symm
  by_cases hB : n.primeFactors ⊆ B
  · by_cases hk : n.primeFactors.card = k
    · rw [if_pos ⟨hB, hk⟩]
      exact boxWeight_squarefree_eq_one B k hn hB (hcard.trans hk)
    · rw [if_neg (fun h => hk h.2), boxWeight_apply,
        primeBox_pow_eq_zero_of_cardFactors_ne B k n (by simpa [hcard] using hk)]
      simp
  · rw [if_neg (fun h => hB h.1)]
    by_contra hne
    exact hB (boxWeight_primeSupported B k n hne)
private theorem squarefree_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (P.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hP p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
private theorem split_prime_product (P B : Finset ℕ) :
    (P ∩ B).prod id * (P \ B).prod id = P.prod id := by
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · exact Finset.disjoint_left.mpr
      (fun p hp hq => (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mp hp).2)
private theorem boxProduct_primeProduct_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hsub : P ⊆ s.biUnion B) :
    boxProduct s B k (P.prod id) =
      if ∀ i ∈ s, (P ∩ B i).card = k i then 1 else 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
      have hP0 : P = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [boxProduct, hP0]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      have hPL : ∀ p ∈ P ∩ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_inter.mp hp).1
      have hPR : ∀ p ∈ P \ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_sdiff.mp hp).1
      have hRsub : P \ B i ⊆ s.biUnion B := by
        intro p hp
        have hm := hsub (Finset.mem_sdiff.mp hp).1
        rw [Finset.biUnion_insert, Finset.mem_union] at hm
        exact hm.resolve_left (Finset.mem_sdiff.mp hp).2
      have hpfL : ((P ∩ B i).prod id).primeFactors = P ∩ B i :=
        Nat.primeFactors_prod hPL
      have hpfR : ((P \ B i).prod id).primeFactors = P \ B i :=
        Nat.primeFactors_prod hPR
      have hcounts : (∀ j ∈ s, ((P \ B i) ∩ B j).card = k j) ↔
          ∀ j ∈ s, (P ∩ B j).card = k j := by
        have hsets : ∀ j ∈ s, (P \ B i) ∩ B j = P ∩ B j := by
          intro j hj
          have hd := Finset.disjoint_left.mp
            (hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
              (by intro heq; exact hi (heq ▸ hj)))
          ext p
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, fun hp => hd hp h.2⟩, h.2⟩
        exact ⟨fun h j hj => (hsets j hj) ▸ h j hj,
          fun h j hj => (hsets j hj).symm ▸ h j hj⟩
      have hprod : boxProduct (insert i s) B k = boxWeight (B i) (k i) * boxProduct s B k := by
        simp only [boxProduct, Finset.prod_insert hi]
      rw [hprod, ← split_prime_product P (B i),
        mul_apply_of_primeSupported his (boxWeight_primeSupported (B i) (k i))
          (boxProduct_primeSupported s B k)
          (squarefree_prime_product _ hPL).ne_zero (squarefree_prime_product _ hPR).ne_zero
          (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B i ⊆ B i))
          (by simpa only [hpfR] using hRsub),
        boxWeight_squarefree_eq_indicator (B i) (k i) (squarefree_prime_product _ hPL),
        ih hpair (P \ B i) hPR hRsub]
      simp only [hpfL, Finset.inter_subset_right, true_and, hcounts,
        Finset.forall_mem_insert]
      split_ifs <;> simp_all
theorem boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    boxProduct s B k (P.prod id) =
      if P ⊆ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i) then 1 else 0 := by
  by_cases hsub : P ⊆ s.biUnion B
  · simpa only [hsub, true_and] using
      boxProduct_primeProduct_of_subset s B k hdisj P hP hsub
  · rw [if_neg (fun h => hsub h.1)]
    by_contra hne
    have hs := boxProduct_primeSupported s B k (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)
theorem smallWeight_boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (ψ * boxProduct s B k) (P.prod id) =
      if P ⊆ B₀ ∪ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i)
      then ψ ((P ∩ B₀).prod id) else 0 := by
  by_cases hsub : P ⊆ B₀ ∪ s.biUnion B
  · have hPL : ∀ p ∈ P ∩ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_inter.mp hp).1
    have hPR : ∀ p ∈ P \ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_sdiff.mp hp).1
    have hRsub : P \ B₀ ⊆ s.biUnion B := by
      intro p hp
      exact (Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hp).1)).resolve_left
        (Finset.mem_sdiff.mp hp).2
    have hpfL : ((P ∩ B₀).prod id).primeFactors = P ∩ B₀ :=
      Nat.primeFactors_prod hPL
    have hpfR : ((P \ B₀).prod id).primeFactors = P \ B₀ :=
      Nat.primeFactors_prod hPR
    have hcounts : (∀ i ∈ s, ((P \ B₀) ∩ B i).card = k i) ↔
        ∀ i ∈ s, (P ∩ B i).card = k i := by
      have hsets : ∀ i ∈ s, (P \ B₀) ∩ B i = P ∩ B i := by
        intro i hi
        ext p
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, fun hp => Finset.disjoint_left.mp hsep hp
            (Finset.mem_biUnion.mpr ⟨i, hi, h.2⟩)⟩, h.2⟩
      exact ⟨fun h i hi => (hsets i hi) ▸ h i hi,
        fun h i hi => (hsets i hi).symm ▸ h i hi⟩
    rw [← split_prime_product P B₀,
      mul_apply_of_primeSupported hsep hψ (boxProduct_primeSupported s B k)
        (squarefree_prime_product _ hPL).ne_zero (squarefree_prime_product _ hPR).ne_zero
        (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B₀ ⊆ B₀))
        (by simpa only [hpfR] using hRsub),
      boxProduct_primeProduct_eq_indicator s B k hdisj (P \ B₀) hPR]
    simp only [hsub, hRsub, true_and, hcounts]
    split_ifs <;> simp
  · rw [if_neg (fun h => hsub h.1)]
    by_contra hne
    have hs := primeSupported_mul hψ (boxProduct_primeSupported s B k) (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)
theorem smallWeight_boxProduct_squarefree_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    {n : ℕ} (hn : Squarefree n) :
    (ψ * boxProduct s B k) n =
      if n.primeFactors ⊆ B₀ ∪ s.biUnion B ∧
        (∀ i ∈ s, (n.primeFactors ∩ B i).card = k i)
      then ψ ((n.primeFactors ∩ B₀).prod id) else 0 := by
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hn] using
    smallWeight_boxProduct_primeProduct_eq_indicator s B k hdisj B₀ ψ hsep hψ
      n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LinearSieve.FiniteWeights -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def IsUpperMoebiusOn (P : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d
def IsLowerMoebiusOn (P : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0
def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors
noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)
private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hbase, if_pos hins, if_pos heven, if_neg hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hbase, if_neg heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [if_neg hbase, if_neg hins]
      norm_num
private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)
theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))
theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LinearSieve.RosserChains -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors
noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))
theorem sorted_prefix_toFinset_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    ((s.sort (· ≥ ·)).take (i + 1)).toFinset =
      s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) := by
  symm
  ext q
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hq, hle⟩
    obtain ⟨j, hj, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq)
    have hji := (s.sortedGT_sort.getElem_le_getElem_iff).mp hle
    exact List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  · intro hq
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hq
    refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (by omega)), ?_⟩
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr (by omega)
theorem sorted_prefix_card_eq_filter_ge (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  rw [← sorted_prefix_toFinset_eq_filter_ge s i hi,
    List.toFinset_card_of_nodup (Finset.sort_nodup s (· ≥ ·)).take,
    List.length_take]
  exact Nat.min_eq_left (by omega)
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']
private theorem upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by
  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num
private theorem sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)
theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open LiLiuPrereqWFBoxAllocation
variable {ι : Type*}
def CubicPrefixBound (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D
structure Admissible (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop where
  one_le : ∀ a ∈ input, 1 ≤ b a
  decreasing : ∀ (i j : ℕ) (hi : i < input.length) (hj : j < input.length),
    i ≤ j → b input[j] ≤ b input[i]
  head_lt_sqrt : ∀ (h : 0 < input.length), b input[0] < Real.sqrt D
  cubic : CubicPrefixBound upper b D input
variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}
theorem head_lt_sqrt_iff_sq_lt (hone : ∀ a ∈ input, 1 ≤ b a)
    (h : 0 < input.length) :
    b input[0] < Real.sqrt D ↔ b input[0] ^ 2 < D :=
  Real.lt_sqrt (le_trans (by norm_num) (hone _ (List.getElem_mem h)))
theorem Admissible.head_sq_lt (h : Admissible upper b D input)
    (hinput : 0 < input.length) : b input[0] ^ 2 < D :=
  (head_lt_sqrt_iff_sq_lt h.one_le hinput).mp (h.head_lt_sqrt hinput)
theorem Admissible.prefix_prod_nonneg (h : Admissible upper b D input) (i : ℕ) :
    0 ≤ ((input.take i).map b).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by norm_num) (h.one_le a (List.mem_of_mem_take ha))
theorem Admissible.prefix_square_lt (h : Admissible upper b D input)
    (i : ℕ) (hi : i < input.length) :
    ((input.take i).map b).prod * b input[i] ^ 2 < D := by
  by_cases hpar : i % 2 = (if upper then 0 else 1)
  · have hone := h.one_le _ (List.getElem_mem hi)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega))
        (h.prefix_prod_nonneg i))
      (h.cubic i hi hpar)
  · cases i with
    | zero => simpa using h.head_sq_lt hi
    | succ j =>
        have hj : j < input.length := by omega
        have hprev : j % 2 = (if upper then 0 else 1) := by
          cases upper <;> simp_all <;> omega
        have hcur0 : 0 ≤ b input[j + 1] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hi))
        have hprev0 : 0 ≤ b input[j] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hj))
        have hsq : b input[j + 1] ^ 2 ≤ b input[j] ^ 2 :=
          (sq_le_sq₀ hcur0 hprev0).mpr (h.decreasing j (j + 1) hj hi (by omega))
        calc
          ((input.take (j + 1)).map b).prod * b input[j + 1] ^ 2 =
              (((input.take j).map b).prod * b input[j]) * b input[j + 1] ^ 2 := by
            rw [List.take_succ_eq_append_getElem hj]
            simp only [List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
          _ ≤ (((input.take j).map b).prod * b input[j]) * b input[j] ^ 2 :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (h.prefix_prod_nonneg j) hprev0)
          _ = ((input.take j).map b).prod * b input[j] ^ 3 := by ring
          _ < D := h.cubic j hj hprev
theorem Admissible.prefixSquareBound (h : Admissible upper b D input) :
    PrefixSquareBound b D input :=
  fun i hi => (h.prefix_square_lt i hi).le
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
theorem supportedAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (U : ι → ℝ)
    (hf : ∀ i ∈ s, SupportedAt (f i) (U i)) (hU : ∀ i ∈ s, 0 ≤ U i) :
    SupportedAt (∏ i ∈ s, f i) (∏ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simpa using supportedAt_one
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact supportedAt_mul (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hU j (Finset.mem_insert_of_mem hj)))
        (hU i (Finset.mem_insert_self i s))
theorem boxProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxProduct s B k) (∏ i ∈ s, U i ^ k i) :=
  supportedAt_prod s _ _ (fun i hi => boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _)
    (fun i hi => pow_nonneg (hU i hi) _)
theorem boxLeftProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxLeftProduct s B a b) (∏ i ∈ s, U i ^ a i) :=
  supportedAt_prod s _ _
    (fun i hi => supportedAt_smul _
      (boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _))
    (fun i hi => pow_nonneg (hU i hi) _)
theorem prod_pow_list_count_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (l : List ι) (U : ι → ℝ) (hl : l.toFinset ⊆ s) :
    (∏ i ∈ s, U i ^ l.count i) = (l.map U).prod := by
  rw [Finset.prod_list_map_count]
  symm
  apply Finset.prod_subset hl
  intro i _ hi
  have hni : i ∉ l := fun h => hi (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero.mpr hni]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFGeometry -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
open LiLiuPrereqWFAdmissibility
theorem prefixSquareBound_rpow {ι : Type*} (input : List ι) (b : ι → ℝ)
    {D t : ℝ} (hb : ∀ i ∈ input, 0 ≤ b i) (ht : 0 ≤ t)
    (hprefix : PrefixSquareBound b D input) :
    PrefixSquareBound (fun i => b i ^ t) (D ^ t) input := by
  intro i hi
  have hbi := hb _ (List.getElem_mem hi)
  have hp : 0 ≤ ((input.take i).map b).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hb j (List.mem_of_mem_take hj)
  have hpow : (b input[i] ^ t) ^ 2 = (b input[i] ^ 2) ^ t := by
    rw [← Real.rpow_natCast (b input[i] ^ t) 2, ← Real.rpow_mul hbi,
      mul_comm t, Real.rpow_natCast_mul hbi]
  change ((input.take i).map (fun j => b j ^ t)).prod *
    (b input[i] ^ t) ^ 2 ≤ D ^ t
  rw [Real.list_prod_map_rpow' _ b (fun j hj => hb j (List.mem_of_mem_take hj)), hpow,
    ← Real.mul_rpow hp (sq_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg hp (sq_nonneg _)) (hprefix i hi) ht
theorem admissible_dilated_prefix {ι : Type*} {upper : Bool} {input : List ι}
    {b : ι → ℝ} {D θ : ℝ} (h : Admissible upper b D input) (hθ : 0 ≤ θ) :
    PrefixSquareBound (fun i => b i ^ (1 + θ)) (D ^ (1 + θ)) input :=
  prefixSquareBound_rpow input b (fun i hi => (h.one_le i hi).trans' zero_le_one)
    (by linarith) h.prefixSquareBound
theorem list_smallWeight_boxProduct_factors {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S M N : ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U (M * N) input) :
    ∃ f g : ArithmeticFunction ℝ,
      BoundedOne f ∧ SupportedAt f (S * M) ∧ BoundedOne g ∧ SupportedAt g N ∧
      ψ * boxProduct input.toFinset B input.count = f * g := by
  obtain ⟨left, right, hpart, hleft, hright⟩ :=
    exists_boxPartition_of_prefixSquareBound U hM hN input hprefix
  have hleftsub : left.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.1.subset (List.mem_toFinset.mp hi))
  have hrightsub : right.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.2.subset (List.mem_toFinset.mp hi))
  have hcounts : ∀ i ∈ input.toFinset, left.count i + right.count i = input.count i := by
    intro i _
    simpa only [List.count_append] using hpart.perm.count_eq i
  obtain ⟨heq, hfb, hgb⟩ := smallWeight_boxProduct_bounded_split
    input.toFinset B input.count left.count right.count hcounts hdisj B₀ ψ hsep hψ hψb
  refine ⟨_, _, hfb, ?_, hgb, ?_, heq⟩
  · apply supportedAt_mul hψs _ hS
    apply supportedAt_mono (boxLeftProduct_supportedAt _ _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ left U hleftsub]
    exact hleft
  · apply supportedAt_mono (boxProduct_supportedAt _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ right U hrightsub]
    exact hright
theorem small_level_le_large_factor {S T A B : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T) (hA : 1 ≤ A) (hBA : B ≤ A)
    (hsplit : A * B = S * T) : S ≤ A := by
  by_contra h
  have hAS : A < S := lt_of_not_ge h
  have hAA : A * B ≤ A * A :=
    mul_le_mul_of_nonneg_left hBA (le_trans zero_le_one hA)
  have hSS : S * S ≤ S * T :=
    mul_le_mul_of_nonneg_left hST (le_trans zero_le_one hS)
  nlinarith
theorem list_smallWeight_boxProduct_wellFactorable {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S T : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U T input) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (S * T) := by
  have hS₀ : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hQ : 1 ≤ S * T := by
    simpa using mul_le_mul hS (hS.trans hST) zero_le_one hS₀.le
  have hordered : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → C ≤ A → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hCA hsplit
    have hSA := small_level_le_large_factor hS hST hA hCA hsplit
    have hM : 1 ≤ A / S := (le_div_iff₀ hS₀).mpr (by simpa using hSA)
    have hMN : A / S * C = T := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hS₀.ne').mpr
      simpa only [mul_comm S T] using hsplit
    have hp : PrefixSquareBound U (A / S * C) input := by
      simpa only [hMN] using hprefix
    obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ := list_smallWeight_boxProduct_factors
      input B U B₀ ψ hS₀.le hM hC hU hB hdisj hsep hψ hψb hψs hp
    have hcancel : S * (A / S) = A := by field_simp
    exact ⟨f, g, hf, by simpa only [hcancel] using hfs, hg, hgs, heq⟩
  have hall : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hsplit
    rcases le_total C A with hCA | hAC
    · exact hordered A C hA hC hCA hsplit
    · obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ :=
        hordered C A hC hA hAC (by simpa only [mul_comm] using hsplit)
      exact ⟨g, f, hg, hgs, hf, hfs, heq.trans (mul_comm f g)⟩
  refine ⟨hQ, boundedOne_mul_of_disjoint hsep hψ
    (boxProduct_primeSupported _ _ _) hψb (boxProduct_boundedOne _ _ _ hdisj), ?_, hall⟩
  obtain ⟨f, g, _, hf, _, hg, heq⟩ := hall (S * T) 1 hQ le_rfl (mul_one _)
  rw [heq]
  simpa only [mul_one] using supportedAt_mul hf hg (le_trans zero_le_one hQ)
theorem admissible_smallWeight_wellFactorable {ι : Type*} [DecidableEq ι]
    {upper : Bool} (input : List ι) (B : ι → Finset ℕ) (b : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper b D input)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ b i ^ (1 + θ))
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ)
    (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (D ^ (1 + ε + θ)) := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have heq : D ^ (1 + ε + θ) = D ^ ε * D ^ (1 + θ) := by
    rw [← Real.rpow_add hD₀]
    congr 1
    ring
  rw [heq]
  exact list_smallWeight_boxProduct_wellFactorable input B (fun i => b i ^ (1 + θ)) B₀ ψ
    (Real.one_le_rpow hD hε) (Real.rpow_le_rpow_of_exponent_le hD hεθ)
    (fun i hi => Real.rpow_nonneg (le_trans zero_le_one
      (hadm.one_le i (List.mem_toFinset.mp hi))) _) hB hdisj hsep hψ hψb hψs
    (admissible_dilated_prefix hadm hθ)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFGeometricBoxes -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
noncomputable def geometricLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)
theorem geometricLower_one_le {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) (j : ℕ) :
    1 ≤ geometricLower D ε θ j :=
  Real.one_le_rpow hD (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
theorem geometricLower_monotone {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) :
    Monotone (geometricLower D ε θ) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hD
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) (sq_nonneg ε))
theorem geometricLower_succ {D ε θ : ℝ} (hD : 0 ≤ D) (j : ℕ) :
    geometricLower D ε θ (j + 1) = geometricLower D ε θ j ^ (1 + θ) := by
  unfold geometricLower
  rw [← Real.rpow_mul hD, pow_succ (1 + θ) j, mul_assoc]
noncomputable def geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p : ℝ) ∧
    (p : ℝ) < geometricLower D ε θ (j + 1))
@[simp]
theorem mem_geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j p : ℕ) :
    p ∈ geometricPrimeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
      geometricLower D ε θ j ≤ (p : ℝ) ∧
      (p : ℝ) < geometricLower D ε θ (j + 1) := by
  classical
  simp only [geometricPrimeBox, Finset.mem_filter]
theorem geometricPrimeBox_upper (P : Finset ℕ) {D ε θ : ℝ} (hD : 0 ≤ D)
    (j p : ℕ) (hp : p ∈ geometricPrimeBox P D ε θ j) :
    (p : ℝ) < geometricLower D ε θ j ^ (1 + θ) := by
  rw [← geometricLower_succ hD]
  exact (mem_geometricPrimeBox _ _ _ _ _ _).mp hp |>.2.2.2
theorem geometricPrimeBox_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (geometricPrimeBox P D ε θ i) (geometricPrimeBox P D ε θ j) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_, _, hil, hiu⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpi
  obtain ⟨_, _, hjl, hju⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hjl)) hiu
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hil)) hju
noncomputable def geometricSmallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
theorem geometricSmallPrimes_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) (s : Finset ℕ) :
    Disjoint (geometricSmallPrimes P D ε) (s.biUnion (geometricPrimeBox P D ε θ)) := by
  classical
  simp only [Finset.disjoint_biUnion_right]
  intro j _
  apply Finset.disjoint_left.mpr
  intro p hp hpb
  have hsmall : (p : ℝ) < D ^ (ε ^ 2) := (Finset.mem_filter.mp hp).2.2
  have hlarge := ((mem_geometricPrimeBox _ _ _ _ _ _).mp hpb).2.2.1
  have hzero := geometricLower_monotone (ε := ε) hD hθ (Nat.zero_le j)
  have hbase : D ^ (ε ^ 2) ≤ geometricLower D ε θ j := by
    simpa only [geometricLower, pow_zero, mul_one] using hzero
  exact (not_lt_of_ge (hbase.trans hlarge)) hsmall
noncomputable def geometricBoxTerm (P : Finset ℕ) (D ε θ : ℝ)
    (input : List ℕ) (ψ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count
theorem geometricBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε θ : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper (geometricLower D ε θ) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε θ input ψ) (D ^ (1 + ε + θ)) := by
  apply admissible_smallWeight_wellFactorable input (geometricPrimeBox P D ε θ)
    (geometricLower D ε θ) (geometricSmallPrimes P D ε) ψ hD hε hθ hεθ hadm
  · intro j _ p hp _
    exact (geometricPrimeBox_upper P (le_trans zero_le_one hD) j p hp).le
  · intro i _ j _ hij
    exact geometricPrimeBox_disjoint P hD hθ hij
  · exact geometricSmallPrimes_disjoint P hD hθ _
  · exact hψp
  · exact hψb
  · exact hψs
theorem iwaniec_boxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε (ε ^ 9) input ψ) (D ^ (1 + ε + ε ^ 9)) :=
  geometricBoxTerm_wellFactorable P input ψ (by linarith) hε.le
    (pow_nonneg hε.le _) (by nlinarith [pow_nonneg hε.le 9]) hadm hψp hψb hψs
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
def LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
noncomputable def lowerWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      LowerAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem lowerWeight_apply (M n : ℕ) (L : ℝ) :
    lowerWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl
theorem lowerWeight_eq_producer (M : ℕ) (L : ℝ) :
    (lowerWeight M L : ℕ → ℝ) = LinearSieve.lowerRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [lowerWeight_apply, LinearSieve.lowerRosserWeight,
    LinearSieve.LowerRosserAdmissible, LinearSieve.LowerRosserAdmissibleSet,
    LowerAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]
theorem lowerWeight_active {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [lowerWeight_apply, if_neg hn] at h
  exact h rfl
theorem lowerWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (lowerWeight M L) := by
  intro n
  rw [lowerWeight_apply]
  split <;> simp
theorem lowerWeight_lt_level {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (lowerWeight_active h).2.1
theorem lowerWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (lowerWeight M L) L :=
  fun _ hn => (lowerWeight_lt_level hn).le
theorem lowerWeight_dvd {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (lowerWeight_active h).1).1
theorem lowerWeight_squarefree {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (h : lowerWeight M L n ≠ 0) : Squarefree n :=
  Squarefree.squarefree_of_dvd (lowerWeight_dvd h) hM
@[simp]
theorem lowerWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    lowerWeight M L 1 = 1 := by
  simp [lowerWeight_apply, Nat.mem_divisors, hM, hL, LowerAdmissibleSet]
theorem lowerWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (lowerWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (lowerWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub
theorem primeProduct_squarefree (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : Squarefree (B.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hB p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hB p hp) (hB q hq)).mpr hpq)
noncomputable def lowerSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem smallPrimes_prime (P : Finset ℕ) (D ε : ℝ) :
    ∀ p ∈ geometricSmallPrimes P D ε, p.Prime :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1
theorem lowerSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (lowerSmallWeight P D ε) :=
  lowerWeight_boundedOne _ _
theorem lowerSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (lowerSmallWeight P D ε) :=
  lowerWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem lowerSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (lowerSmallWeight P D ε) (D ^ ε) :=
  lowerWeight_supportedAt _ _
theorem lowerSmallWeight_squarefree {P : Finset ℕ} {D ε : ℝ} {n : ℕ}
    (hn : lowerSmallWeight P D ε n ≠ 0) : Squarefree n :=
  lowerWeight_squarefree
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) hn
@[simp]
theorem lowerSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : lowerSmallWeight P D ε 1 = 1 := by
  apply lowerWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε
theorem smallPrime_lt_level (P : Finset ℕ) {D ε : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {p : ℕ}
    (hp : p ∈ geometricSmallPrimes P D ε) : (p : ℝ) < D ^ ε := by
  apply lt_of_lt_of_le (Finset.mem_filter.mp hp).2.2
  exact Real.rpow_le_rpow_of_exponent_le hD (by nlinarith)
noncomputable def lowerBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (lowerSmallWeight P D ε)
theorem iwaniec_lowerBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (lowerBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (lowerSmallWeight P D ε)
    hD hε hεsmall hadm (lowerSmallWeight_primeSupported P D ε)
    (lowerSmallWeight_boundedOne P D ε) (lowerSmallWeight_supportedAt P D ε)
noncomputable def setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0
theorem admissible_insert_min_of_even
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerAdmissibleSet L s)
    (heven : Even s.card) : LowerAdmissibleSet L (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r => q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr => by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h => hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r => p ≤ r) =
        s.filter (fun r => p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
theorem admissible_of_insert_min
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerAdmissibleSet L (insert q s)) :
    LowerAdmissibleSet L s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r => p ≤ r) =
      s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
theorem prod_insert_min_lt_of_even
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqL : (q : ℝ) < L) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerAdmissibleSet L s) (heven : Even s.card) :
    (((insert q s).prod id : ℕ) : ℝ) < L := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqL
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr => Finset.min'_le s r hr
    have hfilter : s.filter (fun r => p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    have hqp2real : (q : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hqp2
    rw [Finset.prod_insert hqs, Nat.cast_mul]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_right hqp2real (Nat.cast_nonneg (s.prod id))) htest
theorem sum_powerset_insert_pairs (f : Finset ℕ → ℝ)
    {q : ℕ} {T : Finset ℕ} (hqT : q ∉ T) :
    ∑ s ∈ (insert q T).powerset, f s =
      ∑ s ∈ T.powerset, (f s + f (insert q s)) := by
  rw [Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
theorem sum_divisors_eq_sum_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  exact LinearSieve.Internal.sum_divisors_eq_sum_primeFactors_powerset hn f
theorem lowerWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    lowerWeight M L (s.prod id) = setWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [lowerWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, setWeight]
theorem lowerWeight_divisor_sum {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (hL : ∀ p ∈ M.primeFactors, (p : ℝ) < L) (hn : n ∣ M) :
    ∑ d ∈ n.divisors, lowerWeight M L d ≤ if n = 1 then 1 else 0 := by
  simp_rw [lowerWeight_eq_producer]
  exact LinearSieve.lowerRosserWeight_divisor_sum
    (LinearSieve.lowerRosserWeight_certificate hM hM.ne_zero
      (fun p hp => Nat.lt_ceil.mpr (hL p hp))) hn
theorem lowerSmallWeight_divisor_sum (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    ∑ d ∈ n.divisors, lowerSmallWeight P D ε d ≤ if n = 1 then 1 else 0 := by
  apply lowerWeight_divisor_sum
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) _ hn
  intro p hp
  have hmem : p ∈ geometricSmallPrimes P D ε := by
    simpa only [id_eq, Nat.primeFactors_prod (smallPrimes_prime P D ε)] using hp
  exact smallPrime_lt_level P hD hε hε1 hmem
def UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
noncomputable def upperWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      UpperAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem upperWeight_apply (M n : ℕ) (L : ℝ) :
    upperWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl
theorem upperWeight_eq_producer (M : ℕ) (L : ℝ) :
    (upperWeight M L : ℕ → ℝ) = LinearSieve.upperRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [upperWeight_apply, LinearSieve.upperRosserWeight,
    LinearSieve.UpperRosserAdmissible, LinearSieve.UpperRosserAdmissibleSet,
    UpperAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]
theorem upperWeight_active {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [upperWeight_apply, if_neg hn] at h
  exact h rfl
theorem upperWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (upperWeight M L) := by
  intro n
  rw [upperWeight_apply]
  split <;> simp
theorem upperWeight_lt_level {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (upperWeight_active h).2.1
theorem upperWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (upperWeight M L) L :=
  fun _ hn => (upperWeight_lt_level hn).le
theorem upperWeight_dvd {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (upperWeight_active h).1).1
theorem upperWeight_squarefree {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (h : upperWeight M L n ≠ 0) : Squarefree n :=
  Squarefree.squarefree_of_dvd (upperWeight_dvd h) hM
@[simp]
theorem upperWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    upperWeight M L 1 = 1 := by
  simp [upperWeight_apply, Nat.mem_divisors, hM, hL, UpperAdmissibleSet]
theorem upperWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (upperWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (upperWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub
noncomputable def upperSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem upperSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (upperSmallWeight P D ε) :=
  upperWeight_boundedOne _ _
theorem upperSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (upperSmallWeight P D ε) :=
  upperWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem upperSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (upperSmallWeight P D ε) (D ^ ε) :=
  upperWeight_supportedAt _ _
theorem upperSmallWeight_squarefree {P : Finset ℕ} {D ε : ℝ} {n : ℕ}
    (hn : upperSmallWeight P D ε n ≠ 0) : Squarefree n :=
  upperWeight_squarefree
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) hn
@[simp]
theorem upperSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : upperSmallWeight P D ε 1 = 1 := by
  apply upperWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε
noncomputable def upperBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (upperSmallWeight P D ε)
theorem iwaniec_upperBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (upperBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (upperSmallWeight P D ε)
    hD hε hεsmall hadm (upperSmallWeight_primeSupported P D ε)
    (upperSmallWeight_boundedOne P D ε) (upperSmallWeight_supportedAt P D ε)
noncomputable def upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0
theorem upperAdmissible_insert_min_of_odd
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L s)
    (hodd : ¬Even s.card) : UpperAdmissibleSet L (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r => q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr => by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard hodd).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h => hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r => p ≤ r) =
        s.filter (fun r => p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
theorem upperAdmissible_of_insert_min
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L (insert q s)) :
    UpperAdmissibleSet L s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r => p ≤ r) =
      s.filter (fun r => p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
theorem prod_insert_min_lt_of_odd
    {L : ℝ} {q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperAdmissibleSet L s)
    (hodd : ¬Even s.card) : (((insert q s).prod id : ℕ) : ℝ) < L := by
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hs0
    simp [hs0] at hodd
  let p := s.min' hsne
  have hp : p ∈ s := Finset.min'_mem s hsne
  have hpmin : ∀ r ∈ s, p ≤ r := fun r hr => Finset.min'_le s r hr
  have hfilter : s.filter (fun r => p ≤ r) = s :=
    Finset.filter_eq_self.mpr hpmin
  have htest := hs p hp (by simpa [hfilter] using hodd)
  rw [hfilter] at htest
  have hqp2 : q ≤ p ^ 2 := by
    calc
      q ≤ p := hqmin p hp
      _ ≤ p * p := Nat.le_mul_of_pos_right p
        (lt_of_lt_of_le hqprime.pos (hqmin p hp))
      _ = p ^ 2 := by ring
  have hqp2real : (q : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hqp2
  rw [Finset.prod_insert hqs, Nat.cast_mul]
  exact lt_of_le_of_lt (by
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_right hqp2real (Nat.cast_nonneg (s.prod id))) htest
theorem upperWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    upperWeight M L (s.prod id) = upperSetWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, upperSetWeight]
theorem upperSmallWeight_divisor_sum_of_le_one (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperSmallWeight P D ε d :=
by
  let B := geometricSmallPrimes P D ε
  have hB : Squarefree (B.prod id) := primeProduct_squarefree _ (smallPrimes_prime P D ε)
  have hpB : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod (smallPrimes_prime P D ε)
  have hL : 1 < D ^ ε := Real.one_lt_rpow (by linarith) hε
  have hcut : ∀ p ∈ (B.prod id).primeFactors, p < ⌈D ^ ε⌉₊ := by
    intro p hp
    rw [hpB] at hp
    exact Nat.lt_ceil.mpr (smallPrime_lt_level P (by linarith) hε.le hε1 hp)
  change (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperWeight (B.prod id) (D ^ ε) d
  simp_rw [upperWeight_eq_producer]
  exact LinearSieve.upperRosserWeight_divisor_sum
    (LinearSieve.upperRosserWeight_certificate hB hB.ne_zero
      (Nat.lt_ceil.mpr (by simpa using hL)) hcut) hn
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFRoundedAdmissibility -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
def RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
    (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
theorem rounded_prefix_eq_take (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) =
      ((s.sort (· ≥ ·)).take (i + 1)).toFinset := by
  exact (LinearSieve.sorted_prefix_toFinset_eq_filter_ge s i hi).symm
theorem rounded_prefix_card (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  exact LinearSieve.sorted_prefix_card_eq_filter_ge s i hi
theorem rounded_prefix_product (b : ℕ → ℝ) (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (∏ q ∈ s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q), b q) *
        (b (s.sort (· ≥ ·))[i]) ^ 2 =
      (((s.sort (· ≥ ·)).take i).map b).prod *
        (b (s.sort (· ≥ ·))[i]) ^ 3 := by
  rw [rounded_prefix_eq_take s i hi,
    List.prod_toFinset b
      (List.Nodup.sublist (List.take_sublist _ _) (s.sort_nodup (· ≥ ·))),
    List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
  ring
theorem roundedSetAdmissible_iff_cubicPrefixBound
    (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible upper b D s ↔
      CubicPrefixBound upper b D (s.sort (· ≥ ·)) := by
  constructor
  · intro h i hi hpar
    have hp : (s.sort (· ≥ ·))[i] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card % 2 =
        (if upper then 1 else 0) := by
      rw [rounded_prefix_card s i hi]
      cases upper <;> simp_all <;> omega
    simpa only [rounded_prefix_product b s i hi] using h _ hp hcard
  · intro h p hp hpar
    obtain ⟨i, hi, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hp)
    rw [rounded_prefix_card s i hi] at hpar
    rw [rounded_prefix_product b s i hi]
    apply h i hi
    cases upper <;> simp_all <;> omega
theorem roundedSetAdmissible_to_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D)
    (h : RoundedSetAdmissible upper b D s) :
    Admissible upper b D (s.sort (· ≥ ·)) := by
  refine ⟨?_, ?_, ?_, (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mp h⟩
  · intro p hp
    exact hone p ((Finset.mem_sort (· ≥ ·)).mp hp)
  · intro i j hi hj hij
    apply hmono _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj))
      _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr hij
  · intro hi
    have hp : (s.sort (· ≥ ·))[0] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    exact (Real.lt_sqrt (le_trans (by norm_num) (hone _ hp))).mpr (hsq _ hp)
theorem roundedSetAdmissible_iff_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D) :
    RoundedSetAdmissible upper b D s ↔
      Admissible upper b D (s.sort (· ≥ ·)) :=
  ⟨roundedSetAdmissible_to_admissible hone hmono hsq,
    fun h => (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mpr h.cubic⟩
theorem roundedSetAdmissible_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible false (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.LowerAdmissibleSet,
    Bool.false_eq_true, ↓reduceIte, Nat.even_iff, Nat.cast_prod, id_eq]
theorem roundedSetAdmissible_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible true (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.UpperAdmissibleSet,
    ↓reduceIte, Nat.not_even_iff_odd, Nat.odd_iff, Nat.cast_prod, id_eq]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRounding -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
def RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
theorem roundedSupport_mono {upper : Bool} {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbc : ∀ p ∈ s, b p ≤ c p) (h : RoundedSupport upper c D s) :
    RoundedSupport upper b D s := by
  refine ⟨lt_of_le_of_lt (Finset.prod_le_prod hb hbc) h.1, ?_⟩
  intro p hp hpar
  apply lt_of_le_of_lt _ (h.2 p hp hpar)
  apply mul_le_mul
  · exact Finset.prod_le_prod
      (fun q hq => hb q (Finset.mem_filter.mp hq).1)
      (fun q hq => hbc q (Finset.mem_filter.mp hq).1)
  · exact pow_le_pow_left₀ (hb p hp) (hbc p hp) 2
  · exact sq_nonneg _
  · exact Finset.prod_nonneg
      (fun q hq => (hb q (Finset.mem_filter.mp hq).1).trans
        (hbc q (Finset.mem_filter.mp hq).1))
theorem roundedSupport_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport false (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_lower_iff, Nat.cast_prod, id_eq]
theorem roundedSupport_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport true (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_upper_iff, Nat.cast_prod, id_eq]
def TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : Prop :=
  Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
noncomputable def normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if RoundedSupport true b D s then 1 else 0
  else
    if TightRoundedSupport true b c D s then -1 else 0
noncomputable def normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if TightRoundedSupport false b c D s then 1 else 0
  else
    if RoundedSupport false b D s then -1 else 0
theorem upperSetWeight_le_normalizedUpperSet {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    SmallRosser.upperSetWeight D s ≤ normalizedUpperSet b c D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s) →
        RoundedSupport true b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_upper_iff D s).mpr h)
  have hhi : TightRoundedSupport true b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s :=
    fun h => (roundedSupport_cast_upper_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.upperSetWeight normalizedUpperSet
  split_ifs <;> simp_all
  linarith
theorem normalizedLowerSet_le_setWeight {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    normalizedLowerSet b c D s ≤ SmallRosser.setWeight D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s) →
        RoundedSupport false b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_lower_iff D s).mpr h)
  have hhi : TightRoundedSupport false b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s :=
    fun h => (roundedSupport_cast_lower_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.setWeight normalizedLowerSet
  split_ifs <;> simp_all
  linarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoxProfiles -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
noncomputable def boxProfile (label : ℕ → ℕ) (S : Finset ℕ) : List ℕ :=
  (S.val.map label).sort (· ≥ ·)
@[simp]
theorem boxProfile_length (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).length = S.card := by
  simp [boxProfile]
@[simp]
theorem mem_boxProfile (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    j ∈ boxProfile label S ↔ ∃ p ∈ S, label p = j := by
  simp [boxProfile]
theorem boxProfile_count (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    (boxProfile label S).count j = (S.filter (fun p => label p = j)).card := by
  have h := congrArg (Multiset.count j) (Multiset.sort_eq (S.val.map label) (· ≥ ·))
  simpa only [Multiset.coe_count, Multiset.count_map, Finset.card,
    Finset.filter_val, boxProfile, eq_comm] using h
theorem boxProfile_pairwise (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _
theorem boxProfile_eq_map_sort (label : ℕ → ℕ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    boxProfile label S = (S.sort (· ≥ ·)).map label := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact boxProfile_pairwise label S
  · rw [List.pairwise_map]
    apply (S.pairwise_sort (· ≥ ·)).imp_of_mem
    intro p q hp hq hpq
    exact hmono q ((Finset.mem_sort _).mp hq) p ((Finset.mem_sort _).mp hp) hpq
  · apply Multiset.coe_eq_coe.mp
    change ↑(boxProfile label S) = Multiset.map label (↑(S.sort (· ≥ ·)) : Multiset ℕ)
    rw [boxProfile, Multiset.sort_eq, Finset.sort_eq]
theorem boxProfile_nodup_iff (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Nodup ↔ Set.InjOn label (↑S : Set ℕ) := by
  change Multiset.Nodup (↑(boxProfile label S) : Multiset ℕ) ↔ _
  rw [boxProfile, Multiset.sort_eq, Finset.nodup_map_iff_injOn]
theorem boxProfile_prod (label : ℕ → ℕ) (b : ℕ → ℝ) (S : Finset ℕ) :
    ((boxProfile label S).map b).prod = ∏ p ∈ S, b (label p) := by
  change (Multiset.map b (↑(boxProfile label S) : Multiset ℕ)).prod = _
  rw [boxProfile, Multiset.sort_eq, Multiset.map_map]
  rfl
theorem cubicPrefixBound_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    CubicPrefixBound upper b D (l.map label) ↔
      CubicPrefixBound upper (fun p => b (label p)) D l := by
  simp only [CubicPrefixBound, List.length_map, ← List.map_take, List.map_map,
    List.getElem_map, Function.comp_def]
theorem admissible_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    Admissible upper b D (l.map label) ↔
      Admissible upper (fun p => b (label p)) D l := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mp h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mpr h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt
theorem roundedSupport_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    RoundedSupport upper (fun p => b (label p)) D S ↔
      ((boxProfile label S).map b).prod < D ∧
        CubicPrefixBound upper b D (boxProfile label S) := by
  rw [RoundedSupport, boxProfile_prod, boxProfile_eq_map_sort label S hmono,
    cubicPrefixBound_map_iff, roundedSetAdmissible_iff_cubicPrefixBound]
theorem boxProfile_matches_iff (label : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (B₀ N : Finset ℕ) (t : List ℕ)
    (ht : t.Pairwise (· ≥ ·))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsep : ∀ j, Disjoint B₀ (B j))
    (hcover : ∀ p ∈ N \ B₀, p ∈ B (label p)) :
    (N ⊆ B₀ ∪ t.toFinset.biUnion B ∧
      (∀ j ∈ t.toFinset, (N ∩ B j).card = t.count j)) ↔
        t = boxProfile label (N \ B₀) := by
  have hfilter (j : ℕ) :
      (N \ B₀).filter (fun p => label p = j) = N ∩ B j := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hp, hj⟩
      exact ⟨hp.1, hj ▸ hcover p (Finset.mem_sdiff.mpr hp)⟩
    · rintro ⟨hp, hpj⟩
      have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
      refine ⟨⟨hp, hp0⟩, ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (label p) j hne)
        (hcover p (Finset.mem_sdiff.mpr ⟨hp, hp0⟩)) hpj
  have hcount (j : ℕ) :
      (boxProfile label (N \ B₀)).count j = (N ∩ B j).card := by
    rw [boxProfile_count, hfilter]
  constructor
  · rintro ⟨hsupport, hcounts⟩
    apply List.Perm.eq_of_pairwise' ht (boxProfile_pairwise _ _)
    apply List.perm_iff_count.mpr
    intro j
    rw [hcount]
    by_cases hj : j ∈ t.toFinset
    · exact (hcounts j hj).symm
    · have hz : N ∩ B j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hpN, hpj⟩ := Finset.mem_inter.mp hp
        have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp
          ((Finset.mem_union.mp (hsupport hpN)).resolve_left hp0)
        exact Finset.disjoint_left.mp (hdisj i j (by rintro rfl; exact hj hi)) hpi hpj
      rw [hz, Finset.card_empty]
      exact List.count_eq_zero.mpr (fun h => hj (List.mem_toFinset.mpr h))
  · rintro rfl
    refine ⟨?_, fun j _ => (hcount j).symm⟩
    intro p hp
    by_cases hp0 : p ∈ B₀
    · exact Finset.mem_union_left _ hp0
    · have hpS := Finset.mem_sdiff.mpr ⟨hp, hp0⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label p, List.mem_toFinset.mpr ((mem_boxProfile _ _ _).mpr ⟨p, hpS, rfl⟩),
          hcover p hpS⟩)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction LiLiuPrereqWFAdmissibility
open scoped Classical
def LooseSign (upper : Bool) (r : ℕ) : Prop :=
  if upper then Even r else ¬ Even r
def SignedTagAccepted (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (t : List ℕ) : Prop :=
  Admissible upper b D t ∧
    if LooseSign upper t.length then (t.map b).prod < D
    else t.Nodup ∧ (t.map c).prod < D ∧ CubicPrefixBound upper c D t
noncomputable def signedTags (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : Finset (List ℕ) :=
  (((P \ geometricSmallPrimes P D ε).powerset).image (boxProfile label)).filter
    (SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D)
noncomputable def signedSmallWeight (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) : ArithmeticFunction ℝ :=
  if LooseSign upper r then SmallRosser.upperSmallWeight P D ε
  else SmallRosser.lowerSmallWeight P D ε
noncomputable def signedFamilyTerm (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  (-1 : ℝ) ^ t.length •
    geometricBoxTerm P D ε (ε ^ 9) t (signedSmallWeight upper P D ε t.length)
noncomputable def signedFamilyAggregate (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t
theorem signedFamilyAggregate_apply (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (n : ℕ) :
    signedFamilyAggregate upper P D ε label n =
      ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t n := by
  unfold signedFamilyAggregate
  generalize signedTags upper P D ε label = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih => simp [Finset.sum_insert ht, ih, ArithmeticFunction.add_apply]
theorem wellFactorable_smul_of_abs_le_one {f : ArithmeticFunction ℝ} {Q r : ℝ}
    (hf : WellFactorable f Q) (hr : |r| ≤ 1) :
    WellFactorable (r • f) Q := by
  have hbound : ∀ g : ArithmeticFunction ℝ, BoundedOne g → BoundedOne (r • g) := by
    intro g hg n
    simpa only [smul_map, smul_eq_mul, abs_mul, one_mul] using
      mul_le_mul hr (hg n) (abs_nonneg _) zero_le_one
  refine ⟨hf.1, hbound f hf.2.1, supportedAt_smul _ hf.2.2.1, ?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ hsplit
  obtain ⟨a, b, ha, hsa, hb, hsb, heq⟩ := hf.2.2.2 Q₁ Q₂ hQ₁ hQ₂ hsplit
  exact ⟨r • a, b, hbound a ha, supportedAt_smul _ hsa, hb, hsb,
    by rw [heq, smul_mul_assoc]⟩
theorem signedSmallWeight_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) :
    PrimeSupported (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε r) := by
  unfold signedSmallWeight
  split
  · exact SmallRosser.upperSmallWeight_primeSupported P D ε
  · exact SmallRosser.lowerSmallWeight_primeSupported P D ε
theorem signedFamilyTerm_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) :
    PrimeSupported P (signedFamilyTerm upper P D ε t) := by
  apply primeSupported_smul
  apply primeSupported_mono
    (primeSupported_mul (signedSmallWeight_primeSupported upper P D ε t.length)
      (boxProduct_primeSupported t.toFinset (geometricPrimeBox P D ε (ε ^ 9)) t.count))
  intro p hp
  rcases Finset.mem_union.mp hp with hs | hb
  · exact (Finset.mem_filter.mp hs).1
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
    exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp hj).1
theorem signedFamilyTerm_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D t) :
    WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  apply wellFactorable_smul_of_abs_le_one
  · unfold signedSmallWeight
    split
    · exact SmallRosser.iwaniec_upperBoxTerm_wellFactorable P t hD hε hεsmall hadm
    · exact SmallRosser.iwaniec_lowerBoxTerm_wellFactorable P t hD hε hεsmall hadm
  · simp
theorem signedTags_common_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ∀ t ∈ signedTags upper P D ε label,
      WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  intro t ht
  exact signedFamilyTerm_wellFactorable upper P t hD hε hεsmall
    (Finset.mem_filter.mp ht).2.1
theorem signedFamilyTerm_squarefree (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n : ℕ} (hn : Squarefree n) :
    signedFamilyTerm upper P D ε t n =
      if n.primeFactors ⊆ geometricSmallPrimes P D ε ∪
          t.toFinset.biUnion (geometricPrimeBox P D ε (ε ^ 9)) ∧
        (∀ j ∈ t.toFinset,
          (n.primeFactors ∩ geometricPrimeBox P D ε (ε ^ 9) j).card = t.count j)
      then (-1 : ℝ) ^ t.length *
        signedSmallWeight upper P D ε t.length
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  rw [signedFamilyTerm, smul_map, smul_eq_mul, geometricBoxTerm,
    smallWeight_boxProduct_squarefree_eq_indicator t.toFinset
      (geometricPrimeBox P D ε (ε ^ 9)) t.count
      (fun _ _ _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
      (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε t.length)
      (geometricSmallPrimes_disjoint P hD (pow_nonneg hε _) _)
      (signedSmallWeight_primeSupported upper P D ε t.length) hn]
  split_ifs <;> simp
theorem geometricLower_strictMono {D ε θ : ℝ}
    (hD : 1 < D) (hε : 0 < ε) (hθ : 0 < θ) :
    StrictMono (geometricLower D ε θ) := by
  intro i j hij
  apply Real.rpow_lt_rpow_of_exponent_lt hD
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) hij) (sq_pos_of_pos hε)
theorem geometric_boxLabel_monotoneOn (P S : Finset ℕ) {D ε θ : ℝ}
    (label : ℕ → ℕ) (hD : 1 ≤ D) (hθ : 0 ≤ θ)
    (hlabel : ∀ p ∈ S, p ∈ geometricPrimeBox P D ε θ (label p)) :
    ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q := by
  intro p hp q hq hpq
  by_contra h
  have hqp : label q + 1 ≤ label p := by omega
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.1
  have hhi := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel q hq)).2.2.2
  have hm := geometricLower_monotone (ε := ε) hD hθ hqp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  linarith
theorem signedTagAccepted_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    SignedTagAccepted upper b c D (boxProfile label S) ↔
      if LooseSign upper S.card then RoundedSupport upper (fun p => b (label p)) D S
      else TightRoundedSupport upper (fun p => b (label p)) (fun p => c (label p)) D S := by
  have hbase : Admissible upper b D (boxProfile label S) ↔
      RoundedSetAdmissible upper (fun p => b (label p)) D S := by
    rw [boxProfile_eq_map_sort label S hmono, admissible_map_iff]
    exact (roundedSetAdmissible_iff_admissible hone
      (fun p hp q hq hpq => hbmono (hmono p hp q hq hpq)) hhead).symm
  have hnodup : (boxProfile label S).Nodup ↔
      Set.InjOn (fun p => b (label p)) (↑S : Set ℕ) := by
    rw [boxProfile_nodup_iff]
    constructor
    · intro h p hp q hq heq
      exact h hp hq (hbinj heq)
    · intro h p hp q hq heq
      exact h hp hq (congrArg b heq)
  rw [SignedTagAccepted, boxProfile_length, hbase]
  by_cases hloose : LooseSign upper S.card
  · rw [if_pos hloose, if_pos hloose, boxProfile_prod, RoundedSupport]
    exact and_comm
  · rw [if_neg hloose, if_neg hloose, hnodup, TightRoundedSupport,
      ← roundedSupport_boxProfile_iff upper label c D S hmono]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(roundedSupport_mono (fun p hp => (by norm_num : (0 : ℝ) ≤ 1).trans
        (hone p hp)) hbc h.2).2, h⟩
noncomputable def normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (S : Finset ℕ) : ℝ :=
  if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
theorem normalizedSignedSet_eq_profile_indicator (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    normalizedSignedSet upper (fun p => b (label p)) (fun p => c (label p)) D S =
      if SignedTagAccepted upper b c D (boxProfile label S)
      then (-1 : ℝ) ^ S.card else 0 := by
  rw [signedTagAccepted_boxProfile_iff upper label b c D S hmono hbmono hbinj
    hone hhead hbc]
  cases upper <;> by_cases heven : Even S.card <;>
    simp [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet, LooseSign,
      heven, neg_one_pow_eq_ite]
theorem signedFamilyAggregate_squarefree_profile (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      if SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
          (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D
          (boxProfile label (n.primeFactors \ geometricSmallPrimes P D ε))
      then (-1 : ℝ) ^ (n.primeFactors \ geometricSmallPrimes P D ε).card *
        signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  let t₀ := boxProfile label S
  let v := (-1 : ℝ) ^ S.card * signedSmallWeight upper P D ε S.card
    ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hterm : ∀ t ∈ signedTags upper P D ε label,
      signedFamilyTerm upper P D ε t n = if t = t₀ then v else 0 := by
    intro t ht
    have htimage := (Finset.mem_filter.mp ht).1
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp htimage
    rw [signedFamilyTerm_squarefree upper P _ hD hε hn]
    simp only [boxProfile_matches_iff label (geometricPrimeBox P D ε (ε ^ 9))
        (geometricSmallPrimes P D ε) n.primeFactors _ (boxProfile_pairwise _ _)
        (fun _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
        (fun j => by
          simpa using (geometricSmallPrimes_disjoint (ε := ε) P hD
            (pow_nonneg hε 9) {j}))
        (fun p hp => hlabel p (hS hp))]
    change (if boxProfile label T = t₀ then _ else 0) =
      if boxProfile label T = t₀ then v else 0
    split_ifs with heq
    · rw [heq]
      simp only [t₀, boxProfile_length, v]
    · rfl
  rw [signedFamilyAggregate_apply, Finset.sum_congr rfl hterm]
  have ht₀ : t₀ ∈ ((P \ geometricSmallPrimes P D ε).powerset.image (boxProfile label)) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩
  simp only [Finset.sum_ite_eq', signedTags, Finset.mem_filter, ht₀, true_and]
  rfl
theorem signedFamilyAggregate_squarefree_normalized (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      normalizedSignedSet upper (fun p => geometricLower D ε (ε ^ 9) (label p))
        (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
        (n.primeFactors \ geometricSmallPrimes P D ε) *
      signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
        ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id) := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hnorm := normalizedSignedSet_eq_profile_indicator upper label
    (geometricLower D ε (ε ^ 9)) (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D S
    (geometric_boxLabel_monotoneOn P S label hD1 hθ (fun p hp => hlabel p (hS hp)))
    (geometricLower_monotone hD1 hθ)
    (geometricLower_strictMono (by linarith) hε (pow_pos hε _)).injective
    (fun _ _ => geometricLower_one_le hD1 hθ _)
    (fun p hp => hhead p (hS hp))
    (fun p _ => geometricLower_monotone (ε := ε) hD1 hθ (Nat.le_succ (label p)))
  simp only [geometricLower_succ hD0] at hnorm
  rw [signedFamilyAggregate_squarefree_profile upper P label hD1 hε.le hlabel hn hsub]
  change _ = normalizedSignedSet _ _ _ _ S * _
  rw [hnorm]
  simp only [← geometricLower_succ hD0]
  split_ifs <;> simp [S]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
private theorem primeProduct_eq_one_iff (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : S.prod id = 1 ↔ S = ∅ := by
  constructor
  · intro h
    have hf : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS
    simpa only [h, Nat.primeFactors_one] using hf.symm
  · rintro rfl
    exact Finset.prod_empty
theorem sum_powerset_partition (N B : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ s ∈ N.powerset, f (s \ B) (s ∩ B)) =
      ∑ r ∈ (N \ B).powerset, ∑ a ∈ (N ∩ B).powerset, f r a := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s \ B, s ∩ B)) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (by
      intro p hp
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩),
      Finset.mem_powerset.mpr (by
        intro p hp
        exact mem_inter.mpr ⟨hsub (mem_inter.mp hp).1, (mem_inter.mp hp).2⟩)⟩
  · intro s _ t _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hu := congrArg₂ (fun (s t : Finset ℕ) => s ∪ t) h₁ h₂
    simpa only [sdiff_union_inter] using hu
  · rintro ⟨r, a⟩ h
    obtain ⟨hr, ha⟩ := Finset.mem_product.mp h
    have hr' := Finset.mem_powerset.mp hr
    have ha' := Finset.mem_powerset.mp ha
    refine ⟨r ∪ a, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_sdiff.mp (hr' hp)).1
      · exact (mem_inter.mp (ha' hp)).1
    · apply Prod.ext <;> ext p <;> simp only [mem_sdiff, mem_union, mem_inter]
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
  · intro s _
    rfl
private theorem normalizedSet_powerset_bounds (R : Finset ℕ) (D : ℝ)
    (b c : ℕ → ℝ) (hR : ∀ p ∈ R, p.Prime) (hD : 1 < D)
    (hcut : ∀ p ∈ R, (p : ℝ) < D)
    (hb : ∀ p ∈ R, 0 ≤ b p)
    (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p) :
    (∑ r ∈ R.powerset, normalizedLowerSet b c D r) ≤
        (if R = ∅ then 1 else 0) ∧
      (if R = ∅ then 1 else 0) ≤
        ∑ r ∈ R.powerset, normalizedUpperSet b c D r := by
  have hsf := SmallRosser.primeProduct_squarefree R hR
  have hpf : (R.prod id).primeFactors = R := by
    simpa only [id_eq] using Nat.primeFactors_prod hR
  have hlo := SmallRosser.lowerWeight_divisor_sum hsf
    (fun p hp => hcut p (hpf ▸ hp)) (dvd_refl (R.prod id))
  have hhi : (if R.prod id = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ (R.prod id).divisors, SmallRosser.upperWeight (R.prod id) D d := by
    simp_rw [SmallRosser.upperWeight_eq_producer]
    exact LinearSieve.upperRosserWeight_divisor_sum
      (LinearSieve.upperRosserWeight_certificate hsf hsf.ne_zero
        (Nat.lt_ceil.mpr (by simpa using hD))
        (fun p hp => Nat.lt_ceil.mpr (hcut p (hpf ▸ hp)))) (dvd_refl _)
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    primeProduct_eq_one_iff R hR] at hlo hhi
  constructor
  · refine (Finset.sum_le_sum (fun r hr => ?_)).trans hlo
    rw [SmallRosser.lowerWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact normalizedLowerSet_le_setWeight
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))
  · refine hhi.trans (Finset.sum_le_sum (fun r hr => ?_))
    rw [SmallRosser.upperWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact upperSetWeight_le_normalizedUpperSet
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))
private theorem smallWeight_powerset_bounds (P A : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    (∑ a ∈ A.powerset, SmallRosser.lowerSmallWeight P D ε (a.prod id)) ≤
        (if A = ∅ then 1 else 0) ∧
      (if A = ∅ then 1 else 0) ≤
        ∑ a ∈ A.powerset, SmallRosser.upperSmallWeight P D ε (a.prod id) := by
  have hprime : ∀ p ∈ A, p.Prime := fun p hp =>
    SmallRosser.smallPrimes_prime P D ε p (hA hp)
  have hsf := SmallRosser.primeProduct_squarefree A hprime
  have hpf : (A.prod id).primeFactors = A := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  have hdvd : A.prod id ∣ (geometricSmallPrimes P D ε).prod id :=
    Finset.prod_dvd_prod_of_subset A _ id hA
  have hlo := SmallRosser.lowerSmallWeight_divisor_sum P
    (by linarith : 1 ≤ D) hε.le hε1 hdvd
  have hhi := SmallRosser.upperSmallWeight_divisor_sum_of_le_one P hD hε hε1 hdvd
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    primeProduct_eq_one_iff A hprime] at hlo hhi
  exact ⟨hlo, hhi⟩
theorem normalizedSignedSet_small_sum_bounds (P A r : Finset ℕ)
    {D ε : ℝ} (b c : ℕ → ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    normalizedLowerSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤
      normalizedLowerSet b c D r * (if A = ∅ then 1 else 0) ∧
    normalizedUpperSet b c D r * (if A = ∅ then 1 else 0) ≤
      normalizedUpperSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)) := by
  obtain ⟨hlo, hhi⟩ := smallWeight_powerset_bounds P A hD hε hε1 hA
  by_cases heven : Even r.card
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, if_false,
      if_true, heven, not_true_eq_false,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, if_false,
      if_true, heven, not_false_eq_true,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all
theorem signedFamilyAggregate_divisor_sum_partition (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    (∑ d ∈ n.divisors, signedFamilyAggregate upper P D ε label d) =
      ∑ r ∈ (n.primeFactors \ geometricSmallPrimes P D ε).powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
        ∑ a ∈ (n.primeFactors ∩ geometricSmallPrimes P D ε).powerset,
          signedSmallWeight upper P D ε r.card (a.prod id) := by
  rw [SmallRosser.sum_divisors_eq_sum_powerset hn]
  calc
    _ = ∑ s ∈ n.primeFactors.powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
          (s \ geometricSmallPrimes P D ε) *
        signedSmallWeight upper P D ε (s \ geometricSmallPrimes P D ε).card
          ((s ∩ geometricSmallPrimes P D ε).prod id) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := mem_powerset.mp hs
      have hprime : ∀ p ∈ s, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
      have hpf : (s.prod id).primeFactors = s := by
        simpa only [id_eq] using Nat.primeFactors_prod hprime
      simpa only [hpf] using signedFamilyAggregate_squarefree_normalized
        upper P label hD hε hlabel hhead
        (SmallRosser.primeProduct_squarefree s hprime)
        (by simpa only [hpf] using hs'.trans hsub)
    _ = _ := by
      simpa only [Finset.mul_sum] using
        sum_powerset_partition n.primeFactors (geometricSmallPrimes P D ε)
          (fun r a =>
            normalizedSignedSet upper
              (fun p => geometricLower D ε (ε ^ 9) (label p))
              (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
            signedSmallWeight upper P D ε r.card (a.prod id))
private theorem partition_empty_indicator (N B : Finset ℕ) :
    (if N \ B = ∅ then (1 : ℝ) else 0) * (if N ∩ B = ∅ then 1 else 0) =
      if N = ∅ then 1 else 0 := by
  have h : N = ∅ ↔ N \ B = ∅ ∧ N ∩ B = ∅ := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hr, ha⟩
      rw [← sdiff_union_inter N B, hr, ha, union_empty]
  by_cases hr : N \ B = ∅ <;> by_cases ha : N ∩ B = ∅ <;> simp [h, hr, ha]
private theorem geometric_rough_cutoff (P : Finset ℕ) {D ε : ℝ}
    (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < D := by
  intro p hp
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hθ1 : ε ^ 9 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have htop := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.2
  rw [geometricLower_succ (by linarith : 0 ≤ D)] at htop
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (geometricLower_one_le (ε := ε) hD1 hθ (label p))
    (show 1 + ε ^ 9 ≤ (2 : ℝ) by linarith)
  rw [Real.rpow_two] at hpow
  exact htop.trans_le hpow |>.trans (hhead p hp)
theorem signedFamilyAggregate_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : n ∣ P.prod id) :
    (∑ d ∈ n.divisors, signedFamilyAggregate false P D ε label d) ≤
        (if n = 1 then 1 else 0) ∧
      (if n = 1 then 1 else 0) ≤
        ∑ d ∈ n.divisors, signedFamilyAggregate true P D ε label d := by
  have hM := SmallRosser.primeProduct_squarefree P hP
  have hsf := Squarefree.squarefree_of_dvd hn hM
  have hpf : (P.prod id).primeFactors = P := by
    simpa only [id_eq] using Nat.primeFactors_prod hP
  have hsub : n.primeFactors ⊆ P := hpf ▸ Nat.primeFactors_mono hn hM.ne_zero
  let B := geometricSmallPrimes P D ε
  let R := n.primeFactors \ B
  let A := n.primeFactors ∩ B
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  have hR : R ⊆ P \ B := by
    intro p hp
    exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have hA : A ⊆ B := inter_subset_right
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hbox : ∀ p ∈ R, b p ≤ (p : ℝ) ∧ (p : ℝ) ≤ c p := by
    intro p hp
    have h := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p (hR hp))).2.2
    rw [geometricLower_succ (by linarith : 0 ≤ D)] at h
    exact ⟨h.1, h.2.le⟩
  obtain ⟨hlo, hhi⟩ := normalizedSet_powerset_bounds R D b c
    (fun p hp => hP p (mem_sdiff.mp (hR hp)).1) (by linarith)
    (fun p hp => geometric_rough_cutoff P label hD hε hεsmall hlabel hhead p (hR hp))
    (fun p _ => (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD1 hθ (label p)))
    (fun p hp => (hbox p hp).1) (fun p hp => (hbox p hp).2)
  have hbranch := fun r => normalizedSignedSet_small_sum_bounds P A r b c
    hD hε (by linarith) hA
  have hn1 : n.primeFactors = ∅ ↔ n = 1 := by
    rw [Nat.primeFactors_eq_empty]
    simp only [hsf.ne_zero, false_or]
  have hind :
      (if R = ∅ then (1 : ℝ) else 0) * (if A = ∅ then 1 else 0) =
        if n = 1 then 1 else 0 := by
    simpa only [R, A, hn1] using partition_empty_indicator n.primeFactors B
  have hnonneg : (0 : ℝ) ≤ if A = ∅ then 1 else 0 := by split <;> norm_num
  rw [signedFamilyAggregate_divisor_sum_partition false P label hD hε hlabel hhead
      hsf hsub,
    signedFamilyAggregate_divisor_sum_partition true P label hD hε hlabel hhead
      hsf hsub]
  change (∑ r ∈ R.powerset, normalizedLowerSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤ _ ∧
    _ ≤ ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)
  constructor
  · calc
      _ ≤ ∑ r ∈ R.powerset, normalizedLowerSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_le_sum (fun r _ => (hbranch r).1)
      _ = (∑ r ∈ R.powerset, normalizedLowerSet b c D r) *
          (if A = ∅ then 1 else 0) := (Finset.sum_mul ..).symm
      _ ≤ (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) :=
        mul_le_mul_of_nonneg_right hlo hnonneg
      _ = _ := hind
  · calc
      _ = (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) := hind.symm
      _ ≤ (∑ r ∈ R.powerset, normalizedUpperSet b c D r) *
          (if A = ∅ then 1 else 0) := mul_le_mul_of_nonneg_right hhi hnonneg
      _ = ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (fun r _ => (hbranch r).2)
theorem signedFamilyAggregate_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε label d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε label d :=
  signedFamilyAggregate_divisor_sum_bounds P hP label hD hε hεsmall hlabel hhead
    (Nat.gcd_dvd_right n (P.prod id))
noncomputable def geometricSieveLabel (D ε : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0
private theorem exists_geometric_upper {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (p : ℕ) : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p : ℝ) hD
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / ε ^ 2)
    (show (1 : ℝ) < 1 + ε ^ 9 by linarith [pow_pos hε 9])
  have hexp : (m : ℝ) < ε ^ 2 * (1 + ε ^ 9) ^ j := by
    have h := (div_lt_iff₀ hε2).mp hj
    nlinarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt hD hexp
  rw [Real.rpow_natCast] at hpow
  exact ⟨j, (hm.trans hpow).trans_le
    (geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le _) (Nat.le_succ j))⟩
theorem geometricSieveLabel_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (geometricSieveLabel D ε p) := by
  intro p hp
  obtain ⟨hpP, hpB⟩ := mem_sdiff.mp hp
  have hprime := hP p hpP
  have hbase : geometricLower D ε (ε ^ 9) 0 ≤ (p : ℝ) := by
    have hnot : ¬ (p : ℝ) < D ^ (ε ^ 2) := by
      intro h
      exact hpB (mem_filter.mpr ⟨hpP, hprime, h⟩)
    simpa only [geometricLower, pow_zero, mul_one] using le_of_not_gt hnot
  have hex := exists_geometric_upper hD hε p
  rw [geometricSieveLabel, dif_pos hex, mem_geometricPrimeBox]
  refine ⟨hpP, hprime, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hzero | hpos
  · simpa only [hzero] using hbase
  · have hmin := Nat.find_min hex (Nat.sub_one_lt_of_lt hpos)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact le_of_not_gt hmin
theorem geometricSieveLabel_head_lt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) ^ 2 < D := by
  intro p hp
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
    (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
  have hnonneg : 0 ≤ geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
  have hsq := pow_le_pow_left₀ hnonneg hlo 2
  have hpnonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt := Real.sq_sqrt (show 0 ≤ D by linarith)
  have hlt := hcut p hp
  nlinarith [Real.sqrt_nonneg D]
theorem signedFamilyAggregate_canonical_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε (geometricSieveLabel D ε) d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε (geometricSieveLabel D ε) d :=
  signedFamilyAggregate_gcd_divisor_sum_bounds P hP (geometricSieveLabel D ε)
    hD hε hεsmall (geometricSieveLabel_mem P hP (by linarith) hε)
    (geometricSieveLabel_head_lt P hP (by linarith) hε hcut) n
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def lowerSetDensity (L : ℝ) (g : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, setWeight L s * ∏ p ∈ s, g p
noncomputable def upperSetDensity (L : ℝ) (g : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, upperSetWeight L s * ∏ p ∈ s, g p
def LowerBoundary (L : ℝ) (q : ℕ) (s : Finset ℕ) : Prop :=
  ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s ∧
    ¬Even s.card ∧ L ≤ ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3
def UpperBoundary (L : ℝ) (q : ℕ) (s : Finset ℕ) : Prop :=
  ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s ∧
    Even s.card ∧ L ≤ ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3
noncomputable def lowerBoundaryDensity (L : ℝ) (g : ℕ → ℝ)
    (q : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, if LowerBoundary L q s then ∏ p ∈ s, g p else 0
noncomputable def upperBoundaryDensity (L : ℝ) (g : ℕ → ℝ)
    (q : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ s ∈ B.powerset, if UpperBoundary L q s then ∏ p ∈ s, g p else 0
private theorem insert_cut_back {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime)
    (h : (((insert q s).prod id : ℕ) : ℝ) < L) :
    ((s.prod id : ℕ) : ℝ) < L := by
  apply lt_of_le_of_lt _ h
  exact_mod_cast (show s.prod id ≤ (insert q s).prod id by
    rw [Finset.prod_insert hqs]
    exact Nat.le_mul_of_pos_left (s.prod id) hq.pos)
private theorem insert_cut_of_cube {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime)
    (h : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L) :
    (((insert q s).prod id : ℕ) : ℝ) < L := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hcube : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith [sq_nonneg (q : ℝ)]
  rw [Finset.prod_insert hqs, Nat.cast_mul]
  exact lt_of_le_of_lt (by
    simpa only [mul_comm, id_eq] using
      mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg (s.prod id))) h
private theorem lower_insert_test {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerAdmissibleSet L s) (hodd : ¬Even s.card) :
    LowerAdmissibleSet L (insert q s) ↔
      ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L := by
  have hmin : (insert q s).filter (fun r => q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · exact hqmin r hr
  constructor
  · intro h
    have ht := h q (Finset.mem_insert_self q s) (by
      simp only [hmin, Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd)
    simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
      mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
  · intro ht p hp hcard
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
        mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
    · have hpq : ¬p ≤ q :=
        not_le.mpr (lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp)))
      have hf : (insert q s).filter (fun r => p ≤ r) =
          s.filter (fun r => p ≤ r) := by simp [Finset.filter_insert, hpq]
      rw [hf] at hcard ⊢
      exact hs p hp hcard
private theorem upper_insert_test {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperAdmissibleSet L s) (heven : Even s.card) :
    UpperAdmissibleSet L (insert q s) ↔
      ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L := by
  have hmin : (insert q s).filter (fun r => q ≤ r) = insert q s :=
    Finset.filter_eq_self.mpr fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact le_rfl
      · exact hqmin r hr
  constructor
  · intro h
    have ht := h q (Finset.mem_insert_self q s) (by
      simp only [hmin, Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact not_not_intro heven)
    simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
      mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
  · intro ht p hp hcard
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa only [hmin, Finset.prod_insert hqs, Nat.cast_mul, id_eq,
        mul_pow, pow_succ, mul_assoc, mul_comm, mul_left_comm] using ht
    · have hpq : ¬p ≤ q :=
        not_le.mpr (lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h => hqs (h ▸ hp)))
      have hf : (insert q s).filter (fun r => p ≤ r) =
          s.filter (fun r => p ≤ r) := by simp [Finset.filter_insert, hpq]
      rw [hf] at hcard ⊢
      exact hs p hp hcard
theorem lowerSetWeight_pair_eq_boundary {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime) (hqL : (q : ℝ) < L)
    (hqmin : ∀ p ∈ s, q ≤ p) :
    setWeight L s + setWeight L (insert q s) =
      -(if LowerBoundary L q s then 1 else 0) := by
  have hcard : Even (insert q s).card ↔ ¬Even s.card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
  by_cases hbase : ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s
  · by_cases heven : Even s.card
    · have hins := And.intro
        (prod_insert_min_lt_of_even hqs hq hqL hqmin hbase.2 heven)
        (admissible_insert_min_of_even hqs hqmin hbase.2 heven)
      have hb : ¬LowerBoundary L q s := fun h => h.2.2.1 heven
      simp only [setWeight, if_pos hbase, if_pos hins, if_neg hb, hcard]
      simp [heven]
    · have htest := lower_insert_test hqs hqmin hbase.2 heven
      by_cases hc : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L
      · have hins := And.intro (insert_cut_of_cube hqs hq hc) (htest.mpr hc)
        have hb : ¬LowerBoundary L q s := fun h => (not_le.mpr hc) h.2.2.2
        simp only [setWeight, if_pos hbase, if_pos hins, if_neg hb, hcard]
        simp [heven]
      · have hins : ¬LowerAdmissibleSet L (insert q s) := fun h => hc (htest.mp h)
        have hb : LowerBoundary L q s := ⟨hbase.1, hbase.2, heven, le_of_not_gt hc⟩
        simp only [setWeight, if_pos hbase, hins, and_false, if_false, if_neg heven,
          if_pos hb]
        norm_num
  · have hins : ¬((((insert q s).prod id : ℕ) : ℝ) < L ∧
        LowerAdmissibleSet L (insert q s)) :=
      fun h => hbase ⟨insert_cut_back hqs hq h.1,
        admissible_of_insert_min hqs hqmin h.2⟩
    have hb : ¬LowerBoundary L q s := fun h => hbase ⟨h.1, h.2.1⟩
    simp only [setWeight, if_neg hbase, if_neg hins, if_neg hb]
    norm_num
theorem upperSetWeight_pair_eq_boundary {L : ℝ} {q : ℕ} {s : Finset ℕ}
    (hqs : q ∉ s) (hq : q.Prime) (hqmin : ∀ p ∈ s, q ≤ p) :
    upperSetWeight L s + upperSetWeight L (insert q s) =
      if UpperBoundary L q s then 1 else 0 := by
  have hcard : Even (insert q s).card ↔ ¬Even s.card := by
    rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
  by_cases hbase : ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s
  · by_cases heven : Even s.card
    · have htest := upper_insert_test hqs hqmin hbase.2 heven
      by_cases hc : ((s.prod id : ℕ) : ℝ) * (q : ℝ) ^ 3 < L
      · have hins := And.intro (insert_cut_of_cube hqs hq hc) (htest.mpr hc)
        have hb : ¬UpperBoundary L q s := fun h => (not_le.mpr hc) h.2.2.2
        simp only [upperSetWeight, if_pos hbase, if_pos hins, if_neg hb, hcard]
        simp [heven]
      · have hins : ¬UpperAdmissibleSet L (insert q s) := fun h => hc (htest.mp h)
        have hb : UpperBoundary L q s := ⟨hbase.1, hbase.2, heven, le_of_not_gt hc⟩
        simp only [upperSetWeight, if_pos hbase, hins, and_false, if_false,
          if_pos heven, if_pos hb]
        norm_num
    · have hins := And.intro
        (prod_insert_min_lt_of_odd hqs hq hqmin hbase.2 heven)
        (upperAdmissible_insert_min_of_odd hqs hqmin hbase.2 heven)
      have hb : ¬UpperBoundary L q s := fun h => heven h.2.2.1
      simp only [upperSetWeight, if_pos hbase, if_pos hins, if_neg hb, hcard]
      simp [heven]
  · have hins : ¬((((insert q s).prod id : ℕ) : ℝ) < L ∧
        UpperAdmissibleSet L (insert q s)) :=
      fun h => hbase ⟨insert_cut_back hqs hq h.1,
        upperAdmissible_of_insert_min hqs hqmin h.2⟩
    have hb : ¬UpperBoundary L q s := fun h => hbase ⟨h.1, h.2.1⟩
    simp only [upperSetWeight, if_neg hbase, if_neg hins, if_neg hb]
    norm_num
theorem lowerSetDensity_insert_min (g : ℕ → ℝ)
    {L : ℝ} {q : ℕ} {B : Finset ℕ} (hqB : q ∉ B) (hq : q.Prime)
    (hqL : (q : ℝ) < L) (hqmin : ∀ p ∈ B, q ≤ p) :
    lowerSetDensity L g (insert q B) =
      (1 - g q) * lowerSetDensity L g B - g q * lowerBoundaryDensity L g q B := by
  rw [lowerSetDensity, sum_powerset_insert_pairs _ hqB]
  unfold lowerSetDensity lowerBoundaryDensity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h => hqB (hsub h)
  have hp := lowerSetWeight_pair_eq_boundary hqs hq hqL
    (fun p hp => hqmin p (hsub hp))
  rw [Finset.prod_insert hqs]
  by_cases hb : LowerBoundary L q s
  · rw [if_pos hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
  · rw [if_neg hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
theorem upperSetDensity_insert_min (g : ℕ → ℝ)
    {L : ℝ} {q : ℕ} {B : Finset ℕ} (hqB : q ∉ B) (hq : q.Prime)
    (hqmin : ∀ p ∈ B, q ≤ p) :
    upperSetDensity L g (insert q B) =
      (1 - g q) * upperSetDensity L g B + g q * upperBoundaryDensity L g q B := by
  rw [upperSetDensity, sum_powerset_insert_pairs _ hqB]
  unfold upperSetDensity upperBoundaryDensity
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h => hqB (hsub h)
  have hp := upperSetWeight_pair_eq_boundary (L := L) hqs hq
    (fun p hp => hqmin p (hsub hp))
  rw [Finset.prod_insert hqs]
  by_cases hb : UpperBoundary L q s
  · rw [if_pos hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
  · rw [if_neg hb] at hp ⊢
    linear_combination (g q * ∏ p ∈ s, g p) * hp
theorem lowerWeight_density_eq_setDensity {M : ℕ} (L : ℝ)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) (hM : Squarefree M) :
    ∑ d ∈ M.divisors, lowerWeight M L d * g d =
      lowerSetDensity L g M.primeFactors := by
  rw [sum_divisors_eq_sum_powerset hM]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  rw [lowerWeight_prod_eq_setWeight hM hsub]
  congr 1
  exact hg.map_prod_of_subset_primeFactors M s hsub
theorem upperWeight_density_eq_setDensity {M : ℕ} (L : ℝ)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) (hM : Squarefree M) :
    ∑ d ∈ M.divisors, upperWeight M L d * g d =
      upperSetDensity L g M.primeFactors := by
  rw [sum_divisors_eq_sum_powerset hM]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub := Finset.mem_powerset.mp hs
  rw [upperWeight_prod_eq_setWeight hM hsub]
  congr 1
  exact hg.map_prod_of_subset_primeFactors M s hsub
noncomputable def lowerDensityDefect (L : ℝ) (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | q :: ps => (1 - g q) * lowerDensityDefect L g ps +
      g q * lowerBoundaryDensity L g q ps.toFinset
noncomputable def upperDensityDefect (L : ℝ) (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | q :: ps => (1 - g q) * upperDensityDefect L g ps +
      g q * upperBoundaryDensity L g q ps.toFinset
theorem lowerSetDensity_eq_euler_sub_defect (g : ℕ → ℝ)
    {L : ℝ} (hL : 1 < L) (ps : List ℕ) (hnd : ps.Nodup)
    (hsorted : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, p.Prime)
    (hcut : ∀ p ∈ ps, (p : ℝ) < L) :
    lowerSetDensity L g ps.toFinset =
      (∏ p ∈ ps.toFinset, (1 - g p)) - lowerDensityDefect L g ps := by
  induction ps with
  | nil =>
      simp [lowerSetDensity, setWeight, LowerAdmissibleSet, hL, lowerDensityDefect]
  | cons q ps ih =>
      obtain ⟨hqnot, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hqmin, hsorted⟩ := List.pairwise_cons.mp hsorted
      have hqB : q ∉ ps.toFinset := by simpa using hqnot
      simp only [List.toFinset_cons]
      rw [lowerSetDensity_insert_min g hqB (hp q (by simp)) (hcut q (by simp))
        (fun p h => hqmin p (List.mem_toFinset.mp h)), Finset.prod_insert hqB,
        ih hnd hsorted (fun p h => hp p (by simp [h])) (fun p h => hcut p (by simp [h])),
        lowerDensityDefect]
      ring
theorem upperSetDensity_eq_euler_add_defect (g : ℕ → ℝ)
    {L : ℝ} (hL : 1 < L) (ps : List ℕ) (hnd : ps.Nodup)
    (hsorted : ps.Pairwise (· ≤ ·)) (hp : ∀ p ∈ ps, p.Prime) :
    upperSetDensity L g ps.toFinset =
      (∏ p ∈ ps.toFinset, (1 - g p)) + upperDensityDefect L g ps := by
  induction ps with
  | nil =>
      simp [upperSetDensity, upperSetWeight, UpperAdmissibleSet, hL, upperDensityDefect]
  | cons q ps ih =>
      obtain ⟨hqnot, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hqmin, hsorted⟩ := List.pairwise_cons.mp hsorted
      have hqB : q ∉ ps.toFinset := by simpa using hqnot
      simp only [List.toFinset_cons]
      rw [upperSetDensity_insert_min g hqB (hp q (by simp))
        (fun p h => hqmin p (List.mem_toFinset.mp h)), Finset.prod_insert hqB,
        ih hnd hsorted (fun p h => hp p (by simp [h])), upperDensityDefect]
      ring
theorem lowerBoundaryDensity_nonneg {L : ℝ} {g : ℕ → ℝ}
    {q : ℕ} {B : Finset ℕ} (hg : ∀ p ∈ B, 0 ≤ g p) :
    0 ≤ lowerBoundaryDensity L g q B := by
  apply Finset.sum_nonneg
  intro s hs
  split
  · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.mp hs hp)
  · exact le_rfl
theorem upperBoundaryDensity_nonneg {L : ℝ} {g : ℕ → ℝ}
    {q : ℕ} {B : Finset ℕ} (hg : ∀ p ∈ B, 0 ≤ g p) :
    0 ≤ upperBoundaryDensity L g q B := by
  apply Finset.sum_nonneg
  intro s hs
  split
  · exact Finset.prod_nonneg fun p hp => hg p (Finset.mem_powerset.mp hs hp)
  · exact le_rfl
theorem lowerDensityDefect_nonneg {L : ℝ} {g : ℕ → ℝ}
    (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ lowerDensityDefect L g ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
      have hq := hg q (by simp)
      have ht : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (by simp [hp])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (ih ht))
        (mul_nonneg hq.1 (lowerBoundaryDensity_nonneg
          (fun p hp => (ht p (List.mem_toFinset.mp hp)).1)))
theorem upperDensityDefect_nonneg {L : ℝ} {g : ℕ → ℝ}
    (ps : List ℕ) (hg : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ upperDensityDefect L g ps := by
  induction ps with
  | nil => exact le_rfl
  | cons q ps ih =>
      have hq := hg q (by simp)
      have ht : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1 := fun p hp => hg p (by simp [hp])
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (ih ht))
        (mul_nonneg hq.1 (upperBoundaryDensity_nonneg
          (fun p hp => (ht p (List.mem_toFinset.mp hp)).1)))
theorem lowerWeight_density_eq_euler_sub_defect (B : Finset ℕ)
    {L : ℝ} (hL : 1 < L) (hB : ∀ p ∈ B, p.Prime)
    (hcut : ∀ p ∈ B, (p : ℝ) < L) {g : ArithmeticFunction ℝ}
    (hg : g.IsMultiplicative) :
    ∑ d ∈ (B.prod id).divisors, lowerWeight (B.prod id) L d * g d =
      (∏ p ∈ B, (1 - g p)) - lowerDensityDefect L g (B.sort (· ≤ ·)) := by
  have hpf : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  rw [lowerWeight_density_eq_setDensity L hg (primeProduct_squarefree B hB), hpf]
  simpa using lowerSetDensity_eq_euler_sub_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))
    (fun p hp => hcut p (by simpa using hp))
theorem upperWeight_density_eq_euler_add_defect (B : Finset ℕ)
    {L : ℝ} (hL : 1 < L) (hB : ∀ p ∈ B, p.Prime)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ (B.prod id).divisors, upperWeight (B.prod id) L d * g d =
      (∏ p ∈ B, (1 - g p)) + upperDensityDefect L g (B.sort (· ≤ ·)) := by
  have hpf : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod hB
  rw [upperWeight_density_eq_setDensity L hg (primeProduct_squarefree B hB), hpf]
  simpa using upperSetDensity_eq_euler_add_defect g hL (B.sort (· ≤ ·))
    (B.sort_nodup _) (B.pairwise_sort _)
    (fun p hp => hB p (by simpa using hp))
noncomputable def primeDensity (ω : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => ω n / (n : ℝ), by simp⟩
@[simp]
theorem primeDensity_apply (ω : ArithmeticFunction ℝ) (n : ℕ) :
    primeDensity ω n = ω n / (n : ℝ) := rfl
theorem primeDensity_isMultiplicative {ω : ArithmeticFunction ℝ}
    (hω : ω.IsMultiplicative) : (primeDensity ω).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [hω.map_one]
  · intro m n hmn
    simp only [primeDensity_apply, hω.map_mul_of_coprime hmn, Nat.cast_mul,
      div_mul_div_comm]
theorem lowerSmallWeight_density_eq_euler_sub_defect (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * g d =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) -
        lowerDensityDefect (D ^ ε) g ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  lowerWeight_density_eq_euler_sub_defect _
    (Real.one_lt_rpow (by linarith) hε) (smallPrimes_prime P D ε)
    (fun _ hp => smallPrime_lt_level P (by linarith) hε.le (by linarith) hp) hg
theorem upperSmallWeight_density_eq_euler_add_defect (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * g d =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) +
        upperDensityDefect (D ^ ε) g ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  upperWeight_density_eq_euler_add_defect _
    (Real.one_lt_rpow (by linarith) hε) (smallPrimes_prime P D ε) hg
theorem smallWeight_density_bracket (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative)
    (hg01 : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p ≤ 1) :
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * g d) ≤
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) ∧
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) ≤
      ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * g d := by
  rw [lowerSmallWeight_density_eq_euler_sub_defect P hD hε hεsmall hg,
    upperSmallWeight_density_eq_euler_add_defect P hD hε hg]
  have hlo := lowerDensityDefect_nonneg (L := D ^ ε)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => hg01 p (by simpa using hp))
  have hup := upperDensityDefect_nonneg (L := D ^ ε)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => hg01 p (by simpa using hp))
  exact ⟨sub_le_self _ hlo, le_add_of_nonneg_right hup⟩
theorem smallWeight_source_density_identities (P : Finset ℕ)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    {ω : ArithmeticFunction ℝ} (hω : ω.IsMultiplicative) :
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        lowerSmallWeight P D ε d * (ω d / (d : ℝ))) =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) -
        lowerDensityDefect (D ^ ε) (primeDensity ω)
          ((geometricSmallPrimes P D ε).sort (· ≤ ·)) ∧
    (∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
        upperSmallWeight P D ε d * (ω d / (d : ℝ))) =
      (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) +
        upperDensityDefect (D ^ ε) (primeDensity ω)
          ((geometricSmallPrimes P D ε).sort (· ≤ ·)) :=
  ⟨lowerSmallWeight_density_eq_euler_sub_defect P hD hε hεsmall
      (primeDensity_isMultiplicative hω),
    upperSmallWeight_density_eq_euler_add_defect P hD hε
      (primeDensity_isMultiplicative hω)⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFRounding -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def roundedSieveCoordinate (L u : ℝ) : ℝ :=
  Real.log (⌈L⌉₊ : ℝ) / Real.log u
theorem roundedSieveCoordinate_pos {L u : ℝ} (hL : 1 < L) (hu : 1 < u) :
    0 < roundedSieveCoordinate L u :=
  div_pos (Real.log_pos (hL.trans_le (Nat.le_ceil L))) (Real.log_pos hu)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFIntervalDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
def DimensionOneProductBound (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ w z : ℝ, 2 ≤ w → w < z →
    (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
      (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFZeroDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def nonzeroDensityPrimes (B : Finset ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  B.filter (fun p => g p ≠ 0)
theorem nonzeroDensityPrimes_subset (B : Finset ℕ) (g : ℕ → ℝ) :
    nonzeroDensityPrimes B g ⊆ B := Finset.filter_subset _ _
theorem nonzeroDensityPrimes_pos {B : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) :
    ∀ p ∈ nonzeroDensityPrimes B g, 0 < g p ∧ g p < 1 := by
  intro p hp
  obtain ⟨hpB, hp0⟩ := Finset.mem_filter.mp hp
  exact ⟨lt_of_le_of_ne (hg p hpB).1 (Ne.symm hp0), (hg p hpB).2⟩
theorem eulerProduct_delete_zero (B : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ nonzeroDensityPrimes B g, (1 - g p)) =
      ∏ p ∈ B, (1 - g p) := by
  apply Finset.prod_subset (nonzeroDensityPrimes_subset B g)
  intro p hp hpn
  have hp0 : g p = 0 := by
    simpa only [nonzeroDensityPrimes, Finset.mem_filter, hp, true_and,
      not_not] using hpn
  simp only [hp0, sub_zero]
theorem dimensionOneProductBound_delete_zero {P : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (h : DimensionOneProductBound P g K) :
    DimensionOneProductBound (nonzeroDensityPrimes P g) g K := by
  intro w z hw hwz
  have heq : (nonzeroDensityPrimes P g).filter
      (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      nonzeroDensityPrimes
        (P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) g := by
    ext p
    simp only [nonzeroDensityPrimes, Finset.mem_filter]
    tauto
  rw [heq, Finset.prod_inv_distrib, eulerProduct_delete_zero,
    ← Finset.prod_inv_distrib]
  exact h w z hw hwz
theorem dimensionOneProductBound_truncate {P : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (h : DimensionOneProductBound P g K) (hK : 0 ≤ K) (u : ℝ) :
    DimensionOneProductBound
      (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)) g K := by
  intro w z hw hwz
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : Real.log w ≤ Real.log z :=
    Real.log_le_log (by linarith) hwz.le
  have hfactor : 1 ≤ 1 + K / Real.log w :=
    le_add_of_nonneg_right (div_nonneg hK hwlog.le)
  by_cases hwu : w < u
  · have hwm : w < min z u := lt_min hwz hwu
    have heq : (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < min z u) := by
      ext p
      simp only [Finset.mem_filter, lt_min_iff]
      tauto
    rw [heq]
    exact (h w (min z u) hw hwm).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by linarith) (min_le_left z u)) hwlog.le)
        (zero_le_one.trans hfactor))
  · have heq : (P.filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨⟨_, _, hpu⟩, _, hwp, _⟩ := Finset.mem_filter.mp hp |>.imp_left
        (fun ht => Finset.mem_filter.mp ht)
      exact hwu (hwp.trans_lt hpu)
    rw [heq, Finset.prod_empty]
    have hratio : 1 ≤ Real.log z / Real.log w := (one_le_div hwlog).mpr hzlog
    exact one_le_mul_of_one_le_of_one_le hratio hfactor
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFParameters -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
theorem dimensionOneProductBound_mono {P : Finset ℕ} {g : ℕ → ℝ} {K K' : ℝ}
    (h : DimensionOneProductBound P g K) (hKK : K ≤ K') :
    DimensionOneProductBound P g K' := by
  intro w z hw hwz
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : 0 ≤ Real.log z := (Real.log_pos (by linarith)).le
  exact (h w z hw hwz).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_right hKK hwlog.le))
      (div_nonneg hzlog hwlog.le))
theorem exp_sqrt_max_two_le (K : ℝ) :
    Real.exp (Real.sqrt (max K 2)) ≤
      Real.exp (Real.sqrt 2) * Real.exp (Real.sqrt K) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rcases le_total K 2 with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg K)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_left (Real.sqrt_nonneg 2)
theorem log_ceil_rpow_bounds {D ε : ℝ} (hD : 2 ≤ D)
    (hlarge : Real.log 2 ≤ ε * Real.log D) :
    ε * Real.log D ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) ∧
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ 2 * (ε * Real.log D) := by
  have hD0 : 0 < D := by linarith
  have hL0 : 0 < D ^ ε := Real.rpow_pos_of_pos hD0 ε
  have hlogL : Real.log (D ^ ε) = ε * Real.log D := Real.log_rpow hD0 ε
  have hL2 : 2 ≤ D ^ ε := by
    apply (Real.log_le_log_iff (by norm_num) hL0).mp
    simpa only [hlogL] using hlarge
  have hR0 : 0 < (⌈D ^ ε⌉₊ : ℝ) := hL0.trans_le (Nat.le_ceil _)
  have hR2 : (⌈D ^ ε⌉₊ : ℝ) ≤ (D ^ ε) ^ 2 := by
    have hc := Nat.ceil_lt_add_one hL0.le
    nlinarith
  constructor
  · rw [← hlogL]
    exact Real.log_le_log hL0 (Nat.le_ceil _)
  · calc
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ Real.log ((D ^ ε) ^ 2) :=
        Real.log_le_log hR0 hR2
      _ = 2 * (ε * Real.log D) := by rw [Real.log_pow, hlogL]; norm_num
theorem small_roundedSieveCoordinate_bounds {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hlarge : Real.log 2 ≤ ε * Real.log D) :
    1 / ε ≤ roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2)) ∧
      roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2)) ≤ 2 / ε := by
  have hdlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hden : 0 < ε ^ 2 * Real.log D := mul_pos (sq_pos_of_pos hε) hdlog
  obtain ⟨hlo, hup⟩ := log_ceil_rpow_bounds hD hlarge
  unfold roundedSieveCoordinate
  rw [Real.log_rpow (by linarith : 0 < D)]
  constructor
  · apply (le_div_iff₀ hden).mpr
    calc
      1 / ε * (ε ^ 2 * Real.log D) = ε * Real.log D := by field_simp
      _ ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) := hlo
  · apply (div_le_iff₀ hden).mpr
    calc
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ 2 * (ε * Real.log D) := hup
      _ = 2 / ε * (ε ^ 2 * Real.log D) := by field_simp
theorem small_rounded_power_budget {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hlarge : max (Real.log 2) ((2 / ε) ^ 13) ≤ ε * Real.log D) :
    (roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ^ 13 ≤
      Real.log (⌈D ^ ε⌉₊ : ℝ) := by
  have hlog := (le_max_left _ _).trans hlarge
  obtain ⟨hlo, hup⟩ := small_roundedSieveCoordinate_bounds hD hε hlog
  calc
    (roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ^ 13 ≤ (2 / ε) ^ 13 :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ 1 / ε).trans hlo) hup 13
    _ ≤ ε * Real.log D := (le_max_right _ _).trans hlarge
    _ ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) := (log_ceil_rpow_bounds hD hlog).1
theorem moving_envelope_le_exp_one {t s : ℝ} (hs : 0 < s) (ht : s ^ 13 ≤ t) :
    (1 + s ^ 12 / t) ^ s ≤ Real.exp 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (pow_pos hs 13) ht
  have hdiv : s ^ 12 / t ≤ 1 / s := by
    apply (div_le_div_iff₀ ht0 hs).mpr
    simpa only [one_mul, ← pow_succ] using ht
  have hbase : 1 + s ^ 12 / t ≤ Real.exp (1 / s) :=
    (add_le_add le_rfl hdiv).trans (by
      simpa only [add_comm] using Real.add_one_le_exp (1 / s))
  calc
    (1 + s ^ 12 / t) ^ s ≤ (Real.exp (1 / s)) ^ s :=
      Real.rpow_le_rpow (by positivity) hbase hs.le
    _ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp
theorem moving_range_of_power_budget {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)
    (hbudget : s ^ 13 ≤ Real.log R) (hlog : Real.exp 1 ≤ Real.log R) :
    s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) := by
  have hs0 : 0 ≤ s := by linarith
  have hpow : s ^ 12 ≤ s ^ 13 := by
    simpa only [mul_one, ← pow_succ] using
      mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 12)
  have hroot := Real.rpow_le_rpow (pow_nonneg hs0 12) (hpow.trans hbudget)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_natCast_mul hs0 12 (1 / 12)] at hroot
  norm_num at hroot
  have hlog27 : Real.log R ≤ Real.log (27 * R) :=
    Real.log_le_log hR (by linarith)
  have hloglog : 1 ≤ Real.log (Real.log (27 * R)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hlog.trans hlog27)
    simpa only [Real.log_exp] using hh
  exact hroot.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hloglog
      (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hlog).le _))
theorem small_rounded_moving_range {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : max (max (Real.log 2) ((2 / ε) ^ 13)) (Real.exp 1) ≤
      ε * Real.log D) :
    let R : ℝ := (⌈D ^ ε⌉₊ : ℝ)
    let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
    8 < s ∧
      s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) ∧
      (1 + s ^ 12 / Real.log R) ^ s ≤ Real.exp 1 := by
  dsimp only
  have hb := (le_max_left _ _).trans hlarge
  have hl := (le_max_left _ _).trans hb
  obtain ⟨hslo, _⟩ := small_roundedSieveCoordinate_bounds hD hε hl
  have h8 : (8 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by linarith)
  have hs8 := h8.trans_le hslo
  have hp := small_rounded_power_budget hD hε hb
  have hlog := ((le_max_right _ _).trans hlarge).trans
    (log_ceil_rpow_bounds hD hl).1
  refine ⟨hs8, ?_, moving_envelope_le_exp_one (by linarith) hp⟩
  exact moving_range_of_power_budget
    ((Real.rpow_pos_of_pos (by linarith : 0 < D) ε).trans_le (Nat.le_ceil _))
    (by linarith) hp hlog
theorem small_rounded_decay_bounds {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hlarge : Real.log 2 ≤ ε * Real.log D) :
    Real.exp (-roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) ≤
        Real.exp (-(1 / ε)) ∧
      (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
  constructor
  · exact Real.exp_le_exp.mpr
      (neg_le_neg (small_roundedSieveCoordinate_bounds hD hε hlarge).1)
  · exact Real.rpow_le_rpow_of_nonpos
      (mul_pos hε (Real.log_pos (by linarith)))
      (log_ceil_rpow_bounds hD hlarge).1 (by norm_num)
theorem small_rounded_error_bound (A B K : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hlarge : Real.log 2 ≤ ε * Real.log D) :
    let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
    A * Real.exp (-s) +
        B * Real.exp (Real.sqrt (max K 2)) * Real.exp (-s) *
          (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
      max A (B * Real.exp (Real.sqrt 2)) *
        (Real.exp (-(1 / ε)) +
          Real.exp (Real.sqrt K - 1 / ε) *
            (ε * Real.log D) ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  obtain ⟨hdec, hlog⟩ := small_rounded_decay_bounds hD hε hlarge
  have hK := exp_sqrt_max_two_le K
  have hAC : A ≤ max A (B * Real.exp (Real.sqrt 2)) := le_max_left _ _
  have hBC : B * Real.exp (Real.sqrt 2) ≤
      max A (B * Real.exp (Real.sqrt 2)) := le_max_right _ _
  have hC : 0 ≤ max A (B * Real.exp (Real.sqrt 2)) := hA.trans hAC
  have hlog0 : 0 ≤ (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_nonneg
      ((mul_pos hε (Real.log_pos (by linarith))).le.trans
        (log_ceil_rpow_bounds hD hlarge).1) _
  rw [mul_add, Real.exp_sub]
  apply add_le_add
  · exact mul_le_mul hAC hdec (Real.exp_pos _).le hC
  · calc
      B * Real.exp (Real.sqrt (max K 2)) *
          Real.exp (-roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))) *
          (Real.log (⌈D ^ ε⌉₊ : ℝ)) ^ (-(1 / 3 : ℝ)) ≤
        B * (Real.exp (Real.sqrt 2) * Real.exp (Real.sqrt K)) *
          Real.exp (-(1 / ε)) * (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
            apply mul_le_mul _ hlog hlog0
              (mul_nonneg (mul_nonneg hB (by positivity)) (Real.exp_pos _).le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hK hB) hdec
              (Real.exp_pos _).le (mul_nonneg hB (by positivity))
      _ = (B * Real.exp (Real.sqrt 2)) *
          (Real.exp (Real.sqrt K) / Real.exp (1 / ε)) *
          (ε * Real.log D) ^ (-(1 / 3 : ℝ)) := by
            rw [Real.exp_neg]
            ring
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBC (by positivity))
        exact Real.rpow_nonneg (mul_pos hε (Real.log_pos (by linarith))).le _
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayAsymptotic -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
section
theorem jr1965f_le_one (hh : RoughInput.Facts) {u : ℝ} (hu : 1 ≤ u) : jr1965f u ≤ 1 :=
  H1RosserDelayTransfer.lower_of_estimate hh.rosser hu
end
section
theorem one_le_jr1965F (hh : RoughInput.Facts) {u : ℝ} (hu : 1 ≤ u) : 1 ≤ jr1965F u :=
  H1RosserDelayTransfer.upper_of_estimate hh.rosser hu
end
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def densityBoundingSieve (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (g : ArithmeticFunction ℝ)
    (hgm : g.IsMultiplicative) (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) :
    BoundingSieve where
  support := ∅
  prodPrimes := (nonzeroDensityPrimes B g).prod id
  prodPrimes_squarefree := primeProduct_squarefree _
    (fun p hp => hB p (nonzeroDensityPrimes_subset B g hp))
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := g
  nu_mult := hgm
  nu_pos_of_prime := by
    intro p hp hpd
    have hpf : ((nonzeroDensityPrimes B g).prod id).primeFactors =
        nonzeroDensityPrimes B g := by
      simpa only [id_eq] using Nat.primeFactors_prod
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))
    have hmem : p ∈ nonzeroDensityPrimes B g := by
      rw [← hpf, Nat.mem_primeFactors]
      exact ⟨hp, hpd, (primeProduct_squarefree _
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))).ne_zero⟩
    exact (nonzeroDensityPrimes_pos hg p hmem).1
  nu_lt_one_of_prime := by
    intro p hp hpd
    have hpf : ((nonzeroDensityPrimes B g).prod id).primeFactors =
        nonzeroDensityPrimes B g := by
      simpa only [id_eq] using Nat.primeFactors_prod
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))
    have hmem : p ∈ nonzeroDensityPrimes B g := by
      rw [← hpf, Nat.mem_primeFactors]
      exact ⟨hp, hpd, (primeProduct_squarefree _
        (fun q hq => hB q (nonzeroDensityPrimes_subset B g hq))).ne_zero⟩
    exact (nonzeroDensityPrimes_pos hg p hmem).2
variable (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
  (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1)
@[simp]
theorem densityBoundingSieve_nu :
    (densityBoundingSieve B hB g hgm hg).nu = g := rfl
@[simp]
theorem densityBoundingSieve_primeFactors :
    (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors =
      nonzeroDensityPrimes B g := by
  change ((nonzeroDensityPrimes B g).prod id).primeFactors = _
  simpa only [id_eq] using Nat.primeFactors_prod
    (fun p hp => hB p (nonzeroDensityPrimes_subset B g hp))
theorem densityBoundingSieve_euler :
    (∏ p ∈ (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors,
      (1 - (densityBoundingSieve B hB g hgm hg).nu p)) =
        ∏ p ∈ B, (1 - g p) := by
  rw [densityBoundingSieve_primeFactors, densityBoundingSieve_nu,
    eulerProduct_delete_zero]
theorem densityBoundingSieve_dimensionOne {K : ℝ}
    (hdim : DimensionOneProductBound B g K) :
    DimensionOneProductBound
      (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors
      (densityBoundingSieve B hB g hgm hg).nu K := by
  rw [densityBoundingSieve_primeFactors, densityBoundingSieve_nu]
  exact dimensionOneProductBound_delete_zero hdim
theorem densityBoundingSieve_localProduct {K : ℝ} (hK : 0 ≤ K)
    (hdim : DimensionOneProductBound B g K) :
    let S := densityBoundingSieve B hB g hgm hg
    ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - S.nu p)⁻¹) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) := by
  dsimp only
  intro w z hw hwz
  obtain rfl | hwz := hwz.eq_or_lt
  · have hE :
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < w) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _ hp
      exact not_lt_of_ge hp.1 hp.2
    have hlog : 0 < Real.log w := Real.log_pos (by linarith)
    rw [hE, Finset.prod_empty, div_self hlog.ne', one_mul]
    exact le_add_of_nonneg_right (div_nonneg hK hlog.le)
  · have hfilter :
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
        (densityBoundingSieve B hB g hgm hg).prodPrimes.primeFactors.filter
          (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right (fun hp =>
        and_iff_right (Nat.prime_of_mem_primeFactors hp))
    rw [← hfilter]
    exact densityBoundingSieve_dimensionOne B hB g hgm hg hdim w z hw hwz
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFProducerBridgeSmall -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
noncomputable def smallDensityBoundingSieve (P : Finset ℕ) (D ε : ℝ)
    (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) : BoundingSieve :=
  densityBoundingSieve (geometricSmallPrimes P D ε) (smallPrimes_prime P D ε) g hgm hg
variable (P : Finset ℕ) (D ε : ℝ) (g : ArithmeticFunction ℝ)
  (hgm : g.IsMultiplicative)
  (hg : ∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1)
theorem smallDensityBoundingSieve_localProduct {K : ℝ} (hK : 0 ≤ K)
    (hdim : DimensionOneProductBound P g K) :
    let S := smallDensityBoundingSieve P D ε g hgm hg
    ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      (∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - S.nu p)⁻¹) ≤
          Real.log z / Real.log w * (1 + K / Real.log w) := by
  exact densityBoundingSieve_localProduct (geometricSmallPrimes P D ε)
    (smallPrimes_prime P D ε) g hgm hg hK
    (dimensionOneProductBound_truncate hdim hK (D ^ (ε ^ 2)))
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
section
open Filter Finset Real
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators Classical Interval Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace H1RosserDelayTransfer
noncomputable section
private theorem zero_primes (B : Finset ℕ) (g : ArithmeticFunction ℝ) (w : Finset ℕ → ℝ) :
    (∑ t ∈ (nonzeroDensityPrimes B g).powerset, w t * ∏ p ∈ t, g p) =
      ∑ t ∈ B.powerset, w t * ∏ p ∈ t, g p := by
  refine Finset.sum_subset (fun t ht => Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp ht).trans (nonzeroDensityPrimes_subset B g))) ?_
  intro t ht hnt
  have hz : (∏ p ∈ t, g p) = 0 := by
    by_contra hn
    apply hnt
    refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp ht hp, fun h => hn (Finset.prod_eq_zero hp h)⟩
  rw [hz, mul_zero]

private theorem ite_same_of_iff {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b : ℝ} (he : p ↔ q) : @ite ℝ p dp a b = @ite ℝ q dq a b := by
  have heq := propext he
  subst q
  rw [Subsingleton.elim dp dq]

private theorem coefficient (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) (D : ℝ) (b : Bool) :
    R b (densityBoundingSieve B hB g hgm hg) D =
      if b then upperSetDensity D g B else lowerSetDensity D g B := by
  unfold R P
  rw [densityBoundingSieve_primeFactors, densityBoundingSieve_nu]
  cases b
  · rw [if_neg (by decide : ¬false=true), lowerSetDensity, ← zero_primes B g (setWeight D)]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [← Nat.even_iff,
      setWeight,LowerAdmissibleSet,neg_one_pow_eq_ite]
    apply congrArg (fun v : ℝ => v * ∏ p ∈ t, g p)
    exact ite_same_of_iff Iff.rfl
  · rw [if_pos (by decide : true=true), upperSetDensity, ← zero_primes B g (upperSetWeight D)]
    apply Finset.sum_congr rfl
    intro t ht
    have hp (n : ℕ) : n%2=1 ↔ ¬Even n := by rw [Nat.even_iff]; omega
    simp only [hp, upperSetWeight, UpperAdmissibleSet, neg_one_pow_eq_ite]
    apply congrArg (fun v : ℝ => v * ∏ p ∈ t, g p)
    exact ite_same_of_iff Iff.rfl

set_option maxHeartbeats 1200000 in
private theorem transfer (h : Estimate) :
    ∃ C > (0:ℝ), ∀ (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
      (g : ArithmeticFunction ℝ) (hgm : g.IsMultiplicative)
      (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p < 1) (K : ℝ), 2 ≤ K →
      dim (densityBoundingSieve B hB g hgm hg) K →
      ∀ D z : ℝ, 1 < D → 1 < z → z ≤ D → (∀ p ∈ B, (p:ℝ) < z) →
        let s := roundedSieveCoordinate D z
        2 ≤ s → s^13 ≤ log (⌈D⌉₊:ℝ) → exp 1 ≤ log (⌈D⌉₊:ℝ) → ∀ b : Bool,
          let W := ∏ p ∈ B, (1-g p)
          |(if b then upperSetDensity D g B else lowerSetDensity D g B)-W| ≤
            W * terminalCost C K D s b := by
  obtain ⟨C,hC,h⟩ := h.2
  refine ⟨C,hC,?_⟩
  intro B hB g hgm hg K hK hlocal D z hD hz hzD hcut s hs hpow hlog b
  let S := densityBoundingSieve B hB g hgm hg
  have hpf : P S = nonzeroDensityPrimes B g := densityBoundingSieve_primeFactors B hB g hgm hg
  have hsub : P S ⊆ B := by rw [hpf]; exact nonzeroDensityPrimes_subset B g
  have hcut' : ∀ p ∈ P S, (p:ℝ)<z := fun p hp => hcut p (hsub hp)
  have hV : V S z = ∏ p ∈ B, (1-g p) := by
    unfold V
    rw [filter_eq_self.mpr hcut']
    exact densityBoundingSieve_euler B hB g hgm hg
  have hR : R b S D = if b then upperSetDensity D g B else lowerSetDensity D g B :=
    coefficient B hB g hgm hg D b
  have he := h S K hK hlocal D z hD hz hzD hcut' hs hpow hlog b
  dsimp only at he ⊢
  rw [hV,hR,G_eq] at he
  exact he

set_option maxHeartbeats 1800000 in
theorem small_of_estimate (h : Estimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (g : ArithmeticFunction ℝ),
          g.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P g K →
            let B := geometricSmallPrimes P D ε
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            lowerDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E ∧
            upperDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E := by
  obtain ⟨A,hA,hactual⟩ := transfer h
  let C := max A (A * Real.exp (Real.sqrt 2))
  refine ⟨C, hA.trans_le (le_max_left _ _), ?_⟩
  intro ε hε hεsmall
  let T := max (max (Real.log 2) ((2 / ε) ^ 13)) (Real.exp 1)
  refine ⟨max 2 (Real.exp (T / ε)), le_max_left _ _, ?_⟩
  intro D hD P g hgm hg K hK hdim
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hlarge : T ≤ ε * Real.log D := by
    have h := Real.log_le_log (Real.exp_pos (T / ε))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at h
    exact (div_le_iff₀ hε).mp h |>.trans_eq (mul_comm _ _)
  have hb := (le_max_left _ _).trans hlarge
  have hl := (le_max_left _ _).trans hb
  let S := smallDensityBoundingSieve P D ε g hgm hg
  let R := ⌈D ^ ε⌉₊
  let s := roundedSieveCoordinate (D ^ ε) (D ^ (ε ^ 2))
  have hL : 1 < D ^ ε := Real.one_lt_rpow (by linarith) hε
  have hu : 1 < D ^ (ε ^ 2) := Real.one_lt_rpow (by linarith) (sq_pos_of_pos hε)
  have hs8 : 8 < s := (small_rounded_moving_range hD2 hε hεsmall hlarge).1
  have hs : 2 ≤ s := by linarith
  have hbudget : s ^ 13 ≤ Real.log (R : ℝ) :=
    small_rounded_power_budget hD2 hε hb
  have hlog : Real.exp 1 ≤ Real.log (R : ℝ) :=
    ((le_max_right _ _).trans hlarge).trans (log_ceil_rpow_bounds hD2 hl).1
  let Q := geometricSmallPrimes P D ε
  let V := ∏ p ∈ Q, (1-g p)
  let E := C * (exp (-(1 / ε)) + exp (sqrt K - 1 / ε) *
        (ε * log D) ^ (-(1 / 3 : ℝ)))
  have hV : 0 ≤ V := Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hlocal : dim S (max K 2) :=
    smallDensityBoundingSieve_localProduct P D ε g hgm hg
      (hK.trans (le_max_left _ _)) (dimensionOneProductBound_mono hdim (le_max_left _ _))
  have hcut : ∀ p ∈ Q, (p:ℝ) < D^(ε^2) := fun p hp => (mem_filter.mp hp).2.2
  have hzD : D^(ε^2) ≤ D^ε :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  have hprice (b : Bool) : terminalCost A (max K 2) (D^ε) s b ≤ E := by
    unfold terminalCost
    refine (min_le_right _ _).trans ?_
    calc
      _ = A * exp (-s) + A * exp (sqrt (max K 2)) * exp (-s) *
          (log (R : ℝ)) ^ (-(1 / 3 : ℝ)) := by dsimp only [R]; ring
      _ ≤ E := small_rounded_error_bound A A K hA.le hA.le hD2 hε hl
  have hbound (b : Bool) :
      |(if b then upperSetDensity (D^ε) g Q else lowerSetDensity (D^ε) g Q)-V| ≤ V*E := by
    have hc := hactual Q (smallPrimes_prime P D ε) g hgm hg (max K 2)
      (le_max_right _ _) hlocal (D^ε) (D^(ε^2)) hL hu hzD hcut hs hbudget hlog b
    exact hc.trans (mul_le_mul_of_nonneg_left (hprice _) hV)
  have hlo : lowerSetDensity (D^ε) g Q = V - lowerDensityDefect (D^ε) g (Q.sort (· ≤ ·)) := by
    simpa [V] using lowerSetDensity_eq_euler_sub_defect g hL (Q.sort (· ≤ ·))
      (Q.sort_nodup _) (Q.pairwise_sort _)
      (fun p hp => smallPrimes_prime P D ε p (by simpa using hp))
      (fun p hp => (hcut p (by simpa using hp)).trans_le hzD)
  have hup : upperSetDensity (D^ε) g Q = V + upperDensityDefect (D^ε) g (Q.sort (· ≤ ·)) := by
    simpa [V] using upperSetDensity_eq_euler_add_defect g hL (Q.sort (· ≤ ·))
      (Q.sort_nodup _) (Q.pairwise_sort _)
      (fun p hp => smallPrimes_prime P D ε p (by simpa using hp))
  have hlower := (abs_le.mp (hbound false)).1
  have hupper := (abs_le.mp (hbound true)).2
  simp only [Bool.false_eq_true, if_false, hlo] at hlower
  simp only [if_true, hup] at hupper
  change lowerDensityDefect (D^ε) g (Q.sort (· ≤ ·)) ≤ V * E ∧
    upperDensityDefect (D^ε) g (Q.sort (· ≤ ·)) ≤ V * E
  constructor <;> linarith only [hlower,hupper]
end
end H1RosserDelayTransfer
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFFundamentalLemma -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset
open scoped Classical
section
theorem exists_smallDensityDefects_fundamental_bound (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (g : ArithmeticFunction ℝ),
          g.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε, 0 ≤ g p ∧ g p < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P g K →
            let B := geometricSmallPrimes P D ε
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            lowerDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E ∧
            upperDensityDefect (D ^ ε) g (B.sort (· ≤ ·)) ≤
                (∏ p ∈ B, (1 - g p)) * E :=
  H1RosserDelayTransfer.small_of_estimate hh.rosser
end
section
theorem exists_smallWeight_source_fundamental_density (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (ω : ArithmeticFunction ℝ),
          ω.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε,
            0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
            let B := geometricSmallPrimes P D ε
            let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            |(∑ d ∈ (B.prod id).divisors,
                lowerSmallWeight P D ε d * (ω d / (d : ℝ))) - V| ≤ V * E ∧
            |(∑ d ∈ (B.prod id).divisors,
                upperSmallWeight P D ε d * (ω d / (d : ℝ))) - V| ≤ V * E := by
  obtain ⟨C, hC, hbound⟩ := (exists_smallDensityDefects_fundamental_bound (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P ω hω hg K hK hdim
  have hD2 := hD₀.trans hD
  have h := hbound D hD P (primeDensity ω) (primeDensity_isMultiplicative hω)
    hg K hK hdim
  have hid := smallWeight_source_density_identities P hD2 hε hεsmall hω
  have hlo0 := lowerDensityDefect_nonneg (L := D ^ ε) (g := primeDensity ω)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => ⟨(hg p (by simpa using hp)).1, (hg p (by simpa using hp)).2.le⟩)
  have hup0 := upperDensityDefect_nonneg (L := D ^ ε) (g := primeDensity ω)
    ((geometricSmallPrimes P D ε).sort (· ≤ ·))
    (fun p hp => ⟨(hg p (by simpa using hp)).1, (hg p (by simpa using hp)).2.le⟩)
  dsimp only at h ⊢
  rw [hid.1, hid.2]
  simpa only [primeDensity_apply, sub_sub_cancel_left, abs_neg, add_sub_cancel_left,
    abs_of_nonneg hlo0, abs_of_nonneg hup0] using h
end
section
theorem exists_smallWeight_source_density_sandwich (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ) (ω : ArithmeticFunction ℝ),
          ω.IsMultiplicative →
          (∀ p ∈ geometricSmallPrimes P D ε,
            0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
          ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
            let B := geometricSmallPrimes P D ε
            let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
            let E := C * (Real.exp (-(1 / ε)) +
              Real.exp (Real.sqrt K - 1 / ε) *
                (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
            let lo := ∑ d ∈ (B.prod id).divisors,
              lowerSmallWeight P D ε d * (ω d / (d : ℝ))
            let hi := ∑ d ∈ (B.prod id).divisors,
              upperSmallWeight P D ε d * (ω d / (d : ℝ))
            V * (1 - E) ≤ lo ∧ lo ≤ V ∧ V ≤ hi ∧
              hi ≤ V * (1 + E) ∧ hi - lo ≤ 2 * V * E := by
  obtain ⟨C, hC, hbound⟩ := (exists_smallWeight_source_fundamental_density (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P ω hω hg K hK hdim
  have habs := hbound D hD P ω hω hg K hK hdim
  have hbracket := smallWeight_density_bracket P (hD₀.trans hD) hε hεsmall
    (primeDensity_isMultiplicative hω) (fun p hp => ⟨(hg p hp).1, (hg p hp).2.le⟩)
  dsimp only at habs ⊢
  have hlo := (abs_le.mp habs.1).1
  have hhi := (abs_le.mp habs.2).2
  refine ⟨?_, hbracket.1, hbracket.2, ?_, ?_⟩ <;> nlinarith
end
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def smallWeightDensity (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ ((geometricSmallPrimes P D ε).prod id).divisors,
    (if upper then upperSmallWeight P D ε d else lowerSmallWeight P D ε d) * g d
noncomputable def signedFamilyDensity (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ (P.prod id).divisors, signedFamilyAggregate upper P D ε label d * g d
noncomputable def roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p
noncomputable def negativeRoughMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ r ∈ R.powerset,
    (if Even r.card then 0 else -normalizedSignedSet upper b c D r) * ∏ p ∈ r, g p
private theorem smallWeightDensity_eq_powerset (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    smallWeightDensity upper P D ε g =
      ∑ a ∈ (geometricSmallPrimes P D ε).powerset,
        (if upper then upperSmallWeight P D ε (a.prod id)
          else lowerSmallWeight P D ε (a.prod id)) * ∏ p ∈ a, g p := by
  let B := geometricSmallPrimes P D ε
  have hsf := primeProduct_squarefree B (smallPrimes_prime P D ε)
  have hpf : (B.prod id).primeFactors = B := Nat.primeFactors_prod (smallPrimes_prime P D ε)
  rw [smallWeightDensity, sum_divisors_eq_sum_powerset hsf]
  change (∑ a ∈ (B.prod id).primeFactors.powerset, _) = _
  rw [hpf]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  exact hg.map_prod_of_subset_primeFactors (B.prod id) a
    (by simpa only [hpf] using mem_powerset.mp ha)
private theorem prod_partition (s B : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ s, g p) = (∏ p ∈ s \ B, g p) * ∏ p ∈ s ∩ B, g p := by
  rw [← Finset.prod_union]
  · rw [sdiff_union_inter]
  · exact Finset.disjoint_left.mpr
      (fun p hp hq => (mem_sdiff.mp hp).2 (mem_inter.mp hq).2)
theorem signedFamilyDensity_partition (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    signedFamilyDensity upper P D ε label g =
      ∑ r ∈ (P \ geometricSmallPrimes P D ε).powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
        (if LooseSign upper r.card then smallWeightDensity true P D ε g
          else smallWeightDensity false P D ε g) * ∏ p ∈ r, g p := by
  let B := geometricSmallPrimes P D ε
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  have hsf := primeProduct_squarefree P hP
  have hpf : (P.prod id).primeFactors = P := Nat.primeFactors_prod hP
  have hB : B ⊆ P := Finset.filter_subset _ _
  rw [signedFamilyDensity, sum_divisors_eq_sum_powerset hsf, hpf]
  calc
    _ = ∑ s ∈ P.powerset,
        normalizedSignedSet upper b c D (s \ B) *
        signedSmallWeight upper P D ε (s \ B).card ((s ∩ B).prod id) *
        ((∏ p ∈ s \ B, g p) * ∏ p ∈ s ∩ B, g p) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := mem_powerset.mp hs
      have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP p (hs' hp)
      have hspF : (s.prod id).primeFactors = s := Nat.primeFactors_prod hsp
      have hgs : g (s.prod id) = ∏ p ∈ s, g p :=
        hg.map_prod_of_subset_primeFactors (P.prod id) s
          (by simpa only [hpf] using hs')
      rw [signedFamilyAggregate_squarefree_normalized upper P label hD hε hlabel hhead
        (primeProduct_squarefree s hsp) (by simpa only [hspF] using hs'),
        hspF, hgs, prod_partition s B g]
    _ = ∑ r ∈ (P \ B).powerset, ∑ a ∈ B.powerset,
        normalizedSignedSet upper b c D r *
        signedSmallWeight upper P D ε r.card (a.prod id) *
        ((∏ p ∈ r, g p) * ∏ p ∈ a, g p) := by
      simpa only [Finset.inter_eq_right.mpr hB] using
        sum_powerset_partition P B (fun r a =>
          normalizedSignedSet upper b c D r *
          signedSmallWeight upper P D ε r.card (a.prod id) *
          ((∏ p ∈ r, g p) * ∏ p ∈ a, g p))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [smallWeightDensity_eq_powerset true P D ε hg,
        smallWeightDensity_eq_powerset false P D ε hg]
      simp only [Bool.false_eq_true, if_false, if_true]
      unfold signedSmallWeight
      by_cases hr : LooseSign upper r.card <;> simp only [hr, if_false, if_true]
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
private theorem coefficient_small_replacement (upper : Bool) (b c : ℕ → ℝ)
    (D lo hi : ℝ) (r : Finset ℕ) :
    normalizedSignedSet upper b c D r * (if LooseSign upper r.card then hi else lo) =
      (if upper then hi else lo) * normalizedSignedSet upper b c D r +
        (if upper then 1 else -1) * (hi - lo) *
          (if Even r.card then 0 else -normalizedSignedSet upper b c D r) := by
  cases upper <;> by_cases heven : Even r.card <;>
    simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      LooseSign, Bool.false_eq_true, if_false, if_true, heven, not_true_eq_false,
      not_false_eq_true] <;> split_ifs <;> ring
theorem signedFamilyDensity_replacement_identity (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {g : ArithmeticFunction ℝ} (hg : g.IsMultiplicative) :
    let B := geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (label p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    signedFamilyDensity upper P D ε label g =
      smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g +
        (if upper then 1 else -1) *
          (smallWeightDensity true P D ε g - smallWeightDensity false P D ε g) *
          negativeRoughMass upper b c D (P \ B) g := by
  dsimp only
  rw [signedFamilyDensity_partition upper P hP label hD hε hlabel hhead hg]
  simp only [roughSignedDensity, negativeRoughMass, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [coefficient_small_replacement]
  cases upper <;> simp only [if_true, Bool.false_eq_true, if_false] <;> ring
theorem negativeRoughMass_bounds (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    0 ≤ negativeRoughMass upper b c D R g ∧
      negativeRoughMass upper b c D R g ≤ ∏ p ∈ R, (1 + g p) := by
  have hcoeff : ∀ r : Finset ℕ,
      0 ≤ (if Even r.card then (0 : ℝ) else -normalizedSignedSet upper b c D r) ∧
        (if Even r.card then (0 : ℝ) else -normalizedSignedSet upper b c D r) ≤ 1 := by
    intro r
    cases upper <;> by_cases heven : Even r.card <;>
      simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
        Bool.false_eq_true, if_false, if_true, heven] <;> (try split_ifs) <;> norm_num
  have hprod : ∀ r ∈ R.powerset, 0 ≤ ∏ p ∈ r, g p :=
    fun r hr => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hr hp))
  constructor
  · exact Finset.sum_nonneg
      (fun r hr => mul_nonneg (hcoeff r).1 (hprod r hr))
  · rw [Finset.prod_one_add]
    exact Finset.sum_le_sum (fun r hr => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoeff r).2 (hprod r hr))
section
theorem exists_signedFamilyDensity_replacement_bound (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
                let E := C * (Real.exp (-(1 / ε)) +
                  Real.exp (Real.sqrt K - 1 / ε) *
                    (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                0 ≤ (if upper then 1 else -1) * δ ∧
                  |δ| ≤ 2 * V * E * ∏ p ∈ P \ B, (1 + ω p / (p : ℝ)) := by
  obtain ⟨C, hC, hfund⟩ := (exists_smallWeight_source_density_sandwich (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hfund⟩ := hfund ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hD2 : 2 ≤ D := hD₀.trans hD
  have hsmall := hfund D hD P ω hω
    (fun p hp => hg p (Finset.mem_filter.mp hp).1) K hK hdim
  let B := geometricSmallPrimes P D ε
  let label := geometricSieveLabel D ε
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  let g := primeDensity ω
  let V := ∏ p ∈ B, (1 - ω p / (p : ℝ))
  let E := C * (Real.exp (-(1 / ε)) +
    Real.exp (Real.sqrt K - 1 / ε) * (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
  let gap := smallWeightDensity true P D ε g - smallWeightDensity false P D ε g
  have hgap0 : 0 ≤ gap := by
    dsimp only at hsmall
    dsimp [gap, smallWeightDensity, g]
    linarith [hsmall.2.1, hsmall.2.2.1]
  have hgap : gap ≤ 2 * V * E := by
    simpa only [gap, smallWeightDensity, Bool.false_eq_true, if_false, if_true,
      g, primeDensity_apply] using hsmall.2.2.2.2
  have hmax0 : 0 ≤ 2 * V * E := hgap0.trans hgap
  have hm := negativeRoughMass_bounds upper b c D (P \ B) g
    (fun p hp => (hg p (Finset.mem_sdiff.mp hp).1).1)
  have hid := signedFamilyDensity_replacement_identity upper P hP label hD2 hε
    (geometricSieveLabel_mem P hP (by linarith) hε)
    (geometricSieveLabel_head_lt P hP (by linarith) hε hcut)
    (primeDensity_isMultiplicative hω)
  change signedFamilyDensity upper P D ε label g =
    smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g +
      (if upper then 1 else -1) * gap * negativeRoughMass upper b c D (P \ B) g at hid
  have hcost : gap * negativeRoughMass upper b c D (P \ B) g ≤
      2 * V * E * ∏ p ∈ P \ B, (1 + g p) :=
    mul_le_mul hgap hm.2 hm.1 hmax0
  change 0 ≤ (if upper then 1 else -1) *
      (signedFamilyDensity upper P D ε label g -
        smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g) ∧
    |signedFamilyDensity upper P D ε label g -
      smallWeightDensity upper P D ε g * roughSignedDensity upper b c D (P \ B) g| ≤
      2 * V * E * ∏ p ∈ P \ B, (1 + g p)
  rw [hid, add_sub_cancel_left]
  have hn := mul_nonneg hgap0 hm.1
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul,
    neg_mul, abs_neg, neg_neg, abs_of_nonneg hn] <;> exact ⟨hn, hcost⟩
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFRoughComparison -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset
open scoped Classical
noncomputable def ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
  if upper then SmallRosser.upperSetWeight D s else SmallRosser.setWeight D s
noncomputable def roughOrdinaryDensity (upper : Bool) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p
def RoughCollision (b : ℕ → ℝ) (s : Finset ℕ) : Prop :=
  ¬Set.InjOn b (↑s : Set ℕ)
def RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : Prop :=
  RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s
noncomputable def roughCollisionSets (b : ℕ → ℝ) (R : Finset ℕ) :
    Finset (Finset ℕ) :=
  R.powerset.filter (RoughCollision b)
noncomputable def roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) : Finset (Finset ℕ) :=
  R.powerset.filter (RoughBoundaryCrossing upper b c D)
noncomputable def roughCollisionMass (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ roughCollisionSets b R, ∏ p ∈ s, g p
noncomputable def roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p
theorem roughBoundaryCrossing_iff (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) :
    RoughBoundaryCrossing upper b c D s ↔
      RoundedSupport upper b D s ∧
        (((∏ p ∈ s, b p) < D ∧ D ≤ ∏ p ∈ s, c p) ∨
          ∃ p ∈ s,
            (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) ∧
            (∏ q ∈ s.filter (fun q => p ≤ q), b q) * b p ^ 2 < D ∧
            D ≤ (∏ q ∈ s.filter (fun q => p ≤ q), c q) * c p ^ 2) := by
  constructor
  · rintro ⟨hb, hc⟩
    refine ⟨hb, ?_⟩
    by_cases hprod : (∏ p ∈ s, c p) < D
    · have hbad : ¬RoundedSetAdmissible upper c D s :=
        fun h => hc ⟨hprod, h⟩
      simp only [RoundedSetAdmissible, not_forall, not_lt] at hbad
      obtain ⟨p, hp, hpar, hfail⟩ := hbad
      exact Or.inr ⟨p, hp, hpar, hb.2 p hp hpar, hfail⟩
    · exact Or.inl ⟨hb.1, le_of_not_gt hprod⟩
  · rintro ⟨hb, hbad⟩
    refine ⟨hb, ?_⟩
    intro hc
    rcases hbad with hprod | ⟨p, hp, hpar, _, hfail⟩
    · exact (not_lt_of_ge hprod.2) hc.1
    · exact (not_lt_of_ge hfail) (hc.2 p hp hpar)
theorem ordinaryRoughSet_eq_support (upper : Bool) (D : ℝ) (s : Finset ℕ) :
    ordinaryRoughSet upper D s =
      if RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s then
        (if Even s.card then 1 else -1) else 0 := by
  cases upper <;>
    simp only [ordinaryRoughSet, Bool.false_eq_true, if_false, if_true,
      SmallRosser.setWeight, SmallRosser.upperSetWeight,
      roundedSupport_cast_lower_iff, roundedSupport_cast_upper_iff]
theorem normalizedSignedSet_eq_ordinaryRoughSet_of_good
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p)
    (hcollision : ¬RoughCollision b s)
    (hboundary : ¬RoughBoundaryCrossing upper b c D s) :
    normalizedSignedSet upper b c D s = ordinaryRoughSet upper D s := by
  have hinj : Set.InjOn b (↑s : Set ℕ) := not_not.mp hcollision
  have hbc : RoundedSupport upper b D s ↔ RoundedSupport upper c D s :=
    ⟨fun h => Classical.byContradiction (fun hc => hboundary ⟨h, hc⟩),
      roundedSupport_mono hb (fun p hp => (hbp p hp).trans (hpc p hp))⟩
  have hcast : RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s ↔
      RoundedSupport upper b D s :=
    ⟨roundedSupport_mono hb hbp,
      fun h => roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc (hbc.mp h)⟩
  rw [ordinaryRoughSet_eq_support, hcast]
  cases upper <;>
    simp only [normalizedSignedSet, Bool.false_eq_true, if_false, if_true,
      normalizedUpperSet, normalizedLowerSet, TightRoundedSupport, hinj, true_and,
      ← hbc] <;> split_ifs <;> rfl
theorem normalizedSignedSet_abs_sub_le_one (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (s : Finset ℕ) :
    |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤ 1 := by
  cases upper <;> by_cases heven : Even s.card <;>
    simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      ordinaryRoughSet, SmallRosser.upperSetWeight, SmallRosser.setWeight,
      Bool.false_eq_true, if_false, if_true, heven] <;> split_ifs <;> norm_num
theorem normalizedSignedSet_directed_nonneg
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    0 ≤ (if upper then 1 else -1) *
      (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) := by
  cases upper <;>
    simp only [normalizedSignedSet, ordinaryRoughSet, Bool.false_eq_true,
      if_false, if_true, one_mul, neg_one_mul]
  · linarith [normalizedLowerSet_le_setWeight hb hbp hpc (D := D)]
  · exact sub_nonneg.mpr (upperSetWeight_le_normalizedUpperSet hb hbp hpc)
theorem normalizedSignedSet_abs_sub_le_bad
    {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤
      (if RoughCollision b s then 1 else 0) +
        (if RoughBoundaryCrossing upper b c D s then 1 else 0) := by
  have hunit := normalizedSignedSet_abs_sub_le_one upper b c D s
  by_cases hc : RoughCollision b s <;>
    by_cases hx : RoughBoundaryCrossing upper b c D s <;>
    simp only [hc, hx, if_true, if_false]
  · linarith
  · linarith
  · linarith
  · rw [normalizedSignedSet_eq_ordinaryRoughSet_of_good hb hbp hpc hc hx]
    norm_num
theorem roughSignedDensity_comparison
    (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ)
    (hb : ∀ p ∈ R, 0 ≤ b p)
    (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p)
    (hg : ∀ p ∈ R, 0 ≤ g p) :
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
  have hid :
      (if upper then (1 : ℝ) else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) =
        ∑ s ∈ R.powerset, ((if upper then 1 else -1) *
          (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s)) *
          ∏ p ∈ s, g p := by
    simp only [roughSignedDensity, roughOrdinaryDensity, ← Finset.sum_sub_distrib,
      Finset.mul_sum, sub_mul, mul_assoc]
  rw [hid]
  have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
    fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  constructor
  · apply Finset.sum_nonneg
    intro s hs
    exact mul_nonneg
      (normalizedSignedSet_directed_nonneg
        (fun p hp => hb p (mem_powerset.mp hs hp))
        (fun p hp => hbp p (mem_powerset.mp hs hp))
        (fun p hp => hpc p (mem_powerset.mp hs hp))) (hprod s hs)
  · simp only [roughCollisionMass, roughBoundaryMass, roughCollisionSets,
      roughBoundarySets, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s hs
    have hbad := normalizedSignedSet_abs_sub_le_bad
      (upper := upper) (D := D)
      (fun p hp => hb p (mem_powerset.mp hs hp))
      (fun p hp => hbp p (mem_powerset.mp hs hp))
      (fun p hp => hpc p (mem_powerset.mp hs hp))
    have hsign : (if upper then (1 : ℝ) else -1) *
        (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) ≤
        |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| := by
      cases upper <;> simp only [Bool.false_eq_true, if_false, if_true,
        one_mul, neg_one_mul]
      · exact neg_le_abs _
      · exact le_abs_self _
    convert mul_le_mul_of_nonneg_right (hsign.trans hbad) (hprod s hs) using 1
    simp only [add_mul, ite_mul, one_mul, zero_mul]
theorem sum_powerset_superset_prod (R A : Finset ℕ) (hA : A ⊆ R)
    (g : ℕ → ℝ) :
    (∑ s ∈ R.powerset.filter (fun s => A ⊆ s), ∏ p ∈ s, g p) =
      (∏ p ∈ A, g p) * ∏ p ∈ R \ A, (1 + g p) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_bij (fun s _ => s \ A)
  · intro s hs
    exact mem_powerset.mpr
      (fun p hp => mem_sdiff.mpr
        ⟨mem_powerset.mp (mem_filter.mp hs).1 (mem_sdiff.mp hp).1,
          (mem_sdiff.mp hp).2⟩)
  · intro s hs t ht heq
    calc
      s = s \ A ∪ A := (sdiff_union_of_subset (mem_filter.mp hs).2).symm
      _ = t \ A ∪ A := congrArg (fun u => u ∪ A) heq
      _ = t := sdiff_union_of_subset (mem_filter.mp ht).2
  · intro t ht
    have hsub := mem_powerset.mp ht
    have hdis : Disjoint t A := disjoint_left.mpr
      (fun p hp hpa => (mem_sdiff.mp (hsub hp)).2 hpa)
    refine ⟨t ∪ A, mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩, ?_⟩
    · exact union_subset
        (fun p hp => (mem_sdiff.mp (hsub hp)).1) hA
    · exact union_sdiff_cancel_right hdis
  · intro s hs
    simpa only [mul_comm] using (Finset.prod_sdiff (f := g) (mem_filter.mp hs).2).symm
theorem sum_powerset_contains_pair_prod (R : Finset ℕ) (g : ℕ → ℝ)
    {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) :
    (∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r) =
      g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
  have hpair : ({p, q} : Finset ℕ) ⊆ R :=
    insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩
  simpa only [insert_subset_iff, singleton_subset_iff, Finset.prod_pair hpq] using
    sum_powerset_superset_prod R {p, q} hpair g
theorem roughCollision_iff_exists_pair (b : ℕ → ℝ) (s : Finset ℕ) :
    RoughCollision b s ↔ ∃ p ∈ s, ∃ q ∈ s, p < q ∧ b p = b q := by
  constructor
  · intro hc
    by_contra hn
    apply hc
    intro p hp q hq heq
    by_contra hpq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hn ⟨p, hp, q, hq, hlt, heq⟩
    · exact hn ⟨q, hq, p, hp, hgt, heq.symm⟩
  · rintro ⟨p, hp, q, hq, hpq, heq⟩ hinj
    exact (ne_of_lt hpq) (hinj hp hq heq)
noncomputable def roughCollisionPairMass (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g p * g q
theorem roughCollisionMass_le_pair_euler (b : ℕ → ℝ) (R : Finset ℕ)
    (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    roughCollisionMass b R g ≤
      (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
  have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
    fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  calc
    roughCollisionMass b R g =
        ∑ s ∈ R.powerset, if RoughCollision b s then ∏ p ∈ s, g p else 0 := by
      simp only [roughCollisionMass, roughCollisionSets, Finset.sum_filter]
    _ ≤ ∑ s ∈ R.powerset, ∑ p ∈ R,
        ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
          if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      have hw := hprod s hs
      have hterm : ∀ p q : ℕ,
          0 ≤ (if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0) :=
        fun _ _ => by split_ifs <;> positivity
      by_cases hc : RoughCollision b s
      · rw [if_pos hc]
        obtain ⟨p, hp, q, hq, hpq, heq⟩ :=
          (roughCollision_iff_exists_pair b s).mp hc
        have hqR : q ∈ R.filter (fun q => p < q ∧ b p = b q) :=
          mem_filter.mpr ⟨mem_powerset.mp hs hq, hpq, heq⟩
        have hinner := Finset.single_le_sum (fun q _ => hterm p q) hqR
        have houter := Finset.single_le_sum
          (f := fun p => ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
            if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0)
          (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q)) (mem_powerset.mp hs hp)
        apply le_trans _ houter
        simpa only [hp, hq, and_self, if_true] using hinner
      · rw [if_neg hc]
        exact Finset.sum_nonneg
          (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q))
    _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        ∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      exact sum_powerset_contains_pair_prod R g hp (mem_filter.mp hq).1
        (ne_of_lt (mem_filter.mp hq).2.1)
    _ ≤ ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
        (∏ r ∈ R, (1 + g r)) * (g p * g q) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      have hE : (∏ r ∈ R \ {p, q}, (1 + g r)) ≤ ∏ r ∈ R, (1 + g r) :=
        Finset.prod_le_prod_of_subset_of_one_le sdiff_subset
          (fun r hr => by linarith [hg r (mem_sdiff.mp hr).1])
          (fun r hr _ => by linarith [hg r hr])
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hE (mul_nonneg (hg p hp) (hg q (mem_filter.mp hq).1))
    _ = (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
      simp only [roughCollisionPairMass, Finset.mul_sum]
theorem roughSignedDensity_canonical_comparison
    (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P \ geometricSmallPrimes P D ε, 0 ≤ g p) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
  dsimp only
  apply roughSignedDensity_comparison
  · intro p _
    exact (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
  · intro p hp
    exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
      (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
  · intro p hp
    exact (geometricPrimeBox_upper P (by linarith) _ p
      (geometricSieveLabel_mem P hP hD hε p hp)).le
  · exact hg
theorem roughSignedDensity_canonical_pair_bound
    (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P \ geometricSmallPrimes P D ε, 0 ≤ g p) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    0 ≤ (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
      (if upper then 1 else -1) *
        (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
        (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g +
          roughBoundaryMass upper b c D R g := by
  dsimp only
  obtain ⟨h0, h1⟩ := roughSignedDensity_canonical_comparison upper P hP hD hε g hg
  exact ⟨h0, h1.trans (add_le_add (roughCollisionMass_le_pair_euler _ _ g hg) le_rfl)⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFRoughEuler -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
private theorem plusProduct_le_euler_mul_square {g : ℕ → ℝ}
    (R : Finset ℕ) {A : ℝ}
    (hg : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1)
    (hA : (∏ p ∈ R, (1 - g p))⁻¹ ≤ A) :
    (∏ p ∈ R, (1 + g p)) ≤ (∏ p ∈ R, (1 - g p)) * A ^ 2 := by
  let V := ∏ p ∈ R, (1 - g p)
  have hV : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr (hg p hp).2
  have hprod : (∏ p ∈ R, (1 + g p)) * V ≤ 1 := by
    rw [show V = ∏ p ∈ R, (1 - g p) from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_one
      (fun p hp => mul_nonneg (by linarith [(hg p hp).1])
        (sub_nonneg.mpr (hg p hp).2.le))
      (fun p _ => by nlinarith [sq_nonneg (g p)])
  have hAV : 1 ≤ A * V := (inv_le_iff_one_le_mul₀ hV).mp hA
  have hpow : 1 ≤ (A * V) ^ 2 := one_le_pow₀ hAV
  apply (mul_le_mul_iff_left₀ hV).mp
  nlinarith [show (A * V) ^ 2 = V * (V * A ^ 2) by ring]
theorem roughEulerProduct_le_normalized (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ≤
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 2 := by
  let u := D ^ (ε ^ 2)
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hD0 _
  have hlogu : Real.log u = ε ^ 2 * Real.log D := Real.log_rpow hD0 _
  have hu2 : 2 ≤ u := by
    have hexp : Real.exp 1 ≤ u := by
      apply (Real.log_le_log_iff (Real.exp_pos _) hu0).mp
      simpa only [Real.log_exp, hlogu] using hlarge
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact htwo.trans hexp
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have huD : u < D := by
    calc
      u < D ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) hε2
      _ = D := Real.rpow_one _
  have hsqrt : Real.sqrt D ≤ D := by
    nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
  have heq : P \ geometricSmallPrimes P D ε =
      P.filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpP, hpB⟩ := Finset.mem_sdiff.mp hp
      have hlow : u ≤ (p : ℝ) := by
        by_contra hn
        exact hpB (Finset.mem_filter.mpr ⟨hpP, hP p hpP, lt_of_not_ge hn⟩)
      exact Finset.mem_filter.mpr
        ⟨hpP, hP p hpP, hlow, (hcut p hp).trans_le hsqrt⟩
    · intro hp
      obtain ⟨hpP, _, hlow, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpP, fun hpB =>
        (not_lt_of_ge hlow) (Finset.mem_filter.mp hpB).2.2⟩
  apply plusProduct_le_euler_mul_square _
    (fun p hp => hg p (Finset.mem_sdiff.mp hp).1)
  rw [heq, ← Finset.prod_inv_distrib]
  have h := hdim u D hu2 huD
  rw [hlogu] at h
  convert h using 1
  field_simp
private theorem eulerProduct_small_mul_rough (P : Finset ℕ) (D ε : ℝ)
    (g : ℕ → ℝ) :
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) =
        ∏ p ∈ P, (1 - g p) := by
  have hB : geometricSmallPrimes P D ε ⊆ P := Finset.filter_subset _ _
  rw [mul_comm, ← Finset.prod_union Finset.sdiff_disjoint,
    Finset.sdiff_union_of_subset hB]
section
theorem exists_signedFamilyDensity_replacement_normalized (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (Real.exp (-(1 / ε)) +
                  Real.exp (Real.sqrt K - 1 / ε) *
                    (ε * Real.log D) ^ (-(1 / 3 : ℝ)))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                1 ≤ ε ^ 2 * Real.log D ∧
                  0 ≤ (if upper then 1 else -1) * δ ∧
                    |δ| ≤ 2 * V * E / ε ^ 4 *
                      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := (exists_signedFamilyDensity_replacement_bound (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₁, hD₁, hbound⟩ := hbound ε hε hεsmall
  refine ⟨max D₁ (Real.exp (1 / ε ^ 2)), hD₁.trans (le_max_left _ _), ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hDold : D₁ ≤ D := (le_max_left _ _).trans hD
  have hD2 : 2 ≤ D := hD₁.trans hDold
  have hlarge : 1 ≤ ε ^ 2 * Real.log D := by
    have hh := Real.log_le_log (Real.exp_pos (1 / ε ^ 2))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hh |>.trans_eq (mul_comm _ _)
  have h := hbound D hDold P hP hcut ω hω hg K hK hdim upper
  have he := roughEulerProduct_le_normalized P hP hD2 hε hεsmall hlarge
    hcut (g := primeDensity ω) hg hdim
  dsimp only at h ⊢
  refine ⟨hlarge, h.1, h.2.trans ?_⟩
  simp only [primeDensity_apply] at he
  have hmul := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * (∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) from by
      have hV : 0 < ∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ)) :=
        Finset.prod_pos (fun p hp =>
        sub_pos.mpr (hg p (Finset.mem_filter.mp hp).1).2)
      have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
      positivity)
  have hid := eulerProduct_small_mul_rough P D ε (primeDensity ω)
  simp only [primeDensity_apply] at hid
  convert hmul using 1
  rw [show 2 * (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) / ε ^ 4 *
      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 =
    2 * ((∏ p ∈ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ))) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - ω p / (p : ℝ)))) *
      (C * (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * Real.log D) ^ (-(1 / 3 : ℝ)))) / ε ^ 4 *
      (1 + K / (ε ^ 2 * Real.log D)) ^ 2 by rw [hid]]
  ring
end
private theorem exp_neg_inv_div_fourth_le {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-(1 / ε)) / ε ^ 4 ≤ 120 * ε := by
  have hpow := Real.pow_div_factorial_le_exp (1 / ε) (by positivity) 5
  norm_num only [Nat.factorial] at hpow
  have hm := mul_le_mul_of_nonneg_left hpow
    (by positivity : (0 : ℝ) ≤ 120 * ε ^ 5)
  have hid : 120 * ε ^ 5 * ((1 / ε) ^ 5 / (120 : ℝ)) = 1 := by
    field_simp
  rw [hid] at hm
  rw [div_le_iff₀ (pow_pos hε 4), Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  convert hm using 1
  ring
theorem roughEuler_replacement_scalar {ε L K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L) (hK : 0 ≤ K)
    (ht : 1 ≤ ε ^ 2 * L) :
    (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
      (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 *
        (1 + K / (ε ^ 2 * L)) ^ 2 ≤
      120 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))) := by
  let t := ε ^ 2 * L
  let x := t ^ (-(1 / 3 : ℝ))
  let a := Real.exp (Real.sqrt K)
  let b := Real.exp (2 * K)
  let H := Real.exp (6 * K + 2)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hx1 : x ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1) ht
        (by norm_num : -(1 / 3 : ℝ) ≤ 0)
  have htinv : t⁻¹ ≤ x := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have htinvsq : (t⁻¹) ^ 2 ≤ x := by
    have hi : t⁻¹ ≤ 1 := by
      simpa using (inv_le_one₀ ht0).mpr ht
    nlinarith [inv_nonneg.mpr ht0.le]
  have hpoly : 2 * K + K ^ 2 ≤ b := by
    have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + K) he 2
    have hb : Real.exp K ^ 2 = b := by
      dsimp [b]
      rw [show 2 * K = K + K by ring, Real.exp_add]
      ring
    rw [hb] at hs
    nlinarith
  have hfactor : (1 + K / t) ^ 2 ≤ 1 + b * x := by
    have hi := mul_le_mul_of_nonneg_left htinv (by positivity : 0 ≤ 2 * K)
    have hisq := mul_le_mul_of_nonneg_left htinvsq (sq_nonneg K)
    have hp := mul_le_mul_of_nonneg_right hpoly hx0
    rw [div_eq_mul_inv]
    nlinarith
  have hy : (ε * L) ^ (-(1 / 3 : ℝ)) ≤ x := by
    apply Real.rpow_le_rpow_of_nonpos ht0
    · dsimp [t]
      nlinarith [mul_nonneg (sq_nonneg ε) hL.le]
    · norm_num
  have hsqrt : Real.sqrt K ≤ K + 1 := by
    nlinarith [Real.sq_sqrt hK, Real.sqrt_nonneg K, sq_nonneg (K - 1)]
  have ha : a ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hb : b ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hab : a * b ≤ H := by
    dsimp [a, b, H]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  have hcombine : (1 + a * x) * (1 + b * x) ≤ 1 + 3 * H * x := by
    have hxx : x ^ 2 ≤ x := by nlinarith
    have hxmul := mul_le_mul_of_nonneg_left hxx (mul_nonneg ha0 hb0)
    have hax := mul_le_mul_of_nonneg_right ha hx0
    have hbx := mul_le_mul_of_nonneg_right hb hx0
    have habx := mul_le_mul_of_nonneg_right hab hx0
    nlinarith
  have hbudget : x / ε ^ 4 ≤ (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
    have hep : ε ^ 12 ≤ ε ^ 2 := by
      have hh := pow_le_pow_left₀ hε.le hε1 10
      norm_num at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
        show ε ^ 12 = ε ^ 2 * ε ^ 10 by ring]
    have hx : x ≤ (ε ^ 12 * L) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right hep hL.le) (by norm_num)
    have heq : (ε ^ 12 * L) ^ (-(1 / 3 : ℝ)) =
        (ε ^ 4)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL.le,
        ← Real.rpow_natCast_mul hε.le]
      norm_num
    rw [heq] at hx
    have hh := div_le_div_of_nonneg_right hx (pow_nonneg hε.le 4)
    calc
      x / ε ^ 4 ≤ (ε ^ 4)⁻¹ * L ^ (-(1 / 3 : ℝ)) / ε ^ 4 := hh
      _ = (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by ring
  have hneg : Real.exp (-(1 / ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsource :
      Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * L) ^ (-(1 / 3 : ℝ)) ≤
          Real.exp (-(1 / ε)) * (1 + a * x) := by
    have hh := mul_le_mul_of_nonneg_left hy
      (Real.exp_pos (Real.sqrt K - 1 / ε)).le
    rw [sub_eq_add_neg, Real.exp_add] at hh ⊢
    dsimp [a]
    nlinarith
  have htotal :
      (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
        (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 *
          (1 + K / t) ^ 2 ≤
        Real.exp (-(1 / ε)) / ε ^ 4 * (1 + 3 * H * x) := by
    calc
      _ ≤ (Real.exp (-(1 / ε)) * (1 + a * x) / ε ^ 4) * (1 + b * x) :=
        mul_le_mul (div_le_div_of_nonneg_right hsource (pow_nonneg hε.le 4))
          hfactor (sq_nonneg _) (by positivity)
      _ = Real.exp (-(1 / ε)) / ε ^ 4 * ((1 + a * x) * (1 + b * x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcombine (by positivity)
  have hdec := exp_neg_inv_div_fourth_le hε
  have htail :
      Real.exp (-(1 / ε)) / ε ^ 4 * (3 * H * x) ≤
        3 * H * ((ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ))) := by
    calc
      _ = 3 * H * (Real.exp (-(1 / ε)) * (x / ε ^ 4)) := by ring
      _ ≤ 3 * H * (x / ε ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hneg (div_nonneg hx0 (pow_nonneg hε.le 4))
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)
  have htail0 : 0 ≤ (ε ^ 8)⁻¹ * H * L ^ (-(1 / 3 : ℝ)) := by positivity
  change _ ≤ 120 * (ε + (ε ^ 8)⁻¹ * H * L ^ (-(1 / 3 : ℝ)))
  change (Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
    (ε * L) ^ (-(1 / 3 : ℝ))) / ε ^ 4 * (1 + K / t) ^ 2 ≤ _
  nlinarith
section
theorem exists_signedFamilyDensity_replacement_target (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ (ω : ArithmeticFunction ℝ), ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let label := geometricSieveLabel D ε
                let b := fun p => geometricLower D ε (ε ^ 9) (label p)
                let c := fun p => b p ^ (1 + ε ^ 9)
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let δ := signedFamilyDensity upper P D ε label (primeDensity ω) -
                  smallWeightDensity upper P D ε (primeDensity ω) *
                    roughSignedDensity upper b c D (P \ B) (primeDensity ω)
                0 ≤ (if upper then 1 else -1) * δ ∧
                  |δ| ≤ V * C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                    (Real.log D) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hbound⟩ := (exists_signedFamilyDensity_replacement_normalized (hh := hh))
  refine ⟨240 * C, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨D₀, hD₀, hbound⟩ := hbound ε hε hεsmall
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hD2 : 2 ≤ D := hD₀.trans hD
  have h := hbound D hD P hP hcut ω hω hg K hK hdim upper
  dsimp only at h ⊢
  refine ⟨h.2.1, h.2.2.trans ?_⟩
  have hs := roughEuler_replacement_scalar hε (by linarith : ε ≤ 1)
    (Real.log_pos (by linarith : 1 < D)) hK h.1
  have hV : 0 < ∏ p ∈ P, (1 - ω p / (p : ℝ)) :=
    Finset.prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * (∏ p ∈ P, (1 - ω p / (p : ℝ))) * C by positivity)
  convert hm using 1 <;> ring
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCollisionAnalytic -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset SmallRosser
open scoped Classical
namespace CollisionAnalytic
theorem sum_le_inverseProduct_sub_one (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ S, g p) ≤ (∏ p ∈ S, (1 - g p)⁻¹) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hgp := hg p (mem_insert_self _ _)
      have hgS : ∀ q ∈ S, 0 ≤ g q ∧ g q < 1 :=
        fun q hq => hg q (mem_insert_of_mem hq)
      have hi := ih hgS
      have hsum : 0 ≤ ∑ q ∈ S, g q := sum_nonneg (fun q hq => (hgS q hq).1)
      have hfactor : 1 + g p ≤ (1 - g p)⁻¹ := by
        rw [inv_eq_one_div]
        apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
        nlinarith [sq_nonneg (g p)]
      rw [sum_insert hp, prod_insert hp]
      have hm := mul_le_mul_of_nonneg_left (show 1 + ∑ q ∈ S, g q ≤
          ∏ q ∈ S, (1 - g q)⁻¹ by linarith)
        (inv_nonneg.mpr (sub_nonneg.mpr hgp.2.le))
      have hn := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ 1 + ∑ q ∈ S, g q by positivity)
      nlinarith [mul_nonneg hgp.1 hsum]
theorem interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ} {K w z : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) (hw : 2 ≤ w) (hwz : w < z)
    (hS : S ⊆ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) :
    (∑ p ∈ S, g p) ≤ Real.log z / Real.log w * (1 + K / Real.log w) - 1 := by
  have hs := sum_le_inverseProduct_sub_one S g
    (fun p hp => hg p (mem_filter.mp (hS hp)).1)
  apply hs.trans
  apply sub_le_sub_right
  apply le_trans _ (hdim w z hw hwz)
  apply Finset.prod_le_prod_of_subset_of_one_le hS
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hS hp)).1).2.le)
  · intro p hp _
    exact (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])
theorem rough_parameters {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hεsmall : ε < 1 / 8) (hlarge : 1 ≤ ε ^ 2 * Real.log D) :
    2 ≤ D ^ (ε ^ 2) ∧ D ^ (ε ^ 2) < D ∧
      0 < Real.log D ∧ Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D := by
  have hD0 : 0 < D := by linarith
  have hlog : Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D :=
    Real.log_rpow hD0 _
  have hu : Real.exp 1 ≤ D ^ (ε ^ 2) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hD0 _)).mp
    simpa only [Real.log_exp, hlog] using hlarge
  refine ⟨(by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hu,
    ?_, Real.log_pos (by linarith), hlog⟩
  calc
    D ^ (ε ^ 2) < D ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by nlinarith)
    _ = D := Real.rpow_one _
theorem rough_prime_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (D ε : ℝ) {p : ℕ} (hp : p ∈ P \ geometricSmallPrimes P D ε) :
    D ^ (ε ^ 2) ≤ (p : ℝ) := by
  by_contra h
  exact (mem_sdiff.mp hp).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1, lt_of_not_ge h⟩)
theorem sameBox_partner_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε K : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K)
    {p : ℕ} (hp : p ∈ P \ geometricSmallPrimes P D ε) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun q => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε q)
    (∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g q) ≤
      ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D) := by
  dsimp only
  have hpar := rough_parameters hD hε hεsmall hlarge
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_sdiff.mp hp).1).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) < p := by linarith
  have hθ : 0 < ε ^ 9 := pow_pos hε 9
  have hθ1 : ε ^ 9 ≤ 1 := by
    simpa using pow_le_pow_left₀ hε.le (by linarith : ε ≤ 1) 9
  have hwidth : (p : ℝ) < (p : ℝ) ^ (1 + ε ^ 9) := by
    conv_lhs => rw [← Real.rpow_one (p : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  have hsum := interval_sum_le P
    ((P \ geometricSmallPrimes P D ε).filter (fun q => p < q ∧
      geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) =
        geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε q)))
    hg hdim hp2 hwidth (by
      intro q hq
      obtain ⟨hqR, hpq, heq⟩ := mem_filter.mp hq
      have hbp := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
        (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
      have hqu := geometricPrimeBox_upper P (by linarith) _ q
        (geometricSieveLabel_mem P hP (by linarith) hε q hqR)
      rw [← heq] at hqu
      refine mem_filter.mpr ⟨(mem_sdiff.mp hqR).1, hP q (mem_sdiff.mp hqR).1,
        ?_, hqu.trans_le ?_⟩
      · exact_mod_cast hpq.le
      · exact Real.rpow_le_rpow
          ((by norm_num : (0 : ℝ) ≤ 1).trans
            (geometricLower_one_le (by linarith) hθ.le _))
          hbp (by positivity))
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hloglow : ε ^ 2 * Real.log D ≤ Real.log (p : ℝ) := by
    rw [← hpar.2.2.2]
    exact Real.log_le_log (by positivity)
      (rough_prime_lower P hP D ε hp)
  have ht0 : 0 < ε ^ 2 * Real.log D := by positivity
  have hdiv : K / Real.log (p : ℝ) ≤ K / (ε ^ 2 * Real.log D) :=
    div_le_div_of_nonneg_left hK ht0 hloglow
  rw [Real.log_rpow hp0, mul_div_cancel_right₀ _ (ne_of_gt hlogp)] at hsum
  have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1 + ε ^ 9)
  have hn := mul_le_mul_of_nonneg_right (show 1 + ε ^ 9 ≤ 2 by linarith)
    (div_nonneg hK ht0.le)
  apply hsum.trans
  calc
    (1 + ε ^ 9) * (1 + K / Real.log (p : ℝ)) - 1 =
        ε ^ 9 + (1 + ε ^ 9) * (K / Real.log (p : ℝ)) := by ring
    _ ≤ ε ^ 9 + 2 * (K / (ε ^ 2 * Real.log D)) := add_le_add le_rfl (hm.trans hn)
    _ = _ := by ring
theorem roughCollisionPairMass_le_dimensionOne (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughCollisionPairMass b R g ≤
      (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) := by
  dsimp only
  have hpar := rough_parameters hD hε hεsmall hlarge
  have hsum := interval_sum_le P (P \ geometricSmallPrimes P D ε)
    hg hdim hpar.1 hpar.2.1 (by
      intro p hp
      refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
        rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D])
  rw [hpar.2.2.2] at hsum
  have htotal : (∑ p ∈ P \ geometricSmallPrimes P D ε, g p) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
    have hid : Real.log D / (ε ^ 2 * Real.log D) *
        (1 + K / (ε ^ 2 * Real.log D)) =
          (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      field_simp [ne_of_gt hpar.2.2.1]
    rw [hid] at hsum
    linarith
  calc
    _ ≤ ∑ p ∈ P \ geometricSmallPrimes P D ε,
        g p * (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) := by
      unfold roughCollisionPairMass
      apply sum_le_sum
      intro p hp
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sameBox_partner_sum_le P hP hD hε hεsmall hlarge hK hg hdim hp)
        (hg p (mem_sdiff.mp hp).1).1
    _ = (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
        ∑ p ∈ P \ geometricSmallPrimes P D ε, g p := by rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal (by positivity)
end CollisionAnalytic
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalytic -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset SmallRosser
open scoped Classical
namespace BoundaryAnalytic
theorem log_interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ}
    {K t l r δ : ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) (hK : 0 ≤ K)
    (ht : 1 ≤ t) (hl : t ≤ l) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hwidth : r - l ≤ δ * t)
    (hS : ∀ p ∈ S, p ∈ P ∧ p.Prime ∧ l ≤ Real.log p ∧ Real.log p < r) :
    (∑ p ∈ S, g p) ≤ δ + 2 * K / t := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le ht0 hl
  by_cases hlr : l < r
  · have htwo : (2 : ℝ) ≤ Real.exp l := by
      calc
        2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp l := Real.exp_le_exp.mpr (ht.trans hl)
    have hs := CollisionAnalytic.interval_sum_le P S hg hdim htwo
      (Real.exp_lt_exp.mpr hlr) (by
        intro p hp
        obtain ⟨hpP, hprime, hpL, hpR⟩ := hS p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        refine mem_filter.mpr ⟨hpP, hprime, ?_, ?_⟩
        · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hpL
        · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hpR)
    simp only [Real.log_exp] at hs
    have hratio : r / l ≤ 1 + δ := by
      apply (div_le_iff₀ hl0).mpr
      have hm := mul_le_mul_of_nonneg_left hl hδ
      nlinarith
    have hquot : K / l ≤ K / t := div_le_div_of_nonneg_left hK ht0 hl
    have hprod := mul_le_mul hratio (show 1 + K / l ≤ 1 + K / t by linarith)
      (by positivity : 0 ≤ 1 + K / l) (by positivity : 0 ≤ 1 + δ)
    have htwo' := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith)
      (div_nonneg hK ht0.le)
    rw [mul_div_assoc]
    nlinarith
  · have hzero : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hs := hS p hp
      exact (not_lt_of_ge (le_of_not_gt hlr)) (hs.2.2.1.trans_lt hs.2.2.2)
    rw [hzero, sum_empty]
    positivity
def Window (D a x k : ℝ) (b : ℕ → ℝ) (p : ℕ) : Prop :=
  Real.log D / a ≤ x + k * Real.log (b p) ∧
    x + k * Real.log (b p) < Real.log D
theorem window_sum_le (P R : Finset ℕ) {D ε K x k : ℝ} {b : ℕ → ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hx : 0 ≤ x) (hk : 1 ≤ k)
    (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
      (p : ℝ) < b p ^ (1 + ε ^ 9))
    (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∑ p ∈ R.filter (Window D (1 + ε ^ 9) x k b), g p) ≤
      3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) := by
  let a := 1 + ε ^ 9
  let t := ε ^ 2 * Real.log D
  let l := max t ((Real.log D / a - x) / k)
  let r := a * (Real.log D - x) / k
  have hpar := CollisionAnalytic.rough_parameters hD hε hεsmall hlarge
  have he9 : 0 < ε ^ 9 := pow_pos hε _
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : 1 ≤ a := by dsimp [a]; linarith
  have hk0 : 0 < k := by linarith
  have he7 : ε ^ 7 ≤ 1 / 8 := by
    calc
      ε ^ 7 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by omega)
      _ ≤ 1 / 8 := by simpa using hεsmall.le
  have hdelta : 0 ≤ 3 * ε ^ 7 := by positivity
  have hadiff : a - 1 / a ≤ 3 * ε ^ 9 := by
    have hh : 1 - 2 * ε ^ 9 ≤ 1 / a := by
      apply (le_div_iff₀ ha0).mpr
      dsimp [a]
      nlinarith [sq_nonneg (ε ^ 9)]
    dsimp [a] at *
    linarith
  have hwidth : r - l ≤ (3 * ε ^ 7) * t := by
    have hlow : Real.log D / a - x ≤ k * l := by
      have hh := le_max_right t ((Real.log D / a - x) / k)
      exact (div_le_iff₀ hk0).mp hh |>.trans_eq (mul_comm _ _)
    have hreq : k * r = a * (Real.log D - x) := by
      dsimp [r]
      field_simp
    have hd : k * (r - l) ≤ (a - 1 / a) * Real.log D := by
      have hdiv : Real.log D / a = (1 / a) * Real.log D := by ring
      rw [hdiv] at hlow
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hx]
    have hm := mul_le_mul_of_nonneg_right hadiff hpar.2.2.1.le
    have hid : (3 * ε ^ 7) * t = 3 * ε ^ 9 * Real.log D := by dsimp [t]; ring
    rw [hid]
    by_cases hrl : 0 ≤ r - l
    · nlinarith [mul_nonneg (sub_nonneg.mpr hk) hrl]
    · exact (le_of_not_ge hrl).trans
        (mul_nonneg (by positivity) hpar.2.2.1.le)
  apply log_interval_sum_le P _ hg hdim hK hlarge (le_max_left _ _)
    hdelta (by linarith) hwidth
  intro p hp
  obtain ⟨hpR, hpw⟩ := mem_filter.mp hp
  obtain ⟨hb1, hbp, hpb⟩ := hb p hpR
  have hb0 : 0 < b p := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p (hR hpR)).pos
  have hlogbp := Real.log_le_log hb0 hbp
  have hlogpb := Real.log_lt_log hp0 hpb
  rw [Real.log_rpow hb0] at hlogpb
  refine ⟨hR hpR, hP p (hR hpR), max_le ?_ ?_, ?_⟩
  · rw [← hpar.2.2.2]
    exact Real.log_le_log (by positivity) (hrough p hpR)
  · apply (div_le_iff₀ hk0).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogbp hk0.le
    dsimp [Window] at hpw
    dsimp [a]
    nlinarith [hpw.1]
  · apply (lt_div_iff₀ hk0).mpr
    dsimp [Window] at hpw
    have hmul := mul_lt_mul_of_pos_left hpw.2 ha0
    have hmul' := mul_lt_mul_of_pos_left hlogpb hk0
    dsimp [a] at *
    nlinarith
end BoundaryAnalytic
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalyticMass -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset SmallRosser
open scoped Classical
namespace BoundaryAnalytic
theorem product_crossing_window {D a : ℝ} {b : ℕ → ℝ}
    {A : Finset ℕ} {p n : ℕ} (hD : 0 < D) (ha : 0 < a)
    (hb : ∀ q ∈ A, 0 < b q) (hp : p ∈ A)
    (hlo : (∏ q ∈ A, b q) * b p ^ n < D)
    (hhi : D ≤ (∏ q ∈ A, b q ^ a) * (b p ^ a) ^ n) :
    Window D a (∑ q ∈ A.erase p, Real.log (b q)) (n + 1) b p := by
  have hbp := hb p hp
  have hprod : 0 < ∏ q ∈ A, b q := prod_pos hb
  have hprod' : 0 < ∏ q ∈ A, b q ^ a :=
    prod_pos (fun q hq => Real.rpow_pos_of_pos (hb q hq) _)
  have hl := Real.log_lt_log (mul_pos hprod (pow_pos hbp _)) hlo
  have hh := Real.log_le_log hD hhi
  rw [Real.log_mul (ne_of_gt hprod) (ne_of_gt (pow_pos hbp _)),
    Real.log_prod (fun q hq => ne_of_gt (hb q hq)), Real.log_pow] at hl
  rw [Real.log_mul (ne_of_gt hprod')
      (ne_of_gt (pow_pos (Real.rpow_pos_of_pos hbp a) _)),
    Real.log_prod (fun q hq => ne_of_gt (Real.rpow_pos_of_pos (hb q hq) a)),
    Real.log_pow, Real.log_rpow hbp] at hh
  have heq : (∑ q ∈ A, Real.log (b q ^ a)) =
      a * ∑ q ∈ A, Real.log (b q) := by
    rw [mul_sum]
    exact sum_congr rfl (fun q hq => Real.log_rpow (hb q hq) _)
  rw [heq] at hh
  have hs := sum_erase_add A (fun q => Real.log (b q)) hp
  unfold Window
  constructor
  · apply (div_le_iff₀ ha).mpr
    nlinarith
  · nlinarith
theorem crossing_witness {upper : Bool} {D a : ℝ} {b : ℕ → ℝ}
    {s : Finset ℕ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ s, 0 < b p)
    (hc : RoughBoundaryCrossing upper b (fun p => b p ^ a) D s) :
    ∃ k ∈ ({1, 3} : Finset ℕ), ∃ A ⊆ s, ∃ p ∈ A,
      Window D a (∑ q ∈ A.erase p, Real.log (b q)) k b p := by
  obtain ⟨_, hcross⟩ := (roughBoundaryCrossing_iff _ _ _ _ _).mp hc
  rcases hcross with hfull | ⟨p, hp, _, hlo, hhi⟩
  · have hs : s.Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      simp only [he, prod_empty] at hfull
      linarith
    obtain ⟨p, hp⟩ := hs
    refine ⟨1, by simp, s, subset_rfl, p, hp, ?_⟩
    simpa using product_crossing_window (n := 0) (by linarith) ha hb hp
      (by simpa using hfull.1) (by simpa using hfull.2)
  · refine ⟨3, by simp, s.filter (fun q => p ≤ q), filter_subset _ _, p,
      mem_filter.mpr ⟨hp, le_rfl⟩, ?_⟩
    convert product_crossing_window (n := 2) (by linarith) ha
      (fun q hq => hb q (mem_filter.mp hq).1) (mem_filter.mpr ⟨hp, le_rfl⟩) hlo hhi
      using 1
    norm_num
abbrev Index := ℕ × Finset ℕ × Finset ℕ × ℕ
def reconstruct (i : Index) : Finset ℕ :=
  insert i.2.2.2 (i.2.1 ∪ i.2.2.1)
def indices (R : Finset ℕ) : Finset Index :=
  ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R))
def Valid (D a : ℝ) (b : ℕ → ℝ) (i : Index) : Prop :=
  Disjoint i.2.1 i.2.2.1 ∧ i.2.2.2 ∉ i.2.1 ∪ i.2.2.1 ∧
    Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2
theorem boundary_subset_image (R : Finset ℕ) {upper : Bool} {D a : ℝ}
    {b : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ R, 0 < b p) :
    roughBoundarySets upper b (fun p => b p ^ a) D R ⊆
      ((indices R).filter (Valid D a b)).image reconstruct := by
  intro s hs
  obtain ⟨hsR, hc⟩ := mem_filter.mp hs
  have hsR' := mem_powerset.mp hsR
  obtain ⟨k, hk, A, hAs, p, hp, hw⟩ :=
    crossing_witness hD ha (fun p hp => hb p (hsR' hp)) hc
  let S := A.erase p
  let T := s \ A
  have hSR : S ⊆ R := (erase_subset _ _).trans (hAs.trans hsR')
  have hTR : T ⊆ R := sdiff_subset.trans hsR'
  have hdis : Disjoint S T := by
    apply disjoint_left.mpr
    intro q hqS hqT
    exact (mem_sdiff.mp hqT).2 (mem_of_mem_erase hqS)
  have hpnot : p ∉ S ∪ T := by simp [S, T, hp]
  have hrecon : reconstruct (k, S, T, p) = s := by
    unfold reconstruct
    change insert p (A.erase p ∪ (s \ A)) = s
    rw [← insert_union, insert_erase hp, union_sdiff_of_subset hAs]
  apply mem_image.mpr
  refine ⟨(k, S, T, p), mem_filter.mpr ⟨?_, hdis, hpnot, hw⟩, hrecon⟩
  exact mem_product.mpr ⟨hk, mem_product.mpr ⟨mem_powerset.mpr hSR,
    mem_product.mpr ⟨mem_powerset.mpr hTR, hsR' (hAs hp)⟩⟩⟩
theorem reconstruct_subset {R : Finset ℕ} {i : Index} (hi : i ∈ indices R) :
    reconstruct i ⊆ R := by
  obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
      i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
    simpa only [indices, mem_product, mem_powerset] using hi
  exact insert_subset hp (union_subset hS hT)
theorem mass_le_window_sums (upper : Bool) (R : Finset ℕ) {D a : ℝ}
    {b g : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
    (hb : ∀ p ∈ R, 0 < b p) (hg : ∀ p ∈ R, 0 ≤ g p) :
    roughBoundaryMass upper b (fun p => b p ^ a) D R g ≤
      ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
          ∑ p ∈ R.filter (Window D a (∑ q ∈ S, Real.log (b q)) k b), g p := by
  let I := (indices R).filter (Valid D a b)
  let w := fun i : Index => g i.2.2.2 * (∏ q ∈ i.2.1, g q) *
    ∏ q ∈ i.2.2.1, g q
  have hnon : ∀ s ∈ I.image reconstruct, 0 ≤ ∏ p ∈ s, g p := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact prod_nonneg (fun p hp => hg p (reconstruct_subset (mem_filter.mp hi).1 hp))
  calc
    _ ≤ ∑ s ∈ I.image reconstruct, ∏ p ∈ s, g p :=
      sum_le_sum_of_subset_of_nonneg (boundary_subset_image R hD ha hb)
        (fun s hs _ => hnon s hs)
    _ ≤ ∑ i ∈ I, ∏ p ∈ reconstruct i, g p :=
      sum_image_le_of_nonneg hnon
    _ = ∑ i ∈ I, w i := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hdis, hp, _⟩ := (mem_filter.mp hi).2
      dsimp [w, reconstruct]
      rw [prod_insert hp, prod_union hdis]
      ring
    _ ≤ ∑ i ∈ indices R,
        if Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2
        then w i else 0 := by
      rw [show I = (indices R).filter (Valid D a b) from rfl, sum_filter]
      apply sum_le_sum
      intro i hi
      have hw : 0 ≤ w i := by
        obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
            i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
          simpa only [indices, mem_product, mem_powerset] using hi
        exact mul_nonneg (mul_nonneg (hg _ hp)
          (prod_nonneg (fun p hp => hg p (hS hp))))
          (prod_nonneg (fun p hp => hg p (hT hp)))
      by_cases hv : Valid D a b i
      · simp only [hv, hv.2.2, if_true, le_refl]
      · simp only [hv, if_false]
        split_ifs <;> linarith
    _ = _ := by
      simp only [indices, sum_product]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro p _
      dsimp [w]
      split_ifs <;> ring
theorem mass_le_dimensionOne (upper : Bool) (P R : Finset ℕ)
    {D ε K : ℝ} {b : ℕ → ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
      (p : ℝ) < b p ^ (1 + ε ^ 9))
    (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
  let B := 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)
  have hprod : ∀ S ∈ R.powerset, 0 ≤ ∏ p ∈ S, g p :=
    fun S hS => prod_nonneg (fun p hp => (hg p (hR (mem_powerset.mp hS hp))).1)
  calc
    _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
          ∑ p ∈ R.filter (Window D (1 + ε ^ 9)
            (∑ q ∈ S, Real.log (b q)) k b), g p :=
      mass_le_window_sums upper R (by linarith) (by positivity)
        (fun p hp => lt_of_lt_of_le zero_lt_one (hb p hp).1)
        (fun p hp => (hg p (hR hp)).1)
    _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
        (∏ q ∈ S, g q) * (∏ q ∈ T, g q) * B := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro T hT
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hprod S hS) (hprod T hT))
      apply window_sum_le P R hD hε hεsmall hlarge hK hR hP
        (sum_nonneg (fun p hp => Real.log_nonneg (hb p (mem_powerset.mp hS hp)).1))
        ?_ hb hrough hg hdim
      have hk' : k = 1 ∨ k = 3 := by simpa only [mem_insert, mem_singleton] using hk
      rcases hk' with rfl | rfl <;> norm_num
    _ = _ := by
      simp only [← sum_mul, ← mul_sum]
      rw [← prod_one_add]
      norm_num
      dsimp [B]
      ring
theorem roughBoundaryMass_le_dimensionOne (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
  dsimp only
  apply mass_le_dimensionOne upper P _ hD hε hεsmall hlarge hK
    sdiff_subset hP ?_ (fun p hp => CollisionAnalytic.rough_prime_lower P hP D ε hp)
    hg hdim
  intro p hp
  refine ⟨geometricLower_one_le (by linarith) (by positivity) _, ?_, ?_⟩
  · exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
      (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
  · exact geometricPrimeBox_upper P (by linarith) _ p
      (geometricSieveLabel_mem P hP (by linarith) hε p hp)
end BoundaryAnalytic
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFBoundaryAnalyticTarget -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset SmallRosser
open scoped Classical
namespace BoundaryAnalytic
theorem boundary_scalar {ε L K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L) (hK : 0 ≤ K) (ht : 1 ≤ ε ^ 2 * L) :
    2 * ((1 + K / (ε ^ 2 * L)) / ε ^ 2) ^ 3 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * L)) ≤
      10 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ))) := by
  let t := ε ^ 2 * L
  let x := t ^ (-(1 / 3 : ℝ))
  let H := Real.exp (6 * K + 2)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hi0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hi1 : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht
  have hix : t⁻¹ ≤ x := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hi2 : t⁻¹ ^ 2 ≤ x := by nlinarith
  have hi3 : t⁻¹ ^ 3 ≤ x := by
    have hh : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
    have hm := mul_le_mul_of_nonneg_right hh hi0
    nlinarith
  have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he3 : (1 + K) ^ 3 ≤ Real.exp (3 * K) := by
    calc
      _ ≤ Real.exp K ^ 3 := pow_le_pow_left₀ (by linarith) he 3
      _ = _ := by
        rw [show 3 * K = K + K + K by ring, Real.exp_add, Real.exp_add]
        ring
  have hf : (1 + K / t) ^ 3 ≤ 1 + Real.exp (3 * K) * x := by
    have h1 := mul_le_mul_of_nonneg_left hix (show 0 ≤ 3 * K by positivity)
    have h2 := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ 3 * K ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hi3 (pow_nonneg hK 3)
    have h4 := mul_le_mul_of_nonneg_right he3 hx0
    rw [div_eq_mul_inv]
    nlinarith
  have hf' : (1 + K / t) ^ 3 ≤ Real.exp (3 * K) := by
    apply le_trans _ he3
    apply pow_le_pow_left₀ (by positivity)
    have hm := mul_le_mul_of_nonneg_left hi1 hK
    rw [div_eq_mul_inv]
    linarith
  have htail : K / t * (1 + K / t) ^ 3 ≤ Real.exp (4 * K) * x := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hix hK) hf'
      (by positivity : 0 ≤ (1 + K / t) ^ 3) (mul_nonneg hK hx0)
    have hKexp : K ≤ Real.exp K := by linarith
    have hm := mul_le_mul_of_nonneg_right hKexp
      (mul_nonneg (Real.exp_pos (3 * K)).le hx0)
    have hid : Real.exp (4 * K) = Real.exp K * Real.exp (3 * K) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hid, div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hmul
    nlinarith
  have h3H : Real.exp (3 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have h4H : Real.exp (4 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  have hε6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε1
  have hεinv : ε ≤ (ε ^ 6)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (pow_pos hε 6)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hε6 hε.le]
  have hbudget : x / ε ^ 6 ≤ (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
    have he6 : ε ^ 6 ≤ ε ^ 2 := by
      have hh : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
        show ε ^ 6 = ε ^ 2 * ε ^ 4 by ring]
    have hx : x ≤ (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right he6 hL.le) (by norm_num)
    have hid : (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) =
        (ε ^ 2)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_natCast_mul hε.le]
      norm_num
    apply (div_le_iff₀ (pow_pos hε 6)).mpr
    rw [hid] at hx
    calc
      _ ≤ _ := hx
      _ = _ := by field_simp
  have hmain : 2 * ((1 + K / t) / ε ^ 2) ^ 3 *
      (3 * ε ^ 7 + 2 * K / t) ≤ 6 * ε + 10 * H * (x / ε ^ 6) := by
    have hfirst := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6 * ε by positivity)
    have hsecond := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hfirstH := mul_le_mul_of_nonneg_right h3H hx0
    have hsecondH := mul_le_mul_of_nonneg_right h4H hx0
    have hfirstH' := mul_le_mul_of_nonneg_left hfirstH (show 0 ≤ 6 * ε by positivity)
    have hsecondH' := mul_le_mul_of_nonneg_left hsecondH
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hpay := mul_le_mul_of_nonneg_right hεinv (mul_nonneg hH0 hx0)
    have hid : 2 * ((1 + K / t) / ε ^ 2) ^ 3 * (3 * ε ^ 7 + 2 * K / t) =
        6 * ε * (1 + K / t) ^ 3 +
          (4 / ε ^ 6) * (K / t * (1 + K / t) ^ 3) := by
      field_simp
      ring
    rw [hid]
    simp only [div_eq_mul_inv] at *
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 10 * H by positivity)
  dsimp [t, H] at hmain hp
  nlinarith
theorem roughPlusProduct_le_dimensionOne (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
  have hpar := CollisionAnalytic.rough_parameters hD hε hεsmall hlarge
  have hsub : P \ geometricSmallPrimes P D ε ⊆
      P.filter (fun p : ℕ => p.Prime ∧ D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
    intro p hp
    refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
      CollisionAnalytic.rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D]
  have hinv : (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)⁻¹) ≤
      (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
    have hdim' := hdim (D ^ (ε ^ 2)) D hpar.1 hpar.2.1
    rw [hpar.2.2.2] at hdim'
    have hprod : (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)⁻¹) ≤
        ∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧
          D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D), (1 - g p)⁻¹ := by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hsub hp)).1).2.le)
      · intro p hp _
        apply (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
        linarith [(hg p (mem_filter.mp hp).1).1]
    have hid : Real.log D / (ε ^ 2 * Real.log D) *
        (1 + K / (ε ^ 2 * Real.log D)) =
          (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      field_simp [ne_of_gt hpar.2.2.1]
    rw [hid] at hdim'
    exact hprod.trans hdim'
  apply le_trans _ hinv
  apply prod_le_prod
  · intro p hp
    linarith [(hg p (mem_sdiff.mp hp).1).1]
  · intro p hp
    have hgp := hg p (mem_sdiff.mp hp).1
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
    nlinarith [sq_nonneg (g p)]
theorem roughPlusProduct_square_le_normalized (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p)) ^ 2 ≤
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) *
        ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 3 := by
  have h1 := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
  have h2 := roughPlusProduct_le_dimensionOne P hP hD hε hεsmall hlarge hcut hg hdim
  have hm := mul_le_mul h1 h2
    (prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1]))
    (mul_nonneg
      (prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le))
      (sq_nonneg _))
  nlinarith
theorem roughBoundaryMass_le_target (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
      10 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  have hmass := roughBoundaryMass_le_dimensionOne upper P hP hD hε hεsmall hlarge hK hg hdim
  have hnorm := roughPlusProduct_square_le_normalized P hP hD hε hεsmall hlarge
    hcut hg hdim
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hscalar := boundary_scalar hε (by linarith) hlog hK hlarge
  have hV : 0 ≤ ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 2 by norm_num))
    (show 0 ≤ 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) by positivity)
  have hs := mul_le_mul_of_nonneg_left hscalar hV
  dsimp only at hmass
  nlinarith
end BoundaryAnalytic
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFRoughDensityTarget -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset SmallRosser
open scoped Classical
theorem roughCollisionPairContribution_le_target (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g ≤
      10 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  dsimp only
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  let A := (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2
  let d := ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)
  let V := ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hV : 0 ≤ V :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
  have hpair := CollisionAnalytic.roughCollisionPairMass_le_dimensionOne
    P hP hD hε hεsmall hlarge hK hcut hg hdim
  have hE := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
  have hprod0 : 0 ≤ ∏ p ∈ P \ geometricSmallPrimes P D ε, (1 + g p) :=
    prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1])
  have hp := mul_le_mul hpair hE hprod0 (mul_nonneg hd hA)
  have heps : ε ^ 9 ≤ ε ^ 7 :=
    pow_le_pow_of_le_one hε.le (by linarith) (by omega)
  have hdle : d ≤ 2 * (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
    dsimp [d]
    have hk0 : 0 ≤ 2 * K / (ε ^ 2 * Real.log D) := by positivity
    nlinarith [pow_nonneg hε.le 7]
  have hm := mul_le_mul_of_nonneg_left hdle (mul_nonneg hV (pow_nonneg hA 3))
  have hs := mul_le_mul_of_nonneg_left
    (BoundaryAnalytic.boundary_scalar hε (by linarith) hlog hK hlarge) hV
  dsimp only at hpair
  change _ ≤ 10 * V * _
  change _ ≤ V * _ at hs
  change _ ≤ V * A ^ 2 at hE
  change _ ≤ (d * A) * (V * A ^ 2) at hp
  change V * A ^ 3 * d ≤ _ at hm
  dsimp [A] at hm
  dsimp [A, d, V] at hp ⊢
  dsimp [V] at hs hm
  nlinarith
theorem roughSignedDensity_abs_sub_le_target (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    let R := P \ geometricSmallPrimes P D ε
    let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
    let c := fun p => b p ^ (1 + ε ^ 9)
    |roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g| ≤
      20 * (∏ p ∈ R, (1 - g p)) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
  have hp := roughCollisionPairContribution_le_target P hP hD hε hεsmall
    hlarge hK hcut hg hdim
  have hb := BoundaryAnalytic.roughBoundaryMass_le_target upper P hP hD hε hεsmall
    hlarge hK hcut hg hdim
  obtain ⟨h0, h1⟩ := roughSignedDensity_canonical_pair_bound upper P hP (D := D)
    (by linarith) hε g (fun p hp => (hg p (mem_sdiff.mp hp).1).1)
  dsimp only at hp hb h0 h1 ⊢
  cases upper <;> simp only [Bool.false_eq_true, if_false, if_true,
    one_mul, neg_one_mul] at *
  · rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [abs_of_nonneg h0]
    nlinarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open ArithmeticFunction Finset SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
theorem roughOrdinaryDensity_lower (D : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    roughOrdinaryDensity false D B g = lowerSetDensity D g B := by
  simp only [roughOrdinaryDensity, ordinaryRoughSet, Bool.false_eq_true,
    if_false, lowerSetDensity]
theorem roughOrdinaryDensity_upper (D : ℝ) (B : Finset ℕ) (g : ℕ → ℝ) :
    roughOrdinaryDensity true D B g = upperSetDensity D g B := by
  simp only [roughOrdinaryDensity, ordinaryRoughSet, if_true, upperSetDensity]
theorem exp_sqrt_max_two_le_target {K : ℝ} (hK : 0 ≤ K) :
    Real.exp (Real.sqrt (max K 2)) ≤ Real.exp (6 * K + 2) := by
  apply Real.exp_le_exp.mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  apply max_le <;> nlinarith [sq_nonneg K]
theorem dimensionOneProductBound_subset {P B : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
    (hBP : B ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hdim : DimensionOneProductBound P g K) :
    DimensionOneProductBound B g K := by
  intro w z hw hwz
  apply le_trans _ (hdim w z hw hwz)
  apply prod_le_prod_of_subset_of_one_le (Finset.filter_subset_filter _ hBP)
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (hBP (mem_filter.mp hp).1)).2.le)
  · intro p hp _
    have hgp := hg p (mem_filter.mp hp).1
    apply (one_le_inv₀ (sub_pos.mpr hgp.2)).mpr
    linarith [hgp.1]
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
end
section
open Filter Finset Real
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators Classical Interval Topology
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
namespace H1RosserDelayTransfer
noncomputable section
set_option maxHeartbeats 1800000 in
theorem rough_of_estimate (h : Estimate) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Finset ℕ) (_hB : ∀ p ∈ B, p.Prime)
        (g : ArithmeticFunction ℝ) (_hgm : g.IsMultiplicative),
        (∀ p ∈ B, 0 ≤ g p ∧ g p < 1) →
        ∀ D z K : ℝ, 1 < D → 1 < z → z ≤ D →
          (∀ p ∈ B, (p : ℝ) < z) →
          0 ≤ K → DimensionOneProductBound B g K →
          2 ≤ Real.log D / Real.log z →
          (roundedSieveCoordinate D z) ^ 13 ≤ Real.log (⌈D⌉₊ : ℝ) →
          Real.exp 1 ≤ Real.log (⌈D⌉₊ : ℝ) →
          let V := ∏ p ∈ B, (1 - g p)
          let E := C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))
          V * (jr1965f (Real.log D / Real.log z) - E) ≤
              roughOrdinaryDensity false D B g ∧
          roughOrdinaryDensity true D B g ≤
              V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨C,hC,hactual⟩ := transfer h
  refine ⟨C,hC,?_⟩
  intro B hB g hgm hg D z K hD hz hzD hcut hK hdim hs hbudget hlog
  let S := densityBoundingSieve B hB g hgm hg
  let s := roundedSieveCoordinate D z
  let V := ∏ p ∈ B, (1 - g p)
  let E := C * exp (6 * K + 2) * (log D) ^ (-(1 / 3 : ℝ))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hlogs : log D ≤ log (⌈D⌉₊:ℝ) := Real.log_le_log (by linarith) (Nat.le_ceil D)
  have hss : log D / log z ≤ s :=
    div_le_div_of_nonneg_right hlogs (Real.log_pos hz).le
  have hs2 : 2 ≤ s := hs.trans hss
  have hlocal : dim S (max K 2) :=
    densityBoundingSieve_localProduct B hB g hgm hg (hK.trans (le_max_left _ _))
      (dimensionOneProductBound_mono hdim (le_max_left _ _))
  have hcost (b : Bool) : terminalCost C (max K 2) D s b ≤
      (if b then jr1965F s-1 else 1-jr1965f s) + E := by
    have hdec : exp (-s) ≤ 1 := by
      simpa using exp_le_exp.mpr (show -s ≤ 0 by linarith)
    have hpow : (log (⌈D⌉₊:ℝ)) ^ (-(1 / 3 : ℝ)) ≤ (log D) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.log_pos hD) hlogs (by norm_num)
    have hpos : 0 ≤ (log (⌈D⌉₊:ℝ)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_nonneg ((Real.log_pos hD).le.trans hlogs) _
    unfold terminalCost
    refine (min_le_left _ _).trans (add_le_add le_rfl ?_)
    calc
      _ ≤ C*1*(exp (sqrt (max K 2))*(log (⌈D⌉₊:ℝ))^(-(1/3:ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hC.le)
          (mul_nonneg (exp_pos _).le hpos)
      _ = C*exp (sqrt (max K 2))*(log (⌈D⌉₊:ℝ))^(-(1/3:ℝ)) := by ring
      _ ≤ E := mul_le_mul (mul_le_mul_of_nonneg_left (exp_sqrt_max_two_le_target hK) hC.le)
        hpow hpos (mul_nonneg hC.le (exp_pos _).le)
  have ht (b : Bool) :
      |(if b then upperSetDensity D g B else lowerSetDensity D g B)-V| ≤
        V*((if b then jr1965F s-1 else 1-jr1965f s)+E) := by
    have hc := hactual B hB g hgm hg (max K 2) (le_max_right _ _) hlocal
      D z hD hz hzD hcut hs2 hbudget hlog b
    exact hc.trans (mul_le_mul_of_nonneg_left (hcost _) hV)
  have hlo : -(V*(1-jr1965f s+E)) ≤ lowerSetDensity D g B-V :=
    (abs_le.mp (ht false)).1
  have hup : upperSetDensity D g B-V ≤ V*(jr1965F s-1+E) :=
    (abs_le.mp (ht true)).2
  have hm₃ := monotoneOn_jr1965f
    (show 0 < log D / log z by linarith) (show 0 < s by linarith) hss
  have hm₄ := antitoneOn_jr1965F
    (show 0 < log D / log z by linarith) (show 0 < s by linarith) hss
  change V * (jr1965f (log D / log z) - E) ≤ roughOrdinaryDensity false D B g ∧
    roughOrdinaryDensity true D B g ≤ V * (jr1965F (log D / log z) + E)
  rw [roughOrdinaryDensity_lower, roughOrdinaryDensity_upper]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_left hm₃ hV]
  · linarith only [hup, mul_le_mul_of_nonneg_left hm₄ hV]
end
end H1RosserDelayTransfer
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open ArithmeticFunction Finset SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
section
theorem exists_roughOrdinaryDensity_ff_of_powerBudget (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : Finset ℕ) (_hB : ∀ p ∈ B, p.Prime)
        (g : ArithmeticFunction ℝ) (_hgm : g.IsMultiplicative),
        (∀ p ∈ B, 0 ≤ g p ∧ g p < 1) →
        ∀ D z K : ℝ, 1 < D → 1 < z → z ≤ D →
          (∀ p ∈ B, (p : ℝ) < z) →
          0 ≤ K → DimensionOneProductBound B g K →
          2 ≤ Real.log D / Real.log z →
          (roundedSieveCoordinate D z) ^ 13 ≤ Real.log (⌈D⌉₊ : ℝ) →
          Real.exp 1 ≤ Real.log (⌈D⌉₊ : ℝ) →
          let V := ∏ p ∈ B, (1 - g p)
          let E := C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))
          V * (jr1965f (Real.log D / Real.log z) - E) ≤
              roughOrdinaryDensity false D B g ∧
          roughOrdinaryDensity true D B g ≤
              V * (jr1965F (Real.log D / Real.log z) + E) :=
  H1RosserDelayTransfer.rough_of_estimate hh.rosser
end
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCoarseDensityTarget -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
open ArithmeticFunction Finset SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
theorem coarseCoordinate_sqrt_bounds {D z : ℝ} (hD : 2 ≤ D)
    (hz : 2 ≤ z) (hzD : z ≤ Real.sqrt D) :
    z ≤ D ∧ 2 ≤ Real.log D / Real.log z := by
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (by linarith)
  have hsqrt0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hsq : z ^ 2 ≤ D := by nlinarith
  have hlog : Real.log (z ^ 2) ≤ Real.log D :=
    Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  refine ⟨by nlinarith, ?_⟩
  exact (le_div_iff₀ (Real.log_pos (by linarith : 1 < z))).mpr hlog
theorem coarse_rounded_power_budget {D ε z : ℝ} (hD : 2 ≤ D)
    (hε : 0 < ε) (hz : 1 < z) (huz : D ^ (ε ^ 2) ≤ z)
    (hlarge : (2 / ε ^ 2) ^ 13 ≤ Real.log D) :
    (roundedSieveCoordinate D z) ^ 13 ≤ Real.log (⌈D⌉₊ : ℝ) := by
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hlog2 : Real.log 2 ≤ Real.log D := Real.log_le_log (by norm_num) hD
  have hceil :
      Real.log D ≤ Real.log (⌈D⌉₊ : ℝ) ∧
        Real.log (⌈D⌉₊ : ℝ) ≤ 2 * Real.log D := by
    simpa only [Real.rpow_one, one_mul] using
      log_ceil_rpow_bounds (ε := 1) hD (by simpa only [one_mul] using hlog2)
  have hlogu : ε ^ 2 * Real.log D ≤ Real.log z := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hD0 _) huz
    simpa only [Real.log_rpow hD0] using h
  have hs0 : 0 ≤ roundedSieveCoordinate D z :=
    (roundedSieveCoordinate_pos (by linarith) hz).le
  have hs : roundedSieveCoordinate D z ≤ 2 / ε ^ 2 := by
    apply (div_le_iff₀ hlogz).mpr
    have hm := mul_le_mul_of_nonneg_left hlogu (show 0 ≤ 2 / ε ^ 2 by positivity)
    have hid : 2 / ε ^ 2 * (ε ^ 2 * Real.log D) = 2 * Real.log D := by
      field_simp
    rw [hid] at hm
    exact hceil.2.trans hm
  exact (pow_le_pow_left₀ hs0 hs 13).trans (hlarge.trans hceil.1)
theorem roughOrdinaryDensity_empty (upper : Bool) {D : ℝ} (hD : 1 < D)
    (g : ℕ → ℝ) :
    roughOrdinaryDensity upper D ∅ g = 1 := by
  cases upper <;>
    simp [roughOrdinaryDensity, ordinaryRoughSet, setWeight, upperSetWeight,
      LowerAdmissibleSet, UpperAdmissibleSet, hD]
section
theorem exists_roughOrdinaryDensity_ff_target (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
          ∀ (g : ArithmeticFunction ℝ), g.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt D →
              (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P g K →
                let R := P \ geometricSmallPrimes P D ε
                let V := ∏ p ∈ R, (1 - g p)
                let E := C * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  (Real.log D) ^ (-(1 / 3 : ℝ))
                V * (jr1965f (Real.log D / Real.log z) - E) ≤
                    roughOrdinaryDensity false D R g ∧
                roughOrdinaryDensity true D R g ≤
                    V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨C, hC, hbound⟩ := (exists_roughOrdinaryDensity_ff_of_powerBudget (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hεsmall
  let M := max ((2 / ε ^ 2) ^ 13) (Real.exp 1)
  refine ⟨max 2 (Real.exp M), le_max_left _ _, ?_⟩
  intro D hD P hP g hgm hg z hz hzD hcut K hK hdim
  have hD2 : 2 ≤ D := (le_max_left _ _).trans hD
  have hD1 : 1 < D := by linarith
  have hz1 : 1 < z := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hlarge : M ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos M) ((le_max_right _ _).trans hD)
    simpa only [Real.log_exp] using h
  have hceil : Real.log D ≤ Real.log (⌈D⌉₊ : ℝ) :=
    Real.log_le_log (by linarith) (Nat.le_ceil D)
  obtain ⟨hzD', hs2⟩ := coarseCoordinate_sqrt_bounds hD2 hz hzD
  let R := P \ geometricSmallPrimes P D ε
  let V := ∏ p ∈ R, (1 - g p)
  let E := C * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
    (Real.log D) ^ (-(1 / 3 : ℝ))
  have hR : R ⊆ P := sdiff_subset
  have hgR : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1 := fun p hp => hg p (hR hp)
  have hV0 : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hgR p hp).2.le)
  have hE0 : 0 ≤ E := by
    dsimp [E]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hlogD.le _)
  change V * (jr1965f (Real.log D / Real.log z) - E) ≤
      roughOrdinaryDensity false D R g ∧
    roughOrdinaryDensity true D R g ≤ V * (jr1965F (Real.log D / Real.log z) + E)
  by_cases huz : D ^ (ε ^ 2) ≤ z
  · have hbudget := coarse_rounded_power_budget hD2 hε hz1 huz
      ((le_max_left _ _).trans hlarge)
    have hlog : Real.exp 1 ≤ Real.log (⌈D⌉₊ : ℝ) :=
      ((le_max_right _ _).trans hlarge).trans hceil
    have h := hbound R (fun p hp => hP p (hR hp)) g hgm hgR D z K
      hD1 hz1 hzD' hcut hK (dimensionOneProductBound_subset hR hg hdim)
      hs2 hbudget hlog
    have heps : 1 ≤ (ε ^ 8)⁻¹ :=
      (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le (by linarith))
    have hE :
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ)) ≤ E := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hlogD.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left heps hC.le
    have hVE := mul_le_mul_of_nonneg_left hE hV0
    dsimp only at h
    change V * (jr1965f (Real.log D / Real.log z) -
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))) ≤
          roughOrdinaryDensity false D R g ∧
      roughOrdinaryDensity true D R g ≤ V * (jr1965F (Real.log D / Real.log z) +
        C * Real.exp (6 * K + 2) * (Real.log D) ^ (-(1 / 3 : ℝ))) at h
    constructor <;> nlinarith [h.1, h.2]
  · have hRempty : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hpP := hR hp
      have hpsmall : p ∈ geometricSmallPrimes P D ε :=
        mem_filter.mpr ⟨hpP, hP p hpP, (hcut p hp).trans (lt_of_not_ge huz)⟩
      exact (mem_sdiff.mp hp).2 hpsmall
    have hV : V = 1 := by simp only [V, hRempty, prod_empty]
    rw [hRempty, hV, roughOrdinaryDensity_empty false hD1,
      roughOrdinaryDensity_empty true hD1, one_mul, one_mul]
    constructor
    · linarith [(jr1965f_le_one (hh := hh)) (show 1 ≤ Real.log D / Real.log z by linarith)]
    · linarith [(one_le_jr1965F (hh := hh)) (show 1 ≤ Real.log D / Real.log z by linarith)]
end
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoarseDensity
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFFamilyDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
theorem roughSignedDensity_abs_le_euler (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
    |roughSignedDensity upper b c D R g| ≤ ∏ p ∈ R, (1 + g p) := by
  rw [roughSignedDensity, prod_one_add]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  have hp : 0 ≤ ∏ p ∈ s, g p := prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
  have hc : |normalizedSignedSet upper b c D s| ≤ 1 := by
    cases upper <;> simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
      Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> norm_num
  rw [abs_mul, abs_of_nonneg hp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hp
private theorem euler_partition (P : Finset ℕ) (D ε : ℝ) (g : ℕ → ℝ) :
    (∏ p ∈ geometricSmallPrimes P D ε, (1 - g p)) *
      (∏ p ∈ P \ geometricSmallPrimes P D ε, (1 - g p)) =
        ∏ p ∈ P, (1 - g p) := by
  have hB : geometricSmallPrimes P D ε ⊆ P := filter_subset _ _
  rw [mul_comm, ← prod_union sdiff_disjoint,
    sdiff_union_of_subset hB]
section
theorem exists_signedFamilyDensity_coarse_comparison_target (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ upper : Bool,
                let B := geometricSmallPrimes P D ε
                let g := primeDensity ω
                |signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g -
                    (∏ p ∈ B, (1 - g p)) * roughOrdinaryDensity upper D (P \ B) g| ≤
                  (∏ p ∈ P, (1 - g p)) * C *
                    (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                      Real.log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨Cr, hCr, hr⟩ := (exists_signedFamilyDensity_replacement_target (hh := hh))
  obtain ⟨Cs, hCs, hs⟩ := (exists_smallWeight_source_fundamental_density (hh := hh))
  refine ⟨Cr + 120 * Cs + 20, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨Dr, hDr, hr⟩ := hr ε hε hεsmall
  obtain ⟨Ds, hDs, hs⟩ := hs ε hε hεsmall
  refine ⟨max (max Dr Ds) (Real.exp (1 / ε ^ 2)),
    hDr.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro D hD P hP hcut ω hω hg K hK hdim upper
  have hDbase : max Dr Ds ≤ D := (le_max_left _ _).trans hD
  have hDrD : Dr ≤ D := (le_max_left _ _).trans hDbase
  have hDsD : Ds ≤ D := (le_max_right _ _).trans hDbase
  have hD2 : 2 ≤ D := hDr.trans hDrD
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hlarge : 1 ≤ ε ^ 2 * Real.log D := by
    have hh := Real.log_le_log (Real.exp_pos (1 / ε ^ 2))
      ((le_max_right _ _).trans hD)
    rw [Real.log_exp] at hh
    exact (div_le_iff₀ (sq_pos_of_pos hε)).mp hh |>.trans_eq (mul_comm _ _)
  let B := geometricSmallPrimes P D ε
  let R := P \ B
  let g := primeDensity ω
  let b := fun p => geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  let VB := ∏ p ∈ B, (1 - g p)
  let VR := ∏ p ∈ R, (1 - g p)
  let V := ∏ p ∈ P, (1 - g p)
  let E := Real.exp (-(1 / ε)) + Real.exp (Real.sqrt K - 1 / ε) *
    (ε * Real.log D) ^ (-(1 / 3 : ℝ))
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  let A := (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2
  let rho := roughSignedDensity upper b c D R g
  let ordinary := roughOrdinaryDensity upper D R g
  let small := smallWeightDensity upper P D ε g
  let density := signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g
  have hg' : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 := hg
  have hVB : 0 ≤ VB := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg' p (mem_filter.mp hp).1).2.le)
  have hVR : 0 ≤ VR := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg' p (mem_sdiff.mp hp).1).2.le)
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg' p hp).2.le)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpartition : VB * VR = V := euler_partition P D ε g
  have hrepl : |density - small * rho| ≤ V * Cr * T := by
    exact (hr D hDrD P hP hcut ω hω hg K hK hdim upper).2
  have hsmall : |small - VB| ≤ VB * (Cs * E) := by
    have hh := hs D hDsD P ω hω
      (fun p hp => hg p (mem_filter.mp hp).1) K hK hdim
    cases upper
    · simpa only [small, smallWeightDensity, Bool.false_eq_true, if_false,
        VB, B, g, primeDensity_apply, E] using hh.1
    · simpa only [small, smallWeightDensity, if_true,
        VB, B, g, primeDensity_apply, E] using hh.2
  have hrho : |rho| ≤ ∏ p ∈ R, (1 + g p) :=
    roughSignedDensity_abs_le_euler upper b c D R g
      (fun p hp => (hg' p (mem_sdiff.mp hp).1).1)
  have heuler : (∏ p ∈ R, (1 + g p)) ≤ VR * A ^ 2 :=
    roughEulerProduct_le_normalized P hP hD2 hε hεsmall hlarge hcut hg' hdim
  have hscalar : E / ε ^ 4 * (1 + K / (ε ^ 2 * Real.log D)) ^ 2 ≤ 120 * T :=
    roughEuler_replacement_scalar hε (by linarith) hlog hK hlarge
  have hsmallrho : |(small - VB) * rho| ≤ V * (120 * Cs) * T := by
    rw [abs_mul]
    calc
      _ ≤ (VB * (Cs * E)) * (∏ p ∈ R, (1 + g p)) :=
        mul_le_mul hsmall hrho (abs_nonneg _) (by positivity)
      _ ≤ (VB * (Cs * E)) * (VR * A ^ 2) :=
        mul_le_mul_of_nonneg_left heuler (by positivity)
      _ = V * Cs * (E / ε ^ 4 * (1 + K / (ε ^ 2 * Real.log D)) ^ 2) := by
        rw [← hpartition]
        dsimp [A]
        ring
      _ ≤ V * Cs * (120 * T) :=
        mul_le_mul_of_nonneg_left hscalar (mul_nonneg hV hCs.le)
      _ = _ := by ring
  have hrough : |rho - ordinary| ≤ 20 * VR * T :=
    roughSignedDensity_abs_sub_le_target upper P hP hD2 hε hεsmall hlarge hK hcut hg' hdim
  have hroughV : |VB * (rho - ordinary)| ≤ V * 20 * T := by
    rw [abs_mul, abs_of_nonneg hVB]
    calc
      _ ≤ VB * (20 * VR * T) := mul_le_mul_of_nonneg_left hrough hVB
      _ = _ := by rw [← hpartition]; ring
  change |density - VB * ordinary| ≤ V * (Cr + 120 * Cs + 20) * T
  have hid : density - VB * ordinary =
      (density - small * rho) + (small - VB) * rho + VB * (rho - ordinary) := by ring
  rw [hid]
  calc
    _ ≤ |density - small * rho| + |(small - VB) * rho| +
        |VB * (rho - ordinary)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ V * Cr * T + V * (120 * Cs) * T + V * 20 * T :=
      add_le_add (add_le_add hrepl hsmallrho) hroughV
    _ = _ := by ring
end
section
theorem exists_signedFamilyDensity_ff (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt D →
              (∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log D ^ (-(1 / 3 : ℝ)))
                V * (jr1965f (Real.log D / Real.log z) - E) ≤
                    signedFamilyDensity false P D ε (geometricSieveLabel D ε) (primeDensity ω) ∧
                  signedFamilyDensity true P D ε (geometricSieveLabel D ε) (primeDensity ω) ≤
                    V * (jr1965F (Real.log D / Real.log z) + E) := by
  obtain ⟨Ca, hCa, ha⟩ := (exists_signedFamilyDensity_coarse_comparison_target (hh := hh))
  obtain ⟨Cf, hCf, hf⟩ := (CoarseDensity.exists_roughOrdinaryDensity_ff_target (hh := hh))
  refine ⟨Ca + Cf, by positivity, ?_⟩
  intro ε hε hεsmall
  obtain ⟨Da, hDa, ha⟩ := ha ε hε hεsmall
  obtain ⟨Df, hDf, hf⟩ := hf ε hε hεsmall
  refine ⟨max Da Df, hDa.trans (le_max_left _ _), ?_⟩
  intro D hD P hP ω hω hg z hz hzD hcut K hK hdim
  have hDaD := (le_max_left _ _).trans hD
  have hDfD := (le_max_right _ _).trans hD
  have hrough : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D :=
    fun p hp => (hcut p hp).trans_le hzD
  let g := primeDensity ω
  let B := geometricSmallPrimes P D ε
  let VB := ∏ p ∈ B, (1 - g p)
  let VR := ∏ p ∈ P \ B, (1 - g p)
  let V := ∏ p ∈ P, (1 - g p)
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  let tail := (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  have hVB : 0 ≤ VB := prod_nonneg (fun p hp =>
    sub_nonneg.mpr (hg p (mem_filter.mp hp).1).2.le)
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have hpart : VB * VR = V := euler_partition P D ε g
  have hlow := (abs_le.mp (ha D hDaD P hP hrough ω hω hg K hK hdim false)).1
  have hupp := (abs_le.mp (ha D hDaD P hP hrough ω hω hg K hK hdim true)).2
  have hff := hf D hDfD P hP g (primeDensity_isMultiplicative hω) hg z hz hzD hcut K hK hdim
  have hl := mul_le_mul_of_nonneg_left hff.1 hVB
  have hu := mul_le_mul_of_nonneg_left hff.2 hVB
  dsimp only at hl hu hlow hupp ⊢
  change -(V * Ca * T) ≤
    signedFamilyDensity false P D ε (geometricSieveLabel D ε) g -
      VB * roughOrdinaryDensity false D (P \ B) g at hlow
  change signedFamilyDensity true P D ε (geometricSieveLabel D ε) g -
      VB * roughOrdinaryDensity true D (P \ B) g ≤ V * Ca * T at hupp
  have hidl : VB * (VR * (jr1965f (Real.log D / Real.log z) - Cf * tail)) =
      V * (jr1965f (Real.log D / Real.log z) - Cf * tail) := by rw [← mul_assoc, hpart]
  have hidu : VB * (VR * (jr1965F (Real.log D / Real.log z) + Cf * tail)) =
      V * (jr1965F (Real.log D / Real.log z) + Cf * tail) := by rw [← mul_assoc, hpart]
  change VB * (VR * (jr1965f (Real.log D / Real.log z) - _)) ≤
      VB * roughOrdinaryDensity false D (P \ B) g at hl
  change VB * roughOrdinaryDensity true D (P \ B) g ≤
      VB * (VR * (jr1965F (Real.log D / Real.log z) + _)) at hu
  have htailEq : Cf * (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
      Real.log D ^ (-(1 / 3 : ℝ)) = Cf * tail := by dsimp [tail]; ring
  rw [htailEq, hidl] at hl
  rw [htailEq, hidu] at hu
  have htail : tail ≤ T := by dsimp [tail, T]; linarith
  have hpay := mul_le_mul_of_nonneg_left htail (mul_nonneg hV hCf.le)
  change V * (jr1965f (Real.log D / Real.log z) - (Ca + Cf) * T) ≤ _ ∧
    _ ≤ V * (jr1965F (Real.log D / Real.log z) + (Ca + Cf) * T)
  constructor <;> nlinarith
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFTagCardinality -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
namespace TagCardinality
def words (J : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | R + 1 => insert [] (((range J) ×ˢ words J R).image fun p => p.1 :: p.2)
theorem mem_words {J R : ℕ} {t : List ℕ}
    (hlen : t.length ≤ R) (hlabel : ∀ j ∈ t, j < J) : t ∈ words J R := by
  induction R generalizing t with
  | zero =>
      have ht : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simp [ht, words]
  | succ R ih =>
      cases t with
      | nil => simp [words]
      | cons j t =>
          apply mem_insert_of_mem
          apply mem_image.mpr
          refine ⟨(j, t), mem_product.mpr ⟨mem_range.mpr (hlabel j (by simp)), ?_⟩, rfl⟩
          exact ih (by simpa using hlen) (fun k hk => hlabel k (by simp [hk]))
theorem card_words_le (J R : ℕ) : (words J R).card ≤ (J + 1) ^ R := by
  induction R with
  | zero => simp [words]
  | succ R ih =>
      calc
        (words J (R + 1)).card ≤
            (((range J) ×ˢ words J R).image fun p => p.1 :: p.2).card + 1 :=
          card_insert_le _ _
        _ ≤ ((range J) ×ˢ words J R).card + 1 :=
          Nat.add_le_add_right (card_image_le) 1
        _ = J * (words J R).card + 1 := by rw [card_product, card_range]
        _ ≤ J * (J + 1) ^ R + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left J ih) 1
        _ ≤ (J + 1) ^ (R + 1) := by
          have hone : 1 ≤ (J + 1) ^ R := Nat.one_le_pow R (J + 1) (by omega)
          rw [pow_succ]
          nlinarith
theorem accepted_prod_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    (t.map (geometricLower D ε (ε ^ 9))).prod < D := by
  rcases h with ⟨hadm, htest⟩
  split_ifs at htest with hloose
  · exact htest
  · refine lt_of_le_of_lt (List.prod_map_le_prod_map₀ _ _
        (fun j hj => (by norm_num : (0 : ℝ) ≤ 1).trans (hadm.one_le j hj))
        (fun j _ => geometricLower_monotone hD (pow_nonneg hε 9)
          (Nat.le_succ j))) htest.2.1
theorem accepted_length_le {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    t.length ≤ ⌊(ε⁻¹) ^ 2⌋₊ := by
  have hlo : ∀ j ∈ t, D ^ (ε ^ 2) ≤ geometricLower D ε (ε ^ 9) j := by
    intro j _
    simpa [geometricLower] using
      geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le 9) (Nat.zero_le j)
  have hp := List.prod_map_le_prod_map₀ (fun _ : ℕ => D ^ (ε ^ 2))
    (geometricLower D ε (ε ^ 9))
    (fun _ _ => Real.rpow_nonneg (by linarith) _) hlo
  have hpow : D ^ (ε ^ 2 * (t.length : ℝ)) < D ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul (by linarith : 0 ≤ D), Real.rpow_natCast]
    simpa using hp.trans_lt (accepted_prod_lt hD.le hε.le h)
  have hlen : ε ^ 2 * (t.length : ℝ) < 1 :=
    (Real.rpow_lt_rpow_left_iff hD).mp hpow
  apply (Nat.le_floor_iff (sq_nonneg ε⁻¹)).mpr
  have heq : ε ^ 2 * (ε⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_pos_of_pos hε]
theorem accepted_label_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t)
    {j : ℕ} (hj : j ∈ t) :
    j < ⌊(ε⁻¹) ^ 11⌋₊ + 1 := by
  obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp hj
  have hhead := h.1.head_sq_lt (by omega)
  have hle := h.1.decreasing 0 i (by omega) hi (Nat.zero_le i)
  have hjone := h.1.one_le j hj
  have hheadone := h.1.one_le t[0] (List.getElem_mem (by omega))
  have hjlt : geometricLower D ε (ε ^ 9) j < D := by
    rw [hij] at hle
    nlinarith
  have hexp : ε ^ 2 * (1 + ε ^ 9) ^ j < 1 := by
    apply (Real.rpow_lt_rpow_left_iff hD).mp
    simpa [geometricLower] using hjlt
  have hbern := one_add_mul_le_pow (a := ε ^ 9)
    (by linarith [pow_pos hε 9] : -2 ≤ ε ^ 9) j
  have hmul : (j : ℝ) * ε ^ 11 < 1 := by
    have hm := mul_le_mul_of_nonneg_left hbern (sq_nonneg ε)
    nlinarith [sq_nonneg ε, show ε ^ 2 * ε ^ 9 = ε ^ 11 by ring]
  have heq : ε ^ 11 * (ε⁻¹) ^ 11 = 1 := by field_simp
  have hjbound : (j : ℝ) ≤ (ε⁻¹) ^ 11 := by
    nlinarith [pow_pos hε 11]
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hjbound)
end TagCardinality
theorem signedTags_card_le_uniform (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) :
    (signedTags upper P D ε label).card ≤
      (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
  calc
    (signedTags upper P D ε label).card ≤
        (TagCardinality.words (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊).card := by
      apply card_le_card
      intro t ht
      have h := (mem_filter.mp ht).2
      exact TagCardinality.mem_words (TagCardinality.accepted_length_le hD hε h)
        (fun _ hj => TagCardinality.accepted_label_lt hD hε h hj)
    _ ≤ (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        TagCardinality.card_words_le (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFTagCardinalityExp -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace TagCardinality
theorem log_le_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhalf := Real.log_le_sub_one_of_pos (by positivity : 0 < t / 2)
  rw [Real.log_div (ne_of_gt ht) (by norm_num)] at hhalf
  linarith
theorem uniformBound_lt_exp {t : ℝ} (ht : 1 ≤ t) :
    (((⌊t ^ 11⌋₊ + 2) ^ ⌊t ^ 2⌋₊ : ℕ) : ℝ) < Real.exp (8 * t ^ 3) := by
  have htpos : 0 < t := by linarith
  have hone : 1 ≤ t ^ 11 := one_le_pow₀ ht
  have hbase : (⌊t ^ 11⌋₊ : ℝ) + 2 ≤ 3 * t ^ 11 := by
    have hf := Nat.floor_le (pow_nonneg htpos.le 11)
    linarith
  have hbasepos : 0 < (⌊t ^ 11⌋₊ : ℝ) + 2 := by positivity
  have hlogbase : Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤ 2 + 11 * (t / 2) := by
    have hm := Real.log_le_log hbasepos hbase
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt (pow_pos htpos 11)),
      Real.log_pow] at hm
    have hthree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hhalf := log_le_half htpos
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hlognonneg : 0 ≤ Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) := by
    apply Real.log_nonneg
    have hn : (0 : ℝ) ≤ ⌊t ^ 11⌋₊ := Nat.cast_nonneg _
    linarith
  have hR : (⌊t ^ 2⌋₊ : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hlog :
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) < 8 * t ^ 3 := by
    calc
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤
          t ^ 2 * (2 + 11 * (t / 2)) :=
        mul_le_mul hR hlogbase hlognonneg (sq_nonneg t)
      _ < t ^ 2 * (8 * t) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos htpos)
      _ = 8 * t ^ 3 := by ring
  apply (Real.log_lt_iff_lt_exp (by positivity)).mp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow] using hlog
end TagCardinality
theorem signedTags_card_lt_exp (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) := by
  have ht : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hεone
  exact lt_of_le_of_lt (by exact_mod_cast signedTags_card_le_uniform upper P label hD hε)
    (TagCardinality.uniformBound_lt_exp ht)
theorem signedTags_card_lt_exp_source (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) :=
  signedTags_card_lt_exp upper P label (by linarith) hε (by linarith)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSignedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceDivisibility (I : Finset ι) (a : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, if d ∣ a i then 1 else 0
noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0
noncomputable def sequenceRemainder (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) (d : ℕ) : ℝ :=
  sequenceDivisibility I a d - X * g d
noncomputable def signedFamilyRemainder (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
    signedFamilyTerm upper P D ε t d * sequenceRemainder I a X g d
theorem sum_gcd_divisors_eq_filtered {M : ℕ} (hM : M ≠ 0) (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (n.gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, if d ∣ n then f d else 0 := by
  have hg : n.gcd M ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_right n M
    rw [hz, zero_dvd_iff] at hd
    exact hM hd
  have hs : (n.gcd M).divisors = M.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hs, Finset.sum_filter]
theorem sequence_divisor_sum (I : Finset ι) (a : ι → ℕ) {M : ℕ}
    (hM : M ≠ 0) (f : ℕ → ℝ) :
    (∑ i ∈ I, ∑ d ∈ ((a i).gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, f d * sequenceDivisibility I a d := by
  simp only [sum_gcd_divisors_eq_filtered hM, sequenceDivisibility, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp
theorem signedFamily_main_remainder_identity (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) :
    X * signedFamilyDensity upper P D ε label g +
        signedFamilyRemainder upper P D ε label I a X g =
      ∑ d ∈ (P.prod id).divisors,
        signedFamilyAggregate upper P D ε label d * sequenceDivisibility I a d := by
  have hr :
      signedFamilyRemainder upper P D ε label I a X g =
        ∑ d ∈ (P.prod id).divisors,
          signedFamilyAggregate upper P D ε label d * sequenceRemainder I a X g d := by
    rw [signedFamilyRemainder, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [signedFamilyAggregate_apply, Finset.sum_mul]
  rw [hr, signedFamilyDensity, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold sequenceRemainder
  ring
theorem signedFamily_sequence_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) :
    let label := geometricSieveLabel D ε
    X * signedFamilyDensity false P D ε label g +
        signedFamilyRemainder false P D ε label I a X g ≤ sequenceSifted I a P ∧
      sequenceSifted I a P ≤ X * signedFamilyDensity true P D ε label g +
        signedFamilyRemainder true P D ε label I a X g := by
  dsimp only
  rw [signedFamily_main_remainder_identity, signedFamily_main_remainder_identity]
  have hM : P.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [← sequence_divisor_sum I a hM, ← sequence_divisor_sum I a hM]
  exact ⟨Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).1),
    Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).2)⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
open Finset
open scoped BigOperators
noncomputable def harmonicSum (T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹
def badModuli (T : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun n => ∃ p ∈ R, p ^ 2 ∣ n
theorem sum_multiples_le (T d : ℕ) (hd : 0 < d)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), f n ≤
      ∑ m ∈ Icc 1 T, f (d * m) := by
  have hsub : (Icc 1 T).filter (d ∣ ·) ⊆ (Icc 1 T).image (d * ·) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, m, rfl⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    apply mem_image.mpr
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      simp [this] at hn1
    · exact (Nat.le_mul_of_pos_left m hd).trans hnT
  calc
    _ ≤ ∑ n ∈ (Icc 1 T).image (d * ·), f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ = _ := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
theorem inv_totient_le_divisor_sum (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have h : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient :=
        sum_le_sum fun d hd =>
          Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφR : 0 < (n.totient : ℝ) := by exact_mod_cast hφ
  have hR : (n : ℝ) ≤ (n.divisors.card : ℝ) * n.totient := by exact_mod_cast h
  simp only [sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφR hnR]
  simpa using hR
theorem sum_inv_totient_le_harmonic_sq (T : ℕ) :
    ∑ n ∈ Icc 1 T, (n.totient : ℝ)⁻¹ ≤ harmonicSum T ^ 2 := by
  have hdiv (n : ℕ) (hn : n ∈ Icc 1 T) :
      n.divisors = (Icc 1 T).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hnT⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ :=
      sum_le_sum fun n hn => inv_totient_le_divisor_sum n (mem_Icc.mp hn).1
    _ = ∑ d ∈ Icc 1 T, ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n : ℝ)⁻¹ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn, sum_filter]
    _ ≤ ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 T, ((d * m : ℕ) : ℝ)⁻¹ :=
      sum_le_sum fun d hd => sum_multiples_le T d (mem_Icc.mp hd).1
        (fun n => (n : ℝ)⁻¹) (fun n => by positivity)
    _ = harmonicSum T ^ 2 := by
      simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
      rw [← sum_mul, ← pow_two]
      rfl
theorem sum_inv_totient_multiples_le (T d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n.totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * harmonicSum T ^ 2 := by
  calc
    _ ≤ ∑ m ∈ Icc 1 T, ((d * m).totient : ℝ)⁻¹ :=
      sum_multiples_le T d hd (fun n => (n.totient : ℝ)⁻¹)
        (fun n => by positivity)
    _ ≤ ∑ m ∈ Icc 1 T, (d.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hdφ : (0 : ℝ) < d.totient := by
        exact_mod_cast Nat.totient_pos.mpr hd
      have hmφ : (0 : ℝ) < m.totient := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hm).1
      have hmul : (d.totient : ℝ) * m.totient ≤ (d * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative d m
      simpa only [one_div, mul_inv] using
        one_div_le_one_div_of_le (mul_pos hdφ hmφ) hmul
    _ = (d.totient : ℝ)⁻¹ * ∑ m ∈ Icc 1 T, (m.totient : ℝ)⁻¹ :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_totient_le_harmonic_sq T)
      (by positivity)
theorem badModuli_mass_le_totient_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹) * harmonicSum T ^ 2 := by
  calc
    _ = ∑ n ∈ Icc 1 T, if ∃ p ∈ R, p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 :=
      sum_filter ..
    _ ≤ ∑ n ∈ Icc 1 T, ∑ p ∈ R, if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro n _
      split_ifs with hn
      · obtain ⟨p, hp, hpn⟩ := hn
        have hsingle := single_le_sum (s := R) (a := p)
            (f := fun p => if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0)
            (fun q _ => by split_ifs <;> positivity) hp
        rw [if_pos hpn] at hsingle
        exact hsingle
      · exact sum_nonneg fun p _ => by split_ifs <;> positivity
    _ = ∑ p ∈ R, ∑ n ∈ (Icc 1 T).filter (p ^ 2 ∣ ·), (n.totient : ℝ)⁻¹ := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹ * harmonicSum T ^ 2 :=
      sum_le_sum fun p hp => sum_inv_totient_multiples_le T (p ^ 2)
        (pow_pos (hR p hp).pos _)
    _ = _ := (sum_mul ..).symm
theorem inv_totient_prime_sq_le {p : ℕ} (hp : p.Prime) :
    ((p ^ 2).totient : ℝ)⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hφ : ((p ^ 2).totient : ℝ) = (p : ℝ) * (p - 1) := by
    rw [show p ^ 2 = p ^ (1 + 1) from rfl, Nat.totient_prime_pow_succ hp]
    simp only [pow_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hφpos : (0 : ℝ) < (p ^ 2).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφpos (by positivity)]
  rw [hφ]
  nlinarith
theorem badModuli_mass_le_prime_sq_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 := by
  refine (badModuli_mass_le_totient_tail T R hR).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun p hp => inv_totient_prime_sq_le (hR p hp)
theorem sum_inv_sq_le_of_lower_bound (R : Finset ℕ) (u : ℝ) (hu : 0 < u)
    (hR : ∀ p ∈ R, u ≤ p) :
    ∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / u := by
  have hc : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.mpr hu
  have hsub : R ⊆ Ioo (⌈u⌉₊ - 1) (R.sup id + 1) := by
    intro p hp
    have hlo : ⌈u⌉₊ ≤ p := Nat.ceil_le.mpr (hR p hp)
    have hhi : p ≤ R.sup id := le_sup (f := id) hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hcut : ((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hc
  calc
    _ ≤ ∑ p ∈ Ioo (⌈u⌉₊ - 1) (R.sup id + 1), ((p : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ 2 / (((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / (⌈u⌉₊ : ℝ) := by rw [hcut]
    _ ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) hu (Nat.le_ceil u)
theorem badModuli_mass_le_harmonic (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * harmonicSum T ^ 2 := by
  calc
    _ ≤ 2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 :=
      badModuli_mass_le_prime_sq_tail T R hprime
    _ ≤ 2 * (2 / u) * harmonicSum T ^ 2 := by
      gcongr
      exact sum_inv_sq_le_of_lower_bound R u hu hlower
    _ = _ := by ring
theorem harmonicSum_nonneg (T : ℕ) : 0 ≤ harmonicSum T :=
  sum_nonneg fun n _ => by positivity
theorem harmonicSum_le_one_add_log (T : ℕ) :
    harmonicSum T ≤ 1 + Real.log T := by
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T
theorem badModuli_mass_le_log (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * (1 + Real.log T) ^ 2 := by
  refine (badModuli_mass_le_harmonic T R u hu hprime hlower).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (harmonicSum_nonneg T) (harmonicSum_le_one_add_log T) 2
end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFUnmaskedSupport -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
theorem signedSmallWeight_squarefree (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r n : ℕ) (hn : signedSmallWeight upper P D ε r n ≠ 0) : Squarefree n := by
  unfold signedSmallWeight at hn
  split at hn
  · exact SmallRosser.upperSmallWeight_squarefree hn
  · exact SmallRosser.lowerSmallWeight_squarefree hn
theorem separated_mul_not_small_prime_sq {B C : Finset ℕ}
    {f g : ArithmeticFunction ℝ} (hBC : Disjoint B C)
    (hg : PrimeSupported C g) (hf : ∀ n, f n ≠ 0 → Squarefree n)
    {n p : ℕ} (hn : (f * g) n ≠ 0) (hp : p.Prime) (hpB : p ∈ B) :
    ¬ p ^ 2 ∣ n := by
  rw [mul_apply] at hn
  obtain ⟨d, hd, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hfg
  have hb0 : d.2 ≠ 0 := by
    rintro hz
    exact hgd (by simp [hz])
  have hpb : ¬ p ∣ d.2 := by
    intro hdiv
    exact Finset.disjoint_left.mp hBC hpB
      (hg d.2 hgd (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hb0⟩))
  have hcop : (p ^ 2).Coprime d.2 := (hp.coprime_pow_of_not_dvd hpb).symm
  intro hsq
  rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1] at hsq
  have hsmall := hcop.dvd_of_dvd_mul_right hsq
  exact (Nat.squarefree_iff_prime_squarefree.mp (hf d.1 hfd) p hp)
    (by simpa only [pow_two] using hsmall)
theorem signedFamilyTerm_not_small_prime_sq (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n p : ℕ} (hn : signedFamilyTerm upper P D ε t n ≠ 0)
    (hp : p.Prime) (hps : p ∈ geometricSmallPrimes P D ε) : ¬ p ^ 2 ∣ n := by
  have hc :
      (signedSmallWeight upper P D ε t.length *
        boxProduct t.toFinset (geometricPrimeBox P D ε (ε ^ 9)) t.count) n ≠ 0 := by
    intro hz
    exact hn (by simp only [signedFamilyTerm, smul_map, smul_eq_mul,
      geometricBoxTerm, hz, mul_zero])
  exact separated_mul_not_small_prime_sq
    (geometricSmallPrimes_disjoint P hD (pow_nonneg hε _) t.toFinset)
    (boxProduct_primeSupported _ _ _)
    (signedSmallWeight_squarefree upper P D ε t.length) hc hp hps
theorem signedFamilyTerm_squarefree_dvd_primorial (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (t : List ℕ) {n : ℕ}
    (hn : signedFamilyTerm upper P D ε t n ≠ 0) (hsf : Squarefree n) :
    n ∣ P.prod id := by
  have hsub := signedFamilyTerm_primeSupported upper P D ε t n hn
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsf] using
    Finset.prod_dvd_prod_of_subset n.primeFactors P id hsub
theorem signedFamilyTerm_exceptional_support (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n : ℕ} (hn : signedFamilyTerm upper P D ε t n ≠ 0)
    (hnot : ¬ n ∣ P.prod id) :
    ∃ p ∈ P \ geometricSmallPrimes P D ε, p.Prime ∧
      D ^ (ε ^ 2) ≤ (p : ℝ) ∧ p ^ 2 ∣ n := by
  have hnsf : ¬ Squarefree n :=
    fun hs => hnot (signedFamilyTerm_squarefree_dvd_primorial upper P D ε t hn hs)
  rw [Nat.squarefree_iff_prime_squarefree] at hnsf
  push Not at hnsf
  obtain ⟨p, hp, hsq⟩ := hnsf
  have hsq' : p ^ 2 ∣ n := by simpa only [pow_two] using hsq
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  have hpP := signedFamilyTerm_primeSupported upper P D ε t n hn
    (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hsq, hn0⟩)
  have hps : p ∉ geometricSmallPrimes P D ε := by
    intro hmem
    exact signedFamilyTerm_not_small_prime_sq upper P t hD hε hn hp hmem hsq'
  have hlo : D ^ (ε ^ 2) ≤ (p : ℝ) := by
    by_contra h
    exact hps (Finset.mem_filter.mpr ⟨hpP, hp, lt_of_not_ge h⟩)
  exact ⟨p, Finset.mem_sdiff.mpr ⟨hpP, hps⟩, hp, hlo, hsq'⟩
theorem signedFamilyTerm_exceptional_mass_le (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (t : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (ht : t ∈ signedTags upper P D ε label) (T : ℕ) :
    (∑ n ∈ (Icc 1 T).filter (fun n => ¬ n ∣ P.prod id),
      |signedFamilyTerm upper P D ε t n| * (n.totient : ℝ)⁻¹) ≤
        (4 / D ^ (ε ^ 2)) * (1 + Real.log T) ^ 2 := by
  let R := P \ geometricSmallPrimes P D ε
  let R' := R.filter Nat.Prime
  have hf := signedTags_common_wellFactorable upper P label hD hε hεsmall t ht
  have hsub : ∀ n ∈ (Icc 1 T).filter (fun n => ¬ n ∣ P.prod id),
      signedFamilyTerm upper P D ε t n ≠ 0 → n ∈ PrimeSquareMass.badModuli T R' := by
    intro n hn hfn
    obtain ⟨p, hp, hprime, _, hsq⟩ := signedFamilyTerm_exceptional_support upper P t
      (by linarith) hε.le hfn (mem_filter.mp hn).2
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
      p, mem_filter.mpr ⟨hp, hprime⟩, hsq⟩
  calc
    _ ≤ ∑ n ∈ PrimeSquareMass.badModuli T R', (n.totient : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg
        (s := ((Icc 1 T).filter (fun n => ¬ n ∣ P.prod id)).filter
          (fun n => signedFamilyTerm upper P D ε t n ≠ 0)) ?_ ?_
        |>.trans' ?_
      · intro n hn
        exact hsub n (mem_filter.mp hn).1 (mem_filter.mp hn).2
      · intro n _ _
        positivity
      · calc
          _ = ∑ n ∈ ((Icc 1 T).filter (fun n => ¬ n ∣ P.prod id)).filter
              (fun n => signedFamilyTerm upper P D ε t n ≠ 0),
              |signedFamilyTerm upper P D ε t n| * (n.totient : ℝ)⁻¹ := by
            simp only [sum_filter]
            apply sum_congr rfl
            intro n _
            split_ifs <;> simp_all
          _ ≤ _ := sum_le_sum fun n _ => by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (hf.2.1 n) (by positivity : 0 ≤ (n.totient : ℝ)⁻¹)
    _ ≤ _ := PrimeSquareMass.badModuli_mass_le_log T R' (D ^ (ε ^ 2))
      (Real.rpow_pos_of_pos (by linarith) _) (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => by
        have hp' := mem_filter.mp hp
        have hR := mem_sdiff.mp hp'.1
        by_contra h
        exact hR.2 (mem_filter.mpr ⟨hR.1, hp'.2, lt_of_not_ge h⟩))
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFUnmaskedRemainder -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def progressionDensity (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime a then (d.totient : ℝ)⁻¹ else 0, by simp⟩
theorem supported_sum_split_primorial {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hf : SupportedAt f Q) {M : ℕ} (hM : M ≠ 0) (r : ℕ → ℝ) :
    (∑ d ∈ Icc 1 ⌊Q⌋₊, f d * r d) =
      (∑ d ∈ M.divisors, f d * r d) +
        ∑ d ∈ (Icc 1 ⌊Q⌋₊).filter (fun d => ¬ d ∣ M), f d * r d := by
  have heq :
      (∑ d ∈ (Icc 1 ⌊Q⌋₊).filter (fun d => d ∣ M), f d * r d) =
        ∑ d ∈ M.divisors, f d * r d := by
    apply sum_subset
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hM⟩
    · intro d hd hnot
      have hzero : f d = 0 := by
        by_contra hn
        have hd0 : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
          (Nat.pos_of_ne_zero hM)
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hd0, (Nat.le_floor_iff hQ).mpr (hf d hn)⟩, Nat.dvd_of_mem_divisors hd⟩)
      simp [hzero]
  rw [← heq, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalParameters -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
noncomputable def externalInternalLevel (Q ε : ℝ) : ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹
theorem external_dilation_bounds {ε : ℝ} (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    1 < 1 + ε + ε ^ 9 ∧ 1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧
      1 + ε + ε ^ 9 < 3 / 2 := by
  have hp : ε ^ 9 ≤ ε := by
    have h8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    calc
      ε ^ 9 = ε ^ 8 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h8 hε.le
      _ = ε := one_mul _
  have hp0 : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  constructor
  · linarith
  constructor <;> linarith
theorem externalInternalLevel_pos {Q ε : ℝ} (hQ : 0 < Q) :
    0 < externalInternalLevel Q ε :=
  Real.rpow_pos_of_pos hQ _
theorem externalInternalLevel_level {Q ε : ℝ} (hQ : 0 ≤ Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    externalInternalLevel Q ε ^ (1 + ε + ε ^ 9) = Q := by
  have hc : 1 + ε + ε ^ 9 ≠ 0 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  rw [externalInternalLevel, ← Real.rpow_mul hQ, inv_mul_cancel₀ hc, Real.rpow_one]
theorem externalInternalLevel_log {Q ε : ℝ} (hQ : 0 < Q) :
    Real.log (externalInternalLevel Q ε) = Real.log Q / (1 + ε + ε ^ 9) := by
  rw [externalInternalLevel, Real.log_rpow hQ]
  ring
theorem externalInternalLevel_ge_threshold {D₀ Q ε : ℝ} (hD₀ : 0 ≤ D₀)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hQ : D₀ ^ (1 + ε + ε ^ 9) ≤ Q) :
    D₀ ≤ externalInternalLevel Q ε := by
  have hc : 0 < 1 + ε + ε ^ 9 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hD₀ _) hQ (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_mul hD₀, mul_inv_cancel₀ hc.ne', Real.rpow_one] at hp
  exact hp
theorem externalInternalLevel_coordinate {Q ε z : ℝ} (hQ : 0 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    Real.log Q / Real.log z =
      (1 + ε + ε ^ 9) * (Real.log (externalInternalLevel Q ε) / Real.log z) := by
  have hc : 1 + ε + ε ^ 9 ≠ 0 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  rw [externalInternalLevel_log hQ]
  field_simp
theorem sieve_coordinate_ge_two {Q z : ℝ} (hQ : 0 < Q)
    (hz : 2 ≤ z) (hzQ : z ≤ Real.sqrt Q) :
    2 ≤ Real.log Q / Real.log z := by
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hzsq : z ^ 2 ≤ Q := by nlinarith [Real.sq_sqrt hQ.le]
  have hlogs := Real.log_le_log (pow_pos (by linarith : 0 < z) 2) hzsq
  rw [Real.log_pow] at hlogs
  exact (le_div_iff₀ hzlog).mpr (by norm_num at hlogs ⊢; linarith)
theorem external_edge_coordinate {Q ε z : ℝ} (hQ : 1 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) (hz : 2 ≤ z)
    (hzQ : z ≤ Real.sqrt Q) (hedge : Real.sqrt (externalInternalLevel Q ε) < z) :
    2 ≤ Real.log Q / Real.log z ∧
      Real.log Q / Real.log z < 2 * (1 + ε + ε ^ 9) := by
  have hDpos := externalInternalLevel_pos (ε := ε) (by linarith : 0 < Q)
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog := Real.log_lt_log (Real.sqrt_pos.mpr hDpos) hedge
  rw [Real.log_sqrt hDpos.le, externalInternalLevel_log (by linarith : 0 < Q)] at hlog
  have hc : 0 < 1 + ε + ε ^ 9 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  refine ⟨sieve_coordinate_ge_two (by linarith) hz hzQ, ?_⟩
  apply (div_lt_iff₀ hzlog).mpr
  have hh := (div_lt_iff₀ hc).mp (show Real.log Q / (1 + ε + ε ^ 9) <
    2 * Real.log z by linarith)
  nlinarith
theorem externalInternalLevel_error {Q ε K : ℝ} (hQ : 1 < Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        Real.log (externalInternalLevel Q ε) ^ (-(1 / 3 : ℝ)) ≤
      2 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        Real.log Q ^ (-(1 / 3 : ℝ))) := by
  have hc1 : 1 ≤ 1 + ε + ε ^ 9 := (external_dilation_bounds hε hεsmall).1.le
  have hc0 : 0 ≤ 1 + ε + ε ^ 9 := by linarith
  have hc2 : 1 + ε + ε ^ 9 ≤ 2 := by
    linarith [(external_dilation_bounds hε hεsmall).2.2]
  have hcp : (1 + ε + ε ^ 9) ^ (1 / 3 : ℝ) ≤ 2 := by
    calc
      _ ≤ (1 + ε + ε ^ 9) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
      _ ≤ 2 := by simpa only [Real.rpow_one] using hc2
  have hlog : 0 ≤ Real.log Q := (Real.log_pos hQ).le
  have hpow : Real.log (externalInternalLevel Q ε) ^ (-(1 / 3 : ℝ)) ≤
      2 * Real.log Q ^ (-(1 / 3 : ℝ)) := by
    rw [externalInternalLevel_log (by linarith : 0 < Q), Real.div_rpow hlog hc0,
      Real.rpow_neg hc0, div_inv_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hcp
      (Real.rpow_nonneg hlog (-(1 / 3 : ℝ)))]
  have hh := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) by positivity)
  nlinarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalFamily -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def externalEdgePrimes (P : Finset ℕ) (D : ℝ) : Finset ℕ :=
  P.filter (fun p => (p : ℝ) < Real.sqrt D)
noncomputable def externalTags (upper : Bool) (P : Finset ℕ) (D ε z : ℝ) :
    Finset (List ℕ) :=
  if z ≤ Real.sqrt D then signedTags upper P D ε (geometricSieveLabel D ε)
  else if upper then
    signedTags true (externalEdgePrimes P D) D ε (geometricSieveLabel D ε)
  else {[]}
noncomputable def externalTerm (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  if z ≤ Real.sqrt D then signedFamilyTerm upper P D ε t
  else if upper then signedFamilyTerm true (externalEdgePrimes P D) D ε t else 0
noncomputable def externalDensity (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * g d
noncomputable def externalRemainder {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * sequenceRemainder I a X g d
theorem sequenceSifted_nonneg {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    (P : Finset ℕ) : 0 ≤ sequenceSifted I a P := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num
theorem sequenceSifted_antitone {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    {B P : Finset ℕ} (hBP : B ⊆ P) :
    sequenceSifted I a P ≤ sequenceSifted I a B := by
  apply sum_le_sum
  intro i _
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  by_cases h : (a i).Coprime (P.prod id)
  · simp only [if_pos h, if_pos (Nat.Coprime.of_dvd_right hdiv h), le_refl]
  · simp only [if_neg h]
    split_ifs <;> norm_num
theorem signedFamilyTerm_sum_subcarrier (upper : Bool) {B P : Finset ℕ}
    (hBP : B ⊆ P) (hP : ∀ p ∈ P, p.Prime) (D ε : ℝ) (t : List ℕ) (r : ℕ → ℝ) :
    (∑ d ∈ (P.prod id).divisors, signedFamilyTerm upper B D ε t d * r d) =
      ∑ d ∈ (B.prod id).divisors, signedFamilyTerm upper B D ε t d * r d := by
  have hP0 : P.prod id ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  have hB0 : B.prod id ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (hP p (hBP hp)).ne_zero)
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdiv, hP0⟩
  · intro d hd hnot
    have hz : signedFamilyTerm upper B D ε t d = 0 := by
      by_contra hn
      have hsf : Squarefree d := fun x hx =>
        primeProduct_squarefree P hP x (hx.trans (Nat.dvd_of_mem_divisors hd))
      exact hnot (Nat.mem_divisors.mpr
        ⟨signedFamilyTerm_squarefree_dvd_primorial upper B D ε t hn hsf, hB0⟩)
    simp only [hz, zero_mul]
theorem signedFamilyDensity_eq_member_sum (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) :
    signedFamilyDensity upper P D ε label g =
      ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
        signedFamilyTerm upper P D ε t d * g d := by
  rw [signedFamilyDensity, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [signedFamilyAggregate_apply, sum_mul]
theorem externalDensity_eq (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (g : ArithmeticFunction ℝ) :
    externalDensity upper P D ε z g =
      if z ≤ Real.sqrt D then
        signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g
      else if upper then signedFamilyDensity true (externalEdgePrimes P D) D ε
        (geometricSieveLabel D ε) g else 0 := by
  unfold externalDensity externalTags externalTerm
  split_ifs with hz hu
  · simp only [signedFamilyDensity_eq_member_sum]
  · rw [signedFamilyDensity_eq_member_sum]
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t g
  · simp
theorem externalRemainder_eq {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    externalRemainder upper P D ε z I a X g =
      if z ≤ Real.sqrt D then
        signedFamilyRemainder upper P D ε (geometricSieveLabel D ε) I a X g
      else if upper then signedFamilyRemainder true (externalEdgePrimes P D) D ε
        (geometricSieveLabel D ε) I a X g else 0 := by
  unfold externalRemainder externalTags externalTerm
  split_ifs with hz hu
  · rfl
  · unfold signedFamilyRemainder
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t _
  · simp
theorem zero_wellFactorable {Q : ℝ} (hQ : 1 ≤ Q) :
    WellFactorable (0 : ArithmeticFunction ℝ) Q := by
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simp [BoundedOne]
  · simp [SupportedAt]
  · intro A B _ _ _
    exact ⟨0, 0, by simp [BoundedOne], by simp [SupportedAt],
      by simp [BoundedOne], by simp [SupportedAt], by simp⟩
theorem externalTags_card_and_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (z : ℝ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((externalTags upper P D ε z).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) ∧
      ∀ t ∈ externalTags upper P D ε z,
        WellFactorable (externalTerm upper P D ε z t) (D ^ (1 + ε + ε ^ 9)) := by
  unfold externalTags externalTerm
  split_ifs with hz hu
  · exact ⟨signedTags_card_lt_exp_source upper P _ hD hε hεsmall,
      signedTags_common_wellFactorable upper P _ hD hε hεsmall⟩
  · exact ⟨signedTags_card_lt_exp_source true _ _ hD hε hεsmall,
      signedTags_common_wellFactorable true _ _ hD hε hεsmall⟩
  · constructor
    · simp only [card_singleton, Nat.cast_one]
      exact Real.one_lt_exp_iff.mpr (by positivity)
    · intro t _
      apply zero_wellFactorable
      exact Real.one_le_rpow (by linarith) (by
        linarith [(external_dilation_bounds hε hεsmall).1])
theorem externalFamily_sequence_sieve {ι : Type*} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    X * externalDensity false P D ε z g + externalRemainder false P D ε z I a X g ≤
        sequenceSifted I a P ∧
      sequenceSifted I a P ≤
        X * externalDensity true P D ε z g + externalRemainder true P D ε z I a X g := by
  rw [externalDensity_eq false P hP, externalDensity_eq true P hP,
    externalRemainder_eq false P hP, externalRemainder_eq true P hP]
  by_cases hz : z ≤ Real.sqrt D
  · simp only [hz, if_true]
    exact signedFamily_sequence_sieve P hP hD hε hεsmall
      (fun p hp => (hcut p (mem_sdiff.mp hp).1).trans_le hz) I a X g
  · simp only [hz, if_false, Bool.false_eq_true, if_true, mul_zero, add_zero]
    refine ⟨sequenceSifted_nonneg I a P, ?_⟩
    have hB : externalEdgePrimes P D ⊆ P := filter_subset _ _
    exact (sequenceSifted_antitone I a hB).trans
      (signedFamily_sequence_sieve _ (fun p hp => hP p (hB hp)) hD hε hεsmall
        (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) I a X g).2
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensityBounds -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
open Finset ArithmeticFunction SmallRosser
open scoped Classical
theorem euler_truncation_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {w z K : ℝ} (hw : 2 ≤ w) (hwz : w < z)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)) /
        (∏ p ∈ P, (1 - g p)) ≤
      Real.log z / Real.log w * (1 + K / Real.log w) := by
  let B := P.filter (fun p : ℕ => (p : ℝ) < w)
  have hB : B ⊆ P := filter_subset _ _
  have hVB : (∏ p ∈ B, (1 - g p)) ≠ 0 :=
    ne_of_gt (prod_pos (fun p hp => sub_pos.mpr (hg p (hB hp)).2))
  have hpart : (∏ p ∈ P, (1 - g p)) =
      (∏ p ∈ B, (1 - g p)) * (∏ p ∈ P \ B, (1 - g p)) := by
    rw [mul_comm, ← prod_union sdiff_disjoint, sdiff_union_of_subset hB]
  have heq : P \ B =
      P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    ext p
    simp only [mem_sdiff, mem_filter, B]
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hp, hP p hp, le_of_not_gt (fun h => hn ⟨hp, h⟩), hcut p hp⟩
    · rintro ⟨hp, _, hw, _⟩
      exact ⟨hp, fun h => (not_lt_of_ge hw) h.2⟩
  change (∏ p ∈ B, (1 - g p)) / _ ≤ _
  rw [hpart, div_mul_eq_div_div, div_self hVB, one_div, ← prod_inv_distrib, heq]
  exact hdim w z hw hwz
theorem signedFamilyDensity_abs_le_plusProduct (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    {g : ArithmeticFunction ℝ} (hgm : g.IsMultiplicative)
    (hg : ∀ p ∈ P, 0 ≤ g p) :
    |signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g| ≤
      ∏ p ∈ P, (1 + g p) := by
  have hpf : (P.prod id).primeFactors = P := Nat.primeFactors_prod hP
  rw [signedFamilyDensity, sum_divisors_eq_sum_powerset (primeProduct_squarefree P hP),
    hpf, prod_one_add]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  have hsP := mem_powerset.mp hs
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => hP p (hsP hp)
  have hspf : (s.prod id).primeFactors = s := Nat.primeFactors_prod hsp
  have hgs : g (s.prod id) = ∏ p ∈ s, g p :=
    hgm.map_prod_of_subset_primeFactors (P.prod id) s (by simpa only [hpf] using hsP)
  have hcoef : |signedFamilyAggregate upper P D ε (geometricSieveLabel D ε)
      (s.prod id)| ≤ 1 := by
    rw [signedFamilyAggregate_squarefree_normalized upper P (geometricSieveLabel D ε)
      hD hε (geometricSieveLabel_mem P hP (by linarith) hε)
      (geometricSieveLabel_head_lt P hP (by linarith) hε hcut)
      (primeProduct_squarefree s hsp) (by simpa only [hspf] using hsP), abs_mul]
    apply mul_le_one₀
    · cases upper <;>
        simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
          Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> norm_num
    · exact abs_nonneg _
    · unfold signedSmallWeight
      split_ifs
      · exact upperSmallWeight_boundedOne P D ε _
      · exact lowerSmallWeight_boundedOne P D ε _
  rw [abs_mul, hgs, abs_of_nonneg (prod_nonneg (fun p hp => hg p (hsP hp)))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef
    (prod_nonneg (fun p hp => hg p (hsP hp)))
theorem plusProduct_le_full_euler (P B : Finset ℕ) (hBP : B ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) {g : ℕ → ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {z K : ℝ} (hz : 2 < z) (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : DimensionOneProductBound P g K) :
    (∏ p ∈ B, (1 + g p)) ≤ (∏ p ∈ P, (1 - g p)) *
      (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 := by
  let V := ∏ p ∈ P, (1 - g p)
  let A := Real.log z / Real.log 2 * (1 + K / Real.log 2)
  have hV : 0 < V := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hfilter : P.filter
      (fun p : ℕ => p.Prime ∧ (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P := by
    apply filter_eq_self.mpr
    intro p hp
    exact ⟨hP p hp, by exact_mod_cast (hP p hp).two_le, hcut p hp⟩
  have hA : V⁻¹ ≤ A := by
    have h := hdim 2 z le_rfl hz
    rw [hfilter, prod_inv_distrib] at h
    exact h
  have hplus : (∏ p ∈ B, (1 + g p)) ≤ ∏ p ∈ P, (1 + g p) := by
    apply prod_le_prod_of_subset_of_one_le hBP
    · intro p hp
      linarith [(hg p (hBP hp)).1]
    · intro p hp _
      linarith [(hg p hp).1]
  have hprod : (∏ p ∈ P, (1 + g p)) * V ≤ 1 := by
    rw [show V = ∏ p ∈ P, (1 - g p) from rfl, ← prod_mul_distrib]
    exact prod_le_one
      (fun p hp => mul_nonneg (by linarith [(hg p hp).1])
        (sub_nonneg.mpr (hg p hp).2.le))
      (fun p _ => by nlinarith [sq_nonneg (g p)])
  have hAV : 1 ≤ A * V := (inv_le_iff_one_le_mul₀ hV).mp hA
  have hpow : 1 ≤ (A * V) ^ 2 := one_le_pow₀ hAV
  apply hplus.trans
  apply (mul_le_mul_iff_left₀ hV).mp
  nlinarith [show (A * V) ^ 2 = V * (V * A ^ 2) by ring]
end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensityScalar -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
theorem dimension_quotient_le_target {ε x K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 ≤ x) (hK : 0 ≤ K) :
    K / x ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * x ^ (-(1 / 3 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hi : x⁻¹ ≤ x ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : K ≤ Real.exp (6 * K + 2) := by
    linarith [Real.add_one_le_exp (6 * K + 2)]
  have heps : 1 ≤ (ε ^ 8)⁻¹ :=
    (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le hε1)
  have hE : Real.exp (6 * K + 2) ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heps (Real.exp_pos _).le
  rw [div_eq_mul_inv]
  exact (mul_le_mul he hi (inv_nonneg.mpr hx0.le) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hx0.le _))
theorem large_dimension_square_le_target {a ε x y K : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (hxK : x ≤ K) :
    (y / a * (1 + K / a)) ^ 2 ≤
      ((1 / a) * (1 + 1 / a)) ^ 2 *
        ((ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * x ^ (-(1 / 3 : ℝ))) := by
  let b := (1 / a) * (1 + 1 / a)
  let r := x ^ (-(1 / 3 : ℝ))
  have hx0 : 0 < x := by linarith
  have hK : 0 ≤ K := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hx0.le _
  have hi : x⁻¹ ≤ r := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hunit : 1 ≤ (1 + K) * r := by
    have h := mul_le_mul_of_nonneg_left hi hx0.le
    rw [mul_inv_cancel₀ hx0.ne'] at h
    have h' := mul_le_mul_of_nonneg_right (show x ≤ 1 + K by linarith) hr
    exact h.trans h'
  have hya : y / a ≤ (1 + K) / a :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  have hka : 1 + K / a ≤ (1 + 1 / a) * (1 + K) := by
    have hia : 0 ≤ 1 / a := by positivity
    simp only [div_eq_mul_inv, one_mul] at hia ⊢
    nlinarith
  have hm : y / a * (1 + K / a) ≤ b * (1 + K) ^ 2 := by
    have h := mul_le_mul hya hka (by positivity) (by positivity)
    exact h.trans_eq (by dsimp [b]; ring)
  have hm2 : (y / a * (1 + K / a)) ^ 2 ≤ b ^ 2 * (1 + K) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ y / a * (1 + K / a)) hm 2
    exact h.trans_eq (by ring)
  have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he5 : (1 + K) ^ 5 ≤ Real.exp (5 * K) := by
    calc
      _ ≤ Real.exp K ^ 5 := pow_le_pow_left₀ (by positivity) he 5
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hexp : Real.exp (5 * K) ≤ Real.exp (6 * K + 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have heps : 1 ≤ (ε ^ 8)⁻¹ :=
    (one_le_inv₀ (pow_pos hε 8)).mpr (pow_le_one₀ hε.le hε1)
  have hH : (1 + K) ^ 5 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) := by
    apply (he5.trans hexp).trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right heps (Real.exp_pos _).le
  calc
    _ ≤ b ^ 2 * (1 + K) ^ 4 := hm2
    _ ≤ b ^ 2 * (1 + K) ^ 5 * r := by
      have h := mul_le_mul_of_nonneg_left hunit
        (show 0 ≤ b ^ 2 * (1 + K) ^ 4 by positivity)
      nlinarith
    _ ≤ b ^ 2 * ((ε ^ 8)⁻¹ * Real.exp (6 * K + 2)) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (sq_nonneg b)) hr
    _ = _ := by dsimp [b, r]; ring
end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCoordinateShift -/
section
noncomputable section
open Set
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.CoordinateShift
theorem delayConstant_pos : 0 < jr1965DelayConstant := by
  unfold jr1965DelayConstant
  positivity
theorem upper_sub_le_relative_length {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    jr1965F s - jr1965F t ≤ jr1965DelayConstant / s * (t - s) := by
  have hbound (u : ℝ) (hu : u ∈ interior (Icc s t)) :
      -(jr1965DelayConstant / s) ≤ deriv jr1965F u := by
    rw [interior_Icc] at hu
    have hu2 : 2 < u := lt_of_le_of_lt hs hu.1
    have hs0 : 0 < s := by linarith
    have hu0 : 0 < u := by linarith
    rw [(hasDerivAt_jr1965F hu2).deriv]
    have hnum : -jr1965DelayConstant ≤ jr1965f (u - 1) - jr1965F u := by
      have := jr1965f_nonneg (show 0 < u - 1 by linarith)
      have := jr1965F_le_delayConstant (show 1 ≤ u by linarith)
      linarith
    have hdiv := div_le_div_of_nonneg_left delayConstant_pos.le hs0 hu.1.le
    have hnumdiv := div_le_div_of_nonneg_right hnum hu0.le
    rw [neg_div] at hnumdiv
    linarith
  have h := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
    (continuousOn_jr1965F.mono (fun u hu => by
      change (0 : ℝ) < u
      linarith [hu.1]))
    (fun u hu => (hasDerivAt_jr1965F (by
      rw [interior_Icc] at hu
      linarith [hu.1])).differentiableAt.differentiableWithinAt)
    hbound s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
  linarith
theorem lower_sub_le_relative_length {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    jr1965f t - jr1965f s ≤ jr1965DelayConstant / s * (t - s) := by
  have hbound (u : ℝ) (hu : u ∈ interior (Icc s t)) :
      deriv jr1965f u ≤ jr1965DelayConstant / s := by
    rw [interior_Icc] at hu
    have hu2 : 2 < u := lt_of_le_of_lt hs hu.1
    rw [(hasDerivAt_jr1965f hu2).deriv]
    have hnum : jr1965F (u - 1) - jr1965f u ≤ jr1965DelayConstant := by
      have := jr1965f_nonneg (show 0 < u by linarith)
      have := jr1965F_le_delayConstant (show 1 ≤ u - 1 by linarith)
      linarith
    exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
      (div_le_div_of_nonneg_left delayConstant_pos.le (by linarith) hu.1.le)
  exact (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
    (continuousOn_jr1965f.mono (fun u hu => by
      change (0 : ℝ) < u
      linarith [hu.1]))
    (fun u hu => (hasDerivAt_jr1965f (by
      rw [interior_Icc] at hu
      linarith [hu.1])).differentiableAt.differentiableWithinAt)
    hbound s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
theorem scale_bounds {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) :
    1 ≤ 1 + ε + ε ^ 9 ∧
      1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧ 2 * (1 + ε + ε ^ 9) < 3 := by
  have hp0 : 0 ≤ ε ^ 9 := pow_nonneg hε.le 9
  have hp8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hp9 : ε ^ 9 ≤ ε := by
    calc
      ε ^ 9 = ε * ε ^ 8 := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hp8 hε.le
      _ = ε := mul_one _
  constructor
  · linarith
  constructor <;> linarith
theorem abs_shifts_le {ε s : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) (hs : 2 ≤ s) :
    |jr1965F s - jr1965F ((1 + ε + ε ^ 9) * s)| ≤
        (2 * jr1965DelayConstant) * ε ∧
      |jr1965f ((1 + ε + ε ^ 9) * s) - jr1965f s| ≤
        (2 * jr1965DelayConstant) * ε := by
  have hc := scale_bounds hε hε8
  have hs0 : 0 < s := by linarith
  have hst : s ≤ (1 + ε + ε ^ 9) * s := by nlinarith [hc.1]
  have ht0 : 0 < (1 + ε + ε ^ 9) * s := hs0.trans_le hst
  have hbudget :
      jr1965DelayConstant / s * ((1 + ε + ε ^ 9) * s - s) ≤
        (2 * jr1965DelayConstant) * ε := by
    calc
      _ = jr1965DelayConstant * ((1 + ε + ε ^ 9) - 1) := by
        field_simp
      _ ≤ (2 * jr1965DelayConstant) * ε := by
        nlinarith [mul_le_mul_of_nonneg_left hc.2.1 delayConstant_pos.le]
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr (antitoneOn_jr1965F hs0 ht0 hst))]
    exact (upper_sub_le_relative_length hs hst).trans hbudget
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotoneOn_jr1965f hs0 ht0 hst))]
    exact (lower_sub_le_relative_length hs hst).trans hbudget
theorem exists_uniform_coordinate_shift :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ s : ℝ, 2 ≤ s →
      jr1965F s ≤ jr1965F ((1 + ε + ε ^ 9) * s) + C * ε ∧
        jr1965f ((1 + ε + ε ^ 9) * s) ≤ jr1965f s + C * ε := by
  refine ⟨2 * jr1965DelayConstant, mul_pos (by norm_num) delayConstant_pos, ?_⟩
  intro ε hε hε8 s hs
  obtain ⟨hF, hf⟩ := abs_shifts_le hε hε8 hs
  exact ⟨by linarith [(le_abs_self _).trans hF],
    by linarith [(le_abs_self _).trans hf]⟩
theorem lower_edge_le {ε sQ : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (hsQ : 2 ≤ sQ) (hsQc : sQ ≤ 2 * (1 + ε + ε ^ 9)) :
    jr1965f sQ ≤ (2 * jr1965DelayConstant) * ε := by
  have h := lower_sub_le_relative_length (s := 2) le_rfl hsQ
  rw [jr1965f_initial (u := 2) (by norm_num), sub_zero] at h
  have hc := (scale_bounds hε hε8).2.1
  calc
    jr1965f sQ ≤ jr1965DelayConstant / 2 * (sQ - 2) := h
    _ ≤ (2 * jr1965DelayConstant) * ε := by
      nlinarith [mul_le_mul_of_nonneg_left
        (show sQ - 2 ≤ 4 * ε by linarith) delayConstant_pos.le]
theorem upper_edge_exact {c sQ : ℝ} (_hsQ : 2 ≤ sQ)
    (hsQc : sQ ≤ 2 * c) (hc3 : 2 * c < 3) :
    jr1965F 2 * (2 * c / sQ) = jr1965F sQ * c := by
  rw [jr1965F_eq_of_le_three (by norm_num),
    jr1965F_eq_of_le_three (by linarith)]
  ring
end MathlibNt.SieveTheory.LiLiuPrereqWF.CoordinateShift
end
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFEdgeDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
open Finset ArithmeticFunction SmallRosser
open JurkatRichert1965ChenGammaOneQOne
open scoped Classical
private theorem small_dimension_edge_scalar {ε L K C r s : ℝ}
    (hε : 0 < ε) (hε8 : ε < 1 / 8) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hKL : K ≤ L) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hr2 : r ≤ 2)
    (hs : 2 ≤ s) (hsc : s ≤ 2 * (1 + ε + ε ^ 9))
    (hid : jr1965F 2 * r = jr1965F s * (1 + ε + ε ^ 9)) :
    (jr1965F 2 + C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ)))) * r * (1 + 2 * K / L) ≤
      jr1965F s + (6 * C + 6 * jr1965DelayConstant) *
        (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))) := by
  let A := (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * L ^ (-(1 / 3 : ℝ))
  let T := ε + A
  let M := jr1965DelayConstant
  have hM : 0 ≤ M := CoordinateShift.delayConstant_pos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hL0 : 0 < L := by linarith
  have ht0 : 0 ≤ K / L := div_nonneg hK hL0.le
  have ht1 : K / L ≤ 1 := (div_le_one hL0).mpr hKL
  have htA : K / L ≤ A := dimension_quotient_le_target hε (by linarith) hL hK
  have hc := CoordinateShift.scale_bounds hε hε8
  have hF : 0 ≤ jr1965F s := by
    rw [jr1965F_eq_of_le_three (by linarith [hc.2.2])]
    positivity
  have hFM : jr1965F s ≤ M := jr1965F_le_delayConstant (by linarith)
  have hmain : jr1965F 2 * r ≤ jr1965F s + 2 * M * ε := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left hc.2.1 hF
    have h' := mul_le_mul_of_nonneg_right hFM hε.le
    nlinarith
  have hmain2 : jr1965F 2 * r ≤ 2 * M := by
    rw [hid]
    have h := mul_le_mul_of_nonneg_left
      (show 1 + ε + ε ^ 9 ≤ 2 by linarith [hc.2.2]) hF
    nlinarith
  have hratio : r * (1 + 2 * K / L) ≤ 6 := by
    rw [mul_div_assoc]
    nlinarith
  have hpaid := mul_le_mul_of_nonneg_left htA (show 0 ≤ 4 * M by positivity)
  have hcross := mul_le_mul_of_nonneg_right hmain2 (show 0 ≤ 2 * (K / L) by positivity)
  have herr := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hT)
  change (jr1965F 2 + C * T) * r * (1 + 2 * K / L) ≤
    jr1965F s + (6 * C + 6 * M) * T
  rw [mul_div_assoc] at herr ⊢
  dsimp [T] at herr ⊢
  nlinarith [mul_nonneg hM hA, mul_nonneg hM hε.le]
section
theorem exists_signedFamilyDensity_upper_edge (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ D₀ : ℝ, 4 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
              ∀ z : ℝ, Real.sqrt D < z →
                z ≤ Real.sqrt (D ^ (1 + ε + ε ^ 9)) →
                (∀ p ∈ P, (p : ℝ) < z) →
                signedFamilyDensity true (P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D))
                    D ε (geometricSieveLabel D ε) (primeDensity ω) ≤
                  (∏ p ∈ P, (1 - ω p / (p : ℝ))) *
                    (jr1965F (Real.log (D ^ (1 + ε + ε ^ 9)) / Real.log z) +
                      C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                        Real.log D ^ (-(1 / 3 : ℝ)))) := by
  obtain ⟨Ci, hCi, hi⟩ := (exists_signedFamilyDensity_ff (hh := hh))
  let B := ((1 / Real.log 2) * (1 + 1 / Real.log 2)) ^ 2
  let C := 6 * Ci + 6 * jr1965DelayConstant + B + 1
  have hB : 0 ≤ B := sq_nonneg _
  have hM := CoordinateShift.delayConstant_pos
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε hε hε8
  obtain ⟨Di, hDi, hi⟩ := hi ε hε hε8
  refine ⟨max (max Di 4) (Real.exp 1),
    (le_max_right Di 4).trans (le_max_left _ _), ?_⟩
  intro D hD P hP ω hω hg K hK hdim z hz hzQ hcut
  have hD4 : 4 ≤ D := ((le_max_right Di 4).trans (le_max_left _ _)).trans hD
  have hDiD : Di ≤ D := ((le_max_left Di 4).trans (le_max_left _ _)).trans hD
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ Real.log D := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hD)
    simpa only [Real.log_exp] using h
  have hL0 : 0 < Real.log D := by linarith
  have hsqrt : 2 ≤ Real.sqrt D := by
    nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
  have hz2 : 2 < z := hsqrt.trans_lt hz
  have hy0 : 0 < Real.log z := Real.log_pos (by linarith)
  let c := 1 + ε + ε ^ 9
  let s := Real.log (D ^ c) / Real.log z
  let r := Real.log z / Real.log (Real.sqrt D)
  let P₀ := P.filter (fun p : ℕ => (p : ℝ) < Real.sqrt D)
  let g := primeDensity ω
  let V := ∏ p ∈ P, (1 - g p)
  let V₀ := ∏ p ∈ P₀, (1 - g p)
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
    Real.log D ^ (-(1 / 3 : ℝ))
  have hc := CoordinateShift.scale_bounds hε hε8
  have hlogQ : Real.log (D ^ c) = c * Real.log D := Real.log_rpow hD0 c
  have hlogroot : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD0.le
  have hylow : Real.log D / 2 < Real.log z := by
    simpa only [hlogroot] using Real.log_lt_log (by linarith : 0 < Real.sqrt D) hz
  have hyhigh : Real.log z ≤ c * Real.log D / 2 := by
    have h := Real.log_le_log (by linarith : 0 < z) hzQ
    rw [Real.log_sqrt (Real.rpow_nonneg hD0.le c), hlogQ] at h
    exact h
  have hc2 : c ≤ 2 := by dsimp [c]; linarith [hc.2.2]
  have hyL : Real.log z ≤ Real.log D := by nlinarith
  have hs : 2 ≤ s := by
    dsimp [s]
    rw [hlogQ]
    exact (le_div_iff₀ hy0).mpr (by linarith)
  have hsc : s ≤ 2 * c := by
    dsimp [s]
    rw [hlogQ]
    apply (div_le_iff₀ hy0).mpr
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    nlinarith
  have hr : 0 ≤ r := by dsimp [r]; rw [hlogroot]; positivity
  have hr2 : r ≤ 2 := by
    dsimp [r]
    rw [hlogroot]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hid : jr1965F 2 * r = jr1965F s * c := by
    have hre : r = 2 * c / s := by
      dsimp [r, s]
      rw [hlogroot, hlogQ]
      have hc0 : c ≠ 0 := by dsimp [c]; positivity
      field_simp
    rw [hre]
    exact CoordinateShift.upper_edge_exact hs hsc hc.2.2
  have hP₀ : P₀ ⊆ P := filter_subset _ _
  have hprime₀ : ∀ p ∈ P₀, p.Prime := fun p hp => hP p (hP₀ hp)
  have hg₀ : ∀ p ∈ P₀, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1 :=
    fun p hp => hg p (hP₀ hp)
  have hcut₀ : ∀ p ∈ P₀ \ geometricSmallPrimes P₀ D ε, (p : ℝ) < Real.sqrt D :=
    fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2
  have hV : 0 < V := prod_pos (fun p hp => sub_pos.mpr (hg p hp).2)
  have hV₀ : 0 ≤ V₀ := prod_nonneg (fun p hp => sub_nonneg.mpr (hg₀ p hp).2.le)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hF : 0 ≤ jr1965F s := by
    rw [jr1965F_eq_of_le_three (by dsimp [c] at hsc; linarith [hc.2.2])]
    positivity
  change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
    V * (jr1965F s + C * T)
  by_cases hKL : K ≤ Real.log D
  · have hdim₀ := CoarseDensity.dimensionOneProductBound_subset hP₀ hg hdim
    have hinternal := (hi D hDiD P₀ hprime₀ ω hω hg₀ (Real.sqrt D)
      hsqrt le_rfl hcut₀ K hK hdim₀).2
    have hcoord : Real.log D / Real.log (Real.sqrt D) = 2 := by
      rw [hlogroot]
      field_simp
    change signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g ≤
      V₀ * (jr1965F (Real.log D / Real.log (Real.sqrt D)) + Ci * T) at hinternal
    rw [hcoord] at hinternal
    have hratio := euler_truncation_ratio P hP hg hsqrt hz hcut hdim
    change V₀ / V ≤ r * (1 + K / Real.log (Real.sqrt D)) at hratio
    rw [hlogroot] at hratio
    have hquot : K / (Real.log D / 2) = 2 * K / Real.log D := by ring
    rw [hquot] at hratio
    have hratio' : V₀ ≤ V * (r * (1 + 2 * K / Real.log D)) := by
      have h := (div_le_iff₀ hV).mp hratio
      simpa only [mul_comm] using h
    have hF2 : 0 ≤ jr1965F 2 := by
      rw [jr1965F_eq_of_le_three (by norm_num)]
      positivity
    have hscalar := small_dimension_edge_scalar hε hε8 hL hK hKL hCi.le
      hr hr2 hs hsc hid
    have hconst : 6 * Ci + 6 * jr1965DelayConstant ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ V₀ * (jr1965F 2 + Ci * T) := hinternal
      _ ≤ (V * (r * (1 + 2 * K / Real.log D))) *
          (jr1965F 2 + Ci * T) :=
        mul_le_mul_of_nonneg_right hratio' (by positivity)
      _ = V * ((jr1965F 2 + Ci * T) * r * (1 + 2 * K / Real.log D)) := by ring
      _ ≤ V * (jr1965F s + (6 * Ci + 6 * jr1965DelayConstant) * T) :=
        mul_le_mul_of_nonneg_left hscalar hV.le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hconst hT)) hV.le
  · have habs := signedFamilyDensity_abs_le_plusProduct true P₀ hprime₀
      (show 2 ≤ D by linarith) hε hcut₀ (primeDensity_isMultiplicative hω)
      (fun p hp => (hg₀ p hp).1)
    have hplus := plusProduct_le_full_euler P P₀ hP₀ hP hg hz2 hcut hdim
    have hscalar := large_dimension_square_le_target
      (show 0 < Real.log 2 from Real.log_pos (by norm_num)) hε (by linarith)
      hL hy0.le hyL (le_of_not_ge hKL)
    have hscalar' : (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 ≤ B * T := by
      apply hscalar.trans
      apply mul_le_mul_of_nonneg_left _ hB
      dsimp [T]
      linarith
    have hconst : B ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ |signedFamilyDensity true P₀ D ε (geometricSieveLabel D ε) g| := le_abs_self _
      _ ≤ ∏ p ∈ P₀, (1 + g p) := habs
      _ ≤ V * (Real.log z / Real.log 2 * (1 + K / Real.log 2)) ^ 2 := hplus
      _ ≤ V * (B * T) := mul_le_mul_of_nonneg_left hscalar' hV.le
      _ ≤ V * (jr1965F s + C * T) := by
        apply mul_le_mul_of_nonneg_left _ hV.le
        linarith [mul_le_mul_of_nonneg_right hconst hT]
end
end MathlibNt.SieveTheory.LiLiuPrereqWF.EdgeDensity
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFExternalSieve -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open JurkatRichert1965ChenGammaOneQOne
section
theorem exists_externalFamilyDensity_ff (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt Q → (∀ p ∈ P, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                let D := externalInternalLevel Q ε
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log Q ^ (-(1 / 3 : ℝ)))
                4 ≤ D ∧
                  V * (jr1965f (Real.log Q / Real.log z) - E) ≤
                    externalDensity false P D ε z (primeDensity ω) ∧
                  externalDensity true P D ε z (primeDensity ω) ≤
                    V * (jr1965F (Real.log Q / Real.log z) + E) := by
  obtain ⟨Ci, hCi, hi⟩ := (exists_signedFamilyDensity_ff (hh := hh))
  obtain ⟨Ce, hCe, he⟩ := (EdgeDensity.exists_signedFamilyDensity_upper_edge (hh := hh))
  obtain ⟨Cs, hCs, hs⟩ := CoordinateShift.exists_uniform_coordinate_shift
  let A := jr1965DelayConstant
  have hA : 0 < A := CoordinateShift.delayConstant_pos
  let C := 2 * Ci + Cs + 2 * Ce + 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε8
  obtain ⟨Di, hDi, hi⟩ := hi ε hε hε8
  obtain ⟨De, hDe, he⟩ := he ε hε hε8
  let D₀ := max Di De
  have hD₀ : 4 ≤ D₀ := hDe.trans (le_max_right _ _)
  have hc : 1 ≤ 1 + ε + ε ^ 9 := (external_dilation_bounds hε hε8).1.le
  have hD₀Q : D₀ ≤ D₀ ^ (1 + ε + ε ^ 9) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ D₀) hc
  refine ⟨D₀ ^ (1 + ε + ε ^ 9), hD₀.trans hD₀Q, ?_⟩
  intro Q hQ P hP ω hω hg z hz hzQ hcut K hK hdim
  let D := externalInternalLevel Q ε
  have hD : D₀ ≤ D := externalInternalLevel_ge_threshold (by linarith) hε hε8 hQ
  have hD4 : 4 ≤ D := hD₀.trans hD
  have hDiD : Di ≤ D := (le_max_left _ _).trans hD
  have hDeD : De ≤ D := (le_max_right _ _).trans hD
  have hQ4 : 4 ≤ Q := hD₀.trans (hD₀Q.trans hQ)
  have hlevel : D ^ (1 + ε + ε ^ 9) = Q :=
    externalInternalLevel_level (by linarith) hε hε8
  let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
  let T := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log Q ^ (-(1 / 3 : ℝ))
  let TD := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  have htail : 0 ≤ (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
      Real.log Q ^ (-(1 / 3 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_pos (by linarith)).le _)
  have hT : 0 ≤ T := add_nonneg hε.le htail
  have hεT : ε ≤ T := le_add_of_nonneg_right htail
  have hTD : TD ≤ 2 * T := externalInternalLevel_error (by linarith) hε hε8
  have hCiC : 2 * Ci + Cs ≤ C := by dsimp [C]; linarith
  have hCeC : 2 * Ce ≤ C := by dsimp [C]; linarith
  have hAC : 2 * A ≤ C := by dsimp [C]; linarith
  change 4 ≤ D ∧
    V * (jr1965f (Real.log Q / Real.log z) - C * T) ≤
      externalDensity false P D ε z (primeDensity ω) ∧
    externalDensity true P D ε z (primeDensity ω) ≤
      V * (jr1965F (Real.log Q / Real.log z) + C * T)
  refine ⟨hD4, ?_⟩
  rw [externalDensity_eq false P hP, externalDensity_eq true P hP]
  by_cases hzD : z ≤ Real.sqrt D
  · simp only [hzD, if_true]
    have hden := hi D hDiD P hP ω hω hg z hz hzD
      (fun p hp => hcut p (mem_sdiff.mp hp).1) K hK hdim
    have hshift := hs ε hε hε8 (Real.log D / Real.log z)
      (sieve_coordinate_ge_two (by linarith) hz hzD)
    have hcoord : Real.log Q / Real.log z =
        (1 + ε + ε ^ 9) * (Real.log D / Real.log z) :=
      externalInternalLevel_coordinate (by linarith) hε hε8
    rw [← hcoord] at hshift
    have herror : Ci * TD + Cs * ε ≤ C * T := by
      nlinarith only [mul_le_mul_of_nonneg_left hTD hCi.le,
        mul_le_mul_of_nonneg_left hεT hCs.le,
        mul_le_mul_of_nonneg_right hCiC hT]
    have hpay := mul_le_mul_of_nonneg_left herror hV
    have hfl := mul_le_mul_of_nonneg_left hshift.2 hV
    have hfu := mul_le_mul_of_nonneg_left hshift.1 hV
    change V * (jr1965f (Real.log D / Real.log z) - Ci * TD) ≤ _ ∧
      _ ≤ V * (jr1965F (Real.log D / Real.log z) + Ci * TD) at hden
    constructor
    · nlinarith only [hden.1, hpay, hfl]
    · nlinarith only [hden.2, hpay, hfu]
  · simp only [hzD, if_false, Bool.false_eq_true, if_true]
    have hedge : Real.sqrt D < z := lt_of_not_ge hzD
    have hcoord := external_edge_coordinate (by linarith : 1 < Q) hε hε8 hz hzQ hedge
    have hlow := CoordinateShift.lower_edge_le hε hε8 hcoord.1 hcoord.2.le
    change jr1965f (Real.log Q / Real.log z) ≤ 2 * A * ε at hlow
    have hlowpay : jr1965f (Real.log Q / Real.log z) ≤ C * T := by
      nlinarith only [hlow, mul_le_mul_of_nonneg_left hεT (by positivity : 0 ≤ 2 * A),
        mul_le_mul_of_nonneg_right hAC hT]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hV (sub_nonpos.mpr hlowpay), ?_⟩
    have hupper := he D hDeD P hP ω hω hg K hK hdim z hedge
      (by simpa only [hlevel] using hzQ) hcut
    rw [hlevel] at hupper
    change signedFamilyDensity true (externalEdgePrimes P D) D ε
      (geometricSieveLabel D ε) (primeDensity ω) ≤
        V * (jr1965F (Real.log Q / Real.log z) + Ce * TD) at hupper
    have herror : Ce * TD ≤ C * T := by
      nlinarith only [mul_le_mul_of_nonneg_left hTD hCe.le,
        mul_le_mul_of_nonneg_right hCeC hT]
    exact hupper.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herror) hV)
end
section
theorem exists_external_sieve_common_family (hh : RoughInput.Facts) {ι : Type*} :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
          ∀ ω : ArithmeticFunction ℝ, ω.IsMultiplicative →
            (∀ p ∈ P, 0 ≤ ω p / (p : ℝ) ∧ ω p / (p : ℝ) < 1) →
            ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt Q → (∀ p ∈ P, (p : ℝ) < z) →
              ∀ K : ℝ, 0 ≤ K → DimensionOneProductBound P (primeDensity ω) K →
                let D := externalInternalLevel Q ε
                let V := ∏ p ∈ P, (1 - ω p / (p : ℝ))
                let E := C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log Q ^ (-(1 / 3 : ℝ)))
                (∀ upper : Bool,
                  ((externalTags upper P D ε z).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) ∧
                    ∀ t ∈ externalTags upper P D ε z,
                      WellFactorable (externalTerm upper P D ε z t) Q) ∧
                  ∀ (I : Finset ι) (a : ι → ℕ) (X : ℝ), 0 ≤ X →
                    X * V * (jr1965f (Real.log Q / Real.log z) - E) +
                        externalRemainder false P D ε z I a X (primeDensity ω) ≤
                      sequenceSifted I a P ∧
                    sequenceSifted I a P ≤
                      X * V * (jr1965F (Real.log Q / Real.log z) + E) +
                        externalRemainder true P D ε z I a X (primeDensity ω) := by
  obtain ⟨C, hC, hmain⟩ := (exists_externalFamilyDensity_ff (hh := hh))
  refine ⟨C, hC, ?_⟩
  intro ε hε hε8
  obtain ⟨Q₀, hQ₀, hmain⟩ := hmain ε hε hε8
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ P hP ω hω hg z hz hzQ hcut K hK hdim
  obtain ⟨hD, hl, hu⟩ := hmain Q hQ P hP ω hω hg z hz hzQ hcut K hK hdim
  dsimp only at hD hl hu ⊢
  have hlevel := externalInternalLevel_level
    (show 0 ≤ Q by linarith) hε hε8
  constructor
  · intro upper
    simpa only [hlevel] using externalTags_card_and_wellFactorable upper P z
      (by linarith : 2 ≤ externalInternalLevel Q ε) hε hε8
  · intro I a X hX
    have hsieve := externalFamily_sequence_sieve P hP
      (show 2 ≤ externalInternalLevel Q ε by linarith) hε hε8 hcut
      I a X (primeDensity ω)
    have hlo := mul_le_mul_of_nonneg_left hl hX
    have hup := mul_le_mul_of_nonneg_left hu hX
    constructor
    · nlinarith only [hsieve.1, hlo]
    · nlinarith only [hsieve.2, hup]
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensity -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def progressionOmega (v : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) * progressionDensity v n, by simp⟩
@[simp]
theorem progressionOmega_apply (v n : ℕ) :
    progressionOmega v n = (n : ℝ) * progressionDensity v n := rfl
theorem progressionOmega_isMultiplicative (v : ℕ) :
    (progressionOmega v).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp [progressionOmega, progressionDensity]
  · intro m n hmn
    change ((m * n : ℕ) : ℝ) *
        (if (m * n).Coprime v then ((m * n).totient : ℝ)⁻¹ else 0) =
      ((m : ℝ) * (if m.Coprime v then (m.totient : ℝ)⁻¹ else 0)) *
      ((n : ℝ) * (if n.Coprime v then (n.totient : ℝ)⁻¹ else 0))
    simp only [Nat.totient_mul hmn, Nat.coprime_mul_iff_left, Nat.cast_mul]
    split_ifs <;> simp_all [mul_inv_rev]
    ring
@[simp]
theorem primeDensity_progressionOmega_apply (v n : ℕ) :
    primeDensity (progressionOmega v) n = progressionDensity v n := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [primeDensity_apply, progressionOmega_apply]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast hn)
@[simp]
theorem primeDensity_progressionOmega (v : ℕ) :
    primeDensity (progressionOmega v) = progressionDensity v := by
  ext n
  exact primeDensity_progressionOmega_apply v n
theorem progressionDensity_prime (v : ℕ) {p : ℕ} (hp : p.Prime) :
    progressionDensity v p = if p.Coprime v then 1 / ((p : ℝ) - 1) else 0 := by
  change (if p.Coprime v then (p.totient : ℝ)⁻¹ else 0) = _
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  simp [one_div]
theorem progressionDensity_prime_nonneg_lt_one (v : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    0 ≤ progressionDensity v p ∧ progressionDensity v p < 1 := by
  rw [progressionDensity_prime v hp]
  have hp2r : (2 : ℝ) < p := by exact_mod_cast hp2
  split_ifs
  · constructor
    · exact div_nonneg (by norm_num) (by linarith)
    · apply (div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr
      linarith
  · norm_num
theorem progressionOmega_prime_nonneg_lt_one (v : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    0 ≤ progressionOmega v p / (p : ℝ) ∧
      progressionOmega v p / (p : ℝ) < 1 := by
  change 0 ≤ primeDensity (progressionOmega v) p ∧
    primeDensity (progressionOmega v) p < 1
  simpa only [primeDensity_progressionOmega_apply] using
    progressionDensity_prime_nonneg_lt_one v hp hp2
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x : ℕ) : ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p : ℝ))
section
theorem mertens_second_theorem (hh : RoughInput.Facts) :
    ∃ B₁ : ℝ, ∃ C : ℝ,
      ∀ x : ℕ, 2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  hh.mertens
end
private lemma log_one_sub_bound {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2 := by
  exact AnalyticNumberTheory.Mertens.abs_log_one_sub_add_le ht0 htle
private lemma goldbach_local_factor_pos {p : ℕ} (hp2 : 2 < p) :
    0 < 1 - 1 / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have hrec : 1 / ((p : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith
private lemma log_goldbach_inverse_factor_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
  have hp3 : 3 ≤ p := by omega
  have hpm1 : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have ht : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos hpm1
  have htle : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    linarith
  have hlocal := log_one_sub_bound ht htle
  have hlog :
      log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 := by
    rw [Real.log_inv]
    have := (abs_le.mp hlocal).1
    nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1
  have hmain :
      1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 ≤
        1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    field_simp [hp0, hpm1ne]
    nlinarith [sq_nonneg ((p : ℝ) - 3)]
  exact hlog.trans hmain
section
theorem exists_log_goldbach_inverse_interval_bound (hh : RoughInput.Facts) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      ∀ s : Finset ℕ,
        (∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ n) →
        log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log n / log k) + (2 * C + 24) / log k := by
  obtain ⟨B, C, hM⟩ := (mertens_second_theorem (hh := hh))
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    have h := hM 2 (by norm_num)
    have : 0 ≤ C / log 2 := le_trans (abs_nonneg _) h
    simpa using (le_div_iff₀ hlog2).mp this
  refine ⟨C, hC, ?_⟩
  intro k n hk hkn s hs
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlogk : 0 < log k := Real.log_pos hk1
  have hn2 : 2 ≤ n := le_trans hk hkn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < log n := Real.log_pos hn1
  let T := (Finset.Ioo k (n + 1)).filter Nat.Prime
  have hsub : s ⊆ T := by
    intro p hp
    rcases hs p hp with ⟨hpp, hkp, hpn⟩
    simp only [T, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨hkp, by omega⟩, hpp⟩
  have hlogprod :
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Real.log_prod
    intro p hp
    exact (inv_pos.mpr (goldbach_local_factor_pos
      (lt_of_le_of_lt hk (hs p hp).2.1))).ne'
  have hlocal :
      (∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
        (∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact log_goldbach_inverse_factor_le (hs p hp).1
      (lt_of_le_of_lt hk (hs p hp).2.1)
  have hrecip :
      (∑ p ∈ s, 1 / (p : ℝ)) ≤
        primeReciprocalSum n - primeReciprocalSum k := by
    have hT :
        (∑ p ∈ T, 1 / (p : ℝ)) =
          primeReciprocalSum n - primeReciprocalSum k := by
      let Pn := (Finset.range (n + 1)).filter Nat.Prime
      let Pk := (Finset.range (k + 1)).filter Nat.Prime
      have hPk : Pk ⊆ Pn := by
        intro p hp
        simp only [Pk, Pn, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hTdiff : T = Pn \ Pk := by
        ext p
        simp only [T, Pn, Pk, Finset.mem_filter, Finset.mem_Ioo,
          Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨⟨hkp, hpn⟩, hp⟩
          exact ⟨⟨hpn, hp⟩, by
            intro hpk
            omega⟩
        · rintro ⟨⟨hpn, hp⟩, hnot⟩
          refine ⟨⟨?_, hpn⟩, hp⟩
          by_contra hkp
          apply hnot
          exact ⟨Nat.lt_succ_iff.mpr (le_of_not_gt hkp), hp⟩
      rw [hTdiff, Finset.sum_sdiff_eq_sub hPk]
      rfl
    calc
      (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∑ p ∈ T, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg zero_le_one (by positivity))
      _ = primeReciprocalSum n - primeReciprocalSum k := hT
  have hMrecip :
      primeReciprocalSum n - primeReciprocalSum k ≤
        log (log n / log k) + 2 * C / log k := by
    have hMn := hM n hn2
    have hMk := hM k hk
    have hupper :
        primeReciprocalSum n ≤ log (log n) + B + C / log n := by
      linarith [(abs_le.mp hMn).2]
    have hlower :
        log (log k) + B - C / log k ≤ primeReciprocalSum k := by
      linarith [(abs_le.mp hMk).1]
    have hCdiv : C / log n ≤ C / log k := by
      apply div_le_div_of_nonneg_left hC hlogk
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkn)
    have hlogs :
        log (log n) - log (log k) = log (log n / log k) := by
      rw [← Real.log_div hlogn.ne' hlogk.ne']
    calc
      primeReciprocalSum n - primeReciprocalSum k ≤
          (log (log n) - log (log k)) + C / log n + C / log k := by
        linarith
      _ ≤ log (log n / log k) + 2 * C / log k := by
        rw [hlogs]
        have htwo : 2 * C / log k = C / log k + C / log k := by ring
        rw [htwo]
        linarith
  have hsq :
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
    calc
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤
          ∑ p ∈ Finset.Ioo k (n + 1), 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
          (fun p _ _ => by positivity)
      _ ≤ 2 / ((k : ℝ) + 1) := by
        simpa only [one_div] using (sum_Ioo_inv_sq_le (α := ℝ) k (n + 1))
      _ ≤ 2 / (k : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num)
        positivity
        linarith
  have hloginv : 1 / (k : ℝ) ≤ 1 / log k := by
    apply one_div_le_one_div_of_le hlogk
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk) :
      0 < (k : ℝ))
    linarith
  calc
    log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := hlogprod
    _ ≤ ∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := hlocal
    _ = (∑ p ∈ s, 1 / (p : ℝ)) + 12 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (primeReciprocalSum n - primeReciprocalSum k) +
        12 * (2 / (k : ℝ)) :=
      add_le_add (hrecip) (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ ≤ log (log n / log k) + (2 * C + 24) / log k := by
      have h24 : 24 / (k : ℝ) ≤ 24 / log k := by
        calc
          24 / (k : ℝ) = 24 * (1 / (k : ℝ)) := by ring
          _ ≤ 24 * (1 / log k) :=
            mul_le_mul_of_nonneg_left hloginv (by norm_num)
          _ = 24 / log k := by ring
      have htwentyfour : 12 * (2 / (k : ℝ)) = 24 / (k : ℝ) := by ring
      calc
        (primeReciprocalSum n - primeReciprocalSum k) + 12 * (2 / (k : ℝ)) ≤
            log (log n / log k) + 2 * C / log k + 24 / log k := by
              rw [htwentyfour]
              linarith
        _ = log (log n / log k) + (2 * C + 24) / log k := by ring
end
section
theorem exists_goldbach_inverse_interval_bound (hh : RoughInput.Facts) :
    ∃ K : ℝ, 1 < K ∧ ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log z₂ / log z₁ * (1 + K / log z₁) := by
  obtain ⟨C, hC, hinterval⟩ := (exists_log_goldbach_inverse_interval_bound (hh := hh))
  let A : ℝ := 2 * C + 24
  let D : ℝ := 2 * A + 2 * log 2
  let K : ℝ := D * exp (D / log 2) + 2
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hC]
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 1 < K := by
    have : 0 < D * exp (D / log 2) := mul_pos hD (Real.exp_pos _)
    dsimp [K]
    linarith only [this]
  refine ⟨K, hK, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hsinterval
  have hz₁pos : 0 < z₁ := by linarith only [hz₁]
  have hz₂pos : 0 < z₂ := hz₁pos.trans_le hz₁₂
  have hlogz₁ : 0 < log z₁ := Real.log_pos (by linarith only [hz₁])
  have hlogz₁₂ : log z₁ ≤ log z₂ := Real.log_le_log hz₁pos hz₁₂
  have hlogz₂ : 0 < log z₂ := hlogz₁.trans_le hlogz₁₂
  have hratio_pos : 0 < log z₂ / log z₁ := div_pos hlogz₂ hlogz₁
  let k : ℕ := max 2 (Nat.ceil z₁ - 1)
  let n : ℕ := max k (Nat.floor z₂)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hceil1 : 1 ≤ Nat.ceil z₁ := by
    have := Nat.le_ceil z₁
    by_contra h
    have : Nat.ceil z₁ = 0 := by omega
    simp only [this, Nat.cast_zero] at *
    linarith
  have hpredcast : ((Nat.ceil z₁ - 1 : ℕ) : ℝ) = (Nat.ceil z₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1, Nat.cast_one]
  have hklez₁ : (k : ℝ) ≤ z₁ := by
    dsimp [k]
    rw [Nat.cast_max, max_le_iff, hpredcast]
    exact ⟨hz₁, by linarith only [Nat.ceil_lt_add_one hz₁pos.le]⟩
  have hz₁lek : z₁ ≤ (k : ℝ) + 1 := by
    have hpred : (Nat.ceil z₁ : ℝ) - 1 ≤ (k : ℝ) := by
      rw [← hpredcast]
      exact_mod_cast (le_max_right 2 (Nat.ceil z₁ - 1))
    linarith [Nat.le_ceil z₁]
  have hkhalf : z₁ / 2 ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith only [this, hz₁lek]
  have hnlez₂ : (n : ℝ) ≤ z₂ := by
    dsimp [n]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨hklez₁.trans hz₁₂, Nat.floor_le hz₂pos.le⟩
  have hkn : k ≤ n := le_max_left _ _
  have hlogk : 0 < log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn : 0 < log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbound := hinterval k n hk2 hkn s (by
    intro p hp
    refine ⟨(hs p hp).1, ?_, ?_⟩
    · have hceil : Nat.ceil z₁ ≤ p := Nat.ceil_le.mpr (hsinterval p hp).1
      have hp2 := (hs p hp).2
      dsimp [k]
      omega
    · exact (Nat.le_floor (hsinterval p hp).2.le).trans (le_max_right _ _))
  have hlogk_half : log z₁ / 2 ≤ log (k : ℝ) := by
    have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hz₁sq : z₁ ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2r, hz₁lek]
    have h := Real.log_le_log hz₁pos hz₁sq
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hlogk_lower : log z₁ - log 2 ≤ log (k : ℝ) := by
    calc
      log z₁ - log 2 = log (z₁ / 2) :=
        (Real.log_div hz₁pos.ne' (by norm_num)).symm
      _ ≤ log (k : ℝ) := Real.log_le_log (by positivity) hkhalf
  have hAdiv : A / log (k : ℝ) ≤ 2 * A / log z₁ := by
    apply (div_le_div_iff₀ hlogk hlogz₁).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hA]
  have hlogratio : log (log z₁ / log (k : ℝ)) ≤ 2 * log 2 / log z₁ := by
    calc
      log (log z₁ / log (k : ℝ)) ≤ log z₁ / log (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogz₁ hlogk)
      _ = (log z₁ - log (k : ℝ)) / log (k : ℝ) := by field_simp
      _ ≤ log 2 / log (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlogk_lower]) hlogk.le
      _ ≤ 2 * log 2 / log z₁ := by
        apply (div_le_div_iff₀ hlogk hlogz₁).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hlog2.le]
  have hinner : log (log (n : ℝ) / log (k : ℝ)) ≤
      log (log z₂ / log (k : ℝ)) :=
    Real.log_le_log (div_pos hlogn hlogk)
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hnlez₂) hlogk.le)
  have hsplit : log (log z₂ / log (k : ℝ)) =
      log (log z₂ / log z₁) + log (log z₁ / log (k : ℝ)) := by
    rw [Real.log_div hlogz₂.ne' hlogk.ne',
      Real.log_div hlogz₂.ne' hlogz₁.ne', Real.log_div hlogz₁.ne' hlogk.ne']
    ring
  have hlogprod : log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      log (log z₂ / log z₁) + D / log z₁ := by
    calc
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log (n : ℝ) / log (k : ℝ)) + A / log (k : ℝ) := hbound
      _ ≤ log (log z₂ / log (k : ℝ)) + 2 * A / log z₁ :=
        add_le_add hinner hAdiv
      _ ≤ log (log z₂ / log z₁) +
          (2 * log 2 / log z₁ + 2 * A / log z₁) := by
        rw [hsplit]
        linarith only [hlogratio]
      _ = log (log z₂ / log z₁) + D / log z₁ := by dsimp [D]; ring
  have hx : 0 ≤ D / log z₁ := by positivity
  have hxupper : D / log z₁ ≤ D / log 2 :=
    div_le_div_of_nonneg_left hD.le hlog2
      (Real.log_le_log (by norm_num) hz₁)
  have hexp : exp (D / log z₁) ≤ 1 + K / log z₁ := by
    have htangent := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(D / log z₁))) (Real.exp_pos (D / log z₁)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htangent
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxupper) hx
    calc
      exp (D / log z₁) ≤ 1 + (D / log z₁) * exp (D / log 2) := by
        nlinarith only [htangent, hmul]
      _ ≤ 1 + K / log z₁ := by
        have hKdiv : K / log z₁ =
            (D / log z₁) * exp (D / log 2) + 2 / log z₁ := by
          dsimp only [K]
          ring
        rw [hKdiv]
        have hslack : 0 ≤ (2 : ℝ) / log z₁ := by positivity
        linarith only [hslack]
  have hprodpos : 0 < ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos (fun p hp => inv_pos.mpr (goldbach_local_factor_pos (hs p hp).2))
  have hprodexp := Real.exp_le_exp.mpr hlogprod
  rw [Real.exp_log hprodpos, Real.exp_add, Real.exp_log hratio_pos] at hprodexp
  exact hprodexp.trans (mul_le_mul_of_nonneg_left hexp hratio_pos.le)
end
end MathlibNt.SieveTheory.MertensTheorem
end
/- MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensityDimension -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
section
theorem exists_progressionDensity_dimensionOneProductBound (hh : RoughInput.Facts) :
    ∃ K : ℝ, 1 < K ∧ ∀ (v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
        DimensionOneProductBound P (progressionDensity v) K := by
  obtain ⟨K, hK, hinterval⟩ :=
    (MertensTheorem.exists_goldbach_inverse_interval_bound (hh := hh))
  refine ⟨K, hK, ?_⟩
  intro v P hP w z hw hwz
  let T := P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  let S := T.filter (fun p => p.Coprime v)
  have hS : ∀ p ∈ S, p.Prime ∧ 2 < p := by
    intro p hp
    exact hP p (mem_filter.mp (mem_filter.mp hp).1).1
  have hSinterval : ∀ p ∈ S, w ≤ (p : ℝ) ∧ (p : ℝ) < z := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2.2
  have heq : (∏ p ∈ T, (1 - progressionDensity v p)⁻¹) =
      ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    change _ = ∏ p ∈ T.filter (fun p => p.Coprime v), _
    conv_rhs => rw [prod_filter]
    apply prod_congr rfl
    intro p hp
    rw [progressionDensity_prime v (hP p (mem_filter.mp hp).1).1]
    split_ifs <;> simp
  change (∏ p ∈ T, (1 - progressionDensity v p)⁻¹) ≤ _
  rw [heq]
  exact hinterval S hS w z hw hwz.le hSinterval
end
section
theorem exists_progressionOmega_dimensionOneProductBound (hh : RoughInput.Facts) :
    ∃ K : ℝ, 1 < K ∧ ∀ (v : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ 2 < p) →
        DimensionOneProductBound P (primeDensity (progressionOmega v)) K := by
  simpa only [primeDensity_progressionOmega] using
    (exists_progressionDensity_dimensionOneProductBound (hh := hh))
end
end MathlibNt.SieveTheory.LiLiuPrereqWF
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
/- H1MarkedSieve -/
section
open Finset ArithmeticFunction H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Transfer
noncomputable section
def primeShiftMultiples (x : ℝ) (k : ℕ) : Finset ℕ :=
  (shellPrimes x).filter fun p => k ∣ p+2
def markedSifted (x z : ℝ) (k : ℕ) : ℝ :=
  sequenceSifted (primeShiftMultiples x k) (fun p => (p+2)/k) (oddSievePrimes z)
private theorem marked_divisibility (x : ℝ) (k d : ℕ) :
    sequenceDivisibility (primeShiftMultiples x k) (fun p => (p+2)/k) d =
      ∑ p ∈ shellPrimes x, if (p+2) % (k*d) = 0 then (1 : ℝ) else 0 := by
  unfold sequenceDivisibility primeShiftMultiples
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [← Nat.dvd_iff_mod_eq_zero]
  by_cases hp : k ∣ p+2
  · simp only [if_pos hp, Nat.dvd_div_iff_mul_dvd hp]
  · have hn : ¬k*d ∣ p+2 := fun h => hp ((dvd_mul_right k d).trans h)
    simp [hp, hn]
def markedDensityCorrection (x : ℝ) (k d : ℕ) : ℝ :=
  (shellPrimes x).card / ((k*d).totient : ℝ) -
    (shellPrimes x).card / (k.totient : ℝ) / (d.totient : ℝ)
theorem markedDensityCorrection_eq_zero (x : ℝ) {k d : ℕ} (hkd : k.Coprime d) :
    markedDensityCorrection x k d = 0 := by
  rw [markedDensityCorrection, Nat.totient_mul hkd, Nat.cast_mul, ← div_div, sub_self]
theorem source_remainder_marked_with_correction (x : ℝ) (k d : ℕ) :
    sequenceRemainder (primeShiftMultiples x k) (fun p => (p+2)/k)
        ((shellPrimes x).card / (k.totient : ℝ)) (primeDensity (progressionOmega 1)) d =
      shellPrimeDiscrepancy x (k*d) + markedDensityCorrection x k d := by
  rw [sequenceRemainder, primeDensity_progressionOmega_apply, marked_divisibility,
    shellPrimeDiscrepancy, markedDensityCorrection]
  simp [progressionDensity, div_eq_mul_inv]
def markedSieveError (upper : Bool) (Q ε z x : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ externalTags upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z,
    ∑ d ∈ ((oddSievePrimes z).prod id).divisors,
      externalTerm upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z t d *
        shellPrimeDiscrepancy x (k*d)
def markedOverlapCorrection (upper : Bool) (Q ε z x : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ externalTags upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z,
    ∑ d ∈ ((oddSievePrimes z).prod id).divisors,
      externalTerm upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z t d *
        markedDensityCorrection x k d
theorem markedOverlapCorrection_eq_zero (upper : Bool) (Q ε z x : ℝ) {k : ℕ}
    (hk : k.Coprime ((oddSievePrimes z).prod id)) :
    markedOverlapCorrection upper Q ε z x k = 0 := by
  unfold markedOverlapCorrection
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro d hd
  rw [markedDensityCorrection_eq_zero x (hk.of_dvd_right (Nat.dvd_of_mem_divisors hd)), mul_zero]
private theorem marked_error_eq_external (upper : Bool) (Q ε z x : ℝ) (k : ℕ) :
    externalRemainder upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z
        (primeShiftMultiples x k) (fun p => (p+2)/k) ((shellPrimes x).card / (k.totient : ℝ))
        (primeDensity (progressionOmega 1)) =
      markedSieveError upper Q ε z x k + markedOverlapCorrection upper Q ε z x k := by
  unfold externalRemainder markedSieveError markedOverlapCorrection
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [source_remainder_marked_with_correction, mul_add]
theorem prime_coprime_oddSieveProduct {q : ℕ} {z : ℝ} (hq : q.Prime) (hz : z ≤ q) :
    q.Coprime ((oddSievePrimes z).prod id) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hprime, _, hlt⟩ := mem_oddSievePrimes.mp hp
  have hne : q ≠ p := fun h => (not_lt_of_ge hz) (by simpa [h] using hlt)
  exact (Nat.coprime_primes hq hprime).mpr hne
section
theorem exists_marked_sieve_family_with_correction (hh : RoughInput.Facts) :
    ∃ C K : ℝ, 0 < C ∧ 1 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt Q →
          ∀ x : ℝ, ∀ k : ℕ,
            let mass : ℝ := (shellPrimes x).card / (k.totient : ℝ)
            let err := C * (ε + (ε^8)⁻¹ * Real.exp (6*K+2) * Real.log Q^(-(1/3 : ℝ)))
            mass * oddDensity z * (jr1965f (Real.log Q / Real.log z) - err) +
                markedSieveError false Q ε z x k + markedOverlapCorrection false Q ε z x k
                ≤ markedSifted x z k ∧
              markedSifted x z k ≤ mass * oddDensity z * (jr1965F (Real.log Q / Real.log z) + err) +
                markedSieveError true Q ε z x k + markedOverlapCorrection true Q ε z x k := by
  obtain ⟨C, hC, hmain⟩ := exists_external_sieve_common_family (hh := hh) (ι := ℕ)
  obtain ⟨K, hK, hdim⟩ := (exists_progressionOmega_dimensionOneProductBound (hh := hh))
  refine ⟨C, K, hC, hK, ?_⟩
  intro ε hε hε8
  obtain ⟨Q₀, hQ₀, hmain⟩ := hmain ε hε hε8
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ z hz hzQ x k
  let P := oddSievePrimes z
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p := fun p hp =>
    ⟨(mem_oddSievePrimes.mp hp).1, (mem_oddSievePrimes.mp hp).2.1⟩
  have hcut : ∀ p ∈ P, (p : ℝ) < z := fun p hp => (mem_oddSievePrimes.mp hp).2.2
  obtain ⟨_, hsieve⟩ := hmain Q hQ P (fun p hp => (hP p hp).1)
    (progressionOmega 1) (progressionOmega_isMultiplicative 1)
    (fun p hp => progressionOmega_prime_nonneg_lt_one 1 (hP p hp).1 (hP p hp).2)
    z hz hzQ hcut K (by linarith) (hdim 1 P hP)
  have hV : (∏ p ∈ P, (1 - progressionOmega 1 p / (p : ℝ))) = oddDensity z := by
    apply prod_congr rfl
    intro p hp
    change 1 - primeDensity (progressionOmega 1) p = _
    rw [primeDensity_progressionOmega_apply, progressionDensity_prime 1 (hP p hp).1]
    simp
  have hmass : 0 ≤ ((shellPrimes x).card : ℝ) / (k.totient : ℝ) := by positivity
  have h := hsieve (primeShiftMultiples x k) (fun p => (p+2)/k) _ hmass
  rw [hV] at h
  dsimp only [P] at h
  rw [marked_error_eq_external false Q ε z x k,
    marked_error_eq_external true Q ε z x k] at h
  simpa only [markedSifted, add_assoc] using h
end
section
theorem exists_marked_sieve_family (hh : RoughInput.Facts) :
    ∃ C K : ℝ, 0 < C ∧ 1 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt Q →
          ∀ x : ℝ, ∀ k : ℕ, k.Coprime ((oddSievePrimes z).prod id) →
            let mass : ℝ := (shellPrimes x).card / (k.totient : ℝ)
            let err := C * (ε + (ε^8)⁻¹ * Real.exp (6*K+2) * Real.log Q^(-(1/3 : ℝ)))
            mass * oddDensity z * (jr1965f (Real.log Q / Real.log z) - err) +
                markedSieveError false Q ε z x k ≤ markedSifted x z k ∧
              markedSifted x z k ≤ mass * oddDensity z * (jr1965F (Real.log Q / Real.log z) + err) +
                markedSieveError true Q ε z x k := by
  obtain ⟨C, K, hC, hK, hfamily⟩ := (exists_marked_sieve_family_with_correction (hh := hh))
  refine ⟨C, K, hC, hK, ?_⟩
  intro ε hε hε8
  obtain ⟨Q₀, hQ₀, hfamily⟩ := hfamily ε hε hε8
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ z hz hzQ x k hk
  simpa only [markedOverlapCorrection_eq_zero false Q ε z x hk,
    markedOverlapCorrection_eq_zero true Q ε z x hk, add_zero] using hfamily Q hQ z hz hzQ x k
end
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
theorem oddDensity_log_tendsto (hh : RoughInput.Facts) :
    Tendsto (fun z : ℝ => oddDensity z * log z) atTop
      (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))) :=
  hh.density
end
end
end TwinH2.Iwaniec
end
/- H1ShellPNT -/
section
open Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open scoped Topology
namespace H1Transfer
noncomputable section
theorem prime_interval_card_eq {A B : ℝ} (hAB : A ≤ B) :
    (((Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊B⌋₊ : ℝ) - (Nat.primeCounting ⌊A⌋₊ : ℝ) := by
  classical
  have hsub : Nat.primesLE ⌊A⌋₊ ⊆ Nat.primesLE ⌊B⌋₊ := by
    intro n hn
    obtain ⟨hnx, hnp⟩ := Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨hnx.trans (Nat.floor_mono hAB), hnp⟩
  have hs : (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime = Nat.primesLE ⌊B⌋₊ \ Nat.primesLE ⌊A⌋₊ := by
    ext n
    simp only [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₂, h₃⟩, fun ht => h₁.not_ge ht.1⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨lt_of_not_ge (fun h => h₃ ⟨h, h₂⟩), h₁⟩, h₂⟩
  rw [hs, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
theorem shellPrimes_card_eq {x : ℝ} (hx : 0 ≤ x) :
    ((shellPrimes x).card : ℝ) =
      (Nat.primeCounting ⌊2*x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  prime_interval_card_eq (by linarith)
section
private theorem prime_prefix_log_div_tendsto (hh : RoughInput.Facts) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1) :=
  hh.pnt
end
section
theorem shellPrimes_log_div_tendsto (hh : RoughInput.Facts) :
    Tendsto (fun x : ℝ => ((shellPrimes x).card : ℝ) * log x / x) atTop (𝓝 1) := by
  have hd : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hhigh := ((((prime_prefix_log_div_tendsto hh).comp hd).mul
    tendsto_log_div_log_double).const_mul 2)
  have h := hhigh.sub (prime_prefix_log_div_tendsto (hh := hh))
  simp only [mul_one] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog := log_pos (show 1 < 2*x by linarith)
  rw [shellPrimes_card_eq (by linarith)]
  field_simp
  <;> ring
end
section
theorem shellPrimes_density_tendsto (hh : RoughInput.Facts) {z : ℝ → ℝ} {s : ℝ} (hz : Tendsto z atTop atTop)
    (hlog : Tendsto (fun x : ℝ => log x / log (z x)) atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => ((shellPrimes x).card : ℝ) * oddDensity (z x) / countScale x)
      atTop (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * twinEulerConstant) * s)) := by
  have h := ((shellPrimes_log_div_tendsto hh).mul ((oddDensity_log_tendsto hh).comp hz)).mul hlog
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hz.eventually_gt_atTop 1] with x hx hz'
  have hxlog := log_pos hx
  have hzlog := log_pos hz'
  simp only [Function.comp_apply, countScale]
  field_simp
end
end
end H1Transfer
end
/- H1RoughRemainder -/
section
open Finset Real ArithmeticFunction TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
theorem shellPrimeDiscrepancy_abs_le {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    |shellPrimeDiscrepancy x d| ≤ (2*x+2)/(d.totient : ℝ) := by
  let N := ⌊2*x⌋₊ + 2
  let S := (shellPrimes x).filter fun p => d ∣ p+2
  have hinj : Function.Injective (fun p : ℕ => p+2) := by
    intro a b h
    change a+2 = b+2 at h
    omega
  have hcard : S.card ≤ N/d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card_of_injOn (fun p : ℕ => p+2) ?_ hinj.injOn
    intro p hp
    obtain ⟨hps, hpd⟩ := mem_filter.mp hp
    have hpu : p ≤ ⌊2*x⌋₊ := (mem_Ioc.mp (mem_filter.mp hps).1).2
    have hp₂ : 0 < p+2 := Nat.zero_lt_succ _
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp₂, Nat.add_le_add_right hpu _⟩, hpd⟩
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd)
  have hN : (N : ℝ) ≤ 2*x+2 := by
    dsimp [N]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*x)]
  have hactual : (S.card : ℝ) ≤ (2*x+2)/(d.totient : ℝ) := by
    calc
      _ ≤ (N : ℝ)/d := by
        refine (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ hd').2 ?_)
        exact_mod_cast Nat.div_mul_le_self N d
      _ ≤ (N : ℝ)/(d.totient : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hφ (by exact_mod_cast Nat.totient_le d)
      _ ≤ _ := div_le_div_of_nonneg_right hN hφ.le
  have hshell : ((shellPrimes x).card : ℝ) ≤ (N : ℝ) := by
    have hsub : shellPrimes x ⊆ Ioc 0 N := by
      intro p hp
      obtain ⟨hpl, hpu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Ioc.mpr ⟨by omega, by dsimp [N]; omega⟩
    have hh := card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hh
    exact_mod_cast hh
  have hexpected : ((shellPrimes x).card : ℝ)/(d.totient : ℝ) ≤ (2*x+2)/(d.totient : ℝ) :=
    div_le_div_of_nonneg_right (hshell.trans hN) hφ.le
  have heq : (∑ p ∈ shellPrimes x, if (p+2)%d = 0 then (1 : ℝ) else 0) = S.card := by
    unfold S
    rw [← sum_filter]
    simp [Nat.dvd_iff_mod_eq_zero]
  rw [shellPrimeDiscrepancy, heq]
  have hmain : (0 : ℝ) ≤ (shellPrimes x).card / (d.totient : ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) S.card], by linarith⟩
theorem signedFamily_full_moduli_error
    (upper : Bool) {P : Finset ℕ} {Q D ε K : ℝ} {t : List ℕ} (r : ℕ → ℝ)
    (hQ : 0 ≤ Q) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1/8)
    (htag : t ∈ signedTags upper P D ε (geometricSieveLabel D ε))
    (hM : P.prod id ≠ 0) (hsupport : SupportedAt (signedFamilyTerm upper P D ε t) Q)
    (hK : 0 ≤ K)
    (hr : ∀ d : ℕ, 0 < d → signedFamilyTerm upper P D ε t d ≠ 0 →
      |r d| ≤ K/(d.totient : ℝ)) :
    |(∑ d ∈ Icc 1 ⌊Q⌋₊, signedFamilyTerm upper P D ε t d * r d) -
      (∑ d ∈ (P.prod id).divisors, signedFamilyTerm upper P D ε t d * r d)| ≤
        K * ((4 / D^(ε^2)) * (1+log (⌊Q⌋₊ : ℝ))^2) := by
  classical
  let w := signedFamilyTerm upper P D ε t
  let T := ⌊Q⌋₊
  let S := (Icc 1 T).filter (fun d => ¬ d ∣ P.prod id)
  rw [supported_sum_split_primorial hQ hsupport hM, add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ S, |w d * r d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, K * (|w d| * (d.totient : ℝ)⁻¹) := by
      apply sum_le_sum
      intro d hd
      by_cases ht : w d = 0
      · simp [ht]
      · have hd₀ : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have he := mul_le_mul_of_nonneg_left (hr d hd₀ ht) (abs_nonneg (w d))
        simpa only [abs_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using he
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (signedFamilyTerm_exceptional_mass_le upper P (geometricSieveLabel D ε) t
          hD hε hεsmall htag T) hK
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
/- H1MarkedFactorable -/
section
open ArithmeticFunction Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Transfer
noncomputable section
private def restrictPrimeSupport (P : Finset ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n.primeFactors ⊆ P then f n else 0, by simp⟩
private theorem restrictPrimeSupport_apply
    (P : Finset ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    restrictPrimeSupport P f n = if n.primeFactors ⊆ P then f n else 0 := rfl

private theorem restrictPrimeSupport_supported (P : Finset ℕ) (f : ArithmeticFunction ℝ) :
    PrimeSupported P (restrictPrimeSupport P f) := by
  intro n hn
  by_contra h
  exact hn (if_neg h)
private theorem restrictPrimeSupport_eq {P : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported P f) : restrictPrimeSupport P f = f := by
  ext n
  by_cases h : n.primeFactors ⊆ P
  · exact if_pos h
  · have hz : f n = 0 := by
      by_contra hn
      exact h (hf n hn)
    exact (if_neg h).trans hz.symm
private theorem restrictPrimeSupport_bounded (P : Finset ℕ) {f : ArithmeticFunction ℝ}
    (hf : BoundedOne f) : BoundedOne (restrictPrimeSupport P f) := by
  intro n
  change |(if n.primeFactors ⊆ P then f n else 0)| ≤ 1
  split_ifs
  · exact hf n
  · norm_num
private theorem restrictPrimeSupport_level (P : Finset ℕ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (restrictPrimeSupport P f) Q := by
  intro n hn
  have h := restrictPrimeSupport_supported P f n hn
  exact hf n (by simpa only [restrictPrimeSupport_apply, if_pos h] using hn)
private theorem restrictPrimeSupport_mul (P : Finset ℕ) (f g : ArithmeticFunction ℝ) :
    restrictPrimeSupport P (f * g) = restrictPrimeSupport P f * restrictPrimeSupport P g := by
  ext n
  have hpair (d : ℕ × ℕ) (hd : d ∈ n.divisorsAntidiagonal) :
      n.primeFactors ⊆ P ↔ d.1.primeFactors ⊆ P ∧ d.2.primeFactors ⊆ P := by
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd₀ := mul_ne_zero_iff.mp (he.symm ▸ hn : d.1*d.2 ≠ 0)
    rw [← he, Nat.primeFactors_mul hd₀.1 hd₀.2, union_subset_iff]
  simp only [restrictPrimeSupport_apply, mul_apply]
  by_cases hn : n.primeFactors ⊆ P
  · rw [if_pos hn]
    apply sum_congr rfl
    intro d hd
    obtain ⟨h₁, h₂⟩ := (hpair d hd).mp hn
    rw [if_pos h₁, if_pos h₂]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    intro d hd
    by_cases h₁ : d.1.primeFactors ⊆ P
    · have h₂ : ¬ d.2.primeFactors ⊆ P := fun h => hn ((hpair d hd).mpr ⟨h₁, h⟩)
      rw [if_neg h₂, mul_zero]
    · rw [if_neg h₁, zero_mul]
private theorem split_prime_supported {P : Finset ℕ} {f : ArithmeticFunction ℝ}
    {Q A B : ℝ} (hf : WellFactorable f Q) (hP : PrimeSupported P f)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A*B = Q) :
    ∃ a b : ArithmeticFunction ℝ, BoundedOne a ∧ SupportedAt a A ∧ PrimeSupported P a ∧
      BoundedOne b ∧ SupportedAt b B ∧ PrimeSupported P b ∧ f = a*b := by
  obtain ⟨a, b, hab, has, hbb, hbs, he⟩ := hf.2.2.2 A B hA hB hAB
  refine ⟨restrictPrimeSupport P a, restrictPrimeSupport P b,
    restrictPrimeSupport_bounded P hab, restrictPrimeSupport_level P has,
    restrictPrimeSupport_supported P a, restrictPrimeSupport_bounded P hbb,
    restrictPrimeSupport_level P hbs, restrictPrimeSupport_supported P b, ?_⟩
  rw [← restrictPrimeSupport_mul, ← he, restrictPrimeSupport_eq hP]
theorem wellFactorable_mul_of_primeSupported {P S : Finset ℕ} (hSP : Disjoint S P)
    {a f : ArithmeticFunction ℝ} {U Q : ℝ}
    (hU : 1 ≤ U) (hUQ : U^2 ≤ Q)
    (hab : BoundedOne a) (has : SupportedAt a U) (haP : PrimeSupported S a)
    (hf : WellFactorable f (Q/U)) (hfP : PrimeSupported P f) :
    WellFactorable (a*f) Q := by
  have hU₀ : 0 < U := by linarith
  have hQ : 1 ≤ Q := (one_le_pow₀ hU).trans hUQ
  refine ⟨hQ, boundedOne_mul_of_disjoint hSP haP hfP hab hf.2.1, ?_, ?_⟩
  · have h := supportedAt_mul has hf.2.2.1 hU₀.le
    have he : U*(Q/U) = Q := by field_simp
    simpa only [he] using h
  · intro A B hA hB hAB
    by_cases hUA : U ≤ A
    · have hA' : 1 ≤ A/U := (le_div_iff₀ hU₀).2 (by simpa using hUA)
      have he : (A/U)*B = Q/U := by rw [div_mul_eq_mul_div, hAB]
      obtain ⟨g, h, hgb, hgs, hgP, hhb, hhs, _, hgh⟩ :=
        split_prime_supported hf hfP hA' hB he
      have hcap : U*(A/U) = A := by field_simp
      refine ⟨a*g, h, boundedOne_mul_of_disjoint hSP haP hgP hab hgb,
        by simpa only [hcap] using supportedAt_mul has hgs hU₀.le, hhb, hhs, ?_⟩
      rw [hgh, mul_assoc]
    · have hUB : U ≤ B := by
        by_contra! h
        have hAB' : A*B < U*U :=
          (mul_le_mul_of_nonneg_left h.le (by linarith)).trans_lt
            (mul_lt_mul_of_pos_right (lt_of_not_ge hUA) hU₀)
        rw [hAB, ← pow_two] at hAB'
        exact hAB'.not_ge hUQ
      have hB' : 1 ≤ B/U := (le_div_iff₀ hU₀).2 (by simpa using hUB)
      have he : A*(B/U) = Q/U := by rw [← mul_div_assoc, hAB]
      obtain ⟨g, h, hgb, hgs, _, hhb, hhs, hhP, hgh⟩ :=
        split_prime_supported hf hfP hA hB' he
      have hcap : U*(B/U) = B := by field_simp
      refine ⟨g, a*h, hgb, hgs, boundedOne_mul_of_disjoint hSP haP hhP hab hhb,
        by simpa only [hcap] using supportedAt_mul has hhs hU₀.le, ?_⟩
      rw [hgh, mul_left_comm]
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
def markedTags (upper : Bool) (Q ε z : ℝ) : Finset (List ℕ) :=
  externalTags upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z
def markedWeight (upper : Bool) (Q ε z : ℝ) (t : List ℕ) : ArithmeticFunction ℝ :=
  externalTerm upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z t
def markedFullRemainder (upper : Bool) (Q ε z x : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ t ∈ markedTags upper Q ε z, ∑ q ∈ S, ∑ d ∈ Icc 1 ⌊Q⌋₊,
    markedWeight upper Q ε z t d * shellPrimeDiscrepancy x (q*d)
theorem markedWeight_primeSupported (upper : Bool) {Q ε z : ℝ} (t : List ℕ)
    (hz : z ≤ sqrt (externalInternalLevel Q ε)) :
    PrimeSupported (oddSievePrimes z) (markedWeight upper Q ε z t) := by
  rw [markedWeight, externalTerm, if_pos hz]
  exact signedFamilyTerm_primeSupported upper (oddSievePrimes z) (externalInternalLevel Q ε) ε t
theorem markedTags_card_and_wf (upper : Bool) {Q ε z : ℝ}
    (hQ : 0 ≤ Q) (hD : 2 ≤ externalInternalLevel Q ε) (hε : 0 < ε) (hε8 : ε < 1/8) :
    ((markedTags upper Q ε z).card : ℝ) < exp (8 * (ε⁻¹)^3) ∧
      ∀ t ∈ markedTags upper Q ε z, WellFactorable (markedWeight upper Q ε z t) Q := by
  simpa only [markedTags, markedWeight, externalInternalLevel_level hQ hε hε8] using
    externalTags_card_and_wellFactorable upper (oddSievePrimes z) z hD hε hε8
private theorem markedWeight_coprime (upper : Bool) {Q ε z : ℝ} {t : List ℕ}
    (hzD : z ≤ sqrt (externalInternalLevel Q ε)) {q d : ℕ}
    (hq : q.Prime) (hqz : z ≤ q) (hd : 0 < d) (hn : markedWeight upper Q ε z t d ≠ 0) :
    q.Coprime d := by
  refine hq.coprime_iff_not_dvd.mpr (fun hqd => ?_)
  have hmem := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd.ne'⟩
  have hp := markedWeight_primeSupported upper t hzD d hn hmem
  exact (mem_oddSievePrimes.mp hp).2.2.not_ge hqz
theorem markedWeight_full_moduli_error
    (upper : Bool) {Q ε z x : ℝ} {t : List ℕ} {q : ℕ}
    (hx : 0 ≤ x) (hQ : 0 ≤ Q) (hD : 2 ≤ externalInternalLevel Q ε)
    (hε : 0 < ε) (hε8 : ε < 1/8) (hzD : z ≤ sqrt (externalInternalLevel Q ε))
    (ht : t ∈ markedTags upper Q ε z) (hq : q.Prime) (hqz : z ≤ q) :
    |(∑ d ∈ Icc 1 ⌊Q⌋₊, markedWeight upper Q ε z t d * shellPrimeDiscrepancy x (q*d)) -
      (∑ d ∈ ((oddSievePrimes z).prod id).divisors,
        markedWeight upper Q ε z t d * shellPrimeDiscrepancy x (q*d))| ≤
      ((2*x+2)/(q.totient : ℝ)) *
        ((4 / (externalInternalLevel Q ε)^(ε^2)) * (1+log (⌊Q⌋₊ : ℝ))^2) := by
  have htag := ht
  rw [markedTags, externalTags, if_pos hzD] at htag
  have hw : markedWeight upper Q ε z t =
      signedFamilyTerm upper (oddSievePrimes z) (externalInternalLevel Q ε) ε t := by
    rw [markedWeight, externalTerm, if_pos hzD]
  have hwf := (markedTags_card_and_wf upper hQ hD hε hε8).2 t ht
  rw [hw] at hwf ⊢
  apply signedFamily_full_moduli_error upper (fun d => shellPrimeDiscrepancy x (q*d))
    hQ hD hε hε8 htag
    (prod_ne_zero_iff.mpr (fun p hp => (mem_oddSievePrimes.mp hp).1.ne_zero))
    hwf.2.2.1 (by positivity)
  intro d hd hn
  have hc := markedWeight_coprime upper hzD hq hqz hd (by rwa [hw])
  have h := shellPrimeDiscrepancy_abs_le hx (mul_pos hq.pos hd)
  rwa [Nat.totient_mul hc, Nat.cast_mul, ← div_div] at h
theorem markedFullRemainder_difference_bound (upper : Bool) {Q ε z x : ℝ} {S : Finset ℕ}
    (hx : 0 ≤ x) (hQ : 0 ≤ Q) (hD : 2 ≤ externalInternalLevel Q ε)
    (hε : 0 < ε) (hε8 : ε < 1/8) (hzD : z ≤ sqrt (externalInternalLevel Q ε))
    (hS : ∀ q ∈ S, q.Prime ∧ z ≤ q) :
    |markedFullRemainder upper Q ε z x S -
      ∑ q ∈ S, markedSieveError upper Q ε z x q| ≤
      ((markedTags upper Q ε z).card : ℝ) *
        ((2*x+2) * ((4 / (externalInternalLevel Q ε)^(ε^2)) * (1+log (⌊Q⌋₊ : ℝ))^2) *
          ∑ q ∈ S, 1/(q.totient : ℝ)) := by
  let M := (oddSievePrimes z).prod id
  let T := markedTags upper Q ε z
  let B := (4 / (externalInternalLevel Q ε)^(ε^2)) * (1+log (⌊Q⌋₊ : ℝ))^2
  let w := markedWeight upper Q ε z
  change |(∑ t ∈ T, ∑ q ∈ S, ∑ d ∈ Icc 1 ⌊Q⌋₊, w t d * shellPrimeDiscrepancy x (q*d)) -
    (∑ q ∈ S, ∑ t ∈ T, ∑ d ∈ M.divisors, w t d * shellPrimeDiscrepancy x (q*d))| ≤ _
  rw [sum_comm (s := S) (t := T), ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ T, _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ T, ∑ q ∈ S, ((2*x+2)/(q.totient : ℝ))*B := by
      apply sum_le_sum
      intro t ht
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro q hq
      exact markedWeight_full_moduli_error upper hx hQ hD hε hε8 hzD ht (hS q hq).1 (hS q hq).2
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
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
/- H1MarkedBandUpper -/
section
open Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
namespace H1Transfer
noncomputable section
section
theorem tendsto_markedBand_totient (hh : RoughInput.Facts) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ => ∑ q ∈ markedPrimeBand x a b, 1/(q.totient : ℝ))
      atTop (𝓝 (log (b/a))) :=
  hh.mass a b ha hab
end
end
end H1Transfer
end
/- H1HeadFrontRemainder -/
section
open ArithmeticFunction Filter Finset Real H1ShellCounts TwinH2 TwinH2.Iwaniec
open H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Topology
namespace H1Head
noncomputable section
def FrontFullRemainderSmall (upper : Bool) (θ ρ a b ε : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    |markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b)| ≤
      η * countScale x
def FrontTagRemainderSmall (upper : Bool) (θ ρ a b ε : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∀ t ∈ markedTags upper (x^(θ-b)) ε (x^ρ),
      |∑ q ∈ markedPrimeBand x a b, ∑ d ∈ Icc 1 ⌊x^(θ-b)⌋₊,
        markedWeight upper (x^(θ-b)) ε (x^ρ) t d *
          shellPrimeDiscrepancy x (q*d)| ≤ η * countScale x
private theorem cutoffTotientLog_bound_part2 {x β : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ log x)
    (hβ : 0 ≤ β) :
    (1+log (⌊x^β⌋₊ : ℝ))^2 ≤ ((1+β)*log x)^2 := by
  have hT : (1 : ℕ) ≤ ⌊x^β⌋₊ := Nat.le_floor (by simpa using one_le_rpow hx hβ)
  have hT₁ : (1 : ℝ) ≤ ⌊x^β⌋₊ := by exact_mod_cast hT
  have hx₀ : 0 < x := by linarith
  have hl : log (⌊x^β⌋₊ : ℝ) ≤ β*log x := by
    rw [← log_rpow hx₀]
    exact log_le_log (by linarith) (Nat.floor_le (rpow_nonneg hx₀.le β))
  apply pow_le_pow_left₀ (by linarith [log_nonneg hT₁]) _ 2
  linarith
theorem eventually_front_mask_difference_le
    (upper : Bool) {θ ρ a b ε η : ℝ}
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (hab : a < b)
    (hε : 0 < ε) (hε8 : ε < 1/8)
    (hcut : 2*ρ < (θ-b)/(1+ε+ε^9)) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      |markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b) -
        ∑ q ∈ markedPrimeBand x a b,
          markedSieveError upper (x^(θ-b)) ε (x^ρ) x q| ≤ η*countScale x := by
  let r := θ-b
  let α := r/(1+ε+ε^9)
  let γ := α*ε^2
  let B := exp (8*(ε⁻¹)^3)
  have hb : 0 < b := by linarith
  have hα : 0 < α := (mul_pos (by norm_num : (0 : ℝ) < 2) hρ).trans hcut
  have hr : 0 < r := by
    have hden : 0 < 1+ε+ε^9 := by positivity
    exact (div_pos_iff_of_pos_right hden).mp hα
  have hγ : 0 < γ := mul_pos hα (sq_pos_of_pos hε)
  have hB : 0 < B := exp_pos _
  let majorant (x : ℝ) := (12*B*(1+r)^2*(1+b)^2)*(log x)^6/x^γ
  have hsmall : Tendsto majorant atTop (𝓝 0) := by
    simpa [majorant, Real.rpow_natCast, mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 6 hγ).tendsto_div_nhds_zero).const_mul
        (12*B*(1+r)^2*(1+b)^2)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2,
    (tendsto_rpow_atTop hρ).eventually_ge_atTop 3,
    hsmall.eventually_lt_const hη] with x hx hlog hD hzx hsmallx
  let U := x^b
  let Q := x^r
  let z := x^ρ
  let S := markedPrimeBand x a b
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hQ₀ : 0 ≤ Q := rpow_nonneg hx₀.le _
  have hDin : externalInternalLevel Q ε = x^α := by
    rw [externalInternalLevel]
    change (x^r)^_ = _
    rw [← rpow_mul hx₀.le]
    rfl
  have hDin2 : 2 ≤ externalInternalLevel Q ε := hDin.symm ▸ hD
  have hzD : z ≤ sqrt (externalInternalLevel Q ε) := by
    rw [hDin, sqrt_eq_rpow, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx₁ (by linarith only [(show 2*ρ < α from hcut)])
  have hza : z ≤ x^a := rpow_le_rpow_of_exponent_le hx₁ hρa
  have hS (q : ℕ) (hq : q ∈ S) : z < (q : ℝ) ∧ (q : ℝ) ≤ U ∧ q.Prime := by
    obtain ⟨hl,hu,hp⟩ := (mem_markedPrimeBand hx₀.le).mp hq
    exact ⟨hza.trans_lt hl,hu,hp⟩
  have hsc : 0 < countScale x := div_pos hx₀ (sq_pos_of_pos (by linarith))
  obtain ⟨hcard,_⟩ := markedTags_card_and_wf upper (z := z) hQ₀ hDin2 hε hε8
  have hφ : ∑ q ∈ S, 1/(q.totient : ℝ) ≤ ((1+b)*log x)^2 := by
    have hs : S ⊆ Icc 1 ⌊U⌋₊ := by
      intro q hq
      exact mem_Icc.mpr ⟨(hS q hq).2.2.pos, Nat.le_floor (hS q hq).2.1⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      ((BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq _).trans
        (cutoffTotientLog_bound_part2 hx₁ hlog hb.le))
  have hmask := markedFullRemainder_difference_bound upper hx₀.le hQ₀ hDin2 hε hε8 hzD
    (fun q hq => ⟨(hS q hq).2.2, (hS q hq).1.le⟩)
  rw [hDin, ← rpow_mul hx₀.le] at hmask
  have hQlog : (1+log (⌊Q⌋₊ : ℝ))^2 ≤ ((1+r)*log x)^2 :=
    cutoffTotientLog_bound_part2 hx₁ hlog hr.le
  change |markedFullRemainder upper Q ε z x S -
    ∑ q ∈ S, markedSieveError upper Q ε z x q| ≤ _
  calc
    _ ≤ _ := hmask
    _ ≤ B*(3*x * ((4/x^γ)*((1+r)*log x)^2) * ((1+b)*log x)^2) := by
      apply mul_le_mul hcard.le _ (by positivity) hB.le
      apply mul_le_mul _ hφ (by positivity) (by positivity)
      exact mul_le_mul (by linarith : 2*x+2 ≤ 3*x)
        (mul_le_mul_of_nonneg_left hQlog (by positivity)) (by positivity) (by positivity)
    _ = majorant x * countScale x := by
      dsimp [majorant, countScale]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmallx.le hsc.le
theorem front_full_of_tag_remainders
    (upper : Bool) {θ ρ a b ε : ℝ}
    (hr : 0 < θ-b) (hε : 0 < ε) (hε8 : ε < 1/8)
    (hdist : FrontTagRemainderSmall upper θ ρ a b ε) :
    FrontFullRemainderSmall upper θ ρ a b ε := by
  intro η hη
  let B := exp (8*(ε⁻¹)^3)
  have hB : 0 < B := exp_pos _
  let α := (θ-b)/(1+ε+ε^9)
  have hα : 0 < α := by dsimp [α]; positivity
  have ht := hdist (η/B) (by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2, ht] with x hx hD ht
  have hx₀ : 0 < x := by linarith
  have hDin : externalInternalLevel (x^(θ-b)) ε = x^α := by
    rw [externalInternalLevel, ← rpow_mul hx₀.le]
    rfl
  have hsc : 0 ≤ countScale x := by unfold countScale; positivity
  obtain ⟨hcard,_⟩ := markedTags_card_and_wf upper (z := x^ρ)
    (rpow_nonneg hx₀.le _) (hDin.symm ▸ hD) hε hε8
  unfold markedFullRemainder
  calc
    _ ≤ ∑ t ∈ markedTags upper (x^(θ-b)) ε (x^ρ), _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ markedTags upper (x^(θ-b)) ε (x^ρ), (η/B)*countScale x :=
      sum_le_sum ht
    _ ≤ B*((η/B)*countScale x) := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard.le (by positivity)
    _ = _ := by field_simp
theorem eventually_front_error_of_full_remainder
    (upper : Bool) {θ ρ a b ε η : ℝ}
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (hab : a < b)
    (hε : 0 < ε) (hε8 : ε < 1/8)
    (hcut : 2*ρ < (θ-b)/(1+ε+ε^9)) (hη : 0 < η)
    (hdist : FrontFullRemainderSmall upper θ ρ a b ε) :
    ∀ᶠ x : ℝ in atTop,
      |∑ q ∈ markedPrimeBand x a b,
        markedSieveError upper (x^(θ-b)) ε (x^ρ) x q| ≤ η*countScale x := by
  have hη' : 0 < η/2 := by positivity
  filter_upwards [hdist (η/2) hη',
    eventually_front_mask_difference_le upper hρ hρa hab hε hε8 hcut hη']
    with x hf hm
  calc
    _ ≤ |markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b)| +
        |markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b) -
          ∑ q ∈ markedPrimeBand x a b, markedSieveError upper (x^(θ-b)) ε (x^ρ) x q| := by
      have ht := abs_sub (markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b))
        (markedFullRemainder upper (x^(θ-b)) ε (x^ρ) x (markedPrimeBand x a b) -
          ∑ q ∈ markedPrimeBand x a b, markedSieveError upper (x^(θ-b)) ε (x^ρ) x q)
      rwa [sub_sub_cancel] at ht
    _ ≤ _ := (add_le_add hf hm).trans_eq (by ring)
end
end H1Head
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
end H1Tail.Flow.PrimeBox.Two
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
section
theorem sifted_of_tags (hh : RoughInput.Facts) {θ ρ a b L : ℝ}
    (hρ : 0 < ρ) (hρa : ρ ≤ a)
    (hab : a < b) (hcut : 2*ρ < θ-b)
    (htags : ∀ ε : ℝ, 0 < ε → ε < 1/8 → 2*ρ < (θ-b)/(1+ε+ε^9) →
      FrontTagRemainderSmall true θ ρ a b ε)
    (hL : (2*(exp (-Real.eulerMascheroniConstant)*twinEulerConstant)*(1/ρ)) *
      jr1965F ((θ-b)/ρ) * log (b/a) < L) :
    ∀ᶠ x : ℝ in atTop, ∑ q ∈ markedPrimeBand x a b, markedSifted x (x^ρ) q ≤
      L*countScale x := by
  let r := θ-b
  have hr : 0 < r := by dsimp [r]; linarith
  let A := 2*(exp (-Real.eulerMascheroniConstant)*twinEulerConstant)*(1/ρ)
  obtain ⟨C, K, _, _, hfamily⟩ := (exists_marked_sieve_family (hh := hh))
  let main (ε : ℝ) := A*(jr1965F (r/ρ)+C*ε)*log (b/a)
  let εmax := (r-2*ρ)/(4*ρ)
  have hεmax : 0 < εmax :=
    div_pos (sub_pos.mpr hcut) (mul_pos (by norm_num) hρ)
  have hzero : main 0 < L := by simpa [main, A, r] using hL
  have hcont : ContinuousAt main 0 := by dsimp [main]; fun_prop
  have hsmall := (eventually_lt_nhds hεmax).and (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨ε, hε, ⟨hεcap, hε8⟩, heps⟩ :=
    (hsmall.and (hcont.eventually (Iio_mem_nhds hzero))).exists_gt
  have hden := external_dilation_bounds hε hε8
  have hcut' : 2*ρ < r/(1+ε+ε^9) := by
    apply (lt_div_iff₀ (by linarith [hden.1])).2
    have hεr := (lt_div_iff₀ (by positivity : 0 < 4*ρ)).1 hεcap
    nlinarith only [hεr, mul_le_mul_of_nonneg_left hden.2.1
      (show 0 ≤ 2*ρ by positivity)]
  let δ := (L-main ε)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hgap : main ε < L-δ := by dsimp [δ]; linarith
  have herror := eventually_front_error_of_full_remainder true hρ hρa hab hε hε8 hcut' hδ
    (front_full_of_tag_remainders true hr hε hε8 (htags ε hε hε8 hcut'))
  obtain ⟨Q₀, _, hfamily⟩ := hfamily ε hε hε8
  have hQ : Tendsto (fun x : ℝ => x^r) atTop atTop := tendsto_rpow_atTop hr
  have hz : Tendsto (fun x : ℝ => x^ρ) atTop atTop := tendsto_rpow_atTop hρ
  let err (x : ℝ) := C*(ε + (ε^8)⁻¹*exp (6*K+2)*log (x^r)^(-(1/3 : ℝ)))
  have hpow : Tendsto (fun x : ℝ => log (x^r)^(-(1/3 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp (tendsto_log_atTop.comp hQ)
  have herr : Tendsto err atTop (𝓝 (C*ε)) := by
    simpa [err] using
      ((tendsto_const_nhds (x := ε)).add (hpow.const_mul ((ε^8)⁻¹*exp (6*K+2)))).const_mul C
  have hlogRatio : Tendsto (fun x : ℝ => log x / log (x^ρ)) atTop (𝓝 (1/ρ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [log_rpow (by linarith : 0 < x)]
    have hlog := (log_pos hx).ne'
    field_simp
  have hfactor : Tendsto (fun x : ℝ => jr1965F (r/ρ)+err x) atTop
      (𝓝 (jr1965F (r/ρ)+C*ε)) := tendsto_const_nhds.add herr
  have hmass := (tendsto_markedBand_totient (hh := hh)) (hρ.trans_le hρa) hab
  have hmain := (((shellPrimes_density_tendsto (hh := hh)) hz hlogRatio).mul hfactor).mul hmass
  have hmain' : ∀ᶠ x : ℝ in atTop,
      (((shellPrimes x).card : ℝ)*oddDensity (x^ρ)/countScale x) *
        (jr1965F (r/ρ)+err x) * (∑ q ∈ markedPrimeBand x a b, 1/(q.totient : ℝ)) < L-δ :=
    hmain.eventually_lt_const hgap
  filter_upwards [eventually_ge_atTop (2 : ℝ), hQ.eventually_ge_atTop Q₀,
    hz.eventually_ge_atTop 2, hmain', herror] with x hx hxQ hxz hmainx herrorx
  let S := markedPrimeBand x a b
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hsc : 0 < countScale x := div_pos hx₀ (sq_pos_of_pos hlog)
  have hzQ : x^ρ ≤ sqrt (x^r) := by
    rw [sqrt_eq_rpow, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hcut])
  have hs : log (x^r)/log (x^ρ) = r/ρ := by
    rw [log_rpow hx₀, log_rpow hx₀]
    field_simp
  let G := ((shellPrimes x).card : ℝ)*oddDensity (x^ρ)*(jr1965F (r/ρ)+err x)
  have hu (q : ℕ) (hq : q ∈ S) : markedSifted x (x^ρ) q ≤
      G*(1/(q.totient : ℝ)) + markedSieveError true (x^r) ε (x^ρ) x q := by
    obtain ⟨hqa, _, hqp⟩ := (mem_markedPrimeBand hx₀.le).mp hq
    have hqz := (rpow_le_rpow_of_exponent_le hx₁ hρa).trans hqa.le
    have hqcop := prime_coprime_oddSieveProduct hqp hqz
    have hh := (hfamily (x^r) hxQ (x^ρ) hxz hzQ x q hqcop).2
    rw [hs] at hh
    convert hh using 1 <;> ring
  have hm : G*(∑ q ∈ S, 1/(q.totient : ℝ)) ≤ (L-δ)*countScale x := by
    calc
      _ = ((((shellPrimes x).card : ℝ)*oddDensity (x^ρ)/countScale x) *
          (jr1965F (r/ρ)+err x) * (∑ q ∈ S, 1/(q.totient : ℝ)))*countScale x := by
        dsimp [G]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hmainx.le hsc.le
  calc
    _ ≤ ∑ q ∈ S, (G*(1/(q.totient : ℝ)) + markedSieveError true (x^r) ε (x^ρ) x q) :=
      sum_le_sum hu
    _ = G*(∑ q ∈ S, 1/(q.totient : ℝ)) +
        ∑ q ∈ S, markedSieveError true (x^r) ε (x^ρ) x q := by rw [sum_add_distrib, mul_sum]
    _ ≤ (L-δ)*countScale x + δ*countScale x := add_le_add hm
      ((le_abs_self _).trans herrorx)
    _ = _ := by ring
end
def cost (b : ℝ) : ℝ := exp (-eulerMascheroniConstant)*jr1965F ((5/9-b)/(1/10))
def sifted (x a b : ℝ) :=
  ∑ q ∈ markedPrimeBand x a b, markedSifted x (x^(1/10:ℝ)) q
section
theorem C_pos (hh : RoughInput.Facts) : 0 < 20*twinEulerConstant :=
  mul_pos (by norm_num) hh.positive
end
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
def θ : ℝ := 4/7 - 1/50000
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
end
end H1Joint.Mark.Direct.Rebate
end
end
/- H1RoughViaPair -/
section
noncomputable section
open Finset Filter Real H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer H1Tail
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open ArithmeticFunction
open H1Joint.Mark.Direct H1Joint.Mark.Direct.Rebate
open scoped Classical Topology BigOperators
namespace H1PairSieve
theorem rough_box_factors {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S M N : ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U (M * N) input)
    {Y : ℝ} (hr : ∀ i ∈ input.toFinset, ∀ p ∈ B i, Y ≤ (p:ℝ)) :
    ∃ f g : ArithmeticFunction ℝ, BoundedOne f ∧ SupportedAt f (S*M) ∧ BoundedOne g ∧
      SupportedAt g N ∧ ChenRough Y g ∧ PrimeSupported (B₀ ∪ input.toFinset.biUnion B) f ∧
      ψ * boxProduct input.toFinset B input.count = f*g := by
  obtain ⟨left, right, hpart, hleft, hright⟩ :=
    exists_boxPartition_of_prefixSquareBound U hM hN input hprefix
  have hleftsub : left.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.1.subset (List.mem_toFinset.mp hi))
  have hrightsub : right.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.2.subset (List.mem_toFinset.mp hi))
  have hcounts : ∀ i ∈ input.toFinset, left.count i + right.count i = input.count i := by
    intro i _
    simpa only [List.count_append] using hpart.perm.count_eq i
  obtain ⟨heq, hfb, hgb⟩ := smallWeight_boxProduct_bounded_split
    input.toFinset B input.count left.count right.count hcounts hdisj B₀ ψ hsep hψ hψb
  refine ⟨_, _, hfb, ?_, hgb, ?_, ?_, primeSupported_mul hψ
    (boxLeftProduct_primeSupported _ _ _ _), heq⟩
  · apply supportedAt_mul hψs _ hS
    apply supportedAt_mono (boxLeftProduct_supportedAt _ _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ left U hleftsub]
    exact hleft
  · apply supportedAt_mono (boxProduct_supportedAt _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ right U hrightsub]
    exact hright
  · intro n hn p hp
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp (boxProduct_primeSupported _ _ _ _ hn hp)
    exact hr i hi p hpi
theorem signed_split (P : Finset ℕ) {D ε A C : ℝ} {t : List ℕ} {upper : Bool}
    (hD : 2 ≤ D) (he : 0 < ε) (ht : Admissible upper (geometricLower D ε (ε^9)) D t)
    (hA : D^ε ≤ A) (hC : 1 ≤ C) (hAC : A*C = D^(1+ε+ε^9)) :
    ∃ f g : ArithmeticFunction ℝ, BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧
      SupportedAt g C ∧ ChenRough (D^(ε^2)) g ∧ PrimeSupported P f ∧
      signedFamilyTerm upper P D ε t = f*g := by
  let ψ := signedSmallWeight upper P D ε t.length
  have hp : PrimeSupported (geometricSmallPrimes P D ε) ψ ∧ BoundedOne ψ ∧
      SupportedAt ψ (D^ε) := by
    unfold ψ signedSmallWeight
    split
    · exact ⟨upperSmallWeight_primeSupported P D ε, upperSmallWeight_boundedOne P D ε,
        upperSmallWeight_supportedAt P D ε⟩
    · exact ⟨lowerSmallWeight_primeSupported P D ε, lowerSmallWeight_boundedOne P D ε,
        lowerSmallWeight_supportedAt P D ε⟩
  have h1 : 1 ≤ D := by linarith only [hD]
  have hd := zero_lt_one.trans_le h1
  have hx : 0 < D^ε := by positivity
  have ht0 : 0 ≤ ε^9 := by positivity
  let U := fun j => (geometricLower D ε (ε^9) j)^(1+ε^9)
  have hM : 1 ≤ A / D^ε := (one_le_div hx).mpr hA
  have hMC : A/D^ε*C = D^(1+ε^9) := by
    rw [div_mul_eq_mul_div,hAC,← rpow_sub hd]
    congr 1
    ring
  have hprefix : PrefixSquareBound U (A / D^ε * C) t := by
    rw [hMC]
    exact admissible_dilated_prefix ht ht0
  have hrough (i : ℕ) (_hi : i ∈ t.toFinset) (p : ℕ)
      (h : p ∈ geometricPrimeBox P D ε (ε^9) i) : D^(ε^2) ≤ (p:ℝ) := by
    have hu : geometricLower D ε (ε^9) 0 ≤ geometricLower D ε (ε^9) i :=
      geometricLower_monotone h1 ht0 (Nat.zero_le _)
    simpa only [geometricLower,pow_zero,mul_one] using hu.trans (mem_filter.mp h).2.2.1
  obtain ⟨f,g,hf,hfs,hg,hgs,hr,hp',hfg⟩ := rough_box_factors t
    (geometricPrimeBox P D ε (ε^9)) U (geometricSmallPrimes P D ε) ψ hx.le hM hC
    (fun i _ => rpow_nonneg (zero_le_one.trans (geometricLower_one_le h1 ht0 i)) _)
    (fun i _ p h _ => (geometricPrimeBox_upper P hd.le i p h).le)
    (fun _ _ _ _ h => geometricPrimeBox_disjoint P h1 ht0 h)
    (geometricSmallPrimes_disjoint P h1 ht0 _) hp.1 hp.2.1 hp.2.2 hprefix hrough
  rw [show D^ε*(A/D^ε) = A by field_simp] at hfs
  refine ⟨(-1:ℝ)^t.length • f,g,?_,supportedAt_smul _ hfs,hg,hgs,hr,?_,?_⟩
  · intro n
    simpa only [smul_map,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using
      (show |(-1:ℝ)^t.length| * |f n| ≤ 1 from by simpa using hf n)
  · apply primeSupported_smul
    refine primeSupported_mono hp' ?_
    intro p h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hh).1
  · change (-1:ℝ)^t.length • (ψ * boxProduct t.toFinset (geometricPrimeBox P D ε (ε^9)) t.count) = _
    rw [hfg,smul_mul_assoc]
end H1PairSieve
end
end
/- H1PairAssembly -/
section
noncomputable section
open Finset Filter Real H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer H1Tail
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open H1Joint.Mark.Direct H1Joint.Mark.Direct.Rebate
open scoped Classical Topology BigOperators
open H1Head H1Joint.Mark
namespace H1PairSieve
def FullInner : Prop :=
  ∀ η > (0:ℝ), ∀ ξ > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ,
    BoundedOne w → SupportedAt w (x^θ) → InnerSplits x η w →
      |bfiPrimeCentered (x^θ) x w| ≤ ξ*countScale x
theorem five_ninths (h : FullInner) {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    ∀ᶠ x : ℝ in atTop, ∀ w : ArithmeticFunction ℝ, BoundedOne w →
      SupportedAt w (x^(5/9:ℝ)) → InnerSplits x η w →
      |bfiPrimeCentered (x^(5/9:ℝ)) x w| ≤ ξ*countScale x := by
  filter_upwards [h η hη ξ hξ,eventually_ge_atTop (1:ℝ)] with x hh hx
  intro w hw hs ht
  have le := rpow_le_rpow_of_exponent_le hx (by norm_num [θ] : (5:ℝ)/9 ≤ θ)
  have he : bfiPrimeCentered (x^(5/9:ℝ)) x w = bfiPrimeCentered (x^θ) x w := by
    refine sum_subset ?_ ?_
    · intro d hd
      obtain ⟨hd,hc⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1,
        (mem_Icc.mp hd).2.trans (Nat.floor_mono le)⟩,hc⟩
    intro d hd hd'
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    have hz : w d = 0 := by
      by_contra hn
      exact hd' (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1,Nat.le_floor (hs d hn)⟩,hc⟩)
    rw [hz,zero_mul]
  rw [he]
  exact hh _ hw (supportedAt_mono hs le) ht
theorem marked_input (hfull : FullInner)
    (upper : Bool) {ρ a b ε : ℝ} (hb : b ≤ 1/9)
    (hρ : 0 < ρ) (hρa : ρ ≤ a) (hab : a < b)
    (hε : 0 < ε) (hε8 : ε < 1/8)
    (hcut : 2*ρ < (5/9-b)/(1+ε+ε^9)) :
    FrontTagRemainderSmall upper (5/9) ρ a b ε := by
  let θ : ℝ := 5/9
  have hbθ : 2*b ≤ θ := by unfold θ; linarith only [hb]
  intro η hη
  let r := θ-b
  let α := r/(1+ε+ε^9)
  have hbpos : 0 < b := by linarith
  have hα : 0 < α := (mul_pos (by norm_num : (0 : ℝ) < 2) hρ).trans hcut
  have hr : 0 < r := by
    have hden : 0 < 1+ε+ε^9 := by positivity
    exact (div_pos_iff_of_pos_right hden).mp hα
  have hdist := five_ninths hfull (show 0 < α*ε^2 by positivity) hη
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hα).eventually_ge_atTop 2,
    (tendsto_rpow_atTop hρ).eventually_ge_atTop 3, hdist]
    with x hx hD hzx hdistx
  intro t ht
  let U := x^b
  let Q := x^r
  let z := x^ρ
  let S := markedPrimeBand x a b
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hU₀ : 0 < U := rpow_pos_of_pos hx₀ _
  have hQ₀ : 0 ≤ Q := rpow_nonneg hx₀.le _
  have hUQ : U*Q = x^θ := by
    dsimp [U, Q, r]
    rw [← rpow_add hx₀]
    congr 1
    ring
  have hDin : externalInternalLevel Q ε = x^α := by
    rw [externalInternalLevel]
    change (x^r)^_ = _
    rw [← rpow_mul hx₀.le]
    rfl
  have hDin2 : 2 ≤ externalInternalLevel Q ε := hDin.symm ▸ hD
  have hzD : z ≤ sqrt (externalInternalLevel Q ε) := by
    rw [hDin, sqrt_eq_rpow, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx₁ (by linarith only [(show 2*ρ < α from hcut)])
  have hza : z ≤ x^a := rpow_le_rpow_of_exponent_le hx₁ hρa
  have hS₀ (q : ℕ) (hq : q ∈ S) : z < (q : ℝ) ∧ (q : ℝ) ≤ U ∧ q.Prime := by
    obtain ⟨hl, hu, hp⟩ := (mem_markedPrimeBand hx₀.le).mp hq
    exact ⟨hza.trans_lt hl, hu, hp⟩
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q.Coprime 2 ∧ (q : ℝ) ≤ U := by
    obtain ⟨hl, hu, hp⟩ := hS₀ q hq
    have hq₂ : (2 : ℝ) < q := by linarith
    exact ⟨hp, (Nat.coprime_primes hp Nat.prime_two).mpr
      (ne_of_gt (by exact_mod_cast hq₂ : (2 : ℕ) < q)), hu⟩
  have hSP : Disjoint S (oddSievePrimes z) := disjoint_left.mpr (fun q hq hqp =>
    (lt_irrefl z) ((hS₀ q hq).1.trans (mem_oddSievePrimes.mp hqp).2.2))
  have hPodd : 2 ∉ oddSievePrimes z := fun h =>
    (lt_irrefl 2) (mem_oddSievePrimes.mp h).2.1
  have hw := (markedTags_card_and_wf upper (z := z) hQ₀ hDin2 hε hε8).2 t ht
  have hp := markedWeight_primeSupported upper t hzD
  have hwb : BoundedOne (primeBox S : ArithmeticFunction ℝ) := by
    intro n
    change |(primeBox S n : ℝ)| ≤ 1
    rw [primeBox_apply]
    split_ifs <;> norm_num
  have hU : 1 ≤ U := one_le_rpow hx₁ (by linarith only [hρ,hρa,hab])
  have hQsplit : Q = x^θ/U := (eq_div_iff hU₀.ne').2 (by rwa [mul_comm])
  have hUsq : U^2 ≤ x^θ := by
    unfold U
    rw [← rpow_natCast, ← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx₁ (by simpa [mul_comm] using hbθ)
  have hws := primeBox_supportedAt S (fun q hq _ => (hS q hq).2.2)
  have hcomb := wellFactorable_mul_of_primeSupported hSP hU hUsq
    hwb hws (primeBox_primeSupported S) (by simpa only [hQsplit] using hw) hp
  change |∑ q ∈ S, ∑ d ∈ Icc 1 ⌊Q⌋₊,
    markedWeight upper Q ε z t d * shellPrimeDiscrepancy x (q*d)| ≤ η*countScale x
  rw [sum_markedPrime_box_eq_bfi hU₀.le hQ₀ hS hPodd hw.2.2.1 hp, hUQ]
  refine hdistx _ hcomb.2.1 hcomb.2.2.1 ?_
  have ha5 : α ≤ 5/9 := (div_le_self hr.le (external_dilation_bounds hε hε8).1.le).trans
    (by unfold r θ; linarith only [hbpos])
  have hmul : (externalInternalLevel Q ε)^(1+ε+ε^9) = Q := by
    rw [externalInternalLevel,← rpow_mul hQ₀,inv_mul_cancel₀ (by positivity),rpow_one]
  change t ∈ externalTags upper (oddSievePrimes z) (externalInternalLevel Q ε) ε z at ht
  rw [externalTags,if_pos hzD] at ht
  intro ν δ hν hν' hd hd'
  have hA : (externalInternalLevel Q ε)^ε ≤ x^(ν-δ-b) := by
    rw [hDin,← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx₁
      (by linarith only [mul_le_mul_of_nonneg_right ha5 hε.le,hε8,hν,hd',hb])
  have hC : 1 ≤ x^(θ-ν+δ) :=
    one_le_rpow hx₁ (by unfold θ; linarith only [hd,hν'])
  have hAC : x^(ν-δ-b)*x^(θ-ν+δ) = (externalInternalLevel Q ε)^(1+ε+ε^9) := by
    rw [hmul,← rpow_add hx₀]
    unfold Q r
    congr 1
    ring
  obtain ⟨f,g,hf,hfs,hg,hgs,hgr,hfp,heq⟩ :=
    signed_split (oddSievePrimes z) hDin2 hε (upper := upper) (t := t)
      (mem_filter.mp ht).2.1 hA hC hAC
  rw [hDin,← rpow_mul hx₀.le] at hgr
  have heq' : markedWeight upper Q ε z t = f*g := by
    rw [markedWeight,externalTerm,if_pos hzD]; exact heq
  refine ⟨primeBox S*f,g,boundedOne_mul_of_disjoint hSP (primeBox_primeSupported S) hfp hwb hf,
    ?_,hg,supportedAt_mono hgs ?_,hgr,?_⟩
  · have hh := supportedAt_mul hws hfs hU₀.le
    unfold U at hh
    rw [← rpow_add hx₀,show b+(ν-δ-b) = ν-δ by ring] at hh
    exact hh
  · apply rpow_le_rpow_of_exponent_le hx₁
    unfold θ H1Joint.Mark.Direct.Rebate.θ H1Tail.Flow.PrimeBox.Two.pad H1Tail.Flow.PrimeBox.Two.gap
      H1Tail.Flow.PrimeBox.Two.slack H1Tail.Flow.PrimeBox.κ
    linarith
  · rw [heq',mul_assoc]
section
theorem pair_band (hh : RoughInput.Facts) (hp : FullInner) {a b L : ℝ} (ha : 1/10 ≤ a) (hab : a < b) (hb : b ≤ 1/9)
    (hL : cost b*log (b/a) < L) :
    ∀ᶠ x : ℝ in atTop, sifted x a b ≤ 20*twinEulerConstant*L*countScale x := by
  apply sifted_of_tags (hh := hh) (θ := 5/9) (by norm_num) ha hab (by linarith only [hb])
  · exact fun _ he he' hcut => marked_input hp true hb (by norm_num) ha hab he he' hcut
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hL (C_pos (hh := hh)))
    unfold cost
    ring
end
end H1PairSieve
end
end

open Filter Finset Real H1Tail H1Tail.WuGrid H1Joint.Mark H1Joint.Mark.Direct H1Joint.Mark.Direct.Rebate
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology BigOperators


namespace H1PairSieve
open H1Tail H1Tail.Flow.PrimeBox.Two H1Joint.Mark.Direct.Rebate
open H1Transfer MathlibNt.SieveTheory.LiLiuPrereqWF

def PrintedFullInner : Prop :=
  let B(f:ArithmeticFunction ℝ)(u:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤u
   let t:ℝ:=4/7-1/50000
   let e:ℝ:=1/1000000
   ∀ η>(0:ℝ),∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w,B w (x^t)→
   (∀ a d:ℝ,1/3-e≤a→a≤1/2+e→0≤d→d≤e→
    ∃ f g,B f (x^(a-d))∧B g (x^(t-a+d+2*(1/2000000/10/100)/2))∧
      (∀ n,g n≠0→∀ p∈n.primeFactors,x^η≤(p:ℝ))∧w=f*g)→
   let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
   |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
    w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)

theorem printed_iff : PrintedFullInner ↔ FullInner := by
  constructor
  · intro h η hη ξ hξ
    filter_upwards [h η hη ξ hξ] with x hx
    intro w hw hs hwit
    apply hx w ⟨hw,hs⟩
    intro a d ha ha' hd hd'
    obtain ⟨f,g,hf,hfs,hg,hgs,hr,he⟩ := hwit a d ha ha' hd hd'
    exact ⟨f,g,⟨hf,hfs⟩,⟨hg,hgs⟩,hr,he⟩
  · intro h η hη ξ hξ
    filter_upwards [h η hη ξ hξ] with x hx
    intro w hw hwit
    apply hx w hw.1 hw.2
    intro a d ha ha' hd hd'
    obtain ⟨f,g,hf,hg,hr,he⟩ := hwit a d ha ha' hd hd'
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,hr,he⟩

end H1PairSieve
private theorem printed_delay (n : ℕ) (b : Bool) (u : ℝ) :
    let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
    let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b)
      (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
    delayStep jr1965DelayConstant n b u = U n b u := by
  induction n generalizing b u with
  | zero => rfl
  | succ n ih =>
    simp only [jr1965DelayConstant] at ih
    simp only [delayStep,delayInitial,jr1965DelayConstant,ih]
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro data ros discrepancy a b ha hab hb
  dsimp only
  intro c hc
  let hh : RoughInput.Facts := ⟨data.2.2.2.1,data.2.2.1,data.2.2.2.2,data.1,
    RoughInput.on_support ros,data.2.1⟩
  have hpad : (2:ℝ)*(1/2000000/10/100)/2 = 1/2000000000 := by norm_num
  have hfull : H1PairSieve.FullInner := H1PairSieve.printed_iff.mp (fun η hη r hr => by
    simpa only [hpad] using discrepancy η r hη hr)
  apply (H1PairSieve.pair_band (hh := hh)) hfull ha hab hb
  simpa only [H1Joint.Mark.cost,jr1965F,delayFunction,delayWeight,printed_delay,
    show (5/9-b)/(1/10:ℝ) = 10*(5/9-b) by ring] using hc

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
