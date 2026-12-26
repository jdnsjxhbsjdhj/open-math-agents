import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1
import Mathlib

section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData:Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
def Prefix:Prop:=Tendsto (fun x:ℝ=>(Nat.primeCounting ⌊x⌋₊:ℝ)*log x/x) atTop (𝓝 1)
def Sieve:Prop :=
  let P(S:BoundingSieve):=S.prodPrimes.primeFactors
   let V S s:=∏ p∈(P S).filter (fun p:ℕ=>(p:ℝ)<s),(1-S.nu p)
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
def Totients:Prop :=
  ∀ a b:ℝ,0<a→a<b→Tendsto (fun x:ℝ=>∑ q∈(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime,1/(q.totient:ℝ)) atTop (𝓝 (log (b/a)))
def Fixed:Prop :=
  let t:ℝ:=49/100
  ∀ r>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w:ArithmeticFunction ℝ,(∀ n,|w n|≤1)→
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
  |∑ d∈(Icc 1 ⌊x^t⌋₊).filter (fun d=>d.Coprime 2),
  w d*((∑ p∈P,if (p+2)%d=0 then (1:ℝ) else 0)-P.card/(d.totient:ℝ))|≤r*(x/(log x)^2)
structure Facts:Prop where
  mass:Totients
  fixed:Fixed
  pnt:Prefix
  rosser:Sieve
  products:ProductData

private theorem same_primes (n:ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩

theorem second (h:ProductData) :
    ∃ B C:ℝ, ∀ n:ℕ,2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime,(1:ℝ)/p) - (log (log n)+B)| ≤ C / log n:=by
  obtain ⟨B,C,_,hb⟩:=h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

theorem product_limit (h:ProductData) :
    Tendsto (fun n:ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))):=by
  obtain ⟨_,C,_,hb⟩:=h
  have hex (n:ℕ) : ∃ v:ℝ,2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime,(1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n:=by
    by_cases hn:2 ≤ n
    · obtain ⟨v,hv,he⟩:=(hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl:Tendsto (fun n:ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero:Tendsto v atTop (𝓝 0):=by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n:ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim:Tendsto (fun n:ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))):=by
    simpa only [Function.comp_apply,Real.exp_zero,mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm:0 < log (n:ℝ):=log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end RoughInput

namespace RoughInput
theorem on_support (h:let A(b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant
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
     then (-1:ℝ)^u.card else 0)*∏ p∈u,S.nu p)-V|≤V*min (G b s+C*exp (-s)*E) (C*exp (-s)*(1+E))):Sieve:=by
  obtain ⟨hpos,C,hC,he⟩:=h
  refine ⟨hpos,C,hC,?_⟩
  dsimp only at he ⊢
  intro S K hk hd D z hD hz hdz hP hs hr hx b
  rw [Finset.filter_eq_self.mpr hP]
  exact he S K hk hd D z hD hz hdz hP hs hr hx b
end RoughInput
end
/-!
Finite upper Rosser coefficients on the narrow upper endpoint.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1ShellCounts
end H1ShellCounts
namespace H1Transfer
end H1Transfer
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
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
theorem continuousOn_delayFunction (A:ℝ) (b:Bool) :
    ContinuousOn (delayFunction A b) (Ioi 0) :=
  (continuous_delayWeight A b).continuousOn.div continuousOn_id
    (fun _ hu => ne_of_gt hu)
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
theorem hasDerivAt_delayWeight (A:ℝ) (b:Bool) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayWeight A b) (delayFunction A (!b) (u - 1)) u:=by
  have hd:=((continuous_delayIntegrand A b).integral_hasStrictDerivAt 2 u).hasDerivAt
  rw [delayIntegrand_eq A b hu.le] at hd
  apply (hd.const_add (delayInitial A b)).congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds hu] with v hv
  exact delayWeight_integral A b hv
theorem delayStep_nonneg {A:ℝ} (hA:0 ≤ A) (n:ℕ) (b:Bool) (u:ℝ) :
    0 ≤ delayStep A n b u:=by
  have hi : ∀ b,0 ≤ delayInitial A b:=by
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
theorem delayInitial_le_delayWeight {A:ℝ} (hA:0 ≤ A) (b:Bool) (u:ℝ) :
    delayInitial A b ≤ delayWeight A b u:=by
  rw [delayWeight_eq_step A (⌈u⌉₊ + 1) b (by
    push_cast
    linarith [Nat.le_ceil u])]
  change delayInitial A b ≤ delayInitial A b + _
  apply le_add_of_nonneg_right
  apply intervalIntegral.integral_nonneg (le_max_left 2 u)
  intro t _
  exact div_nonneg (delayStep_nonneg hA _ (!b) (t - 1))
    (le_trans zero_le_one (le_max_left _ _))
def jr1965DelayConstant:ℝ:=2 * Real.exp Real.eulerMascheroniConstant
def jr1965F:ℝ → ℝ:=delayFunction jr1965DelayConstant false
def jr1965f:ℝ → ℝ:=delayFunction jr1965DelayConstant true
theorem jr1965F_initial {u:ℝ} (hu:u ≤ 2) :
    jr1965F u = 2 * Real.exp Real.eulerMascheroniConstant / u:=by
  simpa [jr1965F,jr1965DelayConstant,delayInitial] using
    delayFunction_initial jr1965DelayConstant false hu
theorem jr1965f_initial {u:ℝ} (hu:u ≤ 2):jr1965f u = 0:=by
  simpa [jr1965f,delayInitial] using delayFunction_initial jr1965DelayConstant true hu
theorem continuousOn_jr1965F:ContinuousOn jr1965F (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant false
theorem continuousOn_jr1965f:ContinuousOn jr1965f (Ioi 0) :=
  continuousOn_delayFunction jr1965DelayConstant true
theorem jr1965F_integral_recurrence {v u:ℝ} (hv:2 ≤ v) (hvu:v ≤ u) :
    u * jr1965F u = v * jr1965F v + ∫ t in v..u,jr1965f (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant false hv hvu
theorem jr1965F_pos {u:ℝ} (hu:0 < u):0 < jr1965F u:=by
  have hA:0 < jr1965DelayConstant:=by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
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
/- MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayMonotonicity -/
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
def delayDifference (A:ℝ) (u:ℝ):ℝ :=
  delayWeight A false u - delayWeight A true u
theorem continuous_delayDifference (A:ℝ):Continuous (delayDifference A) :=
  (continuous_delayWeight A false).sub (continuous_delayWeight A true)
theorem delayDifference_initial (A:ℝ) {u:ℝ} (hu:u ≤ 2) :
    delayDifference A u = A:=by
  simp [delayDifference,delayWeight_initial A _ hu,delayInitial]
theorem hasDerivAt_delayDifference (A:ℝ) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayDifference A) (-delayDifference A (u - 1) / (u - 1)) u:=by
  apply ((hasDerivAt_delayWeight A false hu).sub
    (hasDerivAt_delayWeight A true hu)).congr_deriv
  simp only [Bool.not_false,Bool.not_true,delayFunction,delayDifference]
  ring
theorem delayDifference_renewal (A:ℝ) {u:ℝ} (hu:2 ≤ u) :
    (u - 1) * delayDifference A u = ∫ t in (u - 1)..u,delayDifference A t:=by
  let P:ℝ → ℝ:=fun x => ∫ t in (1:ℝ)..x,delayDifference A t
  let R:ℝ → ℝ:=fun x => (x - 1) * delayDifference A x - (P x - P (x - 1))
  have hc:=continuous_delayDifference A
  have hP:Continuous P:=intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable a b) 1
  have hR:Continuous R:=((continuous_id.sub continuous_const).mul hc).sub
    (hP.sub (hP.comp (continuous_id.sub continuous_const)))
  have hd (x:ℝ) (hx:x ∈ interior (Icc 2 u)):HasDerivAt R 0 x:=by
    rw [interior_Icc] at hx
    have hdx:=hasDerivAt_delayDifference A hx.1
    have hp:=(hc.integral_hasStrictDerivAt 1 x).hasDerivAt
    have hq:=((hc.integral_hasStrictDerivAt 1 (x - 1)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const 1)
    apply ((((hasDerivAt_id x).sub_const 1).mul hdx).sub (hp.sub hq)).congr_deriv
    dsimp
    field_simp [ne_of_gt (show 0 < x - 1 by linarith [hx.1])]
    ring
  have hanti:AntitoneOn R (Icc 2 u):=antitoneOn_of_deriv_nonpos (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.le)
  have hmono:MonotoneOn R (Icc 2 u):=monotoneOn_of_deriv_nonneg (convex_Icc ..)
    hR.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv.ge)
  have heq:R u = R 2:=le_antisymm
    (hanti ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu)
    (hmono ⟨le_rfl,hu⟩ ⟨hu,le_rfl⟩ hu)
  have hi:P 2 = A:=by
    change (∫ t in (1:ℝ)..2,delayDifference A t) = A
    calc
      _ = ∫ _t in (1:ℝ)..2,A:=by
        apply intervalIntegral.integral_congr
        intro t ht
        exact delayDifference_initial A (by
          have:=(uIcc_of_le (by norm_num:(1:ℝ) ≤ 2) ▸ ht).2
          exact this)
      _ = A:=by norm_num
  have hbase:R 2 = 0:=by
    dsimp [R]
    rw [delayDifference_initial A le_rfl,hi]
    norm_num [P]
  have hadd:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 1 (u - 1)) (hc.intervalIntegrable (u - 1) u)
  rw [hbase] at heq
  dsimp [R,P] at heq
  linarith
private theorem exists_first_zero_on {H:ℝ → ℝ} {a b:ℝ} (hab:a ≤ b)
    (hc:ContinuousOn H (Icc a b)) (ha:0 < H a) (hb:H b ≤ 0) :
    ∃ c ∈ Ioc a b,H c = 0 ∧ ∀ x ∈ Ico a c,0 < H x:=by
  have hex : ∃ x ∈ Icc a b,H x = 0 :=
    intermediate_value_Icc' hab hc ⟨hb,ha.le⟩
  let S:=Icc a b ∩ H ⁻¹' ({0}:Set ℝ)
  have hclosed:IsClosed S:=hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact:IsCompact S:=isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hne:S.Nonempty:=by
    rcases hex with ⟨x,hx,hz⟩
    exact ⟨x,hx,hz⟩
  obtain ⟨c,hcS,hmin⟩:=hcompact.exists_isMinOn hne continuous_id.continuousOn
  have hcz:H c = 0:=hcS.2
  have hac:a < c:=lt_of_le_of_ne hcS.1.1 (by
    intro h
    rw [← h] at hcz
    linarith)
  refine ⟨c,⟨hac,hcS.1.2⟩,hcz, ?_⟩
  intro x hx
  by_contra hpos
  have hxnonpos:H x ≤ 0:=le_of_not_gt hpos
  obtain ⟨y,hy,hyz⟩:=intermediate_value_Icc' hx.1
    (hc.mono (Icc_subset_Icc le_rfl (hx.2.le.trans hcS.1.2))) ⟨hxnonpos,ha.le⟩
  have hcy:c ≤ y:=hmin ⟨⟨hy.1,hy.2.trans (hx.2.le.trans hcS.1.2)⟩,hyz⟩
  linarith [hy.2,hx.2]
theorem delayDifference_pos {A:ℝ} (hA:0 < A) (u:ℝ) :
    0 < delayDifference A u:=by
  by_cases hu:u ≤ 2
  · simpa [delayDifference_initial A hu] using hA
  by_contra hpos
  have hu':2 ≤ u:=(lt_of_not_ge hu).le
  obtain ⟨c,hc,hzero,hbefore⟩:=exists_first_zero_on hu'
    (continuous_delayDifference A).continuousOn
    (by simpa [delayDifference_initial A le_rfl] using hA) (le_of_not_gt hpos)
  have hposbefore (t:ℝ) (ht:t < c):0 < delayDifference A t:=by
    by_cases ht2:t ≤ 2
    · simpa [delayDifference_initial A ht2] using hA
    · exact hbefore t ⟨(lt_of_not_ge ht2).le,ht⟩
  have hint:0 < ∫ t in (c - 1)..c,delayDifference A t:=by
    apply intervalIntegral.integral_pos (by linarith) (continuous_delayDifference A).continuousOn
    · intro t ht
      rcases ht.2.eq_or_lt with h | h
      · rw [h,hzero]
      · exact (hposbefore t h).le
    · exact ⟨c - 1,⟨le_rfl,by linarith⟩,hposbefore _ (by linarith)⟩
  have hrenew:=delayDifference_renewal A hc.1.le
  rw [hzero,mul_zero] at hrenew
  linarith
theorem delayFunction_lower_lt_upper {A u:ℝ} (hA:0 < A) (hu:0 < u) :
    delayFunction A true u < delayFunction A false u:=by
  have h:=delayDifference_pos hA u
  exact (div_lt_div_iff_of_pos_right hu).2 (sub_pos.mp h)
theorem jr1965f_lt_jr1965F {u:ℝ} (hu:0 < u):jr1965f u < jr1965F u :=
  delayFunction_lower_lt_upper (by unfold jr1965DelayConstant; positivity) hu
theorem hasDerivAt_delayFunction (A:ℝ) (b:Bool) {u:ℝ} (hu:2 < u) :
    HasDerivAt (delayFunction A b)
      ((delayFunction A (!b) (u - 1) - delayFunction A b u) / u) u:=by
  apply ((hasDerivAt_delayWeight A b hu).div (hasDerivAt_id u)
    (ne_of_gt (show 0 < u by linarith))).congr_deriv
  dsimp [delayFunction]
  field_simp
theorem hasDerivAt_jr1965F {u:ℝ} (hu:2 < u) :
    HasDerivAt jr1965F ((jr1965f (u - 1) - jr1965F u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant false hu
theorem hasDerivAt_jr1965f {u:ℝ} (hu:2 < u) :
    HasDerivAt jr1965f ((jr1965F (u - 1) - jr1965f u) / u) u :=
  hasDerivAt_delayFunction jr1965DelayConstant true hu
private theorem hasDerivAt_jr1965F_initial {u:ℝ} (hu:0 < u) (hu3:u < 3) :
    HasDerivAt jr1965F (-jr1965DelayConstant / u ^ 2) u:=by
  have hd:=(hasDerivAt_const u jr1965DelayConstant).div
    (hasDerivAt_id u) (ne_of_gt hu)
  have hd':HasDerivAt (fun x:ℝ => jr1965DelayConstant / x)
      (-jr1965DelayConstant / u ^ 2) u:=hd.congr_deriv (by simp)
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hu3] with x hx
  exact jr1965F_eq_of_le_three hx.le
private theorem jr1965F_antitoneOn_before {c:ℝ}
    (hbefore : ∀ x ∈ Ico 3 c,jr1965f (x - 1) < jr1965F x) :
    AntitoneOn jr1965F (Ioc 0 c):=by
  have hd (x:ℝ) (hx:x ∈ interior (Ioc 0 c)) :
      DifferentiableAt ℝ jr1965F x ∧ deriv jr1965F x ≤ 0:=by
    rw [interior_Ioc] at hx
    by_cases hx2:x ≤ 2
    · have h:=hasDerivAt_jr1965F_initial hx.1 (by linarith)
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
        unfold jr1965DelayConstant; positivity))
        (sq_nonneg x)
    · have hx2':2 < x:=lt_of_not_ge hx2
      have h:=hasDerivAt_jr1965F hx2'
      refine ⟨h.differentiableAt, ?_⟩
      rw [h.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
      apply sub_nonpos.mpr
      by_cases hx3:x ≤ 3
      · rw [jr1965f_initial (by linarith)]
        exact (jr1965F_pos hx.1).le
      · exact (hbefore x ⟨(lt_of_not_ge hx3).le,hx.2⟩).le
  exact antitoneOn_of_deriv_nonpos (convex_Ioc ..)
    (continuousOn_jr1965F.mono (fun _ hx => hx.1))
    (fun x hx => (hd x hx).1.differentiableWithinAt) (fun x hx => (hd x hx).2)
private theorem jr1965f_monotoneOn_of_upper_antitone {c:ℝ}
    (hF:AntitoneOn jr1965F (Ioc 0 c)):MonotoneOn jr1965f (Icc 2 c):=by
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
      (hF ⟨by linarith [hx.1],by linarith [hx.2]⟩
        ⟨by linarith [hx.1],hx.2.le⟩ (by linarith))
theorem jr1965f_sub_one_lt_jr1965F {u:ℝ} (hu:2 ≤ u) :
    jr1965f (u - 1) < jr1965F u:=by
  by_cases hu3:u ≤ 3
  · rw [jr1965f_initial (by linarith)]
    exact jr1965F_pos (by linarith)
  let H:ℝ → ℝ:=fun x => jr1965F x - jr1965f (x - 1)
  have hcont:ContinuousOn H (Icc 3 u):=by
    apply (continuousOn_jr1965F.mono (fun _ hx =>
      lt_of_lt_of_le (by norm_num) hx.1)).sub
    exact continuousOn_jr1965f.comp (continuousOn_id.sub continuousOn_const)
      (fun x hx => by change 0 < x - 1; linarith [hx.1])
  have h3:0 < H 3:=by
    dsimp [H]
    rw [jr1965f_initial (by norm_num),sub_zero]
    exact jr1965F_pos (by norm_num)
  by_contra h
  have huH:H u ≤ 0:=sub_nonpos.mpr (le_of_not_gt h)
  obtain ⟨c,hc,hzero,hbefore⟩ :=
    exists_first_zero_on (lt_of_not_ge hu3).le hcont h3 huH
  have hF:=jr1965F_antitoneOn_before
    (fun x hx => sub_pos.mp (hbefore x hx))
  have hf:=jr1965f_monotoneOn_of_upper_antitone hF
  have hf':jr1965f (c - 1) ≤ jr1965f c :=
    hf ⟨by linarith [hc.1],by linarith⟩
      ⟨by linarith [hc.1],le_rfl⟩ (by linarith)
  have hgap:=jr1965f_lt_jr1965F (show 0 < c by linarith [hc.1])
  dsimp [H] at hzero
  linarith
theorem antitoneOn_jr1965F:AntitoneOn jr1965F (Ioi 0):=by
  intro x hx y hy hxy
  exact jr1965F_antitoneOn_before
    (fun z hz => jr1965f_sub_one_lt_jr1965F (by linarith [hz.1]))
    ⟨hx,hxy⟩ ⟨hy,le_rfl⟩ hxy
theorem jr1965F_le_delayConstant {u:ℝ} (hu:1 ≤ u) :
    jr1965F u ≤ jr1965DelayConstant:=by
  have h:=antitoneOn_jr1965F (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show u ∈ Ioi 0 from lt_of_lt_of_le zero_lt_one hu) hu
  simpa [jr1965F_initial (by norm_num:(1:ℝ) ≤ 2),jr1965DelayConstant] using h
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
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
theorem odd_linear_product_factorization (S:Finset ℕ) (hS : ∀ p ∈ S,2 < p) :
    (∏ p ∈ S,(1 - 1 / ((p:ℝ)-1))) =
      (∏ p ∈ S,(1 - 1 / (p:ℝ))) * (∏ p ∈ S,(1 - 1 / ((p:ℝ)-1)^2)):=by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp':(2:ℝ) < p:=by exact_mod_cast hS p hp
  have h₀:(p:ℝ) ≠ 0:=by linarith
  have h₁:(p:ℝ)-1 ≠ 0:=by linarith
  field_simp [h₀,h₁]
  <;> ring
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
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x:ℕ):Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x:ℕ}:p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x:=by
  simp [primesUpTo,and_comm]
noncomputable def primeProduct (x:ℕ):ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p:ℝ)
theorem abs_log_one_sub_add_le {t:ℝ} (ht0:0 < t) (htle:t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2:=by
  have hpos:0 < 1 - t:=by linarith
  have hne:1 - t ≠ 0:=ne_of_gt hpos
  have hub:log (1 - t) ≤ -t:=by
    have h:=Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : -t - 2 * t ^ 2 ≤ log (1 - t):=by
    have hrec2:1 / (1 - t) ≤ 1 + 2 * t:=by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hmul:t / (1 - t) ≤ t * (1 + 2 * t):=by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hrec2 (le_of_lt ht0)
    calc
      -t - 2 * t ^ 2 = -(t * (1 + 2 * t)):=by ring
      _ ≤ -(t / (1 - t)):=neg_le_neg hmul
      _ = 1 - (1 - t)⁻¹:=by field_simp [hne]; ring
      _ ≤ log (1 - t):=Real.one_sub_inv_le_log_of_pos hpos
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
noncomputable def oddDensity (z:ℝ):ℝ :=
  ∏ p ∈ oddSievePrimes z,(1 - 1 / ((p:ℝ) - 1))
section
theorem mertens_product_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun n:ℕ => primeProduct n * log (n:ℝ)) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) :=
  RoughInput.product_limit hh.products
end
theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z:ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1):=by
  have hlower:Tendsto (fun z:ℝ => 1 - log 4 / log z) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop:Tendsto
        (fun z:ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z:ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1:=by
    filter_upwards [eventually_ge_atTop (8:ℝ)] with z hz
    have hz0:0 < z:=by linarith
    have hL:0 < log z:=Real.log_pos (by linarith)
    have hnlo:z / 4 ≤ (⌊z / 2⌋₊ : ℝ):=by
      have hh:=Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0:0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity:0 < z / 4).trans_le hnlo
    have hnhi:(⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity:0 ≤ z / 2)).trans (by linarith)
    have hlo:=Real.log_le_log (by positivity:0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi:=Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4:=by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
section
theorem mertens_floor_half_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z:ℝ => primeProduct ⌊z / 2⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))):=by
  have hhalf:Tendsto (fun z:ℝ => z / 2) atTop atTop:=by
    simpa [div_eq_mul_inv,mul_comm] using
      (tendsto_id:Tendsto (fun z:ℝ => z) atTop atTop).const_mul_atTop
        (by norm_num:(0:ℝ) < (2:ℝ)⁻¹)
  have hfloor:Tendsto (fun z:ℝ => ⌊z / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hhalf
  have hratio:Tendsto (fun z:ℝ => log z / log (⌊z / 2⌋₊ : ℝ))
      atTop (𝓝 1):=by
    simpa only [inv_div,inv_one] using
      tendsto_log_floor_half_div_log.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  have h:=((mertens_product_log_tendsto hh).comp hfloor).mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hfloor.eventually_ge_atTop 2] with z hz
  have hlog:log (⌊z / 2⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊z / 2⌋₊ by omega))).ne'
  dsimp only [Function.comp_def]
  field_simp
end
end TwinH2.Iwaniec
end
/- MathlibNt.SieveTheory.LinearSieve.FiniteWeights -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def IsUpperMoebiusOn (P:ℕ) (muPlus:ℕ → ℝ):Prop :=
  ∀ n:ℕ,n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors,muPlus d
theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n:ℕ}
    (hn:Squarefree n) (f:ℕ → ℝ) :
    ∑ d ∈ n.divisors,f d =
      ∑ s ∈ n.primeFactors.powerset,f (s.prod id):=by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn,Nat.factors_eq,
    List.toFinset_coe,Nat.toFinset_factors,Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f:=f) hn.ne_zero)
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LinearSieve.RosserChains -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def UpperRosserAdmissibleSet (D:ℕ) (s:Finset ℕ):Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def UpperRosserAdmissible (D d:ℕ):Prop :=
  UpperRosserAdmissibleSet D d.primeFactors
noncomputable def upperRosserSetWeight (D:ℕ) (s:Finset ℕ):ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
def UpperRosserBoundarySet (D q:ℕ) (s:Finset ℕ):Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
noncomputable def upperRosserSetDensitySum
    (nu:ℕ → ℝ) (D:ℕ) (P:Finset ℕ):ℝ :=
  ∑ s ∈ P.powerset,upperRosserSetWeight D s * ∏ p ∈ s,nu p
private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q:ℕ} {s:Finset ℕ} (hqs:q ∉ s)
    (hqmin : ∀ p ∈ s,q ≤ p) (hs:UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s):=by
  intro p hp hcard
  obtain hp_eq | hp_s:=Finset.mem_insert.mp hp
  · subst p
    have hfilter:(insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s:=Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven:Even (insert q s).card:=by
      rw [Finset.card_insert_of_notMem hqs,Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q:=by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter:(insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r):=by
      simp [Finset.filter_insert,hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem upperRosserAdmissibleSet_of_insert_min
    {D q:ℕ} {s:Finset ℕ} (hqs:q ∉ s)
    (hqmin : ∀ p ∈ s,q ≤ p)
    (hs:UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s:=by
  intro p hp hcard
  have hpq : ¬p ≤ q:=by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter:(insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r):=by
    simp [Finset.filter_insert,hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q:ℕ} {s:Finset ℕ} (hqs:q ∉ s) (hqprime:q.Prime)
    (hqD:q < D) (hqmin : ∀ p ∈ s,q ≤ p)
    (hs:UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D:=by
  by_cases hs0:s = ∅
  · subst s
    simpa using hqD
  · have hsne:s.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hs0
    let p:=s.min' hsne
    have hp:p ∈ s:=Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s,p ≤ r:=fun r hr ↦ Finset.min'_le s r hr
    have hfilter:s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest:=hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2:q ≤ p ^ 2:=by
      calc
        q ≤ p:=hqmin p hp
        _ ≤ p * p:=Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2:=by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q:ℕ} {s:Finset ℕ} (hqs:q ∉ s) (hqprime:q.Prime)
    (hqD:q < D) (hqmin : ∀ p ∈ s,q ≤ p) (nuq:ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0:=by
  have hcard:(insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven:Even s.card
    · have hodd : ¬Even (insert q s).card:=by
        rw [hcard,Nat.even_add_one]
        exact not_not_intro heven
      have hsD:(∏ p ∈ s,p) < D:=by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD:(∏ p ∈ insert q s,p) < D:=by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight,UpperRosserBoundarySet,hsD,hbase.2,
          heven,hinsD,hins.2,hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s,p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)):=by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight,UpperRosserBoundarySet,hsD,hbase.2,
          heven,hins']
    · have hinsEven:Even (insert q s).card:=by
        rw [hcard,Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD:(∏ p ∈ s,p) < D:=by
        simpa only [id_eq] using hbase.1
      have hinsD:(∏ p ∈ insert q s,p) < D:=by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight,UpperRosserBoundarySet,hsD,hbase.2,
        heven,hinsD,hins.2,hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)):=by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s,p) < D ∧ UpperRosserAdmissibleSet D s):=by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s,p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)):=by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight,UpperRosserBoundarySet,hbase',hins']
private theorem upperRosserSetWeight_pair_nonneg
    {D q:ℕ} {s:Finset ℕ} (hqs:q ∉ s) (hqprime:q.Prime)
    (hqD:q < D) (hqmin : ∀ p ∈ s,q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s):=by
  have hpair:=upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1:ℝ)
  simp only [one_mul,sub_self,zero_mul,zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num
private theorem sum_upperRosserSetWeight_nonneg
    {D:ℕ} {S:Finset ℕ} (hS:S.Nonempty)
    (hprime : ∀ p ∈ S,p.Prime) (hD : ∀ p ∈ S,p < D) :
    0 ≤ ∑ s ∈ S.powerset,upperRosserSetWeight D s:=by
  let q:=S.min' hS
  let T:=S.erase q
  have hqS:q ∈ S:=Finset.min'_mem S hS
  have hqT:q ∉ T:=by simp [T]
  have hST:insert q T = S:=Finset.insert_erase hqS
  have hdis:Disjoint T.powerset (T.powerset.image (insert q)):=by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot:q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset:Set (Finset ℕ)):=by
    intro s hs u hu hsu
    have hqs:q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu:q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq:=congrArg (fun v:Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert,hqs,hqu] using heq
  rw [← hST,Finset.powerset_insert,Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT:s ⊆ T:=Finset.mem_powerset.mp hs
  have hqs:q ∉ s:=fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
noncomputable def upperRosserWeight (P D d:ℕ):ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem upperRosserWeight_prod_eq_setWeight {P D:ℕ}
    (hP:Squarefree P) {s:Finset ℕ} (hsub:s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s:=by
  have hprime : ∀ p ∈ s,p.Prime:=fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv:s.prod id ∈ P.divisors:=by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf:(s.prod id).primeFactors = s:=by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv,true_and]
theorem mainSum_upperRosserWeight_eq_setDensitySum
    (S:BoundingSieve) (D:ℕ) :
    S.mainSum (upperRosserWeight S.prodPrimes D) =
      upperRosserSetDensitySum S.nu D S.prodPrimes.primeFactors:=by
  unfold BoundingSieve.mainSum upperRosserSetDensitySum
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset S.prodPrimes_squarefree]
  apply Finset.sum_congr rfl
  intro s hs
  have hsub:s ⊆ S.prodPrimes.primeFactors :=
    Finset.mem_powerset.mp hs
  have hprime : ∀ p ∈ s,p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv:s.prod id ∣ S.prodPrimes:=by
    rw [← Nat.prod_primeFactors_of_squarefree S.prodPrimes_squarefree]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s S.prodPrimes.primeFactors id hsub
  have hpf:(s.prod id).primeFactors = s:=by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperRosserWeight_prod_eq_setWeight S.prodPrimes_squarefree hsub,
    ← S.prod_primeFactors_nu hdiv,hpf]
def IsUpperRosserCertificate (P D:ℕ):Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)
theorem upperRosserWeight_certificate {P D:ℕ} (hP:Squarefree P)
    (hP0:P ≠ 0) (hD1:1 < D) (hD : ∀ p ∈ P.primeFactors,p < D) :
    IsUpperRosserCertificate P D:=by
  intro n hn
  have hnSquarefree:Squarefree n:=Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1:n = 1
  · subst n
    simp [upperRosserWeight,UpperRosserAdmissible,
      UpperRosserAdmissibleSet,hP0,hD1]
  · rw [if_neg hn1]
    have hnFactors:n.primeFactors.Nonempty:=by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub:n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset,upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id):=by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
theorem primeProduct_squarefree (B:Finset ℕ)
    (hB : ∀ p ∈ B,p.Prime):Squarefree (B.prod id):=by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hB p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hB p hp) (hB q hq)).mpr hpq)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFParameters -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Finset
open scoped Classical
theorem log_ceil_rpow_bounds {D ε:ℝ} (hD:2 ≤ D)
    (hlarge:Real.log 2 ≤ ε * Real.log D) :
    ε * Real.log D ≤ Real.log (⌈D ^ ε⌉₊ : ℝ) ∧
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ 2 * (ε * Real.log D):=by
  have hD0:0 < D:=by linarith
  have hL0:0 < D ^ ε:=Real.rpow_pos_of_pos hD0 ε
  have hlogL:Real.log (D ^ ε) = ε * Real.log D:=Real.log_rpow hD0 ε
  have hL2:2 ≤ D ^ ε:=by
    apply (Real.log_le_log_iff (by norm_num) hL0).mp
    simpa only [hlogL] using hlarge
  have hR0:0 < (⌈D ^ ε⌉₊ : ℝ):=hL0.trans_le (Nat.le_ceil _)
  have hR2:(⌈D ^ ε⌉₊ : ℝ) ≤ (D ^ ε) ^ 2:=by
    have hc:=Nat.ceil_lt_add_one hL0.le
    nlinarith
  constructor
  · rw [← hlogL]
    exact Real.log_le_log hL0 (Nat.le_ceil _)
  · calc
      Real.log (⌈D ^ ε⌉₊ : ℝ) ≤ Real.log ((D ^ ε) ^ 2) :=
        Real.log_le_log hR0 hR2
      _ = 2 * (ε * Real.log D):=by rw [Real.log_pow,hlogL]; norm_num
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x:ℕ):ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p:ℝ))
section
theorem mertens_second_theorem (hh:RoughInput.Facts) :
    ∃ B₁:ℝ, ∃ C:ℝ,
      ∀ x:ℕ,2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  RoughInput.second hh.products
end
private lemma log_one_sub_bound {t:ℝ} (ht0:0 < t) (htle:t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2:=by
  exact AnalyticNumberTheory.Mertens.abs_log_one_sub_add_le ht0 htle
private lemma goldbach_local_factor_pos {p:ℕ} (hp2:2 < p) :
    0 < 1 - 1 / ((p:ℝ) - 1):=by
  have hp3:(3:ℝ) ≤ p:=by exact_mod_cast hp2
  have hrec:1 / ((p:ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith
private lemma log_goldbach_inverse_factor_le {p:ℕ} (hp:p.Prime) (hp2:2 < p) :
    log (1 - 1 / ((p:ℝ) - 1))⁻¹ ≤
      1 / (p:ℝ) + 12 / (p:ℝ) ^ 2:=by
  have hp3:3 ≤ p:=by omega
  have hpm1:0 < (p:ℝ) - 1:=by
    have:(3:ℝ) ≤ p:=by exact_mod_cast hp3
    linarith
  have ht:0 < 1 / ((p:ℝ) - 1):=div_pos one_pos hpm1
  have htle:1 / ((p:ℝ) - 1) ≤ 1 / 2:=by
    apply one_div_le_one_div_of_le (by norm_num)
    have:(2:ℝ) ≤ (p:ℝ) - 1:=by
      have hp3r:(3:ℝ) ≤ p:=by exact_mod_cast hp3
      linarith
    linarith
  have hlocal:=log_one_sub_bound ht htle
  have hlog :
      log (1 - 1 / ((p:ℝ) - 1))⁻¹ ≤
        1 / ((p:ℝ) - 1) + 2 * (1 / ((p:ℝ) - 1)) ^ 2:=by
    rw [Real.log_inv]
    have:=(abs_le.mp hlocal).1
    nlinarith
  have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hpm1ne:(p:ℝ) - 1 ≠ 0:=ne_of_gt hpm1
  have hmain :
      1 / ((p:ℝ) - 1) + 2 * (1 / ((p:ℝ) - 1)) ^ 2 ≤
        1 / (p:ℝ) + 12 / (p:ℝ) ^ 2:=by
    have hp3r:(3:ℝ) ≤ p:=by exact_mod_cast hp3
    field_simp [hp0,hpm1ne]
    nlinarith [sq_nonneg ((p:ℝ) - 3)]
  exact hlog.trans hmain
section
theorem exists_log_goldbach_inverse_interval_bound (hh:RoughInput.Facts) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ k n:ℕ,2 ≤ k → k ≤ n →
      ∀ s:Finset ℕ,
        (∀ p ∈ s,p.Prime ∧ k < p ∧ p ≤ n) →
        log (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) ≤
          log (log n / log k) + (2 * C + 24) / log k:=by
  obtain ⟨B,C,hM⟩:=mertens_second_theorem hh
  have hlog2:0 < log 2:=Real.log_pos (by norm_num)
  have hC:0 ≤ C:=by
    have h:=hM 2 (by norm_num)
    have:0 ≤ C / log 2:=le_trans (abs_nonneg _) h
    simpa using (le_div_iff₀ hlog2).mp this
  refine ⟨C,hC, ?_⟩
  intro k n hk hkn s hs
  have hk1:(1:ℝ) < k:=by exact_mod_cast (by omega:1 < k)
  have hlogk:0 < log k:=Real.log_pos hk1
  have hn2:2 ≤ n:=le_trans hk hkn
  have hn1:(1:ℝ) < n:=by exact_mod_cast (by omega:1 < n)
  have hlogn:0 < log n:=Real.log_pos hn1
  let T:=(Finset.Ioo k (n + 1)).filter Nat.Prime
  have hsub:s ⊆ T:=by
    intro p hp
    rcases hs p hp with ⟨hpp,hkp,hpn⟩
    simp only [T,Finset.mem_filter,Finset.mem_Ioo]
    exact ⟨⟨hkp,by omega⟩,hpp⟩
  have hlogprod :
      log (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) =
        ∑ p ∈ s,log (1 - 1 / ((p:ℝ) - 1))⁻¹:=by
    apply Real.log_prod
    intro p hp
    exact (inv_pos.mpr (goldbach_local_factor_pos
      (lt_of_le_of_lt hk (hs p hp).2.1))).ne'
  have hlocal :
      (∑ p ∈ s,log (1 - 1 / ((p:ℝ) - 1))⁻¹) ≤
        (∑ p ∈ s,(1 / (p:ℝ) + 12 / (p:ℝ) ^ 2)):=by
    apply Finset.sum_le_sum
    intro p hp
    exact log_goldbach_inverse_factor_le (hs p hp).1
      (lt_of_le_of_lt hk (hs p hp).2.1)
  have hrecip :
      (∑ p ∈ s,1 / (p:ℝ)) ≤
        primeReciprocalSum n - primeReciprocalSum k:=by
    have hT :
        (∑ p ∈ T,1 / (p:ℝ)) =
          primeReciprocalSum n - primeReciprocalSum k:=by
      let Pn:=(Finset.range (n + 1)).filter Nat.Prime
      let Pk:=(Finset.range (k + 1)).filter Nat.Prime
      have hPk:Pk ⊆ Pn:=by
        intro p hp
        simp only [Pk,Pn,Finset.mem_filter,Finset.mem_range] at hp ⊢
        exact ⟨by omega,hp.2⟩
      have hTdiff:T = Pn \ Pk:=by
        ext p
        simp only [T,Pn,Pk,Finset.mem_filter,Finset.mem_Ioo,
          Finset.mem_sdiff,Finset.mem_range]
        constructor
        · rintro ⟨⟨hkp,hpn⟩,hp⟩
          exact ⟨⟨hpn,hp⟩,by
            intro hpk
            omega⟩
        · rintro ⟨⟨hpn,hp⟩,hnot⟩
          refine ⟨⟨?_, hpn⟩,hp⟩
          by_contra hkp
          apply hnot
          exact ⟨Nat.lt_succ_iff.mpr (le_of_not_gt hkp),hp⟩
      rw [hTdiff,Finset.sum_sdiff_eq_sub hPk]
      rfl
    calc
      (∑ p ∈ s,1 / (p:ℝ)) ≤ ∑ p ∈ T,1 / (p:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg zero_le_one (by positivity))
      _ = primeReciprocalSum n - primeReciprocalSum k:=hT
  have hMrecip :
      primeReciprocalSum n - primeReciprocalSum k ≤
        log (log n / log k) + 2 * C / log k:=by
    have hMn:=hM n hn2
    have hMk:=hM k hk
    have hupper :
        primeReciprocalSum n ≤ log (log n) + B + C / log n:=by
      linarith [(abs_le.mp hMn).2]
    have hlower :
        log (log k) + B - C / log k ≤ primeReciprocalSum k:=by
      linarith [(abs_le.mp hMk).1]
    have hCdiv:C / log n ≤ C / log k:=by
      apply div_le_div_of_nonneg_left hC hlogk
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkn)
    have hlogs :
        log (log n) - log (log k) = log (log n / log k):=by
      rw [← Real.log_div hlogn.ne' hlogk.ne']
    calc
      primeReciprocalSum n - primeReciprocalSum k ≤
          (log (log n) - log (log k)) + C / log n + C / log k:=by
        linarith
      _ ≤ log (log n / log k) + 2 * C / log k:=by
        rw [hlogs]
        have htwo:2 * C / log k = C / log k + C / log k:=by ring
        rw [htwo]
        linarith
  have hsq :
      (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤ 2 / (k:ℝ):=by
    calc
      (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤
          ∑ p ∈ Finset.Ioo k (n + 1),1 / (p:ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
          (fun p _ _ => by positivity)
      _ ≤ 2 / ((k:ℝ) + 1):=by
        simpa only [one_div] using (sum_Ioo_inv_sq_le (α:=ℝ) k (n + 1))
      _ ≤ 2 / (k:ℝ):=by
        apply div_le_div_of_nonneg_left (by norm_num)
        positivity
        linarith
  have hloginv:1 / (k:ℝ) ≤ 1 / log k:=by
    apply one_div_le_one_div_of_le hlogk
    have:=Real.log_le_sub_one_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk) :
      0 < (k:ℝ))
    linarith
  calc
    log (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) =
        ∑ p ∈ s,log (1 - 1 / ((p:ℝ) - 1))⁻¹:=hlogprod
    _ ≤ ∑ p ∈ s,(1 / (p:ℝ) + 12 / (p:ℝ) ^ 2):=hlocal
    _ = (∑ p ∈ s,1 / (p:ℝ)) + 12 * (∑ p ∈ s,1 / (p:ℝ) ^ 2):=by
      rw [Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (primeReciprocalSum n - primeReciprocalSum k) +
        12 * (2 / (k:ℝ)) :=
      add_le_add (hrecip) (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ ≤ log (log n / log k) + (2 * C + 24) / log k:=by
      have h24:24 / (k:ℝ) ≤ 24 / log k:=by
        calc
          24 / (k:ℝ) = 24 * (1 / (k:ℝ)):=by ring
          _ ≤ 24 * (1 / log k) :=
            mul_le_mul_of_nonneg_left hloginv (by norm_num)
          _ = 24 / log k:=by ring
      have htwentyfour:12 * (2 / (k:ℝ)) = 24 / (k:ℝ):=by ring
      calc
        (primeReciprocalSum n - primeReciprocalSum k) + 12 * (2 / (k:ℝ)) ≤
            log (log n / log k) + 2 * C / log k + 24 / log k:=by
              rw [htwentyfour]
              linarith
        _ = log (log n / log k) + (2 * C + 24) / log k:=by ring
end
section
theorem exists_goldbach_inverse_interval_bound (hh:RoughInput.Facts) :
    ∃ K:ℝ,1 < K ∧ ∀ s:Finset ℕ,
      (∀ p ∈ s,p.Prime ∧ 2 < p) →
      ∀ z₁ z₂:ℝ,2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s,z₁ ≤ (p:ℝ) ∧ (p:ℝ) < z₂) →
        (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) ≤
          log z₂ / log z₁ * (1 + K / log z₁):=by
  obtain ⟨C,hC,hinterval⟩:=exists_log_goldbach_inverse_interval_bound hh
  let A:ℝ:=2 * C + 24
  let D:ℝ:=2 * A + 2 * log 2
  let K:ℝ:=D * exp (D / log 2) + 2
  have hlog2:0 < log 2:=Real.log_pos (by norm_num)
  have hA:0 ≤ A:=by dsimp [A]; linarith only [hC]
  have hD:0 < D:=by dsimp [D]; positivity
  have hK:1 < K:=by
    have:0 < D * exp (D / log 2):=mul_pos hD (Real.exp_pos _)
    dsimp [K]
    linarith only [this]
  refine ⟨K,hK, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hsinterval
  have hz₁pos:0 < z₁:=by linarith only [hz₁]
  have hz₂pos:0 < z₂:=hz₁pos.trans_le hz₁₂
  have hlogz₁:0 < log z₁:=Real.log_pos (by linarith only [hz₁])
  have hlogz₁₂:log z₁ ≤ log z₂:=Real.log_le_log hz₁pos hz₁₂
  have hlogz₂:0 < log z₂:=hlogz₁.trans_le hlogz₁₂
  have hratio_pos:0 < log z₂ / log z₁:=div_pos hlogz₂ hlogz₁
  let k:ℕ:=max 2 (Nat.ceil z₁ - 1)
  let n:ℕ:=max k (Nat.floor z₂)
  have hk2:2 ≤ k:=le_max_left _ _
  have hkpos:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by omega)
  have hceil1:1 ≤ Nat.ceil z₁:=by
    have:=Nat.le_ceil z₁
    by_contra h
    have:Nat.ceil z₁ = 0:=by omega
    simp only [this,Nat.cast_zero] at *
    linarith
  have hpredcast:((Nat.ceil z₁ - 1:ℕ):ℝ) = (Nat.ceil z₁:ℝ) - 1:=by
    rw [Nat.cast_sub hceil1,Nat.cast_one]
  have hklez₁:(k:ℝ) ≤ z₁:=by
    dsimp [k]
    rw [Nat.cast_max,max_le_iff,hpredcast]
    exact ⟨hz₁,by linarith only [Nat.ceil_lt_add_one hz₁pos.le]⟩
  have hz₁lek:z₁ ≤ (k:ℝ) + 1:=by
    have hpred:(Nat.ceil z₁:ℝ) - 1 ≤ (k:ℝ):=by
      rw [← hpredcast]
      exact_mod_cast (le_max_right 2 (Nat.ceil z₁ - 1))
    linarith [Nat.le_ceil z₁]
  have hkhalf:z₁ / 2 ≤ (k:ℝ):=by
    have:(2:ℝ) ≤ k:=by exact_mod_cast hk2
    linarith only [this,hz₁lek]
  have hnlez₂:(n:ℝ) ≤ z₂:=by
    dsimp [n]
    rw [Nat.cast_max,max_le_iff]
    exact ⟨hklez₁.trans hz₁₂,Nat.floor_le hz₂pos.le⟩
  have hkn:k ≤ n:=le_max_left _ _
  have hlogk:0 < log (k:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn:0 < log (n:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbound:=hinterval k n hk2 hkn s (by
    intro p hp
    refine ⟨(hs p hp).1, ?_, ?_⟩
    · have hceil:Nat.ceil z₁ ≤ p:=Nat.ceil_le.mpr (hsinterval p hp).1
      have hp2:=(hs p hp).2
      dsimp [k]
      omega
    · exact (Nat.le_floor (hsinterval p hp).2.le).trans (le_max_right _ _))
  have hlogk_half:log z₁ / 2 ≤ log (k:ℝ):=by
    have hk2r:(2:ℝ) ≤ k:=by exact_mod_cast hk2
    have hz₁sq:z₁ ≤ (k:ℝ) ^ 2:=by nlinarith only [hk2r,hz₁lek]
    have h:=Real.log_le_log hz₁pos hz₁sq
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hlogk_lower:log z₁ - log 2 ≤ log (k:ℝ):=by
    calc
      log z₁ - log 2 = log (z₁ / 2) :=
        (Real.log_div hz₁pos.ne' (by norm_num)).symm
      _ ≤ log (k:ℝ):=Real.log_le_log (by positivity) hkhalf
  have hAdiv:A / log (k:ℝ) ≤ 2 * A / log z₁:=by
    apply (div_le_div_iff₀ hlogk hlogz₁).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hA]
  have hlogratio:log (log z₁ / log (k:ℝ)) ≤ 2 * log 2 / log z₁:=by
    calc
      log (log z₁ / log (k:ℝ)) ≤ log z₁ / log (k:ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogz₁ hlogk)
      _ = (log z₁ - log (k:ℝ)) / log (k:ℝ):=by field_simp
      _ ≤ log 2 / log (k:ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlogk_lower]) hlogk.le
      _ ≤ 2 * log 2 / log z₁:=by
        apply (div_le_div_iff₀ hlogk hlogz₁).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hlog2.le]
  have hinner:log (log (n:ℝ) / log (k:ℝ)) ≤
      log (log z₂ / log (k:ℝ)) :=
    Real.log_le_log (div_pos hlogn hlogk)
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hnlez₂) hlogk.le)
  have hsplit:log (log z₂ / log (k:ℝ)) =
      log (log z₂ / log z₁) + log (log z₁ / log (k:ℝ)):=by
    rw [Real.log_div hlogz₂.ne' hlogk.ne',
      Real.log_div hlogz₂.ne' hlogz₁.ne',Real.log_div hlogz₁.ne' hlogk.ne']
    ring
  have hlogprod:log (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) ≤
      log (log z₂ / log z₁) + D / log z₁:=by
    calc
      log (∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹) ≤
          log (log (n:ℝ) / log (k:ℝ)) + A / log (k:ℝ):=hbound
      _ ≤ log (log z₂ / log (k:ℝ)) + 2 * A / log z₁ :=
        add_le_add hinner hAdiv
      _ ≤ log (log z₂ / log z₁) +
          (2 * log 2 / log z₁ + 2 * A / log z₁):=by
        rw [hsplit]
        linarith only [hlogratio]
      _ = log (log z₂ / log z₁) + D / log z₁:=by dsimp [D]; ring
  have hx:0 ≤ D / log z₁:=by positivity
  have hxupper:D / log z₁ ≤ D / log 2 :=
    div_le_div_of_nonneg_left hD.le hlog2
      (Real.log_le_log (by norm_num) hz₁)
  have hexp:exp (D / log z₁) ≤ 1 + K / log z₁:=by
    have htangent:=mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(D / log z₁))) (Real.exp_pos (D / log z₁)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at htangent
    have hmul:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxupper) hx
    calc
      exp (D / log z₁) ≤ 1 + (D / log z₁) * exp (D / log 2):=by
        nlinarith only [htangent,hmul]
      _ ≤ 1 + K / log z₁:=by
        have hKdiv:K / log z₁ =
            (D / log z₁) * exp (D / log 2) + 2 / log z₁:=by
          dsimp only [K]
          ring
        rw [hKdiv]
        have hslack:0 ≤ (2:ℝ) / log z₁:=by positivity
        linarith only [hslack]
  have hprodpos:0 < ∏ p ∈ s,(1 - 1 / ((p:ℝ) - 1))⁻¹ :=
    Finset.prod_pos (fun p hp => inv_pos.mpr (goldbach_local_factor_pos (hs p hp).2))
  have hprodexp:=Real.exp_le_exp.mpr hlogprod
  rw [Real.exp_log hprodpos,Real.exp_add,Real.exp_log hratio_pos] at hprodexp
  exact hprodexp.trans (mul_le_mul_of_nonneg_left hexp hratio_pos.le)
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
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p:ℕ):ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
private def oddFactor (p:ℕ):ℝ:=1 - 1 / ((p:ℝ)-1)
def twinPartial (n:ℕ):ℝ := ∏ p ∈ range (n+1),twinFactor p
private def oddPartial (n:ℕ):ℝ := ∏ p ∈ (primesUpTo n).erase 2,oddFactor p
private theorem two_lt_of_mem_oddPrimes {n p:ℕ} (hp:p ∈ (primesUpTo n).erase 2) :
    2 < p:=by
  obtain ⟨hne,hprime⟩:=mem_erase.mp hp
  exact lt_of_le_of_ne (mem_primesUpTo.mp hprime).1.two_le (Ne.symm hne)
private theorem oddFactor_bounds {p:ℕ} (hp:2 < p) :
    0 ≤ oddFactor p ∧ oddFactor p ≤ 1:=by
  have h:(2:ℝ) < p:=by exact_mod_cast hp
  have hp1:1 ≤ (p:ℝ)-1:=by linarith
  have hpos:0 < (p:ℝ)-1:=by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hp1),
    sub_le_self _ (div_nonneg (by norm_num) hpos.le)⟩
theorem twinFactor_bounds (p:ℕ):0 ≤ twinFactor p ∧ twinFactor p ≤ 1:=by
  unfold twinFactor
  split_ifs with h
  · have hp:(2:ℝ) < p:=by exact_mod_cast h.2
    have hpos:0 < (p:ℝ)-1:=by linarith
    have hden:1 ≤ ((p:ℝ)-1)^2:=by nlinarith [sq_nonneg ((p:ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem tendsto_twinPartial:Tendsto twinPartial atTop (𝓝 twinEulerConstant):=by
  let F:Finset ℕ → ℝ:=fun s => ∏ p ∈ s,twinFactor p
  have hmono:Antitone F:=fun _ _ h =>
    prod_le_prod_of_subset_of_le_one h
      (fun p _ => (twinFactor_bounds p).1) (fun p _ _ => (twinFactor_bounds p).2)
  have hbd:BddBelow (Set.range F):=by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun p _ => (twinFactor_bounds p).1
  have hp:HasProd twinFactor (⨅ s,F s):=tendsto_atTop_ciInf hmono hbd
  have hr:Tendsto (fun n:ℕ => range (n+1)) atTop atTop:=by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro p hps
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hps).trans hn))
  change Tendsto twinPartial atTop (𝓝 (∏' p,twinFactor p))
  rw [hp.tprod_eq]
  exact (tendsto_atTop_ciInf hmono hbd).comp hr
theorem twinPartial_eq_prime_product (n:ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2,(1 - 1 / ((p:ℝ)-1)^2):=by
  have hfilter:(range (n+1)).filter (fun p:ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2:=by
    ext p
    simp only [mem_filter,mem_range,mem_erase,mem_primesUpTo]
    constructor
    · rintro ⟨h₁,hp,h₂⟩
      exact ⟨by omega,hp,by omega⟩
    · rintro ⟨h₂,hp,h₁⟩
      have htwo:=hp.two_le
      exact ⟨by omega,hp,by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter,prod_filter]
private theorem oddPartial_factorization {n:ℕ} (hn:2 ≤ n) :
    oddPartial n = 2 * primeProduct n * twinPartial n:=by
  let S:=(primesUpTo n).erase 2
  have hS : ∀ p ∈ S,2 < p:=fun _ hp => two_lt_of_mem_oddPrimes hp
  have hbase:(∏ p ∈ S,(1 - 1 / (p:ℝ))) = 2 * primeProduct n:=by
    have h:=prod_erase_mul (primesUpTo n) (fun p:ℕ => 1 - 1 / (p:ℝ))
      (mem_primesUpTo.mpr ⟨Nat.prime_two,hn⟩)
    change (∏ p ∈ S,(1 - 1 / (p:ℝ))) * (1 - 1 / (2:ℝ)) = primeProduct n at h
    linarith
  unfold oddPartial oddFactor
  rw [odd_linear_product_factorization S hS,hbase,twinPartial_eq_prime_product]
theorem tendsto_log_div_log_double :
    Tendsto (fun z:ℝ => log z / log (2*z)) atTop (𝓝 1):=by
  have hzero:Tendsto (fun z:ℝ => log 2 / log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h:=(tendsto_const_nhds (x:=(1:ℝ))).div
    ((tendsto_const_nhds (x:=(1:ℝ))).add hzero) (by norm_num)
  change Tendsto (fun z:ℝ => 1 / (1 + log 2 / log z)) atTop (𝓝 (1 / (1+0))) at h
  simp only [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hlog:=log_pos hz
  have hlogs:0 < log 2 + log z:=add_pos (log_pos (by norm_num)) hlog
  rw [log_mul (by norm_num) (by linarith:z ≠ 0)]
  field_simp
  ring
section
theorem mertens_floor_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z:ℝ => primeProduct ⌊z⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))):=by
  have hd:Tendsto (fun z:ℝ => 2*z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h:=((mertens_floor_half_log_tendsto hh).comp hd).mul tendsto_log_div_log_double
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  have hlog:=log_pos (show 1 < 2*z by linarith)
  change primeProduct ⌊2*z/2⌋₊ * log (2*z) * (log z / log (2*z)) = _
  rw [show 2*z/2 = z by ring]
  field_simp
end
section
theorem oddDensity_log_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun z:ℝ => oddDensity z * log z) atTop
      (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))):=by
  have hfloor:Tendsto (fun z:ℝ => ⌊z⌋₊) atTop atTop:=tendsto_nat_floor_atTop
  have hhalf:Tendsto (fun z:ℝ => ⌊z/2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num:(0:ℝ) < 2))
  have hbelow :
      Tendsto (fun z:ℝ => oddPartial ⌊z⌋₊ * log z) atTop
        (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))):=by
    have h:=((mertens_floor_log_tendsto hh).mul (tendsto_twinPartial.comp hfloor)).const_mul 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
    rw [oddPartial_factorization (Nat.le_floor hz)]
    simp only [Function.comp_apply]
    ring
  have habove :
      Tendsto (fun z:ℝ => oddPartial ⌊z/2⌋₊ * log z) atTop
        (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * TwinH2.twinEulerConstant))):=by
    have h:=((mertens_floor_half_log_tendsto hh).mul (tendsto_twinPartial.comp hhalf)).const_mul 2
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (4:ℝ)] with z hz
    rw [oddPartial_factorization (Nat.le_floor (by linarith:(2:ℝ) ≤ z/2))]
    simp only [Function.comp_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbelow habove ?_ ?_
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with z hz
    have hs:oddSievePrimes z ⊆ (primesUpTo ⌊z⌋₊).erase 2:=by
      intro p hp
      obtain ⟨hprime,htwo,hpz⟩:=mem_oddSievePrimes.mp hp
      exact mem_erase.mpr ⟨by omega,mem_primesUpTo.mpr ⟨hprime,Nat.le_floor hpz.le⟩⟩
    have hprod:oddPartial ⌊z⌋₊ ≤ oddDensity z :=
      prod_le_prod_of_subset_of_le_one hs
        (fun _ hp => (oddFactor_bounds (two_lt_of_mem_oddPrimes hp)).1)
        (fun _ hp _ => (oddFactor_bounds (two_lt_of_mem_oddPrimes hp)).2)
    exact mul_le_mul_of_nonneg_right hprod (log_nonneg (by linarith))
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with z hz
    have hs:(primesUpTo ⌊z/2⌋₊).erase 2 ⊆ oddSievePrimes z:=by
      intro p hp
      obtain ⟨hne,h₁⟩:=mem_erase.mp hp
      obtain ⟨hprime,hpN⟩:=mem_primesUpTo.mp h₁
      have hpN':(p:ℝ) ≤ (⌊z/2⌋₊ : ℝ):=by exact_mod_cast hpN
      have hfloor':=Nat.floor_le (by linarith:0 ≤ z/2)
      exact mem_oddSievePrimes.mpr
        ⟨hprime,lt_of_le_of_ne hprime.two_le (Ne.symm hne),by linarith⟩
    have hprod:oddDensity z ≤ oddPartial ⌊z/2⌋₊ :=
      prod_le_prod_of_subset_of_le_one hs
        (fun p hp => (oddFactor_bounds (mem_oddSievePrimes.mp hp).2.1).1)
        (fun p hp _ => (oddFactor_bounds (mem_oddSievePrimes.mp hp).2.1).2)
    exact mul_le_mul_of_nonneg_right hprod (log_nonneg (by linarith))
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
theorem prime_interval_card_eq {A B:ℝ} (hAB:A ≤ B) :
    (((Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime).card:ℝ) =
      (Nat.primeCounting ⌊B⌋₊ : ℝ) - (Nat.primeCounting ⌊A⌋₊ : ℝ):=by
  classical
  have hsub:Nat.primesLE ⌊A⌋₊ ⊆ Nat.primesLE ⌊B⌋₊ := by
    intro n hn
    obtain ⟨hnx,hnp⟩:=Nat.mem_primesLE.mp hn
    exact Nat.mem_primesLE.mpr ⟨hnx.trans (Nat.floor_mono hAB),hnp⟩
  have hs:(Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime = Nat.primesLE ⌊B⌋₊ \ Nat.primesLE ⌊A⌋₊ := by
    ext n
    simp only [mem_filter,mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨h₂,h₃⟩,fun ht => h₁.not_ge ht.1⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨lt_of_not_ge (fun h => h₃ ⟨h,h₂⟩),h₁⟩,h₂⟩
  rw [hs,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
theorem shellPrimes_card_eq {x:ℝ} (hx:0 ≤ x) :
    ((shellPrimes x).card:ℝ) =
      (Nat.primeCounting ⌊2*x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) :=
  prime_interval_card_eq (by linarith)
section
private theorem prime_prefix_log_div_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun x:ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * log x / x) atTop (𝓝 1) :=
  hh.pnt
end
section
theorem shellPrimes_log_div_tendsto (hh:RoughInput.Facts) :
    Tendsto (fun x:ℝ => ((shellPrimes x).card:ℝ) * log x / x) atTop (𝓝 1):=by
  have hd:Tendsto (fun x:ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hhigh:=((((prime_prefix_log_div_tendsto hh).comp hd).mul
    tendsto_log_div_log_double).const_mul 2)
  have h:=hhigh.sub (prime_prefix_log_div_tendsto hh)
  simp only [mul_one] at h
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hlog:=log_pos (show 1 < 2*x by linarith)
  rw [shellPrimes_card_eq (by linarith)]
  field_simp
  <;> ring
end
section
theorem shellPrimes_density_tendsto (hh:RoughInput.Facts) {z:ℝ → ℝ} {s:ℝ} (hz:Tendsto z atTop atTop)
    (hlog:Tendsto (fun x:ℝ => log x / log (z x)) atTop (𝓝 s)) :
    Tendsto (fun x:ℝ => ((shellPrimes x).card:ℝ) * oddDensity (z x) / countScale x)
      atTop (𝓝 (2 * (exp (-Real.eulerMascheroniConstant) * twinEulerConstant) * s)):=by
  have h:=((shellPrimes_log_div_tendsto hh).mul ((oddDensity_log_tendsto hh).comp hz)).mul hlog
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),hz.eventually_gt_atTop 1] with x hx hz'
  have hxlog:=log_pos hx
  have hzlog:=log_pos hz'
  simp only [Function.comp_apply,countScale]
  field_simp
end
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
def markedPrimeBand (x a b:ℝ):Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
theorem mem_markedPrimeBand {q:ℕ} {x a b:ℝ} (hx:0 ≤ x) :
    q ∈ markedPrimeBand x a b ↔ x^a < (q:ℝ) ∧ (q:ℝ) ≤ x^b ∧ q.Prime:=by
  rw [markedPrimeBand,mem_filter,mem_Ioc,Nat.floor_lt (rpow_nonneg hx _),
    Nat.le_floor_iff (rpow_nonneg hx _),and_assoc]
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
theorem tendsto_markedBand_totient (hh:RoughInput.Facts) {a b:ℝ} (ha:0 < a) (hab:a < b) :
    Tendsto (fun x:ℝ => ∑ q ∈ markedPrimeBand x a b,1/(q.totient:ℝ))
      atTop (𝓝 (log (b/a))) :=
  hh.mass a b ha hab
end
end
end H1Transfer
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
/-! Recombine bounded upper-sieve coefficients into one odd modulus sum. -/

namespace H1UpperEndpoint

noncomputable section

open Filter Finset Real
open scoped BigOperators Classical Interval Topology

private def shell (x:ℝ):Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

private def sift (x:ℝ) (q M:ℕ):ℝ :=
  ∑ p ∈ (shell x).filter (fun p => q ∣ p+2),if ((p+2)/q).Coprime M then 1 else 0

private def scale (x:ℝ):ℝ:=x/(log x)^2

private def countDvd (x:ℝ) (d:ℕ):ℝ :=
  ∑ p ∈ shell x,if (p+2)%d=0 then 1 else 0

private def discrepancy (x:ℝ) (d:ℕ):ℝ :=
  countDvd x d - (shell x).card/(d.totient:ℝ)

private def moduli (x:ℝ):Finset ℕ :=
  (Icc 1 ⌊x^(49/100:ℝ)⌋₊).filter (fun d => d.Coprime 2)

private theorem sift_mono {x:ℝ} {q M N:ℕ} (hMN:M ∣ N) :
    sift x q N ≤ sift x q M:=by
  unfold sift
  apply sum_le_sum
  intro p _
  by_cases hc:((p+2)/q).Coprime N
  · rw [if_pos hc,if_pos (hc.of_dvd_right hMN)]
  · rw [if_neg hc]
    split <;> norm_num

private theorem gcd_divisors {M:ℕ} (hM:M ≠ 0) (n:ℕ) :
    (n.gcd M).divisors = M.divisors.filter (· ∣ n):=by
  have hg:n.gcd M ≠ 0:=by
    intro h
    have hd:=Nat.gcd_dvd_right n M
    rw [h,Nat.zero_dvd] at hd
    exact hM hd
  ext d
  simp [mem_filter,Nat.mem_divisors,hM,hg,Nat.dvd_gcd_iff,and_comm]

private theorem sift_le_weight {M:ℕ} (hM:M ≠ 0) (w:ℕ → ℝ)
    (hcert : ∀ n:ℕ,n ∣ M → (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors,w d)
    (x:ℝ) (q:ℕ) :
    sift x q M ≤ ∑ d ∈ M.divisors,w d * countDvd x (q*d):=by
  unfold sift countDvd
  calc
    _ ≤ ∑ p ∈ (shell x).filter (fun p => q ∣ p+2),
        ∑ d ∈ M.divisors,if d ∣ (p+2)/q then w d else 0:=by
      apply sum_le_sum
      intro p _
      let n:=(p+2)/q
      change (if n.gcd M = 1 then (1:ℝ) else 0) ≤ _
      rw [← sum_filter, ← gcd_divisors hM n]
      exact hcert _ (Nat.gcd_dvd_right n M)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum,sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hq:q ∣ p+2
      · have he:d ∣ (p+2)/q ↔ q*d ∣ p+2:=by
          rw [Nat.dvd_div_iff_mul_dvd hq,mul_comm]
        simp [hq,he, ← Nat.dvd_iff_mod_eq_zero,mul_ite]
      · have hn : ¬q*d ∣ p+2:=fun h => hq ((dvd_mul_right q d).trans h)
        simp [hq,hn, ← Nat.dvd_iff_mod_eq_zero]

private theorem weight_sum_formula (x:ℝ) (S E:Finset ℕ) (w:ℕ → ℝ)
    (hcop : ∀ q ∈ S, ∀ d ∈ E,q.Coprime d) :
    (∑ q ∈ S, ∑ d ∈ E,w d * countDvd x (q*d)) =
      (((shell x).card:ℝ)*(∑ q ∈ S,1/(q.totient:ℝ))) *
        (∑ d ∈ E,w d/(d.totient:ℝ)) +
      ∑ d ∈ E,w d*(∑ q ∈ S,discrepancy x (q*d)):=by
  let A:=((shell x).card:ℝ)*(∑ q ∈ S,1/(q.totient:ℝ))
  have hc d (hd:d ∈ E) : ∑ q ∈ S,countDvd x (q*d) =
      A/(d.totient:ℝ) + ∑ q ∈ S,discrepancy x (q*d):=by
    dsimp [A]
    rw [mul_sum,sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [discrepancy,Nat.totient_mul (hcop q hq d hd),Nat.cast_mul]
    ring
  rw [sum_comm]
  calc
    _ = ∑ d ∈ E,w d*(A/(d.totient:ℝ) + ∑ q ∈ S,discrepancy x (q*d)):=by
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum,hc d hd]
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      ring

private theorem product_injective {S E:Finset ℕ} (hp : ∀ q ∈ S,q.Prime)
    (hpos : ∀ d ∈ E,0 < d) (hlt : ∀ q ∈ S, ∀ d ∈ E,d < q) :
    Set.InjOn (fun p:ℕ × ℕ => p.1*p.2) ↑(S ×ˢ E):=by
  rintro ⟨q,d⟩ hqd ⟨r,e⟩ hre h
  obtain ⟨hq,hd⟩:=mem_product.mp hqd
  obtain ⟨hr,he⟩:=mem_product.mp hre
  change q*d = r*e at h
  have hqdiv:q ∣ r*e:=h ▸ dvd_mul_right q d
  rcases (hp q hq).dvd_mul.mp hqdiv with hqr | hqe
  · have hqr':q = r:=((Nat.dvd_prime (hp r hr)).mp hqr).resolve_left (hp q hq).ne_one
    subst r
    have hde:d = e:=Nat.eq_of_mul_eq_mul_left (hp q hq).pos h
    subst e
    rfl
  · exact ((hlt q hq e he).not_ge (Nat.le_of_dvd (hpos e he) hqe)).elim

private theorem box_discrepancy {x r:ℝ} {S E:Finset ℕ} (w:ℕ → ℝ)
    (hw : ∀ d ∈ E, |w d| ≤ 1) (hp : ∀ q ∈ S,q.Prime)
    (hpos : ∀ d ∈ E,0 < d) (hlt : ∀ q ∈ S, ∀ d ∈ E,d < q)
    (hmod : ∀ q ∈ S, ∀ d ∈ E,q*d ∈ moduli x)
    (hb : ∀ v:ArithmeticFunction ℝ,(∀ n, |v n| ≤ 1) →
      |∑ m ∈ moduli x,v m * discrepancy x m| ≤ r * scale x) :
    |∑ d ∈ E,w d*(∑ q ∈ S,discrepancy x (q*d))| ≤ r * scale x:=by
  let T:=S ×ˢ E
  let m (p:ℕ × ℕ):=p.1*p.2
  let fiber (n:ℕ):=T.filter (fun p => m p = n)
  have hmap : ∀ p ∈ T,m p ∈ moduli x:=by
    intro p hpT
    obtain ⟨h₁,h₂⟩:=mem_product.mp hpT
    exact hmod p.1 h₁ p.2 h₂
  have hinj:Set.InjOn m ↑T:=product_injective hp hpos hlt
  have hzero:fiber 0 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpT,hp0⟩:=mem_filter.mp hp
    have hm:m p ∈ moduli x:=hmap p hpT
    rw [hp0] at hm
    have hbad:=(mem_Icc.mp (mem_filter.mp hm).1).1
    omega
  let v:ArithmeticFunction ℝ :=
    ⟨fun n => ∑ p ∈ fiber n,w p.2,by simp [hzero]⟩
  have hv (n:ℕ) : |v n| ≤ 1:=by
    change |∑ p ∈ fiber n,w p.2| ≤ 1
    by_cases hf:(fiber n).Nonempty
    · obtain ⟨p,hp⟩:=hf
      have hf':fiber n = {p}:=by
        ext a
        constructor
        · intro ha
          exact mem_singleton.mpr (hinj (mem_filter.mp ha).1 (mem_filter.mp hp).1
            ((mem_filter.mp ha).2.trans (mem_filter.mp hp).2.symm))
        · intro ha
          rcases mem_singleton.mp ha with rfl
          exact hp
      rw [hf',sum_singleton]
      exact hw p.2 (mem_product.mp (mem_filter.mp hp).1).2
    · rw [not_nonempty_iff_eq_empty.mp hf,sum_empty,abs_zero]
      norm_num
  have he:(∑ d ∈ E,w d*(∑ q ∈ S,discrepancy x (q*d))) =
      ∑ a ∈ T,w a.2*discrepancy x (m a):=by
    simp_rw [mul_sum]
    rw [sum_comm,sum_product]
  rw [he]
  have hsum:(∑ n ∈ moduli x,v n*discrepancy x n) =
      ∑ a ∈ T,w a.2*discrepancy x (m a):=by
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun n _ => ?_
    change ((∑ p ∈ fiber n,w p.2) * discrepancy x n) = _
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]
  exact hsum ▸ hb v hv

open TwinH2 TwinH2.Iwaniec H1ShellCounts H1Transfer H1Tail
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private def oddNu:ArithmeticFunction ℝ :=
  ⟨fun d => (d.totient:ℝ)⁻¹,by simp⟩

private theorem oddNu_mul:oddNu.IsMultiplicative:=by
  constructor
  · simp [oddNu]
  · intro m n h
    change ((m*n).totient:ℝ)⁻¹ = (m.totient:ℝ)⁻¹ * (n.totient:ℝ)⁻¹
    rw [Nat.totient_mul h,Nat.cast_mul,mul_inv]

private theorem oddNu_prime {p:ℕ} (hp:p.Prime):oddNu p = 1/((p:ℝ)-1):=by
  change (p.totient:ℝ)⁻¹ = _
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,one_div]

private theorem oddNu_bounds {p:ℕ} (hp:p.Prime) (hp2:2 < p):0 < oddNu p ∧ oddNu p < 1:=by
  rw [oddNu_prime hp]
  have h:(2:ℝ) < p:=by exact_mod_cast hp2
  constructor
  · exact div_pos one_pos (by linarith)
  · apply (div_lt_iff₀ (by linarith:0 < (p:ℝ)-1)).mpr
    linarith

private theorem odd_primes_squarefree (z:ℝ):Squarefree ((oddSievePrimes z).prod id) :=
  primeProduct_squarefree _ (fun _ hp => (mem_oddSievePrimes.mp hp).1)

private theorem odd_prime_factors (z:ℝ):((oddSievePrimes z).prod id).primeFactors = oddSievePrimes z :=
  Nat.primeFactors_prod (fun _ hp => (mem_oddSievePrimes.mp hp).1)

private def densitySieve (z:ℝ):BoundingSieve where
  support := ∅
  prodPrimes:=(oddSievePrimes z).prod id
  prodPrimes_squarefree:=odd_primes_squarefree z
  weights:=fun _ => 0
  weights_nonneg:=fun _ => le_rfl
  totalMass:=0
  nu:=oddNu
  nu_mult:=oddNu_mul
  nu_pos_of_prime:=by
    intro p hp hpd
    have hmem:p ∈ oddSievePrimes z:=by
      rw [← odd_prime_factors z]
      exact Nat.mem_primeFactors.mpr ⟨hp,hpd,(odd_primes_squarefree z).ne_zero⟩
    exact (oddNu_bounds hp (mem_oddSievePrimes.mp hmem).2.1).1
  nu_lt_one_of_prime:=by
    intro p hp hpd
    have hmem:p ∈ oddSievePrimes z:=by
      rw [← odd_prime_factors z]
      exact Nat.mem_primeFactors.mpr ⟨hp,hpd,(odd_primes_squarefree z).ne_zero⟩
    exact (oddNu_bounds hp (mem_oddSievePrimes.mp hmem).2.1).2

private theorem density_euler (z:ℝ) :
    (∏ p ∈ (densitySieve z).prodPrimes.primeFactors.filter (fun p:ℕ => (p:ℝ) < z),
      (1-(densitySieve z).nu p)) = oddDensity z:=by
  change (∏ p ∈ (((oddSievePrimes z).prod id).primeFactors).filter (fun p:ℕ => (p:ℝ) < z),
      (1-oddNu p)) = _
  rw [odd_prime_factors z,filter_eq_self.mpr (fun p hp => (mem_oddSievePrimes.mp hp).2.2)]
  apply prod_congr rfl
  intro p hp
  rw [oddNu_prime (mem_oddSievePrimes.mp hp).1]

private theorem density_nonneg (z:ℝ):0 ≤ oddDensity z:=by
  unfold oddDensity
  apply prod_nonneg
  intro p hp
  rw [← oddNu_prime (mem_oddSievePrimes.mp hp).1]
  exact sub_nonneg.mpr (oddNu_bounds (mem_oddSievePrimes.mp hp).1 (mem_oddSievePrimes.mp hp).2.1).2.le

private theorem exists_local_product (hh:RoughInput.Facts) :
    ∃ K ≥ (2:ℝ), ∀ z a b:ℝ,2 ≤ a → a ≤ b →
      (∏ p ∈ (densitySieve z).prodPrimes.primeFactors.filter (fun p:ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b),
        (1-(densitySieve z).nu p)⁻¹) ≤ log b/log a * (1+K/log a):=by
  obtain ⟨K,hK,h⟩:=MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound hh
  refine ⟨max K 2,le_max_right _ _, ?_⟩
  intro z a b ha hab
  change (∏ p ∈ ((oddSievePrimes z).prod id).primeFactors.filter (fun p:ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b),
    (1-oddNu p)⁻¹) ≤ _
  rw [odd_prime_factors z]
  let P:=(oddSievePrimes z).filter (fun p:ℕ => a ≤ (p:ℝ) ∧ (p:ℝ) < b)
  have hp (p:ℕ) (hpP:p ∈ P):=mem_oddSievePrimes.mp (mem_filter.mp hpP).1
  have hprod:(∏ p ∈ P,(1-oddNu p)⁻¹) = ∏ p ∈ P,(1-1/((p:ℝ)-1))⁻¹:=by
    refine prod_congr rfl fun p hpP => ?_
    rw [oddNu_prime (hp p hpP).1]
  change (∏ p ∈ P,(1-oddNu p)⁻¹) ≤ _
  rw [hprod]
  refine (h P (fun p hpP => ⟨(hp p hpP).1,(hp p hpP).2.1⟩) a b ha hab
    (fun p hpP => (mem_filter.mp hpP).2)).trans ?_
  have haLog:0 ≤ log a:=log_nonneg (by linarith)
  have hbLog:0 ≤ log b:=log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (div_le_div_of_nonneg_right (le_max_left K 2) haLog) 1)
    (div_nonneg hbLog haLog)

private def upperDensity (S:BoundingSieve) (D:ℝ):ℝ :=
  ∑ u ∈ S.prodPrimes.primeFactors.powerset,
    (if ((u.prod id:ℕ):ℝ)<D ∧ (∀ p∈u,let v:=u.filter (p≤·);
      v.card%2=1 → ((v.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
      then (-1:ℝ)^u.card else 0) * ∏ p ∈ u,S.nu p

private theorem upper_weight_density (z D:ℝ) :
    let M:=(oddSievePrimes z).prod id
    (∑ d ∈ M.divisors,upperRosserWeight M ⌈D⌉₊ d/(d.totient:ℝ)) = upperDensity (densitySieve z) D:=by
  let S:=densitySieve z
  simp only [div_eq_mul_inv]
  change S.mainSum (upperRosserWeight S.prodPrimes ⌈D⌉₊) = _
  rw [mainSum_upperRosserWeight_eq_setDensitySum]
  unfold upperRosserSetDensitySum upperDensity
  refine sum_congr rfl fun u _ => ?_
  have parity (n:ℕ) : ¬Even n ↔ n%2=1:=by rw [Nat.even_iff]; omega
  simp only [upperRosserSetWeight,UpperRosserAdmissibleSet,Nat.lt_ceil,Nat.cast_mul,
    Nat.cast_pow,parity,neg_one_pow_eq_ite]
  congr!

private def delayInit (b:Bool):ℝ:=if b then 0 else 2*exp eulerMascheroniConstant

private def delayRec:ℕ → Bool → ℝ → ℝ :=
  Nat.rec (fun b _ => delayInit b) (fun _ f b x => delayInit b +
    ∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))

private theorem delay_rec_eq (n:ℕ) (b:Bool) (s:ℝ) :
    delayRec n b s = delayStep jr1965DelayConstant n b s:=by
  induction n generalizing b s with
  | zero => rfl
  | succ n ih =>
    rw [delayStep]
    change delayInit b + (∫ t in (2:ℝ)..max 2 s,delayRec n (!b) (t-1)/max 1 (t-1)) = _
    apply congrArg (delayInit b + ·)
    exact intervalIntegral.integral_congr (fun t _ => by rw [ih])

private theorem upper_delay (s:ℝ):delayRec ⌈s⌉₊ false s/s - 1 = jr1965F s - 1:=by
  rw [delay_rec_eq]
  rfl

private def zLevel (x:ℝ):ℝ:=x^(1/25:ℝ)
private def dLevel (x:ℝ):ℝ:=x^(17/200:ℝ)
private def densityFactor:ℝ:=3*exp eulerMascheroniConstant

set_option maxHeartbeats 1200000 in
private theorem upper_density_eventually (hh:RoughInput.Facts) :
    ∀ᶠ x:ℝ in atTop,
      let z:=zLevel x
      let D:=dLevel x
      let M:=(oddSievePrimes z).prod id
      (∑ d ∈ M.divisors,upperRosserWeight M ⌈D⌉₊ d/(d.totient:ℝ)) ≤ densityFactor*oddDensity z:=by
  obtain ⟨K,hK,hlocal⟩:=exists_local_product hh
  obtain ⟨C,hC,hfinite⟩:=hh.rosser.2
  let T (x:ℝ):=log (⌈dLevel x⌉₊:ℝ)
  have hlog:Tendsto (fun x:ℝ => (17/200:ℝ)*log x) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hlarge:=hlog.eventually_ge_atTop (log 2)
  have htlow : ∀ᶠ x:ℝ in atTop,(17/200:ℝ)*log x ≤ T x:=by
    filter_upwards [eventually_ge_atTop (2:ℝ),hlarge] with x hx hl
    exact (log_ceil_rpow_bounds hx hl).1
  have ht:Tendsto T atTop atTop:=tendsto_atTop_mono' _ htlow hlog
  have hsmall:Tendsto (fun x => (C*exp (sqrt K))*(T x)^(-(1/3:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/3)).comp ht).const_mul (C*exp (sqrt K)))
  have herr:=hsmall.eventually_lt_const (exp_pos eulerMascheroniConstant)
  filter_upwards [eventually_ge_atTop (2:ℝ),hlarge,ht.eventually_ge_atTop ((5:ℝ)^13),
    ht.eventually_ge_atTop (exp 1),herr] with x hx hl ht₁ ht₂ he
  let D:=dLevel x
  let z:=zLevel x
  let S:=densitySieve z
  let s:=T x/log z
  have hx₀:0 < x:=by linarith
  have hx₁:1 < x:=by linarith
  have hz:1 < z:=one_lt_rpow hx₁ (by norm_num)
  have hD:1 < D:=one_lt_rpow hx₁ (by norm_num)
  have hzD:z ≤ D:=rpow_le_rpow_of_exponent_le hx₁.le (by norm_num)
  have hzlog:=log_pos hz
  have hzlog_eq:log z = (1/25:ℝ)*log x:=log_rpow hx₀ _
  have hbounds:=log_ceil_rpow_bounds hx hl
  have hs₂:2 ≤ s:=by
    apply (le_div_iff₀ hzlog).mpr
    rw [hzlog_eq]
    exact (by nlinarith only [log_nonneg hx₁.le]:2*((1/25:ℝ)*log x) ≤ (17/200:ℝ)*log x).trans hbounds.1
  have hs₅:s ≤ 5:=by
    apply (div_le_iff₀ hzlog).mpr
    rw [hzlog_eq]
    exact hbounds.2.trans (by nlinarith only [log_nonneg hx₁.le])
  have hpow:s^13 ≤ T x :=
    (pow_le_pow_left₀ (by linarith) hs₅ 13).trans ht₁
  have hp : ∀ p ∈ S.prodPrimes.primeFactors,(p:ℝ) < z:=by
    change ∀ p ∈ ((oddSievePrimes z).prod id).primeFactors,(p:ℝ) < z
    rw [odd_prime_factors z]
    exact fun p hp => (mem_oddSievePrimes.mp hp).2.2
  have hf:=hfinite S K hK (hlocal z) D z hD hz hzD hp hs₂ hpow ht₂ true
  simp only [if_true] at hf
  change |upperDensity S D - _| ≤ _ at hf
  rw [density_euler z] at hf
  let E:=exp (sqrt K)*(T x)^(-(1/3:ℝ))
  change |upperDensity S D - oddDensity z| ≤ oddDensity z *
    min (delayRec ⌈s⌉₊ false s/s-1 + C*exp (-s)*E) (C*exp (-s)*(1+E)) at hf
  rw [upper_delay] at hf
  have hterm:C*exp (-s)*(exp (sqrt K)*(T x)^(-(1/3:ℝ))) ≤ exp eulerMascheroniConstant:=by
    have hExp:exp (-s) ≤ 1:=exp_le_one_iff.mpr (by linarith)
    have hErr:0 ≤ exp (sqrt K)*(T x)^(-(1/3:ℝ)):=by
      have hT:0 < T x:=(exp_pos (1:ℝ)).trans_le ht₂
      positivity
    calc
      _ ≤ (C*1)*(exp (sqrt K)*(T x)^(-(1/3:ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC.le) hErr
      _ = (C*exp (sqrt K))*(T x)^(-(1/3:ℝ)):=by ring
      _ ≤ _ := he.le
  have hF:jr1965F s ≤ 2*exp eulerMascheroniConstant :=
    jr1965F_le_delayConstant (by linarith)
  have hV:=density_nonneg z
  dsimp only
  rw [upper_weight_density]
  have hcoef:min (jr1965F s-1+C*exp (-s)*E) (C*exp (-s)*(1+E)) ≤ densityFactor-1:=by
    exact (min_le_left _ _).trans (by dsimp only [densityFactor,E]; linarith only [hF,hterm])
  have hv:=(abs_le.mp hf).2.trans (mul_le_mul_of_nonneg_left hcoef hV)
  calc
    _ ≤ oddDensity z*(densityFactor-1) + oddDensity z:=(sub_le_iff_le_add).mp hv
    _ = _ := by ring

private def lowerExponent:ℝ:=0.39999999
private def upperExponent:ℝ:=0.40000001

private theorem band_upper {x:ℝ} (hx:0 < x)
    (hwide:4 ≤ x^(5*upperExponent-2:ℝ)) {q:ℕ} (h:q ∈ tailPrimeBand x) :
    (q:ℝ) ≤ x^upperExponent:=by
  have hq:=(mem_filter.mp h).2.2.2
  have hw:(2*x)^2 ≤ (x^upperExponent)^5:=by
    rw [← rpow_natCast (x^upperExponent) 5, ← rpow_mul hx.le]
    have he:upperExponent*(5:ℕ) = 2+(5*upperExponent-2):=by push_cast; ring
    rw [he,rpow_add hx,rpow_two]
    calc
      _ = x^2*4:=by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hwide (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ (by decide:(5:ℕ) ≠ 0) (rpow_nonneg hx.le _) (hq.trans hw)

private theorem band_density (hh:RoughInput.Facts) (hc:0 < 20*twinEulerConstant) :
    ∀ᶠ x:ℝ in atTop,
      ((shell x).card:ℝ) * (∑ q ∈ markedPrimeBand x lowerExponent upperExponent,1/(q.totient:ℝ)) *
          (densityFactor*oddDensity (zLevel x)) ≤
        (20*twinEulerConstant*(1e-6:ℝ))/2 * scale x:=by
  have hz:Tendsto zLevel atTop atTop:=tendsto_rpow_atTop (by norm_num)
  have hlog:Tendsto (fun x:ℝ => log x/log (zLevel x)) atTop (𝓝 (25:ℝ)):=by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hln:=(log_pos hx).ne'
    change (25:ℝ) = log x / log (x^(1/25:ℝ))
    rw [log_rpow (by linarith:0 < x)]
    field_simp
    <;> ring
  have hmass:=tendsto_markedBand_totient hh (a:=lowerExponent) (b:=upperExponent)
    (by norm_num [lowerExponent]) (by norm_num [lowerExponent,upperExponent])
  have hlim:=((shellPrimes_density_tendsto hh hz hlog).mul hmass).const_mul densityFactor
  have hmul:densityFactor *
      ((2*(exp (-eulerMascheroniConstant)*twinEulerConstant)*25)*log (upperExponent/lowerExponent)) =
      150*twinEulerConstant*log (upperExponent/lowerExponent):=by
    have he:exp eulerMascheroniConstant*exp (-eulerMascheroniConstant) = 1:=by
      rw [← exp_add,add_neg_cancel,exp_zero]
    dsimp [densityFactor]
    calc
      _ = (exp eulerMascheroniConstant * exp (-eulerMascheroniConstant)) *
          (150*twinEulerConstant*log (upperExponent/lowerExponent)):=by ring
      _ = _ := by rw [he,one_mul]
  rw [hmul] at hlim
  have hC:0 < twinEulerConstant:=by linarith only [hc]
  have hwidth:150 * (upperExponent/lowerExponent-1) < (20*(1e-6:ℝ))/2:=by
    norm_num [lowerExponent,upperExponent]
  have hprice:150*twinEulerConstant*log (upperExponent/lowerExponent) <
      (20*twinEulerConstant*(1e-6:ℝ))/2:=by
    have hl:=log_le_sub_one_of_pos (show 0 < upperExponent/lowerExponent by
      norm_num [lowerExponent,upperExponent])
    have hb:=mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left hl
      (by norm_num:0 ≤ (150:ℝ))).trans_lt hwidth) hC
    linarith only [hb]
  filter_upwards [hlim.eventually_lt_const hprice,eventually_gt_atTop (1:ℝ)] with x hx hpos
  have hs:0 < scale x:=div_pos (by linarith) (sq_pos_of_pos (log_pos hpos))
  change densityFactor *
    ((((shell x).card:ℝ)*oddDensity (zLevel x)/scale x) *
      ∑ q ∈ markedPrimeBand x lowerExponent upperExponent,1/(q.totient:ℝ)) < _ at hx
  calc
    _ = (densityFactor * (((shell x).card:ℝ)*oddDensity (zLevel x)/scale x) *
        (∑ q ∈ markedPrimeBand x lowerExponent upperExponent,1/(q.totient:ℝ)))*scale x:=by
      field_simp [hs.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using hx.le) hs.le

set_option maxHeartbeats 1200000 in
private theorem endpoint (hh:RoughInput.Facts) (hc:0 < 20*twinEulerConstant) :
    ∀ᶠ x:ℝ in atTop,
      ∑ q ∈ (tailPrimeBand x).filter (fun q:ℕ => x^lowerExponent < (q:ℝ)),
        sift x q ((oddSievePrimes (x^(1/10:ℝ))).prod id) ≤
        20*twinEulerConstant*(1e-6:ℝ)*scale x:=by
  let c:=20*twinEulerConstant*(1e-6:ℝ)
  have hc':0 < c/2:=by dsimp [c]; positivity
  have hb:=hh.fixed (c/2) hc'
  have h5:0 < (5*upperExponent-2:ℝ):=by norm_num [upperExponent]
  have h3:0 < lowerExponent:=by norm_num [lowerExponent]
  have hwide:=(tendsto_rpow_atTop h5).eventually_ge_atTop (4:ℝ)
  have hthird:=(tendsto_rpow_atTop h3).eventually_ge_atTop (2:ℝ)
  filter_upwards [hb,hwide,hthird,band_density hh hc,upper_density_eventually hh,
    eventually_gt_atTop (1:ℝ)] with x hb hw ho hm hden hx
  let z:=zLevel x
  let D:=dLevel x
  let M:=(oddSievePrimes z).prod id
  let w:=upperRosserWeight M ⌈D⌉₊
  let E:=M.divisors.filter (fun d:ℕ => (d:ℝ)<D)
  let S:=(tailPrimeBand x).filter (fun q:ℕ => x^lowerExponent < (q:ℝ))
  have hx₀:0 < x:=by linarith
  have hD:1 < D:=one_lt_rpow hx (by norm_num)
  have hzD:z ≤ D:=rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hM:M ≠ 0:=(odd_primes_squarefree z).ne_zero
  have hmp : ∀ p ∈ M.primeFactors,p < ⌈D⌉₊ := by
    change ∀ p ∈ ((oddSievePrimes z).prod id).primeFactors,p < ⌈D⌉₊
    rw [odd_prime_factors z]
    exact fun p hp => Nat.lt_ceil.mpr ((mem_oddSievePrimes.mp hp).2.2.trans_le hzD)
  have hmOdd:M.Coprime 2:=by
    apply Nat.Coprime.symm
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hh:=mem_oddSievePrimes.mp hp
    exact (Nat.coprime_primes Nat.prime_two hh.1).mpr (ne_of_lt hh.2.1)
  have hceil:1 < ⌈D⌉₊ := Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using hD)
  have hcert:=upperRosserWeight_certificate (odd_primes_squarefree z) hM hceil hmp
  have hgrow:oddSievePrimes z ⊆ oddSievePrimes (x^(1/10:ℝ)):=by
    intro p hp
    obtain ⟨hp,ho,hz⟩:=mem_oddSievePrimes.mp hp
    exact mem_oddSievePrimes.mpr ⟨hp,ho,hz.trans_le (rpow_le_rpow_of_exponent_le hx.le (by norm_num))⟩
  have hS (q:ℕ) (hq:q ∈ S):q.Prime ∧ x^lowerExponent < (q:ℝ) ∧ (q:ℝ) ≤ x^upperExponent:=by
    obtain ⟨hq',hlo⟩:=mem_filter.mp hq
    exact ⟨(mem_filter.mp hq').2.1,hlo,band_upper hx₀ hw hq'⟩
  have hE (d:ℕ) (hd:d ∈ E):d ∣ M ∧ 0 < d ∧ (d:ℝ) < D:=by
    obtain ⟨hd',hd⟩:=mem_filter.mp hd
    exact ⟨Nat.dvd_of_mem_divisors hd',Nat.pos_of_mem_divisors hd',hd⟩
  have hlt (q:ℕ) (hq:q ∈ S) (d:ℕ) (hd:d ∈ E):d < q:=by
    have hD':D ≤ x^lowerExponent:=rpow_le_rpow_of_exponent_le hx.le (by norm_num [lowerExponent])
    exact_mod_cast (hE d hd).2.2.trans (hD'.trans_lt (hS q hq).2.1)
  have hcop (q:ℕ) (hq:q ∈ S) (d:ℕ) (hd:d ∈ E):q.Coprime d :=
    (hS q hq).1.coprime_iff_not_dvd.mpr fun hz =>
      (hlt q hq d hd).not_ge (Nat.le_of_dvd (hE d hd).2.1 hz)
  have hmod (q:ℕ) (hq:q ∈ S) (d:ℕ) (hd:d ∈ E):q*d ∈ moduli x:=by
    obtain ⟨hqp,hqlo,hqhi⟩:=hS q hq
    obtain ⟨hdd,hdp,hdhi⟩:=hE d hd
    have hq2:2 < q:=by exact_mod_cast ho.trans_lt hqlo
    have hqOdd:=(Nat.coprime_primes hqp Nat.prime_two).mpr (ne_of_gt hq2)
    have hqd:((q*d:ℕ):ℝ) ≤ x^(49/100:ℝ):=by
      rw [Nat.cast_mul]
      calc
        _ ≤ x^upperExponent*D:=mul_le_mul hqhi hdhi.le (by positivity) (by positivity)
        _ = x^(upperExponent+17/200):=by dsimp [D,dLevel]; rw [rpow_add hx₀]
        _ ≤ _ := rpow_le_rpow_of_exponent_le hx.le (by norm_num [upperExponent])
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mul_pos hqp.pos hdp,Nat.le_floor hqd⟩,
      hqOdd.mul_left (hmOdd.coprime_dvd_left hdd)⟩
  have hwabs (d:ℕ) (_ : d ∈ E) : |w d| ≤ 1:=by
    dsimp [w,upperRosserWeight]
    split_ifs <;> norm_num
  have hwzero (d:ℕ) (hd:d ∈ M.divisors) (hn:d ∉ E):w d = 0:=by
    have h' : ¬(d:ℝ)<D:=fun h => hn (mem_filter.mpr ⟨hd,h⟩)
    simp [w,upperRosserWeight,show ¬d < ⌈D⌉₊ from fun h => h' (Nat.lt_ceil.mp h)]
  have hsum {f:ℕ → ℝ}:(∑ d ∈ E,w d*f d) = ∑ d ∈ M.divisors,w d*f d :=
    sum_subset (filter_subset _ _) fun d hd hn => by rw [hwzero d hd hn,zero_mul]
  have hden':(∑ d ∈ E,w d/(d.totient:ℝ)) ≤ densityFactor*oddDensity z:=by
    simpa only [div_eq_mul_inv,hsum] using hden
  have herr:=(le_abs_self _).trans (box_discrepancy w hwabs (fun q hq => (hS q hq).1)
    (fun d hd => (hE d hd).2.1) hlt hmod hb)
  have hsubset:S ⊆ markedPrimeBand x lowerExponent upperExponent:=by
    intro q hq
    obtain ⟨hp,hlo,hhi⟩:=hS q hq
    exact (mem_markedPrimeBand hx₀.le).mpr ⟨hlo,hhi,hp⟩
  have hmain:((shell x).card:ℝ)*(∑ q ∈ S,1/(q.totient:ℝ)) *
      (∑ d ∈ E,w d/(d.totient:ℝ)) ≤ c/2*scale x:=by
    have hV:0 ≤ densityFactor*oddDensity z:=mul_nonneg (by dsimp [densityFactor]; positivity) (density_nonneg z)
    refine (mul_le_mul_of_nonneg_left hden' (by positivity)).trans ?_
    apply le_trans _ hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)) (by positivity)) hV
  calc
    _ ≤ ∑ q ∈ S,sift x q M:=sum_le_sum (fun _ _ => sift_mono (prod_dvd_prod_of_subset _ _ id hgrow))
    _ ≤ ∑ q ∈ S,∑ d ∈ E,w d*countDvd x (q*d) :=
      sum_le_sum (fun q _ => (sift_le_weight hM w hcert x q).trans_eq hsum.symm)
    _ = _ := weight_sum_formula x S E w hcop
    _ ≤ c/2*scale x+c/2*scale x:=add_le_add hmain herr
    _ = _ := by dsimp [c]; ring

theorem site_bound:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1.H2:=by
  rintro ⟨hp,hprod,hpos,hm⟩ hs hb
  have hb':RoughInput.Fixed:=hb
  let hh:RoughInput.Facts:=⟨hm,hb',hp,RoughInput.on_support hs,hprod⟩
  filter_upwards [endpoint hh hpos] with x h
  dsimp only
  have hset:(tailPrimeBand x).filter (fun q:ℕ => x^lowerExponent < (q:ℝ)) =
      (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ =>
        (q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2) ∧ x^lowerExponent < (q:ℝ)):=by
    ext q
    simp only [tailPrimeBand,Finset.mem_filter]
    tauto
  rw [hset] at h
  simp only [sift,shell,scale,oddSievePrimes,twinEulerConstant,lowerExponent,Finset.filter_filter] at h ⊢
  convert h using 1 <;> congr!

end

end H1UpperEndpoint

theorem OMA.solution:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H2_R1_H3_R1.H2 :=
  H1UpperEndpoint.site_bound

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
