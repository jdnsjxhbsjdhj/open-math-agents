import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1
import Mathlib

section
open Filter Finset Real
open scoped Classical Topology BigOperators
structure TailShellFacts:Prop where
  lower:(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
    let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(q:ℝ)^3≤2*x)),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
     20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2))
  upper:(∀ᶠ x:ℝ in atTop,let z:=x^(1/10:ℝ);let D:ℕ:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧2<p∧(p:ℝ)<z)).prod id
    let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime
    (∑ q∈((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧x^(2/5-1/100000000:ℝ)<(q:ℝ))),∑ p∈P.filter (fun p=>q∣p+2),if ((p+2)/q).Coprime D then (1:ℝ) else 0)≤
     20*(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)*(1/1000000)*(x/(log x)^2))
  reciprocal:(∀ η ε:ℝ,0<η→0<ε→∀ᶠ x:ℝ in atTop,∀ a b:ℝ,η≤a→a≤b→
     |(∑ p∈(Ico ⌈x^a⌉₊ ⌈x^b⌉₊).filter (fun p=>p.Prime∧2<p),1/(p:ℝ))-log (b/a)|≤ε)
  euler:(66015/100000:ℝ)≤(∏' p:ℕ,if p.Prime∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
end
/-!
The two endpoint estimates and the weighted interior sum recover every late marked occurrence.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1AWu
end H1AWu
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Transfer
end H1Transfer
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
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- H1BTypeIIFullLevelWuGridKernels -/
section
noncomputable section
open MeasureTheory Real Set
open scoped Interval
namespace H1Tail.WuGrid
theorem twoThreshold_panel_mass {S a b:ℝ} (ha:0 < a) (hab:a ≤ b) (hb:b < S) :
    (∫ u in a..b,S/(2*u*(S-u))) = log (b*(S-a)/(a*(S-b)))/2:=by
  let F (u:ℝ):=(log u-log (S-u))/2
  have hpos (u:ℝ) (hu:u ∈ [[a,b]]):0 < u ∧ 0 < S-u:=by
    rw [uIcc_of_le hab] at hu
    exact ⟨ha.trans_le hu.1,sub_pos.mpr (hu.2.trans_lt hb)⟩
  have hCont:ContinuousOn (fun u:ℝ => S/(2*u*(S-u))) [[a,b]] :=
    continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      (fun u hu => mul_ne_zero (mul_ne_zero (by norm_num) (hpos u hu).1.ne') (hpos u hu).2.ne')
  have hDeriv (u:ℝ) (hu:u ∈ [[a,b]]):HasDerivAt F (S/(2*u*(S-u))) u:=by
    obtain ⟨hu₀,huS⟩:=hpos u hu
    have hSub:HasDerivAt (fun v:ℝ => S-v) (-1) u:=(hasDerivAt_id u).const_sub S
    have h:=((Real.hasDerivAt_log hu₀.ne').sub (hSub.log huS.ne')).div_const 2
    convert h using 1 <;> first
    | rfl
    | field_simp [hu₀.ne',huS.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable]
  dsimp only [F]
  have hb₀:=ha.trans_le hab
  have hSa:0 < S-a:=sub_pos.mpr (hab.trans_lt hb)
  have hSb:0 < S-b:=sub_pos.mpr hb
  rw [log_div (mul_ne_zero hb₀.ne' hSa.ne') (mul_ne_zero ha.ne' hSb.ne'),
    log_mul hb₀.ne' hSa.ne',log_mul ha.ne' hSb.ne']
  ring
end H1Tail.WuGrid
end
end
/- H1AWuLogMesh -/
section
open Finset MeasureTheory Real Set
open scoped Interval
namespace H1AWu
theorem exists_log_upper_mesh {f:ℝ → ℝ} {a b e:ℝ}
    (ha:0 < a) (hab:a ≤ b) (he:0 < e)
    (hf:ContinuousOn f (Icc a b)) (hf₀ : ∀ t ∈ Icc a b,0 ≤ f t) :
    ∃ (n:ℕ) (edge g:ℕ → ℝ),edge 0 = a ∧ edge n = b ∧ Monotone edge ∧
      (∀ i ∈ Finset.range n,0 ≤ g i ∧ ∀ t ∈ Icc (edge i) (edge (i+1)),f t ≤ g i) ∧
      (∑ i ∈ Finset.range n,g i*log (edge (i+1)/edge i)) ≤ (∫ t in a..b,f t/t)+e:=by
  have hb:=ha.trans_le hab
  let r:=log (b/a)
  have hr:0 ≤ r:=log_nonneg ((le_div_iff₀ ha).2 (by simpa using hab))
  let τ:=e/(2*(r+1))
  have hτ:0 < τ:=div_pos he (by positivity)
  obtain ⟨κ,hκ,hU⟩:=Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) τ hτ
  obtain ⟨n,hn⟩:=exists_nat_gt ((b-a)/κ)
  have hn₀:(0:ℝ) < n:=(div_nonneg (sub_nonneg.mpr hab) hκ.le).trans_lt hn
  let d:=(b-a)/(n:ℝ)
  have hd:0 ≤ d:=div_nonneg (sub_nonneg.mpr hab) hn₀.le
  have hdκ:d < κ:=(div_lt_iff₀ hn₀).2 (by
    simpa only [mul_comm κ (n:ℝ)] using (div_lt_iff₀ hκ).1 hn)
  let edge (i:ℕ):=a+(i:ℝ)*d
  have h0:edge 0 = a:=by simp [edge]
  have hn':edge n = b:=by
    dsimp only [edge,d]
    field_simp [hn₀.ne']
    ring
  have hmono:Monotone edge:=by
    intro i j hij
    have hcast:(i:ℝ) ≤ (j:ℝ):=Nat.cast_le.mpr hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast hd)
  have hEdge (i:ℕ):a ≤ edge i:=by
    rw [← h0]
    exact hmono (Nat.zero_le i)
  have hdiff (i:ℕ):edge (i+1)-edge i = d:=by
    simp only [edge,Nat.cast_add,Nat.cast_one]
    ring
  have hmem (i:ℕ) (hi:i+1 ≤ n) :
      Icc (edge i) (edge (i+1)) ⊆ Icc a b:=by
    intro v hv
    exact ⟨(hEdge i).trans hv.1,hv.2.trans (by simpa only [hn'] using hmono hi)⟩
  have hClose (i:ℕ) (hi:i+1 ≤ n) (v:ℝ) (hv:v ∈ Icc (edge i) (edge (i+1))) :
      |f v-f (edge i)| < τ:=by
    have hdist:dist v (edge i) < κ:=by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith only [hv.2,hdiff i,hdκ]
    have hleft:edge i ∈ Icc (edge i) (edge (i+1)) :=
      ⟨le_rfl,hmono (Nat.le_succ i)⟩
    simpa only [Real.dist_eq] using hU v (hmem i hi hv) (edge i) (hmem i hi hleft) hdist
  let g (i:ℕ):=f (edge i)+τ
  have hcover (i:ℕ) (hi:i+1 ≤ n) :
      0 ≤ g i ∧ ∀ v ∈ Icc (edge i) (edge (i+1)),f v ≤ g i:=by
    have hleft:edge i ∈ Icc (edge i) (edge (i+1)) :=
      ⟨le_rfl,hmono (Nat.le_succ i)⟩
    refine ⟨add_nonneg (hf₀ _ (hmem i hi hleft)) hτ.le, ?_⟩
    intro v hv
    dsimp only [g]
    linarith only [(abs_lt.mp (hClose i hi v hv)).2]
  have hfdiv:ContinuousOn (fun t => f t/t) (Icc a b) :=
    hf.div continuousOn_id (fun v hv => (ha.trans_le hv.1).ne')
  have hInt :
      (∑ i ∈ Finset.range n, ∫ v in edge i..edge (i+1),f v/v) = ∫ v in a..b,f v/v:=by
    have haux (k:ℕ) (hk:k ≤ n) :
        (∑ i ∈ Finset.range k, ∫ v in edge i..edge (i+1),f v/v) =
          ∫ v in edge 0..edge k,f v/v:=by
      induction k with
      | zero => simp
      | succ k ih =>
          have hk':k ≤ n:=(Nat.le_succ k).trans hk
          rw [sum_range_succ,ih hk']
          apply intervalIntegral.integral_add_adjacent_intervals
          · apply ContinuousOn.intervalIntegrable_of_Icc (hmono (Nat.zero_le k))
            apply hfdiv.mono
            intro v hv
            exact ⟨by simpa only [h0] using hv.1,hv.2.trans (by simpa only [hn'] using hmono hk')⟩
          · exact ContinuousOn.intervalIntegrable_of_Icc (hmono (Nat.le_succ k))
              (hfdiv.mono (hmem k hk))
    simpa only [h0,hn'] using haux n le_rfl
  have hLog:(∑ i ∈ Finset.range n,log (edge (i+1)/edge i)) = r:=by
    have haux (k:ℕ) :
        (∑ i ∈ Finset.range k,log (edge (i+1)/edge i)) = log (edge k)-log (edge 0):=by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [sum_range_succ,ih,
            log_div (ha.trans_le (hEdge (k+1))).ne' (ha.trans_le (hEdge k)).ne']
          ring
    simpa only [h0,hn',r,log_div hb.ne' ha.ne'] using haux n
  have hCompare (i:ℕ) (hi:i+1 ≤ n) :
      g i*log (edge (i+1)/edge i) ≤
        (∫ v in edge i..edge (i+1),f v/v)+2*τ*log (edge (i+1)/edge i):=by
    have hle:edge i ≤ edge (i+1):=hmono (Nat.le_succ i)
    have hpos₁:=ha.trans_le (hEdge i)
    have hpos₂:=ha.trans_le (hEdge (i+1))
    have h₁c:ContinuousOn (fun v:ℝ => (f (edge i)-τ)/v) (Icc (edge i) (edge (i+1))) :=
      continuousOn_const.div continuousOn_id (fun v hv => (hpos₁.trans_le hv.1).ne')
    have h₁:=intervalIntegral.integral_mono_on (μ:=volume) hle
      (h₁c.intervalIntegrable_of_Icc hle) ((hfdiv.mono (hmem i hi)).intervalIntegrable_of_Icc hle)
      (fun v hv => div_le_div_of_nonneg_right
        (by linarith only [(abs_lt.mp (hClose i hi v hv)).1]) (hpos₁.trans_le hv.1).le)
    simp only [div_eq_mul_inv] at h₁
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hpos₁ hpos₂] at h₁
    change (f (edge i)-τ)*log (edge (i+1)/edge i) ≤ (∫ v in edge i..edge (i+1),f v/v) at h₁
    dsimp only [g]
    linarith only [h₁]
  refine ⟨n,edge,g,h0,hn',hmono,fun i hi => hcover i (mem_range.mp hi),?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((∫ v in edge i..edge (i+1),f v/v)+2*τ*log (edge (i+1)/edge i)) :=
      sum_le_sum (fun i hi => hCompare i (mem_range.mp hi))
    _ = (∫ v in a..b,f v/v)+2*τ*r:=by
      rw [sum_add_distrib, ← mul_sum,hInt,hLog]
    _ ≤ _ := by
      have hτe:τ*(2*(r+1)) = e:=div_mul_cancel₀ _ (by positivity)
      apply add_le_add le_rfl
      nlinarith only [hτe,hτ.le]
end H1AWu
end
/- H1ShellCounts -/
section
open Filter Finset Real
open scoped Topology
namespace H1ShellCounts
noncomputable section
def countScale (x:ℝ):ℝ:=x / (log x)^2
def shell (coeff:ℕ → ℝ) (x:ℝ):ℝ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, coeff n
theorem mem_shell_interval {x:ℝ} {n:ℕ} (hx:0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ 2*x:=by
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by linarith)]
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
/- H1Transfer -/
section
open Finset Filter Real
open scoped BigOperators Topology
namespace H1Transfer
def roughPrimes (X:ℕ):Finset ℕ :=
  (Icc 32 X).filter (fun p => p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList,p < q^10)
def marked (p:ℕ):List ℕ :=
  (p+2).primeFactorsList.filter (fun q => decide (q^5 ≤ p^2))
end H1Transfer
end
/- H1Budget -/
section
open Filter Real
namespace H1Transfer
def throughCubeRoot (p q:ℕ):Bool:=decide (q ^ 3 ≤ p)
end H1Transfer
end
/- H1ShellTransfer -/
section
open Filter Finset Real H1ShellCounts
namespace H1Transfer
noncomputable section
open scoped Classical
def roughCoeff (p:ℕ):ℝ:=if p ∈ roughPrimes p then 1 else 0
def markedCoeff (select:ℕ → ℕ → Bool) (p:ℕ):ℝ :=
  roughCoeff p * ((marked p).filter (select p)).length
theorem roughCoeff_nonneg (p:ℕ):0 ≤ roughCoeff p:=by
  unfold roughCoeff
  split <;> norm_num
end
end H1Transfer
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
theorem mem_shellPrimes {p:ℕ} {x:ℝ} (hx:0 ≤ x) :
    p ∈ shellPrimes x ↔ (x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x) ∧ p.Prime:=by
  rw [shellPrimes,mem_filter,mem_shell_interval hx]
theorem coprime_shift_of_rough_of_cutoff {p:ℕ} {z:ℝ}
    (h:p ∈ roughPrimes p) (hcut:z^10 ≤ (p:ℝ)) :
    (p+2).Coprime ((oddSievePrimes z).prod id):=by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqp, _, hqz⟩:=mem_oddSievePrimes.mp hq
  apply Nat.Coprime.symm
  apply hqp.coprime_iff_not_dvd.mpr
  intro hd
  have hl:=(Nat.mem_primeFactorsList_iff_dvd (by omega) hqp).mpr hd
  have hpq:(p:ℝ) < (q:ℝ)^10:=by exact_mod_cast (mem_filter.mp h).2.2 q hl
  have hqpo:(q:ℝ)^10 < z^10:=pow_lt_pow_left₀ hqz (by positivity) (by norm_num)
  exact (hpq.trans hqpo).not_ge hcut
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
  rw [switchingPrimes,mem_sdiff]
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
section
theorem eventually_switchingPrimes_reciprocal_rpow (hh:TailShellFacts) {η tolerance:ℝ}
    (hη:0 < η) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,η ≤ a → a ≤ b →
      |(∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ))-log (b/a)| ≤ tolerance :=
  by
    filter_upwards [hh.reciprocal η tolerance hη hTol,eventually_ge_atTop (1:ℝ)] with x hx h₁
    intro a b ha hab
    have h0:=zero_le_one.trans h₁
    have ha0:=(rpow_nonneg h0 a)
    have hb0:=(rpow_nonneg h0 b)
    have hset:switchingPrimes (x^a) (x^b) =
        (Ico ⌈x^a⌉₊ ⌈x^b⌉₊).filter (fun p=>p.Prime∧2<p):=by
      ext p
      rw [mem_switchingPrimes,mem_filter,mem_Ico]
      rw [Nat.ceil_le,Nat.lt_ceil]
      tauto
    simpa only [hset] using hx a b ha hab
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
theorem chenAngle_mem_Ico {x u a b:ℝ} {p:ℕ} (hx:1 < x) (hu:0 < u)
    (hp:p ∈ switchingPrimes (x^(u*a)) (x^(u*b))):chenAngle x u p ∈ Ico a b:=by
  obtain ⟨hprime,_,hlo,hhi⟩:=mem_switchingPrimes.mp hp
  have hx₀:0 < x:=zero_lt_one.trans hx
  have hp₀:0 < (p:ℝ):=by exact_mod_cast hprime.pos
  have hden:0 < u*log x:=mul_pos hu (log_pos hx)
  have h₁:=log_le_log (rpow_pos_of_pos hx₀ _) hlo
  have h₂:=log_lt_log hp₀ hhi
  rw [log_rpow hx₀] at h₁ h₂
  exact ⟨(le_div_iff₀ hden).2 (by simpa only [mul_comm u a,mul_assoc] using h₁),
    (div_lt_iff₀ hden).2 (by simpa only [mul_comm u b,mul_assoc] using h₂)⟩
theorem rpow_chenAngle {x u:ℝ} {p:ℕ} (hx:1 < x) (hu:0 < u) (hp:0 < p) :
    x^(u*chenAngle x u p) = (p:ℝ):=by
  have hp':0 < (p:ℝ):=by exact_mod_cast hp
  rw [rpow_def_of_pos (zero_lt_one.trans hx)]
  have he:log x*(u*chenAngle x u p) = log (p:ℝ):=by
    unfold chenAngle
    field_simp [hu.ne',(log_pos hx).ne']
  rw [he,exp_log hp']
theorem switchingPrimes_sum_adjacent (f:ℕ → ℝ) {a b c:ℝ} (hab:a ≤ b) (hbc:b ≤ c) :
    (∑ p ∈ switchingPrimes a c,f p) =
      (∑ p ∈ switchingPrimes a b,f p)+(∑ p ∈ switchingPrimes b c,f p):=by
  have h:Disjoint (switchingPrimes a b) (switchingPrimes b c) :=
    Finset.disjoint_left.mpr fun p hp hq =>
      (mem_switchingPrimes.mp hq).2.2.1.not_gt (mem_switchingPrimes.mp hp).2.2.2
  have hU:switchingPrimes a c = switchingPrimes a b ∪ switchingPrimes b c:=by
    ext p
    change p ∈ switchingPrimes a c ↔ p ∈ switchingPrimes a b ∪ switchingPrimes b c
    rw [Finset.mem_union]
    simp only [mem_switchingPrimes]
    constructor
    · rintro ⟨hprime,h₂,ha,hc⟩
      by_cases hb:(p:ℝ) < b
      · exact Or.inl ⟨hprime,h₂,ha,hb⟩
      · exact Or.inr ⟨hprime,h₂,le_of_not_gt hb,hc⟩
    · rintro (⟨hprime,h₂,ha,hb⟩ | ⟨hprime,h₂,hb,hc⟩)
      · exact ⟨hprime,h₂,ha,hb.trans_le hbc⟩
      · exact ⟨hprime,h₂,hab.trans hb,hc⟩
  rw [hU,sum_union h]
theorem switchingPrimes_sum_mesh (f:ℕ → ℝ) {cut:ℕ → ℝ} (hcut:Monotone cut) (n:ℕ) :
    (∑ p ∈ switchingPrimes (cut 0) (cut n),f p) =
      ∑ i ∈ Finset.range n, ∑ p ∈ switchingPrimes (cut i) (cut (i+1)),f p:=by
  induction n with
  | zero => simp [switchingPrimes]
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact switchingPrimes_sum_adjacent f (hcut (Nat.zero_le n)) (hcut (Nat.le_succ n))
section
theorem eventually_switchingPrimes_weighted_upper (hh:TailShellFacts) {a b u₀ e:ℝ} {f:ℝ → ℝ}
    (ha:0 < a) (hab:a ≤ b) (hu₀:0 < u₀) (he:0 < e)
    (hf:ContinuousOn f (Icc a b)) (hf₀ : ∀ t ∈ Icc a b,0 ≤ f t) :
    ∀ᶠ x:ℝ in atTop, ∀ u ≥ u₀,
      (∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),1/(p:ℝ)*f (chenAngle x u p)) ≤
        (∫ t in a..b,f t/t)+e:=by
  obtain ⟨n,edge,g,hzero,hn,hmono,hg,hmesh⟩ :=
    exists_log_upper_mesh ha hab (half_pos he) hf hf₀
  have hEdge (i:ℕ):a ≤ edge i:=by rw [← hzero]; exact hmono (Nat.zero_le i)
  let G := ∑ i ∈ Finset.range n,g i
  have hG:0 ≤ G:=sum_nonneg fun i hi => (hg i hi).1
  let ε:=e/(2*(G+1))
  have hε:0 < ε:=div_pos he (by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_switchingPrimes_reciprocal_rpow hh (mul_pos hu₀ ha) hε] with x hx hM
  intro u hu
  have hu':0 < u:=hu₀.trans_le hu
  let cut (i:ℕ):=x^(u*edge i)
  have hcut:Monotone cut:=fun i j hij =>
    rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left (hmono hij) hu'.le)
  let F (p:ℕ):=1/(p:ℝ)*f (chenAngle x u p)
  have hsum:=switchingPrimes_sum_mesh F hcut n
  have hcell (i:ℕ) (hi:i ∈ Finset.range n) :
      (∑ p ∈ switchingPrimes (cut i) (cut (i+1)),F p) ≤
        g i*log (edge (i+1)/edge i)+ε*g i:=by
    have hsmall:u₀*a ≤ u*edge i :=
      mul_le_mul hu (hEdge i) ha.le hu'.le
    have hbig:u*edge i ≤ u*edge (i+1) :=
      mul_le_mul_of_nonneg_left (hmono (Nat.le_succ i)) hu'.le
    have hMass:=hM (u*edge i) (u*edge (i+1)) hsmall hbig
    have hratio:(u*edge (i+1))/(u*edge i) = edge (i+1)/edge i:=by
      field_simp [hu'.ne',(ha.trans_le (hEdge i)).ne']
    rw [hratio] at hMass
    have hMassBound:(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) ≤
        log (edge (i+1)/edge i)+ε:=by
      change |(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) -
        log (edge (i+1)/edge i)| ≤ ε at hMass
      linarith only [(abs_le.mp hMass).2]
    calc
      _ ≤ ∑ p ∈ switchingPrimes (cut i) (cut (i+1)),g i*(1/(p:ℝ)):=by
        apply sum_le_sum
        intro p hp
        have ht:=chenAngle_mem_Ico hx hu' hp
        rw [mul_comm (g i)]
        exact mul_le_mul_of_nonneg_left ((hg i hi).2 _ ⟨ht.1,ht.2.le⟩) (by positivity)
      _ = g i*(∑ p ∈ switchingPrimes (cut i) (cut (i+1)),1/(p:ℝ)) :=
        (mul_sum _ _ _).symm
      _ ≤ g i*(log (edge (i+1)/edge i)+ε):=mul_le_mul_of_nonneg_left hMassBound (hg i hi).1
      _ = _ := by ring
  dsimp only [cut] at hsum
  rw [hzero,hn] at hsum
  change (∑ p ∈ switchingPrimes (x^(u*a)) (x^(u*b)),F p) ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.range n,(g i*log (edge (i+1)/edge i)+ε*g i):=sum_le_sum hcell
    _ = (∑ i ∈ Finset.range n,g i*log (edge (i+1)/edge i))+ε*G:=by
      rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := by
      have hεG:ε*(2*(G+1)) = e:=div_mul_cancel₀ _ (by positivity)
      nlinarith only [hmesh,hεG,hε.le]
end
end
end H1AWu
end
/- H1BTypeIIFullLevelWuGridLogBounds -/
section
open Finset MeasureTheory Real Set
open scoped BigOperators Interval
namespace H1Tail.WuGrid
noncomputable section
def logPartial (n:ℕ) (u:ℝ):ℝ :=
  ∑ j ∈ range n,2*u^(2*j+1)/((2*j+1:ℕ):ℝ)
private theorem logPartial_term_hasDerivAt (j:ℕ) (u:ℝ) :
    HasDerivAt (fun v:ℝ => 2*v^(2*j+1)/((2*j+1:ℕ):ℝ)) (2*u^(2*j)) u:=by
  have h:=(((hasDerivAt_id u).pow (2*j+1)).const_mul 2).div_const ((2*j+1:ℕ):ℝ)
  have hPos:0 < ((2*j+1:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
  rw [show 2*j+1-1 = 2*j by omega,id_eq,mul_one] at h
  convert h using 1 <;> first | rfl | field_simp [hPos.ne']
private theorem logPartial_hasDerivAt (n:ℕ) (u:ℝ) :
    HasDerivAt (logPartial n) (∑ j ∈ range n,2*u^(2*j)) u:=by
  induction n with
  | zero =>
    rw [show logPartial 0 = fun _ : ℝ => 0 from funext (fun _ => by simp [logPartial]),range_zero,sum_empty]
    exact hasDerivAt_const u (0:ℝ)
  | succ n ih =>
    rw [show logPartial (n+1) = fun v => logPartial n v+2*v^(2*n+1)/((2*n+1:ℕ):ℝ) from
      funext (fun _ => by simp only [logPartial,sum_range_succ]),sum_range_succ]
    exact ih.fun_add (logPartial_term_hasDerivAt n u)
private theorem even_geom_mul (n:ℕ) (v:ℝ) :
    (1-v^2)*(∑ j ∈ range n,v^(2*j)) = 1-v^(2*n):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,show 2*(n+1) = 2*n+2 by omega,pow_add]
    ring
private theorem logPartial_zero (n:ℕ):logPartial n 0 = 0:=by
  apply sum_eq_zero
  intro j _
  rw [zero_pow (by omega:2*j+1 ≠ 0),mul_zero,zero_div]
private theorem logPartial_remainder {u:ℝ} (h₀:0 ≤ u) (h₁:u < 1) (n:ℕ) :
    log (1+u)-log (1-u)-logPartial n u = ∫ v in 0..u,2*v^(2*n)/(1-v^2):=by
  have hDen (v:ℝ) (hv:v ∈ [[(0:ℝ),u]]):0 < 1-v^2:=by
    rw [uIcc_of_le h₀] at hv
    have hp:0 < 1+v:=by linarith only [hv.1]
    nlinarith only [mul_pos hp (sub_pos.mpr (hv.2.trans_lt h₁))]
  have hDeriv (v:ℝ) (hv:v ∈ [[(0:ℝ),u]]) :
      HasDerivAt (fun z:ℝ => log (1+z)-log (1-z)-logPartial n z) (2*v^(2*n)/(1-v^2)) v:=by
    have hv':v ∈ Icc (0:ℝ) u:=by simpa only [uIcc_of_le h₀] using hv
    have hp:0 < 1+v:=by linarith only [hv'.1]
    have hm:0 < 1-v:=sub_pos.mpr (hv'.2.trans_lt h₁)
    have hLog:HasDerivAt (fun z:ℝ => log (1+z)-log (1-z)) (2/(1-v^2)) v:=by
      have hp':HasDerivAt (fun z:ℝ => 1+z) 1 v:=(hasDerivAt_id v).const_add 1
      have hm':HasDerivAt (fun z:ℝ => 1-z) (-1) v:=(hasDerivAt_id v).const_sub 1
      have he:1/(1+v)-(-1)/(1-v) = 2/(1-v^2):=by
        field_simp [hp.ne',hm.ne',(hDen v hv).ne']
        ring
      simpa only [he] using (hp'.log hp.ne').fun_sub (hm'.log hm.ne')
    have hD:=(hDen v hv).ne'
    have he:2/(1-v^2)-(∑ j ∈ range n,2*v^(2*j)) = 2*v^(2*n)/(1-v^2):=by
      rw [← mul_sum]
      apply (eq_div_iff hD).mpr
      calc
        _ = 2-2*((1-v^2)*(∑ j ∈ range n,v^(2*j))):=by
          rw [sub_mul,div_mul_cancel₀ _ hD]
          ring
        _ = 2*v^(2*n):=by rw [even_geom_mul]; ring
    simpa only [he] using hLog.fun_sub (logPartial_hasDerivAt n v)
  have hCont:ContinuousOn (fun v:ℝ => 2*v^(2*n)/(1-v^2)) [[(0:ℝ),u]] :=
    (continuousOn_const.mul (continuousOn_id.pow _)).div
      (continuousOn_const.sub (continuousOn_id.pow _)) (fun v hv => (hDen v hv).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable]
  simp only [add_zero,sub_zero,log_one,logPartial_zero]
theorem log_bounds_of_atanh (n:ℕ) {x:ℝ} (hx:1 ≤ x) :
    let u:=(x-1)/(x+1)
    logPartial n u ≤ log x ∧
      log x ≤ logPartial n u+2*u^(2*n+1)/(((2*n+1:ℕ):ℝ)*(1-u^2)):=by
  intro u
  have hx₀:0 < x:=zero_lt_one.trans_le hx
  have hx₁:0 < x+1:=by positivity
  have h₀:0 ≤ u:=div_nonneg (sub_nonneg.mpr hx) hx₁.le
  have h₁:u < 1:=(div_lt_one hx₁).mpr (by linarith only)
  have hp:0 < 1+u:=by linarith only [h₀]
  have hm:0 < 1-u:=sub_pos.mpr h₁
  have hEq:(1+u)/(1-u) = x:=by
    apply (div_eq_iff hm.ne').mpr
    dsimp only [u]
    field_simp [hx₁.ne']
    ring
  have hMain:log x-logPartial n u = ∫ v in 0..u,2*v^(2*n)/(1-v^2):=by
    rw [← logPartial_remainder h₀ h₁ n,← log_div hp.ne' hm.ne',hEq]
  have hDom (v:ℝ) (hv:v ∈ Icc (0:ℝ) u):0 < 1-u^2 ∧ 1-u^2 ≤ 1-v^2:=by
    have hSquare:=pow_le_pow_left₀ hv.1 hv.2 2
    refine ⟨?_,by linarith only [hSquare]⟩
    nlinarith only [mul_pos hp hm]
  have hCont:ContinuousOn (fun v:ℝ => 2*v^(2*n)/(1-v^2)) [[(0:ℝ),u]]:=by
    apply (continuousOn_const.mul (continuousOn_id.pow _)).div (continuousOn_const.sub (continuousOn_id.pow _))
    intro v hv
    rw [uIcc_of_le h₀] at hv
    exact ((hDom v hv).1.trans_le (hDom v hv).2).ne'
  have hLo:(0:ℝ) ≤ ∫ v in 0..u,2*v^(2*n)/(1-v^2) :=
    intervalIntegral.integral_nonneg h₀ (fun v hv =>
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hv.1 _)) ((hDom v hv).1.le.trans (hDom v hv).2))
  have hU:=(hDom u ⟨h₀,le_rfl⟩).1
  let antideriv (v:ℝ):=(2*v^(2*n+1)/((2*n+1:ℕ):ℝ))/(1-u^2)
  let bound (v:ℝ):=2*v^(2*n)/(1-u^2)
  have hDeriv (v:ℝ) (_ : v ∈ [[(0:ℝ),u]]):HasDerivAt antideriv (bound v) v :=
    (logPartial_term_hasDerivAt n v).div_const _
  have hBoundCont:Continuous bound:=by dsimp only [bound]; fun_prop
  have hBi:IntervalIntegrable bound volume 0 u:=hBoundCont.intervalIntegrable _ _
  have hHi:=intervalIntegral.integral_mono_on h₀ hCont.intervalIntegrable hBi
    (fun v hv => div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hv.1 _)) hU (hDom v hv).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hBi] at hHi
  have hInt:antideriv u-antideriv 0 = 2*u^(2*n+1)/(((2*n+1:ℕ):ℝ)*(1-u^2)):=by
    dsimp only [antideriv]
    rw [zero_pow (by omega:2*n+1 ≠ 0),mul_zero,zero_div,zero_div,sub_zero,div_div]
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
private theorem inv_sq_step {b:ℝ} (hb:1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1):=by
  have hb':0 < b:=by linarith
  have hs:0 < b+1:=by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N:ℕ} (hk:0 < k) :
    (∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ):=by
  by_cases h:k ≤ N
  · have hstrong:(∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ)-1/(N:ℝ):=by
      induction N,h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb':(1:ℝ) ≤ b:=by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he:Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he,sum_empty]
    positivity
private def squareMultipleUnion (N k:ℕ):Finset ℕ :=
  (Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))
private theorem squareMultipleUnion_card_le {N k:ℕ} (hk:0 < k) :
    ((squareMultipleUnion N k).card:ℝ) ≤ (N:ℝ)/k:=by
  calc
    _ ≤ ∑ q ∈ Ioc k N,((N / q^2:ℕ):ℝ):=by
      unfold squareMultipleUnion
      have h :
        ((Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))).card ≤
          ∑ q ∈ Ioc k N,((Ioc 0 N).filter (fun n => q^2 ∣ n)).card:=card_biUnion_le
      simp_rw [Nat.Ioc_filter_dvd_card_eq_div] at h
      exact_mod_cast h
    _ ≤ ∑ q ∈ Ioc k N,(N:ℝ) * (1/(q:ℝ)^2):=by
      apply sum_le_sum
      intro q hq
      have hp:0 < (q:ℝ)^2:=sq_pos_of_pos (by
        exact_mod_cast (hk.trans (mem_Ioc.mp hq).1))
      rw [mul_one_div]
      apply (le_div_iff₀ hp).2
      exact_mod_cast (Nat.div_mul_le_self N (q^2))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hk) (Nat.cast_nonneg _)
def squareExceptionShell (x z:ℝ):Finset ℕ :=
  (shellPrimes x).filter fun p => ∃ q:ℕ,z < (q:ℝ) ∧ q^2 ∣ p+2
theorem squareExceptionShell_card_le {x z:ℝ} (hz:1 ≤ z) :
    ((squareExceptionShell x z).card:ℝ) ≤ ((⌊2*x⌋₊ + 2:ℕ):ℝ) / (⌊z⌋₊ : ℝ):=by
  have hk:1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using hz)
  refine (Nat.cast_le.mpr ?_).trans (squareMultipleUnion_card_le hk)
  have hinj:Function.Injective (fun p:ℕ => p+2):=by
    intro p r h
    change p+2 = r+2 at h
    omega
  refine card_le_card_of_injOn (fun p:ℕ => p+2) ?_ hinj.injOn
  intro p hp
  obtain ⟨hps,q,hqz,hqd⟩:=mem_filter.mp hp
  have hpN:=(mem_Ioc.mp (mem_filter.mp hps).1).2
  have hqk:⌊z⌋₊ < q:=by
    by_contra! hle
    exact hqz.not_ge ((by exact_mod_cast hle:(q:ℝ) ≤ ⌊z⌋₊).trans
      (Nat.floor_le (by linarith)))
  have hq₂:q ≤ q^2:=by
    rw [pow_two]
    exact (Nat.mul_one q).symm.le.trans (Nat.mul_le_mul_left q (by omega))
  have hpos:0 < p+2:=Nat.zero_lt_succ _
  exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hqk,hq₂.trans
    ((Nat.le_of_dvd hpos hqd).trans (Nat.add_le_add_right hpN _))⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,Nat.add_le_add_right hpN _⟩,hqd⟩⟩
theorem squareExceptionShell_tendsto {η:ℝ} (hη:0 < η) :
    Tendsto (fun x:ℝ => ((squareExceptionShell x (x^η)).card:ℝ) / countScale x) atTop (𝓝 0):=by
  have hpow:Tendsto (fun x:ℝ => x^η) atTop atTop:=tendsto_rpow_atTop hη
  have hsmall:Tendsto (fun x:ℝ => 6 * log x^2 / x^η) atTop (𝓝 0):=by
    simpa [Real.rpow_two,mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 2 hη).tendsto_div_nhds_zero).const_mul 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (sq_nonneg _))
  · filter_upwards [eventually_ge_atTop (2:ℝ),hpow.eventually_ge_atTop 2] with x hx hz
    have hfloor:x^η/2 ≤ (⌊x^η⌋₊ : ℝ):=by linarith [Nat.lt_floor_add_one (x^η)]
    have hN:((⌊2*x⌋₊ + 2:ℕ):ℝ) ≤ 3*x:=by
      push_cast
      linarith [Nat.floor_le (by linarith:0 ≤ 2*x)]
    have hscale:0 ≤ countScale x:=div_nonneg (by linarith) (sq_nonneg _)
    have hx':0 < x:=by linarith
    have hlog:0 < log x:=log_pos (by linarith)
    calc
      _ ≤ (3*x/(x^η/2)) / countScale x:=by
        apply div_le_div_of_nonneg_right _ hscale
        exact (squareExceptionShell_card_le (by linarith)).trans
          (div_le_div₀ (by positivity) hN (by positivity) hfloor)
      _ = _ := by
        rw [countScale]
        field_simp
        <;> ring
def distinctMarkedCoeff (select:ℕ → ℕ → Bool) (p:ℕ):ℝ :=
  roughCoeff p * (((marked p).filter (select p)).toFinset.card:ℝ)
theorem distinctMarkedCoeff_le (select:ℕ → ℕ → Bool) (p:ℕ) :
    distinctMarkedCoeff select p ≤ markedCoeff select p:=by
  apply mul_le_mul_of_nonneg_left _ (roughCoeff_nonneg p)
  exact_mod_cast (List.toFinset_card_le ((marked p).filter (select p)))
private theorem marked_filter_sublist (select:ℕ → ℕ → Bool) (p:ℕ) :
    List.Sublist ((marked p).filter (select p)) (p+2).primeFactorsList:=by
  have h₁:List.Sublist ((marked p).filter (select p)) (marked p):=List.filter_sublist
  have h₂:List.Sublist (marked p) (p+2).primeFactorsList:=List.filter_sublist
  exact h₁.trans h₂
theorem markedCoeff_eq_distinct_of_no_square_exception (select:ℕ → ℕ → Bool)
    {x:ℝ} {p:ℕ} (hx:0 ≤ x) (hp:p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊)
    (hn:p ∉ squareExceptionShell x (x^(1/10:ℝ))) :
    markedCoeff select p = distinctMarkedCoeff select p:=by
  by_cases hr:p ∈ roughPrimes p
  · have hpx:=((mem_shell_interval hx).mp hp).1
    let l:=(marked p).filter (select p)
    have hsub:List.Sublist l (p+2).primeFactorsList:=marked_filter_sublist select p
    have hd:l.Nodup:=by
      apply List.nodup_iff_count_le_one.mpr
      intro q
      by_contra! hqcount
      have hq:q ∈ (p+2).primeFactorsList:=hsub.subset (List.count_pos_iff.mp (by omega))
      have hqd:q^2 ∣ p+2:=by
        apply ((Nat.prime_of_mem_primeFactorsList hq).pow_dvd_iff_le_factorization (by omega)).2
        rw [← Nat.primeFactorsList_count_eq]
        have hlarge:=hsub.count_le q
        omega
      have hcut:x^(1/10:ℝ) < (q:ℝ):=by
        by_contra! hle
        have hxpow:(x^(1/10:ℝ))^10 = x:=by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          norm_num
        have hpow:=pow_le_pow_left₀ (Nat.cast_nonneg q) hle 10
        rw [hxpow] at hpow
        have hqp:(p:ℝ) < (q:ℝ)^10:=by exact_mod_cast (mem_filter.mp hr).2.2 q hq
        exact (not_le_of_gt (hpx.trans hqp)) hpow
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,(mem_filter.mp hr).2.1⟩,q,hcut,hqd⟩)
    exact congrArg (fun n:ℕ => roughCoeff p * (n:ℝ)) (List.toFinset_card_of_nodup hd).symm
  · simp [markedCoeff,distinctMarkedCoeff,roughCoeff,hr]
private theorem pow_length_le_factor_prod {p:ℕ} {l:List ℕ}
    (h : ∀ q ∈ l,p ≤ q^10):p^l.length ≤ l.prod^10:=by
  induction l with
  | nil => simp
  | cons q l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ',mul_pow]
      exact Nat.mul_le_mul (h q (by simp)) (ih fun r hr => h r (by simp [hr]))
private theorem rough_list_length_le {p:ℕ} (hp:1024 < p) (hr:p ∈ roughPrimes p) :
    (p+2).primeFactorsList.length ≤ 10:=by
  have hprod:=pow_length_le_factor_prod (fun q hq => ((mem_filter.mp hr).2.2 q hq).le)
  rw [Nat.prod_primeFactorsList (by omega)] at hprod
  by_contra! hlen
  have hlen':11 ≤ (p+2).primeFactorsList.length:=by omega
  have h1:p^11 ≤ (p+2)^10:=(Nat.pow_le_pow_right (by omega:0 < p) hlen').trans hprod
  have h2:=Nat.pow_le_pow_left (show p+2 ≤ 2*p by omega) 10
  rw [mul_pow] at h2
  norm_num at h2
  have h:=h1.trans h2
  change p^(10+1) ≤ 1024*p^10 at h
  rw [pow_succ'] at h
  exact hp.not_ge (Nat.le_of_mul_le_mul_right h (pow_pos (by omega) _))
private theorem markedCoeff_le_ten (select:ℕ → ℕ → Bool) {p:ℕ} (hp:1024 < p) :
    markedCoeff select p ≤ 10:=by
  by_cases hr:p ∈ roughPrimes p
  · have h:=(marked_filter_sublist select p).length_le.trans (rough_list_length_le hp hr)
    simpa [markedCoeff,roughCoeff,hr] using (show
      ((marked p).filter (select p)).length ≤ (10:ℝ) by exact_mod_cast h)
  · norm_num [markedCoeff,roughCoeff,hr]
theorem marked_shell_distinct_error_tendsto (select:ℕ → ℕ → Bool) :
    Tendsto (fun x:ℝ => (shell (markedCoeff select) x - shell (distinctMarkedCoeff select) x) /
      countScale x) atTop (𝓝 0):=by
  have hsmall:=(squareExceptionShell_tendsto (by norm_num:(0:ℝ) < 1/10)).const_mul 10
  simp only [mul_zero] at hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    apply div_nonneg _ (div_nonneg (by linarith) (sq_nonneg _))
    exact sub_nonneg.mpr (sum_le_sum fun p _ => distinctMarkedCoeff_le select p)
  · filter_upwards [eventually_ge_atTop (1024:ℝ)] with x hx
    have hx₀:0 ≤ x:=by linarith
    let S:=squareExceptionShell x (x^(1/10:ℝ))
    have hfilter:(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter (· ∈ S) = S:=by
      ext p
      exact ⟨fun h => (mem_filter.mp h).2,fun h =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩⟩
    have hcount:shell (markedCoeff select) x - shell (distinctMarkedCoeff select) x ≤
        10 * (S.card:ℝ):=by
      unfold shell
      rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ p ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊, if p ∈ S then (10:ℝ) else 0:=by
          apply sum_le_sum
          intro p hp
          by_cases he:p ∈ S
          · rw [if_pos he]
            have hpx:=((mem_shell_interval hx₀).mp hp).1
            have hp':1024 < p:=by exact_mod_cast hx.trans_lt hpx
            have hnonnull:0 ≤ distinctMarkedCoeff select p :=
              mul_nonneg (roughCoeff_nonneg p) (Nat.cast_nonneg _)
            linarith [markedCoeff_le_ten select hp']
          · rw [markedCoeff_eq_distinct_of_no_square_exception select hx₀ hp he,if_neg he,sub_self]
        _ = _ := by rw [← sum_filter,hfilter]; simp [mul_comm]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcount (div_nonneg hx₀ (sq_nonneg _))
theorem eventually_marked_shell_upper_of_distinct (select:ℕ → ℕ → Bool)
    {m a:ℝ} (hgap:m < a)
    (hm : ∀ᶠ x:ℝ in atTop,shell (distinctMarkedCoeff select) x ≤ m * countScale x) :
    ∀ᶠ x:ℝ in atTop,shell (markedCoeff select) x ≤ a * countScale x:=by
  have h:=(marked_shell_distinct_error_tendsto select).eventually_lt_const (sub_pos.mpr hgap)
  filter_upwards [h,hm,eventually_ge_atTop (2:ℝ)] with x hx hmx hx₂
  have hscale:0 < countScale x:=div_pos (by linarith) (sq_pos_of_pos (log_pos (by linarith)))
  have herr:=(div_lt_iff₀ hscale).mp hx
  linarith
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
theorem distinctMarkedShell_le_sum_markedSifted {x z:ℝ}
    (hx:0 ≤ x) (hz:z^10 ≤ x) (select:ℕ → ℕ → Bool) (S:Finset ℕ)
    (hS : ∀ p ∈ shellPrimes x,p ∈ roughPrimes p →
      ∀ q ∈ ((marked p).filter (select p)).toFinset,q ∈ S) :
    shell (distinctMarkedCoeff select) x ≤ ∑ q ∈ S,markedSifted x z q:=by
  let A (p q:ℕ):ℝ:=if q ∣ p+2 then
    if ((p+2)/q).Coprime ((oddSievePrimes z).prod id) then 1 else 0 else 0
  have hn (p q:ℕ):0 ≤ A p q:=by unfold A; split_ifs <;> norm_num
  calc
    _ = ∑ p ∈ shellPrimes x,distinctMarkedCoeff select p:=by
      unfold shell shellPrimes
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp:p.Prime
      · simp [hp]
      · have hr:p ∉ roughPrimes p:=fun h => hp (mem_filter.mp h).2.1
        simp [hp,hr,distinctMarkedCoeff,roughCoeff]
    _ = ∑ p ∈ shellPrimes x, ∑ _ ∈ ((marked p).filter (select p)).toFinset,roughCoeff p:=by
      apply sum_congr rfl
      intro p _
      simp [distinctMarkedCoeff,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ p ∈ shellPrimes x, ∑ q ∈ S,A p q:=by
      apply sum_le_sum
      intro p hp
      by_cases hr:p ∈ roughPrimes p
      · have hpr:=coprime_shift_of_rough_of_cutoff hr (hz.trans ((mem_shellPrimes hx).mp hp).1.1.le)
        calc
          _ = ∑ q ∈ ((marked p).filter (select p)).toFinset,A p q:=by
            apply sum_congr rfl
            intro q hq
            have hf:=(List.mem_filter.mp (List.mem_toFinset.mp hq)).1
            have hfac:=(List.mem_filter.mp hf).1
            have hdiv:=(Nat.mem_primeFactorsList_iff_dvd (by omega)
              (Nat.prime_of_mem_primeFactorsList hfac)).mp hfac
            have hd:(p+2)/q ∣ p+2 :=
              ⟨q,(Nat.div_mul_cancel hdiv).symm⟩
            change roughCoeff p = (if q ∣ p+2 then
              if ((p+2)/q).Coprime ((oddSievePrimes z).prod id) then 1 else 0 else 0)
            rw [if_pos hdiv,if_pos (hpr.of_dvd_left hd)]
            simp [roughCoeff,hr]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hS p hp hr) (fun q _ _ => hn p q)
      · simpa [roughCoeff,hr] using (sum_nonneg fun q (_ : q ∈ S) => hn p q)
    _ = _ := by
      rw [sum_comm]
      unfold markedSifted sequenceSifted primeShiftMultiples
      simp only [sum_filter,A]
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
        exact if_neg (fun h => coprime_sieve_iff.mp hz _ (mem_sdiff.mp hr).1 h.1)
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
      have h₀R:r₀ ∈ R:=mem_sdiff.mpr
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
              have hmem:r ∈ B:=mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h.1⟩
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
def scaledMass (J:MarkState) (K δ:ℝ):ℝ :=
  (K/δ)*J.reciprocalMass
end MarkState
end
end H1AWu
end
/- H1AWuIterationTransfer -/
section
open Finset Filter Real H1Transfer
open scoped Topology
namespace H1AWu
noncomputable section
structure MarkedShell where
  marks:MarkState
  remaining:ℝ
  cutoff:ℝ
def MarkedShell.sifted (S:MarkedShell) (x:ℝ):ℝ :=
  S.marks.sifted x S.cutoff
def MarkedShell.mass (S:MarkedShell) (K:ℝ):ℝ :=
  S.marks.scaledMass K S.remaining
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
theorem twinEulerConstant_ge_66003 (hh:TailShellFacts):(66003/100000:ℝ) ≤ twinEulerConstant :=
  (by exact (by norm_num:(66003/100000:ℝ) ≤ 66015/100000).trans hh.euler)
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
def selectAfter (p q:ℕ):Bool := !(throughCubeRoot p q)
def tailPrimeBand (x:ℝ):Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2
theorem selected_after_iff {p q:ℕ} :
    q ∈ ((marked p).filter (selectAfter p)).toFinset ↔
      q ∈ (p+2).primeFactorsList ∧ q^5 ≤ p^2 ∧ p < q^3:=by
  simp [selectAfter,throughCubeRoot,marked,and_assoc,and_left_comm,and_comm]
theorem selected_after_mem_band {x:ℝ} {p q:ℕ}
    (hx:0 ≤ x) (hp:p ∈ shellPrimes x)
    (hq:q ∈ ((marked p).filter (selectAfter p)).toFinset) :
    q ∈ tailPrimeBand x:=by
  obtain ⟨hfac,hfive,hthree⟩:=selected_after_iff.mp hq
  obtain ⟨⟨hpx,hp2x⟩,hprime⟩:=(mem_shellPrimes hx).mp hp
  have hqp:=Nat.prime_of_mem_primeFactorsList hfac
  have hdiv:q ∣ p+2 :=
    (Nat.mem_primeFactorsList_iff_dvd (by omega) hqp).mp hfac
  have hqbound:(q:ℝ) ≤ 2*x+2:=by
    have hqp2:q ≤ p+2:=Nat.le_of_dvd (by omega) hdiv
    have hqp2':(q:ℝ) ≤ (p:ℝ)+2:=by exact_mod_cast hqp2
    linarith
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff (by linarith)).mpr hqbound⟩,
    hqp, ?_, ?_⟩
  · exact hpx.trans (by exact_mod_cast hthree)
  · have hfive':(q:ℝ)^5 ≤ (p:ℝ)^2:=by exact_mod_cast hfive
    exact hfive'.trans (pow_le_pow_left₀ (Nat.cast_nonneg p) hp2x 2)
theorem tail_shell_le_band_sifted {x z:ℝ}
    (hx:0 ≤ x) (hz:z^10 ≤ x) :
    shell (distinctMarkedCoeff selectAfter) x ≤
      ∑ q ∈ tailPrimeBand x,markedSifted x z q :=
  distinctMarkedShell_le_sum_markedSifted hx hz selectAfter (tailPrimeBand x)
    (fun _ hp _ _ hq => selected_after_mem_band hx hp hq)
theorem band_log_range {x:ℝ} {q:ℕ} (hx:1 < x)
    (hq:q ∈ tailPrimeBand x) :
    1/3 < log (q:ℝ) / log x ∧
      log (q:ℝ) / log x ≤ 2/5 + (2/5) * (log 2 / log x):=by
  obtain ⟨_, hprime,hlo,hhi⟩:=mem_filter.mp hq
  have hx0:0 < x:=lt_trans zero_lt_one hx
  have hq0:0 < (q:ℝ):=by exact_mod_cast hprime.pos
  have hlx:0 < log x:=log_pos hx
  have hloLog:=log_lt_log hx0 hlo
  rw [log_pow] at hloLog
  have hhiLog:=log_le_log (pow_pos hq0 5) hhi
  rw [log_pow,log_pow,log_mul (by norm_num:(2:ℝ) ≠ 0) hx0.ne'] at hhiLog
  constructor
  · apply (lt_div_iff₀ hlx).mpr
    norm_num at hloLog
    linarith
  · apply (div_le_iff₀ hlx).mpr
    have hid:(2/5 + (2/5) * (log 2 / log x)) * log x =
        (2/5) * log x + (2/5) * log 2:=by field_simp
    rw [hid]
    norm_num at hhiLog
    linarith
end
end H1Tail
end

section
open Finset Real H1Tail H1Transfer H1ShellCounts
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators

private theorem tailStrip_eq (x:ℝ) (c:ℕ → Prop) [DecidablePred c] :
    (∑ q ∈ (tailPrimeBand x).filter c,markedSifted x (x^(1/10:ℝ)) q) =
    (∑ q ∈ (Icc 0 ⌊2*x+2⌋₊).filter
      (fun q:ℕ => q.Prime ∧ x < (q:ℝ)^3 ∧ (q:ℝ)^5 ≤ (2*x)^2 ∧ c q),
      ∑ p ∈ ((Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime).filter (fun p => q ∣ p+2),
        if ((p+2)/q).Coprime
          (((range (⌊x^(1/10:ℝ)⌋₊+1)).filter
            (fun p:ℕ => p.Prime ∧ 2 < p ∧ (p:ℝ) < x^(1/10:ℝ))).prod id)
        then (1:ℝ) else 0):=by
  refine sum_congr ?_ ?_
  · ext q
    simp only [tailPrimeBand,mem_filter]
    tauto
  · intro q _
    simp only [markedSifted,sequenceSifted,primeShiftMultiples,shellPrimes,TwinH2.oddSievePrimes]
    congr!
end

/- H1IntegratedTailEndpoints -/
section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace H1Integrated
noncomputable section
section
theorem eventually_tail_lower_endpoint_sifted_le (hh:TailShellFacts) :
    ∀ᶠ x:ℝ in atTop,
      (∑ q ∈ (H1Tail.tailPrimeBand x).filter (fun q:ℕ => (q:ℝ)^3 ≤ 2*x),
        markedSifted x (x^(1/10:ℝ)) q) ≤ 20*twinEulerConstant*(1/1000000)*countScale x :=
  (by simpa only [tailStrip_eq,countScale,twinEulerConstant] using hh.lower)
end
end
end H1Integrated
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
/- H1AWuPhysicalPanels -/
section
open Finset Real H1Transfer
namespace H1AWu
noncomputable section
def MarkedShell.atSieveParameter (J:MarkState) (x δ s:ℝ):MarkedShell :=
  ⟨J,δ,x^(δ/s)⟩
end
end H1AWu
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t:ℝ):ℝ:=(2-4*t)/3-1/1000000
def weight (t:ℝ):ℝ:=(97519/100000)/(5*level t)
def rightEdge:ℝ:=40000001/100000000
theorem level_pos {t:ℝ} (ht:t ≤ rightEdge):0 < level t:=by
  unfold level
  unfold rightEdge at ht
  linarith only [ht]
theorem weight_mono {a t:ℝ} (ha:a ≤ t) (ht:t ≤ rightEdge) :
    weight a ≤ weight t:=by
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (level_pos ht))
  unfold level
  linarith only [ha]
theorem uniform_outer_cost :
    (∫ t in (1/3:ℝ)..rightEdge,weight t/t) < 2027865/10000000:=by
  let S:ℝ:=(3/4)*(2/3-1/1000000)
  let c:ℝ:=2*(97519/100000)/(5*(2/3-1/1000000))
  have hS:rightEdge < S:=by norm_num [S,rightEdge]
  have hab:(1/3:ℝ) ≤ rightEdge:=by norm_num [rightEdge]
  have hfun:(fun t:ℝ => weight t/t) = fun t => c*(S/(2*t*(S-t))):=by
    funext t
    have hD:level t = (4/3)*(S-t):=by unfold level S; ring
    rw [weight,hD]
    simp only [div_eq_mul_inv,mul_inv_rev]
    unfold c S
    ring
  rw [hfun,intervalIntegral.integral_const_mul,
    WuGrid.twoThreshold_panel_mass (by norm_num) hab hS]
  let z:=rightEdge*(S-1/3)/(1/3*(S-rightEdge))
  have hlog:log z ≤ 693151/1000000:=by
    refine (WuGrid.log_bounds_of_atanh 6 (x:=z) (by norm_num [z,S,rightEdge])).2.trans ?_
    norm_num [WuGrid.logPartial,Finset.sum_range_succ,z,S,rightEdge]
  change c*(log z/2) < _
  calc
    _ ≤ c*((693151/1000000)/2):=mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog (by norm_num)) (by norm_num [c])
    _ < _ := by norm_num [c]
def markTime (x:ℝ) (q:ℕ):ℝ:=chenAngle x 1 q
theorem interior_time {x:ℝ} {q:ℕ} (hx:1 < x) (hq:q ∈ tailInteriorPrimeBand x) :
    1/3 < markTime x q ∧ markTime x q ≤ 2/5:=by
  obtain ⟨h,_,h5⟩:=mem_filter.mp hq
  have hq₀:0 < (q:ℝ):=by exact_mod_cast (mem_filter.mp h).2.1.pos
  have hpow:=log_le_log (pow_pos hq₀ 5) h5
  rw [log_pow,log_pow] at hpow
  simp only [markTime,chenAngle,one_mul]
  refine ⟨(band_log_range hx h).1,(div_le_iff₀ (log_pos hx)).mpr ?_⟩
  norm_num at hpow
  linarith only [hpow]
section
theorem eventually_interior_weight (hh:TailShellFacts) :
    ∀ᶠ x:ℝ in atTop,
      (∑ q ∈ tailInteriorPrimeBand x,1/(q:ℝ)*weight (markTime x q)) ≤
        202787/1000000:=by
  have hab:(1/3:ℝ) ≤ rightEdge:=by norm_num [rightEdge]
  have hd:ContinuousOn level (Set.Icc (1/3) rightEdge):=by unfold level; fun_prop
  have hc:ContinuousOn weight (Set.Icc (1/3) rightEdge) :=
    continuousOn_const.div (continuousOn_const.mul hd)
      (fun t ht => (mul_pos (by norm_num:(0:ℝ) < 5) (level_pos ht.2)).ne')
  have hn (t:ℝ) (ht:t ∈ Set.Icc (1/3) rightEdge):0 ≤ weight t :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (level_pos ht.2).le)
  filter_upwards [eventually_gt_atTop (8:ℝ),
    eventually_switchingPrimes_weighted_upper hh (by norm_num:(0:ℝ) < 1/3) hab
      (by norm_num:(0:ℝ) < 1) (by norm_num:(0:ℝ) < 1/2000000) hc hn]
      with x hx hw
  have hx₁:1 < x:=by linarith
  have hsub:tailInteriorPrimeBand x ⊆ switchingPrimes (x^(1*(1/3):ℝ)) (x^(1*rightEdge)):=by
    intro q hq
    have hp:=(mem_filter.mp (mem_filter.mp hq).1).2.1
    have ht:=interior_time hx₁ hq
    have hq₂:2 < q:=by
      have hqt:(2:ℝ) < q:=by
        by_contra! h
        have hgt:=(mem_filter.mp (mem_filter.mp hq).1).2.2.1
        linarith only [hx,hgt,pow_le_pow_left₀ (Nat.cast_nonneg q) h 3]
      exact_mod_cast hqt
    have he:=rpow_chenAngle hx₁ (by norm_num:(0:ℝ) < 1) hp.pos
    refine mem_switchingPrimes.mpr ⟨hp,hq₂,?_,?_⟩
    · rw [← he]
      exact rpow_le_rpow_of_exponent_le hx₁.le (mul_le_mul_of_nonneg_left ht.1.le zero_le_one)
    · rw [← he]
      exact rpow_lt_rpow_of_exponent_lt hx₁
        (mul_lt_mul_of_pos_left (ht.2.trans_lt (by norm_num [rightEdge])) zero_lt_one)
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ((hw 1 le_rfl).trans ?_)
  · intro q hq _
    have ht:=chenAngle_mem_Ico hx₁ (by norm_num:(0:ℝ) < 1) hq
    exact mul_nonneg (by positivity) (hn _ ⟨ht.1,ht.2.le⟩)
  · linarith only [uniform_outer_cost]
end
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
def root (x a b:ℝ):MarkedShell :=
  MarkedShell.atSieveParameter (MarkState.root (box x a b)) x (level a) (9/4)
def scale (x:ℝ):ℝ:=4*twinEulerConstant*countScale x
def RootBound (a b:ℝ):Prop :=
  ∀ᶠ x:ℝ in atTop,(root x a b).sifted x ≤
    (97519/100000)*(root x a b).mass (scale x)
end H1Tail.Uniform
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
def edge:ℝ:=2/5-1/100000000
section
theorem edge_bound (hh:TailShellFacts) :
    ∀ᶠ x:ℝ in atTop, ∀ S:Finset ℕ,
      (∀ q ∈ S,q ∈ tailPrimeBand x ∧ x^edge < (q:ℝ)) →
      (∑ q ∈ S,markedSifted x (x^(1/10:ℝ)) q) ≤
        20*twinEulerConstant*(1/1000000)*countScale x :=
  by
    filter_upwards [hh.upper] with x hx
    intro S hS
    refine le_trans (sum_le_sum_of_subset_of_nonneg (s:=S)
      (t:=(tailPrimeBand x).filter (fun q:ℕ => x^edge < (q:ℝ))) ?_ ?_) ?_
    · intro q hq
      exact mem_filter.mpr (hS q hq)
    · intro q _ _
      exact MathlibNt.SieveTheory.LiLiuPrereqWF.sequenceSifted_nonneg ..
    · change (∑ q ∈ (tailPrimeBand x).filter (fun q:ℕ => x^edge < (q:ℝ)),
        markedSifted x (x^(1/10:ℝ)) q) ≤ 20*twinEulerConstant*(1/1000000)*countScale x
      rw [tailStrip_eq]
      simp only [edge,countScale,twinEulerConstant]
      convert hx using 1 <;> congr!
end
end H1Tail.Uniform
end
end
/- H1TwinConstantRefined -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
section
theorem twinEulerConstant_ge_66015 (hh:TailShellFacts):(66015/100000:ℝ) ≤ twinEulerConstant :=
  hh.euler
end
end
end TwinH2.Iwaniec
end
/- H1WuTrim -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform.Trim
def Rows:Prop :=
  ∀ a b:ℝ,1/3 ≤ a → a < b → b ≤ edge → b-a ≤ 1/100000000 → RootBound a b
section
private theorem scale_nonneg_part2 (hh:TailShellFacts) {x:ℝ} (hx:0 ≤ x):0 ≤ scale x:=by
  have hC:0 ≤ twinEulerConstant :=
    (by norm_num:(0:ℝ) ≤ 66003/100000).trans (TwinH2.Iwaniec.twinEulerConstant_ge_66003 hh)
  unfold scale countScale
  exact mul_nonneg (mul_nonneg (by norm_num) hC) (div_nonneg hx (sq_nonneg _))
end
private def Controlled_part2 (a b:ℝ):Prop :=
  ∀ᶠ x:ℝ in atTop,
    (∑ q ∈ box x a b,markedSifted x (x^(1/10:ℝ)) q) ≤
      (5*scale x)*(∑ q ∈ box x a b,1/(q:ℝ)*weight (markTime x q))
section
private theorem controlled_short_part2 (hh:TailShellFacts) {a b:ℝ} (ha:1/3 ≤ a) (hb:b ≤ edge)
    (h:RootBound a b):Controlled_part2 a b:=by
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hroot hx
  have hs:=scale_nonneg_part2 hh (zero_lt_one.trans hx).le
  have hcut:x^(level a/(9/4)) ≤ x^(1/10:ℝ) :=
    rpow_le_rpow_of_exponent_le hx.le (by unfold level; linarith only [ha])
  have hshift (q:ℕ):markedSifted x (x^(1/10:ℝ)) q ≤ markedSifted x (x^(level a/(9/4))) q:=by
    rw [H1AWu.markedSifted_buchstab q hcut]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      MathlibNt.SieveTheory.LiLiuPrereqWF.sequenceSifted_nonneg ..)
  have hr:(∑ q ∈ box x a b,markedSifted x (x^(level a/(9/4))) q) ≤
      (97519/100000)*((scale x/level a)*(∑ q ∈ box x a b,1/(q:ℝ))):=by
    simpa only [root,MarkedShell.atSieveParameter,MarkedShell.sifted,MarkedShell.mass,
      MarkState.sifted,MarkState.scaledMass,MarkState.root,MarkState.reciprocalMass,one_mul] using hroot
  refine (sum_le_sum (s:=box x a b) (fun q _ => hshift q)).trans (hr.trans ?_)
  calc
    _ = (5*scale x)*(∑ q ∈ box x a b,1/(q:ℝ)*weight a):=by
      rw [← sum_mul,weight]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mul_nonneg (by norm_num) hs)
      intro q hq
      have ht:=(mem_filter.mp hq).2
      exact mul_le_mul_of_nonneg_left (weight_mono ht.1.le
        (ht.2.trans (hb.trans (by norm_num [edge,rightEdge])))) (by positivity)
end
private theorem box_sum_part2 (x:ℝ) {a c b:ℝ} (hac:a ≤ c) (hcb:c ≤ b) (f:ℕ → ℝ) :
    (∑ q ∈ box x a b,f q) = (∑ q ∈ box x a c,f q)+(∑ q ∈ box x c b,f q):=by
  unfold box
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rcases le_or_gt (markTime x q) c with h | h
  · simp [h,h.trans hcb,not_lt.mpr h]
  · simp [h,hac.trans_lt h,not_le.mpr h]
private theorem controlled_join_part2 {a c b:ℝ} (hac:a ≤ c) (hcb:c ≤ b)
    (h₁:Controlled_part2 a c) (h₂:Controlled_part2 c b):Controlled_part2 a b:=by
  filter_upwards [h₁,h₂] with x h₁x h₂x
  rw [box_sum_part2 x hac hcb,box_sum_part2 x hac hcb (fun q => 1/(q:ℝ)*weight (markTime x q)),mul_add]
  exact add_le_add h₁x h₂x
section
private theorem controlled_bounded_part2 (hh:TailShellFacts) (h:Rows) (n:ℕ) :
    ∀ a b:ℝ,1/3 ≤ a → a < b → b ≤ edge → b-a ≤ (n:ℝ)/100000000 → Controlled_part2 a b:=by
  induction n with
  | zero =>
    intro a b _ hab _ hlen
    norm_num at hlen
    linarith
  | succ n ih =>
    intro a b ha hab hb hlen
    by_cases hs:b-a ≤ 1/100000000
    · exact controlled_short_part2 hh ha hb (h a b ha hab hb hs)
    let c:=a+1/100000000
    have hac:a < c:=by dsimp only [c]; linarith
    have hcb:c < b:=by dsimp only [c]; linarith
    have hc:=hcb.le.trans hb
    apply controlled_join_part2 hac.le hcb.le (controlled_short_part2 hh ha hc
      (h a c ha hac hc (by dsimp only [c]; linarith)))
    apply ih c b (ha.trans hac.le) hcb hb
    push_cast at hlen
    dsimp only [c]
    linarith
end
section
theorem inner (hh:TailShellFacts) (h:Rows) :
    ∀ᶠ x:ℝ in atTop,
      (∑ q ∈ box x (1/3) edge,markedSifted x (x^(1/10:ℝ)) q) ≤
        20*twinEulerConstant*(202787/1000000)*countScale x:=by
  have hfull:=controlled_bounded_part2 hh h 6666667 (1/3) edge le_rfl (by norm_num [edge])
    le_rfl (by norm_num [edge])
  filter_upwards [hfull,eventually_interior_weight hh,eventually_gt_atTop (1:ℝ)] with x hc hw hx
  have hpart:(∑ q ∈ box x (1/3) edge,1/(q:ℝ)*weight (markTime x q)) ≤
      202787/1000000:=by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hw
    intro q hq _
    have ht:=(interior_time hx hq).2.trans (by norm_num [rightEdge]:(2/5:ℝ) ≤ rightEdge)
    have:=level_pos ht
    unfold weight
    positivity
  refine hc.trans ((mul_le_mul_of_nonneg_left hpart
    (mul_nonneg (by norm_num) (scale_nonneg_part2 hh (zero_lt_one.trans hx).le))).trans_eq ?_)
  unfold scale
  ring
end
theorem middle {x:ℝ} (hx:1 < x) {q:ℕ} (hq:q ∈ tailPrimeBand x)
    (hl:2*x < (q:ℝ)^3) (hu:(q:ℝ) ≤ x^edge):q ∈ box x (1/3) edge:=by
  have hx₀:=zero_lt_one.trans hx
  have h₅:(q:ℝ)^5 ≤ x^2:=by
    have hb:=hu.trans (rpow_le_rpow_of_exponent_le hx.le
      (show edge ≤ (2/5:ℝ) by norm_num [edge]))
    refine (pow_le_pow_left₀ (Nat.cast_nonneg q) hb 5).trans_eq ?_
    rw [← rpow_natCast,← rpow_mul hx₀.le]
    norm_num
  have hm:q ∈ tailInteriorPrimeBand x:=mem_filter.mpr ⟨hq,hl,h₅⟩
  refine mem_filter.mpr ⟨hm,(interior_time hx hm).1,?_⟩
  apply (rpow_le_rpow_left_iff hx).mp
  have hp:=rpow_chenAngle hx (by norm_num:(0:ℝ) < 1) (mem_filter.mp hq).2.1.pos
  rw [one_mul] at hp
  exact hp.le.trans hu
section
theorem all (hh:TailShellFacts) (h:Rows) :
    ∀ᶠ x:ℝ in atTop,
      (∑ q ∈ tailPrimeBand x,markedSifted x (x^(1/10:ℝ)) q) ≤
        20*twinEulerConstant*(202789/1000000)*countScale x:=by
  filter_upwards [inner hh h,H1Integrated.eventually_tail_lower_endpoint_sifted_le hh,
    edge_bound hh,eventually_gt_atTop (1:ℝ)] with x hi hl hu hx
  let S:=tailPrimeBand x
  let w (q:ℕ):=markedSifted x (x^(1/10:ℝ)) q
  let E:=S.filter (fun q:ℕ => x^edge < (q:ℝ))
  have he:=hu E (fun q hq => mem_filter.mp hq)
  refine le_trans ?_ ((add_le_add (add_le_add hi hl) he).trans_eq (by ring))
  change (∑ q ∈ S,w q) ≤ (∑ q ∈ box x (1/3) edge,w q) +
    (∑ q ∈ S.filter (fun q:ℕ => (q:ℝ)^3 ≤ 2*x),w q) + ∑ q ∈ E,w q
  have hb:box x (1/3) edge ⊆ S:=(filter_subset _ _).trans (filter_subset _ _)
  have hi':S.filter (fun q => q ∈ box x (1/3) edge) = box x (1/3) edge:=by
    ext q
    rw [mem_filter,and_iff_right_of_imp (fun h => hb h)]
  rw [← hi']
  simp only [E,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hw:0 ≤ w q:=MathlibNt.SieveTheory.LiLiuPrereqWF.sequenceSifted_nonneg ..
  by_cases h₁:(q:ℝ)^3 ≤ 2*x
  · split_ifs <;> linarith only [hw]
  by_cases h₂:x^edge < (q:ℝ)
  · split_ifs <;> linarith only [hw]
  rw [if_pos (middle hx hq (lt_of_not_ge h₁) (le_of_not_gt h₂)),if_neg h₁,if_neg h₂]
  simp
end
end H1Tail.Uniform.Trim
end
end
/- H1WuTrimReturn -/
section
noncomputable section
open Filter Finset Real H1ShellCounts TwinH2 H1Transfer H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox
open scoped Topology
namespace H1Joint
section
private theorem twin_positive (hh:TailShellFacts):0 < twinEulerConstant :=
  (by norm_num:(0:ℝ) < 66015/100000).trans_le (TwinH2.Iwaniec.twinEulerConstant_ge_66015 hh)
end
section
theorem tail_trimmed (hh:TailShellFacts) (h:Uniform.Trim.Rows) :
    ∀ᶠ x:ℝ in atTop,shell (markedCoeff (fun p q => !(throughCubeRoot p q))) x ≤
      20*twinEulerConstant*(202790/1000000)*countScale x:=by
  have hg:20*twinEulerConstant*(202789/1000000) <
      20*twinEulerConstant*(202790/1000000) :=
    mul_lt_mul_of_pos_left (by norm_num) (mul_pos (by norm_num) (twin_positive hh))
  apply eventually_marked_shell_upper_of_distinct selectAfter hg
  filter_upwards [Uniform.Trim.all hh h,eventually_ge_atTop (0:ℝ)] with x hbx hx
  have hcut:(x^(1/10:ℝ))^10 ≤ x:=by
    rw [← rpow_natCast,← rpow_mul hx]
    norm_num
  exact (tail_shell_le_band_sifted hx hcut).trans hbx
end
end H1Joint
end
end
open Filter Finset Real H1Tail H1Tail.Uniform H1AWu H1Transfer TwinH2 H1ShellCounts
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1.H4:=by
  rintro ⟨hrec,heuler⟩ hrows hlo hup
  have hR:H1Tail.Uniform.Trim.Rows:=by
    intro a b ha hab hb hd
    have h:=hrows a b ha hab hb hd
    filter_upwards [h] with x hx
    simpa only [RootBound,root,MarkedShell.atSieveParameter,MarkedShell.sifted,
      MarkedShell.mass,MarkState.sifted,MarkState.scaledMass,MarkState.root,
      MarkState.reciprocalMass,one_mul,H1Tail.Uniform.scale,countScale,H1Tail.Uniform.level,H1Tail.Uniform.box,twinEulerConstant,
      tailInteriorPrimeBand,tailPrimeBand,markTime,chenAngle,markedSifted,sequenceSifted,
      oddSievePrimes,primeShiftMultiples,shellPrimes,Finset.filter_filter,and_assoc]
      using hx
  let hh:TailShellFacts:=⟨hlo,hup,hrec,heuler⟩
  have h:=H1Joint.tail_trimmed hh hR
  filter_upwards [h] with x hx
  have hx':H1ShellCounts.shell (H1Transfer.markedCoeff (fun p q => !(H1Transfer.throughCubeRoot p q))) x ≤
      20*twinEulerConstant*(202790/1000000)*countScale x:=hx
  simpa only [H1ShellCounts.shell,H1Transfer.markedCoeff,H1Transfer.roughCoeff,
    H1Transfer.roughPrimes,H1Transfer.marked,H1Transfer.throughCubeRoot,
    countScale,twinEulerConstant,Finset.mem_filter,Finset.mem_Icc,le_refl,and_true,
    ite_mul,one_mul,zero_mul] using hx'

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
