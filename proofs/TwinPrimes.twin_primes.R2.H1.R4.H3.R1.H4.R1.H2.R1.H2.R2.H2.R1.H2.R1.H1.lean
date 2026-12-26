import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib
/-! The finite Wu policy with explicit physical and ordinary panel inputs.
Selected and adapted in part from Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0). -/

section
open Filter Finset Real
open scoped Topology Classical BigOperators

abbrev MiddleMertens := Fact (∃ M K:ℝ, ∀ n:ℕ,2 ≤ n →
  |(∑ p ∈ (range (n+1)).filter Nat.Prime,(1:ℝ)/p) - (log (log n) + M)| ≤ K/log n)

end
noncomputable section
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
/- H1BTypeIIFullLevelWuGridIteration -/
section
namespace H1Tail.WuGrid
abbrev Panels:=List (ℕ × ℕ)
end H1Tail.WuGrid
end
/- H1BTypeIIFullLevelWuGridKernels -/
section
noncomputable section
open MeasureTheory Real Set
open scoped Interval
namespace H1Tail.WuGrid
theorem buchstab_panel_mass {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
    (∫ u in a..b,(1:ℝ)/u) = log (b/a):=by
  have hpos (u:ℝ) (hu:u ∈ [[a,b]]):0 < u:=by
    rw [uIcc_of_le hab] at hu
    exact ha.trans_le hu.1
  have hderiv (u:ℝ) (hu:u ∈ [[a,b]]):HasDerivAt log (1/u) u:=by
    simpa only [one_div] using Real.hasDerivAt_log (hpos u hu).ne'
  have hcont:ContinuousOn (fun u:ℝ => 1/u) [[a,b]] :=
    continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    log_div (ha.trans_le hab).ne' ha.ne']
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
/- H1WuLimitRows -/
section
noncomputable section
open MeasureTheory Filter Real Set
open scoped Interval Topology
namespace H1Tail.Flow
abbrev Fn:=ℝ → ℝ
abbrev Amount:=ℝ → ℝ → Fn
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
theorem Lower.weaken (hf:Lower M f c) (hp:Positive M) (h:d ≤ c):Lower M f d:=by
  intro ε he
  filter_upwards [hf ε he,hp] with x hx hm
  exact (mul_le_mul_of_nonneg_right (sub_le_sub h le_rfl) hm).trans hx
theorem Lower.plus (hf:Lower M f c) (hg:Lower M g d) :
    Lower M (fun x => f x+g x) (c+d):=by
  intro ε he
  filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with x hx hy
  linarith only [hx,hy]
theorem Lower.zero (hp:Positive M):Lower M (fun _ => 0) 0:=by
  intro ε he
  filter_upwards [hp] with x hx
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx
theorem Lower.close (_hp:Positive M) (h : ∀ δ > (0:ℝ),Lower M f (c-δ)) :
    Lower M f c:=by
  intro ε he
  filter_upwards [h _ (half_pos he) _ (half_pos he)] with x hx
  linarith only [hx]
theorem Lower.transfer (hf:Lower N f c) (hp:Positive M) {r:Fn} {a:ℝ}
    (hr:Tendsto r atTop (𝓝 a)) (hN : ∀ᶠ x in atTop,N x = r x*M x) :
    Lower M f (c*a):=by
  intro ε he
  let t:=ε/(2*(|a|+1))
  have ht:0 < t:=div_pos he (by positivity)
  have ht':t*(2*(|a|+1)) = ε:=div_mul_cancel₀ ε (by positivity)
  have hs:c*a-ε < (c-t)*a:=by
    linarith only [ht,ht',mul_le_mul_of_nonneg_left (le_abs_self a) ht.le,
      mul_nonneg ht.le (abs_nonneg a)]
  filter_upwards [hf _ ht,hp,hN,(hr.const_mul (c-t)).eventually (lt_mem_nhds hs)] with x hx hm hn hb
  rw [hn,← mul_assoc] at hx
  exact (mul_le_mul_of_nonneg_right hb.le hm).trans hx
def Joins (F:Amount) (a b:ℝ):Prop :=
  ∀ l m r:ℝ,a ≤ l → l ≤ m → m ≤ r → r ≤ b →
    ∀ᶠ x in atTop,F l m x+F m r x = F l r x
def Triangle (a b:ℝ):Set (ℝ × ℝ):={p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}
theorem compact_triangle (a b:ℝ):IsCompact (Triangle a b):=by
  have h:IsClosed (Triangle a b) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  exact ((isCompact_Icc (a:=a) (b:=b)).prod (isCompact_Icc (a:=a) (b:=b))).of_isClosed_subset h
    (fun _ hp => ⟨⟨hp.1,hp.2.1.trans hp.2.2⟩,hp.1.trans hp.2.1,hp.2.2⟩)
def meshWidth:ℝ:=1/(2:ℝ)^200
theorem meshWidth_pos:0 < meshWidth:=by unfold meshWidth; positivity
theorem mesh_lower {a b:ℝ} {F:Amount} {G:ℝ × ℝ → ℝ}
    (hp:Positive M) (ha:0 < a) (hab:a ≤ b)
    (hj:Joins F a b) (hg:ContinuousOn G (Triangle a b))
    (cells : ∀ l r:ℝ,a ≤ l → l ≤ r → r ≤ b → r-l ≤ meshWidth → Lower M (F l r) (G (l,r)*log (r/l))) :
    Lower M (F a b) (∫ t in a..b,G (t,t)/t):=by
  apply Lower.close hp
  intro δ hδ
  let τ:=δ/(1+log (b/a))
  have hlog:=log_nonneg ((one_le_div ha).mpr hab)
  have hτ:0 < τ:=div_pos hδ (by positivity)
  have hτ':τ*(1+log (b/a)) = δ:=div_mul_cancel₀ δ (by positivity)
  obtain ⟨η,hη,hU⟩:=Metric.uniformContinuousOn_iff.mp
    ((compact_triangle a b).uniformContinuousOn_of_continuous hg) τ hτ
  let κ:=min η meshWidth
  have hκ:0 < κ:=lt_min hη meshWidth_pos
  let f (t:ℝ):=G (t,t)/t
  have hc:ContinuousOn f (Icc a b):=by
    have hd:ContinuousOn (fun t => (t,t)) (Icc a b):=continuousOn_id.prodMk continuousOn_id
    exact (hg.comp hd (fun _ ht => ⟨ht.1,le_rfl,ht.2⟩)).div continuousOn_id
      (fun _ ht => (ha.trans_le ht.1).ne')
  have hi {l r:ℝ} (hl:a ≤ l) (hlr:l ≤ r) (hr:r ≤ b) :
      IntervalIntegrable f volume l r :=
    (hc.mono (Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc hlr
  let target (l r:ℝ):=(∫ t in l..r,f t)-τ*log (r/l)
  have step (l r:ℝ) (hl:a ≤ l) (hlr:l ≤ r) (hr:r ≤ b) (hs:r-l < κ) :
      Lower M (F l r) (target l r):=by
    have hl₀:=ha.trans_le hl
    have hpt (t:ℝ) (ht:t ∈ Icc l r):f t ≤ (G (l,r)+τ)*(1/t):=by
      have hd:dist (t,t) (l,r) < κ:=by
        rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
        constructor <;> constructor <;> linarith only [ht.1,ht.2,hs,hκ]
      have h:=hU (t,t) (show (t,t) ∈ Triangle a b from ⟨hl.trans ht.1,le_rfl,ht.2.trans hr⟩)
        (l,r) (show (l,r) ∈ Triangle a b from ⟨hl,hlr,hr⟩) (hd.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at h
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith only [(abs_lt.mp h).2]) (hl₀.trans_le ht.1).le
    have hcont:ContinuousOn (fun t:ℝ => 1/t) (Icc l r) :=
      continuousOn_const.div continuousOn_id (fun _ ht => (hl₀.trans_le ht.1).ne')
    have hint:=intervalIntegral.integral_mono_on hlr (hi hl hlr hr)
      ((hcont.intervalIntegrable_of_Icc hlr).const_mul (G (l,r)+τ)) hpt
    rw [intervalIntegral.integral_const_mul,WuGrid.buchstab_panel_mass hl₀ hlr] at hint
    exact (cells l r hl hlr hr (hs.le.trans (min_le_right _ _))).weaken hp (by unfold target; linarith only [hint])
  have whole (n:ℕ) : ∀ l r,a ≤ l → l ≤ r → r ≤ b → r-l ≤ (n:ℝ)*(κ/2) →
      Lower M (F l r) (target l r):=by
    induction n with
    | zero =>
      intro l r hl hlr hr hlen
      exact step l r hl hlr hr (by norm_num at hlen; linarith)
    | succ n ih =>
      intro l r hl hlr hr hlen
      by_cases hs:r-l < κ
      · exact step l r hl hlr hr hs
      let m:=l+κ/2
      have hlm:l ≤ m:=by unfold m; linarith
      have hmr:m ≤ r:=by unfold m; linarith
      have h₀:=ha.trans_le hl
      have h₁:=h₀.trans_le hlm
      have h₂:=h₁.trans_le hmr
      have hh:=(step l m hl hlm (hmr.trans hr) (by unfold m; linarith)).plus
        (ih m r (hl.trans hlm) hmr hr (by push_cast at hlen; unfold m; linarith))
      have he:target l m+target m r = target l r:=by
        unfold target
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi hl hlm (hmr.trans hr))
          (hi (hl.trans hlm) hmr hr),log_div h₁.ne' h₀.ne',log_div h₂.ne' h₁.ne',log_div h₂.ne' h₀.ne']
        ring
      rw [he] at hh
      exact hh.mono ((hj l m r hl hlm hmr hr).mono (fun _ h => h.le))
  obtain ⟨n,hn⟩:=exists_nat_gt ((b-a)/(κ/2))
  have hfull:=whole n a b le_rfl hab le_rfl ((div_lt_iff₀ (half_pos hκ)).mp hn).le
  refine hfull.weaken hp ?_
  change (∫ t in a..b,f t)-δ ≤ _
  unfold target
  linarith only [hτ,hτ']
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
theorem jr1965f_integral_recurrence {v u:ℝ} (hv:2 ≤ v) (hvu:v ≤ u) :
    u * jr1965f u = v * jr1965f v + ∫ t in v..u,jr1965F (t - 1) :=
  delayFunction_integral_recurrence jr1965DelayConstant true hv hvu
theorem jr1965F_pos {u:ℝ} (hu:0 < u):0 < jr1965F u:=by
  have hA:0 < jr1965DelayConstant:=by
    unfold jr1965DelayConstant
    positivity
  exact div_pos (lt_of_lt_of_le hA (delayInitial_le_delayWeight hA.le false u)) hu
theorem jr1965f_nonneg {u:ℝ} (hu:0 < u):0 ≤ jr1965f u :=
  div_nonneg (delayStep_nonneg (by unfold jr1965DelayConstant; positivity) _ true u) hu.le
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
theorem monotoneOn_jr1965f:MonotoneOn jr1965f (Ioi 0):=by
  intro x hx y hy hxy
  by_cases hx2:x ≤ 2
  · rw [jr1965f_initial hx2]
    exact jr1965f_nonneg hy
  · exact jr1965f_monotoneOn_of_upper_antitone
      (antitoneOn_jr1965F.mono (fun _ hz => hz.1))
      ⟨(lt_of_not_ge hx2).le,hxy⟩ ⟨by linarith,le_rfl⟩ hxy
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end
end
/- H1BTypeIIFullLevelWuGridDelay -/
section
noncomputable section
open Real Set MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
namespace H1Tail.WuGrid
def upperSieveScaled (s:ℝ):ℝ:=s*(exp (-eulerMascheroniConstant)*jr1965F s)
end H1Tail.WuGrid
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
theorem U_antitone:AntitoneOn U (Ioi 0):=by
  intro x hx y hy h
  exact mul_le_mul_of_nonneg_left (antitoneOn_jr1965F hx hy h) (exp_nonneg _)
theorem V_monotone:MonotoneOn V (Ioi 0):=by
  intro x hx y hy h
  exact mul_le_mul_of_nonneg_left (monotoneOn_jr1965f hx hy h) (exp_nonneg _)
theorem U_cont:ContinuousOn U (Ioi 0):=continuousOn_const.mul continuousOn_jr1965F
theorem V_cont:ContinuousOn V (Ioi 0):=continuousOn_const.mul continuousOn_jr1965f
theorem U_initial {t:ℝ} (ht:0 < t) (ht':t ≤ 3):t*U t = 2:=by
  unfold U
  rw [jr1965F_eq_of_le_three ht',exp_neg]
  field_simp [(exp_pos eulerMascheroniConstant).ne',ht.ne']
theorem V_initial {t:ℝ} (ht:t ≤ 2):t*V t = 0:=by
  simp [V,jr1965f_initial ht]
theorem U_delay {a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) :
    b*U b = a*U a + ∫ t in (a-1)..(b-1),V t:=by
  rw [← intervalIntegral.integral_comp_sub_right V 1]
  unfold U V
  rw [intervalIntegral.integral_const_mul]
  linear_combination exp (-eulerMascheroniConstant) * jr1965F_integral_recurrence ha hab
theorem V_delay {a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) :
    b*V b = a*V a + ∫ t in (a-1)..(b-1),U t:=by
  rw [← intervalIntegral.integral_comp_sub_right U 1]
  unfold U V
  rw [intervalIntegral.integral_const_mul]
  linear_combination exp (-eulerMascheroniConstant) * jr1965f_integral_recurrence ha hab
private theorem cont_int {f:ℝ → ℝ} (hc:ContinuousOn f (Ioi 0)) {a b:ℝ}
    (ha:0 < a) (hab:a ≤ b):IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hc.mono (fun _ h => ha.trans_le h.1))
private theorem U_scaled_secant {a b t:ℝ} (ha:1 ≤ a) (hcell:2 ≤ a ∨ b ≤ 3)
    (hat:a ≤ t) (htb:t ≤ b) :
    (b-a)*(t*U t) ≤ (b-t)*(a*U a)+(t-a)*(b*U b):=by
  rcases hcell with ha₂ | hb
  · have ha':0 < a-1:=by linarith
    have ht':0 < t-1:=by linarith
    have hL:=intervalIntegral.integral_mono_on (μ:=volume) (sub_le_sub_right hat 1)
      (cont_int V_cont ha' (sub_le_sub_right hat 1))
      (intervalIntegrable_const (c:=V (t-1))) (fun u hu =>
        V_monotone (ha'.trans_le hu.1) ht' hu.2)
    have hR:=intervalIntegral.integral_mono_on (μ:=volume) (sub_le_sub_right htb 1)
      (intervalIntegrable_const (c:=V (t-1)))
      (cont_int V_cont ht' (sub_le_sub_right htb 1)) (fun u hu =>
        V_monotone ht' (ht'.trans_le hu.1) hu.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hL hR
    have hL':t*U t - a*U a ≤ (t-a)*V (t-1):=by
      linarith only [U_delay ha₂ hat,hL]
    have hR':(b-t)*V (t-1) ≤ b*U b-t*U t:=by
      linarith only [U_delay (ha₂.trans hat) htb,hR]
    linarith only [mul_le_mul_of_nonneg_left hL' (sub_nonneg.mpr htb),
      mul_le_mul_of_nonneg_left hR' (sub_nonneg.mpr hat)]
  · have ha':=zero_lt_one.trans_le ha
    rw [U_initial (ha'.trans_le hat) (htb.trans hb),U_initial ha' (hat.trans (htb.trans hb)),
      U_initial ((ha'.trans_le hat).trans_le htb) hb]
    linarith
theorem U_secant {a b t A B:ℝ} (ha:1 ≤ a) (hcell:2 ≤ a ∨ b ≤ 3)
    (hab:a < b) (hat:a ≤ t) (htb:t ≤ b) (hA:U a ≤ A) (hB:U b ≤ B) :
    U t ≤ A+(t-a)*((B-A)/(b-a)):=by
  have ha':=zero_lt_one.trans_le ha
  have ht:=ha'.trans_le hat
  have hbase:=U_scaled_secant ha hcell hat htb
  have hd:=U_antitone ha' (ha'.trans hab) hab.le
  have hcor:=mul_nonneg (mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb))
    (sub_nonneg.mpr hd)
  have h:(b-a)*U t ≤ (b-t)*U a+(t-a)*U b:=by
    apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [hbase,hcor]
  have h':=h.trans (add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr htb))
    (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hat)))
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hab)]
  linarith only [h']
theorem V_tangent {a t:ℝ} (ha:2 ≤ a) (hat:a ≤ t) :
    V t ≤ V a+(t-a)*((U (a-1)-V a)/a):=by
  have ha':0 < a-1:=by linarith
  have ha₀:0 < a:=by linarith
  have hI:=intervalIntegral.integral_mono_on (μ:=volume) (sub_le_sub_right hat 1)
    (cont_int U_cont ha' (sub_le_sub_right hat 1))
    (intervalIntegrable_const (c:=U (a-1))) (fun u hu =>
      U_antitone ha' (ha'.trans_le hu.1) hu.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hI
  have hgo:=mul_nonneg (sub_nonneg.mpr hat)
    (sub_nonneg.mpr (V_monotone ha₀ (ha₀.trans_le hat) hat))
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ ha₀]
  linarith only [hI,V_delay ha hat,hgo]
private theorem affine_integral {a b:ℝ} (x y:ℝ) :
    (∫ t in a..b,x+(t-a)*y) = (b-a)*x+(b-a)^2*y/2:=by
  let P (t:ℝ):=x*t+(t-a)^2*(y/2)
  have hD (t:ℝ) (_ : t ∈ [[a,b]]):HasDerivAt P (x+(t-a)*y) t:=by
    have h:=((hasDerivAt_id' t).const_mul x).fun_add
      ((((hasDerivAt_id' t).sub_const a).pow 2).mul_const (y/2))
    convert h using 1 <;> first | rfl | (norm_num; ring)
  have hc:Continuous (fun t:ℝ => x+(t-a)*y):=by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hc.intervalIntegrable _ _)]
  dsimp only [P]
  ring
theorem U_trapezoid {a b:ℝ} (ha:1 ≤ a) (hcell:2 ≤ a ∨ b ≤ 3) (hab:a < b) :
    (∫ t in a..b,U t) ≤ (b-a)*(U a+U b)/2:=by
  have hc:Continuous (fun t:ℝ => U a+(t-a)*((U b-U a)/(b-a))):=by fun_prop
  have hi:=intervalIntegral.integral_mono_on (μ:=volume) hab.le
    (cont_int U_cont (zero_lt_one.trans_le ha) hab.le) (hc.intervalIntegrable _ _)
    (fun _ ht => U_secant ha hcell hab ht.1 ht.2 le_rfl le_rfl)
  rw [affine_integral] at hi
  refine hi.trans_eq ?_
  field_simp [(sub_pos.mpr hab).ne']
  ring
theorem V_left_integral {a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) :
    (∫ t in a..b,V t) ≤ (b-a)*V a+(b-a)^2*((U (a-1)-V a)/a)/2:=by
  have hc:Continuous (fun t:ℝ => V a+(t-a)*((U (a-1)-V a)/a)):=by fun_prop
  have hi:=intervalIntegral.integral_mono_on (μ:=volume) hab
    (cont_int V_cont (by linarith) hab) (hc.intervalIntegrable _ _)
    (fun _ ht => V_tangent ha ht.1)
  rwa [affine_integral] at hi
end H1Tail.WuGrid
end
end
/- H1WuDelayTable -/
section
noncomputable section
open Real
open scoped Interval
namespace H1Tail.WuGrid
def lowerAdd (k X Y:ℝ):ℝ:=((k+1)*X+k*Y)/(2*k*(k+1))
def upperAdd (n k X Y:ℝ):ℝ :=
  ((2*k-1)*(k-n)*X+k*Y)/(2*k*k*(k-n))
theorem table_lower_cell {n k X Y:ℝ} (hn:0 < n) (hk:n ≤ k)
    (hcell:2*n ≤ k ∨ k+1 ≤ 3*n)
    (hX:(k/n)*U (k/n) ≤ X) (hY:((k+1)/n)*U ((k+1)/n) ≤ Y) :
    ((k+1)/n+1)*V ((k+1)/n+1) ≤ (k/n+1)*V (k/n+1)+lowerAdd k X Y:=by
  have hk₀:=hn.trans_le hk
  have ha:1 ≤ k/n:=(le_div_iff₀ hn).mpr (by simpa)
  have hB:k/n < (k+1)/n:=(div_lt_div_iff_of_pos_right hn).mpr (by linarith)
  have hcell':2 ≤ k/n ∨ (k+1)/n ≤ 3:=by
    rwa [le_div_iff₀ hn,div_le_iff₀ hn]
  rw [V_delay (by linarith only [ha]:2 ≤ k/n+1) (by linarith only [hB]),
    add_sub_cancel_right,add_sub_cancel_right]
  refine add_le_add le_rfl ((U_trapezoid ha hcell' hB).trans ?_)
  calc
    _ = lowerAdd k ((k/n)*U (k/n)) (((k+1)/n)*U ((k+1)/n)):=by
      unfold lowerAdd
      field_simp
      ring
    _ ≤ _ := by
      unfold lowerAdd
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hX (by positivity))
        (mul_le_mul_of_nonneg_left hY hk₀.le)) (by positivity)
theorem table_upper_cell {n k X Y:ℝ} (hn:1 ≤ n) (hk:2*n ≤ k)
    (hX:(k/n)*V (k/n) ≤ X) (hY:((k-n)/n)*U ((k-n)/n) ≤ Y) :
    ((k+1)/n+1)*U ((k+1)/n+1) ≤ (k/n+1)*U (k/n+1)+upperAdd n k X Y:=by
  have hn₀:=zero_lt_one.trans_le hn
  have hk₀:0 < k:=by linarith
  have hkn:0 < k-n:=by linarith
  have ha:2 ≤ k/n:=(le_div_iff₀ hn₀).mpr hk
  have hB:k/n ≤ (k+1)/n:=(div_le_div_iff_of_pos_right hn₀).mpr (by linarith)
  rw [U_delay (by linarith only [ha]:2 ≤ k/n+1) (by linarith only [hB]),
    add_sub_cancel_right,add_sub_cancel_right]
  refine add_le_add le_rfl ((V_left_integral ha hB).trans ?_)
  rw [show k/n-1 = (k-n)/n by field_simp]
  calc
    _ = upperAdd n k ((k/n)*V (k/n)) (((k-n)/n)*U ((k-n)/n)):=by
      unfold upperAdd
      field_simp
      ring
    _ ≤ _ := by
      unfold upperAdd
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hX (mul_nonneg (by linarith) hkn.le))
        (mul_le_mul_of_nonneg_left hY hk₀.le)) (by positivity)
structure DelayBounds (n last:ℕ) (A B:ℕ → ℝ):Prop where
  initialU : ∀ j,n ≤ j → j ≤ 3*n → j ≤ last → 2 ≤ A j
  initialV : ∀ j,n ≤ j → j ≤ 2*n → j ≤ last → 0 ≤ B j
  stepU : ∀ k,2*n ≤ k → k+n+1 ≤ last →
    A (k+n)+upperAdd n k (B k) (A (k-n)) ≤ A (k+n+1)
  stepV : ∀ k,n ≤ k → k+n+1 ≤ last →
    B (k+n)+lowerAdd k (A k) (A (k+1)) ≤ B (k+n+1)
private theorem grid_cell {n k:ℕ} (_hn:0 < n) :
    2*(n:ℝ) ≤ k ∨ (k:ℝ)+1 ≤ 3*n:=by
  exact_mod_cast (show 2*n ≤ k ∨ k+1 ≤ 3*n by omega)
theorem DelayBounds.valid {n last:ℕ} {A B:ℕ → ℝ} (hn:0 < n)
    (D:DelayBounds n last A B) :
    ∀ j,n ≤ j → j ≤ last →
      ((j:ℝ)/n)*U ((j:ℝ)/n) ≤ A j ∧ ((j:ℝ)/n)*V ((j:ℝ)/n) ≤ B j:=by
  have hn₀:0 < (n:ℝ):=Nat.cast_pos.mpr hn
  have hn₁:1 ≤ (n:ℝ):=Nat.one_le_cast.mpr hn
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hlast
    have hj₀:0 < (j:ℝ)/n:=div_pos (Nat.cast_pos.mpr (hn.trans_le hj)) hn₀
    have idx (k:ℕ):((k+n:ℕ):ℝ)/n = (k:ℝ)/n+1:=by
      rw [Nat.cast_add,add_div,div_self hn₀.ne']
    have next (k:ℕ):((k+n+1:ℕ):ℝ)/n = ((k:ℝ)+1)/n+1:=by
      rw [show k+n+1 = k+1+n by omega,idx,Nat.cast_add,Nat.cast_one]
    constructor
    · by_cases h:j ≤ 3*n
      · rw [U_initial hj₀ ((div_le_iff₀ hn₀).mpr (by exact_mod_cast h))]
        exact D.initialU j hj h hlast
      · let k:=j-n-1
        have hk:2*n ≤ k:=by dsimp only [k]; omega
        have he:j = k+n+1:=by dsimp only [k]; omega
        have hprev:=(ih (k+n) (by omega) (by omega) (by omega)).1
        rw [idx] at hprev
        have hX:=(ih k (by omega) (by omega) (by omega)).2
        have hY:=(ih (k-n) (by omega) (by omega) (by omega)).1
        rw [Nat.cast_sub (show n ≤ k by omega)] at hY
        rw [he,next]
        exact (table_upper_cell hn₁ (by exact_mod_cast hk) hX hY).trans
          ((add_le_add hprev le_rfl).trans (D.stepU k hk (by omega)))
    · by_cases h:j ≤ 2*n
      · rw [V_initial ((div_le_iff₀ hn₀).mpr (by exact_mod_cast h))]
        exact D.initialV j hj h hlast
      · let k:=j-n-1
        have hk:n ≤ k:=by dsimp only [k]; omega
        have he:j = k+n+1:=by dsimp only [k]; omega
        have hprev:=(ih (k+n) (by omega) (by omega) (by omega)).2
        rw [idx] at hprev
        have hX:=(ih k (by omega) (by omega) (by omega)).1
        have hY:=(ih (k+1) (by omega) (by omega) (by omega)).1
        rw [Nat.cast_add,Nat.cast_one] at hY
        rw [he,next]
        exact (table_lower_cell hn₀ (by exact_mod_cast hk) (grid_cell hn) hX hY).trans
          ((add_le_add hprev le_rfl).trans (D.stepV k hk (by omega)))
theorem DelayBounds.interpolate {n last k:ℕ} {A B:ℕ → ℝ} (hn:0 < n)
    (D:DelayBounds n last A B) (hk:n ≤ k) (hlast:k+1 ≤ last)
    {x:ℝ} (h₀:(k:ℝ)/n ≤ x) (h₁:x ≤ ((k:ℝ)+1)/n) :
    U x ≤ (k+1-x*n)*(A k/((k:ℝ)/n))+(x*n-k)*(A (k+1)/(((k:ℝ)+1)/n)):=by
  have hn₀:0 < (n:ℝ):=by exact_mod_cast hn
  have hk₀:0 < (k:ℝ):=by exact_mod_cast hn.trans_le hk
  have ha:1 ≤ (k:ℝ)/n:=(le_div_iff₀ hn₀).mpr (by simpa using (Nat.cast_le (α:=ℝ)).mpr hk)
  have hab:(k:ℝ)/n < ((k:ℝ)+1)/n :=
    (div_lt_div_iff_of_pos_right hn₀).mpr (by linarith)
  have hc:2 ≤ (k:ℝ)/n ∨ ((k:ℝ)+1)/n ≤ 3:=by
    rw [le_div_iff₀ hn₀,div_le_iff₀ hn₀]
    exact grid_cell hn
  have hA:=(D.valid hn k hk (by omega)).1
  have hB:=(D.valid hn (k+1) (by omega) hlast).1
  rw [Nat.cast_add,Nat.cast_one] at hB
  have h:=U_secant (A:=A k/((k:ℝ)/n)) (B:=A (k+1)/(((k:ℝ)+1)/n))
    ha hc hab h₀ h₁ ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact hA)) ((le_div_iff₀ (by positivity)).mpr
      (by rw [mul_comm]; exact hB))
  refine h.trans_eq ?_
  rw [show ((k:ℝ)+1)/n-k/n = 1/n by ring]
  field_simp
  ring
end H1Tail.WuGrid
end
end
/- H1WuDelayInteger -/
section
namespace H1Tail.WuGrid.Fixed
open H1Tail.WuGrid
abbrev Pair:=ℕ × ℕ
def ceilDiv (p d:ℕ):ℕ:=(p+d-1)/d
theorem mul_ceilDiv (p:ℕ) {d:ℕ} (hd:0 < d):p ≤ ceilDiv p d*d:=by
  have h:=Nat.mod_add_div (p+d-1) d
  have hlt:=Nat.mod_lt (p+d-1) hd
  rw [mul_comm d] at h
  unfold ceilDiv
  omega
def incU (n k X Y:ℕ):ℕ :=
  ceilDiv ((2*k-1)*(k-n)*X+k*Y) (2*k*k*(k-n))
def incV (k X Y:ℕ):ℕ :=
  ceilDiv ((k+1)*X+k*Y) (2*k*(k+1))
def next (n unit j:ℕ) (r:ℕ → Pair):Pair :=
  let k:=j-n-1
  (if 3*n < j then (r (j-1)).1+incU n k (r k).2 (r (k-n)).1 else 2*unit,
   if 2*n < j then (r (j-1)).2+incV k (r k).1 (r (k+1)).1 else 0)
def read (xs:Array Pair) (i:ℕ):Pair:=(xs[i]?).getD (0,0)
def table (n unit:ℕ):ℕ → Array Pair
  | 0 => #[]
  | j+1 =>
    let xs:=table n unit j
    xs.push (next n unit j (read xs))
theorem table_size (n unit j:ℕ):(table n unit j).size = j:=by
  induction j with
  | zero => simp [table]
  | succ j ih => simp only [table,Array.size_push,ih]
theorem read_stable {n unit j i m:ℕ} (hi:i < j) (hjm:j ≤ m) :
    read (table n unit m) i = read (table n unit j) i:=by
  induction m,hjm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have him:i ≠ m:=(hi.trans_le hm).ne
    simpa only [table,read,Array.getElem?_push,table_size,if_neg him] using ih
theorem entry {n unit j m:ℕ} (hn:0 < n) (hj:j < m) :
    read (table n unit m) j = next n unit j (read (table n unit m)):=by
  have hr:read (table n unit m) j = next n unit j (read (table n unit j)):=by
    rw [read_stable (Nat.lt_succ_self j) hj]
    simp only [table,read,Array.getElem?_push,table_size,if_true,Option.getD_some]
  rw [hr]
  unfold next
  dsimp only
  have hs (i:ℕ) (hi:i < j):read (table n unit m) i = read (table n unit j) i :=
    read_stable hi hj.le
  apply Prod.ext
  · simp only
    split
    · rw [hs (j-1) (by omega),hs (j-n-1) (by omega),hs (j-n-1-n) (by omega)]
    · rfl
  · simp only
    split
    · rw [hs (j-1) (by omega),hs (j-n-1) (by omega),hs (j-n-1+1) (by omega)]
    · rfl
theorem incV_le {k unit:ℕ} (hk:0 < k) (hu:0 < unit) (X Y:ℕ) :
    lowerAdd k ((X:ℝ)/unit) ((Y:ℝ)/unit) ≤ (incV k X Y:ℝ)/unit:=by
  have hk':0 < (k:ℝ):=by exact_mod_cast hk
  have hu':0 < (unit:ℝ):=by exact_mod_cast hu
  have h:((k:ℝ)+1)*X+k*(Y:ℝ) ≤ (incV k X Y:ℝ)*(2*k*(k+1)):=by
    exact_mod_cast (mul_ceilDiv ((k+1)*X+k*Y) (show 0 < 2*k*(k+1) by positivity))
  rw [le_div_iff₀ hu']
  calc
    _ = (((k:ℝ)+1)*X+k*(Y:ℝ))/(2*k*(k+1)):=by
      unfold lowerAdd
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h
theorem incU_le {n k unit:ℕ} (hn:0 < n) (hk:2*n ≤ k) (hu:0 < unit) (X Y:ℕ) :
    upperAdd n k ((X:ℝ)/unit) ((Y:ℝ)/unit) ≤ (incU n k X Y:ℝ)/unit:=by
  have hk':0 < (k:ℝ):=Nat.cast_pos.mpr (by omega)
  have hu':0 < (unit:ℝ):=by exact_mod_cast hu
  have hd:0 < (k:ℝ)-n:=sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hd':0 < k-n:=by omega
  have hkNat:0 < k:=by omega
  have h:(((2*k-1)*(k-n)*X+k*Y:ℕ):ℝ) ≤
      (incU n k X Y:ℝ)*((2*k*k*(k-n):ℕ):ℝ):=by
    exact_mod_cast (mul_ceilDiv ((2*k-1)*(k-n)*X+k*Y)
      (show 0 < 2*k*k*(k-n) by positivity))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:1 ≤ 2*k),
    Nat.cast_sub (by omega:n ≤ k)] at h
  push_cast at h
  rw [Nat.cast_sub (by omega:n ≤ k)] at h
  rw [le_div_iff₀ hu']
  calc
    _ = ((2*(k:ℝ)-1)*(k-n)*X+k*(Y:ℝ))/(2*k*k*(k-n)):=by
      unfold upperAdd
      field_simp
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr h
noncomputable def A (n unit last j:ℕ):ℝ :=
  ((read (table n unit (last+1)) j).1:ℝ)/unit
noncomputable def B (n unit last j:ℕ):ℝ :=
  ((read (table n unit (last+1)) j).2:ℝ)/unit
theorem rounded_table {n unit:ℕ} (hn:0 < n) (hu:0 < unit) (last:ℕ) :
    DelayBounds n last (A n unit last) (B n unit last):=by
  have hu':0 < (unit:ℝ):=by exact_mod_cast hu
  let f:=read (table n unit (last+1))
  have hf (j:ℕ) (hj:j ≤ last):f j = next n unit j f :=
    entry hn (by omega)
  constructor
  · intro j _ hj hl
    change 2 ≤ ((f j).1:ℝ)/unit
    rw [hf j hl]
    simp only [next,if_neg (not_lt.mpr hj),Nat.cast_mul,Nat.cast_ofNat]
    exact (le_div_iff₀ hu').mpr le_rfl
  · intro j _ _ _
    unfold B
    positivity
  · intro k hk hl
    have he:(f (k+n+1)).1 = (f (k+n)).1+incU n k (f k).2 (f (k-n)).1:=by
      rw [hf (k+n+1) hl]
      simp only [next,if_pos (by omega:3*n < k+n+1),
        show k+n+1-n-1 = k by omega,Nat.add_sub_cancel]
    change ((f (k+n)).1:ℝ)/unit+upperAdd n k (((f k).2:ℝ)/unit)
      (((f (k-n)).1:ℝ)/unit) ≤ ((f (k+n+1)).1:ℝ)/unit
    rw [he,Nat.cast_add,add_div]
    exact add_le_add le_rfl (incU_le hn hk hu _ _)
  · intro k hk hl
    have he:(f (k+n+1)).2 = (f (k+n)).2+incV k (f k).1 (f (k+1)).1:=by
      rw [hf (k+n+1) hl]
      simp only [next,if_pos (by omega:2*n < k+n+1),
        show k+n+1-n-1 = k by omega,Nat.add_sub_cancel]
    change ((f (k+n)).2:ℝ)/unit+lowerAdd k (((f k).1:ℝ)/unit)
      (((f (k+1)).1:ℝ)/unit) ≤ ((f (k+n+1)).2:ℝ)/unit
    rw [he,Nat.cast_add,add_div]
    exact add_le_add le_rfl (incV_le (hn.trans_le hk) hu _ _)
theorem sample_upper {n unit last j:ℕ} (hn:0 < n) (hu:0 < unit)
    (hj:n ≤ j) (hl:j ≤ last) :
    upperSieveScaled ((j:ℝ)/n) ≤ A n unit last j :=
  ((rounded_table hn hu last).valid hn j hj hl).1
theorem linear_sample_upper {n unit last k:ℕ} (hn:0 < n) (hu:0 < unit)
    (hk:n ≤ k) (hl:k+1 ≤ last) {x:ℝ} (h₀:(k:ℝ)/n ≤ x)
    (h₁:x ≤ ((k:ℝ)+1)/n) :
    U x ≤ (k+1-x*n)*(A n unit last k/((k:ℝ)/n))+
      (x*n-k)*(A n unit last (k+1)/(((k:ℝ)+1)/n)) :=
  (rounded_table hn hu last).interpolate hn hk hl h₀ h₁
end H1Tail.WuGrid.Fixed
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
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x:ℕ):Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x:ℕ}:p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x:=by
  simp [primesUpTo,and_comm]
end AnalyticNumberTheory.Mertens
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
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B:Finset ℕ) (f:ArithmeticFunction ℝ):Prop :=
  ∀ n,f n ≠ 0 → n.primeFactors ⊆ B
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
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x:ℕ):ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p:ℝ))
section
theorem mertens_second_theorem [mertens : MiddleMertens] :
    ∃ B₁:ℝ, ∃ C:ℝ,
      ∀ x:ℕ,2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  mertens.out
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
theorem exists_reciprocalPrimeInterval_log_error [mertens : MiddleMertens] :
    ∃ C:ℝ,0 ≤ C ∧ ∀ A B:ℕ,2 ≤ A → A ≤ B →
      |(∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨M,C,hM⟩:=mertens_second_theorem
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
theorem exists_switchingPrimes_reciprocal_log_error [mertens : MiddleMertens] :
    ∃ C:ℝ,0 ≤ C ∧ ∀ w z:ℝ,3 ≤ w → w ≤ z →
      let A := ⌈w⌉₊-1
      let B := ⌈z⌉₊-1
      |(∑ p ∈ switchingPrimes w z,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨C,hC,h⟩:=exists_reciprocalPrimeInterval_log_error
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
theorem eventually_switchingPrimes_reciprocal_rpow [mertens : MiddleMertens] {η tolerance:ℝ}
    (hη:0 < η) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,η ≤ a → a ≤ b →
      |(∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ))-log (b/a)| ≤ tolerance:=by
  obtain ⟨C,hC,hCbound⟩:=exists_switchingPrimes_reciprocal_log_error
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
end
end H1AWu
end
/- H1BTypeIIFullLevelWuSwitchedAngularPanels -/
section
noncomputable section
open Finset Filter Real Set H1Transfer H1AWu
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid
def angularDensity (α η ρ s H v:ℝ):ℝ :=
  exp (-eulerMascheroniConstant)*jr1965F (α*((ρ*s-1)*H/v-2))+η
def weightedAngularCharge (H:ℝ) (D:ℝ → ℝ) (n:ℕ) (edge:ℕ → ℝ):ℝ :=
  ∑ i ∈ range n,D (edge (i+1))*(∫ v in edge i..edge (i+1),log v*log (H/v)/v^2)
end H1Tail.WuGrid
end
end
/- H1BTypeIIFullLevelWuGridLogBounds -/
section
open Finset MeasureTheory Real Set
open scoped BigOperators Interval
namespace H1Tail.WuGrid
def rationalLogBounds (n:ℕ) (x:ℚ):ℚ × ℚ :=
  let u:=(x-1)/(x+1)
  let low := ∑ j ∈ range n,2*u^(2*j+1)/((2*j+1:ℕ):ℚ)
  (low,low+2*u^(2*n+1)/(((2*n+1:ℕ):ℚ)*(1-u^2)))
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
theorem rationalLogBounds_valid (n:ℕ) {x:ℚ} (hx:1 ≤ x) :
    ((rationalLogBounds n x).1:ℝ) ≤ log (x:ℝ) ∧
      log (x:ℝ) ≤ ((rationalLogBounds n x).2:ℝ):=by
  have hx':(1:ℝ) ≤ (x:ℝ):=by exact_mod_cast hx
  dsimp only [rationalLogBounds,logPartial]
  push_cast
  simpa only [logPartial,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using log_bounds_of_atanh n hx'
end
end H1Tail.WuGrid
end
/- H1AWuAngularPrimitive -/
section
open MeasureTheory Real Set
open scoped Interval
namespace H1AWu
noncomputable section
def chenAngularPrimitive (H v:ℝ):ℝ :=
  ((log v)^2+(2-log H)*log v+(2-log H))/v
theorem chenAngular_integral_eq_primitive {H a b:ℝ}
    (hH:0 < H) (ha:0 < a) (hab:a ≤ b) :
    (∫ v in a..b,log v*log (H/v)/v^2) =
      chenAngularPrimitive H b-chenAngularPrimitive H a:=by
  have hvPos (v:ℝ) (hv:v ∈ [[a,b]]):0 < v:=by
    rw [uIcc_of_le hab] at hv
    exact ha.trans_le hv.1
  have hc:ContinuousOn (fun v:ℝ => log v*log (H/v)/v^2) [[a,b]]:=by
    intro v hv
    have hv₀:=(hvPos v hv).ne'
    have hd:ContinuousAt (fun t:ℝ => H/t) v:=continuousAt_const.div continuousAt_id hv₀
    exact (((continuousAt_log hv₀).mul (hd.log (div_ne_zero hH.ne' hv₀))).div
      (continuousAt_id.pow 2) (pow_ne_zero _ hv₀)).continuousWithinAt
  have hDeriv (v:ℝ) (hv:v ∈ [[a,b]]) :
      HasDerivAt (chenAngularPrimitive H) (log v*log (H/v)/v^2) v:=by
    have hv₀:=(hvPos v hv).ne'
    have hl:=hasDerivAt_log hv₀
    have hd:=(((hl.pow 2).add (hl.const_mul (2-log H))).add_const (2-log H)).div
      (hasDerivAt_id v) hv₀
    have heq:((2*log v*v⁻¹+(2-log H)*v⁻¹)*v -
        ((log v)^2+(2-log H)*log v+(2-log H)))/v^2 = log v*log (H/v)/v^2:=by
      rw [log_div hH.ne' hv₀]
      field_simp [hv₀] <;> ring
    change HasDerivAt (chenAngularPrimitive H)
      (((↑(2:ℕ)*log v^(2-1)*v⁻¹+(2-log H)*v⁻¹)*v -
        ((log v)^2+(2-log H)*log v+(2-log H))*1)/v^2) v at hd
    simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,mul_one] at hd
    rwa [heq] at hd
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hc.intervalIntegrable
end
end H1AWu
end
/- H1BTypeIIFullLevelWuSwitchedAngularBounds -/
section
open Finset Real MeasureTheory Set
open scoped BigOperators Interval
namespace H1Tail.WuGrid
def angularPrimitiveBounds (terms:ℕ) (H v:ℚ):ℚ × ℚ :=
  let h:=rationalLogBounds terms H
  let l:=rationalLogBounds terms v
  ((l.1^2+2*l.1+2-h.2*(l.2+1))/v,
   (l.2^2+2*l.2+2-h.1*(l.1+1))/v)
def angularMassUpper (terms:ℕ) (H a b:ℚ):ℚ :=
  max 0 ((angularPrimitiveBounds terms H b).2-(angularPrimitiveBounds terms H a).1)
noncomputable section
private theorem rationalLogBounds_lower_nonneg (terms:ℕ) {v:ℚ} (hv:1 ≤ v) :
    0 ≤ (rationalLogBounds terms v).1:=by
  have hu:0 ≤ (v-1)/(v+1) :=
    div_nonneg (sub_nonneg.mpr hv) (by linarith)
  unfold rationalLogBounds
  exact sum_nonneg (fun j _ =>
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hu _)) (Nat.cast_nonneg _))
theorem angularPrimitiveBounds_valid (terms:ℕ) {H v:ℚ} (hH:1 ≤ H) (hv:1 ≤ v) :
    ((angularPrimitiveBounds terms H v).1:ℝ) ≤ H1AWu.chenAngularPrimitive H v ∧
      H1AWu.chenAngularPrimitive H v ≤ ((angularPrimitiveBounds terms H v).2:ℝ):=by
  have hv₀:(0:ℝ) < v:=by exact_mod_cast (zero_lt_one.trans_le hv)
  have hLoH:0 ≤ ((rationalLogBounds terms H).1:ℝ):=by
    exact_mod_cast rationalLogBounds_lower_nonneg terms hH
  have hLov:0 ≤ ((rationalLogBounds terms v).1:ℝ):=by
    exact_mod_cast rationalLogBounds_lower_nonneg terms hv
  have hHlog:=rationalLogBounds_valid terms hH
  have hvlog:=rationalLogBounds_valid terms hv
  have hLv:=hLov.trans hvlog.1
  have hLH:=hLoH.trans hHlog.1
  have hProd₁:=mul_le_mul hHlog.2 (add_le_add_right hvlog.2 1) (by linarith)
    (hLH.trans hHlog.2)
  have hProd₂:=mul_le_mul hHlog.1 (add_le_add_right hvlog.1 1) (by linarith) hLH
  have hSq₁:=pow_le_pow_left₀ hLov hvlog.1 2
  have hSq₂:=pow_le_pow_left₀ hLv hvlog.2 2
  unfold angularPrimitiveBounds H1AWu.chenAngularPrimitive
  push_cast
  constructor
  · apply div_le_div_of_nonneg_right _ hv₀.le
    linarith only [hProd₁,hSq₁,hvlog.1]
  · apply div_le_div_of_nonneg_right _ hv₀.le
    linarith only [hProd₂,hSq₂,hvlog.2]
theorem angularMassUpper_valid (terms:ℕ) {H a b:ℚ}
    (ha:1 ≤ a) (hab:a ≤ b) (hbH:b ≤ H) :
    (∫ v in (a:ℝ)..(b:ℝ),log v*log (H/v)/v^2) ≤
      (angularMassUpper terms H a b:ℝ):=by
  have hH:=(ha.trans hab).trans hbH
  have ha₀:(0:ℝ) < a:=by exact_mod_cast zero_lt_one.trans_le ha
  have hH₀:(0:ℝ) < H:=by exact_mod_cast zero_lt_one.trans_le hH
  have hOrd:(a:ℝ) ≤ b:=by exact_mod_cast hab
  rw [H1AWu.chenAngular_integral_eq_primitive hH₀ ha₀ hOrd]
  have hUpper:=(angularPrimitiveBounds_valid terms hH (ha.trans hab)).2
  have hLower:=(angularPrimitiveBounds_valid terms hH ha).1
  refine (sub_le_sub hUpper hLower).trans ?_
  unfold angularMassUpper
  exact_mod_cast le_max_right (0:ℚ)
    ((angularPrimitiveBounds terms H b).2-(angularPrimitiveBounds terms H a).1)
end
end H1Tail.WuGrid
end
/- H1WuPackedDelay -/
section
namespace H1Tail.WuGrid.Fixed
open H1Tail.WuGrid
def digit (z i:ℕ):ℕ:=(z >>> (53*i)) % 9007199254740992
def packed (a b i:ℕ):Pair:=(digit a i,digit b i)
def verifyRow (n unit a b j:ℕ):Bool :=
  let r:=packed a b
  let t:=next n unit j r
  (r j).1 == t.1 && (r j).2 == t.2
def verifyRows (n unit a b:ℕ):ℕ → Bool
  | 0 => true
  | j+1 => verifyRow n unit a b j && verifyRows n unit a b j
private theorem verifyRows_spec {n unit a b m:ℕ} (h:verifyRows n unit a b m = true) :
    ∀ i < m,packed a b i = next n unit i (packed a b):=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [verifyRows,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl
    · exact ih h.2 i him
    · have he:=h.1
      simp only [verifyRow,Bool.and_eq_true,beq_iff_eq] at he
      exact Prod.ext he.1 he.2
theorem agree {n unit a b m:ℕ} (hn:0 < n) (h:verifyRows n unit a b m = true) :
    ∀ i < m,read (table n unit m) i = packed a b i:=by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [entry hn hi,verifyRows_spec h i hi]
    have hs (j:ℕ) (hj:j < i):read (table n unit m) j = packed a b j :=
      ih j hj (hj.trans hi)
    unfold next
    dsimp only
    apply Prod.ext
    · simp only
      split
      · rw [hs (i-1) (by omega),hs (i-n-1) (by omega),hs (i-n-1-n) (by omega)]
      · rfl
    · simp only
      split
      · rw [hs (i-1) (by omega),hs (i-n-1) (by omega),hs (i-n-1+1) (by omega)]
      · rfl
def rawA:Nat:=0xff52a101248257f94e38527e95bfc03b44ec90fdfdb0263a99630feaf39271ffa27f432f98968003f97614edd2a29fc69568befba2fe0bd150b789e7ef17badda4f9bf6e8759bc0431fb2286e4d5ac0fd68697e25ea17e9fc7c51125fbf45ad65983f99f9dbb745c6104fcc501afa973c7e4e13de5aa803f1cd37281ebe5f894e7af43528fc2199e5845837dfc5ff9d86dd3ef3f9808a15cdf74e1821d7e5afb7e321ffcdb07daaac17ae2053ecb1f8fc2d64df607489e16bdafadaca5f5d9057d58f8380198abea245a03f628df4c079249bd0afa3762a3f59e17d07445afb0163e796bb2141cb9f379a9b60ca04f993faee190177cb59080c4f99be5091c556a5c5f232da5318c8af8f0933e20d7c7c63dca98cb9f3e27b7da1df03df0ec0afc7a9a0f84d2b946bac07c1228d5823bfbdfeddf0825439efa53bb2f7ba0f7a9c3f15dc8d7bc07504d86393dd604089da44dee5e6c7761cdaf7065c55618e77b6ec137c52a9bdad2a228b43c5ed179d4a972def662f4c0e7cea7b1d0d6e81cf9bd84503e683e35ebd0ce2d83a62f5bf8d34682ce7acb59a94b0663d5b765c536035ea89ff21213def51c25b06184e7a79a5e8612c2bd329c7c6d51c1e9433026790def478be355a5677a27f22c087e1bd09c29ed8b1e1e7fc613ea420af3d556c3e137679d63e74895333ce0e8c3ba3401e6b5926acc608f331ef5c8d4c479848ac2305963cb80eeb38befde56ec3ac2d938f28e87fffec817932d7154ed653c8f35157d8dd9e427f50416652f1eb20aedf72d78e1236e3aebabc665b42b45281e2e12673e97f6f147b969e3383788f6fcd4fdf4bc3d81730b5a49e19a57fd1eb38f0a45231c8bdf783dbc32ee6793c14a7a6b3b4a9e05389a144340f000eb075a03277ec089f7cfc33bebcddde15c39df0cbb61ffe12ef5d83eb6d088779a5513682b7bbc2f418cb61e5ddc5ed4110a76eeba1cdee48277748a18f22f47bb9a1a57ac1aa5dc7f1f404ff20ee16b5e2b094a76f6ee13272653b71409ac14fcddb385161b3338ed734ef7cf99376a53a9ff5c513b4866e24c723dd9f183a74d848eccfe81f4ef2f76538736177443b1f8d2e92d051d8aab61351590ec2c815a4beaf7601d3d61ce763af6b37fddcef5d763e8a812506eb891aa9f49c275b020809f5933acdd9d67b2629d61d1b68071f2eae5b40f88eb3755e6d36410993aa50032bd20bdd4d64e55cb94cea424d8c5b8d8750cb9f7adc2aba7c2694fadfedd38f817422bfce99ee721d31ed74bb06c59b65b3a534cfd90a2a9d248b4c5f9306e8fb80d16b46a746953a0ca7fdba2a736ce0112dd101e84e675d6e8581a9cb5ef17417a08a06e7dba0199e3508cd9cfbb1c10b42c2e7b4b4855c8d673c5ed822864739d8c0614f84a1ce745010579d8e7114e8d217d573743a8a135cab9afe6e750ce69cd2d8450fda30e66de8b5e170c732287a2b9921b9870d75cf0589cbe6b8d6891d8e5ca830194f4772d0d4cd1ae63b95e340d4beec1ca9feda517082e5271d72520b9727f220a462af39355aae50e219c95922c101d3ce483b80a4de30722d6f5b59ff6b90c81596f3acdc812582ee4f2ae3e052cbde9e471dbbcc185b9bb8e3a80f40cdc9c6cb8df3a09a0e33cedb97d3ea718a0a3e0a5e038baced068670dc584c4145dbb8e29988d5c7a77713857d23ba44b891f59d924e71c43dfa96923b0e1f6242382c0b70e6a57f810dab8691c7774d439c2f731800562ae152bfa59cb957094f34757099b840435ed0e5d9c1b068d6d49a6e0af5b5f2f6b77043412b502c938176a5472ab85c069a0a178674e00bf75382e586ff18f2d1679337ee9159322f21bf22d8e6c9b58df689386101916f9fdd4e6cbcab7c5b86df40d0dbddc11ae07738dec52ffa83b286f4e2b912ffff379cdf93aa2f51bc954afedc816de21ccb4c11bc6efc79f7590e3377406cb549371bb4e84e165f20dd7e69b8e5a636eaac882fe0e9b74b2e160219a1ba07bf5e39986dcdb070b4bdab6e5917365430eb7225574d15d6db8c0fa7e6cdf2dc37a4b08eeee6e076613b16d136f97ce8f197f5b77a364b9bef0db9442ad8e62b6db5b51d8e56fb6d0a473a38c6db63372cff126edaf0e10771c6b6d6404568807036a7cc163a7f01b4ecb0162ce90da4d7fc3acad96d1253c162184b67ef3d21d36cdb3a5ee29adc18d9aa1ee802cb26cc0a36108bdfb6561ba8c70b71b25f2d1678ea4d906be7a8c41d6c6ef33892f00b62d439bc8fe69b1186ce9432e2d8635e81ba2106c1d434b44b0a36046baccae109afd1adaf7a336d7bfff045b1706bcb939c916bc35db93dd8c878dae8aef774e2ded71ca009a057f6b79e4301e71835b2bc2fe709b5ad44324fbc00ed679419922bca6b283509c58ca3589e4a5ce11adabfd764897d2cd5d5e3bae81b26ad6862d97b64b5610d415139b5aab6bb7298198d532867768dcb6a84d79fdfe8eb53836049d7971a97001df61248d48f29d795d286a33296526128b50f5ef1fea349a82949a191290d3ebcde4de4cf69e17b8232290b4e6880be0f2bda6e292ccccd76d34872a936778698fcdfc0f61034bdb154d2ac55a59bdd75cc7f6d2a5182f1dfd6693e20d80f8933494dacf85d019a45529b269c90d201be81a6f9368ec741bce8c2b46c047ed1df35a30e7799ae098d15e65ac7d336689ac7cd3619834432e65b5b5bda1c7c743e13b8d0bb0dbbedb3168491bf28178eb41a588759798da08118ca99a00d017b6bceea4867f7709241886b3f182e7109efd9f3a6c48cc122cf7460bd2799d67a5c5b360e8433c8ad885c04999df3c1dadd13cced10bcafa29267541b5d28562339fd86eec26e99cad199eb29d0ce2db7f58aed3670271974339f3377039ea36d319b6673b3c6b5acd8a654ccaec366b0c869c4667b34e2f1b9890619a1fd03b3ae2ecce713e18169f665f1fdd2b10533255aea191d9598d92f57ec738cc43c3c5562a4660d77fa67fd5b2fc870eac15119792912e89b2acba0750adc28665bbd0cae2ef8b2d3b38e14a73d964bf5e5a80d4cafd27c59cc8d656a2a58804db32aae06d55111995055da5db368ca59dc0a238c1651884ada70d4b2820db1b1996193bec899cd540c9b691ee0a46c64c6dfd546dfb32593b60b3aff5927836ee583fcc913498805e6864753bdadea6c323069802d31359131a8d29feccc87002eff3c99642398ca83337320798163bcef18feb1e782dfc4c7ccbe3ee7b0563d1f6b0e6527b1dec7294ca0a98ea498130e900c7297b8f3a4fa6380559b5e2a031b5f6c01fdced8d5e15d9ee6a6c6863afc988b6632eb597ececbb18d26e1ccbdcd8c1798063a6acc5e2fca41361f62dd16b548e63b1645795c5929d8ad11ed440780c53fc0a430902628b7902e4e4c313b88e3dc00bd898aaa8351e84c49c871cfbf666239dc90f904b3112bad44575fd88443b55e77a4c3f9503019c8f61e841708be2bb0e9ed6f9fcef586fdd191c6f2cc3561c00d994d6196a7b37c39c30c120bef633a985b76d802a714c2b2eab44a22961450f6c8af0cb09854cbc62d2184710f6de992ac20fbc714e42f60f378af659f7306f89a004f6c1832ab7aba476cc16c9160b290460a1e390b18e03046bf46250e4981e4668df0c10c0c969ad442f86050502617371b01df5c91c056d809e1c6d88ad4c0264583e89fa5ffebe864e51eaff52d3468985d7f57d9a77c512bf832513b6a1e5fad2ec92a6acafcc6594190c917e119e9d6527cbee0088e104b05f5ba107a811eafa39ef4d1db5d7ccb6bb59c02cbe3cf026be4ac5f0a155bfaa702f7ad963d4ac157b85415b717eebd99dc140c7975eb88be19aca42f5214ef07a1bd7a3f1fff691e8bcf6cc8ee7bc35e6704b5557a8af2951a4fd008578f9081777296bc53c1d2fd5045e157ff55be94af008f94fb2f2577b2fa1f41766bbb0bc1edb9065dc3fdc1540e02ed7cecf051945766cf6986345cbb0dbbb4144685d727e3a6a0222eaf0f63e2f7457526fe0ab4510ba6ac0d7609e35d210183623002e8651652b810573e11104933dab9c7cbd0c6cd55ccf87c0ac5fd2e5d94e54d90dd729b301b339d0b924dcebc18995c7e111877ad9ae34d9f79a3cb571555beaefa7cb881f477696135c2c9db2c7741ae0c20b04f6b29700f95179de86b7df12c6a01265bdb2db9893a42de36924a2eb716ec9dc4ceb06eb73c38303df985b89c158abaf72dbab36ace169d6d84323eb7ef8b699650f41b3f5b3858be36c59ad91ff9a1a016d6c3e97a97c8b0b5f699c30213f5ae6f41a64f7bad694dcaec466d6af90d52af4b2b553d6af6285a5a95939fbdcd4ad409e16d4707969b3940931c94b4b11c3d0a06a5a44378331aad2d17f0989a0e25686e2ca5c2becb40e6ad99cd2a59f2dffc3701c2cef456c4b77056728d80b759f0b36bc2f7f8eac59a18d44e8f2aacc69caf4d4c8d65e3972830220b2c92510759f859503f9a277592c9df6806ac0b9649e6af52e12ab22691a12646d58fef73bb91e12c7552ffe6ad49635954778bb76b184092e204af58adb46c6e915ac4cb24f8d86cd621454c0d731cb0e18c41c4c0c585c777247c652c241492c8380160cf6cefa939ab03f1b6d0db8d580b40969b2972bfb79eeaff2395f8a9e30459b4af9cb747df7f457ba10263ebedabd2e28a2300695e45e9bd43e72aefa60715e0365768e671b35ffabaa4e8ddaabcd5d0150e040cd4ae58179046a3e5717c3cd5232cab81be248241355bbcd4f2989d6adb5dd534e9e556c6a8917c7b8ab59317acf47c95a78775e2b754ad13b2718666e5675951acdeafab30a8bf9afab15934399e2bab2ac7197aac2309562489ca518e92b082423fd184d57f01d3ff70aaabcf8dc807f2e55d38705b9895aadfa3db681b0956ac23e3fb896ab2d959c033fc55828d3799bf8aab7281bc6f0d555684f3ea81b0aa8bb0037f40555319ccfa5a12aa8eb11d9c48215424a1196a626a9e9dde5e737854e0b642f1439aa663f1c238a4152e11b53b9ff8a9482035cded6548fda0c35fc8aa3dd255739d5d519dbfe4324eea8a677f17c6df543f08ac1ab4b2a156b0aa3891d505a90d9bb7a0a804e623888dc53ee42a9802c1a9ed097ff11be14f17905cc3c7aa7636be373ae1539d8891d16e2a9c4adfce9afc94dd4c0b08a2e2a6c20a5652432534cdaf958b7ca99c58cc9531714c9224347b386a620c2af7ca7a52fc3a7b9916529740a3da38c714b4fbd65a1658a57f963149d4252aba7bbad0bda94bc2a29ca4694a0d8ee02a3cca4de862dd4997525b2364aa8a52923825213041948cb9b610169aa43d9407cc0b6520aae2a0c9cca8fb49a6d96f194789e5c783494a39cc1334fd4051ba48c8231d9a8d319003b862d464871174871aa2fc0f36d93635169f40488ddc28aaf0c239b18d4507407a0bd3ca25b7fac3194f5119b0aea0ab12882d155c888b943c65741ad3e6a1bb14417765f50c97fa019a96a85abb2913f3354285b8ea52246a11aceba32858507961bd7b7dc2832aeafc642a54145691ca6b60a07ab0f078f8a502957f6bad2d280aac63538bad40056bb0418029fdabcd6253c64fd96347d6ca7a7e2b4c347f0653ec5c4addf0629f3af4759e7c44f8984b8de25b27bac854f9a8e13d86784992cc69e9b59ed1ebd54f39bd5ad79ab2792e7a1d475f13c478ad5d88a49dfbef6972d064eea0e45f44cd276b1336d7ea553b0900c1f21789d5cb725e4ecd4e9a7899b159da7434ba4b047d539cade9abcc4e9cbdb36ca84074e4afd7d0e151a71b917fd1d6c1388d290b8dec69c1ee697482484dfb9e1ec4190a6f3e560952b1d374fe4df170209b80530f1b1b94dac5bb581429a6cc47e35460e136131700516fc9ae1fb4db9bf44d5d378023a90a6a4b9a889591d34d6c47b728d89a43e1dd79c654d0e32c5f7a73a67d3b54ed0279339af27ee808e99a60959ed4cd4cbf4ed6f80b72655cd9197b789325fa65c5d11699087470668a34c708d0c1083aa62e710c22be613124e589c8a60986b25e0802344c21eec7625dca6072676caf5052feab5a28562297ce207caa48b4bd375748bb4725dfee8894b76d2eb11c68732fe9731672abcd454b852288f1214a5b8c9fd710b552d781fc5234409694fce48e9964b36f7840a101a591b99664201d2c3fc5cb0ed5695f8e4b8922014ae8f5efafce4256abe19ad30512b0814b6d8ffe955d21ca780604a9b1f606f7442543d852efd40529d112f09c4b894c1b753d73fe4a4d7575dec7b251d09135ed371289ac70d445629426a8a4db7cc49fff9daf436524f65131e88a19276537cff422e938bf924f9ed849b2ae46620b8a4cfb18b64ebc126306c2b799c092f1ac53acb6d4965947af5048a4a92b02c53d0524fc6b43ced529257c5c93556d4918ae47f66772482be8145928123c93c6fa9ab891be4937664c648cbfd8991c58a45c6cf6a02a492296e73a1a5ee91253a6a74509487f84293e90b2436375942b4892165736439d04908c9d49cf77f4833441e2db01a4101ea685a1352034e8e6e815e8ff475d90495747e73f6dbb40ea3ea23e2e5897d1f054ff49c1c48f5cc838a73c0479b782be4b2ea3c4481a3ecda11dd6b0fb451ca8ec598a744c40474ff07bc3735a39e8c600b80151ca914a63eb1e8e2eeb8260ba64704aa900c5a62378f1cfa3b8e51b7c83e05866e8d98c5477b28b46b9a8ab94133a353798c806d991a5107d5f1a308d032a9521294466eed21d8b8ca32e24c280eae51926a9f72ae1e8c6e202c0840546247a5790e512308f4a6330f9517fd73fa2d3588bd9aaf034fac45da52c34073722e3ea751e697916d56fdd891ce8b45cfea2d599459078edd33afa2bf077612570515aea7eaadc6a8ab294483797a4546ef733e083a29a4cf977520d148926b879e968a1ffd5fa5e0b44fdb90326230a275bc59a38a451364f72de7690898e10ae2f96c44b4d8618fafea25156fb32f81512422484d313288fcd3db58ce6446c506793429a22d1e4d6312bd1120ba4ce1ce4886c4cb9e8b0c442424041afa4a20913ca7257091000c46e84ac087dc81496f7f243dc563ca786a21e538f803ce990ee24f2e1d630874d77b7dcfc54394ea2e1d792a1c18f6786ca390dc5672f44c8e86bf3663280b4434de30d9b4c7a19e18b6a304dd0caa19783502c8631c3db086154307442958916217ad68fa967fd0b9073755932c85a526e2c332742c110e98eb7a2157caaa09ad190a7882fd048e8851966730bd09427b4cd16befda134f6cacd1bed0962565352dbc848e89bbf94184235fb8010aaaa1125cc516a89d084dfc2e3479a8404982711e1041f120b19841fa0effe7aa8b8fd073b83b9a836a837b99596e35041acc0402d61220cddddc70dca1062afc9c2559482f39535f42a04168de252ac9b20abfceb19c7dd051c76fb38660826c93dfac03441257e7a491cea08a5db7a3e6a1041003805555e81e69dbc305c440e2a57ada5b5a069026404e1bd0305b35de21b68161bb763ab1240a0578513d842047ed23ce766101fd98547c80680ddf6004df89405e991b676952027203cdd061d00f7c4b87e9cc805b569780f5d401d6ee5eca8f20069e080e4ba0fff44b77c55407fd9e6c66a00c3fdcddb3db2db9fe668f200a7f4fef3401fbc8727f59b0682e2213f9cea7d16aa39fc6837bdb8310fdf4b6e3b4e1a7edabdabb57f23f5d9a63cdf639fa6f03c2142e8fcf8c4a3876a67e5d1917073233f1ef2b62e14f9f87b1df8b64a0fbff7ef28b4887de0cd8aced043ee0f8f02a5ce9f68cb29f14cb0fb08fc1ee27667d65e6460e0413ea3b2bd5afa89f4a3ef73a6d6cfa155339227327cec6ee9fcd043e6725faf31c19f2c103c5c6d40f9249c1c5e5347c74737e1b35a3e2b58b9d02b11f0e42086602a0f836ef7697f967bfe0074772d13df05140a39131ef0d78597474cf74c66d19e9f27b8922ae2a1883db6160e38a1b9ed3d3fa8852f0f6651c9c614927b15e7801104a3d7caddbd85b41eb73acb5efb3cf5812c34bc3807aa45cb7c35653d441f9fccd771e9b0f7b14a7ecf4a0b1f1c8e9c7a3490a0cbbca3d0c7290065df9e7f55accd3a08f3c3cb2eb8cb279c6920a278b53cd5ae24e435e9e6411254018c0f2ea96564352e795a704c10ed13c9fda1c2377a1e4945cc348a1cf21532eeb0e3478f03b4e18b313c6afe7bf64ca9e2ef7ae1293f8f143c1a68c8427888038d94e1b3c372396463a29e152afd89b998f0766462074a27821da24697ea3c04520c244499dfbe4154f0418efad3e491913a77bdd0d0319063bd292d169f361de32779f3e048eee873d66b2c0775bf9f9ceb6a3ba1ef308e7779dcaf9dbd77b44ee282ae71a61676fc68bd664283b7270ceb379c1db36019346928ed6c8acb5f2d4769f30f2d342a3b4421afed5d89d9c5f404c8568ecb5bc582bbc0764467369591c3b170c3bcb12c1d85fc91b524dcec03e9f9d0e6a75ec20f3469c93aeb3b4221e8d9d703d82c5dda0eb573fc7bc9fe7596746b9d4eb3ac0ba00223241d5b27c02c5908eaafeb9965d86754378c50b5db3a979425b9eec1d46c130a7d86cea0e1d1c7b95274f34612ff07f3a6fd5db4b2539d330ff7ef5060e97205ec6ecbe74a5f562d55193a498bc7bc1201d201a79c53d30e8dbd9ab70a66745ba0c889d493a24c316e7d7e1d0de75d3c99fce84bce1d010be7414636c326053a01898076f989cfc7d9032b1b0e7c21b422bcf673d0599855ed239dfed4f278881cebe44b01d628e73efb77959d0738fa0c92fcd839bffd688daef1cdc231471692ce6c2ab957ccb2735257bcf197539a1c9555605f9ccd41c5e80b14e64d6b11d58f673189e8517f813985614a140d69cbf488fe537d4e5df7c24acd5072e29698e8915396ad630a81489cb23ffec81bdce57923ef0113272b062e9311b8395239b248fbe1ca630ffe9fa14e51aaaa44521e728227f5626b7393b9e423f6f69c9b24e7131c5ce4c45bb6c62e272580be2249ae39271729619381c91257451fa44e476860733aaa72323691848863914b8925fa449c883cda3d09dce4317c178e8867210d1bcde2fa39049796f3b959c8075c4a88df8e3f59441cc31271f40910ab0f238f6ca4e08c749c79db5fdab01ce3c328f281d3e71dc0a4a5ff9238eb67daef1da1c747960494f38e39a98e7f5aa271c905588a5c438e2887db70829c705c0aee2994e37c4775fe16c71bb2c7d6255c38dc45a4ccf379c6d903e3f7024e3689ccf2219071b2b4740cda138d8b9fff58899c6c237bdc674ce36006537ba0071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d0000
def rawB:Nat:=0xff5298438fb7b7f94df18a0d983fc03907af3a91fdb0141801080feaf2ff90ba3a7f432af2eeb483f975ef49d3c2dfc69437da2a7afe0bc7aaf1a7d7ef176cb6a7f5bf6e84e09e99b5fb2272dbc1d5afd685f59079197e9fc2a1f6af1bf45aacba453fdf9dba231e4c46fcc4f7030f8c57e4e0e7673e0dbf1cd0b59e7c61f894d17f8a0dcfc218ea8c7e8c7dfc5a48c0bcdbef3f69e7c25fdf74e00c4283acfb7e2649eadf77daaa618b9d773ecb1c862b5601f6072fff2d44afadabde62e50a7d58f1e639907bea2426c98f315f4c05f2ffe0defa37557d437fe7d073db117f08be796851b0b3d5f3798e55f5d44f993ed0ed6cbb7cb589792a8463e508e355d0c21f232bd7065994f8f0849a8f6117c63d53e443603e27b417871979f0ebec7e93822f84d1c200eea17c12210035239bdfed9f8168e21efa51b7fba2fcf7a9b39ef138c7bc06cbeca741bdd5ffd6f19b21ee5e4a73080b0f7064b16cbec27b6eb879ce294bdad25b3fcd8fded1779579e88af662e2872e10a7b1d043106ef43d844b8f1b2f0debd0a82c91610f5bf79ef9fba97acb4fe437e8f3d5b71682db985ea89d6f0e5bdcf51c114fa19be7a799b93207a53d32973f13ae11e94305a3915b2f478a8a6ac92d7a27e73d7c0ed3d09bd13aa3eb5e7fc3443799c8f3d53ff43132e79d632e301dd33ce0e2e5cc7b4de6b562cf7294af331d7379747379847e8364a7c3cb808b5533149e56e91463dffef28e6e703d4dc7932ca1e52790bc8f2e8214c979e427bfa68a2f8f1eb059d77eb778e115b3745cf3c66544be5243de2e0edeef0e6cf1479cbe91588788f61426e1613c3d7a129573a1e19a1c1df627ef0a433d2c8c4c783daccaddce9bc149fd5f41345e0534a3206ef4f000cad951b3977ebf84c5bc553bebc595cc5e5ddf0c782977df0ef5d61d1534ed779a43c679f5ebbc2eb51e68345ddc5a60283d68eeb9f8b9e7b0b77488f38c3bcbbb9a110a0754bddc7ed3bb4a778ee168f921b23876f6daa2bd7553b7136bdf01885db380151ce966ed732658eb57676a52603e4140bb485c6d5e5395d9f12ec3f4956eccfbd0d468d07653715bacba03b1f82180b9351d8aa5c0f80a9cec2c53ae0ab547601bca984436baf6a7bdad33f5d763893215082eb88ea3a0484a75b007eccecfd3acdcd5df423fdd61cb6292ffa0eae580afee7a7755e5324e743f3aa4f2f88ca42dd4d5e2f229d72ea42170e6fda7750c9e511ec50ba7c188d1e046dd38f0f8a32e5ee99ead541b99674bae970bc2d1ba533e1b4a5d01d2483bee511d0e8fb437f6f3a274693482fb77dba2a63a2ae4409d101681b5dc88e857d98ed19c574177f870d27d3a018922e07f19cfba940e030e4e7b46f8091ba973c5ca7c15a39b9d8ae9b71b0b9ce73bfc2b9512e7110552e557d737415612c8a4b9afd40bec01a9cd2ceb35c472ee66d9b03e79ba732260355bff43986f973d2c579cbe6166330ef2e5ca3091979af72d0aaf79fec4b95e1ed2a21a75ca9f4146d0d0ee526c5f9d6ce1727ef5a6e539f39354427ce848dc9586bdc387fae4835b3a6771e722d404208fd9b90c6972c482f5c811961ebb618e3dff050ead3471db8ac7d79c438e38eb2e82045c6cac0096850ee33c853adf8487189d5370be28b8bab3e7947cddc583e99705e36e29919f59f7a671381f8e4e0ff3891d9101b52fdc43d12c20e7e2e1f5ae7e5e10170e669cc32d5ab868fe2bc474a1c2f63b84ac378e15242d225f147094b3ef3a48538402339cd4291c1af63d8b4818e0aed6edd6e887042fdf5cec3638174839681c4dc0688bb7a39ace00b6ace238fe6ff147de43bdf37ee6d29bbc899bf21b31a97c30df67fe6f8ee406f9f91a6d490337c59209e2d61dbddad9fa4c30adec491ce69b616f4ddb4da3285379cb6d8eaf3ddbc94004f13c30de2124e6cffcb6efc24d0b6ae83773db95d440f5bb4d2610d36e4dd7db7b4a600c6eaa6e2dfa16d374b003f909335ba064b36fc5dcdcda4a33956516e58b7633aa03372224d502b431b8bf6fb885c8adc36dc5f0a0676e07006e263f6b6f94954fd9431b778938be6744db936e322eb286db5494c49f52b6d06dbe437279b631b6a70de0cdaefffa7e9b316d6391fb100e136a7920f84fa7db4ead8ff5d1bada4c90bad92b46d11da77be4b6367eb647605535b3a3fa899f320d9a921654f44d6cc022bf73f34b655da64602e21b25d1b3a013f0d905b1a14e2a06c6e6acf27c78b62cfe64faab41b1163b040a10ad862416883cab6c1cb2a3a5e0c3604224790573dafcf59da915d4d7bed0b4456866bcafa398d6d835db460a6afd49ae8877afb683cd71b5f7d8ae786b79418d4e53135b269abbc759dad419474d6d0ed677edbce9e1f6b27889b26aeab5898d299d61fdabfab01a8341ed5d47b6a9077d6ad5cf5f203563560b0820bd95daab3ca9075becd531087e3fda86a8415d50d70cb537d3b2ea01b1a96ce3c585c3ed48d94ef468f36a325bf886d6a350ef6b9fc96f1a825fba79c738d3ea20b47a63f69e0a1c4e7b9834e61994e95e79a6df1223a8082d346abc43213f698ee7354b10734bd3c41358561a59827258e9bad2a336143e957693d2c448812e34945ebc43e8fda4513a98203e2d1ffbf99e40e368eb70ed2ea73346b810353482da30a4c6508508d15c4849d26826899b52983a0a3442a3137c5c19a1c35c74be17ed0b8d0181d81d6847f8f37ccab3419c4e9afd745a07c6aae74806d01556f834f4c67f63c44bcbe8b3f0e682b4495d9f3576f80903ecf71dcdcdb6be67a47f168e7fb33c807db23e6419dee8135f1a68cece61b81d8416752c161e0dd2339f28ef6a2eb99ca7894b29fd8ce2ae57b482fb6701031f4192eb37649bbc1793d9b608f191f336cd876816de96e66af4446d8293b34d6a3c3058b99a19927f9af80cce3e97a8f6c5665d84d0608ceb3248a6c86dfc598d2935cad506cc40699529af9660bc4b3255d7b2fbaa485bbe05978b918c95332cb9ce85490d3a65ba03e5f9ec5b2d2c9cb09358996448ce9a7e18caf965a5b04196568425f33e9032a9e8efa9e62594fd854c36ea8ca55e1746e2dd65168014a4b51328107b1156c1d93b67a8a74c36c9b25bab9db5864c4bcfb925b3b2582609dccf85926f6c7857e1ac90ed434f03a16472f908b0240322f43f446c1e591285ae77c402c86b4af8e5ef16421343016c1fb206616a4ba6e18fe145a703376c7c7bfdebd8f063cf6e653c0feb1dd7e659164f98e9a2c83718f2c72432cc63293637da79aea5a1b1b49adf66fb098d530f468bafac680a3a65dfc6632bdfc3372bfb18bb6d0bfd72d8c0bedb72fd72c5dd124fbd4ef62da16cf799aab162d2322eeaf18ac4c7992e310c5397eaa0435362884cb04004bb139ecfbe17939897d9cad1eb2ec495e8951435562368155453e8b111072599996188366cb0349b2c3f24fef16b8061e4b4ad65228b0e820a6a86b0986ef375c0f6a4c34eb4946531f6192e6a6907bdb0bf3975e7f60185a7fc6689342c2ab165f6ff3b6141172dc0411b0965189b4b0c98460bb81821a8c2077528a388f60ef462ee8145306d68d7e6a8618319745aa8c6ec163d0c64c918609d7394e7fceb0447f55ca436d81d2269b3fb28c0c0290c79fb6604b9f497d4ea301b94f8189a71808ad1e7df0a0c01c7dccdd8385ff9c93532b0aaff2a9b2ef5e417f4375e032f4ebf78ced6aa61c5fa7f13f4f36e2fc9bd79c845d17dfc121eb613cbed51bf6721db5f56174dc4a85afa0d03f7030097cb4a6386b440be3164f6023e85f043b451ef492f77e1f5ff3e7d7b6d31bca18d6bd8da99c479c05eb25d08765b2af4ef28ed20eb57a25b434be610bce9e9ad3378e5e607c7961e45af2601fa82e83978de2d24068dcbc4624e99fbd75e0e9977e95e92efd1028e2ab2977969c0765326bba25b0f322f05dbcb3e276d8aaed41d08f17ca9764f005530998bafe8bd83e9905d6acb95c793f2eab2888d72e497507597cece72ba5ab6fba7dc95d18e06cdc6802e823295db5de973bfa6e70c852b9b6dc2cbfdce5cc6f240e99362e593b1c5d4af97277e7f4ae350b912fb1b263aa5c7500e945f27ae304207cb5e7571301bff58b04b86f1372a5d405c230c3b5996d2e0747429a61e96fe84258b3bb6b7cb24db10fb15bd1140a8bb85adde4ab63c62e56ea05a4a3e95eb7272ef81c5645b7f18282ff99adb54c4b173ee16d58631503a5ab6833169385c45b2d186372f812d8c4be87ad4556c105bf14945ab5df2bc9695cd5adb1489462102d63497496d52d6ac8440e3f978b53b1daf1e0795a890c644ac35ad3a44d47036a569801a91ab386b49706ac046075a36ffbcbc564ad113debd63a916837de978cb7eb3f2e64cdd10b59e4ee5859ec22ce8349d570dad66ef8f31c4b04b34ebc194d0445992d7fa4ec8facbf28ca33f69d65a72b67b458eb2aa8793ad3f75940bc631a1342c961a525510c9645eb235da6feb2064838d8db658ee9b5075950ac6d09143c8e416316228d6c502b161fd7ff913c589c747d3b83aac43f4ecf97b9d61cd7b53eb0dcb0bda6da4f521584a47a14b4342c1addb81a00356084bb62b46a0b01943b2fd1f557f814716d1a92bf1c34f9d15615f3be1868f738af74d36ec9e5c57a5da9f34cc12bc8a58be3ae9d5df2ec7f34a1caed0556be66a2575399d8e30782b9f8443a14c695ca9dafed139eae2bc901ade3a570151c945a792b765f4bcbf39d5b60aba985c90ad872d806496d56af021796add2b4d36778b82055a175d14df7baace28230f3d91565caa6759eefab24099828597958cdedc74c19aac3dc654a35e2560a4a583960b2afad87cf959c157845c3788698ab98f924cfb1d55b7e185dff96aad1a2f351216d563aa6cc08bacaaf419d29dbd155656f87d311c2aa868c66a8d8154f0cbda5b564aa4f2786ab3555512f3f14a36b2a7f29bf546f1d53a6c9a6848bea9aa2160bbd1654c06e510559daa55e5a4dc6e21525c9e625416aa905067763201546dde31214de2a2c9c3b790f355112482cb3864a85fd5d7aad7d541b4316ea7a72a034d4532d3214fc7c510ed604a7ba8e84b577553c89c82adb31a9d9f8818c64f94e7d1305eca10a7152f775d0af5375e9ef871b329b09dad69cbd94d322fed74424a66fb79dcde9d53232ad32eff9a9873c82f694a94be719934e69ea5ca25db1d3a052d05e9dc48dea95dd4b98ae7614a9bcdac72dc0a5247906db0a5527d84b9964fca93466058f7b2d495049d62447aa47eafec9fcb4522a9c8ae84f3290af018605b7d48048b9504004a3d8c94b94f0651d7a56fb7c7628e172a02e6fbd46b890541bae2a332c3d5f87df51849ebf7c44928b7ed47dfb6a5456c5563dc7bca28c9e309b453513187cae612e288e5fb6ee2505441fd7f9133f4a1e656f2598e450de5fdb99dba2864c99145177942d3152bd1170a13feca38de98508b2633e94d4a83b2a771d44ed418609f647e94a0995dbd7de025037da0e88a9ca8118204d71f854038b3339a2f09ff2a8a9c036c4fe47a9e4113c27e7cfd2d38ff93eeb0d9e9d6a89f4bcbc19c70e4f91070d9f71e27be13754af6993d9d15d08e9f49ea4c54d633f74f3d7e7e9fbc6a7944c7c225bd93c4ec83fb81909dfd9383bf7fb4ee9e00a54875a76a7a72beb9413b00213e07c569d563488ff6ac4e962ac08a98927409cdfd641f939b11cf7955789caea66e559094e425da7685652716b3453f90ed3861b7711762c9c06e7311132e4dee77bb08d81a6ecbd1fbea1253711ec86468d09b5ef4b9cd8f04d9a77ed12601a6c2b9e6cf72d135c1b7e82deba9ab6ccdb979e94d465d244800b2698a90c6e3e953471151b6790e9a0e6d5309cfc4cf2263c162d1a66e89fcdd160d331fff764440e9965d3c55d2ed4c9dd20419f1526445c1e66cf0931ce721edd32898bcfdbf6f7174c495f3fa2886a61a1ed11f14a9307c68090eb529813e8b4bd4da4bf4cca52d05025efd16e9f77792f29dbf45a7be976a91fe507a54ba018ddd9b9a25c57349c153252dd6c869b040696c0f6d9a0b004b4b4284db0b4a59b03ae545dbd2c8327b91b5749617146766f464af64826dd51aa57081e0d1b2312b2ef3f753bc4956ce7aa627024aa128416763a2545ed1e0b240129da26fb3102c94c26d860e02d4a4be14233685251b449ad6a7e92884ba5afd7ec9417a2bd45bb949f671867f7e124f08783b59901272ea769a7de0936c83f0db4e449a0d75a55c1d24c5b4fc779ef125d7e733d14d892c10d9e188ff494b10f7cb3a0249acc1fd8f5812480727cb625a92153c1d2ef3b48f51c86351f7a46fcbff1bd1e5232841baeef6a91690b9f92ef7489ef81953f5fa444b3a19c9d5521cf4d1507a9c90bc782e421f84848a1b073dd72419820460b85120758c5dea472900f7da7f2e9f47f217358179423ee36199f73b51f1af7111abec8f6217bf2c4d6479b567c12c18a3c2cec844e8851dbf844ec0f008eb441f84471647445d4063055a3974aeb6e4fd91c632ad77deec8e05f7a74472446ed292641586a36ba951df77211b05e1080959a8d5733edafcaf4695b7b7f0997a33fe8bd70e4cd19a79cd4935308ca7f1b82d9e3463e0664f82e6a31407e2763ab9184853c3e77868bf82bbc1204e45e61280e484a22e805671c5ac116e7faea4ce8c8b47dc74c560a458dd941f6510a2bbdfe2bec971158686e41f28a8a96fe2107909453557bfbf798a28f95dd33c0e11423ebd01b5da89e58ac00cbb044dc8af1ac7bf226325ce0e5b4512c01d495d0a089337c0e7135244836fad7911822368e1bd631a1115b0e61051168880cb8301dfc442a02a58eb3da209cd1b33bdf50ff4b1978569887cd724b561f643d040674b901a1dce10e10c3c90e8cf8d58b70287196948385bb437625593056521afc822abf23d0d23d564826008664a909d9b43431badb8f3348a18280729ee35d0bb937e6a6e2c85af29cbcd58342c0d599762b2a1550801d58ab10a4d104ea428e84f8e370c7a32426598e09ec1f21275cbd76123508df4dd6b25948441cd7e1cd124209f3450cfc8a0f97c7ab80f49076fdef72d7828389df16fac5a41ade04baf40520cb64f5a9e2e105feb15c9b2fa82d10ef75900341515b4530ac8209d13cfe2fecd048bb1dd151308217536e9970140f45f4b3f2eea06e868f21ae0d0316cc6d0c110815ca259d46334096e73da6645203fba9bd2dff1019fec1358d3480a0f11dc94ec4038edbf3c12ba010ad3f8254490026fadc8bb527fe434a06da123fda6d329ac229fe15ba3316188feabe1cd6dcb47f2661421231d3f7b5fb6a6aa39fb1c2cd926538fd2e88d4a32567e676ad61737f3f1bbf22d8d151f81dfa126c16cfbaed6bb5d0247da7449b25f0c3ebb85034bd901f51aeda3d180cfa2cb115090e67ce5e132e64c23e5aaa997f3261f212d1bcb5c34f8a7fdab506947c2334548c8b93df92a6cf0a061ef05814e579c8f720ad5f056347b5f37db684ab3d9701e277d5b9ebf2e966a7cacf596b70e2076e7a99e73a837343d342eb0a617f1e8daf7a26a138f40a117b0bb1c79d33dcd0cba13cd0ae820a5961e5bd993da875cf27ab3377ff0c790b36d5afb8e3c6c7ef4dc8f11e29abb11080f0f0e892a32c67c7841cd7de738d3c079d9aa61739df72498f064b8ef53a5ea522e87776fcd5496f73ba207f7e71109dc4430c11d5d8edbbe3045350a76aabfd0cdecb3b3bbb83b88491d9105c44cef28ec213fb234db075dd114a0cf613ad4b5a76b3851d5d6b748940d0ea83b17d1355e750debfe780643a6cf3be230fe1d2972c88b0de8e8e32db4891a0743d4a8e8b26b3a0473146ecdd1cf51a64beb69ce73fa96d05e1e736b277cf6d2d399b30e7dc0ff1cc060e6023a70e599197e16f2272977d2dc212439312a66875cc1c8b44e16cbd98e3ef72809f2de71c245e56472038c65caea81499c55c4e413fa8ce242a8ccfe5f070eb7bc7d780a385ac4ce1818c1c1fdf72cf886ce092b07926f4e701318d79f6cc37ee5fc1d6f721be99309f9dd74dedf7d56a16ee6f3916f4ca5f637812a75886671bb2de1d2ef304dd2902f07c9e06e5d6fdbe626a371321c2eddd39b7bbf17086ff4db6f348929e106d801d24ebc0936a442715b09b1b443458d73c10d9b20518446bc6ca11842204d73634893524ee71b0c3c3a5a5e10d7f1674842a506bc05a7eeaed635c3f2af0b6451ad3d509730414d62d4d74109506adddcfe9f04035527b6b9cbe29a9afd09d59430d465a9a4924dc69f998bb3a55e34e01fe2934791a61b274b7a188d29a6d8e0d2e669138684166da346cdc762c5451a27f3787a9fecd0cb8a8d76cba682b9efc8cabd33f8ad727890e19edbe38532de4cef8f1a5a838e6741da9a8c5d533838f0ca541419b310cbeccb18cd22937c745d6665631a5222b4330d7d623e15c1977e93f09ce30cb4860579fe7c65689c32f02b63296747867386193c45911f6b28c96a4819b963c6479122895cf7321e703b0f309190023b4ed97d0c7883a3ecfda263878b3706e6131a56c7c1835098c38190129a08c5a225d9065006293fed9d0d2d312b64f2787cf98865cfa9a0748c3b7f98d025da619e64554d17930b05539511c09848b3be86fa68c1c9a38e33fae60a6b2b4c03a7303438cefaed0180a83975940b0bfd7119af484c5face0c86405c2fb70b140907e17cbca318d3b98bde030f87add85eb0e5235c0f22f38c74a4037d178c852a163060bbe4ee6ea268e5db2b6199362a2eb9689382dd9974cb20dd2baa8b9e53643828405cb249bd821c12e38e9f0b0a08170c4e58fb1210b7e0f436d3f105baf95ddd9a642db746407948016cb577688ce4cb5d8137d2185e5aaa90031642e2d34783e220c31689cabf97cfe0b3ca7ebac144859a32d6cf467b2cb07a803ca089647a57abfed3cb1b81ffe92d0a5899630fc86562c2b47774f3049604e4db66fec8afa0e0bc80072578d2591b6b3f2ba4d96c6c76f15c186010add1cad84a9c7bc46e567e6947cb2492b1d2a7fbb111157d85f682dddcab63634cbebd0556d2232ed1bb2a9434a6eb1339538e1b13853f0a93cf4caf3cb8545943fcaed512a09f1ab98e3994f39610558f98a711450e215d45342c1f3f593f297e5b299c42f94ad9fdbead220a4e03a2779b2852298f09787ab28f16a8d425de1466fbc4089f34a2a9b96657e26510d9dcc139e12863191171aac941fa65fcecbd8a06da750a0fb04feee064ecbe227d35fbdb644e93d79c2c6f9fa89e2be79ac44f04ecd489366e0527423764355b2138ed98c2651349be45d1f551da4da8c7a8e1d3f26af989f8631313455ac520192c9996e9d63757c4c814e8442754261b7bd06f16392fb1c00570a5c97436ecb58d484b56cd8d4048b2585d91b8495c12b019485dcce494e9cc14efc884a2934af74c7e24eea866a907912644e881b4b009289e0c936d0a48f87355287722455e1566a80c1217b789754ba090238af39e4bc47c47861d98dd23bb7b4b3d01e91ca4ff3e8e3f88db6a7896a25a468d322c77aed231f6d5e8e956117c134b0f93fc8b43125db284245528e794fd162281ae5fb2e39912cfced0fcb1488c8a614bd13244147a73a321e21e234d0a393510dd0810f7794086473c16a3db042d2e2a6e33492140f6e292964108c2fc4ff364083beac813db66418db2f78d772209dea724b491103a6eecb46a64812ece193b8524044d69b9f5221ff905045f0ed0fe7c03f08c4e07e97763a6c3863ef838129be2e1f523bc119cb18f941e444528287bf878c718b0e3da7c11d1ba6f1ea983703a5388f3f8353de0ec87951a8166732c3c535ab3ddcf91dfed0746a9e70ee9e99227409876a2d4e1b4d403afaecfe524341d5216c6731b18e934aede4830473ebce30d1dac399e5f48929571ca349f0243db0e3ba11db4bbe4712c61450c5cc383d97f8bf6751bf25d06f0dc40de2e59d54c7a06e645982f2af836d87c83b6bc21b3f42a63383e8d8911aab7065c6b93805ab5466356ef16116cef1a89ece9186a50d2e1e42ec60cc68b99d2f0d7683400d9fe7fdbe19d24d64251048cd2041edb3c2465d6753a8c3e6328e18b2061c91918551e560b78c74bbafc0830062e9cb733193c31168eabc3df8185bf489cabe10c163d1b768f705ff3606c29db82f9a1be67a2bb179d1b7bf602e8bb680387d5fc05cf2f2358c0322e189f172cbef16dbb92549fd90b557c89bf112059e83c39ef2d42c91f59ba46841617bc085451f8af3293a0b22a856d2f719ab0062b05fb67c0c0f155111f03f0008a8f7d17427b9453b2d8839150e29748af1800d01487a7e6a8fc70a2a6e8d2d9a8c5087930aeb11427dd7d1ba193613bb6a28c859809c3f39ff5ac084d50d5fa7d1962640a91ec400c12ec441bc66c7095c01e6388d984a0e4d245360c249de470de54f121a204044c4f08f28e82aef30846bfa0ae0a9aa22f502aaee6ee1144e824f80c888878e1d5afba0436474d948b422145d56cb4773106c845843e9c081af4dc34822c3ffc69c80c5bc1f902c3e4e1fa0f90dc58c0cee87acb65b474f743c871b3c726141dd3d46f7fdb70eb1d68492210873cc5a436107439042053853761c1098f474cd10dcf5807705ab06cb15251381ec35730b3a9f0e41a46423fb80cb0ce944c747aa8865796a681a55431d368ded9aa018749619230c70bff7f4f4802985e23b4104fef42e24c095f8022169b5771751920b11e8b93f8b7856af35177cc9c2a6693c024aee14ba46323f2bb0a20609513e5304f1ae6c86ccbc26985d61ccd2a12d11f09c545f092ac4ce2979684765b511e851022b991b4c935210df9b326b3ac0830f18e8245e83f8e7d9acf1901ec99dafee46a0ee5703535d9a0732c11f56da2037940ec1810841ac7e683ff33c0ce24fa6dab1306300bc6e4a1282f7526845cfb416b3c90cdf9600ad5e6dec7bfd0528a7a323d78027307150d59ac128c9935b9e1008bfdea77908e041c68810d85301ec488b6492580e51a14ea5b82069fdae75bca6030b1fb00e50f8162ff1f969a4c0a02215227da404757a416565601f49bd135b4680d711c8494ba8059d4e18ac2b6024055ac666d900d8a8a1a1bd7804866030fac7401225077d83fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem full_check:verifyRows 200 1000000000000000 rawA rawB 1601 = true:=by
  decide +kernel
theorem full_agree {j:ℕ} (hj:j ≤ 1600) :
    read (table 200 1000000000000000 1601) j = packed rawA rawB j :=
  agree (by decide) full_check j (Nat.lt_succ_of_le hj)
noncomputable section
open Real Finset
open scoped Interval
def node (k:ℕ):ℝ:=(digit rawA k:ℝ)/1000000000000000
theorem node_eq {k:ℕ} (hk:k ≤ 1600):A 200 1000000000000000 1600 k = node k:=by
  unfold A
  rw [full_agree hk]
  simp only [node,packed,Nat.cast_ofNat]
theorem node_upper {k:ℕ} (hk:200 ≤ k) (hk':k ≤ 1600) :
    upperSieveScaled ((k:ℝ)/200) ≤ node k:=by
  rw [← node_eq hk']
  simpa only [Nat.cast_ofNat] using (sample_upper (unit:=1000000000000000)
    (by decide:0 < 200) (by decide) hk hk')
def affineSample (x:ℝ):ℝ :=
  let z:=min 8 x
  let k:=min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(node k/((k:ℝ)/200))+
    (z*200-k)*(node (k+1)/(((k:ℝ)+1)/200))
theorem U_le_affineSample {x:ℝ} (hx:1 ≤ x):U x ≤ affineSample x:=by
  let z:=min 8 x
  let k:=min 1599 ⌊z*200⌋₊
  have hz:1 ≤ z:=le_min (by norm_num) hx
  have hz8:z ≤ 8:=min_le_left _ _
  have hk:200 ≤ k:=le_min (by decide) (Nat.le_floor (by push_cast; linarith only [hz]))
  have hl:k+1 ≤ 1600:=Nat.succ_le_succ (min_le_left _ _)
  have h₀:(k:ℝ)/200 ≤ z:=by
    apply (div_le_iff₀ (by norm_num:(0:ℝ) < 200)).mpr
    exact (Nat.cast_le.mpr (min_le_right 1599 ⌊z*200⌋₊)).trans (Nat.floor_le (by linarith))
  have h₁:z ≤ ((k:ℝ)+1)/200:=by
    apply (le_div_iff₀ (by norm_num:(0:ℝ) < 200)).mpr
    dsimp only [k]
    rcases le_total 1599 ⌊z*200⌋₊ with h | h
    · rw [min_eq_left h]
      push_cast
      linarith only [hz8]
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  have h:=linear_sample_upper (unit:=1000000000000000)
    (by decide:0 < 200) (by decide) hk hl (x:=z)
    (by simpa only [Nat.cast_ofNat] using h₀) (by simpa only [Nat.cast_ofNat] using h₁)
  rw [node_eq (by omega:k ≤ 1600),node_eq hl] at h
  refine (U_antitone (zero_lt_one.trans_le hz) (zero_lt_one.trans_le hx)
    (min_le_right 8 x)).trans ?_
  simpa only [Nat.cast_ofNat,affineSample,k,z] using h
end
end H1Tail.WuGrid.Fixed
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
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p:ℕ):ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
def twinPartial (n:ℕ):ℝ := ∏ p ∈ range (n+1),twinFactor p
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
end
end TwinH2.Iwaniec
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
theorem extend_sifted (J:MarkState) (x z:ℝ) (R:Finset ℕ) :
    (J.extend R).sifted x z = J.children x R (fun _ => z):=by
  exact J.extend_sum R (markedSifted x z)
private theorem markedSifted_nonnegative (x z:ℝ) (d:ℕ):0 ≤ markedSifted x z d:=by
  unfold markedSifted sequenceSifted
  apply sum_nonneg
  intro p _
  split <;> norm_num
private theorem markedSifted_subcutoff {x u v:ℝ} (d:ℕ) (huv:u ≤ v) :
    markedSifted x v d ≤ markedSifted x u d:=by
  rw [H1AWu.markedSifted_buchstab d huv]
  exact le_add_of_nonneg_right (sum_nonneg fun r _ => markedSifted_nonnegative x r (d*r))
theorem children_nonneg (J:MarkState) (x:ℝ) (R:Finset ℕ) (cutoff:ℕ → ℝ) :
    0 ≤ J.children x R cutoff:=by
  exact sum_nonneg fun d hd => mul_nonneg (J.weight_nonneg d hd)
    (sum_nonneg fun r _ => markedSifted_nonnegative x (cutoff r) (d*r))
theorem children_antitone (J:MarkState) (x:ℝ) (R:Finset ℕ)
    {u v:ℕ → ℝ} (h : ∀ r ∈ R,u r ≤ v r) :
    J.children x R v ≤ J.children x R u:=by
  exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left
    (sum_le_sum fun r hr => markedSifted_subcutoff (d*r) (h r hr))
    (J.weight_nonneg d hd))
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
def markedPrimeBand (x a b:ℝ):Finset ℕ :=
  (Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Nat.Prime
end
end H1Transfer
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
theorem extend_scaledMass (J:MarkState) (R:Finset ℕ) {K δ δ':ℝ}
    (hδ:0 < δ) (hδ':0 < δ') :
    (J.extend R).scaledMass K δ' = (δ/δ' * ∑ r ∈ R,1/(r:ℝ)) * J.scaledMass K δ:=by
  rw [scaledMass,extend_reciprocalMass,scaledMass]
  field_simp [hδ.ne',hδ'.ne'] <;> ring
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
private theorem one_sub_sum_le_prod_sub {ι:Type*} (s:Finset ι) (a:ι → ℝ)
    (ha : ∀ i ∈ s,0 ≤ a i ∧ a i ≤ 1) :
    1 - (∑ i ∈ s,a i) ≤ ∏ i ∈ s,(1 - a i):=by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hia:=ha i (mem_insert_self _ _)
      have hsa : ∀ j ∈ s,0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => ha j (mem_insert_of_mem hj)
      rw [sum_insert hi,prod_insert hi]
      have hmul:=mul_le_mul_of_nonneg_left (ih hsa) (sub_nonneg.mpr hia.2)
      have hsum:0 ≤ ∑ j ∈ s,a j:=sum_nonneg fun j hj => (hsa j hj).1
      nlinarith [mul_nonneg hia.1 hsum]
private theorem twinPartial_at_229:(66060/100000:ℝ) ≤ twinPartial 229:=by
  have hp:(primesUpTo 229).erase 2 =
      ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
        67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,
        139,149,151,157,163,167,173,179,181,191,193,197,199,211,
        223,227,229}:Finset ℕ):=by decide +kernel
  rw [twinPartial_eq_prime_product,hp]
  norm_num
private theorem twin_tail_deficit {k:ℕ} (hk:0 < k) (n:ℕ) :
    (∑ p ∈ Ioc (2*k+1) n,(1 - twinFactor p)) ≤ 1/(4*(k:ℝ)):=by
  let S:=(Ioc (2*k+1) n).filter Nat.Prime
  let half (p:ℕ):=(p-1)/2
  have hodd : ∀ p ∈ S, ∃ j:ℕ,p = 2*j+1 ∧ k < j ∧ j ≤ n:=by
    intro p hp
    obtain ⟨hpN,hpp⟩:=mem_filter.mp hp
    obtain ⟨hlo,hhi⟩:=mem_Ioc.mp hpN
    obtain ⟨j,hj⟩:=hpp.odd_of_ne_two (by omega)
    exact ⟨j,hj,by omega,by omega⟩
  have hinj:Set.InjOn half (↑S:Set ℕ):=by
    intro p hp q hq h
    obtain ⟨j,hj, _, _⟩:=hodd p hp
    obtain ⟨k,hk, _, _⟩:=hodd q hq
    dsimp [half] at h
    omega
  have hsub:S.image half ⊆ Ioc k n:=by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hj
    obtain ⟨k,hk,hkl,hku⟩:=hodd p hp
    exact mem_Ioc.mpr ⟨by dsimp [half]; omega,by dsimp [half]; omega⟩
  calc
    _ = ∑ p ∈ S,1/((p:ℝ)-1)^2:=by
      rw [show S = (Ioc (2*k+1) n).filter Nat.Prime from rfl,sum_filter]
      apply sum_congr rfl
      intro p hp
      have htwo:2 < p:=by have hlo:=(mem_Ioc.mp hp).1; omega
      by_cases h:p.Prime
      · simp [twinFactor,h,htwo]
      · simp [twinFactor,h]
    _ = (1/4:ℝ) * (∑ j ∈ S.image half,1/(j:ℝ)^2):=by
      rw [mul_sum,sum_image hinj]
      apply sum_congr rfl
      intro p hp
      obtain ⟨j,hj,hlo, _⟩:=hodd p hp
      have hh:half p = j:=by dsimp [half]; omega
      have hj':(p:ℝ)-1 = 2*(j:ℝ):=by
        rw [hj]
        push_cast
        ring
      rw [hh,hj']
      have hj₀:(j:ℝ) ≠ 0:=by exact_mod_cast (show j ≠ 0 by omega)
      field_simp
      <;> ring
    _ ≤ (1/4:ℝ) * (∑ j ∈ Ioc k n,1/(j:ℝ)^2):=by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
    _ ≤ (1/4:ℝ) * (1/(k:ℝ)) :=
      mul_le_mul_of_nonneg_left (H1Transfer.sum_inv_sq_le (N:=n) hk) (by norm_num)
    _ = _ := by ring
private def tailTrialDivisors:List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
private def scaledTailDeficit (p:ℕ):ℕ :=
  let d:=(p-1)^2
  if tailTrialDivisors.all (fun q => decide (¬ q ∣ p)) then (100000000+d-1)/d else 0
private theorem twinFactor_deficit_le_scaled {p:ℕ} (hp:229 < p) :
    1-twinFactor p ≤ (scaledTailDeficit p:ℝ)/100000000:=by
  by_cases hprime:p.Prime
  · have htest:tailTrialDivisors.all (fun q => decide (¬q ∣ p)) = true:=by
      simp only [List.all_eq_true,decide_eq_true_eq]
      intro q hq hqp
      have hq':1 < q ∧ q ≤ 43:=by
        simp only [tailTrialDivisors,List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      rcases (Nat.dvd_prime hprime).mp hqp with h₁ | h₂ <;> omega
    let d:=(p-1)^2
    have hd:0 < d:=pow_pos (by omega) 2
    let m:=(100000000+d-1)/d
    have hscaled:100000000 ≤ m*d:=by
      have h₁:=Nat.mod_add_div (100000000+d-1) d
      have h₂:=Nat.mod_lt (100000000+d-1) hd
      dsimp [m]
      rw [mul_comm]
      omega
    have hdR:(d:ℝ) = ((p:ℝ)-1)^2:=by
      dsimp [d]
      rw [Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_one]
    have hd₀:0 < (d:ℝ):=by exact_mod_cast hd
    have hnum:(100000000:ℝ) ≤ (m:ℝ)*(d:ℝ):=by exact_mod_cast hscaled
    have hbound:=(div_le_div_iff₀ hd₀ (by norm_num:(0:ℝ) < 100000000)).2
      (by simpa using hnum:(1:ℝ)*100000000 ≤ (m:ℝ)*(d:ℝ))
    rw [twinFactor,if_pos ⟨hprime,by omega⟩,sub_sub_cancel, ← hdR,
      scaledTailDeficit,if_pos htest]
    exact hbound
  · simp [twinFactor,hprime]
    positivity
private theorem scaledTailDeficit_certificate :
    (∑ p ∈ Ioc 229 2001,scaledTailDeficit p) ≤ 61274:=by decide +kernel
private theorem twin_tail_sum_through_2001 :
    (∑ p ∈ Ioc 229 2001,(1-twinFactor p)) ≤ 61274/100000000:=by
  calc
    _ ≤ ∑ p ∈ Ioc 229 2001,(scaledTailDeficit p:ℝ)/100000000 :=
      sum_le_sum (fun p hp => twinFactor_deficit_le_scaled (mem_Ioc.mp hp).1)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast scaledTailDeficit_certificate) (by norm_num)
theorem twinEulerConstant_ge_66003:(66003/100000:ℝ) ≤ twinEulerConstant:=by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_twinPartial ?_
  filter_upwards [eventually_ge_atTop (2001:ℕ)] with n hn
  have hpart:Ioc 229 2001 ∪ Ioc 2001 n = Ioc 229 n:=by
    ext p
    simp only [mem_union,mem_Ioc]
    omega
  have hd:Disjoint (Ioc 229 2001) (Ioc 2001 n):=disjoint_left.mpr (fun p hp hq =>
    (mem_Ioc.mp hq).1.not_ge (mem_Ioc.mp hp).2)
  have htail₀:(∑ p ∈ Ioc 2001 n,(1-twinFactor p)) ≤ (1:ℝ)/4000:=calc
    _ ≤ (1:ℝ)/(4*((1000:ℕ):ℝ)):=twin_tail_deficit (k:=1000) (by decide) n
    _ = _ := by norm_num
  have hdef:(∑ p ∈ Ioc 229 n,(1-twinFactor p)) ≤ 61274/100000000 + 1/4000:=by
    rw [← hpart,sum_union hd]
    exact add_le_add twin_tail_sum_through_2001 htail₀
  have htail:=one_sub_sum_le_prod_sub (Ioc 229 n) (fun p => 1-twinFactor p)
    (fun p _ => ⟨sub_nonneg.mpr (twinFactor_bounds p).2,
      sub_le_self _ (twinFactor_bounds p).1⟩)
  simp only [sub_sub_cancel] at htail
  have hI:Ico 230 (n+1) = Ioc 229 n:=by
    ext p
    simp only [mem_Ico,mem_Ioc]
    omega
  have hprod:=prod_range_mul_prod_Ico twinFactor (show 230 ≤ n+1 by omega)
  rw [hI] at hprod
  change twinPartial 229 * (∏ p ∈ Ioc 229 n,twinFactor p) = twinPartial n at hprod
  rw [← hprod]
  calc
    _ ≤ (66060/100000)*(1-(61274/100000000+1/4000)):=by norm_num
    _ ≤ _ := mul_le_mul twinPartial_at_229 ((sub_le_sub_left hdef 1).trans htail)
      (by norm_num) (by linarith [twinPartial_at_229])
end
end TwinH2.Iwaniec
end
/- H1WuAngularRational -/
section
open Finset Filter Real H1AWu H1Tail H1Tail.WuGrid
open scoped BigOperators Interval Topology
namespace H1Tail.WuGrid.Fixed
def qNode (k:ℕ):ℚ:=(digit rawA k:ℚ)/1000000000000000
def qSample (x:ℚ):ℚ :=
  let z:=min 8 x
  let k:=min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(qNode k/((k:ℚ)/200))+
    (z*200-k)*(qNode (k+1)/(((k:ℚ)+1)/200))
def edge (H:ℚ) (j:ℕ):ℚ:=1+(H-1)*j/32
def densityAt (s H:ℚ) (j:ℕ):ℚ :=
  qSample ((9999/10000)*((3*s-1)*H/edge H (j+1)-2))
def massAt (terms:ℕ) (H:ℚ) (j:ℕ):ℚ :=
  angularMassUpper terms H (edge H j) (edge H (j+1))
def angular (terms:ℕ) (s H:ℚ):ℚ :=
  ∑ j ∈ range 32,densityAt s H j * massAt terms H j
def angularError (terms:ℕ) (H:ℚ):ℚ :=
  ∑ j ∈ range 32,massAt terms H j
def theta:ℚ:=44/75-2/1000000
def fee (terms:ℕ) (s S:ℚ):ℚ:=S/(2*theta)*angular terms s (S/s)
noncomputable section
theorem cast_qSample (x:ℚ):(qSample x:ℝ) = affineSample (x:ℝ):=by
  have hfloor:⌊(min 8 (x:ℝ))*200⌋₊ = ⌊min 8 x*200⌋₊ := by
    suffices ∀ y:ℚ,⌊(y:ℝ)⌋₊ = ⌊y⌋₊ by
      simpa using this (min 8 x*200)
    intro y
    by_cases hy:0 ≤ y
    · have hy':(0:ℝ) ≤ y:=by exact_mod_cast hy
      apply Nat.le_antisymm
      · rw [Nat.le_floor_iff hy]
        exact_mod_cast Nat.floor_le hy'
      · rw [Nat.le_floor_iff hy']
        exact_mod_cast Nat.floor_le hy
    · have hy':(y:ℝ) ≤ 0:=by exact_mod_cast (le_of_not_ge hy)
      rw [Nat.floor_of_nonpos hy',Nat.floor_of_nonpos (le_of_not_ge hy)]
  unfold affineSample qSample
  dsimp only
  rw [hfloor]
  simp only [qNode,node]
  push_cast
  rfl
theorem edge_zero (H:ℚ):edge H 0 = 1:=by simp [edge]
theorem edge_end (H:ℚ):edge H 32 = H:=by
  unfold edge
  push_cast
  ring
theorem edge_mono {H:ℚ} (hH:1 ≤ H):Monotone (edge H):=by
  intro i j hij
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr hH)) (by norm_num))
end
end H1Tail.WuGrid.Fixed
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def scale (x:ℝ):ℝ:=4*twinEulerConstant*countScale x
end H1Tail.Uniform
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
namespace MarkState
noncomputable def appendPrimeBoxes (J:MarkState):List (Finset ℕ) → MarkState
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
structure State where
  marks:ℝ → MarkState
  e:ℝ
  pos:0 < e
namespace State
def mass (P:State) (x:ℝ):=(P.marks x).scaledMass (Uniform.scale x) P.e
def count (P:State) (s x:ℝ):=(P.marks x).sifted x (x^(P.e/s))
def primes (P:State) (l r x:ℝ):=switchingPrimes (x^(P.e*l)) (x^(P.e*r))
def child (P:State) (l r:ℝ) (hr:r < 1):State where
  marks x:=(P.marks x).extend (P.primes l r x)
  e:=P.e*(1-r)
  pos:=mul_pos P.pos (sub_pos.mpr hr)
def children (P:State) (cut:ℝ → ℕ → ℝ):Amount :=
  fun l r x => (P.marks x).children x (P.primes l r x) (cut x)
def naturalCut (_ : ℝ) (p:ℕ):=(p:ℝ)
def flatCut (P:State) (S x:ℝ) (_ : ℕ):=x^(P.e/S)
theorem positive (P:State):Positive P.mass:=by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hc:0 ≤ twinEulerConstant :=
    (by norm_num:(0:ℝ) ≤ 66003/100000).trans TwinH2.Iwaniec.twinEulerConstant_ge_66003
  apply (P.marks x).scaledMass_nonneg _ P.pos.le
  unfold Uniform.scale countScale
  positivity
theorem count_mono (P:State) {s t x:ℝ} (hx:1 < x) (hs:0 < s) (hst:s ≤ t) :
    P.count s x ≤ P.count t x:=by
  have hz:x^(P.e/t) ≤ x^(P.e/s) :=
    rpow_le_rpow_of_exponent_le hx.le (div_le_div_of_nonneg_left P.pos.le hs hst)
  unfold count
  rw [MarkState.buchstab_difference _ hz]
  exact sub_le_self _ (MarkState.children_nonneg ..)
theorem joins (P:State) (cut:ℝ → ℕ → ℝ) (a b:ℝ):Joins (P.children cut) a b:=by
  intro l m r _ hlm hmr _
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  unfold children MarkState.children primes
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d _
  rw [← mul_add]
  exact congrArg ((P.marks x).weight d * ·)
    (switchingPrimes_sum_adjacent (fun p => markedSifted x (cut x p) (d*p))
      (rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left hlm P.pos.le))
      (rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left hmr P.pos.le))).symm
section
theorem mass_ratio [mertens : MiddleMertens] (P:State) {l r:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1) :
    ∃ h:Fn,Tendsto h atTop (𝓝 ((1/(1-r))*log (r/l))) ∧
      ∀ᶠ x in atTop,(P.child l r hr).mass x = h x*P.mass x:=by
  let g (x:ℝ) := ∑ p ∈ P.primes l r x,1/(p:ℝ)
  have he:(P.e*r)/(P.e*l) = r/l:=by field_simp [P.pos.ne',hl.ne']
  have hg:Tendsto g atTop (𝓝 (log (r/l))):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_switchingPrimes_reciprocal_rpow (mul_pos P.pos hl) (half_pos hε)]
      with x hx
    have h:=hx _ _ le_rfl (mul_le_mul_of_nonneg_left hlr P.pos.le)
    rw [he] at h
    rw [Real.dist_eq]
    exact h.trans_lt (half_lt_self hε)
  refine ⟨_,hg.const_mul (1/(1-r)),?_⟩
  filter_upwards with x
  have H:=(P.marks x).extend_scaledMass (K:=Uniform.scale x) (P.primes l r x)
    P.pos (mul_pos P.pos (sub_pos.mpr hr))
  rw [show P.e/(P.e*(1-r)) = 1/(1-r) by field_simp [P.pos.ne'] ] at H
  exact H
end
section
theorem lower_child [mertens : MiddleMertens] (P:State) {l r s c:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1)
    (cut:ℝ → ℕ → ℝ)
    (hcut : ∀ᶠ x:ℝ in atTop, ∀ p ∈ P.primes l r x,
      cut x p ≤ x^((P.child l r hr).e/s))
    (h:Lower (P.child l r hr).mass ((P.child l r hr).count s) c) :
    Lower P.mass (P.children cut l r) (c/(1-r)*log (r/l)):=by
  obtain ⟨g,hg,hM⟩:=P.mass_ratio hl hlr hr
  rw [show c/(1-r)*log (r/l) = c*(1/(1-r)*log (r/l)) by ring]
  refine (h.transfer P.positive hg hM).mono ?_
  filter_upwards [hcut] with x hx
  unfold count child
  dsimp only
  rw [MarkState.extend_sifted]
  exact (P.marks x).children_antitone _ _ hx
end
section
theorem upper_child [mertens : MiddleMertens] (P:State) {l r s c:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1)
    (cut:ℝ → ℕ → ℝ)
    (hcut : ∀ᶠ x:ℝ in atTop, ∀ p ∈ P.primes l r x,
      x^((P.child l r hr).e/s) ≤ cut x p)
    (h:Upper (P.child l r hr).mass ((P.child l r hr).count s) c) :
    Lower P.mass (fun x => -P.children cut l r x) (-c/(1-r)*log (r/l)):=by
  obtain ⟨g,hg,hM⟩:=P.mass_ratio hl hlr hr
  rw [show -c/(1-r)*log (r/l) = -c*(1/(1-r)*log (r/l)) by ring]
  unfold Upper at h
  refine (h.transfer P.positive hg hM).mono ?_
  filter_upwards [hcut] with x hx
  apply neg_le_neg
  unfold count child
  dsimp only
  rw [MarkState.extend_sifted]
  exact (P.marks x).children_antitone _ _ hx
end
section
theorem lower_buchstab [mertens : MiddleMertens] (P:State) {l r c:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1)
    (h:Lower (P.child l r hr).mass ((P.child l r hr).count (1/r-1)) c) :
    Lower P.mass (P.children naturalCut l r) (c/(1-r)*log (r/l)):=by
  apply P.lower_child hl hlr hr naturalCut _ h
  filter_upwards with x
  intro p hp
  have h₀:=hl.trans_le hlr
  have he:(P.child l r hr).e/(1/r-1) = P.e*r:=by
    change P.e*(1-r)/(1/r-1) = _
    rw [show 1/r-1 = (1-r)/r by field_simp]
    field_simp [(sub_pos.mpr hr).ne']
  rw [he]
  exact (mem_switchingPrimes.mp hp).2.2.2.le
end
section
theorem upper_buchstab [mertens : MiddleMertens] (P:State) {l r c:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1)
    (h:Upper (P.child l r hr).mass ((P.child l r hr).count ((1-r)/l)) c) :
    Lower P.mass (fun x => -P.children naturalCut l r x) (-c/(1-r)*log (r/l)):=by
  apply P.upper_child hl hlr hr naturalCut _ h
  filter_upwards with x
  intro p hp
  have he:(P.child l r hr).e/((1-r)/l) = P.e*l:=by
    change P.e*(1-r)/((1-r)/l) = _
    field_simp [(sub_pos.mpr hr).ne']
  rw [he]
  exact (mem_switchingPrimes.mp hp).2.2.1
end
section
theorem lower_chen [mertens : MiddleMertens] (P:State) {l r S c:ℝ} (hl:0 < l) (hlr:l ≤ r) (hr:r < 1)
    (h:Lower (P.child l r hr).mass ((P.child l r hr).count (S*(1-r))) c) :
    Lower P.mass (P.children (P.flatCut S) l r) (c/(1-r)*log (r/l)):=by
  apply P.lower_child hl hlr hr (P.flatCut S) _ h
  filter_upwards with x
  intro p _
  have he:(P.child l r hr).e/(S*(1-r)) = P.e/S:=by
    change P.e*(1-r)/(S*(1-r)) = _
    rw [mul_div_mul_right _ _ (sub_pos.mpr hr).ne']
  rw [he]
  exact le_rfl
end
end State
end H1Tail.Flow
end
end
/- H1WuSubstitution -/
section
noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace H1Tail.Flow
def invEdge (t:ℝ):=1/(t+1)
def linEdge (S t:ℝ):=1-t/S
theorem invEdge_pos {a:ℝ} (ha:0 < a):0 < invEdge a:=by
  unfold invEdge; positivity
theorem invEdge_lt {a:ℝ} (ha:0 < a):invEdge a < 1 :=
  (div_lt_one (show 0 < a+1 by linarith)).mpr (by linarith)
theorem invEdge_mono {a b:ℝ} (ha:0 < a) (hab:a ≤ b):invEdge b ≤ invEdge a :=
  one_div_le_one_div_of_le (by linarith) (by linarith)
theorem invEdge_time {a:ℝ} (_ha:0 < a):1/invEdge a-1 = a:=by
  unfold invEdge
  rw [one_div_one_div,add_sub_cancel_right]
theorem invEdge_range {a b l r:ℝ} (ha:0 < a) (hab:a ≤ b)
    (hl:invEdge b ≤ l) (hlr:l ≤ r) (hr:r ≤ invEdge a) :
    a ≤ 1/r-1 ∧ 1/l-1 ≤ b:=by
  have hb:=ha.trans_le hab
  have hl₀:=(invEdge_pos hb).trans_le hl
  constructor
  · exact (invEdge_time ha).symm.le.trans (sub_le_sub (one_div_le_one_div_of_le
      (hl₀.trans_le hlr) hr) le_rfl)
  · exact (sub_le_sub (one_div_le_one_div_of_le (invEdge_pos hb) hl) le_rfl).trans_eq (invEdge_time hb)
theorem linEdge_pos {a S:ℝ} (ha:0 < a) (has:a < S):0 < linEdge S a :=
  sub_pos.mpr ((div_lt_one (ha.trans has)).mpr has)
theorem linEdge_lt {a S:ℝ} (ha:0 < a) (hS:0 < S):linEdge S a < 1 :=
  sub_lt_self _ (div_pos ha hS)
theorem linEdge_mono {S a b:ℝ} (hS:0 < S) (hab:a ≤ b):linEdge S b ≤ linEdge S a :=
  sub_le_sub le_rfl (div_le_div_of_nonneg_right hab hS.le)
theorem linEdge_time {S:ℝ} (hS:0 < S) (a:ℝ):S*(1-linEdge S a) = a:=by
  unfold linEdge
  rw [sub_sub_cancel,mul_div_cancel₀ _ hS.ne']
theorem buchstab_subst {a b:ℝ} (ha:0 < a) (hab:a ≤ b) (g:ℝ → ℝ) :
    (∫ t in invEdge b..invEdge a,g (1/t-1)/(1-t)/t) = ∫ z in a..b,g z/z:=by
  let f (t:ℝ):=1/t-1
  let d (t:ℝ) := -1/t^2
  have hb:=ha.trans_le hab
  have hm:=invEdge_mono ha hab
  have hpt (t:ℝ) (ht:t ∈ [[invEdge b,invEdge a]]):0 < t ∧ t < 1:=by
    rw [uIcc_of_le hm] at ht
    exact ⟨(invEdge_pos hb).trans_le ht.1,ht.2.trans_lt (invEdge_lt ha)⟩
  have hc:ContinuousOn f [[invEdge b,invEdge a]] :=
    (continuousOn_const.div continuousOn_id (fun t ht => (hpt t ht).1.ne')).sub continuousOn_const
  have hd (t:ℝ) (ht:t ∈ Ioo (min (invEdge b) (invEdge a)) (max (invEdge b) (invEdge a))) :
      HasDerivAt f (d t) t:=by
    have ht₀:=(hpt t ⟨ht.1.le,ht.2.le⟩).1
    simpa only [f,d,one_div,Pi.inv_def,id_eq] using
      ((hasDerivAt_id t).inv ht₀.ne').sub_const 1
  have h:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g:=fun z => g z/z) hc hd (fun t _ => div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  change (∫ t in invEdge b..invEdge a,(g (1/t-1)/(1/t-1))*(-1/t^2)) =
    ∫ z in 1/invEdge b-1..1/invEdge a-1,g z/z at h
  rw [invEdge_time hb,invEdge_time ha,intervalIntegral.integral_symm a b] at h
  apply neg_injective
  rw [← h,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  obtain ⟨h₀,h₁⟩:=hpt t ht
  have hh:1/t-1 = (1-t)/t:=by field_simp
  dsimp only
  rw [hh]
  field_simp [(sub_pos.mpr h₁).ne']
theorem chen_subst {S a b:ℝ} (hS:0 < S) (g:ℝ → ℝ) :
    (∫ t in linEdge S b..linEdge S a,g (S*(1-t))/(1-t)/t) =
      ∫ z in a..b,S/(z*(S-z))*g z:=by
  let f (z:ℝ):=S/(z*(S-z))*g z
  calc
    _ = ∫ t in linEdge S b..linEdge S a,S*f (S*(1-t)):=by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [f]
      rw [show S-S*(1-t) = S*t by ring]
      simp only [div_eq_mul_inv,mul_inv_rev]
      have h:S*S⁻¹ = 1:=mul_inv_cancel₀ hS.ne'
      calc
        _ = (S*S⁻¹)*(S*S⁻¹)*(g (S*(1-t))*(1-t)⁻¹*t⁻¹):=by rw [h]; ring
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun t => f (S*t)) 1,
        intervalIntegral.integral_comp_mul_left f hS.ne',linEdge_time hS,linEdge_time hS,
        smul_eq_mul,mul_inv_cancel_left₀ hS.ne']
end H1Tail.Flow
end
end
/- H1WuLogPanel -/
section
noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace H1Tail.WuGrid.Fixed
def kernel (S t:ℝ):ℝ:=S/(2*t*(S-t))
theorem lower_log {t:ℝ} (ht:2 ≤ t) (ht':t ≤ 4) :
    t*V t/2 = log (t-1):=by
  have he:(∫ z in (2-1:ℝ)..(t-1),U z) = 2*log (t-1):=by
    rw [show (2-1:ℝ) = 1 by norm_num]
    have hb:1 ≤ t-1:=by linarith
    calc
      _ = ∫ z in (1:ℝ)..(t-1),2*(1/z):=by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hb] at hz
        have hz₀:=zero_lt_one.trans_le hz.1
        change U z = 2*(1/z)
        rw [← mul_div_assoc,mul_one,eq_div_iff hz₀.ne',mul_comm]
        exact U_initial hz₀ (by linarith only [hz.2,ht'])
      _ = _ := by rw [intervalIntegral.integral_const_mul,buchstab_panel_mass zero_lt_one hb,div_one]
  rw [V_delay le_rfl ht,V_initial le_rfl,he]
  ring
private theorem pair_bound {S a b u v:ℝ} (ha:2 ≤ a) (hb:b < S) (hS:S ≤ 4)
    (hu:u ∈ Icc a b) (hv:v ∈ Icc a b) (huv:u ≤ v) (he:u+v = a+b) :
    0 ≤ kernel S u*(log (u-1)-(log (a-1)+log (b-1))/2)+
      kernel S v*(log (v-1)-(log (a-1)+log (b-1))/2):=by
  have ha':0 < a-1:=by linarith
  have hb':0 < b-1:=by linarith only [ha',hu.1,hu.2]
  have hu':0 < u-1:=by linarith only [ha',hu.1]
  have hv':0 < v-1:=by linarith only [ha',hv.1]
  have hSp:0 < S:=by linarith only [hb,hb']
  have hlog:log (a-1)+log (b-1) ≤ log (u-1)+log (v-1):=by
    rw [← log_mul ha'.ne' hb'.ne',← log_mul hu'.ne' hv'.ne']
    apply log_le_log (mul_pos ha' hb')
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2),
      congrArg (fun z => u*z) he,he]
  have hmono:=log_le_log hu' (sub_le_sub_right huv 1)
  have hk:0 ≤ kernel S u :=
    div_nonneg hSp.le (mul_nonneg (by linarith) (by linarith only [hu.2,hb]))
  have hkv:kernel S u ≤ kernel S v:=by
    have hp:0 < 2*v*(S-v):=mul_pos (by linarith) (by linarith only [hv.2,hb])
    apply div_le_div_of_nonneg_left hSp.le hp
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv)
      (show 0 ≤ u+v-S by linarith only [hu.1,hv.1,ha,hS])]
  have h₁:=mul_nonneg hk (sub_nonneg.mpr hlog)
  have h₂:=mul_nonneg (sub_nonneg.mpr hkv)
    (show 0 ≤ log (v-1)-(log (a-1)+log (b-1))/2 by linarith only [hmono,hlog])
  linarith only [h₁,h₂]
theorem log_panel {S a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S) (hS:S ≤ 4) :
    (log (b*(S-a)/(a*(S-b)))/2)*((log (a-1)+log (b-1))/2) ≤
      ∫ t in a..b,kernel S t*log (t-1):=by
  let c:=(log (a-1)+log (b-1))/2
  let f (t:ℝ):=kernel S t*(log (t-1)-c)
  have hk:ContinuousOn (kernel S) (Icc a b):=by
    unfold kernel
    refine continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    exact (mul_pos (by linarith only [ht.1,ha]:0 < 2*t)
      (sub_pos.mpr (ht.2.trans_lt hb))).ne'
  have hl:ContinuousOn (fun t:ℝ => log (t-1)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).log (fun t ht =>
      (show 0 < t-1 by linarith only [ht.1,ha]).ne')
  have hf:ContinuousOn f (Icc a b):=hk.mul (hl.sub continuousOn_const)
  have hmem (t:ℝ) (ht:t ∈ Icc a b):a+b-t ∈ Icc a b :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hfi:IntervalIntegrable f volume a b:=hf.intervalIntegrable_of_Icc hab
  have hgi:IntervalIntegrable (fun t => f (a+b-t)) volume a b :=
    (hf.comp (continuousOn_const.sub continuousOn_id) hmem).intervalIntegrable_of_Icc hab
  have hpair:0 ≤ ∫ t in a..b,f t + f (a+b-t):=by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    rcases le_total t (a+b-t) with h | h
    · exact pair_bound ha hb hS ht (hmem t ht) h (by ring)
    · rw [add_comm]
      exact pair_bound ha hb hS (hmem t ht) ht h (by ring)
  rw [intervalIntegral.integral_add hfi hgi,intervalIntegral.integral_comp_sub_left f (a+b),
    show a+b-a = b by ring,show a+b-b = a by ring] at hpair
  have hnon:0 ≤ ∫ t in a..b,f t:=by linarith only [hpair]
  have he:f = fun t => kernel S t*log (t-1) - kernel S t*c:=by
    funext t; exact mul_sub _ _ _
  have hi:IntervalIntegrable (fun t => kernel S t*log (t-1)) volume a b :=
    (hk.mul hl).intervalIntegrable_of_Icc hab
  rw [he] at hnon
  change 0 ≤ ∫ t in a..b,kernel S t*log (t-1)-kernel S t*c at hnon
  rw [intervalIntegral.integral_sub hi
    ((hk.intervalIntegrable_of_Icc hab).mul_const c),intervalIntegral.integral_mul_const] at hnon
  have hm:(∫ t in a..b,kernel S t) = log (b*(S-a)/(a*(S-b)))/2 :=
    twoThreshold_panel_mass (by linarith) hab hb
  rw [hm] at hnon
  exact sub_nonneg.mp hnon
end H1Tail.WuGrid.Fixed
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
theorem upper_cont:ContinuousOn upperBase (Ioi 0) :=
  (continuousOn_id.mul WuGrid.U_cont).div_const _
theorem lower_cont:ContinuousOn lowerBase (Ioi 0) :=
  (continuousOn_id.mul WuGrid.V_cont).div_const _
theorem Joins.neg {F:Amount} {a b:ℝ} (h:Joins F a b) :
    Joins (fun l r x => -F l r x) a b:=by
  intro l m r hl hlm hmr hr
  filter_upwards [h l m r hl hlm hmr hr] with x hx
  rw [← hx,neg_add]
theorem Lower.half {M f:Fn} {a:ℝ} (h:Lower M f a) :
    Lower M (fun x => f x/2) (a/2):=by
  intro ε he
  filter_upwards [h _ (show 0 < 2*ε by positivity)] with x hx
  linarith only [hx]
private theorem diagonal_limit {M:Fn} {a b:ℝ} {F:Amount} {g:ℝ × ℝ → ℝ}
    (hp:Positive M) (ha:0 < a) (hab:a ≤ b) (hb:b < 1)
    (hj:Joins F a b) (hg:ContinuousOn g (Triangle a b))
    (hc : ∀ l r,a ≤ l → l ≤ r → r ≤ b → r-l ≤ meshWidth → Lower M (F l r) (g (l,r)/(1-r)*log (r/l))) :
    Lower M (F a b) (∫ t in a..b,g (t,t)/(1-t)/t):=by
  have h₀:ContinuousOn (fun p:ℝ × ℝ => g p/(1-p.2)) (Triangle a b) :=
    hg.div (continuousOn_const.sub continuousOn_snd)
      (fun _ ht => (sub_pos.mpr (ht.2.2.trans_lt hb)).ne')
  exact mesh_lower hp ha hab hj h₀ hc
namespace State
def BRows (P:State) (a b:ℝ) (gain:ℝ):Prop :=
  ∀ l r,invEdge b ≤ l → l ≤ r → r ≤ invEdge a →
  r-l ≤ meshWidth → ∀ hr:r < 1,
    Lower (P.child l r hr).mass ((P.child l r hr).count (1/r-1)) (lowerBase (1/r-1)+gain)
def URows (P:State) (a b:ℝ) (gain:ℝ):Prop :=
  ∀ l r,invEdge b ≤ l → l ≤ r → r ≤ invEdge a →
  r-l ≤ meshWidth → ∀ hr:r < 1,
    Upper (P.child l r hr).mass ((P.child l r hr).count ((1-r)/l)) (upperBase ((1-r)/l)-gain)
def CRows (P:State) (S a b:ℝ) (gain:ℝ):Prop :=
  ∀ l r,linEdge S b ≤ l → l ≤ r → r ≤ linEdge S a →
  r-l ≤ meshWidth → ∀ hr:r < 1,
    Lower (P.child l r hr).mass ((P.child l r hr).count (S*(1-r))) (lowerBase (S*(1-r))+gain)
section
theorem from_lower [mertens : MiddleMertens] (P:State) {a b g:ℝ} (ha:0 < a) (hab:a ≤ b)
    (h:P.BRows a b g) :
    Lower P.mass (P.children naturalCut (invEdge b) (invEdge a))
      (∫ t in a..b,(lowerBase t+g)/t):=by
  let A:=invEdge b
  let B:=invEdge a
  have hA:=invEdge_pos (ha.trans_le hab)
  have hB:=invEdge_lt ha
  have hC:ContinuousOn (fun p:ℝ × ℝ => 1/p.2-1) (Triangle A B) :=
    (continuousOn_const.div continuousOn_snd
      (fun _ ht => ((hA.trans_le ht.1).trans_le ht.2.1).ne')).sub continuousOn_const
  have hM:MapsTo (fun p:ℝ × ℝ => 1/p.2-1) (Triangle A B) (Ioi 0) :=
    fun _ ht => ha.trans_le (invEdge_range ha hab ht.1 ht.2.1 ht.2.2).1
  have hG:ContinuousOn (fun p:ℝ × ℝ => lowerBase (1/p.2-1)+g) (Triangle A B) :=
    (lower_cont.comp hC hM).add continuousOn_const
  rw [← buchstab_subst ha hab (fun t => lowerBase t+g)]
  apply diagonal_limit P.positive hA (invEdge_mono ha hab) hB (P.joins _ _ _) hG
  intro l r hl hlr hr hwidth
  exact P.lower_buchstab (hA.trans_le hl) hlr (hr.trans_lt hB)
    (h l r hl hlr hr hwidth (hr.trans_lt hB))
end
section
theorem from_upper [mertens : MiddleMertens] (P:State) {a b g:ℝ} (ha:0 < a) (hab:a ≤ b)
    (h:P.URows a b g) :
    Lower P.mass (fun x => -P.children naturalCut (invEdge b) (invEdge a) x)
      (∫ t in a..b,(-(upperBase t-g))/t):=by
  let A:=invEdge b
  let B:=invEdge a
  have hA:=invEdge_pos (ha.trans_le hab)
  have hB:=invEdge_lt ha
  have hC:ContinuousOn (fun p:ℝ × ℝ => (1-p.2)/p.1) (Triangle A B) :=
    (continuousOn_const.sub continuousOn_snd).div continuousOn_fst (fun _ ht => (hA.trans_le ht.1).ne')
  have hM:MapsTo (fun p:ℝ × ℝ => (1-p.2)/p.1) (Triangle A B) (Ioi 0) :=
    fun _ ht => div_pos (sub_pos.mpr (ht.2.2.trans_lt hB)) (hA.trans_le ht.1)
  have hG:ContinuousOn (fun p:ℝ × ℝ => -(upperBase ((1-p.2)/p.1)-g)) (Triangle A B) :=
    ((upper_cont.comp hC hM).sub continuousOn_const).neg
  rw [← buchstab_subst ha hab (fun t => -(upperBase t-g))]
  have he:(∫ t in A..B, -(upperBase (1/t-1)-g)/(1-t)/t) =
      (∫ t in A..B, -(upperBase ((1-t)/t)-g)/(1-t)/t):=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (invEdge_mono ha hab)] at ht
    have ht₀:=hA.trans_le ht.1
    dsimp only
    rw [show 1/t-1 = (1-t)/t by field_simp]
  rw [he]
  apply diagonal_limit P.positive hA (invEdge_mono ha hab) hB (P.joins _ _ _).neg hG
  intro l r hl hlr hr hwidth
  exact P.upper_buchstab (hA.trans_le hl) hlr (hr.trans_lt hB)
    (h l r hl hlr hr hwidth (hr.trans_lt hB))
end
section
theorem from_chen [mertens : MiddleMertens] (P:State) {S a b g:ℝ} (ha:0 < a) (hab:a ≤ b) (hb:b < S)
    (h:P.CRows S a b g) :
    Lower P.mass (fun x => P.children (P.flatCut S) (linEdge S b) (linEdge S a) x/2)
      (∫ t in a..b,WuGrid.Fixed.kernel S t*(lowerBase t+g)):=by
  have hS:=(ha.trans_le hab).trans hb
  let A:=linEdge S b
  let B:=linEdge S a
  have hA:=linEdge_pos (ha.trans_le hab) hb
  have hB:=linEdge_lt ha hS
  have hC:ContinuousOn (fun p:ℝ × ℝ => S*(1-p.2)) (Triangle A B) :=
    continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)
  have hM:MapsTo (fun p:ℝ × ℝ => S*(1-p.2)) (Triangle A B) (Ioi 0) :=
    fun _ ht => mul_pos hS (sub_pos.mpr (ht.2.2.trans_lt hB))
  have hG:ContinuousOn (fun p:ℝ × ℝ => lowerBase (S*(1-p.2))+g) (Triangle A B) :=
    (lower_cont.comp hC hM).add continuousOn_const
  have hreal:Lower P.mass (P.children (P.flatCut S) A B)
      (∫ t in A..B,(lowerBase (S*(1-t))+g)/(1-t)/t):=by
    apply diagonal_limit P.positive hA (linEdge_mono hS hab) hB (P.joins _ _ _) hG
    intro l r hl hlr hr hwidth
    exact P.lower_chen (hA.trans_le hl) hlr (hr.trans_lt hB)
      (h l r hl hlr hr hwidth (hr.trans_lt hB))
  have he:(∫ t in a..b,WuGrid.Fixed.kernel S t*(lowerBase t+g)) =
      (∫ t in A..B,(lowerBase (S*(1-t))+g)/(1-t)/t)/2:=by
    unfold A B
    rw [chen_subst hS (fun z => lowerBase z+g),← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [WuGrid.Fixed.kernel,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  exact hreal.half
end
end State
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
theorem Improved.weaken {P:State} {u:Bool} {s g h:ℝ} (hg:P.Improved u s g)
    (hh:h ≤ g):P.Improved u s h:=by
  cases u
  · rw [improved_lower] at hg ⊢
    exact hg.weaken P.positive (add_le_add le_rfl hh)
  · rw [improved_upper] at hg ⊢
    exact Lower.weaken hg P.positive (neg_le_neg (sub_le_sub le_rfl hh))
theorem early_upper {P:State} {s t g:ℝ} (hs:0 < s) (hst:s ≤ t) (ht:t ≤ 3)
    (h:P.Improved true t g):P.Improved true s g:=by
  rw [improved_upper,upperBase,WuGrid.U_initial (hs.trans_le hst) ht] at h
  rw [improved_upper,upperBase,WuGrid.U_initial hs (hst.trans ht)]
  apply Lower.mono h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact neg_le_neg (P.count_mono hx hs hst)
theorem difference (P:State) {a b x:ℝ} (hx:1 < x) (ha:0 < a) (hab:a ≤ b) :
    P.count (a+1) x = P.count (b+1) x -
      P.children naturalCut (invEdge b) (invEdge a) x:=by
  have hw:x^(P.e/(b+1)) ≤ x^(P.e/(a+1)) :=
    rpow_le_rpow_of_exponent_le hx.le
      (div_le_div_of_nonneg_left P.pos.le (by linarith) (by linarith))
  unfold count children primes naturalCut invEdge
  rw [MarkState.buchstab_difference _ hw,mul_one_div,mul_one_div]
private theorem integrate {a b g:ℝ} (ha:0 < a) (hab:a ≤ b)
    {F:ℝ → ℝ} (hF:ContinuousOn F (Ioi 0)) :
    (∫ t in a..b,(t*F t/2+g)/t) =
      (∫ t in a..b,F t)/2 + log (b/a)*g:=by
  have hf:IntervalIntegrable F volume a b :=
    (hF.mono (fun _ ht => ha.trans_le ht.1)).intervalIntegrable_of_Icc hab
  have h₁:ContinuousOn (fun t:ℝ => 1/t) (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')
  rw [← WuGrid.buchstab_panel_mass ha hab,← intervalIntegral.integral_div,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add (hf.div_const 2)
      ((h₁.intervalIntegrable_of_Icc hab).mul_const g)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have ht₀:=ha.trans_le ht.1
  dsimp only
  field_simp
section
theorem upper_step [mertens : MiddleMertens] {P:State} {a b g d:ℝ}
    (ha:1 ≤ a) (hab:a ≤ b) (h:P.Improved true (b+1) d)
    (rows:P.BRows a b g) :
    P.Improved true (a+1) (log (b/a)*g+d):=by
  have hpos:=zero_lt_one.trans_le ha
  have hr:=P.from_lower hpos hab rows
  unfold lowerBase at hr
  rw [integrate hpos hab WuGrid.V_cont] at hr
  have hu:=WuGrid.U_delay (show 2 ≤ a+1 by linarith) (add_le_add hab le_rfl)
  rw [add_sub_cancel_right,add_sub_cancel_right] at hu
  rw [improved_upper,Upper] at h ⊢
  have hm:=hr.plus h
  rw [show (∫ t in a..b,WuGrid.V t)/2+log (b/a)*g+-(upperBase (b+1)-d) =
    -(upperBase (a+1)-(log (b/a)*g+d)) by unfold upperBase; linarith only [hu] ] at hm
  refine hm.mono ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [P.difference hx hpos hab]
  linarith
end
section
theorem lower_step [mertens : MiddleMertens] {P:State} {a b g d:ℝ}
    (ha:1 ≤ a) (hab:a ≤ b) (h:P.Improved false (b+1) d)
    (rows:P.URows a b g) :
    P.Improved false (a+1) (log (b/a)*g+d):=by
  have hpos:=zero_lt_one.trans_le ha
  have hr:=P.from_upper hpos hab rows
  unfold upperBase at hr
  have he:(∫ t in a..b, -(t*WuGrid.U t/2-g)/t) =
      (∫ t in a..b,(t*(-WuGrid.U t)/2+g)/t):=by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  rw [he,integrate hpos hab (F:=fun t => -WuGrid.U t) WuGrid.U_cont.neg,
    intervalIntegral.integral_neg] at hr
  have hv:=WuGrid.V_delay (show 2 ≤ a+1 by linarith) (add_le_add hab le_rfl)
  rw [add_sub_cancel_right,add_sub_cancel_right] at hv
  rw [improved_lower] at h ⊢
  have hm:=hr.plus h
  rw [show -(∫ t in a..b,WuGrid.U t)/2+log (b/a)*g+(lowerBase (b+1)+d) =
    lowerBase (a+1)+(log (b/a)*g+d) by unfold lowerBase; linarith only [hv] ] at hm
  refine hm.mono ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [P.difference hx hpos hab]
  linarith
end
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
def Children (P:State) (F:State → Prop):Prop :=
  ∀ l r,1/7 ≤ l → l ≤ r → r ≤ 1/2 → r-l ≤ meshWidth → ∀ hr:r < 1,F (P.child l r hr)
def AllTimes (P:State) (u:Bool) (s g:ℝ):Prop :=
  ∀ t,floorTime u ≤ t → t ≤ s → P.Improved u t g
def Plain (P:State):Prop := ∀ u,P.AllTimes u 7 0
theorem Children.map {P:State} {F G:State → Prop} (h:P.Children F)
    (m : ∀ Q,F Q → G Q):P.Children G :=
  fun l r hl hlr hr hw hr' => m _ (h l r hl hlr hr hw hr')
private theorem bounds {a b l r:ℝ} (ha:1 ≤ a) (hab:a ≤ b) (hb:b ≤ 6)
    (hl:invEdge b ≤ l) (hlr:l ≤ r) (hr:r ≤ invEdge a) :
    1/7 ≤ l ∧ r ≤ 1/2 ∧ a ≤ 1/r-1 ∧ 1/r-1 ≤ (1-r)/l ∧ (1-r)/l ≤ b:=by
  have h₀:=zero_lt_one.trans_le ha
  have h₁:=(invEdge_pos (h₀.trans_le hab)).trans_le hl
  have h₂:=h₁.trans_le hlr
  have h₃:=hr.trans_lt (invEdge_lt h₀)
  obtain ⟨hleft,hright⟩:=invEdge_range h₀ hab hl hlr hr
  refine ⟨le_trans ?_ hl,hr.trans ?_,hleft,?_,?_⟩
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [show 1/r-1 = (1-r)/r by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h₃.le) h₁ hlr
  · rw [show 1/l-1 = (1-l)/l by field_simp] at hright
    exact (div_le_div_of_nonneg_right (sub_le_sub le_rfl hlr) h₁.le).trans hright
section
theorem delayed [mertens : MiddleMertens] {P:State} {u:Bool} {a b d g:ℝ}
    (ha:floorTime (!u) ≤ a) (hab:a ≤ b) (hb:b ≤ 6)
    (h:P.Improved u (b+1) d)
    (hc:P.Children (fun Q => Q.AllTimes (!u) b g)) :
    P.Improved u (a+1) (log (b/a)*g+d):=by
  have ha':1 ≤ a:=by cases u <;> norm_num [floorTime] at ha <;> linarith
  cases u
  · refine lower_step ha' hab h ?_
    intro l r hl hlr hr hw hr'
    obtain ⟨hl',hr'',h₁,h₂,h₃⟩:=bounds ha' hab hb hl hlr hr
    exact hc l r hl' hlr hr'' hw hr' _ (ha.trans (h₁.trans h₂)) h₃
  · refine upper_step ha' hab h ?_
    intro l r hl hlr hr hw hr'
    obtain ⟨hl',hr'',h₁,h₂,h₃⟩:=bounds ha' hab hb hl hlr hr
    exact hc l r hl' hlr hr'' hw hr' _ (ha.trans h₁) (h₂.trans h₃)
end
section
theorem backward [mertens : MiddleMertens] {P:State} {u:Bool} {s g:ℝ}
    (h:P.Improved u s g) (hmax:s ≤ 7) (hc:P.Children Plain) :
    P.AllTimes u s g:=by
  intro t ht hts
  have descend (v:ℝ) (hv:floorTime (!u) ≤ v-1) (hvs:v ≤ s) :
      P.Improved u v g:=by
    have h':=h
    rw [show s = s-1+1 by ring] at h'
    have hh:=delayed hv (sub_le_sub hvs le_rfl) (by linarith:s-1 ≤ 6) h'
      (g:=0) (hc.map (fun Q hQ t ht hts => hQ _ t ht (by linarith)))
    simpa only [mul_zero,zero_add,sub_add_cancel] using hh
  cases u
  · exact descend t (by norm_num [floorTime] at ht ⊢; linarith) hts
  · have ht':0 < t:=zero_lt_one.trans_le ht
    rcases le_or_gt s 3 with hs | hs
    · exact early_upper ht' hts hs h
    rcases le_or_gt t 3 with ht₃ | ht₃
    · exact early_upper ht' ht₃ le_rfl (descend 3 (by norm_num [floorTime]) hs.le)
    exact descend t (by norm_num [floorTime]; linarith) hts
end
theorem chen_children {P:State} {S a b g:ℝ} (ha:2 ≤ a) (hab:a ≤ b)
    (hS:0 < S) (hlo:1/7 ≤ linEdge S b) (hhi:linEdge S a ≤ 1/2)
    (h:P.Children (fun Q => Q.AllTimes false b g)) :
    P.CRows S a b g:=by
  intro l r hl hlr hr hw hr'
  have h₁:=mul_le_mul_of_nonneg_left (sub_le_sub (le_refl (1:ℝ)) hr) hS.le
  have h₂:=mul_le_mul_of_nonneg_left (sub_le_sub (le_refl (1:ℝ)) (hl.trans hlr)) hS.le
  rw [linEdge_time hS] at h₁ h₂
  exact h l r (hlo.trans hl) hlr (hr.trans hhi) hw hr' _ (ha.trans h₁) h₂
end State
end H1Tail.Flow
end
end
/- H1WuSparseKernel -/
section
namespace H1Tail.Sparse
abbrev D:=Nat × Nat
abbrev Panel:=Nat × Nat
def unit:Nat:=1000000000000
def scale:Nat:=1000000
def rawU:Nat:=0x1a3700000000001a5900000000001a7b00000000001a9d00000000001abf00000000001ae180000000001b0400000000001b2700000000001b4a00000000001b6d00000000001b9000000000001bb380000000001bd780000000001bfb00000000001c1f00000000001c4380000000001c6780000000001c8c00000000001cb100000000001cd600000000001cfb00000000001d2000000000001d4580000000001d6b80000000001d9100000000001db780000000001ddd80000000001e0400000000001e2a80000000001e5180000000001e7880000000001e9f800000a4801ec700000366d01eee80000635401f168000090ec01f3e80000bf4b01f6680000ee7501f8f000011e5801fb7800014f0b01fe080001807d0200980001b2c50203280001e5e50205c0000219cd02085800024e94020af800028429020d980002baa30210380002f2050212e000032a3f0215900003635302184000039d59021af00003d855021da0000414490220600004511202231800048eee0225d80004cdb902289800050d8b022b6000054e54022e30000590170230f80005d3000233d0000616d60236a000065bda0239780006a1e7023c580006e902023f380007314202422000077a980245000007c52f0247f0000810d0024ae000085da7024dd00008abb80250c80008faf40253c000094b730256c000099d260259c00009f025025cc8000a4461025fd0000a99f30262e0000af0cb0265f0000b4902026908000ba289026c20000bfd7a026f40000c59c5027260000cb783027588000d16a60278b0000d7746027be0000dd956027f10000e3cee028248000ea200028580000f08a60288c0000f70d2028c00000fda9d028f48001045f90292980010b2ec0295e800112190029938001191eb029c90001203ef029ff0001277a302a3500012ed2102a6b00013647002aa180013dd8202ad880014585e02b0f80014d51e02b470001553b602b7e80015d44002bb68001656b002bef00016db0d02c2780017617202c6000017e9e602c9980018744902cd28001900df02d0c800198f7302d468001a203502d808001ab32d02dbb0001b484f02df60001bdfa402e310001c794702e6c8001d152d02ea80001db37302ee40001e540d02f208001ef70502f5d0001f9c7702f9a00020445802fd780020eeb103015000219b9f03052800224b2c0309100022fd3a030cf80023b1fa0310e0002469760314d8002523910318c80025e090031cc80026a0410320c8002762d70324d0002828490328d80028f0b5032ce80029bc12033100002a8a6b033518002b5bdf033938002c3066033d60002d080b034188002de2ed0345b8002ec1050349f0002fa25e034e300030870403527000316f180356b000325aa6035b0000334993035f5000343c130363a80035321f03680000362bd9036c68003729250370d000382a3a03753800392f240379a8003a37de037e28003b44610382a0003c54f8038728003d6975038bb0003e820e039040003f9ebe0394d80040bf940399700041e4b3039e1000430e1703a2b800443bce03a76800456de903ac180046a48b03b0d80047df9d03b59000491f6a03ba58004a63c703bf28004bacd903c3f8004cfac503c8d0004e4d8703cdb0004fa53103d290005101e903d7800052639803dc700053ca7803e1680055368703e6600056a7ec03eb6800581e9103f07000599ab103f588005b1c3703fa98005ca37203ffb8005e303a0404e0005fc2b6040a0800615b0f040f400062f93004147800649d560419b800664782041f000067f7c90424480069ae540429a0006b6b10042ef8006d2e3b043458006ef7d70439c00070c7fb043f3000729ebc0444a800747c32044a2800766073044fa800784bab045538007a3dc9045ac8007c370d046068007e376704660800803f17046bb000824e22047160008464a1047718008682ad047cd00088a874048298008ad5e7048868008d0b35048e38008f488c04941800918dde0499f80093db6f049fe80096313104a5d800988f6904abd8009af60a04b1d8009d655904b7e0009fdd5e04bdf000a25e3604c41000a4e7ea04ca3000a77ac004d05800aa16c104d68800acbc0c04dcc000af6abf04e30000b222f904e95000b4e4c604efa000b7b06c04f5f800ba85f804fc5800bd658a0502c000c04f4305093800c34330050fb000c6419a05163000c94a8e051cc000cc5e1b05235000cf7c8b0529f000d2a5da05309000d5da5205374000d919ef053df800dc64e90544b800dfbb64054b7800e31d9905524800e68b8605592000ea056405600800ed8b450566f000f11d77056de000f4bc0e0574e000f8671c057be000fc1ef20582f000ffe38f058a080103b530059128010793fe059850010b8023059f88010f79b405a6c00113810405ae080117961605b550011bb93d05bca8011fea7c05c41001242a0005cb780128781e05d2f0012cd4db05da680131408c05e1f00135bb3805e980013a452105f120013ede6205f8c00143875406007001483ffe060828014d08a5060ff00151e1660617b80156ca9b061f90015bc44e0627700160cec6062f580165ea36063750016b16bf063f50017054a80647580175a427064f70017b055d065788018078a9065fb00185fe190667e8018b95e4067028019140570678700196fda90680c0019cce1406892001a2b1be06918801a8a8f50699f801aeb3f406a27801b4d2e206ab0001bb060f06b39001c14db906bc3001c7aa0906c4e001ce1b3d06cd9001d4a1bb06d65001db3d9b06df2001e1ef1e06e7f801e8b69806f0d801ef944a06f9c801f688630702c001fd9339070bc00204b5100714d0020bee18071df002133e97072718021aa6e60730480222274b0739880229bffa0742d80231713a074c3002393b6807559002411ece075f0002491ba207687802513243077200025962e9077b980261ade0078538026a138a078ee0027294350798a0027b300807a2600283e78f07ac38028cbadf07b6100295aa8507c000029eb69807c9f802a7df9307d40002b125b607de1002ba896b07e83002c40af307f25802cdaab907fc9002d769010806d802e1462308113002eb4279081b9002f55e720825f802ff9a690830780309f693083b0003147375084598031f115a0850380329d0b5085af00334b1bf0865a8033fb515087078034adadd087b580356238f08864003618fa3089138036d1f6c089c380378d36308a7500384abc908b2700390a92e08bda0039ccbe908c8e003a9146408d42803b5832008df8803c2186208eaf003ced4c008f66803dbb8970901f003e8c457090d8803f5f8720919300403555b0924e00410db9b0930a8041e8b7f093c78042c65a6094858043a6a7509544804489a650960480456f5f0096c5804657d93097878047431cb0984a8048313170990e8049221f6099d3804a15eeb09a99804b0ca7709b60004c0653309c28004d02f7d09cf1004e029ef09dbb004f0551109e8600500b16e09f51805113fa50a01e80522001a0a0ec80532f3700a1bb805441a360a28b8055574fe0a35d0056704460a42f00578c8cb0a5020058ac30f0a5d68059cf3960a6ac005af5b0c0a782005c1fa210a859805d4d1490a932805e7e1220aa0c005fb2a730aae68060eadcb0abc2806226bb80ac9f8063664f40ad7d8064a9a250ae5c8065f0bf40af3d00673baf80b01e80688a7f00b1010069dd38b0b1e5006b33e640b2c9806c8e9550b3af806ded4ea0b497006f501d90b57f0070b71010b6688072222f40b7530073918810b83f0075052520b92c00767d13b0ba1a8077f95e90bb0980797a1480bbfa807aff3e30bcec007c88ebd0bddf007e172780bed3807fa9fe10bfc90081417db0c0bf8082ddb360c1b780847eab20c2b10086247240c3ab8087cf1780c4a700897ea880c5a4008b332910c6a2008cec9f80c7a1808eab0fb0c8a280906e7eb0c9a4809236f2f0caa80094047060cbad0095d6fc30ccb30097ae9cd0cdba00998b5790cec3009b6d2f30cfcc809d542cc0d0d8009f4051e0d1e480a131a660d2f280a32834b0d40200a5240230d51300a7253470d62500a92bd250d73880ab37ff50d84d80ad49c140d96380af613d30da7b00b17e77f0db9480b3a19320dcaf00b5ca9780ddca80b7f9a700dee800ba2ec580e00680bc6a1670e12700beab9de0e24880c0f38330e36b80c341cbe0e49000c596a100e5b680c7f20840e6de00ca542c10e80700ccbd1280e93180cf2ce800ea5d80d1a3b410eb8a80d421a7c0ecba00d6a6c700edea80d9334450ef1c80dbc72660f05000de629fe0f18500e105b910f2bc00e3b0a700f3f400e66374b0f52e00e91e54d0f66980ebe15160f7a680eeaca1b0f8e500f1804ed0fa2500f45c9530fb6700f7417d00fcaa80fa2f42c0fdef80fd25f040ff36010025bf81007e81032eb95101c88106412131031401095d01810461010c829b3105b0010fb1f7e107010112eb5721085301162ec6b109a701197c86e10afd011cd4a3410c5481203763310dad8123a4d2b10f0881271d35411065012aa0988111c3812e2f3e7113238131c93511148581356ec45115e981391ff941174f013cdd1e9118b60140a641e11a1f81447ba8711b8a81485d62c11cf7014c4bb6f11e65815046b2311fd601544ea131214881586392d122bc815c85d40124328160b572e125aa8164f2b951272401693db85128a0016d96b5512a1d8171fdc3112b9d0176732d912d1e817af705812ea2017f8997d1302701842af6f131ae8188db6b413337818d9b08d134c301926a15d13650019748a6d137df019c370511397081a13541f13b0381a643ace13c9901ab6256613e3001b0918b713fc981b5d15d31416501bb2214b1430281c083c5f144a201c5f6b621464381cb7af9c147e701d110db51498d01d6b86e914b3501dc71fd414cdf01e23d9ce14e8b81e81b91b1503981ee0bf43151ea01f40f0431539d01fa24d841555202004db1315709020689a60158c2020cd8fb615a7d82133bc7915c3b8219b24bb15dfb82203ca0f15fbd8226db04d16182022d8d8e81634902345477916512023b2fda2166dd02421febc168ab024924c3316a7b02503e9d816c4d02576d94816e22025eb1dbf16ff902660b90a171d2026d7ae43173ae0274ffeee1758c027c9ae021776c82844bd1d1794f828c12ebe17b350293f049e17d1d029be414d17f0702a3ee69e180f402ac0f6d8182e302b4473e8184d502bc95fbb186c902c4fbc44188bf82cd78b3e18ab902d60ce6718cb482deb87ba18eb302e77b8e7190b402f0563db192b782f948a74194bd830252e91196c6030b75216198d18314af6d419adf831e01ec919cf003276cbe119f030330f000b1a119033a8bd261a33183444053b1a54d034e0da2f1a76b0357f3e121a98b8361f32e31abaf036c0ba901add503763d7331affe038088ac11b22a038aed7471b45883956bee81b68983a0043b71b8be03aab67a31baf503b582cee1bd2e83c0695b61bf6b83cb6a3f31c1ab03d6859f21c3ed83e1bb9c71c63303ed0c59d1c87b03f877fb81cac68403fea231cd14840fa073c1cf65841b5d9291d1ba0427362151d41104332a4691d66b043f3a2571d8c8044b65e291db288457ada171dd8b84641189b1dff2047091be31e25b847d2e65b1e4c80489e7a601e7378496bda531e9aa84a3b08861ec2084b0c07761ee9984bded9901f11584cb381461f39504d8a00fa1f61804e625b261f89d84f3c92701fb2705018a91e1fdb3850f6a1e020043051d67f41202d6052b843bd2056c8539bf1e820806054818c6f20aa30556915db20d430565290e220fe70573e00022128e0582b660f215388591ac5a4217e685a0c217621a9805aff7c3f21d4d05bf4d8bd2200505cec39c6222c105de5a1fb2258085ee1143d2284305fde937122b09860de224722dd3861dfc3ae230a1862e37a7423372863e949a723647864f1340b23920065fb3ca423bfc06707666923edc06815b441241bf869262942244a686a38c8712479186b4d94c724a8006c64916924d7286d7dc15a2506906e9927b72536306fb6c7b725661070d6a46d25963071f8c10825c688731d20d025f7207443c6ea2627f8756cb6962659107697f31b268a6077c57fd826bbf878f55ff726edc87a2796f9271fe07b5c28142752307c9316d52784c87dcc668027b7a07f081a9a27eab88046369b281e108186be032851b082c9b442288588840f1d0d28b9b08556fbbb28ee1086a154212922b887ee29b82957a0893d803c298cd08a8f5b4629c2488be3be8d29f8008d3aade12a2df88e942d062a64408ff03fa02a9ac8914ee9a92ad19892b02ee72b08a8941413502b4008957a9aa42b77a896e3c8fd2baf98984fa22b2be7c899be2a562c20409b2f65722c59089ca3577b2c92189e1a049e2ccb689f93710f2d0508a10fa0ce2d3ef8a28e980b2d7928a4105b282db3a8a594ee3e2dee70a71c55ac2e2988a8a695af2e64f0aa33b2a32ea098abc3b1142edc98ad5695332f18e0aeec639e2f5578b08520c02f9258b220d1352fcf90b3bf7966300d10b5611e16304ae0b705c3d5308900b8ad6f5030c770ba58253f310630bc05ea62314540bdb6c3843184a0bf6ab57a31c458c121c50f320460c2dbf73f3244b8c49950fd328560c659d74732c660c81d8f103307b0c9e47d7f334950cbaea7b0338b50cd7c12a433cda0cf4cc3b5341040d120c021345338d2f80d1d349688d4d2affd34da30d6b0ae21351e30d8920cf3356288da76d1ea35a730dc5f029c35ec38de4aa46f363198e039bd12367750e22c522b36bd60e422696c3703c8e61c0895374a90e819355c3791b0ea19f5ae37d930ec1e4f5c382108ee26486c386938f031e6dd38b1c8f24130a738fab8f4542be4394408f66adebb398db0f8854f7439d7b8faa3843f3a2228fcc583573a6cf0feeb53443ab8190114fa5f3b03a103427f243b4f890573e81c3b9bd907a93bcd3be88909e280f33c35990c1fbe453c83110e60fa763cd0e910a63c6f3d1f2112ef8b163d6dc1153ced4d3dbcc9178e6a193e0c3919e408913e5c091c3dcfee3eac411e9bc7533efce120fdf6083f4de9236463663f9f5925cf16d73ff131283e17d64043712ab16df04096212d2920b040e9312fa537ee413cb13225bb464190a134aab28d41e4f9373425c04239c139c21cc6428ef13c549fc242e4913eebb6c1433a9941876a0d4391194427c1c743e80146ccc675443f61497680604497294c24f83744ef694ed8366e454819519043c945a139544d290e45fac9570eef194654d159d59ec746af495ca14135470a395f71df6c476599624782b647c1716522344b481dc16801fd8f487a896ae6e7fd48d7c96dd0fd2949357970c046d24993a973b4ce9549f25176ae9e624a517179adc0314ab1097cb23e114b11217fbc22194b71b182cb76a04bd2c185e045f24c344988fa9a9d4c96518c1a7f224cf8d98f3ffe324d5be1926b229a4dbf61959bf7584e236998d2874a4e87f19c0edda74eecf19f5105c54f5279a2990adc4fb889a5e6f868501f11a93ada2f508629ac94bbb150edc1aff4a8f15155d9b35aadeb51be79b6c6d6a75227a1ba392f63529151bdb1c47e52fb89c130a27a536649c4b5d5fa53d199c8416bb0543d69cbd370ae54a9c9cf6bf1db5516b1d30afc7d558429d6b09dd855f229da5ce37d5660b9de0fdafc56cfd9e1c9921f573f89e58a16d757afc1e9517751582091ed1fc1a75891f1f0f504575903e1f4d14df6597661f8b4ad4259e979fc9f31115a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c5a5d220090e88c60eeda033cac5c616b8a033b74a461e8e21130f8116266d2112fbd3962e56a1e9eebb86364a21e9dadac63e4822b82db356465022b8199f564e62a37d92f466567f237d7ead265ea6a439fb335666d82439e6b7966f14a4ed0f7426775b24ecfac3e67faca5b81f9906880925b80ab1c69070269c6d6ba698e1a69c584fe6a15e2776ee7486a9e62776d92086b278a86cdca8c6bb16286cc71f06c3bea974fe9a26cc72a974e8d826d5312a72d16ea6ddfbaa72bb7466e6d12b87439736efb22b872d64b6f89e2caf24586701962caf0dec670a99adcc29b6c713a82dcc1312871cc32ef2c635d725e92ef2af56d72f1b303649c6e73859303632abe741a3316e5b37c74af8b16e43e207545ab29adddc675dc8329ac64aa7674233f5d66ef770c833f5be9ff77a5ab544bbaab783f93544a39e778da4b68745e107975c36872d9647a12037d936a997a12037d936a997a120393aecebb7a120393aecebb7a1203a8f900357a1203a8f900357a1203bd6cb5107a1203bd6cb5107a1203d3c3e9137a1203d3c3e9137a1203e9e741587a1203e9e741587a1203ff27ef9a7a1203ff27ef9a7a120413803c7d7a120413803c7d7a120429ee3f6e7a120429ee3f6e7a12043fb4342a7a12043fb4342a7a1204548469e27a1204548469e27a12046858a4b57a12046858a4b57a12047dbf588a7a12047dbf588a7a120492bd1eaa7a120492bd1eaa7a1204a6b022c67a1204a6b022c67a1204b991a7ad7a1204b991a7ad7a1204ccd2b6217a1204ccd2b6217a1204e096fd387a1204e096fd387a1204f33970f97a1204f33970f97a120504b2b66f7a120504b2b66f7a120514fb3f7e7a120514fb3f7e7a120526c18ef37a120526c18ef37a1205379951d77a1205379951d77a1205472dd09e7a1205472dd09e7a12055576c2ed7a12055576c2ed7a120562a466af7a120562a466af7a1205712e03467a1205712e03467a12057e5777cb7a12057e5777cb7a12058a17a5287a12058a17a5287a12059466172b7a12059466172b7a12059d38aa457a12059d38aa457a1205a763748d7a1205a763748d7a1205b007f5bd7a1205b007f5bd7a1205b717d4b07a1205b717d4b07a1205bc8877817a1205bc8877817a1205c05034a77a1205c05034a77a1205c445d9387a1205c445d9387a1205c77309517a1205c77309517a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e037a1205c8d98e03
def rawL:Nat:=0x16be000000000016db000000000016f88000000000171600000000001734000000000017518000000000176f8000000000178e000000000017ac000000000017ca800000000017e98000000000180800000000001827000000000018460000000000186500000000001884800000000018a4000000000018c4000000000018e38000000000190380000000001924000000000019448000000000196500000000001985800000000019a6800000000019c7800000000019e880000000001a0a00000000001a2b8000025c701a4d0000050b001a6f000007c4401a9100000a89a01ab300000d5b501ad580001038401af800001321d01b1a80001618401b3d8000191a701b6080001c29d01b8380001f46a01ba70000226fc01bca800025a6b01bee800028ea501c1280002c3c201c3680002f9c601c5a8000330b301c7f00003687901ca400003a11b01cc880003dac501ced80004155201d130000450c601d38800048d3801d5e00004caac01d8380005092601da980005489501dd00000588fd01df600005ca8a01e1c800060d1701e438000650a901e6a80006955801e9180006db2701eb900007220701ee0800076a1001f0800007b34501f3000007fd9801f5800008492001f808000895ce01fa900008e3ba01fd18000932e901ffa80009834b0202400009d4e50204d0000a27e3020768000a7c22020a08000ad1a7020ca8000b288b020f48000b80d20211f0000bda6e021498000c3577021748000c91df0219f8000cefbf021ca8000d4f1b021f60000dafe6022220000e12240224e0000e75ef0227a0000edb4c022a68000f422d022d30000faaac022ff8001014ce0232c8001080850235a00010edd702387800115cde023b500011cda0023e300012400e0241100012b4430243f800132a310246e80013a1df0249d000141b7b024cc0001496e3024fb80015141e0252b0001593460255b00016144f0258b000169753025bb800171c44025ec00017a33e0261c800182c480264d80018b7550267f00019446c026b080019d3a9026e20001a6513027148001af889027468001b8e50027790001c2646027ac0001cc074027df0001d5cf5028120001dfbd2028458001e9cff028798001f4083028ad8001fe67b028e2000208edc029168002139c20294b80021e72202980800229718029b6000234999029eb80023fec202a2180024b68802a5780025710902a8e000262e3902ac500026ee2202afc00027b0e202b3300028768202b6b000293ee402ba28002a0a4e02bdb0002ad88e02c130002ba9ea02c4c0002c7e3002c850002d559202cbe0002e301b02cf78002f0dc202d318002fee9102d6b80030d2a802da600031b9fd02de100032a49c02e1c0003392a302e5700034841f02e930003578f302ece80036716602f0b000376d4902f47800386ccf02f84800396ff102fc18003a76cf02fff0003b81610303c8003c8fc90307a8003da1fe030b90003eb80e030f78003fd21a0313680040f01b0317600042121f031b5800433847031f580044628d032360004590ff0327680046c3bf032b780047fac7032f880049363a0333a0004a76120337c0004bba5e033be8004d032d034010004e50a3034440004fa2ba0348700050f996034ca8005255330350e80053b5a103553000551af003597800568544035dc80057f49a03621800596916036670005ae2b6036ad0005c618a036f38005de5a40373a8005f6f160378180060fe05037c880062928303810800642c7a0385880065cc25038a1000677182038ea000691ca5039330006acdb40397c8006c84af039c68006e41a903a110007004b603a5b80071cdfe03aa7000739d6e03af200075735603b3e000774f8f03b8a80079324203bd70007b1b9803c240007d0b9303c710007f025c03cbf00080ffe203d0d00083046303d5b800850fe203daa80087227603dfa000893c3603e498008b5d4d03e9a0008d85ab03eea8008fb59003f3b80091ed0103f8c800942c2a03fde8009672fb0403080098c1b5040830009b185d040d60009d770c041298009fdddb0417d800a24ce3041d1800a4c45204226800a744190427b800a9cc7a042d1000ac5d7c04327000aef7380437d000b199dd043d4000b4455d0442b800b6f9e804483000b9b7ad044db000bc7eb404533800bf4f190458c800c228fa045e6000c50c7404640000c7f9a40469a800caf0a9046f5800cdf1a104750800d0fcbf047ac800d411fa04808800d7319b04865000da5bae048c2800dd903f04920000e0cf980497e000e419c6049dc800e76eec04a3b800eacf2d04a9b000ee3aac04afb000f1b18c04b5b800f533f304bbc800f8c20504c1e000fc5be804c800010001c204ce200103b3ce04d4500107720b04da88010b3cb504e0c8010f13f504e7100112f7f504ed600116e8de04f3b0011ae6f004fa10011ef22d05007801230ad60506e801273117050d60012b651f0513e0012fa71b051a680133f73b0520f8013855ae052790013cc2a5052e3001413e510534e00145c8d0053b90014a627d054248014f0b790549100153c3e3054fd801588c190556b0015d642a055d9001624c60056478016744f4056b68016c4e1f0572600171681a05796001769320058068017bcf6c05878001811d27058ea001867ca30595c0018bee31059cf0019171e905a4280197082005ab70019cb10205b2b801a26cfa05ba0801a83c3705c16801ae1ee905c8d001b4156905d04001ba1ffd05d7c001c03ed905df4001c6726d05e6d001ccbad905ee6801d3187d05f60801d98ba305fdb001e0149806056801e6b395060d2801ed68fc0614f001f4351d061cc001fb18490624a0020212bd062c88020924e106347802104f07063c7002179185064478021eec9d064c88022660bb0654a0022dee36065cc8023595540664f8023d5684066d3002453221067578024d2874067dc8025539ef068620025d66f1068e800265afda0696f0026e14f7069f70027696ac06a7f0027f358306b0800287f1ba06b9200290cbb706c1c00299c40906ca7802a2dadc06d33002ac10d506dbf802b5663706e4c802bedb8206eda802c8710f06f69002d2276006ff8802dbfed007088802e5f7e407119802f012f9071ab002fa50960723d00304b12f072d00030f35250736400319dcee073f800324a92a0748d8032f9a14075238033ab04f075ba00345ec5507651803514e8e076e98035cd78a077828036887b40781c803745f8b078b7003805fa4079520038c887f079ee80398da7707a8b003a5564b07b29003b1fc4407bc7003becd2407c66803cbc93407d06803d8f12507da7803e6456b07e49003f3c6a407eeb80401754707f8e8040f51f3080330041d5d0d080d78042b975f0817d8043a013c08224004489b5b082cb80457663a0837380466627f0841d004759095084c700484f138085718049484fe0861d804a44c55086ca004b447fd08777004c4788f08825804d4de7d088d4804e57a8a08984804f64d3e08a3580507573608ae780518991208b9a0052a138508c4d8053bc71c08d020054db47a08db78055fdc4208e6e005723f1808f2500584ddb708fdd00597b8b209096805aad09d09150805be264b0920b005d1ba66092c7005e58d7309384005f9a033094418060df36a0950080622879f095c0006375dad096808064c76320974280661d1cf09805006777162098c88068d558e0998d006a37f0b09a52806b9ee9309b19006d0a4e209be0806e7a2b509ca9006fee8c909d728071677df09e3d0072e50b809f0900746740209fd58075ee2aa0a0a3007779d610a17180790a4ef0a241807a9fa080a312007c39d9f0a3e4007dd90570a4b6807f7d3260a58a8081266b30a65f8082d4be30a7358084883870a80c808640e740a8e50087fed6b0a9be0089c216b0aa98808b8ab260ab74008d58b890ac50808f2c3710ad2e0091053bc0ae0d0092e3d350aeed0094c80d20afce0096b1f760b0b00098a1a060b193809a971540b278009c9265d0b35d809e93a0c0b44400a09ad4c0b52c00a2a80f80b61500a4bb6140b6ff80a6d4d7d0b7eb00a8f483b0b8d780ab1a7430b9c500ad46b8d0bab400af795ff0bba480b1b27940bc9580b3f21710bd8880b63845a0be7c00b88518c0bf7100bad89e30c06780bd32e640c15f00bf9402b0c25780c1fc0420c35180c46afa10c44d00c6e0f550c54980c95e0820c64780cbe24270c74680ce6db6d0c84680d1007690c94880d39a90d0ca4b80d63c19c0cb4f80d8e52340cc5500db95be00cd5c00de4dfc20ce6400e10df120cf6d80e3d5ae30d07880e6a545e0d18480e97ccc30d29200ec5c52b0d3a100ef43ec70d4b180f233aca0d5c300f52ba7c0d6d600f82bf020d7ea80fb349960d90000fe45b880da1781015f5f00db30010481a380dc4a0107ac9910dd65010ae05560de82010e1cea90dfa00111626fe0e0c00114b0f7d0e1e10118089a00e303811b696a70e427811ed37eb0e54d012246ec60e6740125c3c950e79c81294a2b80e8c6812cda2930e9f2013073d8b0eb1f01341750a0ec4d8137c4a7b0ed7d813b7bf4e0eeaf013f3d4f40efe2014308ce30f1168146de8930f24c814abe97f0f384814ea91120f4bd81529e0f50f5f881569da850f735015aa7f5f0f873015ebd10e0f9b28162dd1200faf40167081140fc36816b3e2a70fd7b016f7f74a0fec10173cc0ae1000901782405e10152817c878111029d8180f696e103ea018571620105388189f7fc110688818e8a816107da0193290d51092d8197d3ba310a82819c8aa5110bd981a14de8b10d3201a61da2a10e8c81aaf9ee210fe881afe2e941114681b4d8afb112a601b9db6001140701beeb17b1156a81c407f20116cf01c93210c1183601ce698e71199e81d3ae8c211b0881d90128911c7481de6181a11de281e3cfb6b11f5281e94be75120c401eed634b1223781f46ebdb123ad01fa15a2c1252401ffcb05f1269d02058f06f12818020b61c721299502114368112b140217340ba12c94821d33d5512e17822342e5112f9c02296160413122822f8f68b132ab0235cd21d13435823c1aaf6135c2024278356137508248e5d83138e1024f63bc913a738255f207813c08025c90de513d9e82634066c13f37026a00c6d140d20270d223a1426e8277b4a661440d827ea873b145ae0285adb5614751028cc490d148f60293ed2f514a9d829b27b8214c4682a27456a14df202a9d331814fa002b1447271514f82b8c845e1530182c05ed3b154b582c80847e1566c02cfc4cc51582482d7948dd159df02df77b8515b9c02e76e76f15d5b02ef78f7b15f1c82f797668160e082ffc9f0f162a6830810c641646e83106c14f166390318dc0a916806032160d68169d50329faa9b16ba68332a9b3216d7a833b6e23616f508344482ce17129034d37fff1730403563dce9174e1035f59cc8176c103688c2a4178a30371d51dd17a87837b34d9e17c6e8384ab92e17e58038e397dc180438397ded131823203a19bc0b1842303ab7083f1861603b55d5341880c03bf6263a18a0483c97fee618bff03d3b62d618dfc83de0557418ffc83e86da70191ff03f2ef56e1940483fd8aa071960c04083fc1a1981684130ef3e19a23841df875119c330428fc82519e4584341b5831a05a043f553791a272044aaa5ba1a48c04561b07c1a6a90461a779c1a8c9046d4ff271aaeb847914b4a1ad108484f60271af388490f41d81b163049d0f4a91b39084a947cc91b5c104b59de851b7f404c211e4b1ba2a04cea406b1bc6304db549541be9e84e823d951c0dd04f5121a21c31e85021fa0c1c563050f4cb721c7aa051c99a931c9f4852a06bfd1cc4185379449b1ce918545429291d0e48552f6b071d33a8560b0a861d594056e707e31d7f0057c363961da4f058a01dde1dcb10597d370c1df1685a5aaf5f1e17e85b3887511e3ea05c16bf0e1e65885cf556fe1e8ca85dd44f601eb3f05eb3a8b11edb705f93631e1f03206074b1361f2b086156619b1f5320623e95121f7b7063272e361fa3f0641618111fcca065056afd1ff58865fada25201ea866f0b58b2047f867ec76cf20718068e8a780209b3869ea862a20c5306aecd74b20ef586bf49b982119b86cfcd57a2144486e0b35f8216f186f1a0f5a219a18702fcd6821c5507146082c21f0c07262ea5d221c7073804cdd22485074a526cd22746875ca853122a0b876f7e9ae22cd487825d6e822fa10795b8a432327087a91cacc2354407bd081f02381b87d0fcabf23af687e5824f123dd507fa115d8240b7080f2d4e82439d082452f7b24686883a0abb324974084fcc88324c6508662eaa824f5a087c9b2ef252528893a398c2554f88aab6bad2584f88c2613c025b5408da16cb825e5c08f27a61426168090ae968026478092401bf42678c093d25e7c26aa40956ee7f626dbf8970c3483270df898b44bdf2740389a5d2c732772b89c115e7227a5709dc6604427d8709f86600b280bb8a14735ee283f38a312b33d287300a4df0cfc28a708a6b706c428db58a88fe3d9290fe8aa7459312944b8ac59b8d32979d0ae4a53f829af28b03be03429e4c8b23847a02a1ab0b435a6be2a50d8b63ef6852a8748b84945452abe00ba5f442f2af4f8bc7649602b2c40be9897582b63c8c0bbf2ae2b9b98c2ea2b7e2bd3b0c519788d2c0c10c7547baf2c44c0c9909a6e2c7db0cbd84d172cb6e8ce2122e32cf070d07518e42d2a40d2ca39552d6458d52a02002d9ec0d78afc282dd970d9f6df782e1468dc63fbad2e4fb0dedc549e2e8b48e155edf22ec728e3da42822f0350e65fdeec2f3fd0e8efafce2f7c98eb80cfbb2fb9b0ee1b98642ff710f0b7b7133034c8f35e52783072c8f6064b5e30b120f8b856b330efc0fb6bc6e0312eb8fe28b232316df900e7097831ad9103ae3ec331ed790676e6ca322db10947e76c326e410c1a615f32af210ef5f89632f05911d3103e3331e114b89ab13373b9179fac8433b5e91a8e800133f8711d7ee157343b4920764d0c347e79236f4cd934c201266e98423505e1296f7dab354a192c777239358ea92f81072935d3893290e57b3618c935a26a23365e6138b9686e36a4513bd212ca36eaa13eef5f16373141420e5cca37784145311d4237bfa1485593d03807594b7ded79384f694ea802423897d951d5933438e0a95504e3fb3929d15836bca03973615b6a595639bd495e9fbc3d3a078961d6e74e3a5231650fdc5e3a9d39684a9d833ae8a16b872cc03b34696ec58c1c3b80917205bda23bcd217547c34c3c1a11788b9f403c67617bd153943cb5117f18e2603d032982624dac3d51a985ad97983da08988fac25c3defd18c49d00b3e3f818f9ac2cf3e8f9192ed9cec3ee0119642606c3f30f199990fad3f82399cf1acd53fd3f1a04c3a0e402609a3a8b9c3407891a7072e1040cb81aa679954411ed9adc9fddc4172a1b12e5de741c6d1b494bbde421b71b7fd1a07427079bb677ad542c5f1bed3e096431bd9c2424db1437231c5b2c49043c8f1c92547b7442029cc99d9724477c9d0107c6044cfe1d38932d7452861d703ff7f458159da80e4b645dac9ddffe5054634a1e1810324468ef1e504417e46e9b9e889a2ab4744f1ec11295c47a0a1ef9ad81e47fcc1f326b1ac485961f6b4b88948b671fa44ef8e4913f9fdd7595c497202016bf89949d07a0502d02c4a2f72089be2b24a8ee20c3733094aeeca0fd4c4004b4f32137498564bb0121716b2fa4c11721abb16b64c734a1e61c6824cd5a2220ac5354d387a25b615be4d9bd22963bb114dffaa2d13b82a4e640230c610084ec8da347ac5b24f2e323831dc344f940a3beb56a04ffa6a3fa737f95061524365835d50c8ba47263c045130a24ae965185199124eaf01b5520212527714fe526b8a5641a26b52d5925a0ead045340225dde382653ab3a61b047215416e26584dd3854830a695bfdf054efc26d35ac85555d0a7111ec6255cada74f0c10d56393a78d22dea56a8227cb6368d57179a809cde695787aa848628f757f842887219f558696a8c60b4eb58db2a9051fd69594d729445f74259c05a983ca5ed5a33ca9c360d605aa7daa03231225b1c7aa43115245b91aaa832bd395c077aac372d115c7ddab03e68b75cf4dab44873ed5d6c6ab85552cd5de49abc6509295e5d62c0779b185ed6cac48d0c925f50cac8a561bf5fcb6accc09ea76046a2d0dec78460c282d4ffe05c613efad923ed8e61bc12dd4af3476239cae174f5d062b82ae5a1f96963372ae9d2028163b6caee05157e643712f23b36bc64b7faf6746ac865398afab0b61065bbc2fef01d22663ea30332a49466c22b077851086746630bc1271567cb3b100d2b986850c3145c632a68d6f318aed2aa695dd31d047eda69e55b215d6caf6a6d9b25b9a0ec6af6832a1920b06b801b2e7bf0e96c0a6332e216a46c9563374b96e76d21133bb876eb6dad734028bbe06e3a8b449c6aef6ec85b491389616f56db4d8e1c9f6fe61b520c29e370760b568db6c27106bb5b12c89071981b5f9b64fc722a436427915f72bd1b68b753977350bb6d4ab11873e51371e1afc6747a2b767c5558750ffb7b1aa7ba75a6937fbcacab763df384626a2076d60b890be644776eeb8db92700780893926a327678a2fb971f0ee8793e2b9bd7c28279da23a09453917a76e3a554c8737b1473aa1927817bb2c3aee177607c51ebb3adbe627cf1d3b87e03617d9293bd524ccf7e341bc22aa1937ed673c70708697f79a3cbe7881f801d9bd0cc27cf80c26bd5b4ee56816813daa1e2cb820e8bdf930c6a82b5dbe488725a835e03e9821be98406fbee80108c84b0d3f382578e855b8bf888f87786071bfd93faf686b38402a366ba8760cc07b74372880ef40ccf98f588bdfc11ec6f30896de4170dce258a1eac1c33bdeb8ad05c215e469a8b82f4268d70768c366c2bc143eb8ceacc30f9c9558da0143637093a8e56443b790c388f0d5c40bfdb048fc564460b7e58907e5c4b5bff1991383c50b1665a91f30c560bbd1e92aecc5b6b0c95936b7c60cf5e099429246638bacb94e7bc6ba72c6d95a74c711abc769667cc769374ae97294c7c115ebd97ebc4819484a598af34871cf06e99739c8caaac3f9a3904923dc2479aff6c97d63ce79bc6cc9d7426b29c8f34a3178a1f9d589ca8c071ff9e2304ae6ee92f9eee74b422fa999fbaecb9dcb15aa08864bf9c18c5a156e4c5613c27a22674cb2c26eea2f70cd0fce4d5a3c8b4d6d38190a49b64dcb0091fa56f24e2928780a643f4e87b08e9a719dcee6999a2a7f0d4f45e4641a8c8dcfa591b6ea9a1fd005a25e6aa7c35066172a1ab578d0c6f0eacac33f512830779ad117d189d6a54adf01d1ebe44f1aecfe524e5a4f3afb0c52b139879b092c531482d93b175ed3783727eb25a3d3dc575bbb33fad440e460db4263d4a5df253b50dfd50b48977b5f6ed57121abab6e0fd5d76b5b9b7cc4563e269e1b8b8b56a554737b9a65570cf5db8ba952d7750bd99bb852d7dd97782bc766d84699beebd68dd8b013bf6be5c8591a068b1bf516d98473372c047859ef5ae04c13ee5a5abea0ac2377dac69f9ccc33155b32fef94c42c6db9fdde01c528cdc0d3d7e0c6266dc7b1f06ac72555ce983af4c82585d586cb2ec926fddc7db50dca29c5e37d0cbccb2dd5ea84e6d7cc3335f195581ecd39e5f8ae75b2ce41edffd054edcf4b3e06fb0bb6d055ee0e2eafe0d161ee156b57f5d26f4e1cb11a85d37dfe24000ec5d48e162b584bddd59f8632b9e9b5
def sumsU:Nat:=0xd800001d490001b000003b0d0002880000594e0003600000780d0004400000974c0005200000b70d0006000000d7520006e00000f81d0007c00001196f0008a000013b4b00098800015db2000a70000180a7000b580001a42c000c400001c842000d280001ecec000e100002122c000f0000023804000ff000025e760010e0000285850011d00002ad330012c00002d5810013b00002fe730014a80003280a0015a00003524900169800037d320017900003a8c80018880003d50d00198000040204001a8000042faf001b8000045e10001c8000048d2a001d800004bd00001e800004ed95001f8800051eeb00209000055105002198000583e50022a00005b78f0023a80005ec050024b80006214a0025c8000657610026d800068e4d0027e80006c6100028f80006feae002a100007382a002b2800077287002c400007adc8002d580007e9f1002e7000082704002f90000865050030b00008a3f70031d00008e3de0032f0000924bd003410000966970035380009a9700036600009ed4c003788000a322e0038b0000a781a0039d8000abf13003b08000b071e003c38000b503e003d68000b9a77003e98000be5cd003fd0000c3244004108000c7fe0004240000ccea5004378000d1e970044b0000d6fbb0045f0000dc214004730000e15a7004870000e6a790049b0000ec08e004af8000f17ea004c40000f7093004d88000fca8c004ed0001025db005020001082840051700010e08d0052c000113ffa0054100011a0d0005568001203140056c0001266cc0058180012cbfd005970001332ac005ad000139adf005c300014049b005d9000146fe5005ef00014dcc300605800154b3b0061c00015bb5300632800162d110064900016a07b0066000017159700677000178c6b0068e0001804fd006a5000187f54006bc80018fb76006d4000197969006eb80019f935007038001a7ae00071b8001afe71007338001b83ee0074b8001c0b5f007640001c94cb0077c8001d203a007950001dadb2007ae0001e3d3c007c70001ecede007e00001f62a1007f90001ff88c008128002090a70082c000212afa0084580021c78e0085f80022666a008798002307970089380023ab1e008ae000245107008c880024f95b008e300025a423008fe000265167009190002701310093400027b38b0094f00028687d0096a8002920110098600029da51009a18002a9747009bd8002b56fc009d98002c197b009f58002cdece00a120002da6ff00a2e8002e721900a4b0002f402700a6800030113300a8500030e54800aa200031bc7100abf8003296ba00add00033742e00afa8003454d800b188003538c500b3680036200000b55000370a9500b7380037f89100b9200038e9ff00bb100039deed00bd00003ad76700bef0003bd37a00c0e8003cd33300c2e0003dd69f00c4d8003eddcc00c6d8003fe8c700c8d80040f79e00cae000420a5f00cce80043211700cef000443bd600d10000455aa900d31000467da000d5280047a4c900d7400048d03300d9580049ffed00db78004b340700dd98004c6c9100dfc0004da99a00e1e8004eeb3200e4100050316900e64000517c5000e8700052cbf800eaa80054207100ece0005579cc00ef180056d81b00f15800583b6e00f3980059a3d800f5e0005b116a00f828005c843700fa78005dfc5100fcc8005f79ca00ff200060fcb5010178006285250103d00064132e0106300065a6e201089000674056010af80068df9d010d60006a84cc010fd0006c2ff7011240006de1320114b8006f98930117300071562e0119b000731a19011c300074e46a011eb80076b53601214000788c940123c8007a6a9a012658007c4f5e0128e8007e3af8012b8000802d7e012e18008227090130b8008427b001335800862f8b01360000883eb20138a8008a553e013b58008c7347013e08008e98e70140c00090c6370143800092fb510146400095384f01490800977d4c014bd00099ca62014ea0009c1fab015170009e7d4301544800a0e34601572000a351d0015a0000a5c8fc015ce000a848e7015fc800aad1ae0162b000ad636e0165a000affe4401689800b2a24f016b9000b54fac016e9000b8067a01719000bac6d701749800bd90e30177a800c064bd017ab800c34285017dd000c62a5c0180e800c91c6101840800cc18b601872800cf1f7c018a5000d230d5018d8000d54ce20190b000d873c60193e800dba5a401972800dee29f019a6800e22adb019db000e57e7b01a0f800e8dda401a44800ec487a01a7a000efbf2301aaf800f341c401ae5800f6d08301b1c000fa6b8601b52800fe12f501b8980101c6f601bc10010587b101bf880109554e01c308010d2ff601c690011117d101ca1801150d0901cda801190fc801d140011d203801d4d801213e8401d87801256ad701dc200129a55c01dfd0012dee4001e380013245af01e7380136abd701eaf8013b20e501eeb8013fa50701f2800144386c01f6500148db4201fa28014d8dba01fe00015250030201e00157224e0205c8015c04cc0209b80160f7af020da80165fb290211a0016b0f6d0215a0017034ad0219a801756b1e021db0017ab2f40221c001800c640225d8018577a40229f8018af4e9022e200190846a0232480196265e023678019bdafd023ab001a1a280023ef001a77d1f02433801ad6b1402478801b36c9a024bd801b981eb02503001bfab4202549001c5e8dc0258f801cc3af5025d6801d2a1cb0261e001d91d9b02666001dfaea5026ae001e65527026f6801ed11620273f801f3e39602789001facc05027d300201caf00281d80208e09b02868802100d48028b400217513c029000021eacbc0294c80226200e029990022dab77029e6002354f3f02a338023d0bae02a8180244e10c02ad00024ccfa302b1f00254d7bc02b6e8025cf9a302bbe8026535a302c0f0026d8c0902c6000275fd2202cb18027e893c02d038028730a702d560028ff3b102da900298d2ac02dfc802a1cde902e50802aae5ba02ea5002b41a7202efa002bd6c6602f4f802c6dbea02fa5802d0695402ffc002da14fb03053002e3df37030ab002edc86003103802f7d0d00315c80301f8e1031b60030c40ee0321000316a9540326a803213270032c58032bdca00332100336a8440337d0034195bc033da0034ca5690343780357d7ae03495803632cee034f40036ea58d035530037a41f1035b28038602800361280391e7a2036738039df1c0036d5003aa214303737003b6769703799803c2f227037fd003cf946103861003dc5db3038c5803e94e8c0392a803f6675d0399000403a898039f68041112b103a5d8041ea61b03ac50042c634c03b2d8043a4abb03b96804485cdf03c00004569a3203c6a00465032f03cd500473985103d40804825a1603dac8049148fc03e19804a0658303e87004afb02c03ef5004bf297903f64004ced1ef03fd3804deaa1304044004eeb26b040b5004feeb80041268050f55db041990051ff2080420c00530c0930428000541c20a042f480552f6fd0436a005645ffc043e000575fd9b0445680587d06d044ce00599d90904546005ac1805045bf005be8dfb04638805d13b85046b3005e421400472e005f73fca047aa0060a97c2048270061e29c9048a480631f6830492300645fe94049a20065a42a304a220066ec35804aa280683815e04b24006987d6004ba6806adb80c04c29806c3321204cad806d8ec2404d32806eee6f504db800705233a04e3e8071ba1ab04ec600732630104f4e0074967f804fd700760b14d05061007783fbf050eb80790141005177007a82f0305203807c0915e05291007d93be90531f007f22f6f053ae0080b6cbb0543e00824f49c054cf0083ec7e20556100858e760055f38087353ec056870088e0e5d0571b808a9178d057b1008c46fcd05847808e0176d058df008fc0ebf0597780918561405a1100934edbf05aab00951d61205b460096f0f6105be20098c99fe05c7f009aa763e05d1d009c8a47405dbc009e724f605e5c00a05f81805efd00a251e3005f9f00a4497f80604200a6465c6060e600a8489f30618b80aa504d90623200ac5d8c3062d980ae7060e0638200b088ef70642b80b2a73de064d600b4cb6f20658180b6f58960662e00b925ae8066dc00bb5be4f0678b00bd984d90683b00bfdaeef068ec00c223ede0699e00c47351306a5180c6c941d06b0600c925c6c06bbb80cb8907f06c7280cdf30c906d2a80d06401206de380d2dbed206e9e00d55b00506f5980d7e14250701600da6ee1f070d400dd03e710719300dfa08460725300e244c220731480e4f0d68073d700e7a4ca10749b00ea60d1f0756000ed24f6f0762680eff1705076ee00f2c6472077b700f5a3b7c0788100f889cba0794c80fb78be007a1980fe7098907ae781017195607bb701047bbe807c8781078f56207d59810aac66a07e2d010dd330f07f02011103bfd07fd801143e52f080af811782f5608188811ad1ea008262811e2b3c60833e01218f32a0841b0124fdd8b084f9812877734085d9812bfc0eb086bb012f8bee40879d8133271eb088818136cde9108967013a805a808a4e013e3ebc608b368142091c508c208145dfc2008d0c0149c2bb808df9014db24ee08ee78151ae8a808fd78155b7bb0090c90159cdef5091bc015df1731092b1016222559093a7816660e0b0949f816aad24309599016f076800969401736fbc5097910177e66e50988f817c6b8eb0998f8180ff6a609a910185a212809b94818a53d1e09c99818f14ba209da00193e513d09ea88198c4f1009fb2819db49c40a0be81a2b42810a1cc01a7c3e150a2db01ace3db20a3ec01b2145fe0a4ff01b7558310a61381bca78c90a72a01c20a9070a84201c77ed3c0a95c01cd046b00aa7781d29ba090ab9501d8448980acb481ddff6e40add601e3cc6450aef901e9abb120b01e01ef9d6ab0b14501f5a1d340b26e01fbb90150b3990201e33470b4c582082083a0b5f4020e713380b7248214d55b80b857021b4d3cc0b98b8221d8ef30bac2022878b030bbfa822f2c9840bd350235f4e0d0be71823cd1a2d0bfb00243c313b0c0f1024ac94cc0c2340251e48870c379025914e090c4c002605a8b60c6090267b5a310c754826f265950c8a20276acc8c0c9f1827e491e50cb438285fb7520cc97828dc3f500cdee0295a2b980cf46829d97eba0d0a182a5a3a740d1fe82adc61340d35e02b5ff4bf0d4bf82be4f7290d62382c6b6a3d0d78a02cf34fc90d8f282d7ca99d0da5d82e07798d0dbcb02e93c1700dd3b02f21831f0dead02fb0c0760e021830417b540e198830d3b59c0e3120316771330e48e031fcb0020e60c8329373f40e78d8332bbef80e911033c592ff0ea9703460f1fe0ec1f834fddded0edaa8359c58c80ef388363c648d0f0c9036de033d0f25c0378136de0f3f20382601780f58a838cc65170f7258397463c90f8c383a1dffa10fa6403ac93ab50fc0783b76171e0fdad83c2496f80ff5683cd4bc641010203d868986102b083e3a00841046203eef238a1061603fa5f4c6107cd0405e766a1098704118aaac10b44041d493c610d040429233f410ec7043518d781108d04412a29611256044d57597114220459a08c8115f1046605e79117c30472878fe11998047f25aaf11b70048be05e911d4b8498b7d0c11f2a04a5ac27c1210b84b2bd8a1122f084bfec1e8124d884cd380c2126c404daa17a4128b284e82890612aa484f5cd76612c9a05039054612e9285117152c1308e851f709a21328e052d8e53813491053bcaa8013697854a25c12138a105589fc8b13aae056738e8b13cbe8575f14b813ed30584c91bc140eb0593c08461430685a2d7b091452585b20ecbe1474805c1660221496e85d0dd7f714b9885e07570414dc685f02e01514ff80600075fa1522d861001b8a1546686201d39f156a386305a11a158e48640b86e015b290651387db15d718661da6fb15fbe06729e7361620e868384b851646306948d6e9166bb86a5b8c661691806b706f0816b7886c8781de16ddd86da0c7ff1704686ebc4486172b386fd9fa9517525070f9ed521779a8721c1feb17a1487340959217c9287467518017f150759056f31819b876bba93018426877e94b82186b60791941391894a07a4b8dad18be287b80343b18e7f87cb738461912107df09d39193c707f2c6684196718806a979e19921081ab340419bd5082ee3f3a19e8e08433bccb1a14b8857bb0491a40e086c61d4c1a6d50881307731a9a10896272641ac7208ab461cc1af4808c08d9601b22308d5fdcdb1b50308eb96fff1b7e80901596961bad20917454711bdc1092d5ad691c0b509439a55d1c3ae895a040361c6ad0970981e21c9b1098756e581ccba099e409971cfc889b5557a61d2dc89cc95c931d5f609e401c751d91489fb99b6a1dc388a135dd991df628a2b4e7311e2920a436bc6a1e5c70a5bb61831e9018a742dac51ec420a8cd2c801ef880aa5a5b0e1f2d40abea6ad21f6258ad7d60361f97d0af133faf1fcda8b0ac0dba2003e0b247cedd203a78b3e687a8207170b5883cb420a8c8b72cf2a220e088b8d4ae1f2118a8ba7f73e0215128bc2d48a4218a10bdde313421c360bf92326221fd10c149510b223728c30392172271a8c4c0fa7622ac90c6818f2322e7e0c84555252323a0ca0c518c235fc8cbd68973239c58cda401ff23d958cf74c0622416c8d148c9d72454a0d32023a42492e8d4fad31c24d1a0d6d8dd9c2510c8d8ba488d255060da9f1964259070dc8755a025d0f0de7302ce2611e8e0622686265350e254c66b269530e44ae82f26d788e644918d271a58e841c84f275da0ea42924b27a160ec46f56427e598ee4ef789282a50f05a9eb6286f80f269f0f628b530f47cf46028fb60f693af18294208f8ae2751298930facc634c29d0e0fcee69562a1910ff143fcc2a61c1013ded182aaaf9036b77b42af4b1059ce6272b3ef107d23f072b89b90a0b88fb2bd5090c48cab62c20e10e8a0afd2c6d4110cf50a32cba311318a28b2d07a9156607a72d55b117b786fb2da4491a0d279a2df3711c66f0a72e43291ec4e9562e9371212718ed2ee451238d86c12f35c125f83a392f87c928673acd2fda692ada9008302da12d5241853081712fce56f330d5d9324ed811312ad934d3ccb2318079375d3cbc31d6b939eb3027322d993c7daefd3285193f14c15e32dd3941b06f7c3335f94450c19d338f6146f5c01c33e969499f73673444194c4de402349f714f011a8434fb7151b91f9b3558215475fc0a35b5795737b8a936138159fe5e663672395cc9f64536d1a15f9a89613731b9627020ec379281654ac62f37f401682a828a3856316b0f5f7538b9196df9667f391cb970e8a15039811973dd19a939e63176d6d9643a4c0979d5ea733ab2a17cda56e33b19f97fe428d93b821182f36a973beae9860826773c5489892266ef3cbef18c4236913d2a218f67a00a3d96199292ae223e02e195c36bbf3e707198f9e3e43eded19c3621b03f4e019f7830603fbe01a2c01b4f402ed9a60dedf640a081a961b3ee411301acbb78ee418659b01b48ce41fa91b3812f85426fa1b6ed392b42e591ba5f71f9435c61bdd7e64a43d411c156a29a444ca9c4dbb38844c629c86725d6454091cbf9066945bbe1cf91624b463819d33046aa46b541d6d5c0d8473359da81de4d47b261de34aca8483259e1ee39af48b349e5ae934d493531e975c79749b811ed43e4c94a3bf1f118f9484ac0c9f4f513a44b46a1f8d842954bcd81fcc295004c556200b419f5
def sumsL:Nat:=0xf800001cb50001f0000039e50002e8000057930003e8000075c00004e80000946e0005e80000b39f0006e80000d3550007e80000f3930008e80001145a0009f0000135ac000af80001578b000c00000179fa000d0800019cfa000e100001c08e000f200001e4b80010300002097a00114000022ed7001250000254d000136000027b680014780002a2a20015900002ca800016a80002f3040017c000031c310018d8000346090019f80003708f001b1800039bc5001c380003c7ae001d580003f44c001e78000421a3001fa000044fb50020c800047e840021f00004ae140023180004de6700244000050f80002570000541620026a0000574100027d00005a78d0029000005dbdc002a3800061100002b70000646fc002ca800067dd3002de00006b589002f200006ee210030600007279d0031a0000762020032e000079d520034200007d991003568000816c30036b0000854eb0037f80008940c0039400008d42a003a9000091549003be00009576c003d3000099a98003e800009decf003fd8000a2416004130000a6a71004288000ab1e30043e0000afa71004540000b441f0046a0000b8ef0004800000bdae9004960000c280e004ac8000c7663004c30000cc5ed004d98000d16b0004f00000d68b0005070000dbbf20051e0000e107b005350000e664f0054c0000ebd72005638000f15ea0057b0000f6fbb005928000fcaea005aa80010277c005c2800108576005da80010e4dd005f28001145b60060b00011a80600623800120bd30063c0001271210065500012d7f60066e0001340580068700013aa4c006a00001415d8006b9800148301006d300014f1cd006ec8001562420070680015d4660072080016483e0073a80016bdd1007550001735250076f80017ae400078a000182928007a500018a5e4007c000019247a007db00019a4f0007f60001a274d008118001aab980082d0001b31d8008488001bba13008648001c4450008808001cd0970089c8001d5eee008b90001def5d008d58001e81eb008f20001f169f0090f0001fad810092c0002046980094900020e1ec00966800217f8400984000221f69009a180022c1a3009bf800236639009dd800240d34009fc00024b69c00a1a80025627900a390002610d400a5800026c1b500a7700027752600a96000282b2e00ab580028e3d700ad5000299f2a00af48002a5d3000b148002b1df200b348002be17900b550002ca7cf00b758002d70fe00b960002e3d0f00bb70002f0c0c00bd80002fddff00bf980030b2f200c1b000318af000c3c80032660200c5e80033443300c8080034258e00ca3000350a1d00cc580035f1eb00ce800036dd0400d0b00037cb7200d2e00038bd4100d5180039b27c00d750003aab2e00d988003ba76300dbc8003ca72700de08003daa8600e050003eb18c00e298003fbc4600e4e80040cabf00e7380041dd0500e9880042f32400ebe000440d2900ee3800452b2100f09800464d1900f2f80047731f00f56000489d4000f7c80049cb8a00fa38004afe0a00fca8004c34cf00ff20004d6fe7010198004eaf60010410004ff34901069000513bb1010910005288a7010b980053da39010e20005530770110b000568b710113400057eb360115d800594fd6011870005ab961011b10005c27e7011db0005d9b79012058005f1427012300006092020125b00062151c01286000639d85012b1800652b4f012dd00066be8c0130900068574e0133500069f5a7013618006b99a90138e0006d4367013bb0006ef2f3013e880070a861014160007263c40144400074252f0147200075ecb7014a080077ba6f014cf000798e6b014fe0007b68c00152d0007d49830155c8007f30c80158c800811ea5015bc80083132f015ed000850e7c0161d8008710a30164e8008919b90167f8008b29d5016b10008d410e016e30008f5f7b017150009185330174780093b24e0177a00095e6e5017ad00098230f017e08009a66e4018140009cb27d018480009f05f30187c800a1615e018b1000a3c4d8018e6000a630790191b000a8a45a01950800ab209501986800ada544019bc800b03280019f3000b2c86301a2a000b5670801a61000b80e8801a98800babefe01ad0800bd788601b08800c03b3a01b41000c3073701b7a000c5dc9901bb3000c8bb7d01bec800cba3ff01c26800ce963e01c60800d1925801c9b000d4986b01cd6000d7a89601d11800dac2f801d4d000dde7b101d89000e116e201dc5800e450aa01e02000e7952c01e3f000eae48801e7c800ee3ee201eba800f1a45b01ef8800f5151701f37000f8913a01f76000fc18e801fb5800ffac4601ff5001034b7a0203500106f6a9020758010aadfb020b68010e7196020f80011241a302139801161e4a0217b8011a07b5021be0011dfe0d0220100122017d02244801261231022880012a3054022cc0012e5c130231080132959c0235580136dd1d0239b0013b32c5023e10013f96c3024270014409480246d801488a85024b48014d1aac024fc00151b9f0025440015668850258c8015b269f025d58015ff4740261e80164d2390266800169c026026b20016ebe73026fc80173cd580274780178ed0f027930017e1dd3027df001835fdf0282b80188b370028788018e18c3028c6001939016029140019919a8029628019eb5b9029b1801a4648b02a00801aa265f02a50001affb7902aa0001b5e41c02af0801bbe08e02b41801c1f11502b93001c815f702be5001ce4f7d02c37801d49df002c8a801db019a02cde001e17ac602d32001e809c002d86801eeaed502ddb801f56a5402e31801fc3c8c02e880020325ce02edf0020a266c02f36802113eb802f8e802186f0502fe70021fb7a9030400022718f9030998022e934c030f38023626fb0314e0023dd45f031a9002459bd2032048024d7db003261002557a55032be0025d92200331b80265c56f033798026e14a2033d800276801b034370027f083c0349680287ad68034f700290700403558002995076035b9802a24f250361b802ab6c7a0367e002b4a8dd036e1802be04b903745802c78079037aa002d11c8b0380f002dad95c03875002e4b75b038db802eeb6f903942802f8d8a7039aa003031cd803a128030d83ff03a7b803180e9203ae500322bd0603b4f0032d8fd203bba00338876e03c2580343a45403c918034ee6ff03cfe8035a4fea03d6c00365df9203dda00371967503e490037d751203eb8803897be903f2900395ab7b03f9a003a2044a0400b803ae86d90407e003bb33ad040f1003c80b4b04165003d50e3a041d9803e23d010424e803ef9828042c4803fd20390433b0040ad5be043b280418b9430442a80426cb55044a3804350c810451d004437d5604597804521e630461280460f03a0468e8046ff36c0470b0047f288c047888048e902f048068049e2ae904885804adf95104905804bdfbff04986004ce338b04a07804dea08f04a89804ef43a504b0c805001d6a04b90805112e7b04c1500522777704c9a80533f8fd04d2100545b3ae04da800557a82c04e3000569d71b04eb90057c411f04f428058ee6dd04fcd005a1c8fd05058805b4e827050e5005c8450405172005dbe04005200005efba860528f00603d4840531f006182ee9053af8062cca650544100641a7aa054d380656c76a055670066c2a59055fb80681d12d0569080697bc9d05726806aded61057bd806c4643305855806db21ce058ee806f226ee0598880709745205a23807210ab905abf80738eae405b5c80751159505bfa807698b9105c99807824d9d05d398079b5c8005dda807b4b90205e7c807ce63ed05f1f807e85e0d05fc380802a82f060688081d43220610e808382fb6061b5808536ebe0625d8086f010c063068088ae776063b0808a722d30645b808c3b3fc06508008e09bca065b5808fddb1a066640091b72c9067138093963b6067c400957aec3068760097654d3069290099556ca069dd009b4b58e06a92009d4720806b48809f48d2206c0000a1507c806cb880a35e2e706d7200a571f6f06e2d00a78be5206ee900a9ac08306fa680abd26f70706500adff2a50712480b032487071e580b26bd97072a780b4abed30736b00b6f293a0742f80b93fdcd074f580bb93d8f075bc80bdee9850768500c0502b70774e80c2b8a2e0781980c5280f5078e580c79e81b079b300ca1c0af07a8180cca0bc207b5180cf2ca6907c2300d1bfdbb07cf580d45a6cf07dc980d6fc6c107e9f00d9a5eae07f7580dc56fb50804d80df0faf70812700e1d01990820200e4984c1082de00e768597083bb80ea405470849a80ed204fe0857b00f0085ed0865d00f2f89450874080f5f103b0882500f8f1c070890b00fbfade3089f280ff0c70b08adb8102268be08bc601054943e08cb2010874acf08d9f810ba8db708e8e810ee5e4108f7f01122bdb80907101157ad6c091648118d2eae09259811c342d209350811f9eb30094490123129220954301268fe050963e812a16b390973b812da72200983a8131414200993b0134e52a109a3d013892f0f09b40813c4aad909c4601400c77009d4d0143d864909e558147ae8db09f60014b8f0a20a06c014f79f1b0a17a01536f5c80a28981576f62d0a39b015b7a1d20a4ae015f8fa420a5c30163b010b0a6d98167db7bf0a7f2016c11ff20a90c017053b3d0aa280174a0b3c0ab460178f918e0ac65817d5cfd60ad870181cc7bb0aeaa818647ae60afcf818aceb050b0f6818f619c90b21f8194008e70b34a8198aba170b477819d62f160b5a681a2269a40b6d701a6f6b850b80981abd36810b93e01b0bcc630ba7481b5b2efb0bbad01bab601d0bce781bfc61a00be2401c4e35600bf6281ca0dd3d0c0a381cf45b1a0c1e681d48b0e00c32b81d9de07c0c47281df3ebde0c5bb81e4ad4fa0c70701ea29dcb0c85481efb484d0c9a401f54d6830caf601faf4a740cc4a0200aa62b0cda002066ebb70cef8820c41d2d0d053021223ca60d1b0021814c3f0d30f021e14e1c0d4708224244630d5d4022a431410d73a0230716e60d8a28236af7890da0d023cfd5650db7a02435b2ba0dce98249c91ce0de5b8250474eb0dfcf8256d5e610e146025d750840e2bf026424daf0e43a826ae58420e5b88271b72a20e739027899f3a0e8bc027f8e07a0ea418286938d80ebc9828daaacf0ed540294d38e10eee1029c0e5950f07102a35b3780f20382aaba51d0f39882b22bd1d0f53002b9afe180f6ca82c146ab20f86782c8f05960fa0702d0ad1770fba982d87d10c0fd4e82e0607140fef682e857653100a102f0621951024e82f880bac103ff0300b3770105b20308fa7c110768031155f85109210319c61aa10add03224b12310c9b832ae50ec10e5d03339440711021833c58d7e111e9034533061113b3834e22fc911581035728ed5117518360450ad1192503697788011afc0372c098411cd6037c206f811eb303859742112093038f2544f122768398caad71245d03a287b191264683ac5c87a1283383b64966b12a2383c04e86212c1703ca6c1e012e0e03d4a266e1300803def199d1320583e959f071340683f3dba501360b03fe76f251381284092c13a13a1d8413fb44f13c2c041ee4c2c13e3e0429e8ca31405384350798f1426c8440416d414489044b96862146a9845707232148cd84629384614af5046e3beac14d20847a0097a14f4f8485e1cd3151820491dfce3153b8849dfade1155f284aa3340f1583084b6893b915a7284c2fd13815cb804cf8f0ee15f0184dc3f74a1614f04e90e8c6163a084f5fc9e8165f6050309f411684f851036d6e16aad051d8391816d0e852af06f516f7405387dbc7171dd85462bc5d174480553dfa92176b38561996b717920856f5911c17b8e857d1ea1217dfd858aea1ea1806d8598bb8f6182de85a692f891855085b4705f5187c385c253c8e18a3785d03d3a718cac85de2cb9418f2305ec224a91919a85fa1df3b19441060832696196ec06164d0141999b8624cfc6419c4f863358e3319f088642470761a1c606513bb861a4888660922a01a74f866fef5c41aa1b867faae7e1acec068f6d66f1afc1869f8ac0e1b29c06afaf4001b57b86c02aed01b86006d0adefa1bb4986e19356f1be3806f28049d1c12b8703db8241c42487153e8201c72287270bf461ca258738e168a1cd2e074b2e4e41d03b875d8376c1d34e877058fc31d6670783370a11d9848796917541dca787a9f4ad41dfd007bddf4b41e2fe07d1d30021e63187e657c611e96b07fae5f211ecaa081000fb41efee882525b871f339083adc8a71f68908509d6181f9df0866fe8811fd3b087d6a0c22009c8894716fa2040408ab8387c2077188c32cf7a20ae508dae171f20e5e88f343ec2211de890bb1d21215648924c9031218f0893debffc21c830957b36602201b897186f68223ba898c072f42275b89a69401322afe09c1d5ef922ea209dd24df92324809f923b5c235ef8a152ff48239990a31e6ae623d440a4eab362240f10a6c29c41244a00a89b68da248508aa7fce0e24c030ac651de524fb70ae55a9ab2536d0b04726e1257248b2437fb225ade0b440d0a025e998b64a128f262568b85453e2266158ba6a45c9269d68bc813e4d26d990bea380162715d8c0c6cf93275240c2f4fcf4278ec8c5243efd27cb68c75f3782280828c99b4c20284508cbe2f4fc288208ce2bc16428bf28d07fae7d28fc60d2d4c66c2939b8d53486fd297730d795798629b4c8da01559d29f280dc6e6aff2a3058dee6bd972a6e50e160510b2aac68e3e4a0212aeaa0e66a37762b28f8e8fa03cf2b6770eb8b1f972ba608ee25e4942be4c0f0c1fffa2c2398f36898a22c6290f6108f2e2ca1a8f8c298b42ce0e0fb7607742d2038fe32f1e42d5fb100f148a92d9f4903b87dfc2ddf01068126802e1ed9095228142e5ed90c24a3812e9ef90f003ca62edf3911dd56c42f1f9914c2e4212f601917a9f9502fa0c11a98d0b02fe1891d8936703022712080a7013063812379ac2f30a4b12678fd7e30e6012979e9523127792c81e4cf3169112f8b813231aad1329b676731ecb135acf489322eb138c3fbd13270d93bdcafad32b3213efa061032f59142190e48333821453bd9da337ad948605c1733bdb94b88c1f03400b94eb2e3683443e151e0819d348729550fe03b34ca995841c736350e315b7572e93551e95eaae54b3595c961e2205535d9d1651b2604361e016855f8583662516b92995536a6c96ed10b0136eb6972114f67373031755368953775217897589c37ba317bdd219137ff697f24c58c3844c9826e46a9388a5185b9a70738d0018906e8ca3915d98c560e18395bd98fa7191c39a20192fa0c0339e851964ee9003a2ec999a5b2493a75699cfe6a173abc39a05912a83b0331a3b5ae3e3b4a51a7143f1d3b9199aa74c78f3bd909add749e13c20a1b13bc8653c6869b4a245703cb059b80ac35b3cf871bb7544853d40b9bee1cb4f3d8929c2505a203dd1c1c5c0f3623e1a89c93399833e6379cca84ef73eac99d01f16363ef5e1d397f1bb3f3f59d712e4073f88f9da8fef9f3fd2c9de0f170d401cc1e1905cdf4066e9e513c3a740b141e8994dfd40fbc1ec20fe7e414671efaad7ca419151f336dc8841dc59f6c50f62422791fa5573084272f9fde80a2f42be92017cd790430a5a0513ddea43565208ad200243a27a0c48a0a043eed20fe66293443b52138668ae4488021728b5ca44d4ea1acd4cc54522021e743084456f4a221d63ef45bcc225c8e9f5460a6a2976c58b4658422d26f9aa46a64a30d9895346f48a348e778b4742fa3845c75d47919a3bff7bda47e0723fbb981a482f7a437a1f39487eb2473b145b48ce224afe7aa9491dc24ec45553496d9a528ca78f49bda2565774984a0de25a24bfb14a5e5a5df48c234aaf0261c6dd3d4affe2659bb6554b50fa69731ac84ba2426d4d0dfa4bf3c2712993544c457a7508ae474c976a78ea624c4ce9927cceb2e14d3bf280b5a38c4d8e8a849f37da4de15a888b73604e34628c7a59b94e87a2906bee894edb1a9460357a4f2eca9857323d4f82b29c50e88d4fd6d2a04d5c2b502b32a44c90e0507fcaa84e8a7d50d49aac534cdb5129aab05adbdb517ef2b4653b6751d472b8726f6f522a32bc827bee528032c09564e552d66ac4ab2e5f532ce2c8c3dc6f538392ccdf733153da82d0fdf6c95431b2d51f6b65548922d943d53b54e0d2dd6b388b5538bae195999e5590e2e5c2fcc555e94ae9f3665c5641f2ee26dac8569adaf25d5e7756f40af696f5e1574d7afad3a58957a72aff1371fa58011b03565fca585b53079c739a58b5cb0be5b21459108310321fec596b831481c1e259c6c318d49cc05a224b1d2ab55b5a7e13218410925ada2325e0b3505b367b2a40a28b5b93132ea3e3445beff3330a7a885c4d1b37746d6f5caa8b3be1c11c5d084340527abf5d664344c69f945dc48b493e34e25e231b4db93ffe5e81f35237c6485ee11b56b9cd2d5f408b5b3f5a265fa0435fc872ba60004b64551c7d60609b68e55d1060c13b6d793a216122237210b96b61835b76abe0b861e4e37b4ab5e06246b37fed3ec762a8d384938161630b43893d83b0636e038deb4bc563d113929cdfbf643473975245cc6498239c0b842a64fc2ba0c8a125656083a589a31965c52baa4e9073662a2baf176fae668f7bb3e4475666f523b8b51e08675b1bbd89fa7167c16bc262e34e682813c73fdf6e688f0bcc20f5b268f65bd1062d0a695e03d5ef8c7a69c603dadd1b176a2e5bdfcee0086a9713e4c4e2866b0023e9bf29de6b698beebdbd6f6bd353f3c0a4ab6c3d73f8c7e7186ca7f3fdd38c506d12cc02e39bff6d7e0407f81de86de99c0d1119e06e5594122e97d36ec1ec17509fc06f2ea41c7739bd6f9bbc21a26df470093426d244a770770c2c06c62d70e54c313ffaf47153ec367deb8071c2f43bc0a06e7232644108227172a23446547a5573126c4ba5b0fd73830c50fbcf6673f4145656dea57465845bb6e7e874d75c611bf4787549a466860db875bc546bf53d24762f7471698c5476a2fc76e304fb7716f47c61b0e7778b5c81e59a03780034876eca5678757c8cfd4c0478eb349291294e79615c982a6c9379d7fc9dc920517a4f0ca36d4f247ac694a91703c67b3e8caec649137bb6fcb47b2a057c2fe4ba35b1b87ca944bff5eb697d231cc5bbe2767d9d6ccb87a25f7e183cd15936c87e9384d730ab777f0f4cdd0e0c567f8b94e2f1657480085ce8dac3058085a4eeca316281036cf4bfbd0a8181b4fabb72a382007d00bd5efb827fcd06c58f0782ff9d0cd40fe6837ff512e8eedf8400d51904396484823d1f25fd12850435254e47b08586b52b7d27328609bd31b2a9ba868d5537eedd9687117d3e31d144879635447b9370881b7d4acc32f688a1555123bee48927c55782467989aec55de7d9278a365d645486938abe8d6ac85e968b4755714371408bd0b577c5ced58c5ab57e4f87d18ce54d84e0ace98d70858b794f0a8dfc5d92197f5c8e88d598c14f418f15ed9f70d0598fa3ada628148090320dace72dd290c115b3ae2ea89150c5ba7d299f91e11dc1543193927225c83359a69303ddcf1ab53c93963dd60a580194294ddd0255e694bd15e402c32695518deb0bb44595e6bdf21d3e13967ca5f93775ab971346005a707897aa9e078644349842b60ebb06ea98db8615f8cef899751e1d3fb3109a0f76248fca3a9aaa8e2be92bd79b466e334befa0
def levels:Nat:=0x9da769da769da769da80a0280a2a8aa2a94a5294a7a9ea7aa8aa2a8aa2b2acab2acabcaf2bcaf2c6b1ac6b1ad0b42d0b42dab6adab6adab92e4b92e4bbaeebbaeebbaeebe2f8be2f8be302c0b02
def seeds:Nat:=0x1062155e82ae1b6df068e16ea20f5b5d6bc22ea14b104da106450a99fee181c18f74803d5989418845c856e144a4e4182bb8752d85d61834d8da5b78a01d1d161503dafaaa088b9ce240927821d8226e13068055e9deb38b4b3d45117a5c7dd731501d54c6b547a114dfb7b7879d0b11f013c222fd5e813e1908d0b8860342283b4799470e421009714b70a536ff5b4d27ea910f151c970826ac42a347d60ee7e0e2d1985ddb5c06b7bc2c02dc45c1881e5d8bb1e93ab75657689a74cde5b5ad1ab4c7cd73630e53726dc652c8eddff4ea2dc929379eb9c6015c1749fe07bceb0975ca5d8e57a163b5e469b979a8b0eeef44c59bfde9bc50ad3d410351d7a5d9bc68f9055a359f12b1f79bdebf2ccc
def slot (z i:Nat):D :=
  let t:=z >>> (56*i)
  (t%34359738368,(t >>> 35)%2097152)
def U (i:Nat):=slot rawU (min 1400 i-200)
def L (i:Nat):=slot rawL (min 1400 i-400)
def BU (i:Nat):=slot sumsU (i-600)
def BL (i:Nat):=slot sumsL (i-400)
def action (i:Nat):Nat:=max 464 (i+i%2)
def idx (i:Nat):=(i-464)/2
def level (i:Nat):=(levels >>> (10*idx i))%1024
def seed (i:Nat):=(seeds >>> (35*idx i))%34359738368
def add (a b:D):D:=(a.1+b.1,a.2+b.2)
def times (n:Nat) (a:D):D:=(n*a.1/unit,(n*a.2+unit-1)/unit)
def part (a b:Nat):Nat :=
  let p:=b-a
  let q:=b+a
  unit*p*(3*q*q+p*p)/(3*q*q*q)
def ordinary (k:Nat):Nat :=
  let q:=2*k+1
  2*unit*(3*q*q+1)/(3*q*q*q)
def first (i j:Nat):Nat:=j*(i-200)/i+1
def firstWeight (i j:Nat):Nat :=
  let m:=first i j
  part (j*(i-200)*(j-m)) (m*(j*200))
def rest (j:Nat):Nat → List Panel
  | 0 => []
  | n+1 =>
    let k:=j-200-(n+1)
    (k+1,part (k*(j-k-1)) ((k+1)*(j-k))) :: rest j n
def panels (i:Nat):List Panel :=
  let j:=level i
  (first i j,firstWeight i j) :: rest j (j-200-first i j)
def eval:List Panel → D
  | [] => (0,0)
  | p :: r => add (times p.2 (L p.1)) (eval r)
def fits (a:D) (b:D) (s:Nat):Bool :=
  a.1*scale ≤ a.2*unit && a.1 ≤ s+b.1 && 100*b.2 ≤ 93*a.2
def dominates (a b:D):Bool:=a.1 ≤ b.1 && b.2 ≤ a.2
def suffix (f other:Nat → D) (i:Nat):Bool :=
  let s:=if i == 1400 then (0,0) else
    add (times (ordinary (i-200)) (other (i-200+1))) (f (i+1))
  (f i).1 == s.1 && (f i).2 == s.2
def checkU (i:Nat):Bool :=
  if i < 200 then true
  else if i ≤ 586 then
    dominates (U i) (U (action i))
  else if i < 600 then
    dominates (U i) (U 600)
  else fits (U i) (BU i) 0 && suffix BU L i
def checkL (i:Nat):Bool :=
  if i < 400 then true
  else fits (L i) (BL i) 0 && suffix BL U i
def checkC (i:Nat):Bool :=
  let j:=level i
  630 ≤ j && j ≤ 770 && 400*i < j*(i-200) && first i j ≤ j-200 &&
    fits (U i) (add (U j) (eval (panels i))) (seed i)
def every (f:Nat → Bool):Nat → Bool
  | 0 => true
  | n+1 => f n && every f n
theorem checksU:every checkU 1401 = true:=by decide +kernel
theorem checksL:every checkL 1401 = true:=by decide +kernel
theorem checksC:every (fun k => checkC (464+2*k)) 62 = true:=by decide +kernel
end H1Tail.Sparse
end
/- H1WuSeedKernel -/
section
namespace H1Tail.Sparse.Cost
open H1Tail.Sparse
def delayData:Nat:=0xff52a101248257f94e38527e95bfc03b44ec90fdfdb0263a99630feaf39271ffa27f432f98968003f97614edd2a29fc69568befba2fe0bd150b789e7ef17badda4f9bf6e8759bc0431fb2286e4d5ac0fd68697e25ea17e9fc7c51125fbf45ad65983f99f9dbb745c6104fcc501afa973c7e4e13de5aa803f1cd37281ebe5f894e7af43528fc2199e5845837dfc5ff9d86dd3ef3f9808a15cdf74e1821d7e5afb7e321ffcdb07daaac17ae2053ecb1f8fc2d64df607489e16bdafadaca5f5d9057d58f8380198abea245a03f628df4c079249bd0afa3762a3f59e17d07445afb0163e796bb2141cb9f379a9b60ca04f993faee190177cb59080c4f99be5091c556a5c5f232da5318c8af8f0933e20d7c7c63dca98cb9f3e27b7da1df03df0ec0afc7a9a0f84d2b946bac07c1228d5823bfbdfeddf0825439efa53bb2f7ba0f7a9c3f15dc8d7bc07504d86393dd604089da44dee5e6c7761cdaf7065c55618e77b6ec137c52a9bdad2a228b43c5ed179d4a972def662f4c0e7cea7b1d0d6e81cf9bd84503e683e35ebd0ce2d83a62f5bf8d34682ce7acb59a94b0663d5b765c536035ea89ff21213def51c25b06184e7a79a5e8612c2bd329c7c6d51c1e9433026790def478be355a5677a27f22c087e1bd09c29ed8b1e1e7fc613ea420af3d556c3e137679d63e74895333ce0e8c3ba3401e6b5926acc608f331ef5c8d4c479848ac2305963cb80eeb38befde56ec3ac2d938f28e87fffec817932d7154ed653c8f35157d8dd9e427f50416652f1eb20aedf72d78e1236e3aebabc665b42b45281e2e12673e97f6f147b969e3383788f6fcd4fdf4bc3d81730b5a49e19a57fd1eb38f0a45231c8bdf783dbc32ee6793c14a7a6b3b4a9e05389a144340f000eb075a03277ec089f7cfc33bebcddde15c39df0cbb61ffe12ef5d83eb6d088779a5513682b7bbc2f418cb61e5ddc5ed4110a76eeba1cdee48277748a18f22f47bb9a1a57ac1aa5dc7f1f404ff20ee16b5e2b094a76f6ee13272653b71409ac14fcddb385161b3338ed734ef7cf99376a53a9ff5c513b4866e24c723dd9f183a74d848eccfe81f4ef2f76538736177443b1f8d2e92d051d8aab61351590ec2c815a4beaf7601d3d61ce763af6b37fddcef5d763e8a812506eb891aa9f49c275b020809f5933acdd9d67b2629d61d1b68071f2eae5b40f88eb3755e6d36410993aa50032bd20bdd4d64e55cb94cea424d8c5b8d8750cb9f7adc2aba7c2694fadfedd38f817422bfce99ee721d31ed74bb06c59b65b3a534cfd90a2a9d248b4c5f9306e8fb80d16b46a746953a0ca7fdba2a736ce0112dd101e84e675d6e8581a9cb5ef17417a08a06e7dba0199e3508cd9cfbb1c10b42c2e7b4b4855c8d673c5ed822864739d8c0614f84a1ce745010579d8e7114e8d217d573743a8a135cab9afe6e750ce69cd2d8450fda30e66de8b5e170c732287a2b9921b9870d75cf0589cbe6b8d6891d8e5ca830194f4772d0d4cd1ae63b95e340d4beec1ca9feda517082e5271d72520b9727f220a462af39355aae50e219c95922c101d3ce483b80a4de30722d6f5b59ff6b90c81596f3acdc812582ee4f2ae3e052cbde9e471dbbcc185b9bb8e3a80f40cdc9c6cb8df3a09a0e33cedb97d3ea718a0a3e0a5e038baced068670dc584c4145dbb8e29988d5c7a77713857d23ba44b891f59d924e71c43dfa96923b0e1f6242382c0b70e6a57f810dab8691c7774d439c2f731800562ae152bfa59cb957094f34757099b840435ed0e5d9c1b068d6d49a6e0af5b5f2f6b77043412b502c938176a5472ab85c069a0a178674e00bf75382e586ff18f2d1679337ee9159322f21bf22d8e6c9b58df689386101916f9fdd4e6cbcab7c5b86df40d0dbddc11ae07738dec52ffa83b286f4e2b912ffff379cdf93aa2f51bc954afedc816de21ccb4c11bc6efc79f7590e3377406cb549371bb4e84e165f20dd7e69b8e5a636eaac882fe0e9b74b2e160219a1ba07bf5e39986dcdb070b4bdab6e5917365430eb7225574d15d6db8c0fa7e6cdf2dc37a4b08eeee6e076613b16d136f97ce8f197f5b77a364b9bef0db9442ad8e62b6db5b51d8e56fb6d0a473a38c6db63372cff126edaf0e10771c6b6d6404568807036a7cc163a7f01b4ecb0162ce90da4d7fc3acad96d1253c162184b67ef3d21d36cdb3a5ee29adc18d9aa1ee802cb26cc0a36108bdfb6561ba8c70b71b25f2d1678ea4d906be7a8c41d6c6ef33892f00b62d439bc8fe69b1186ce9432e2d8635e81ba2106c1d434b44b0a36046baccae109afd1adaf7a336d7bfff045b1706bcb939c916bc35db93dd8c878dae8aef774e2ded71ca009a057f6b79e4301e71835b2bc2fe709b5ad44324fbc00ed679419922bca6b283509c58ca3589e4a5ce11adabfd764897d2cd5d5e3bae81b26ad6862d97b64b5610d415139b5aab6bb7298198d532867768dcb6a84d79fdfe8eb53836049d7971a97001df61248d48f29d795d286a33296526128b50f5ef1fea349a82949a191290d3ebcde4de4cf69e17b8232290b4e6880be0f2bda6e292ccccd76d34872a936778698fcdfc0f61034bdb154d2ac55a59bdd75cc7f6d2a5182f1dfd6693e20d80f8933494dacf85d019a45529b269c90d201be81a6f9368ec741bce8c2b46c047ed1df35a30e7799ae098d15e65ac7d336689ac7cd3619834432e65b5b5bda1c7c743e13b8d0bb0dbbedb3168491bf28178eb41a588759798da08118ca99a00d017b6bceea4867f7709241886b3f182e7109efd9f3a6c48cc122cf7460bd2799d67a5c5b360e8433c8ad885c04999df3c1dadd13cced10bcafa29267541b5d28562339fd86eec26e99cad199eb29d0ce2db7f58aed3670271974339f3377039ea36d319b6673b3c6b5acd8a654ccaec366b0c869c4667b34e2f1b9890619a1fd03b3ae2ecce713e18169f665f1fdd2b10533255aea191d9598d92f57ec738cc43c3c5562a4660d77fa67fd5b2fc870eac15119792912e89b2acba0750adc28665bbd0cae2ef8b2d3b38e14a73d964bf5e5a80d4cafd27c59cc8d656a2a58804db32aae06d55111995055da5db368ca59dc0a238c1651884ada70d4b2820db1b1996193bec899cd540c9b691ee0a46c64c6dfd546dfb32593b60b3aff5927836ee583fcc913498805e6864753bdadea6c323069802d31359131a8d29feccc87002eff3c99642398ca83337320798163bcef18feb1e782dfc4c7ccbe3ee7b0563d1f6b0e6527b1dec7294ca0a98ea498130e900c7297b8f3a4fa6380559b5e2a031b5f6c01fdced8d5e15d9ee6a6c6863afc988b6632eb597ececbb18d26e1ccbdcd8c1798063a6acc5e2fca41361f62dd16b548e63b1645795c5929d8ad11ed440780c53fc0a430902628b7902e4e4c313b88e3dc00bd898aaa8351e84c49c871cfbf666239dc90f904b3112bad44575fd88443b55e77a4c3f9503019c8f61e841708be2bb0e9ed6f9fcef586fdd191c6f2cc3561c00d994d6196a7b37c39c30c120bef633a985b76d802a714c2b2eab44a22961450f6c8af0cb09854cbc62d2184710f6de992ac20fbc714e42f60f378af659f7306f89a004f6c1832ab7aba476cc16c9160b290460a1e390b18e03046bf46250e4981e4668df0c10c0c969ad442f86050502617371b01df5c91c056d809e1c6d88ad4c0264583e89fa5ffebe864e51eaff52d3468985d7f57d9a77c512bf832513b6a1e5fad2ec92a6acafcc6594190c917e119e9d6527cbee0088e104b05f5ba107a811eafa39ef4d1db5d7ccb6bb59c02cbe3cf026be4ac5f0a155bfaa702f7ad963d4ac157b85415b717eebd99dc140c7975eb88be19aca42f5214ef07a1bd7a3f1fff691e8bcf6cc8ee7bc35e6704b5557a8af2951a4fd008578f9081777296bc53c1d2fd5045e157ff55be94af008f94fb2f2577b2fa1f41766bbb0bc1edb9065dc3fdc1540e02ed7cecf051945766cf6986345cbb0dbbb4144685d727e3a6a0222eaf0f63e2f7457526fe0ab4510ba6ac0d7609e35d210183623002e8651652b810573e11104933dab9c7cbd0c6cd55ccf87c0ac5fd2e5d94e54d90dd729b301b339d0b924dcebc18995c7e111877ad9ae34d9f79a3cb571555beaefa7cb881f477696135c2c9db2c7741ae0c20b04f6b29700f95179de86b7df12c6a01265bdb2db9893a42de36924a2eb716ec9dc4ceb06eb73c38303df985b89c158abaf72dbab36ace169d6d84323eb7ef8b699650f41b3f5b3858be36c59ad91ff9a1a016d6c3e97a97c8b0b5f699c30213f5ae6f41a64f7bad694dcaec466d6af90d52af4b2b553d6af6285a5a95939fbdcd4ad409e16d4707969b3940931c94b4b11c3d0a06a5a44378331aad2d17f0989a0e25686e2ca5c2becb40e6ad99cd2a59f2dffc3701c2cef456c4b77056728d80b759f0b36bc2f7f8eac59a18d44e8f2aacc69caf4d4c8d65e3972830220b2c92510759f859503f9a277592c9df6806ac0b9649e6af52e12ab22691a12646d58fef73bb91e12c7552ffe6ad49635954778bb76b184092e204af58adb46c6e915ac4cb24f8d86cd621454c0d731cb0e18c41c4c0c585c777247c652c241492c8380160cf6cefa939ab03f1b6d0db8d580b40969b2972bfb79eeaff2395f8a9e30459b4af9cb747df7f457ba10263ebedabd2e28a2300695e45e9bd43e72aefa60715e0365768e671b35ffabaa4e8ddaabcd5d0150e040cd4ae58179046a3e5717c3cd5232cab81be248241355bbcd4f2989d6adb5dd534e9e556c6a8917c7b8ab59317acf47c95a78775e2b754ad13b2718666e5675951acdeafab30a8bf9afab15934399e2bab2ac7197aac2309562489ca518e92b082423fd184d57f01d3ff70aaabcf8dc807f2e55d38705b9895aadfa3db681b0956ac23e3fb896ab2d959c033fc55828d3799bf8aab7281bc6f0d555684f3ea81b0aa8bb0037f40555319ccfa5a12aa8eb11d9c48215424a1196a626a9e9dde5e737854e0b642f1439aa663f1c238a4152e11b53b9ff8a9482035cded6548fda0c35fc8aa3dd255739d5d519dbfe4324eea8a677f17c6df543f08ac1ab4b2a156b0aa3891d505a90d9bb7a0a804e623888dc53ee42a9802c1a9ed097ff11be14f17905cc3c7aa7636be373ae1539d8891d16e2a9c4adfce9afc94dd4c0b08a2e2a6c20a5652432534cdaf958b7ca99c58cc9531714c9224347b386a620c2af7ca7a52fc3a7b9916529740a3da38c714b4fbd65a1658a57f963149d4252aba7bbad0bda94bc2a29ca4694a0d8ee02a3cca4de862dd4997525b2364aa8a52923825213041948cb9b610169aa43d9407cc0b6520aae2a0c9cca8fb49a6d96f194789e5c783494a39cc1334fd4051ba48c8231d9a8d319003b862d464871174871aa2fc0f36d93635169f40488ddc28aaf0c239b18d4507407a0bd3ca25b7fac3194f5119b0aea0ab12882d155c888b943c65741ad3e6a1bb14417765f50c97fa019a96a85abb2913f3354285b8ea52246a11aceba32858507961bd7b7dc2832aeafc642a54145691ca6b60a07ab0f078f8a502957f6bad2d280aac63538bad40056bb0418029fdabcd6253c64fd96347d6ca7a7e2b4c347f0653ec5c4addf0629f3af4759e7c44f8984b8de25b27bac854f9a8e13d86784992cc69e9b59ed1ebd54f39bd5ad79ab2792e7a1d475f13c478ad5d88a49dfbef6972d064eea0e45f44cd276b1336d7ea553b0900c1f21789d5cb725e4ecd4e9a7899b159da7434ba4b047d539cade9abcc4e9cbdb36ca84074e4afd7d0e151a71b917fd1d6c1388d290b8dec69c1ee697482484dfb9e1ec4190a6f3e560952b1d374fe4df170209b80530f1b1b94dac5bb581429a6cc47e35460e136131700516fc9ae1fb4db9bf44d5d378023a90a6a4b9a889591d34d6c47b728d89a43e1dd79c654d0e32c5f7a73a67d3b54ed0279339af27ee808e99a60959ed4cd4cbf4ed6f80b72655cd9197b789325fa65c5d11699087470668a34c708d0c1083aa62e710c22be613124e589c8a60986b25e0802344c21eec7625dca6072676caf5052feab5a28562297ce207caa48b4bd375748bb4725dfee8894b76d2eb11c68732fe9731672abcd454b852288f1214a5b8c9fd710b552d781fc5234409694fce48e9964b36f7840a101a591b99664201d2c3fc5cb0ed5695f8e4b8922014ae8f5efafce4256abe19ad30512b0814b6d8ffe955d21ca780604a9b1f606f7442543d852efd40529d112f09c4b894c1b753d73fe4a4d7575dec7b251d09135ed371289ac70d445629426a8a4db7cc49fff9daf436524f65131e88a19276537cff422e938bf924f9ed849b2ae46620b8a4cfb18b64ebc126306c2b799c092f1ac53acb6d4965947af5048a4a92b02c53d0524fc6b43ced529257c5c93556d4918ae47f66772482be8145928123c93c6fa9ab891be4937664c648cbfd8991c58a45c6cf6a02a492296e73a1a5ee91253a6a74509487f84293e90b2436375942b4892165736439d04908c9d49cf77f4833441e2db01a4101ea685a1352034e8e6e815e8ff475d90495747e73f6dbb40ea3ea23e2e5897d1f054ff49c1c48f5cc838a73c0479b782be4b2ea3c4481a3ecda11dd6b0fb451ca8ec598a744c40474ff07bc3735a39e8c600b80151ca914a63eb1e8e2eeb8260ba64704aa900c5a62378f1cfa3b8e51b7c83e05866e8d98c5477b28b46b9a8ab94133a353798c806d991a5107d5f1a308d032a9521294466eed21d8b8ca32e24c280eae51926a9f72ae1e8c6e202c0840546247a5790e512308f4a6330f9517fd73fa2d3588bd9aaf034fac45da52c34073722e3ea751e697916d56fdd891ce8b45cfea2d599459078edd33afa2bf077612570515aea7eaadc6a8ab294483797a4546ef733e083a29a4cf977520d148926b879e968a1ffd5fa5e0b44fdb90326230a275bc59a38a451364f72de7690898e10ae2f96c44b4d8618fafea25156fb32f81512422484d313288fcd3db58ce6446c506793429a22d1e4d6312bd1120ba4ce1ce4886c4cb9e8b0c442424041afa4a20913ca7257091000c46e84ac087dc81496f7f243dc563ca786a21e538f803ce990ee24f2e1d630874d77b7dcfc54394ea2e1d792a1c18f6786ca390dc5672f44c8e86bf3663280b4434de30d9b4c7a19e18b6a304dd0caa19783502c8631c3db086154307442958916217ad68fa967fd0b9073755932c85a526e2c332742c110e98eb7a2157caaa09ad190a7882fd048e8851966730bd09427b4cd16befda134f6cacd1bed0962565352dbc848e89bbf94184235fb8010aaaa1125cc516a89d084dfc2e3479a8404982711e1041f120b19841fa0effe7aa8b8fd073b83b9a836a837b99596e35041acc0402d61220cddddc70dca1062afc9c2559482f39535f42a04168de252ac9b20abfceb19c7dd051c76fb38660826c93dfac03441257e7a491cea08a5db7a3e6a1041003805555e81e69dbc305c440e2a57ada5b5a069026404e1bd0305b35de21b68161bb763ab1240a0578513d842047ed23ce766101fd98547c80680ddf6004df89405e991b676952027203cdd061d00f7c4b87e9cc805b569780f5d401d6ee5eca8f20069e080e4ba0fff44b77c55407fd9e6c66a00c3fdcddb3db2db9fe668f200a7f4fef3401fbc8727f59b0682e2213f9cea7d16aa39fc6837bdb8310fdf4b6e3b4e1a7edabdabb57f23f5d9a63cdf639fa6f03c2142e8fcf8c4a3876a67e5d1917073233f1ef2b62e14f9f87b1df8b64a0fbff7ef28b4887de0cd8aced043ee0f8f02a5ce9f68cb29f14cb0fb08fc1ee27667d65e6460e0413ea3b2bd5afa89f4a3ef73a6d6cfa155339227327cec6ee9fcd043e6725faf31c19f2c103c5c6d40f9249c1c5e5347c74737e1b35a3e2b58b9d02b11f0e42086602a0f836ef7697f967bfe0074772d13df05140a39131ef0d78597474cf74c66d19e9f27b8922ae2a1883db6160e38a1b9ed3d3fa8852f0f6651c9c614927b15e7801104a3d7caddbd85b41eb73acb5efb3cf5812c34bc3807aa45cb7c35653d441f9fccd771e9b0f7b14a7ecf4a0b1f1c8e9c7a3490a0cbbca3d0c7290065df9e7f55accd3a08f3c3cb2eb8cb279c6920a278b53cd5ae24e435e9e6411254018c0f2ea96564352e795a704c10ed13c9fda1c2377a1e4945cc348a1cf21532eeb0e3478f03b4e18b313c6afe7bf64ca9e2ef7ae1293f8f143c1a68c8427888038d94e1b3c372396463a29e152afd89b998f0766462074a27821da24697ea3c04520c244499dfbe4154f0418efad3e491913a77bdd0d0319063bd292d169f361de32779f3e048eee873d66b2c0775bf9f9ceb6a3ba1ef308e7779dcaf9dbd77b44ee282ae71a61676fc68bd664283b7270ceb379c1db36019346928ed6c8acb5f2d4769f30f2d342a3b4421afed5d89d9c5f404c8568ecb5bc582bbc0764467369591c3b170c3bcb12c1d85fc91b524dcec03e9f9d0e6a75ec20f3469c93aeb3b4221e8d9d703d82c5dda0eb573fc7bc9fe7596746b9d4eb3ac0ba00223241d5b27c02c5908eaafeb9965d86754378c50b5db3a979425b9eec1d46c130a7d86cea0e1d1c7b95274f34612ff07f3a6fd5db4b2539d330ff7ef5060e97205ec6ecbe74a5f562d55193a498bc7bc1201d201a79c53d30e8dbd9ab70a66745ba0c889d493a24c316e7d7e1d0de75d3c99fce84bce1d010be7414636c326053a01898076f989cfc7d9032b1b0e7c21b422bcf673d0599855ed239dfed4f278881cebe44b01d628e73efb77959d0738fa0c92fcd839bffd688daef1cdc231471692ce6c2ab957ccb2735257bcf197539a1c9555605f9ccd41c5e80b14e64d6b11d58f673189e8517f813985614a140d69cbf488fe537d4e5df7c24acd5072e29698e8915396ad630a81489cb23ffec81bdce57923ef0113272b062e9311b8395239b248fbe1ca630ffe9fa14e51aaaa44521e728227f5626b7393b9e423f6f69c9b24e7131c5ce4c45bb6c62e272580be2249ae39271729619381c91257451fa44e476860733aaa72323691848863914b8925fa449c883cda3d09dce4317c178e8867210d1bcde2fa39049796f3b959c8075c4a88df8e3f59441cc31271f40910ab0f238f6ca4e08c749c79db5fdab01ce3c328f281d3e71dc0a4a5ff9238eb67daef1da1c747960494f38e39a98e7f5aa271c905588a5c438e2887db70829c705c0aee2994e37c4775fe16c71bb2c7d6255c38dc45a4ccf379c6d903e3f7024e3689ccf2219071b2b4740cda138d8b9fff58899c6c237bdc674ce36006537ba0071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d000038d7ea4c680001c6bf526340000e35fa931a000071afd498d0000
def digit (k:Nat):=(delayData >>> (53*k)) % 9007199254740992
def ceil (p d:Nat):=(p+d-1)/d
def odds:Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1)*odds n
def poly (p q:Nat):Nat → Nat
  | 0 => 0
  | n+1 => (2*n+1)*q*q*poly p q n+2*p^(2*n+1)*q*odds n
structure Bracket where
  low:Nat
  high:Nat
  den:Nat
def bounds (a b:Nat):Bracket :=
  let p:=a-b
  let q:=a+b
  let r:=19*(q*q-p*p)
  let x:=poly p q 9*r
  ⟨x,x+2*p^19*q*odds 9,odds 9*q^18*r⟩
def logFloor (a b:Nat):=unit*poly (a-b) (a+b) 9 / (odds 9*(a+b)^18)
structure Primitive where
  lowPlus:Nat
  lowMinus:Nat
  highPlus:Nat
  highMinus:Nat
  den:Nat
def prim (h:Bracket) (a b:Nat):Primitive :=
  let l:=bounds a b
  let p:=fun t => (t*t+2*t*l.den+2*l.den*l.den)*h.den*b
  let m:=fun t u => t*(u+l.den)*l.den*b
  ⟨p l.low,m h.high l.high,p l.high,m h.low l.low,l.den*l.den*h.den*a⟩
def cut (i j k:Nat):=32*i+(j-i)*k
def angularPart (i j k:Nat):D :=
  let h:=bounds j i
  let l:=prim h (cut i j k) (32*i)
  let r:=prim h (cut i j (k+1)) (32*i)
  (r.highPlus*l.den+l.lowMinus*r.den-(r.highMinus*l.den+l.lowPlus*r.den),
    l.den*r.den)
def sample (a b:Nat):D :=
  let z:=min (1600*b) a
  let k:=min 1599 (z/b)
  (200*(((k+1)*b-z)*(k+1)*digit k+(z-k*b)*k*digit (k+1)),
    1000000000000000*b*k*(k+1))
def density (i j k:Nat):D :=
  let c:=cut i j (k+1)
  sample (9999*(32*j*(3*i-200)-400*c)) (10000*c)
def charge (i j k:Nat) :=
  let w:=angularPart i j k
  let a:=density i j k
  ceil (unit*w.1*a.1) (w.2*a.2)
def charges (i j:Nat):Nat → Nat
  | 0 => 0
  | k+1 => charges i j k+charge i j k
def fee (i j:Nat):=ceil (charges i j 32*j*1500000) (400*879997)
def base (j:Nat):=ceil (digit j*unit) 2000000000000000
def panelValue (a b k w:Nat):=w*(logFloor a b+logFloor (k-200) 200)/(2*unit)
def acc:List Panel → Nat
  | [] => 0
  | p :: ps => panelValue (p.1-201) 200 p.1 p.2+acc ps
def ordinaryPart (i j:Nat) :=
  panelValue (j*(i-200)-200*i) (200*i) (first i j) (firstWeight i j)+
    acc (rest j (j-200-first i j))
def test (i:Nat):Bool :=
  let j:=level i
  decide (seed i + base j + fee i j ≤ unit + ordinaryPart i j)
theorem seeds_paid:every (fun k => test (464+2*k)) 62 = true:=by decide +kernel
end H1Tail.Sparse.Cost
end
/- H1WuSeedLogs -/
section
namespace H1Tail.Sparse.Cost
open Finset
def series (n:ℕ) (z:ℚ):ℚ :=
  ∑ j ∈ range n,2*z^(2*j+1)/((2*j+1:ℕ):ℚ)
def ratio (a b:ℕ):=(a:ℚ)/(b:ℚ)
def interval (x:ℚ):ℚ × ℚ :=
  let u:=(x-1)/(x+1)
  let l:=series 9 u
  (l,l+2*u^19/(19*(1-u^2)))
theorem odds_pos (n:ℕ):0 < odds n:=by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (by omega) ih
theorem poly_value (p q n:ℕ) (hq:0 < q) :
    (poly p q n:ℚ) = (odds n:ℚ)*(q:ℚ)^(2*n)*series n (ratio p q):=by
  induction n with
  | zero => simp [poly,series]
  | succ n ih =>
    have hq':(0:ℚ) < q:=Nat.cast_pos.mpr hq
    have hj:(0:ℚ) < 2*n+1:=by positivity
    rw [poly,odds,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih]
    unfold series ratio
    rw [sum_range_succ,show 2*(n+1) = 2*n+2 by omega]
    push_cast
    rw [pow_add,div_pow,pow_succ (q:ℚ) (2*n)]
    have hh:(q:ℚ)^(2*n) ≠ 0:=pow_ne_zero _ hq'.ne'
    field_simp
    ring
theorem ratio_sub {a b:ℕ} (hb:0 < b) (h:b ≤ a) :
    ratio (a-b) (a+b) = (ratio a b-1)/(ratio a b+1):=by
  have hb':(0:ℚ) < b:=Nat.cast_pos.mpr hb
  unfold ratio
  rw [Nat.cast_sub h,Nat.cast_add]
  field_simp
theorem bracket_pos {a b:ℕ} (hb:0 < b) :
    0 < (bounds a b).den:=by
  have ht:a-b < a+b:=by omega
  have hsq:=Nat.mul_self_lt_mul_self ht
  exact Nat.mul_pos (Nat.mul_pos (odds_pos 9) (Nat.pow_pos (by omega)))
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hsq))
theorem bracket_value {a b:ℕ} (hb:0 < b) (h:b ≤ a) :
    ratio (bounds a b).low (bounds a b).den = (interval (ratio a b)).1 ∧
    ratio (bounds a b).high (bounds a b).den = (interval (ratio a b)).2:=by
  let p:=a-b
  let q:=a+b
  have hpq:p < q:=by dsimp only [p,q]; omega
  have hq:0 < q:=by omega
  have hq':(0:ℚ) < q:=Nat.cast_pos.mpr hq
  have hsq:=Nat.mul_self_lt_mul_self hpq
  have hdiff:(0:ℚ) < (q:ℚ)*q-p*p:=sub_pos.mpr (by exact_mod_cast hsq)
  have hO:(0:ℚ) < odds 9:=Nat.cast_pos.mpr (odds_pos 9)
  have hd:(0:ℚ) < (bounds a b).den:=Nat.cast_pos.mpr (bracket_pos hb)
  have hlow:ratio (bounds a b).low (bounds a b).den = series 9 (ratio p q):=by
    apply (div_eq_iff hd.ne').mpr
    change ((poly p q 9*(19*(q*q-p*p)):ℕ):ℚ) =
      _ * ((odds 9*q^18*(19*(q*q-p*p)):ℕ):ℚ)
    rw [Nat.cast_mul,poly_value p q 9 hq]
    push_cast
    ring
  unfold interval
  dsimp only
  rw [← ratio_sub hb h]
  refine ⟨hlow,?_⟩
  have hsum:(bounds a b).high = (bounds a b).low+2*p^19*q*odds 9:=rfl
  rw [hsum,ratio,Nat.cast_add,add_div]
  refine congrArg₂ (· + ·) hlow ?_
  change ((2*p^19*q*odds 9:ℕ):ℚ)/((odds 9*q^18*(19*(q*q-p*p)):ℕ):ℚ) =
    2*((p:ℚ)/q)^19/(19*(1-((p:ℚ)/q)^2))
  rw [Nat.cast_mul (odds 9*q^18),Nat.cast_mul 19,Nat.cast_sub hsq.le]
  push_cast
  have ht:0 < (q:ℚ)^2-p^2:=by simpa only [pow_two] using hdiff
  have hfrac:1-((p:ℚ)/q)^2 = ((q:ℚ)^2-p^2)/q^2:=by
    rw [div_pow,sub_div,div_self (by positivity:(q:ℚ)^2 ≠ 0)]
  rw [hfrac,div_pow]
  field_simp
theorem floor_value {a b:ℕ} (hb:0 < b) (h:b ≤ a) :
    ratio (logFloor a b) unit ≤ (interval (ratio a b)).1:=by
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  have hd:0 < odds 9*(a+b)^18:=Nat.mul_pos (odds_pos 9) (Nat.pow_pos (by omega))
  have hq:=Nat.div_mul_le_self (unit*poly (a-b) (a+b) 9) (odds 9*(a+b)^18)
  change logFloor a b * _ ≤ _ at hq
  have hq':(logFloor a b:ℚ)*((odds 9*(a+b)^18:ℕ):ℚ) ≤
      (unit:ℚ)*poly (a-b) (a+b) 9:=by exact_mod_cast hq
  rw [poly_value _ _ _ (by omega:0 < a+b),ratio_sub hb h] at hq'
  rw [Nat.cast_mul,Nat.cast_pow] at hq'
  have hd':(0:ℚ) < (odds 9:ℚ)*((a+b:ℕ):ℚ)^18:=by exact_mod_cast hd
  apply (div_le_iff₀ hu).mpr
  apply le_of_mul_le_mul_right _ hd'
  dsimp only [interval]
  exact hq'.trans_eq (by ring)
end H1Tail.Sparse.Cost
end
/- H1WuSeedMass -/
section
namespace H1Tail.Sparse.Cost
def value (p:D):ℚ:=ratio p.1 p.2
def lower (p:Primitive):ℚ:=((p.lowPlus:ℚ)-p.lowMinus)/p.den
def upper (p:Primitive):ℚ:=((p.highPlus:ℚ)-p.highMinus)/p.den
def approx (H x:ℚ):ℚ × ℚ :=
  let h:=interval H
  let l:=interval x
  ((l.1^2+2*l.1+2-h.2*(l.2+1))/x,(l.2^2+2*l.2+2-h.1*(l.1+1))/x)
def abscissa (H:ℚ) (k:ℕ):=1+(H-1)*k/32
def volume (H:ℚ) (k:ℕ) :=
  max 0 ((approx H (abscissa H (k+1))).2 - (approx H (abscissa H k)).1)
private theorem algebra (l r h:ℕ) {d e a b:ℕ} (hd:0 < d) (he:0 < e)
    (ha:0 < a) (hb:0 < b) :
    ((((l*l+2*l*d+2*d*d)*e*b:ℕ):ℚ) - ((h*(r+d)*d*b:ℕ):ℚ)) /
      ((d*d*e*a:ℕ):ℚ) =
      ((ratio l d)^2+2*ratio l d+2-ratio h e*(ratio r d+1))/ratio a b:=by
  have hd':(0:ℚ) < d:=by exact_mod_cast hd
  have he':(0:ℚ) < e:=by exact_mod_cast he
  have ha':(0:ℚ) < a:=by exact_mod_cast ha
  have hb':(0:ℚ) < b:=by exact_mod_cast hb
  unfold ratio
  push_cast
  field_simp
theorem prim_value {i j a b:ℕ} (hi:0 < i) (hij:i ≤ j) (hb:0 < b) (hab:b ≤ a) :
    let p:=prim (bounds j i) a b
    0 < p.den ∧ lower p = (approx (ratio j i) (ratio a b)).1 ∧
      upper p = (approx (ratio j i) (ratio a b)).2:=by
  intro p
  have hl:=bracket_pos (a:=a) hb
  have hh:=bracket_pos (a:=j) hi
  have ha:=hb.trans_le hab
  have h:=bracket_value hi hij
  have l:=bracket_value hb hab
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hl hl) hh) ha,?_,?_⟩
  · have hv:=algebra (bounds a b).low (bounds a b).high (bounds j i).high hl hh ha hb
    rw [l.1,l.2,h.2] at hv
    exact hv
  · have hv:=algebra (bounds a b).high (bounds a b).low (bounds j i).low hl hh ha hb
    rw [l.1,l.2,h.1] at hv
    exact hv
private theorem truncated {l r:Primitive} (hl:0 < l.den) (hr:0 < r.den) :
    ratio (r.highPlus*l.den+l.lowMinus*r.den-(r.highMinus*l.den+l.lowPlus*r.den))
      (l.den*r.den) = max 0 (upper r-lower l):=by
  let A:=r.highPlus*l.den+l.lowMinus*r.den
  let B:=r.highMinus*l.den+l.lowPlus*r.den
  have hl':(0:ℚ) < l.den:=by exact_mod_cast hl
  have hr':(0:ℚ) < r.den:=by exact_mod_cast hr
  have hd:(0:ℚ) < ((l.den*r.den:ℕ):ℚ):=Nat.cast_pos.mpr (Nat.mul_pos hl hr)
  have he:upper r-lower l = ((A:ℚ)-B)/((l.den*r.den:ℕ):ℚ):=by
    unfold upper lower A B
    push_cast
    field_simp
    ring
  rw [he]
  change ((A-B:ℕ):ℚ)/_ = _
  rcases le_total B A with h | h
  · rw [Nat.cast_sub h,max_eq_right (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hd.le)]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h)) hd.le)]
theorem cut_value {i j:ℕ} (hi:0 < i) (hij:i ≤ j) (k:ℕ) :
    ratio (cut i j k) (32*i) = abscissa (ratio j i) k:=by
  have hi':(0:ℚ) < i:=Nat.cast_pos.mpr hi
  unfold ratio cut abscissa
  rw [Nat.cast_add,Nat.cast_mul (j-i) k,Nat.cast_sub hij]
  push_cast
  field_simp
theorem mass_value {i j:ℕ} (hi:0 < i) (hij:i ≤ j) (k:ℕ) :
    0 < (angularPart i j k).2 ∧ value (angularPart i j k) = volume (ratio j i) k:=by
  have hd:0 < 32*i:=Nat.mul_pos (by decide) hi
  have h (s:ℕ):=prim_value hi hij hd (show 32*i ≤ cut i j s from Nat.le_add_right _ _)
  have hl:=h k
  have hr:=h (k+1)
  refine ⟨Nat.mul_pos hl.1 hr.1,?_⟩
  unfold value angularPart
  dsimp only
  rw [truncated hl.1 hr.1,hr.2.2,hl.2.1,cut_value hi hij,cut_value hi hij]
  rfl
end H1Tail.Sparse.Cost
end
/- H1WuSeedSample -/
section
namespace H1Tail.Sparse.Cost
def node (k:ℕ):ℚ:=(digit k:ℚ)/1000000000000000
def interp (x:ℚ):ℚ :=
  let z:=min 8 x
  let k:=min 1599 ⌊z*200⌋₊
  (k+1-z*200)*(node k/((k:ℚ)/200))+
    (z*200-k)*(node (k+1)/(((k:ℚ)+1)/200))
def factor (s H:ℚ) (j:ℕ):ℚ :=
  interp ((9999/10000)*((3*s-1)*H/abscissa H (j+1)-2))
private theorem floor_ratio (a:ℕ) {b:ℕ} (hb:0 < b):⌊ratio a b⌋₊ = a/b:=by
  have hb':(0:ℚ) < b:=by exact_mod_cast hb
  apply (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg _) hb'.le)).mpr
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_lt_iff₀ hb').mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
private theorem clip {a b:ℕ} (hb:0 < b) :
    min 8 (ratio a b/200)*200 = ratio (min (1600*b) a) b:=by
  have hb':(0:ℚ) < b:=by exact_mod_cast hb
  unfold ratio
  rw [min_mul_of_nonneg _ _ (by norm_num:(0:ℚ) ≤ 200),div_mul_cancel₀ _ (by norm_num),
    Nat.cast_min,Nat.cast_mul,Nat.cast_ofNat,← min_div_div_right hb'.le]
  rw [mul_div_cancel_right₀ _ hb'.ne']
  norm_num
private theorem sample_algebra {k z b:ℕ} (hk:0 < k) (hb:0 < b)
    (h₀:k*b ≤ z) (h₁:z ≤ (k+1)*b) :
    ratio (200*(((k+1)*b-z)*(k+1)*digit k+(z-k*b)*k*digit (k+1)))
      (1000000000000000*b*k*(k+1)) =
      (k+1-ratio z b)*(node k/((k:ℚ)/200))+
      (ratio z b-k)*(node (k+1)/(((k:ℚ)+1)/200)):=by
  have hk':(0:ℚ) < k:=by exact_mod_cast hk
  have hb':(0:ℚ) < b:=by exact_mod_cast hb
  unfold ratio node
  rw [Nat.cast_mul 200,Nat.cast_add,Nat.cast_mul _ (digit k),Nat.cast_mul _ (k+1),
    Nat.cast_sub h₁,Nat.cast_mul _ (digit (k+1)),Nat.cast_mul (z-k*b),Nat.cast_sub h₀]
  push_cast
  field_simp
theorem sample_value {a b:ℕ} (hb:0 < b) (ha:b ≤ a) :
    0 < (sample a b).2 ∧ value (sample a b) = interp (ratio a b/200):=by
  let z:=min (1600*b) a
  let k:=min 1599 (z/b)
  have hzb:b ≤ z:=by dsimp only [z]; omega
  have hk:0 < k:=lt_min (by decide) (Nat.div_pos hzb hb)
  have h₀:k*b ≤ z:=(Nat.mul_le_mul_right b (min_le_right _ _)).trans (Nat.div_mul_le_self z b)
  have h₁:z ≤ (k+1)*b:=by
    rcases le_total 1599 (z/b) with h | h
    · rw [show k = 1599 from min_eq_left h]
      exact min_le_left _ _
    · rw [show k = z/b from min_eq_right h]
      exact ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)).le
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb) hk) (Nat.succ_pos _),?_⟩
  unfold interp
  dsimp only
  rw [clip hb,floor_ratio _ hb]
  exact sample_algebra hk hb h₀ h₁
theorem density_value {i j k:ℕ} (hi:400 ≤ i) (hij:i ≤ j) (hk:k < 32) :
    0 < (density i j k).2 ∧ value (density i j k) = factor (ratio i 200) (ratio j i) k:=by
  let c:=cut i j (k+1)
  have hi₀:0 < i:=by omega
  have hc:0 < c:=by unfold c cut; omega
  have hmax:c ≤ 32*j:=by
    unfold c cut
    have h:=Nat.mul_le_mul_left (j-i) (show k+1 ≤ 32 by omega)
    omega
  have hmul:1000*c ≤ 32*j*(3*i-200):=by
    rw [mul_comm 1000]
    exact Nat.mul_le_mul hmax (by omega)
  have hb:0 < 10000*c:=by omega
  have h:=sample_value hb
    (show 10000*c ≤ 9999*(32*j*(3*i-200)-400*c) by omega)
  refine ⟨h.1,h.2.trans ?_⟩
  unfold factor
  rw [← cut_value hi₀ hij]
  apply congrArg interp
  have hi':(0:ℚ) < i:=by exact_mod_cast hi₀
  have hc':(0:ℚ) < c:=by exact_mod_cast hc
  change ratio _ _ / 200 = 9999/10000*((3*ratio i 200-1)*ratio j i/ratio c (32*i)-2)
  unfold ratio
  rw [Nat.cast_mul 9999,Nat.cast_sub (by omega:400*c ≤ 32*j*(3*i-200)),
    Nat.cast_mul (32*j),Nat.cast_sub (by omega:200 ≤ 3*i)]
  push_cast
  field_simp
  ring
end H1Tail.Sparse.Cost
end
/- H1WuFiniteGain -/
section
noncomputable section
namespace H1Tail.FiniteGain
variable {ι : Type*}
def pay (row:List (ι × ℝ)) (g:ι → ℝ):ℝ :=
  (row.map (fun p => p.2*g p.1)).sum
theorem pay_mono (row:List (ι × ℝ)) (hrow : ∀ p ∈ row,0 ≤ p.2)
    {g h:ι → ℝ} (hgh : ∀ i,g i ≤ h i):pay row g ≤ pay row h:=by
  induction row with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [pay,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (hgh _) (hrow p List.mem_cons_self))
      (ih (fun _ hp => hrow _ (List.mem_cons_of_mem _ hp)))
theorem pay_affine (row:List (ι × ℝ)) (g v:ι → ℝ) (c:ℝ) :
    pay row (fun j => g j+c*v j) = pay row g + c*pay row v:=by
  induction row with
  | nil => simp [pay]
  | cons p ps ih =>
    simp only [pay,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring
structure Policy (ι:Type*) where
  seed:ι → ℝ
  row:ι → List (ι × ℝ)
  nonneg : ∀ i, ∀ p ∈ row i,0 ≤ p.2
namespace Policy
def step (P:Policy ι) (g:ι → ℝ) (i:ι):ℝ :=
  max 0 (P.seed i + pay (P.row i) g)
def run (P:Policy ι):ℕ → ι → ℝ
  | 0 => fun _ => 0
  | n+1 => P.step (P.run n)
structure Certificate (P:Policy ι) (g v:ι → ℝ) (q:ℝ):Prop where
  q_nonneg:0 ≤ q
  v_nonneg : ∀ i,0 ≤ v i
  start : ∀ i,g i ≤ v i
  lower : ∀ i,g i ≤ P.step g i
  upper : ∀ i,pay (P.row i) v ≤ q*v i
theorem iterate_bound {P:Policy ι} {g v:ι → ℝ} {q:ℝ}
    (hc:P.Certificate g v q) (n:ℕ) (i:ι) :
    g i ≤ P.run n i + q^n*v i:=by
  induction n generalizing i with
  | zero => simpa only [run,pow_zero,one_mul,zero_add] using hc.start i
  | succ n ih =>
    have hf:=pay_mono (P.row i) (P.nonneg i) ih
    rw [pay_affine] at hf
    have ha:=mul_le_mul_of_nonneg_left (hc.upper i) (pow_nonneg hc.q_nonneg n)
    rw [← mul_assoc,← pow_succ] at ha
    refine (hc.lower i).trans ?_
    rw [run]
    unfold step
    apply max_le
    · exact add_nonneg (le_max_left _ _) (mul_nonneg (pow_nonneg hc.q_nonneg _) (hc.v_nonneg i))
    · linarith only [hf,ha,le_max_right (0:ℝ) (P.seed i+pay (P.row i) (P.run n))]
end Policy
end H1Tail.FiniteGain
end
end
/- H1WuSparseRows -/
section
noncomputable section
namespace H1Tail.Sparse
open H1Tail.FiniteGain
abbrev Node:=Bool × ℕ
abbrev Row:=List (Node × ℝ)
def read (p:Node):D:=if p.1 then U p.2 else L p.2
def val (n:ℕ):ℝ:=(n:ℝ)/1000000000000
def lo (d:D):=val d.1
def hi (d:D):ℝ:=(d.2:ℝ)/1000000
def trial (p:Node):=lo (read p)
def potential (p:Node):=hi (read p)
theorem every_spec {f:ℕ → Bool} {n:ℕ} (h:every f n = true) {i:ℕ} (hi:i < n) :
    f i = true:=by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1
private theorem down (w:ℕ) (a:D):lo (times w a) ≤ val w * lo a:=by
  have he:(((w*a.1)/unit:ℕ):ℝ)*(unit:ℝ) ≤ (w:ℝ)*a.1:=by
    exact_mod_cast Nat.div_mul_le_self (w*a.1) unit
  unfold unit at he
  push_cast at he
  unfold lo val times unit
  dsimp only
  linarith only [he]
private theorem up (w:ℕ) (a:D):val w * hi a ≤ hi (times w a):=by
  have h₀:w*a.2 ≤ (w*a.2+unit-1)/unit*unit:=by
    have hh:=Nat.mod_add_div (w*a.2+unit-1) unit
    have hh':=Nat.mod_lt (w*a.2+unit-1) (by decide:0 < unit)
    rw [mul_comm unit] at hh
    unfold unit at *
    omega
  have he:(w:ℝ)*a.2 ≤ (((w*a.2+unit-1)/unit:ℕ):ℝ)*(unit:ℝ):=by
    exact_mod_cast h₀
  unfold unit at he
  push_cast at he
  unfold hi val times unit
  dsimp only
  push_cast
  linarith only [he]
structure Covered (d:D) (r:Row):Prop where
  lower:lo d ≤ pay r trial
  upper:pay r potential ≤ hi d
  nonneg : ∀ p ∈ r,0 ≤ p.2
theorem empty:Covered (0,0) []:=by
  constructor <;> simp [lo,hi,val,pay]
private theorem lo_add (a b:D):lo (add a b) = lo a+lo b:=by
  simp [lo,val,add,add_div]
private theorem hi_add (a b:D):hi (add a b) = hi a+hi b:=by
  simp [hi,add,add_div]
theorem Covered.cons {d:D} {r:Row} (hr:Covered d r) (p:Node) (w:ℕ) :
    Covered (add (times w (read p)) d) ((p,val w)::r):=by
  constructor
  · rw [lo_add]
    exact add_le_add (down w _) hr.lower
  · rw [hi_add]
    exact add_le_add (up w _) hr.upper
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · exact hr.nonneg q hq
theorem Covered.parent {d:D} {r:Row} (hr:Covered d r) (j:ℕ) :
    Covered (add (U j) d) (((true,j),1)::r):=by
  constructor
  · rw [lo_add]
    change lo (U j)+lo d ≤ 1*lo (U j)+pay r trial
    rw [one_mul]
    exact add_le_add le_rfl hr.lower
  · rw [hi_add]
    change 1*hi (U j)+pay r potential ≤ hi (U j)+hi d
    rw [one_mul]
    exact add_le_add le_rfl hr.upper
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact zero_le_one
    · exact hr.nonneg q hq
def chenRow (r:List Panel):Row:=r.map fun p => ((false,p.1),val p.2)
theorem chen_cover (r:List Panel):Covered (eval r) (chenRow r):=by
  induction r with
  | nil => exact empty
  | cons p r ih => exact ih.cons (false,p.1) p.2
def buchstab (b:Bool):ℕ → Row
  | 0 => []
  | k+1 =>
    let i:=1400-(k+1)
    ((b,i-200+1),val (ordinary (i-200))) :: buchstab b k
theorem suffix_cover (f:ℕ → D) (b:Bool) {base:ℕ}
    (h : ∀ j,base ≤ j → j ≤ 1400 → suffix f (fun k => read (b,k)) j = true)
    {i:ℕ} (hlo:base ≤ i) (hhi:i ≤ 1400):Covered (f i) (buchstab b (1400-i)):=by
  suffices ∀ n, ∀ j,base ≤ j → j+n = 1400 → Covered (f j) (buchstab b n) by
    exact this _ _ hlo (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj htop
    have hz:=h j hj (by omega)
    have he:j = 1400:=by omega
    simp only [suffix,he,beq_self_eq_true,if_true,Bool.and_eq_true,beq_iff_eq] at hz
    have heq:f j = (0,0):=by rw [he]; exact Prod.ext hz.1 hz.2
    rw [heq]
    exact empty
  | succ n ih =>
    intro j hj htop
    have hz:=h j hj (by omega)
    have hj':j ≠ 1400:=by omega
    simp only [suffix,beq_iff_eq,hj',if_false,Bool.and_eq_true] at hz
    have heq:f j = add (times (ordinary (j-200)) (read (b,j-200+1))) (f (j+1)) :=
      Prod.ext hz.1 hz.2
    rw [heq,buchstab,show 1400-(n+1) = j by omega]
    exact (ih (j+1) (by omega) (by omega)).cons (b,j-200+1) (ordinary (j-200))
end H1Tail.Sparse
end
end
/- H1WuSeedValue -/
section
namespace H1Tail.Sparse.Cost
open Finset
def scaled (n:ℕ):ℚ:=ratio n unit
def exactFee (i j:ℕ):ℚ :=
  ratio j 200/(2*(44/75-2/1000000))*
    ∑ k ∈ range 32,factor (ratio i 200) (ratio j i) k*volume (ratio j i) k
theorem ceil_value (a:ℕ) {b:ℕ} (hb:0 < b):ratio a b ≤ (ceil a b:ℚ):=by
  have h:a ≤ ceil a b*b:=by
    have h₀:=Nat.mod_add_div (a+b-1) b
    have h₁:=Nat.mod_lt (a+b-1) hb
    rw [mul_comm b] at h₀
    unfold ceil
    omega
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast h)
theorem charge_value {i j k:ℕ} (hi:400 ≤ i) (hij:i ≤ j) (hk:k < 32) :
    factor (ratio i 200) (ratio j i) k*volume (ratio j i) k ≤ scaled (charge i j k):=by
  obtain ⟨hA,hEq⟩:=mass_value (by omega:0 < i) hij k
  obtain ⟨hD,hDq⟩:=density_value hi hij hk
  rw [← hEq,← hDq]
  let a:=density i j k
  let w:=angularPart i j k
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  apply (le_div_iff₀ hu).mpr
  refine le_trans ?_ (ceil_value (unit*w.1*a.1) (Nat.mul_pos hA hD))
  change value a * value w * (unit:ℚ) ≤ ratio (unit*w.1*a.1) (w.2*a.2)
  unfold value ratio
  push_cast
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
theorem charges_value (i j n:ℕ) :
    scaled (charges i j n) = ∑ k ∈ range n,scaled (charge i j k):=by
  induction n with
  | zero => simp [charges,scaled,ratio]
  | succ n ih =>
    rw [charges,sum_range_succ,← ih]
    simp only [scaled,ratio,Nat.cast_add,add_div]
theorem fee_value {i j:ℕ} (hi:400 ≤ i) (hij:i ≤ j) :
    exactFee i j ≤ scaled (fee i j):=by
  have h:(∑ k ∈ range 32,factor (ratio i 200) (ratio j i) k*volume (ratio j i) k) ≤
      scaled (charges i j 32):=by
    rw [charges_value]
    exact sum_le_sum (fun _ hk => charge_value hi hij (mem_range.mp hk))
  have h₀:0 ≤ ratio j 200/(2*(44/75-2/1000000)):=by
    unfold ratio
    exact div_nonneg (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left h h₀).trans ?_
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  apply (le_div_iff₀ hu).mpr
  refine le_trans ?_ (ceil_value (charges i j 32*j*1500000) (by decide:0 < 400*879997))
  unfold scaled ratio unit
  push_cast
  exact le_of_eq (by ring)
theorem base_value (j:ℕ):node j/2 ≤ scaled (base j):=by
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  apply (le_div_iff₀ hu).mpr
  refine le_trans ?_ (ceil_value (digit j*unit) (by decide:0 < 2000000000000000))
  unfold node ratio unit
  push_cast
  exact le_of_eq (by ring)
theorem action_seed {i:ℕ} (hi:i ≤ 586) :
    let m:=action i
    let j:=level m
    630 ≤ j ∧ j ≤ 770 ∧ 400*m < j*(m-200) ∧ first m j ≤ j-200 ∧
      scaled (seed m) ≤ 1-node j/2 + scaled (ordinaryPart m j)-exactFee m j:=by
  intro m j
  have he:m = 464+2*((m-464)/2):=by unfold m action; omega
  have hk:(m-464)/2 < 62:=by unfold m action; omega
  have ht:test m = true:=by rw [he]; exact every_spec seeds_paid hk
  have hc:checkC m = true:=by rw [he]; exact every_spec checksC hk
  simp only [test,decide_eq_true_eq] at ht
  simp only [checkC,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩:=hc
  refine ⟨ha,hb,hc,hd,?_⟩
  have hm:464 ≤ m ∧ m ≤ 586:=by unfold m action; omega
  have hL:m ≤ j:=hm.2.trans ((by decide:586 ≤ 630).trans ha)
  have hi':400 ≤ m:=by omega
  have hraw:(seed m:ℚ)+base j+fee m j ≤ (unit:ℚ)+ordinaryPart m j:=by exact_mod_cast ht
  have hh:scaled (seed m)+scaled (base j)+scaled (fee m j) ≤ 1+scaled (ordinaryPart m j):=by
    unfold scaled ratio
    unfold unit at hraw ⊢
    push_cast at hraw ⊢
    linarith only [hraw]
  linarith only [hh,base_value j,fee_value hi' hL]
end H1Tail.Sparse.Cost
end
/- H1WuSeedPanels -/
section
namespace H1Tail.Sparse.Cost
open Finset
def short (x:ℚ):=series 2 ((x-1)/(x+1))
def pt (k:ℕ):=ratio k 200
def start (i j:ℕ):=pt j - ratio j i
def cr (S a b:ℚ):=b*(S-a)/(a*(S-b))
theorem scaled_add (a b:ℕ):scaled (a+b) = scaled a + scaled b:=by
  simp only [scaled,ratio,Nat.cast_add,add_div]
theorem scaled_nonneg (a:ℕ):0 ≤ scaled a :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem div_lower {a b:ℕ} (hb:0 < b):((a/b:ℕ):ℚ) ≤ ratio a b :=
  (le_div_iff₀ (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)
private theorem two_terms (p q:ℕ) (hq:0 < q) :
    ratio (unit*p*(3*q*q+p*p)) (3*q*q*q) / (unit:ℚ) = series 2 (ratio p q)/2:=by
  have hq':(0:ℚ) < q:=by exact_mod_cast hq
  simp only [series,Finset.sum_range_succ,Finset.sum_range_zero,ratio,unit]
  norm_num
  field_simp
theorem part_value {a b:ℕ} (ha:0 < a) (hab:a ≤ b) :
    scaled (part a b) ≤ short (ratio b a)/2:=by
  unfold short
  rw [← ratio_sub ha hab,← two_terms _ _ (by omega:0 < b+a)]
  exact div_le_div_of_nonneg_right (div_lower (by positivity)) (Nat.cast_nonneg _)
theorem ordinary_value {a:ℕ} (ha:0 < a) :
    scaled (ordinary a) ≤ short (ratio (a+1) a):=by
  have ha':(0:ℚ) < a:=by exact_mod_cast ha
  have hq:0 < 2*a+1:=by omega
  unfold short
  rw [← ratio_sub ha (Nat.le_succ a),show a+1-a = 1 by omega,show a+1+a = 2*a+1 by omega]
  refine (div_le_div_of_nonneg_right (div_lower
    (a:=2*unit*(3*(2*a+1)*(2*a+1)+1)) (b:=3*(2*a+1)*(2*a+1)*(2*a+1))
    (by positivity)) (Nat.cast_nonneg (unit:ℕ):(0:ℚ) ≤ unit)).trans_eq ?_
  simp only [series,Finset.sum_range_succ,Finset.sum_range_zero,ratio,unit]
  norm_num
  field_simp
  ring
theorem panel_value (a b k w:ℕ) :
    scaled (panelValue a b k w) ≤
      scaled w*((scaled (logFloor a b)+scaled (logFloor (k-200) 200))/2):=by
  refine (div_le_div_of_nonneg_right (div_lower (b:=2*unit) (by decide))
    (Nat.cast_nonneg (unit:ℕ):(0:ℚ) ≤ unit)).trans_eq ?_
  unfold scaled ratio unit
  push_cast
  ring
theorem pt_mono:StrictMono pt:=by
  intro a b h
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
theorem pt_sub {k:ℕ} (h:200 ≤ k):pt (k-200) = pt k-1:=by
  unfold pt ratio
  rw [Nat.cast_sub h]
  push_cast
  ring
set_option maxRecDepth 4096 in
theorem initial_value {i j:ℕ} (hi:400 ≤ i) (hij:400*i < j*(i-200)) :
    2 < start i j ∧ start i j < pt (first i j) ∧
    ratio (j*(i-200)-200*i) (200*i) = start i j-1:=by
  have h₀:0 < i:=by omega
  have h₁:(0:ℚ) < i:=Nat.cast_pos.mpr h₀
  have he:start i j = (↑(j*(i-200):ℕ):ℚ)/(200*i):=by
    unfold start pt ratio
    rw [Nat.cast_mul,Nat.cast_sub (show 200 ≤ i by omega)]
    push_cast
    field_simp
  rw [he]
  refine ⟨(lt_div_iff₀ (by positivity)).mpr ?_,?_,?_⟩
  · rw [← mul_assoc]
    have hm:(2:ℚ)*200=400:=by norm_num
    rw [hm]
    exact_mod_cast hij
  · have h:j*(i-200) < first i j*i :=
      (Nat.div_lt_iff_lt_mul h₀).mp (Nat.lt_succ_self _)
    unfold pt ratio
    rw [Nat.cast_ofNat,mul_comm (200:ℚ),← div_div]
    apply div_lt_div_of_pos_right _ (by norm_num)
    exact (div_lt_iff₀ h₁).mpr (by exact_mod_cast h)
  · unfold ratio
    rw [Nat.cast_sub (by omega:200*i ≤ j*(i-200)),Nat.cast_mul 200,Nat.cast_ofNat,
      sub_div,div_self (by positivity)]
theorem regular_ratio {k j:ℕ} (hk:400 ≤ k) (hkj:k+1 < j) :
    0 < k*(j-k-1) ∧ k*(j-k-1) ≤ (k+1)*(j-k) ∧
    ratio ((k+1)*(j-k)) (k*(j-k-1)) = cr (pt j) (pt k) (pt (k+1)):=by
  refine ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_le_mul (by omega) (by omega),?_⟩
  have hk':(0:ℚ) < k:=Nat.cast_pos.mpr (by omega)
  have hj':(k:ℚ)+1 < j:=by exact_mod_cast hkj
  have hh:0 < (j:ℚ)-k-1:=by linarith
  unfold cr pt ratio
  rw [Nat.cast_mul (k+1),Nat.cast_mul k,Nat.cast_sub (by omega:1 ≤ j-k),
    Nat.cast_sub (by omega:k ≤ j)]
  push_cast
  have hz:(0:ℚ) < (j:ℚ)/200-((k:ℚ)+1)/200:=by linarith only [hj']
  apply (div_eq_div_iff (mul_pos hk' hh).ne'
    (mul_pos (div_pos hk' (by norm_num)) hz).ne').mpr
  ring
theorem initial_ratio {i j:ℕ} (hi:400 ≤ i) (hij:400*i < j*(i-200))
    (hj:first i j ≤ j-200) (hj':630 ≤ j) :
    let m:=first i j
    0 < j*(i-200)*(j-m) ∧ j*(i-200)*(j-m) ≤ m*(j*200) ∧
    ratio (m*(j*200)) (j*(i-200)*(j-m)) = cr (pt j) (start i j) (pt m):=by
  intro m
  have hm:m < j:=by unfold m; omega
  have hp:0 < j*(i-200)*(j-m):=Nat.mul_pos (by omega) (by omega)
  have hlt:j*(i-200) < m*i :=
    (Nat.div_lt_iff_lt_mul (by omega:0 < i)).mp (Nat.lt_succ_self _)
  refine ⟨hp,?_,?_⟩
  · have hh:=Nat.mul_le_mul_right j hlt.le
    rw [Nat.mul_sub_left_distrib,Nat.sub_le_iff_le_add]
    have he:j*i = j*(i-200)+j*200:=by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    nlinarith only [hh,congrArg (m*·) he]
  · have hi':(0:ℚ) < i:=Nat.cast_pos.mpr (by omega)
    have hj₀:(0:ℚ) < j:=Nat.cast_pos.mpr (by omega)
    have hm':(m:ℚ) < j:=Nat.cast_lt.mpr hm
    have ht:200 < (i:ℚ):=by exact_mod_cast (show 200 < i by omega)
    unfold cr start pt ratio
    rw [Nat.cast_mul (j*(i-200)),Nat.cast_mul j (i-200),Nat.cast_sub (by omega:200 ≤ i),
      Nat.cast_sub hm.le]
    push_cast
    field_simp
    ring
end H1Tail.Sparse.Cost
end
/- H1BTypeIIFullLevelWuGridPanels -/
section
noncomputable section
open MeasureTheory Set
open scoped Interval
namespace H1Tail.WuGrid
inductive CertifiedPanels (unit:ℤ) (sample:ℕ → ℝ) (kernel:ℝ → ℝ) :
    ℝ → ℝ → Panels → Prop
  | nil (a:ℝ):CertifiedPanels unit sample kernel a a []
  | cons {a b:ℝ} {p:ℕ × ℕ} {panels:Panels}
      (hOrder:a ≤ sample p.1)
      (hMass:(p.2:ℝ)/(unit:ℝ) ≤ ∫ u in a..sample p.1,kernel u)
      (hRest:CertifiedPanels unit sample kernel (sample p.1) b panels) :
      CertifiedPanels unit sample kernel a b (p::panels)
end H1Tail.WuGrid
end
end
/- H1WuRealCell -/
section
noncomputable section
open Finset Real MeasureTheory Set H1Tail.WuGrid
open scoped Interval
namespace H1Tail.Sparse.Cost
theorem interval_eq (x:ℚ):interval x = rationalLogBounds 9 x:=by rfl
theorem node_eq (i:ℕ):node i = Fixed.qNode i:=by rfl
theorem fee_eq {i:ℕ} (hi:0 < i) (j:ℕ) :
    exactFee i j = Fixed.fee 9 (pt i) (pt j):=by
  have he:pt j / pt i = ratio j i:=by
    have h:(0:ℚ) < i:=Nat.cast_pos.mpr hi
    unfold pt ratio
    field_simp
  unfold Fixed.fee
  rw [he]
  rfl
theorem log_floor_real {a b:ℕ} {x:ℚ} (hb:0 < b) (hx:1 ≤ x) (he:ratio a b = x) :
    (scaled (logFloor a b):ℝ) ≤ log (x:ℝ):=by
  have h:b ≤ a:=by
    rw [← he] at hx
    exact_mod_cast (one_le_div (Nat.cast_pos.mpr hb:(0:ℚ) < b)).mp hx
  have hv:=floor_value hb h
  rw [he,interval_eq] at hv
  exact (Rat.cast_le.mpr hv).trans (rationalLogBounds_valid 9 hx).1
theorem short_real {x:ℚ} (hx:1 ≤ x):(short x:ℝ) ≤ log (x:ℝ) :=
  (rationalLogBounds_valid 2 hx).1
theorem regular_real {k:ℕ} (hk:0 < k) :
    (scaled (ordinary k):ℝ) ≤ ∫ t in (pt k:ℝ)..(pt (k+1):ℝ),(1:ℝ)/t:=by
  have h₀:0 < pt k:=div_pos (Nat.cast_pos.mpr hk) (by norm_num)
  have h₁:pt k ≤ pt (k+1):=pt_mono.monotone (Nat.le_succ k)
  have he:ratio (k+1) k = pt (k+1)/pt k:=by
    unfold pt ratio
    have h:(0:ℚ) < k:=by exact_mod_cast hk
    field_simp
  have hh:=ordinary_value hk
  rw [he] at hh
  rw [buchstab_panel_mass (by exact_mod_cast h₀) (by exact_mod_cast h₁),← Rat.cast_div]
  exact (Rat.cast_le.mpr hh).trans (short_real ((one_le_div h₀).mpr h₁))
theorem mass_real {S a b:ℚ} {w:ℕ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S)
    (hw:scaled w ≤ short (cr S a b)/2) :
    (scaled w:ℝ) ≤ log ((b:ℝ)*(S-a)/((a:ℝ)*(S-b)))/2:=by
  have ha':0 < a:=by linarith
  have hcr:1 ≤ cr S a b:=by
    apply (one_le_div (mul_pos ha' (sub_pos.mpr hb))).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) ((ha'.trans_le hab).trans hb).le]
  have h:=short_real hcr
  unfold cr at h
  push_cast at h
  refine (Rat.cast_le.mpr hw).trans ?_
  rw [Rat.cast_div,Rat.cast_ofNat]
  exact div_le_div_of_nonneg_right h (by norm_num)
theorem ordinary_cell {S a:ℚ} {k w r d:ℕ} (ha:2 ≤ a) (hab:a ≤ pt k)
    (hb:pt k < S) (hS:S ≤ 4) (hd:0 < d) (he:ratio r d = a-1)
    (hw:scaled w ≤ short (cr S a (pt k))/2) :
    (scaled (panelValue r d k w):ℝ) ≤
      ∫ t in (a:ℝ)..(pt k:ℝ),Fixed.kernel S t*log (t-1):=by
  have hk:200 ≤ k:=by
    apply pt_mono.le_iff_le.mp
    exact (show pt 200 ≤ 2 by norm_num [pt,ratio]).trans (ha.trans hab)
  have h₁:=log_floor_real hd (by linarith:1 ≤ a-1) he
  have h₂:=log_floor_real (by decide:0 < 200) (by linarith:1 ≤ pt k-1) (pt_sub hk)
  push_cast at h₁ h₂
  have hlow:(0:ℝ) ≤ scaled (logFloor r d):=by exact_mod_cast scaled_nonneg _
  have hupp:(0:ℝ) ≤ scaled (logFloor (k-200) 200):=by exact_mod_cast scaled_nonneg _
  have hmass:=mass_real ha hab hb hw
  have hw₀:(0:ℝ) ≤ scaled w:=by exact_mod_cast scaled_nonneg w
  have hp:(scaled (panelValue r d k w):ℝ) ≤
      ((scaled w*((scaled (logFloor r d)+scaled (logFloor (k-200) 200))/2):ℚ):ℝ) :=
    Rat.cast_le.mpr (panel_value r d k w)
  push_cast at hp
  refine hp.trans (le_trans ?_ (Fixed.log_panel
    (by exact_mod_cast ha:(2:ℝ) ≤ a) (by exact_mod_cast hab:(a:ℝ) ≤ pt k)
    (by exact_mod_cast hb:(pt k:ℝ) < S) (by exact_mod_cast hS)))
  exact mul_le_mul hmass (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num))
    (div_nonneg (add_nonneg hlow hupp) (by norm_num)) (hw₀.trans hmass)
end H1Tail.Sparse.Cost
end
end
/- H1WuSparsePolicy -/
section
noncomputable section
namespace H1Tail.Sparse
open H1Tail.FiniteGain
structure Valid (a:D) (s:ℕ) (r:Row):Prop where
  nonneg : ∀ p ∈ r,0 ≤ p.2
  start:lo a ≤ hi a
  lower:lo a ≤ val s+pay r trial
  upper:pay r potential ≤ 93/100*hi a
theorem Covered.valid {a b:D} {s:ℕ} {r:Row}
    (hc:Covered b r) (h:fits a b s = true):Valid a s r:=by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩:=h
  refine ⟨hc.nonneg,?_,?_,?_⟩
  · have h':(a.1:ℝ)*1000000 ≤ (a.2:ℝ)*1000000000000:=by
      unfold scale unit at h₁
      exact_mod_cast h₁
    unfold lo val hi
    linarith only [h']
  · have h':(a.1:ℝ) ≤ (s:ℝ)+b.1:=by exact_mod_cast h₂
    refine le_trans ?_ (add_le_add le_rfl hc.lower)
    unfold lo val
    linarith only [h']
  · have h':100*(b.2:ℝ) ≤ 93*(a.2:ℝ):=by exact_mod_cast h₃
    refine hc.upper.trans ?_
    unfold hi
    linarith only [h']
theorem Valid.transport {a b:D} {s:ℕ} {r:Row} (h:Valid b s r)
    (hd:dominates a b = true):Valid a s r:=by
  simp only [dominates,Bool.and_eq_true,decide_eq_true_eq] at hd
  have hl:lo a ≤ lo b:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hd.1) (by norm_num)
  have hh:hi b ≤ hi a:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hd.2) (by norm_num)
  exact ⟨h.nonneg,hl.trans (h.start.trans hh),hl.trans h.lower,
    h.upper.trans (mul_le_mul_of_nonneg_left hh (by norm_num))⟩
theorem goodU {i:ℕ} (h₁:600 ≤ i) (h₂:i ≤ 1400) :
    fits (U i) (BU i) 0 = true ∧ suffix BU L i = true:=by
  have hh:=every_spec checksU (show i < 1401 by omega)
  simpa only [checkU,if_neg (show ¬i < 200 by omega),if_neg (show ¬i ≤ 586 by omega),
    if_neg (show ¬i < 600 by omega),Bool.and_eq_true] using hh
theorem goodL {i:ℕ} (h₁:400 ≤ i) (h₂:i ≤ 1400) :
    fits (L i) (BL i) 0 = true ∧ suffix BL U i = true:=by
  have hh:=every_spec checksL (show i < 1401 by omega)
  simpa only [checkL,if_neg (show ¬i < 400 by omega),Bool.and_eq_true] using hh
theorem validU {i:ℕ} (h₁:600 ≤ i) (h₂:i ≤ 1400) :
    Valid (U i) 0 (buchstab false (1400-i)):=by
  have hc:=suffix_cover BU false (fun _ a b => (goodU a b).2) h₁ h₂
  exact hc.valid (goodU h₁ h₂).1
theorem validL {i:ℕ} (h₁:400 ≤ i) (h₂:i ≤ 1400) :
    Valid (L i) 0 (buchstab true (1400-i)):=by
  have hc:=suffix_cover BL true (fun _ a b => (goodL a b).2) h₁ h₂
  exact hc.valid (goodL h₁ h₂).1
def switchedRow (j:ℕ):Row:=((true,level j),1)::chenRow (panels j)
theorem goodC {i:ℕ} (hi:i ≤ 586):checkC (action i) = true:=by
  have h₀:action i = 464+2*((action i-464)/2):=by unfold action; omega
  have h₁:(action i-464)/2 < 62:=by unfold action; omega
  have h:=every_spec checksC h₁
  rw [h₀]
  exact h
theorem validC {i:ℕ} (hlo:200 ≤ i) (hi:i ≤ 586) :
    Valid (U i) (seed (action i)) (switchedRow (action i)):=by
  have h:=goodC hi
  simp only [checkC,Bool.and_eq_true] at h
  have hd:=every_spec checksU (show i < 1401 by omega)
  rw [checkU,if_neg (by omega : ¬i < 200),if_pos hi] at hd
  exact (((chen_cover (panels (action i))).parent _).valid h.2).transport hd
def rowU (i:ℕ):Row :=
  if i ≤ 586 then switchedRow (action i) else buchstab false (1400-max 600 i)
def seedU (i:ℕ):=if i ≤ 586 then seed (action i) else 0
theorem valid_upper {i:ℕ} (hlo:200 ≤ i) (hi:i ≤ 1400) :
    Valid (U i) (seedU i) (rowU i):=by
  unfold seedU rowU
  by_cases hh:i ≤ 586
  · rw [if_pos hh,if_pos hh]
    exact validC hlo hh
  rw [if_neg hh,if_neg hh]
  by_cases h:i < 600
  · have hd:=every_spec checksU (show i < 1401 by omega)
    rw [checkU,if_neg (by omega : ¬i < 200),if_neg hh,if_pos h] at hd
    rw [max_eq_left h.le]
    exact (validU le_rfl (by decide:600 ≤ 1400)).transport hd
  rw [max_eq_right (le_of_not_gt h)]
  exact validU (by omega) hi
def slotU (i:ℕ):=max 200 (min 1400 i)
def slotL (i:ℕ):=max 400 (min 1400 i)
def rowOf (p:Node):Row :=
  if p.1 then rowU (slotU p.2) else buchstab true (1400-slotL p.2)
def seedOf (p:Node):ℕ:=if p.1 then seedU (slotU p.2) else 0
theorem valid (p:Node):Valid (read p) (seedOf p) (rowOf p):=by
  rcases p with ⟨b,i⟩
  cases b
  · have he:L i = L (slotL i):=by
      unfold L slotL
      apply congrArg (slot rawL)
      omega
    change Valid (L i) 0 (buchstab true (1400-slotL i))
    rw [he]
    exact validL (le_max_left _ _) (max_le (by decide) (min_le_left _ _))
  · have he:U i = U (slotU i):=by
      unfold U slotU
      apply congrArg (slot rawU)
      omega
    change Valid (U i) (seedU (slotU i)) (rowU (slotU i))
    rw [he]
    exact valid_upper (le_max_left _ _) (max_le (by decide) (min_le_left _ _))
def policy:Policy Node where
  seed p:=val (seedOf p)
  row:=rowOf
  nonneg p:=(valid p).nonneg
theorem certificate:policy.Certificate trial potential (93/100) where
  q_nonneg:=by norm_num
  v_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  start p:=(valid p).start
  lower p:=(valid p).lower.trans (le_max_right _ _)
  upper p:=(valid p).upper
end H1Tail.Sparse
end
end
/- H1WuRealSeed -/
section
noncomputable section
open Finset Real MeasureTheory Set H1Tail.WuGrid
open scoped Interval
namespace H1Tail.Sparse.Cost
def time (k:ℕ):ℝ:=pt k
def ordinaryIntegrand (S t:ℝ):=Fixed.kernel S t * log (t-1)
private theorem ready {a b S:ℝ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S) :
    IntervalIntegrable (ordinaryIntegrand S) MeasureTheory.volume a b:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.mul
  · unfold Fixed.kernel
    refine continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)) ?_
    intro t ht
    exact (mul_pos (by linarith only [ha,ht.1]:0 < 2*t) (sub_pos.mpr (ht.2.trans_lt hb))).ne'
  · exact (continuousOn_id.sub continuousOn_const).log
      (fun t ht => (show 0 < t-1 by linarith only [ht.1,ha]).ne')
private theorem glued {S a b c z w:ℚ}
    (ha:2 ≤ a) (hab:a ≤ b) (hbc:b ≤ c) (hc:c < S)
    (h₀:(z:ℝ) ≤ ∫ t in (a:ℝ)..(b:ℝ),ordinaryIntegrand S t)
    (h₁:(w:ℝ) ≤ ∫ t in (b:ℝ)..(c:ℝ),ordinaryIntegrand S t) :
    ((z+w:ℚ):ℝ) ≤ ∫ t in (a:ℝ)..(c:ℝ),ordinaryIntegrand S t:=by
  have hl:=ready (by exact_mod_cast ha:(2:ℝ) ≤ a)
    (by exact_mod_cast hab:(a:ℝ) ≤ b) (by exact_mod_cast hbc.trans_lt hc:(b:ℝ) < S)
  have hr:=ready (by exact_mod_cast ha.trans hab:(2:ℝ) ≤ b)
    (by exact_mod_cast hbc:(b:ℝ) ≤ c) (by exact_mod_cast hc:(c:ℝ) < S)
  rw [Rat.cast_add,← intervalIntegral.integral_add_adjacent_intervals hl hr]
  exact add_le_add h₀ h₁
theorem weight_real {w:ℕ} {S a b:ℚ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S)
    (hw:scaled w ≤ short (cr S a b)/2) :
    (w:ℝ)/((1000000000000:ℤ):ℝ) ≤ ∫ t in (a:ℝ)..(b:ℝ),Fixed.kernel S t:=by
  have ha':(2:ℝ) ≤ a:=by exact_mod_cast ha
  unfold Fixed.kernel
  rw [twoThreshold_panel_mass (by linarith) (by exact_mod_cast hab) (by exact_mod_cast hb)]
  have h:=mass_real ha hab hb hw
  simpa only [scaled,ratio,unit,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat,Int.cast_ofNat] using h
def Good (S a b:ℚ) (rows:List Panel) (cost:ℕ):Prop :=
  CertifiedPanels 1000000000000 time (Fixed.kernel S) a b rows ∧
  (scaled cost:ℝ) ≤ ∫ t in (a:ℝ)..(b:ℝ),ordinaryIntegrand S t
private theorem Good.prepend {S a b:ℚ} {rows:List Panel} {cost k w r d:ℕ}
    (g:Good S (pt k) b rows cost) (ha:2 ≤ a) (hak:a ≤ pt k)
    (hkb:pt k ≤ b) (hb:b < S) (hS:S ≤ 4)
    (hd:0 < d) (he:ratio r d = a-1) (hw:scaled w ≤ short (cr S a (pt k))/2) :
    Good S a b ((k,w)::rows) (panelValue r d k w+cost):=by
  constructor
  · exact CertifiedPanels.cons (Rat.cast_le.mpr hak)
      (weight_real ha hak (hkb.trans_lt hb) hw) g.1
  · rw [scaled_add]
    exact glued ha hak hkb hb (ordinary_cell ha hak (hkb.trans_lt hb) hS hd he hw) g.2
theorem regular_blocks {j n:ℕ} (hj:j ≤ 800) (hn:400+n ≤ j-200) :
    Good (pt j) (pt (j-200-n)) (pt (j-200)) (rest j n) (acc (rest j n)):=by
  have hS:pt j ≤ 4:=(pt_mono.monotone hj).trans (by norm_num [pt,ratio])
  have hb:=pt_mono (show j-200 < j by omega)
  induction n with
  | zero =>
    rw [Nat.sub_zero,rest,acc]
    exact ⟨CertifiedPanels.nil _, by simp [scaled,ratio]⟩
  | succ n ih =>
    let a:=j-200-(n+1)
    have ha:400 ≤ a:=by unfold a; omega
    have ha':2 ≤ pt a:=(show 2 ≤ pt 400 by norm_num [pt,ratio]).trans (pt_mono.monotone ha)
    have hk:a+1 = j-200-n:=by unfold a; omega
    have hprev:=ih (by omega)
    rw [← hk] at hprev
    obtain ⟨hp,hle,he⟩:=regular_ratio ha (show a+1 < j by omega)
    have hw:=part_value hp hle
    rw [he] at hw
    rw [rest]
    rw [acc]
    have hsub:ratio (a+1-201) 200 = pt a-1:=by
      rw [show a+1-201 = a-200 by omega]
      exact pt_sub (by omega)
    exact hprev.prepend ha' (pt_mono.monotone (Nat.le_succ a))
      (pt_mono.monotone (by omega)) hb hS (by decide:0 < 200) hsub hw
theorem full_blocks {i j:ℕ} (hi:400 ≤ i) (hj:630 ≤ j) (hj':j ≤ 770)
    (hij:400*i < j*(i-200)) (hfirst:first i j ≤ j-200) :
    Good (pt j) (start i j) (pt (j-200))
      ((first i j,firstWeight i j)::rest j (j-200-first i j)) (ordinaryPart i j):=by
  obtain ⟨ha,hb,he⟩:=initial_value hi hij
  have hm:400 ≤ first i j:=pt_mono.le_iff_le.mp
    ((by norm_num [pt,ratio]:pt 400 ≤ 2).trans (ha.trans hb).le)
  have hrest:=regular_blocks (n:=j-200-first i j) (by omega:j ≤ 800) (by omega)
  rw [show j-200-(j-200-first i j) = first i j by omega] at hrest
  obtain ⟨hp,hle,hcr⟩:=initial_ratio hi hij hfirst hj
  have hw:=part_value hp hle
  rw [hcr] at hw
  exact hrest.prepend ha.le hb.le (pt_mono.monotone hfirst) (pt_mono (by omega))
    ((pt_mono.monotone (show j ≤ 800 by omega)).trans (by norm_num [pt,ratio]))
    (by omega:0 < 200*i) he hw
theorem real_seed {i:ℕ} (hi:i ≤ 586) :
    let m:=action i
    let j:=level m
    let S:=time j
    let a:=(start m j:ℝ)
    CertifiedPanels 1000000000000 time (Fixed.kernel S) a (S-1) (panels m) ∧
    (scaled (seed m):ℝ) ≤ 1-upperSieveScaled S/2 +
      (∫ t in a..(S-1),ordinaryIntegrand S t) - (Fixed.fee 9 (pt m) (pt j):ℝ):=by
  intro m j S a
  obtain ⟨hj,hj',hij,hfirst,hs⟩:=action_seed hi
  have hmin:200 ≤ j:=(by decide:200 ≤ 630).trans hj
  have hmax:j ≤ 1600:=hj'.trans (by decide:770 ≤ 1600)
  have hm:400 ≤ m:=by unfold m action; omega
  have hg:=full_blocks hm hj hj' hij hfirst
  have hu:upperSieveScaled S ≤ (node j:ℝ):=by
    have h:=Fixed.node_upper (k:=j) hmin hmax
    simpa only [S,time,pt,ratio,node_eq,Fixed.qNode,Fixed.node,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat] using h
  have ht:(pt (j-200):ℝ) = S-1:=by
    rw [pt_sub hmin,Rat.cast_sub,Rat.cast_one]
    rfl
  obtain ⟨hcert,hint⟩:=hg
  rw [ht] at hcert hint
  have hs':(scaled (seed m):ℝ) ≤
      ((1-node j/2+scaled (ordinaryPart m j)-exactFee m j:ℚ):ℝ):=Rat.cast_le.mpr hs
  rw [fee_eq (by omega:0 < m)] at hs'
  push_cast at hs'
  refine ⟨hcert,?_⟩
  exact hs'.trans (sub_le_sub (add_le_add (sub_le_sub le_rfl
    (div_le_div_of_nonneg_right hu (by norm_num))) hint) le_rfl)
end H1Tail.Sparse.Cost
end
end
/- H1WuPhysicalChen -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer H1AWu TwinH2 TwinH2.Iwaniec
open H1Tail H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.FiniteGain
open scoped Topology Interval
namespace H1Tail.Sparse
open Cost
theorem run_nonneg (n:ℕ) (p:Node):0 ≤ policy.run n p:=by
  cases n with
  | zero => exact le_rfl
  | succ _ => exact le_max_left _ _
private theorem row_nonneg (r:Row) (h : ∀ p ∈ r,0 ≤ p.2) (n:ℕ) :
    0 ≤ pay r (policy.run n):=by
  have hz:=pay_mono r h (run_nonneg n)
  simpa [pay] using hz
theorem action_eq {i:ℕ} (hlo:200 ≤ i) (hi:i ≤ 586) (n:ℕ) :
    let m:=action i
    policy.run (n+1) (true,i) = (scaled (seed m):ℝ)+
      (policy.run n (true,level m)+pay (chenRow (panels m)) (policy.run n)):=by
  intro m
  have hs:slotU i = i:=by unfold slotU; omega
  have he:policy.row (true,i) = switchedRow m:=by
    change rowU (slotU i) = _
    rw [hs,rowU,if_pos hi]
  have hd:policy.seed (true,i) = (scaled (seed m):ℝ):=by
    change val (seedU (slotU i)) = _
    rw [hs,seedU,if_pos hi]
    simp only [val,scaled,ratio,unit,Rat.cast_div,Rat.cast_natCast,Nat.cast_ofNat,Rat.cast_ofNat,m]
  have hp:=row_nonneg _ (policy.nonneg (true,i)) n
  rw [Policy.run,Policy.step,hd,max_eq_right (add_nonneg
    (by exact_mod_cast scaled_nonneg (seed m)) hp),he]
  simp only [switchedRow,pay,List.map_cons,List.sum_cons,one_mul]
theorem selected_parameters {i:ℕ} (hi:i ≤ 586) :
    9/4 ≤ pt (action i) ∧ pt (action i) ≤ pt (level (action i)) ∧
      pt (level (action i)) ≤ 4:=by
  have h:464 ≤ action i ∧ action i ≤ 586:=by unfold action; omega
  have h':=action_seed hi
  exact ⟨(show 9/4 ≤ pt 464 by norm_num [pt,ratio]).trans (pt_mono.monotone h.1),
    pt_mono.monotone (h.2.trans ((by decide:586 ≤ 630).trans h'.1)),
    (pt_mono.monotone h'.2.1).trans (by norm_num [pt,ratio])⟩
end H1Tail.Sparse
end
end
/- H1WuPhysicalDelay -/
section
noncomputable section
open Real Filter H1Tail.WuGrid H1Tail.FiniteGain H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Interval Topology
namespace H1Tail.Flow
def firstIndex (u:Bool):ℕ:=if u then 200 else 400
def delayIndex (u:Bool):ℕ:=if u then 600 else 400
theorem time_eq (i:ℕ):time i = (i:ℝ)/200:=by
  simp only [time,pt,ratio,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Nat.cast_ofNat]
theorem time_mono:StrictMono time:=fun _ _ h => Rat.cast_lt.mpr (pt_mono h)
theorem time_bounds {u:Bool} {i:ℕ} (hl:firstIndex u ≤ i) (hh:i ≤ 1400) :
    floorTime u ≤ time i ∧ time i ≤ 7:=by
  refine ⟨le_trans ?_ (time_mono.monotone hl),(time_mono.monotone hh).trans ?_⟩
  · cases u <;> norm_num [firstIndex,floorTime,time_eq]
  · norm_num [time_eq]
theorem time_prev {i:ℕ} (h:200 ≤ i):time (i-200)+1 = time i:=by
  rw [time_eq,time_eq,Nat.cast_sub h]
  push_cast
  ring
namespace State
private theorem pay_pos (r:Row) (hr : ∀ p ∈ r,0 ≤ p.2) (n:ℕ) :
    0 ≤ pay r (policy.run n):=by
  simpa [pay] using pay_mono r hr (run_nonneg n)
theorem delay_value {u:Bool} {i:ℕ} (hi:delayIndex u ≤ i) (hi':i ≤ 1400)
    (n:ℕ) :
    policy.run (n+1) (u,i) = pay (buchstab (!u) (1400-i)) (policy.run n):=by
  have hseed:policy.seed (u,i) = 0:=by
    change val (seedOf (u,i)) = 0
    cases u
    · simp [seedOf,Sparse.val]
    · have h:600 ≤ i:=hi
      have hslot:slotU i = i:=by unfold slotU; omega
      simp only [seedOf,if_true,hslot,seedU,if_neg (by omega : ¬i ≤ 586),Sparse.val,Nat.cast_zero,zero_div]
  have hrow:policy.row (u,i) = buchstab (!u) (1400-i):=by
    change rowOf (u,i) = _
    cases u
    · have h:400 ≤ i:=hi
      have hslot:slotL i = i:=by unfold slotL; omega
      simp only [rowOf,Bool.false_eq_true,if_false,hslot,Bool.not_false]
    · have h:600 ≤ i:=hi
      have hslot:slotU i = i:=by unfold slotU; omega
      simp only [rowOf,if_true,hslot,rowU,if_neg (by omega : ¬i ≤ 586),max_eq_right h,Bool.not_true]
  rw [Policy.run,Policy.step,hseed,zero_add,max_eq_right (pay_pos _ (policy.nonneg _) _),hrow]
theorem gap_value {i:ℕ} (hl:586 < i) (hi:i ≤ 600) (n:ℕ) :
    policy.run (n+1) (true,i) = policy.run (n+1) (true,600):=by
  have hslot:slotU i = i:=by unfold slotU; omega
  have hslot':slotU 600 = 600:=by decide
  have hs:policy.seed (true,i) = policy.seed (true,600):=by
    change val (seedOf (true,i)) = val (seedOf (true,600))
    simp only [seedOf,if_true,hslot,hslot',seedU,if_neg (not_le.mpr hl),if_neg (by decide : ¬600 ≤ 586)]
  have hr:policy.row (true,i) = policy.row (true,600):=by
    change rowOf (true,i) = rowOf (true,600)
    simp only [rowOf,if_true,hslot,hslot',rowU,if_neg (not_le.mpr hl),
      if_neg (by decide : ¬600 ≤ 586),max_eq_left hi,max_self]
  rw [Policy.run,Policy.step,Policy.step,hs,hr]
end State
end H1Tail.Flow
end
end
/- H1WuPhysicalPanels -/
section
noncomputable section
open Filter Real MeasureTheory Set H1AWu
open H1Tail.WuGrid H1Tail.Sparse H1Tail.Sparse.Cost H1Tail.FiniteGain
open scoped Interval Topology
namespace H1Tail.Flow.State
def charge (P:State) (S a b x:ℝ) :=
  P.children (P.flatCut S) (linEdge S b) (linEdge S a) x/2
theorem charge_add (P:State) {S a b c:ℝ} (hS:0 < S) (hab:a ≤ b) (hbc:b ≤ c) :
    ∀ᶠ x in atTop,P.charge S a b x + P.charge S b c x = P.charge S a c x:=by
  have h:=P.joins (P.flatCut S) (linEdge S c) (linEdge S a) _ _ _ le_rfl
    (linEdge_mono hS hbc) (linEdge_mono hS hab) le_rfl
  filter_upwards [h] with x hx
  unfold charge
  rw [← hx,add_comm,add_div]
end H1Tail.Flow.State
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
theorem small_le {k:ℕ} (hk:k ≤ 160):7*small ≤ reserve k:=by
  have hh:(2:ℝ)^k ≤ 2^160:=pow_le_pow_right₀ (by norm_num) hk
  have h:reserve 160 ≤ reserve k :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hh (by norm_num))
  exact le_trans (by norm_num [small,reserve]) h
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
theorem append_last (J:MarkState) (B:List (Finset ℕ)) (R:Finset ℕ) :
    J.appendPrimeBoxes (B++[R]) = (J.appendPrimeBoxes B).extend R:=by
  induction B generalizing J with
  | nil => rfl
  | cons p B ih => exact ih (J.extend p)
end H1Tail.Flow
end
end
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def OddSupport (f:ArithmeticFunction ℝ):Prop :=
  ∃ P:Finset ℕ,2 ∉ P ∧ PrimeSupported P f
end H1Tail.Flow
end
end
/- H1WuFoldSum -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
def pairing (D:ℝ) (f:ArithmeticFunction ℝ) (g:ℕ → ℝ):ℝ :=
  ∑ n ∈ Icc 1 ⌊D⌋₊, f n * g n
end H1Tail.Flow
end
end
/- H1WuSwitchInput -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Interval Topology
namespace H1Tail.Flow
theorem selected_edges {m j:ℕ} (hm:0 < m) (hj:0 < j) :
    linEdge (time j) (time j-1) = 1/time j ∧
    linEdge (time j) (start m j:ℝ) = 1/time m:=by
  have hs:0 < time m:=by rw [time_eq]; positivity
  have hS:0 < time j:=by rw [time_eq]; positivity
  have he:(start m j:ℝ) = time j-time j/time m:=by
    rw [start,Rat.cast_sub,show (pt j:ℝ) = time j from rfl,time_eq,time_eq]
    simp only [ratio,Rat.cast_div,Rat.cast_natCast]
    field_simp
  rw [he]
  unfold linEdge
  constructor <;> field_simp <;> ring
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
/- H1WuHighSwitch -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1ShellCounts TwinH2 TwinH2.PrimeConditions
open H1Tail.WuGrid H1Tail.WuGrid.Fixed H1Tail.Sparse H1Tail.Sparse.Cost
open scoped Topology
namespace H1Tail.Flow
def margin:ℝ:=1/1000000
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
def Rich (x d η:ℝ) (f:ArithmeticFunction ℝ):Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) d,ChenRoughSplit (x^(u+pad)) (x^(d-u)) (x^η) f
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
def sifted (x a b:ℝ) :=
  ∑ q ∈ markedPrimeBand x a b,markedSifted x (x^(1/10:ℝ)) q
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
structure Panel where
  a:ℝ
  b:ℝ
  d:ℝ
  lo:1/10 ≤ a
  lt:a < b
  hi:b ≤ 1/3
  pos:1/8 ≤ d
  top:d ≤ 1
  narrow:b-a ≤ margin/100
namespace Panel
def marks (A:Panel) (T:Chain) (x:ℝ) :=
  (MarkState.root (markedPrimeBand x A.a A.b)).appendPrimeBoxes (boxes T x)
def level (A:Panel) (T:Chain):=A.d-cost T
def Allowed (A:Panel) (T:Chain):Prop :=
  SquarePrefixes id A.d (ends T) ∧ reserve T.length ≤ A.level T
def AtDepth (A:Panel) (k:ℕ) (P:State):Prop :=
  ∃ T:Chain,T.length = k ∧ A.Allowed T ∧ P.marks = A.marks T ∧ P.e = A.level T
theorem empty_level (A:Panel):reserve 0 ≤ A.d:=by simpa [reserve] using A.pos
def initial (A:Panel):State :=
  ⟨A.marks [],A.d,(by norm_num [reserve]:0 < reserve 0).trans_le A.empty_level⟩
theorem start (A:Panel):A.AtDepth 0 A.initial:=by
  have he:A.level [] = A.d:=by simp [level,cost,ends]
  exact ⟨[],rfl,⟨trivial,he.symm ▸ A.empty_level⟩,rfl,he.symm⟩
private theorem append_square_part2 {d r:ℝ} {B:List ℝ}
    (hs:SquarePrefixes id d B) (h:2*r ≤ d-B.sum):SquarePrefixes id d (B++[r]):=by
  induction B generalizing d with
  | nil =>
    rw [List.sum_nil,sub_zero] at h
    exact ⟨h,trivial⟩
  | cons b B ih =>
    rw [List.sum_cons] at h
    exact ⟨hs.1,ih hs.2 (by dsimp only [id]; linarith)⟩
theorem next (A:Panel) (k:ℕ) (hk:k < 160) (P:State) (hP:A.AtDepth k P) :
    P.Children (A.AtDepth (k+1)):=by
  obtain ⟨T,rfl,⟨hs,he⟩,hmark,heq⟩:=hP
  intro l r hl hlr hr hw hr'
  have hp:=P.pos
  have he₀:reserve T.length ≤ P.e:=he.trans_eq heq.symm
  have he₁:7*small ≤ P.e:=(small_le hk.le).trans he₀
  have he₂:P.e ≤ 1:=by
    rw [heq,level]
    linarith only [A.top,cost_nonneg T]
  let I:Axis:=⟨P.e*l,P.e*r,by linarith only [he₁,mul_le_mul_of_nonneg_left hl hp.le],
    mul_le_mul_of_nonneg_left hlr hp.le,by
      rw [← mul_sub]
      exact (mul_le_mul_of_nonneg_left hw hp.le).trans (mul_le_of_le_one_left meshWidth_pos.le he₂)⟩
  have hcost:cost (T++[I]) = cost T+P.e*r:=by simp [cost,ends,I]
  have hE:A.level (T++[I]) = P.e*(1-r):=by
    unfold level
    rw [hcost]
    unfold level at heq
    linarith only [heq]
  refine ⟨T++[I],by simp,⟨?_,?_⟩,?_,hE.symm⟩
  · rw [ends,List.map_append,List.map_singleton]
    refine append_square_part2 hs ?_
    change 2*(P.e*r) ≤ A.level T
    rw [← heq]
    linarith only [mul_le_mul_of_nonneg_left hr hp.le]
  · rw [hE,List.length_append,List.length_singleton]
    have hh:reserve (T.length+1) = reserve T.length/2:=by
      rw [reserve,reserve,pow_succ,← mul_assoc,div_div]
    rw [hh]
    linarith only [he₀,mul_le_mul_of_nonneg_left hr hp.le]
  · funext x
    change (P.marks x).extend (P.primes l r x) = _
    rw [hmark,marks,marks,boxes,boxes,List.map_append,List.map_singleton,append_last]
    rfl
end Panel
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
def firstSum (A:Panel) (x:ℝ) (f:ArithmeticFunction ℝ):ℝ :=
  ∑ q ∈ markedPrimeBand x A.a A.b,pairing (x^(A.d)) f
    (fun n => shellPrimeDiscrepancy x (q*n))
end Panel
end H1Tail.Flow.Front
end
end
/- H1FrontAngularDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Angles
open H1Head.Pascadi H1ShellCounts TwinH2 H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
private theorem guarded_angular_parameter_pos {α ρ s H v:ℝ} (hα:0 < α)
    (hρ:4 ≤ ρ*s) (hv:0 < v) (hvH:v ≤ H) :
    0 < α*((ρ*s-1)*H/v-2):=by
  have h:=hρ
  have hcoef:0 ≤ ρ*s-1:=by linarith only [h]
  have hRatio:ρ*s-1 ≤ (ρ*s-1)*H/v:=(le_div_iff₀ hv).mpr
    (mul_le_mul_of_nonneg_left hvH hcoef)
  exact mul_pos hα (by linarith only [h,hRatio])
theorem guarded_angularDensity_nonneg {α η ρ s H:ℝ} (hα:0 < α) (hη:0 ≤ η)
    (hρ:4 ≤ ρ*s) {v:ℝ} (hv:v ∈ Set.Ioc 0 H) :
    0 ≤ WuGrid.angularDensity α η ρ s H v :=
  add_nonneg (mul_nonneg (exp_nonneg _) (jr1965F_pos (guarded_angular_parameter_pos hα hρ hv.1 hv.2)).le) hη
end H1Tail.Flow.Front.Angles
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Angles
open H1Head.Pascadi H1ShellCounts TwinH2 H1Tail.WuGrid H1Tail.WuGrid.Fixed
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval
def density (ρ s H:ℚ) (j:ℕ):ℚ :=
  qSample ((9999/10000)*((ρ*s-1)*H/edge H (j+1)-2))
def tabulation (ρ:ℚ) (terms:ℕ) (s H:ℚ):ℚ :=
  ∑ j ∈ range 32,density ρ s H j * massAt terms H j
def price (θ ρ:ℚ) (terms:ℕ) (s S:ℚ):ℚ:=S/(2*θ)*tabulation ρ terms s (S/s)
theorem sample {ρ s H v η:ℝ} (hs:401/100 ≤ ρ*s) (hv:0 < v) (hvH:v ≤ H) :
    WuGrid.angularDensity (9999/10000) η ρ s H v ≤
      affineSample ((9999/10000)*((ρ*s-1)*H/v-2))+η:=by
  have h:ρ*s-1 ≤ (ρ*s-1)*H/v:=(le_div_iff₀ hv).mpr
    (mul_le_mul_of_nonneg_left hvH (by linarith only [hs]))
  exact add_le_add (U_le_affineSample (by linarith only [hs,h])) le_rfl
theorem tabulation_upper {ρ s H:ℚ} (hs:401/100 ≤ ρ*s) (hH:1 ≤ H)
    {η:ℝ} (hη:0 ≤ η) (terms:ℕ) :
    weightedAngularCharge H (WuGrid.angularDensity (9999/10000) η ρ s H) 32
      (fun j => (edge H j:ℝ)) ≤ (tabulation ρ terms s H:ℝ)+η*(angularError terms H:ℝ):=by
  have hm:=edge_mono hH
  have hs':(401/100:ℝ) ≤ (ρ:ℝ)*s:=by
    have h:((401/100:ℚ):ℝ) ≤ ((ρ*s:ℚ):ℝ):=Rat.cast_le.mpr hs
    push_cast at h
    exact h
  unfold weightedAngularCharge tabulation angularError
  rw [Rat.cast_sum,Rat.cast_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have ha:1 ≤ edge H j:=(edge_zero H).symm.le.trans (hm (Nat.zero_le _))
  have hab:=hm (Nat.le_succ j)
  have hb:edge H (j+1) ≤ H:=(hm (mem_range.mp hj)).trans_eq (edge_end H)
  have hv:(0:ℝ) < edge H (j+1):=by exact_mod_cast zero_lt_one.trans_le (ha.trans hab)
  have hvH:(edge H (j+1):ℝ) ≤ H:=by exact_mod_cast hb
  have hd:WuGrid.angularDensity (9999/10000) η ρ s H (edge H (j+1)) ≤ (density ρ s H j:ℝ)+η:=by
    unfold density
    rw [cast_qSample]
    push_cast
    exact sample hs' hv hvH
  have hd₀:=guarded_angularDensity_nonneg (by norm_num:(0:ℝ) < 9999/10000) hη
    (by linarith only [hs']:(4:ℝ) ≤ (ρ:ℝ)*s) (show (edge H (j+1):ℝ) ∈ Set.Ioc 0 (H:ℝ) from ⟨hv,hvH⟩)
  have hm₀:(0:ℝ) ≤ massAt terms H j:=by
    exact_mod_cast (le_max_left (0:ℚ) _ : 0 ≤ angularMassUpper terms H (edge H j) (edge H (j+1)))
  rw [Rat.cast_mul,← add_mul]
  exact (mul_le_mul_of_nonneg_left (angularMassUpper_valid terms ha hab hb) hd₀).trans
    (mul_le_mul_of_nonneg_right hd hm₀)
end H1Tail.Flow.Front.Angles
end
end
/- H1FrontFees -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Tariff
open H1Tail.Sparse H1Tail.Sparse.Cost
structure Input where
  r:ℕ
  R:ℕ
  p:ℕ
  q:ℕ
  keep:ℕ
def arg (d:Input) (i j k:ℕ):D :=
  let c:=cut i j (k+1)
  sample (9999*(32*j*(d.r*i-200*d.R)-400*d.R*c)) (10000*d.R*c)
def costAt (d:Input) (i j k:ℕ) :=
  let w:=angularPart i j k
  let a:=arg d i j k
  Cost.ceil (unit*w.1*a.1) (w.2*a.2)
def total (d:Input) (i j:ℕ):ℕ → ℕ
  | 0 => 0
  | k+1 => total d i j k + costAt d i j k
def debit (d:Input) (i j:ℕ) :=
  Cost.ceil (total d i j 32*j*d.q) (400*d.p)
def rowCheck (d:Input) (i:ℕ):Bool :=
  let j:=Sparse.level i
  decide (d.keep*seed i + 1000*(base j+debit d i j) ≤ 1000*(unit+ordinaryPart i j))
def check (d:Input):=Sparse.every (fun k => rowCheck d (464+2*k)) 62
end H1Tail.Flow.Front.Tariff
end
end
/- H1FrontWuDone -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
open H1Tail.Sparse H1Tail.Sparse.Cost H1Tail.WuGrid H1Tail.FiniteGain
open scoped Interval
def Physical (θ ρ:ℚ) (P:State):Prop :=
  ∀ i:ℕ,200 ≤ i → i ≤ 586 →
    let m:=action i
    let j:=Sparse.level m
    let S:=time j
    let a:=(start m j:ℝ)
    ∀ δ > (0:ℝ), ∀ᶠ x:ℝ in atTop,
      P.count (time m) x ≤ P.count S x - P.charge S a (S-1) x +
        (2*(Angles.price θ ρ 9 (pt m) (pt j):ℝ)+δ)*P.mass x/2
end H1Tail.Flow.Front
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.State
open H1Tail.WuGrid H1Tail.Sparse H1Tail.Sparse.Cost H1Tail.FiniteGain
open scoped Interval
def partialGain (b:ℝ) (n:ℕ) (p:Node):=b*policy.run n p
theorem gain_pay (b:ℝ) (n:ℕ) (r:Row) :
    pay r (partialGain b n) = b*pay r (policy.run n):=by
  induction r with
  | nil => simp [pay]
  | cons p ps ih =>
    simp only [pay,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    unfold partialGain
    ring
theorem partialGain_nonneg {b:ℝ} (hb:0 ≤ b) (n:ℕ) (p:Node) :
    0 ≤ partialGain b n p:=mul_nonneg hb (run_nonneg n p)
private theorem unit_price {k:ℕ} (hk:0 < k) :
    Sparse.val (ordinary k) ≤ log (time (k+1)/time k):=by
  have hh:=regular_real hk
  have h₀:0 < time k:=by rw [time_eq]; positivity
  change (scaled (ordinary k):ℝ) ≤ ∫ t in time k..time (k+1),(1:ℝ)/t at hh
  rw [buchstab_panel_mass h₀ (time_mono.monotone (Nat.le_succ k))] at hh
  simpa only [Sparse.val,scaled,unit,ratio,Rat.cast_div,Rat.cast_natCast,Nat.cast_ofNat,
    Rat.cast_ofNat,time] using hh
def Progress (P:State) (b:ℝ) (n:ℕ):Prop :=
  ∀ u i,firstIndex u ≤ i → i ≤ 1400 → P.AllTimes u (time i) (partialGain b n (u,i))
theorem plain_progress (b:ℝ) {P:State} (h:P.Plain):P.Progress b 0:=by
  intro u i hlo hhi t ht ht'
  rw [partialGain,Policy.run,mul_zero]
  exact h u t ht (ht'.trans (time_bounds hlo hhi).2)
private theorem scaled_cell_bounds {u:Bool} {i:ℕ} (h:delayIndex u ≤ i) (h':i < 1400) :
    firstIndex (!u) ≤ i-200 ∧ i-200+1 ≤ 1200:=by
  cases u <;> norm_num [firstIndex,delayIndex] at * <;> omega
section
theorem scaled_suffix [mertens : MiddleMertens] {b:ℝ} (hb:0 ≤ b) {P:State} {n:ℕ} {u:Bool} (hp:P.Plain)
    (hc:P.Children (fun Q => Q.Progress b n)) (k:ℕ) :
    ∀ i,delayIndex u ≤ i → i+k = 1400 →
      P.Improved u (time i) (pay (buchstab (!u) k) (partialGain b n)):=by
  induction k with
  | zero =>
    intro i hi he
    have hi':i = 1400:=by omega
    have ht:time i = 7:=by rw [hi',time_eq]; norm_num
    rw [ht,buchstab]
    exact hp u 7 (by cases u <;> norm_num [floorTime]) le_rfl
  | succ k ih =>
    intro i hi he
    have hprev:=ih (i+1) (by omega) (by omega)
    obtain ⟨hmin,hmax⟩:=scaled_cell_bounds hi (by omega)
    have h₀:200 ≤ i:=by cases u <;> norm_num [delayIndex] at hi <;> omega
    have h₁:0 < i-200:=by cases u <;> norm_num [delayIndex] at hi <;> omega
    have hbefore:time (i-200+1)+1 = time (i+1):=by
      rw [show i-200+1 = i+1-200 by omega]
      exact time_prev (by omega)
    rw [← hbefore] at hprev
    have hd:=delayed (time_bounds hmin (by omega)).1
      (time_mono.monotone (Nat.le_succ _))
      ((time_mono.monotone hmax).trans (by norm_num [time_eq]:time 1200 ≤ 6)) hprev
      (hc.map (fun _ hQ => hQ (!u) (i-200+1) (by omega) (by omega)))
    rw [time_prev h₀] at hd
    rw [buchstab,show 1400-(k+1) = i by omega]
    exact hd.weaken (add_le_add (mul_le_mul_of_nonneg_right (unit_price h₁)
      (partialGain_nonneg hb n _)) le_rfl)
end
section
theorem delayed_progress [mertens : MiddleMertens] {b:ℝ} (hb:0 ≤ b) {P:State} {n:ℕ} (hp:P.Plain)
    (hc:P.Children (fun Q => Q.Progress b n)) (h₀:P.Children Plain)
    {u:Bool} {i:ℕ} (hi:delayIndex u ≤ i) (hi':i ≤ 1400) :
    P.AllTimes u (time i) (partialGain b (n+1) (u,i)):=by
  rw [partialGain,delay_value hi hi',← gain_pay]
  have h:=scaled_suffix hb hp hc (1400-i) i hi (by omega)
  exact backward h ((time_mono.monotone hi').trans (by norm_num [time_eq])) h₀
end
end H1Tail.Flow.State
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.State
open H1Tail.WuGrid H1Tail.Sparse H1Tail.Sparse.Cost H1Tail.FiniteGain
open scoped Interval
open MeasureTheory Set
private theorem scaled_kernel_int {S a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S) :
    IntervalIntegrable (Fixed.kernel S) volume a b ∧
    IntervalIntegrable (ordinaryIntegrand S) volume a b:=by
  have hc:ContinuousOn (Fixed.kernel S) (Icc a b) :=
    continuousOn_const.div ((continuousOn_const.mul continuousOn_id).mul
      (continuousOn_const.sub continuousOn_id)) (fun _ ht =>
        (mul_pos (mul_pos (by norm_num:(0:ℝ) < 2) (by linarith only [ha,ht.1]))
          (sub_pos.mpr (ht.2.trans_lt hb))).ne')
  have hl:ContinuousOn (fun t:ℝ => log (t-1)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).log (fun t ht =>
      (by linarith only [ha,ht.1]:0 < t-1).ne')
  exact ⟨hc.intervalIntegrable_of_Icc hab,(hc.mul hl).intervalIntegrable_of_Icc hab⟩
private theorem scaled_payment {S a b g:ℝ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b < S) (hS:S ≤ 4) :
    (∫ t in a..b,Fixed.kernel S t*(lowerBase t+g)) =
    (∫ t in a..b,ordinaryIntegrand S t)+(∫ t in a..b,Fixed.kernel S t)*g:=by
  obtain ⟨hk,ho⟩:=scaled_kernel_int ha hab hb
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add ho (hk.mul_const g)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  dsimp only [ordinaryIntegrand,lowerBase]
  rw [Fixed.lower_log (ha.trans ht.1) (ht.2.trans (hb.le.trans hS)),mul_add]
private theorem scaled_edges {S a b:ℝ} (ha:2 ≤ a) (hab:a ≤ b) (hb:b ≤ S-1) (hS:S ≤ 4) :
    1/7 ≤ linEdge S b ∧ linEdge S a ≤ 1/2:=by
  have hs:0 < S:=by linarith
  unfold linEdge
  constructor
  · rw [le_sub_comm,div_le_iff₀ hs]
    linarith
  · rw [sub_le_comm,le_div_iff₀ hs]
    linarith
private theorem scaled_order {S a b:ℝ} {r:List Sparse.Panel}
    (h:CertifiedPanels 1000000000000 time (Fixed.kernel S) a b r):a ≤ b:=by
  induction h with
  | nil => exact le_rfl
  | cons ho _ _ ih => exact ho.trans ih
section
theorem scaled_panel [mertens : MiddleMertens] {b₀:ℝ} (hb₀:0 ≤ b₀) {P:State} {n:ℕ} {S a b:ℝ} {r:List Sparse.Panel}
    (hc:P.Children (fun Q => Q.Progress b₀ n))
    (hS:S ≤ 4) (ha:2 ≤ a) (hb:b ≤ S-1)
    (h:CertifiedPanels 1000000000000 time (Fixed.kernel S) a b r) :
    Lower P.mass (P.charge S a b)
      ((∫ t in a..b,ordinaryIntegrand S t)+pay (chenRow r) (partialGain b₀ n)):=by
  induction h with
  | nil a =>
    have hs:0 < S:=by linarith
    have hz:=P.charge_add hs (le_refl a) (le_refl a)
    simp only [intervalIntegral.integral_same,chenRow,List.map_nil,pay,List.sum_nil,zero_add]
    refine (Lower.zero P.positive).mono ?_
    filter_upwards [hz] with x hx
    linarith
  | @cons a b p r ho hw hrest ih =>
    let m:=time p.1
    let g:=partialGain b₀ n (false,p.1)
    have hmb:m ≤ b:=scaled_order hrest
    have hm:2 ≤ m:=ha.trans ho
    have hs:0 < S:=by linarith
    have hmb':m ≤ S-1:=hmb.trans hb
    have hfirst:firstIndex false ≤ p.1:=time_mono.le_iff_le.mp
      ((by norm_num [time_eq,firstIndex]:time (firstIndex false) ≤ 2).trans hm)
    have hlast:p.1 ≤ 1400:=time_mono.le_iff_le.mp (by
      change m ≤ time 1400
      rw [time_eq]
      norm_num
      linarith)
    obtain ⟨hl,hr⟩:=scaled_edges ha ho hmb' hS
    have hrows:=chen_children ha ho hs hl hr
      (hc.map (fun Q hQ => hQ false p.1 hfirst hlast))
    have hc₀:Lower P.mass (P.charge S a m)
        (∫ t in a..m,Fixed.kernel S t*(lowerBase t+g)) :=
      P.from_chen (by linarith) ho (by linarith) hrows
    rw [scaled_payment ha ho (by linarith:m < S) hS] at hc₀
    have hw':Sparse.val p.2 ≤ ∫ t in a..m,Fixed.kernel S t:=by
      simpa only [Sparse.val,Int.cast_ofNat] using hw
    have hc₁:=hc₀.weaken P.positive (add_le_add le_rfl (mul_le_mul_of_nonneg_right hw'
      (partialGain_nonneg hb₀ n (false,p.1))))
    have hr₀:=ih hm hb
    have hcomb:=hc₁.plus hr₀
    have he:(∫ t in a..m,ordinaryIntegrand S t)+Sparse.val p.2*g+
        ((∫ t in m..b,ordinaryIntegrand S t)+pay (chenRow r) (partialGain b₀ n)) =
        (∫ t in a..b,ordinaryIntegrand S t)+pay (chenRow (p::r)) (partialGain b₀ n):=by
      rw [← intervalIntegral.integral_add_adjacent_intervals (scaled_kernel_int ha ho (by linarith:m < S)).2
        (scaled_kernel_int hm hmb (by linarith:b < S)).2]
      simp only [pay,chenRow,List.map_cons,List.sum_cons,g,m]
      ring
    rw [he] at hcomb
    exact hcomb.mono ((P.charge_add hs ho hmb).mono fun _ h => h.le)
end
end H1Tail.Flow.State
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Tariff
open H1Tail.Sparse H1Tail.Sparse.Cost
def Input.level (d:Input):=ratio d.p d.q
def Input.ratioBound (d:Input):=ratio d.r d.R
def Input.share (d:Input):=ratio d.keep 1000
structure ValidInput (d:Input):Prop where
  Rpos:0 < d.R
  lower:9*d.R ≤ 5*d.r
  ppos:0 < d.p
  pq:d.p ≤ d.q
theorem arg_value {d:Input} (hd:ValidInput d) {i j k:ℕ}
    (hi:464 ≤ i) (hij:i ≤ j) (hk:k < 32) :
    0 < (arg d i j k).2 ∧ value (arg d i j k) =
      Angles.density d.ratioBound (pt i) (ratio j i) k:=by
  let c:=cut i j (k+1)
  have hi₀:0 < i:=by omega
  have hc:0 < c:=by unfold c cut; omega
  have hmax:c ≤ 32*j:=by
    unfold c cut
    have h:=Nat.mul_le_mul_left (j-i) (show k+1 ≤ 32 by omega)
    omega
  have hri:800*d.R ≤ d.r*i:=by
    have ha:=Nat.mul_le_mul_left d.r hi
    have hb:=hd.lower
    rw [mul_comm d.r 464] at ha
    omega
  have hmul:600*d.R*c ≤ 32*j*(d.r*i-200*d.R):=by
    rw [mul_comm _ c]
    exact Nat.mul_le_mul hmax (by omega)
  have hb:0 < 10000*d.R*c:=Nat.mul_pos (Nat.mul_pos (by decide) hd.Rpos) hc
  have h:=sample_value hb
    (show 10000*d.R*c ≤ 9999*(32*j*(d.r*i-200*d.R)-400*d.R*c) by
      rw [mul_assoc 600] at hmul
      rw [mul_assoc 10000 d.R c,mul_assoc 400 d.R c]
      omega)
  refine ⟨h.1,h.2.trans ?_⟩
  change interp _ = interp (9999/10000*((ratio d.r d.R*ratio i 200-1)*ratio j i/
    abscissa (ratio j i) (k+1)-2))
  rw [← cut_value hi₀ hij]
  apply congrArg interp
  have hi':(0:ℚ) < i:=by exact_mod_cast hi₀
  have hc':(0:ℚ) < c:=by exact_mod_cast hc
  have hR':(0:ℚ) < d.R:=by exact_mod_cast hd.Rpos
  change ratio _ _ / 200 = 9999/10000*((ratio d.r d.R*ratio i 200-1)*ratio j i/ratio c (32*i)-2)
  have hsub:400*d.R*c ≤ 32*j*(d.r*i-200*d.R):=by
    rw [mul_assoc 600] at hmul
    rw [mul_assoc 400]
    omega
  unfold ratio
  rw [Nat.cast_mul 9999,Nat.cast_sub hsub,Nat.cast_mul (32*j),Nat.cast_sub (by omega:200*d.R ≤ d.r*i)]
  push_cast
  field_simp
  <;> ring
end H1Tail.Flow.Front.Tariff
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Tariff
open H1Tail.Sparse H1Tail.Sparse.Cost
theorem costAt_value {d:Input} (hd:ValidInput d) {i j k:ℕ}
    (hi:464 ≤ i) (hij:i ≤ j) (hk:k < 32) :
    Angles.density d.ratioBound (pt i) (ratio j i) k*volume (ratio j i) k ≤
      scaled (costAt d i j k):=by
  obtain ⟨hA,hEq⟩:=mass_value (by omega:0 < i) hij k
  obtain ⟨hD,hDq⟩:=arg_value hd hi hij hk
  rw [← hEq,← hDq]
  let a:=arg d i j k
  let w:=angularPart i j k
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  apply (le_div_iff₀ hu).mpr
  refine le_trans ?_ (ceil_value (unit*w.1*a.1) (Nat.mul_pos hA hD))
  change value a * value w * (unit:ℚ) ≤ ratio (unit*w.1*a.1) (w.2*a.2)
  unfold value ratio
  push_cast
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
theorem total_value (d:Input) (i j n:ℕ) :
    scaled (total d i j n) = ∑ k ∈ range n,scaled (costAt d i j k):=by
  induction n with
  | zero => simp [total,scaled,ratio]
  | succ n ih =>
    rw [total,Finset.sum_range_succ,← ih]
    simp only [scaled,ratio,Nat.cast_add,add_div]
theorem debit_value {d:Input} (hd:ValidInput d) {i j:ℕ}
    (hi:464 ≤ i) (hij:i ≤ j) :
    Angles.price d.level d.ratioBound 9 (pt i) (pt j) ≤ scaled (debit d i j):=by
  have hi':(0:ℚ) < i:=by exact_mod_cast (show 0 < i by omega)
  have he:pt j / pt i = ratio j i:=by
    unfold pt ratio
    field_simp
  have h:(∑ k ∈ range 32,Angles.density d.ratioBound (pt i) (ratio j i) k*volume (ratio j i) k) ≤
      scaled (total d i j 32):=by
    rw [total_value]
    exact sum_le_sum (fun _ hk => costAt_value hd hi hij (mem_range.mp hk))
  have h₀:0 ≤ pt j/(2*d.level):=by
    unfold pt Input.level ratio
    positivity
  unfold Angles.price
  rw [he]
  refine (mul_le_mul_of_nonneg_left h h₀).trans ?_
  have hu:(0:ℚ) < unit:=by norm_num [unit]
  apply (le_div_iff₀ hu).mpr
  refine le_trans ?_ (ceil_value (total d i j 32*j*d.q) (Nat.mul_pos (by decide:0 < 400) hd.ppos))
  have hp:(0:ℚ) < d.p:=by exact_mod_cast hd.ppos
  have hq:(0:ℚ) < d.q:=by exact_mod_cast hd.ppos.trans_le hd.pq
  apply le_of_eq
  unfold pt scaled Input.level ratio unit
  push_cast
  field_simp
  <;> ring
end H1Tail.Flow.Front.Tariff
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.Front.Tariff
open H1Tail.Sparse H1Tail.Sparse.Cost
open H1Tail.WuGrid
open scoped Interval
theorem share_nonneg (d:Input):(0:ℝ) ≤ d.share:=by
  unfold Input.share ratio
  positivity
theorem certified {d:Input} (hd:ValidInput d) (hc:check d = true) {i:ℕ} (hi:i ≤ 586) :
    let m:=action i
    let j:=Sparse.level m
    d.share*scaled (seed m) ≤ 1-node j/2+scaled (ordinaryPart m j)-
      Angles.price d.level d.ratioBound 9 (pt m) (pt j):=by
  intro m j
  have he:m = 464+2*((m-464)/2):=by unfold m action; omega
  have hk:(m-464)/2 < 62:=by unfold m action; omega
  have ht:rowCheck d m = true:=by rw [he]; exact every_spec hc hk
  simp only [rowCheck,decide_eq_true_eq] at ht
  have hm:464 ≤ m ∧ m ≤ 586:=by unfold m action; omega
  have hL:m ≤ j:=hm.2.trans ((by decide:586 ≤ 630).trans (action_seed hi).1)
  have hraw:(d.keep:ℚ)*seed m+1000*((base j:ℚ)+debit d m j) ≤
      1000*((unit:ℚ)+ordinaryPart m j):=by exact_mod_cast ht
  have hh:d.share*scaled (seed m)+scaled (base j)+scaled (debit d m j) ≤
      1+scaled (ordinaryPart m j):=by
    unfold Input.share scaled ratio
    unfold unit at hraw ⊢
    push_cast at hraw ⊢
    linarith only [hraw]
  linarith only [hh,base_value j,debit_value hd hm.1 hL]
theorem real_value {d:Input} (hd:ValidInput d) (hc:check d = true) {i:ℕ} (hi:i ≤ 586) :
    let m:=action i
    let j:=Sparse.level m
    let S:=time j
    let a:=(start m j:ℝ)
    CertifiedPanels 1000000000000 time (Fixed.kernel S) a (S-1) (panels m) ∧
    (d.share:ℝ)*(scaled (seed m):ℝ) ≤ 1-upperSieveScaled S/2 +
      (∫ t in a..(S-1),ordinaryIntegrand S t) - (Angles.price d.level d.ratioBound 9 (pt m) (pt j):ℝ):=by
  intro m j S a
  obtain ⟨hj,hj',hij,hfirst,_⟩:=action_seed hi
  have hmin:200 ≤ j:=(by decide:200 ≤ 630).trans hj
  have hmax:j ≤ 1600:=hj'.trans (by decide:770 ≤ 1600)
  have hm:400 ≤ m:=by unfold m action; omega
  have hg:=full_blocks hm hj hj' hij hfirst
  have hu:upperSieveScaled S ≤ (node j:ℝ):=by
    have h:=Fixed.node_upper (k:=j) hmin hmax
    simpa only [S,time,pt,ratio,Cost.node_eq,Fixed.qNode,Fixed.node,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_ofNat] using h
  have ht:(pt (j-200):ℝ) = S-1:=by
    rw [pt_sub hmin,Rat.cast_sub,Rat.cast_one]
    rfl
  obtain ⟨hcert,hint⟩:=hg
  rw [ht] at hcert hint
  have hs':((d.share*scaled (seed m):ℚ):ℝ) ≤
      ((1-node j/2+scaled (ordinaryPart m j)-Angles.price d.level d.ratioBound 9 (pt m) (pt j):ℚ):ℝ):=Rat.cast_le.mpr (certified hd hc hi)
  push_cast at hs'
  refine ⟨hcert,?_⟩
  exact hs'.trans (sub_le_sub (add_le_add (sub_le_sub le_rfl
    (div_le_div_of_nonneg_right hu (by norm_num))) hint) le_rfl)
end H1Tail.Flow.Front.Tariff
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail.Flow.State
open H1Tail.WuGrid H1Tail.Sparse H1Tail.Sparse.Cost H1Tail.FiniteGain
open scoped Interval
open Front Front.Tariff
variable {d : Input}
theorem scaled_return (hd:ValidInput d) (hc₀:check d = true) {i n:ℕ} (hlo:200 ≤ i) (hi:i ≤ 586)
    {M A B z δ:ℝ} (hM:0 ≤ M) :
    let m:=action i
    let j:=Sparse.level m
    let S:=time j
    let a:=(start m j:ℝ)
    let W:=pay (chenRow (panels m)) (partialGain d.share n)
    let F:=(Angles.price d.level d.ratioBound 9 (pt m) (pt j):ℝ)
    A ≤ (upperSieveScaled S/2-partialGain d.share n (true,j)+δ)*M →
    ((∫ t in a..(S-1),ordinaryIntegrand S t)+W-δ)*M ≤ B/2 →
    z ≤ A-B/2+(2*F+δ)*M/2 →
    z ≤ (1-partialGain d.share (n+1) (true,i)+(5/2)*δ)*M:=by
  intro m j S a W F hp hc hz
  have h:=mul_le_mul_of_nonneg_right (real_value hd hc₀ hi).2 hM
  rw [partialGain,action_eq hlo hi]
  dsimp only [W] at hc
  rw [gain_pay] at hc
  unfold partialGain at hp
  dsimp only [m,j,S,a,W,F] at hp hc hz ⊢
  linarith only [hp,hc,hz,h]
section
theorem switch_progress [mertens : MiddleMertens] (hd₀:ValidInput d) (hc₀:check d = true)
    {P:State} {n:ℕ} (hp:P.Progress d.share n)
    (hc:P.Children (fun Q => Q.Progress d.share n)) (hs:Physical d.level d.ratioBound P)
    {i:ℕ} (hlo:200 ≤ i) (hi:i ≤ 586) :
    P.AllTimes true (time i) (partialGain d.share (n+1) (true,i)):=by
  let m:=action i
  let j:=Sparse.level m
  let S:=time j
  let a:=(start m j:ℝ)
  have hm:464 ≤ m ∧ m ≤ 586 ∧ i ≤ m:=by unfold m action; omega
  obtain ⟨hj,hj',hij,_,_⟩:=action_seed hi
  have hj₁:630 ≤ j:=hj
  have hj₂:j ≤ 770:=hj'
  have ha:2 ≤ a:=by
    have h:=(initial_value (by omega:400 ≤ m) hij).1
    change (2:ℝ) ≤ (start m j:ℝ)
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h.le
  have hS:S ≤ 4:=(time_mono.monotone hj₂).trans (by norm_num [time_eq])
  have h₁:1 ≤ S:=(by norm_num [time_eq]:(1:ℝ) ≤ time 630).trans (time_mono.monotone hj₁)
  have hm₀:0 < time m :=
    (by norm_num [time_eq]:0 < time 464).trans_le (time_mono.monotone hm.1)
  have hm₃:time m ≤ 3:=(time_mono.monotone hm.2.1).trans (by norm_num [time_eq])
  have hparent:Upper P.mass (P.count S) (upperSieveScaled S/2-partialGain d.share n (true,j)) :=
    hp true j (show 200 ≤ j by omega) (by omega) S h₁ le_rfl
  have hpanel:=scaled_panel (share_nonneg d) hc hS ha (le_refl (S-1)) (real_seed hi).1
  have hroot:P.Improved true (time m) (partialGain d.share (n+1) (true,i)):=by
    rw [improved_upper,upperBase,U_initial hm₀ hm₃,show (2:ℝ)/2 = 1 by norm_num]
    apply upper_of_bound
    intro ε he
    let δ:=ε/4
    have hd:0 < δ:=by unfold δ; positivity
    filter_upwards [P.positive,hparent.bound hd,hpanel δ hd,hs i hlo hi δ hd] with x hM hH hL hR
    have hh:=scaled_return hd₀ hc₀ (n:=n) hlo hi (δ:=δ) (A:=P.count S x)
      (B:=P.children (P.flatCut S) (linEdge S (S-1)) (linEdge S a) x)
      (z:=P.count (time m) x) hM hH hL hR
    exact hh.trans (mul_le_mul_of_nonneg_right (by unfold δ; linarith) hM)
  intro t ht ht'
  exact early_upper (zero_lt_one.trans_le ht) (ht'.trans (time_mono.monotone hm.2.2)) hm₃ hroot
end
section
theorem progress_succ [mertens : MiddleMertens] (hd₀:ValidInput d) (hc₀:check d = true)
    {P:State} {n:ℕ} (hp:P.Plain) (h₀:P.Children Plain)
    (hs:Physical d.level d.ratioBound P) (hr:P.Progress d.share n) (hc:P.Children (fun Q => Q.Progress d.share n)) :
    P.Progress d.share (n+1):=by
  intro u i hl hi
  cases u
  · exact delayed_progress (share_nonneg d) hp hc h₀ hl hi
  · by_cases h₁:i ≤ 586
    · exact switch_progress hd₀ hc₀ hr hc hs hl h₁
    by_cases h₂:600 ≤ i
    · exact delayed_progress (share_nonneg d) hp hc h₀ h₂ hi
    rw [partialGain,gap_value (by omega) (by omega)]
    have h:=delayed_progress (share_nonneg d) hp hc h₀ (u:=true) (i:=600) le_rfl (by decide)
    exact fun t ht ht' => h t ht (ht'.trans (time_mono.monotone (by omega)))
end
section
theorem scaled_iterate [mertens : MiddleMertens] (hd₀:ValidInput d) (hc₀:check d = true)
    {F:ℕ → State → Prop} {K:ℕ}
    (plain : ∀ k,k ≤ K → ∀ P,F k P → P.Plain)
    (step : ∀ k,k < K → ∀ P,F k P → Physical d.level d.ratioBound P)
    (next : ∀ k,k < K → ∀ P,F k P → P.Children (F (k+1)))
    (n:ℕ) : ∀ k,k+n ≤ K → ∀ P,F k P → P.Progress d.share n:=by
  induction n with
  | zero =>
    intro k hk P hP
    exact plain_progress d.share (plain k hk P hP)
  | succ n ih =>
    intro k hk P hP
    have h:=next k (by omega) P hP
    exact progress_succ hd₀ hc₀ (plain k (by omega) P hP) (h.map (plain _ (by omega)))
      (step k (by omega) P hP) (ih k (by omega) P hP) (h.map (ih _ (by omega)))
end
end H1Tail.Flow.State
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
open Tariff H1Tail.Sparse.Cost H1Tail.FiniteGain
theorem from_slot {P:State} {b g t:ℝ} (hp:P.Progress b 160) (hb:0 ≤ b)
    {i:ℕ} (hi:200 ≤ i) (hi':i ≤ 1400) (ht:1 ≤ t) (hu:t ≤ time i)
    (hg:g ≤ b*(Sparse.trial (true,i) - 1/100000*Sparse.potential (true,i))) :
    Upper P.mass (P.count t) (upperBase t-g):=by
  have hp':=hp true i hi hi' t ht hu
  have hpow:(93/100:ℝ)^160 ≤ 1/100000:=by norm_num
  have hv:=mul_le_mul_of_nonneg_right hpow (Sparse.certificate.v_nonneg (true,i))
  have hw:=Policy.iterate_bound Sparse.certificate 160 (true,i)
  have hle:g ≤ State.partialGain b 160 (true,i) :=
    hg.trans (mul_le_mul_of_nonneg_left (by linarith only [hw,hv]) hb)
  have h:=hp'.weaken hle
  rw [State.improved_upper] at h
  exact h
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
namespace H1Tail.Flow.Front
open H1ShellCounts TwinH2 TwinH2.PrimeConditions H1Head H1Head.Pascadi H1Tail.WuGrid.Fixed
open H1Tail.Flow.PrimeBox.Two.Sift
namespace Panel
open H1Joint.Mark
theorem initial_count (A:Panel) (x:ℝ) :
    A.initial.count (10*A.d) x = sifted x A.a A.b:=by
  have hp:0 < A.d:=by linarith only [A.pos]
  have he:A.d/(10*A.d) = 1/10:=by field_simp
  simp only [State.count,initial,marks,boxes,List.map_nil,MarkState.appendPrimeBoxes,
    MarkState.sifted,MarkState.root,he,one_mul,sifted]
theorem initial_scaled (A:Panel) (x:ℝ) :
    A.initial.mass x = (4*twinEulerConstant*countScale x/A.d)*
      (∑ q ∈ markedPrimeBand x A.a A.b,1/(q:ℝ)):=by
  simp only [State.mass,initial,marks,boxes,List.map_nil,MarkState.appendPrimeBoxes,
    MarkState.scaledMass,MarkState.root,MarkState.reciprocalMass,Uniform.scale,one_mul]
end Panel
end H1Tail.Flow.Front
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
def θ:ℝ:=4/7 - 1/50000
def plan:Input:=⟨5,2,6099979,10500000,922⟩
theorem plan_ok:Tariff.check plan = true:=by decide +kernel
def Guard (i r:ℕ):Prop :=
  1000*r*1000000 + 922*10*(Sparse.U i).2 ≤ 922*(Sparse.U i).1
theorem guard_le {i r:ℕ} (h:Guard i r) :
    (r:ℝ)/1000000 ≤ 922/1000*(Sparse.trial (true,i) - 1/100000*Sparse.potential (true,i)):=by
  have hr:(1000:ℝ)*r*1000000 + 922*10*(Sparse.U i).2 ≤ 922*(Sparse.U i).1:=by
    exact_mod_cast (show 1000*r*1000000 + 922*10*(Sparse.U i).2 ≤ 922*(Sparse.U i).1 from h)
  change _ ≤ 922/1000*(Sparse.val (Sparse.U i).1 - 1/100000*Sparse.hi (Sparse.U i))
  unfold Sparse.val Sparse.hi
  linarith only [hr]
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
def Ordinary (A:Front.Panel):Prop :=
  ∀ η > (0:ℝ), ∀ ξ > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ f:ArithmeticFunction ℝ,
    WellFactorable f (x^A.d) → OddSupport f → Rich x A.d η f →
      |A.firstSum x f| ≤ ξ*countScale x
end
end H1Joint.Mark.Direct.Rebate
end
end

end


/- Reconstruct the payment data for an actual panel from the list of its
   marked prime boxes. Products that coincide are counted with multiplicity. -/
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 H1AWu H1Tail
open H1Tail.Flow H1Tail.Flow.Front H1Tail.Sparse.Cost H1Tail.FiniteGain
open H1Head.Pascadi (SquarePrefixes)
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology BigOperators Classical Interval
namespace H1Joint.Mark.Direct.Rebate

abbrev Path:=List (ℝ × ℝ)
def unbox (T:Chain):Path:=T.map (fun I => (I.l,I.r))
def remainderLevel (A:Panel) (T:Path):ℝ:=A.d-(T.map Prod.snd).sum
def goodPath (A:Panel) (T:Path):Prop :=
  T.length ≤ 160 ∧ 1/(8*2^T.length) ≤ remainderLevel A T ∧
  (∀ p ∈ T,1/(2:ℝ)^170 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ 1/(2:ℝ)^200) ∧
  ∀ S p R,T = S++(p::R) → 2*p.2 ≤ remainderLevel A S

def foldWeight (T:Path) (x:ℝ) (h:ℕ → ℝ):ℕ → ℝ :=
  T.foldr (fun p g n => ∑ r ∈ switchingPrimes (x^p.1) (x^p.2),g (n*r)) h
def rawWeight (A:Panel) (T:Path) (x:ℝ) (h:ℕ → ℝ):ℝ :=
  ∑ q ∈ markedPrimeBand x A.a A.b,foldWeight T x h q
def rawCount (A:Panel) (T:Path) (x z:ℝ) (k:ℕ):ℝ :=
  rawWeight A T x (fun n => markedSifted x z (n*k))
def rawMass (A:Panel) (T:Path) (x:ℝ):ℝ :=
  Uniform.scale x/remainderLevel A T * rawWeight A T x (fun n => 1/(n:ℝ))

theorem unbox_level (A:Panel) (T:Chain) :
    remainderLevel A (unbox T) = A.level T:=by
  simp only [remainderLevel,unbox,List.map_map,Panel.level,cost,ends,Function.comp_def]

theorem square_consume (S R:Path) (p:ℝ × ℝ) {d:ℝ}
    (h:SquarePrefixes id d ((S++(p::R)).map Prod.snd)) :
    2*p.2 ≤ d-(S.map Prod.snd).sum:=by
  induction S generalizing d with
  | nil =>
    simp only [List.nil_append,List.map_cons,SquarePrefixes,id] at h
    simpa only [List.map_nil,List.sum_nil,sub_zero] using h.1
  | cons q S ih =>
    simp only [List.cons_append,List.map_cons,SquarePrefixes,id] at h
    rw [List.map_cons,List.sum_cons,← sub_sub]
    exact ih h.2

theorem good_unbox {A:Panel} {T:Chain} (hk:T.length ≤ 160) (h:A.Allowed T) :
    goodPath A (unbox T):=by
  refine ⟨by simpa only [unbox,List.length_map] using hk,?_,?_,?_⟩
  · rw [unbox_level]
    simpa only [reserve,unbox,List.length_map] using h.2
  · intro p hp
    obtain ⟨I,_,rfl⟩:=List.mem_map.mp hp
    exact ⟨I.lower,I.order,I.width⟩
  · intro S p R he
    apply square_consume
    rw [← he]
    simpa only [unbox,List.map_map,Function.comp_def,ends] using h.1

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

theorem unbox_sum (A:Panel) (T:Chain) (x:ℝ) (h:ℕ → ℝ) :
    rawWeight A (unbox T) x h =
      ∑ q ∈ (A.marks T x).support,(A.marks T x).weight q * h q:=by
  unfold Panel.marks
  rw [foldWeight_sum]
  simp only [MarkState.root,one_mul,rawWeight]

theorem mass_eq {A:Panel} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x:ℝ):rawMass A (unbox T) x = P.mass x:=by
  rw [rawMass,unbox_level,unbox_sum,State.mass,hm,he]
  rfl

theorem count_eq {A:Panel} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x t:ℝ) :
    rawCount A (unbox T) x (x^(remainderLevel A (unbox T)/t)) 1 = P.count t x:=by
  rw [rawCount,unbox_level,unbox_sum,State.count,hm,he]
  simp only [mul_one,MarkState.sifted]

theorem children_eq {A:Panel} {T:Chain} {P:State} (hm:P.marks = A.marks T)
    (he:P.e = A.level T) (x s S:ℝ) :
    (∑ q ∈ switchingPrimes (x^(remainderLevel A (unbox T)/S))
      (x^(remainderLevel A (unbox T)/s)),
      rawCount A (unbox T) x (x^(remainderLevel A (unbox T)/S)) q) =
    P.children (P.flatCut S) (1/S) (1/s) x:=by
  simp only [rawCount,unbox_sum,unbox_level,State.children,State.flatCut,State.primes,
    MarkState.children,hm,he,mul_one_div,mul_sum]
  rw [sum_comm]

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

def rawOrdinary (A:Panel):Prop :=
  ∀ T,goodPath A T → ∀ b:Bool, ∀ t:ℝ,(if b then 2 else 1) ≤ t → t ≤ 7 →
    ∀ e > (0:ℝ), ∀ᶠ x:ℝ in atTop,let r:=if b then (-1:ℝ) else 1
    r*rawCount A T x (x^(remainderLevel A T/t)) 1 ≤ (r*(t*sieveArray b t/2)+e)*rawMass A T x

theorem ordinary_of_raw {A:Panel} (h:rawOrdinary A)
    (k:ℕ) (hk:k ≤ 160) (P:State) (hP:A.AtDepth k P):P.Plain:=by
  obtain ⟨T,rfl,hT,hm,he⟩:=hP
  have hh:=h (unbox T) (good_unbox hk hT)
  intro u t ht ht'
  cases u
  · rw [State.improved_lower,add_zero]
    intro ε hε
    filter_upwards [hh true t ht ht' ε hε] with x hx
    simp only [if_true] at hx
    rw [count_eq hm he,mass_eq hm he,lowerArray_eq] at hx
    unfold lowerBase
    linarith only [hx]
  · rw [State.improved_upper,sub_zero]
    apply upper_of_bound
    intro ε hε
    filter_upwards [hh false t ht ht' ε hε] with x hx
    simp only [Bool.false_eq_true,if_false,one_mul,count_eq hm he,mass_eq hm he,upperArray_eq] at hx
    exact hx

private def compactR:ℕ → ℕ:=fun i:ℕ=>((0x246f254c261f270d280c29012a0c2b2a2c3e2d5b2e932fc130e33233337634ae35f5374b389439d03b2a3c803dc93f04405f41b042f14424456f46b447e9490d4a364b684c884d974e934fa650aa519b52785344542554f055a6564656ce576b >>> (16*((i-477)/2)))%65536)-(if i=545∨i=553∨i=565 then 1 else 0)

def physicalPrice (s S:ℝ):ℝ :=
  let H:=S/s
  let G (i:ℕ):=1+(H-1)*i/32
  S/(2*(6099979/10500000))*(∑ i ∈ range 32,
    sieveArray false (9999/10000*((5/2*s-1)*H/G (i+1)-2))*
      (∫ v in G i..G (i+1),log v*log (H/v)/v^2))

theorem physicalPrice_le {s S:ℚ} (hs:9/4 ≤ s) (hss:s ≤ S) :
    physicalPrice (s:ℝ) (S:ℝ) ≤ (Angles.price plan.level plan.ratioBound 9 s S:ℝ):=by
  have hratio:plan.ratioBound = 5/2:=by norm_num [Tariff.Input.ratioBound,plan,ratio]
  have hθ:(plan.level:ℝ) = 6099979/10500000:=by
    norm_num [Tariff.Input.level,plan,ratio]
  have hρ:401/100 ≤ plan.ratioBound*s:=by rw [hratio]; linarith only [hs]
  have hS:0 ≤ (S:ℝ):=Rat.cast_nonneg.mpr (by linarith only [hs,hss])
  have h1:1 ≤ S/s:=(one_le_div (by linarith only [hs]:0 < s)).mpr hss
  have hu:=Angles.tabulation_upper hρ h1 (le_refl 0) 9
  have hden:0 ≤ (S:ℝ)/(2*(6099979/10500000)):=by positivity
  have hρ':(plan.ratioBound:ℝ) = 5/2:=by rw [hratio]; norm_num
  have hcast:(fun i:ℕ => (WuGrid.Fixed.edge (S/s) i:ℝ)) =
      (fun i:ℕ => 1+((S:ℝ)/s-1)*i/32):=by
    funext i
    simp [WuGrid.Fixed.edge]
  rw [zero_mul,add_zero,hcast,Rat.cast_div,hρ'] at hu
  unfold Angles.price
  rw [Rat.cast_mul,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,hθ]
  apply mul_le_mul_of_nonneg_left _ hden
  refine le_trans (le_of_eq ?_) hu
  simp only [WuGrid.weightedAngularCharge,WuGrid.angularDensity,upperArray_eq,WuGrid.U,add_zero]

def rawPhysical (A:Panel):Prop :=
  ∀ T,goodPath A T → ∀ s S:ℝ,9/4 ≤ s → s ≤ S → S ≤ 4 →
    ∀ e > (0:ℝ), ∀ᶠ x:ℝ in atTop,
    let w:=x^(remainderLevel A T/S)
    let z:=x^(remainderLevel A T/s)
    rawCount A T x z 1 ≤ rawCount A T x w 1 -
      (∑ q ∈ switchingPrimes w z,rawCount A T x w q)/2+
      (physicalPrice s S+e)*rawMass A T x

theorem physical_of_raw {A:Panel} (h:rawPhysical A)
    (k:ℕ) (hk:k < 160) (P:State) (hP:A.AtDepth k P) :
    Physical plan.level plan.ratioBound P:=by
  obtain ⟨T,rfl,hT,hm,he⟩:=hP
  intro i hlo hi m j S a δ hδ
  obtain ⟨hj,_,_⟩:=action_seed hi
  obtain ⟨hs,hss,hS⟩:=Sparse.selected_parameters hi
  have hm₀:0 < m:=by unfold m Sparse.action; omega
  have hj₀:0 < j:=(by decide:0 < 630).trans_le hj
  obtain ⟨hleft,hright⟩:=selected_edges hm₀ hj₀
  have hprice:physicalPrice (time m) S ≤
      (Angles.price plan.level plan.ratioBound 9 (pt m) (pt j):ℝ):=physicalPrice_le hs hss
  have hw:=h (unbox T) (good_unbox hk.le hT) (time m) S
    (by simpa only [time,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hs)
    (Rat.cast_le.mpr hss)
    (by simpa only [S,time,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hS) (δ/2) (half_pos hδ)
  filter_upwards [P.positive,hw] with x hx hh
  dsimp only at hh
  rw [count_eq hm he,count_eq hm he,children_eq hm he,mass_eq hm he] at hh
  rw [State.charge,show linEdge S (S-1) = 1/S from hleft,
    show linEdge S a = 1/time m from hright]
  refine hh.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_right (add_le_add hprice (le_refl (δ/2))) hx).trans_eq (by ring)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem compact_guard {i:ℕ} (hl:477 ≤ i) (hr:i ≤ 572) :
    Guard i (compactR i):=by
  have htable:Sparse.every (fun j => decide
      (1000*compactR (477+j)*1000000 + 922*10*(Sparse.U (477+j)).2 ≤
        922*(Sparse.U (477+j)).1)) 96 = true:=by decide +kernel
  have hy:=Sparse.every_spec htable (show i-477 < 96 by omega)
  rw [show 477+(i-477) = i by omega] at hy
  unfold Guard
  exact of_decide_eq_true hy

theorem from_raw [mertens:MiddleMertens] (A:Panel) (ho:rawOrdinary A) (hs:rawPhysical A) :
    A.initial.Progress (922/1000) 160:=by
  have hv:Tariff.ValidInput plan:=by constructor <;> decide
  have h:=State.scaled_iterate hv plan_ok (ordinary_of_raw ho) (physical_of_raw hs)
    A.next 160 0 (by decide) A.initial A.start
  rw [show (plan.share:ℝ) = 922/1000 by norm_num [plan,Tariff.Input.share,ratio] ] at h
  exact h

theorem final_panel [mertens:MiddleMertens] (A:Panel) (ho:rawOrdinary A)
    (hs:rawPhysical A) (ha:2/7 ≤ A.a) (hd:A.d = θ-A.b)
    {i:ℕ} (hi:477 ≤ i) (hi':i ≤ 572) (hl:θ-(i:ℝ)/2000 ≤ A.a)
    (e:ℝ) (he:0 < e) :
    ∀ᶠ x:ℝ in atTop,rawCount A [] x (x^(1/10:ℝ)) 1 ≤
      (1-(compactR i:ℝ)/1000000+e)*rawMass A [] x:=by
  have hd₀:0 < A.d:=by linarith only [A.pos]
  have htime:10*A.d ≤ time i:=by
    rw [time_eq]
    linarith only [hd,A.lt,hl]
  have htop:10*A.d ≤ 3:=by
    unfold θ at hd
    linarith only [hd,A.lt,ha]
  have hbase:upperBase (10*A.d) = 1:=by
    unfold upperBase
    rw [WuGrid.U_initial (by positivity) htop]
    norm_num
  have hu:=Panel.from_slot (from_raw A ho hs) (by norm_num)
    (t:=10*A.d) (g:=(compactR i:ℝ)/1000000)
    (i:=i) (by omega) (by omega) (by linarith only [A.pos]) htime
    (guard_le (compact_guard hi hi'))
  have hmark:A.initial.marks = A.marks []:=rfl
  have heq:A.initial.e = A.level []:=by simp [Panel.initial,Panel.level,cost,ends]
  filter_upwards [hu.bound he] with x hx
  rw [hbase] at hx
  have hc:=count_eq hmark heq x (10*A.d)
  rw [unbox_level,← heq,show A.initial.e = A.d from rfl,
     show A.d/(10*A.d) = 1/10 by field_simp] at hc
  rw [← hc,← mass_eq hmark heq] at hx
  exact hx

end H1Joint.Mark.Direct.Rebate

open H1Joint.Mark.Direct.Rebate
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1:=by
  intro hm a b ha hab hb hn
  let A:Panel:=⟨a,b,θ-b,by linarith only [ha],hab,by linarith only [hb],
    by unfold θ; linarith only [hb],by unfold θ; linarith only [ha,hab],
    by norm_num [margin] at hn ⊢; exact hn⟩
  letI:MiddleMertens:=⟨hm⟩
  exact fun ordinary switched i hl hr hlevel e he =>
    final_panel A ordinary switched ha rfl hl hr hlevel e he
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
